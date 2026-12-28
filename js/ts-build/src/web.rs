//! Trusted browser sources use the same staged inputs for TypeScript and Rolldown.
use crate::{
    bundle_error, check, snapshot, BuildError, BuildMode, BuildRequest, Tools, ACTOR_GLOBALS,
    TARGET_ECMASCRIPT_EDITION,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

const RESIDENT_STARTUP_TIMEOUT: Duration = Duration::from_secs(5);
const RESIDENT_WRITE_TIMEOUT: Duration = Duration::from_secs(5);
const RESIDENT_BUILD_TIMEOUT: Duration = Duration::from_secs(30);
const RESIDENT_SHUTDOWN_GRACE: Duration = Duration::from_millis(150);
const RESIDENT_POLL_INTERVAL: Duration = Duration::from_millis(5);

pub(super) fn check_snapshot(
    tools: &Tools,
    req: &BuildRequest<'_>,
    snapshot: &snapshot::Snapshot,
    roots: Option<&snapshot::PackageRoots>,
) -> Result<PathBuf, BuildError> {
    let stage = snapshot.path().canonicalize()?;
    let source = fs::read_to_string(snapshot::input(&stage, req.entry_file)?)?;
    fs::write(stage.join("app.contract.d.ts"), req.contract_dts)?;
    check::types(
        tools.checker(),
        &stage,
        req,
        &source,
        &|c| c.output(),
        roots,
        &snapshot.work,
    )?;
    Ok(stage)
}

type Files = BTreeMap<String, Vec<u8>>;

enum SendError {
    /// A build-level diagnostic from a healthy worker (do not restart or retry).
    Build(BuildError),
    /// Transport failure, timeout, protocol mismatch, or worker exit (drop worker; retry once on transport/exit).
    Transport { err: BuildError, retryable: bool },
}

struct ResidentWorker {
    program: PathBuf,
    child: Child,
    /// Dedicated writer channel so a stalled child stdin pipe can never block the caller thread.
    stdin_tx: Option<mpsc::SyncSender<(String, mpsc::SyncSender<std::io::Result<()>>)>>,
    lines: mpsc::Receiver<Result<String, String>>,
    next_id: u64,
}

impl ResidentWorker {
    fn spawn(tools: &Tools) -> Result<Self, BuildError> {
        let mut cmd = tools.web_bundler("rolldown.ts")?;
        let program = PathBuf::from(cmd.get_program());
        let mut child = cmd
            .arg("--resident")
            .env_remove("NODE_PATH")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|error| crate::cannot_start(&program, error))?;
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| bundle_error("resident Rolldown worker missing stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| bundle_error("resident Rolldown worker missing stdout"))?;

        let (stdin_tx, stdin_rx) =
            mpsc::sync_channel::<(String, mpsc::SyncSender<std::io::Result<()>>)>(1);
        std::thread::spawn(move || {
            while let Ok((line, ack)) = stdin_rx.recv() {
                let res = stdin.write_all(line.as_bytes()).and_then(|()| stdin.flush());
                let ok = res.is_ok();
                let _ = ack.send(res);
                if !ok {
                    break;
                }
            }
        });

        let (line_tx, line_rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut buf = String::new();
            loop {
                buf.clear();
                match reader.read_line(&mut buf) {
                    Ok(0) => break,
                    Ok(_) => {
                        if line_tx.send(Ok(buf.clone())).is_err() {
                            break;
                        }
                    }
                    Err(e) => {
                        let _ = line_tx.send(Err(e.to_string()));
                        break;
                    }
                }
            }
        });

        let mut worker = Self {
            program,
            child,
            stdin_tx: Some(stdin_tx),
            lines: line_rx,
            next_id: 1,
        };
        let line = worker.recv_line(RESIDENT_STARTUP_TIMEOUT).map_err(|e| {
            worker.kill_and_reap();
            e
        })?;
        let ready: serde_json::Value = serde_json::from_str(&line).map_err(|e| {
            worker.kill_and_reap();
            bundle_error(format!("invalid Rolldown worker handshake: {e}"))
        })?;
        if !ready.get("ready").and_then(|v| v.as_bool()).unwrap_or(false) {
            worker.kill_and_reap();
            return Err(bundle_error("unexpected Rolldown worker handshake"));
        }
        Ok(worker)
    }

    fn write_line_bounded(&mut self, line: String, timeout: Duration) -> Result<(), BuildError> {
        let tx = self
            .stdin_tx
            .as_ref()
            .ok_or_else(|| bundle_error("resident Rolldown stdin closed"))?;
        let (ack_tx, ack_rx) = mpsc::sync_channel(1);
        tx.try_send((line, ack_tx)).map_err(|_| {
            self.kill_and_reap();
            bundle_error("resident Rolldown stdin writer busy or disconnected")
        })?;
        match ack_rx.recv_timeout(timeout) {
            Ok(Ok(())) => Ok(()),
            Ok(Err(err)) => {
                self.kill_and_reap();
                Err(crate::cannot_start(&self.program, err))
            }
            Err(_) => {
                self.kill_and_reap();
                Err(bundle_error(format!(
                    "resident Rolldown stdin write timed out after {}ms",
                    timeout.as_millis()
                )))
            }
        }
    }

    fn recv_line(&mut self, timeout: Duration) -> Result<String, BuildError> {
        let deadline = Instant::now() + timeout;
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                self.kill_and_reap();
                return Err(bundle_error(format!(
                    "resident Rolldown worker timed out after {}ms",
                    timeout.as_millis()
                )));
            }
            let slice = remaining.min(RESIDENT_POLL_INTERVAL);
            match self.lines.recv_timeout(slice) {
                Ok(Ok(line)) => return Ok(line),
                Ok(Err(err)) => {
                    self.kill_and_reap();
                    return Err(bundle_error(format!("resident Rolldown read error: {err}")));
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    let status = self.kill_and_reap();
                    return Err(bundle_error(format!(
                        "resident Rolldown worker exited unexpectedly ({status:?})"
                    )));
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    // Detect child death even if a grandchild inherited stdout and delays EOF.
                    if let Ok(Some(status)) = self.child.try_wait() {
                        self.stdin_tx = None;
                        return Err(bundle_error(format!(
                            "resident Rolldown worker exited unexpectedly ({status})"
                        )));
                    }
                }
            }
        }
    }

    fn kill_and_reap(&mut self) -> Option<std::process::ExitStatus> {
        self.stdin_tx = None;
        if let Ok(Some(status)) = self.child.try_wait() {
            return Some(status);
        }
        let _ = self.child.kill();
        let deadline = Instant::now() + RESIDENT_SHUTDOWN_GRACE;
        loop {
            if let Ok(Some(status)) = self.child.try_wait() {
                return Some(status);
            }
            if Instant::now() >= deadline {
                return self.child.wait().ok();
            }
            std::thread::sleep(RESIDENT_POLL_INTERVAL);
        }
    }

    fn send_build(&mut self, stage: &Path, args: &[String]) -> Result<(), SendError> {
        let id = self.next_id;
        self.next_id += 1;
        let mut payload = serde_json::to_string(&serde_json::json!({
            "id": id,
            "cmd": "build",
            "cwd": stage,
            "args": args,
        }))
        .map_err(|e| SendError::Build(bundle_error(e.to_string())))?;
        payload.push('\n');
        self.write_line_bounded(payload, RESIDENT_WRITE_TIMEOUT)
            .map_err(|err| SendError::Transport { err, retryable: true })?;
        let line = self.recv_line(RESIDENT_BUILD_TIMEOUT).map_err(|err| {
            let retryable = !err.to_string().contains("timed out");
            SendError::Transport { err, retryable }
        })?;
        let resp: serde_json::Value = serde_json::from_str(&line).map_err(|e| {
            self.kill_and_reap();
            SendError::Transport {
                err: bundle_error(format!("invalid Rolldown worker response: {e}")),
                retryable: false,
            }
        })?;
        if resp.get("id").and_then(|v| v.as_u64()) != Some(id) {
            self.kill_and_reap();
            return Err(SendError::Transport {
                err: bundle_error("mismatched Rolldown worker response id"),
                retryable: false,
            });
        }
        if resp.get("ok").and_then(|v| v.as_bool()).unwrap_or(false) {
            Ok(())
        } else {
            let message = resp
                .get("error")
                .and_then(|v| v.as_str())
                .unwrap_or("Rolldown build failed");
            Err(SendError::Build(bundle_error(message)))
        }
    }
}

impl Drop for ResidentWorker {
    fn drop(&mut self) {
        if let Some(tx) = self.stdin_tx.take() {
            let (ack_tx, ack_rx) = mpsc::sync_channel(1);
            if tx.try_send(("{\"id\":0,\"cmd\":\"shutdown\"}\n".to_owned(), ack_tx)).is_ok() {
                let _ = ack_rx.recv_timeout(RESIDENT_SHUTDOWN_GRACE);
            }
            drop(tx);
        }
        let deadline = Instant::now() + RESIDENT_SHUTDOWN_GRACE;
        while Instant::now() < deadline {
            if let Ok(Some(_)) = self.child.try_wait() {
                return;
            }
            std::thread::sleep(RESIDENT_POLL_INTERVAL);
        }
        let _ = self.kill_and_reap();
    }
}

#[derive(Default)]
struct ResidentSlot {
    worker: Option<ResidentWorker>,
}

impl ResidentSlot {
    /// Runs one browser bundle on the resident Rolldown worker.
    /// Drops the worker on any transport/timeout/exit error (never racing `try_wait`)
    /// and retries once on crash/EOF.
    fn run(&mut self, tools: &Tools, stage: &Path, args: &[String]) -> Result<(), BuildError> {
        for attempt in 0..2 {
            if self.worker.is_none() {
                self.worker = Some(ResidentWorker::spawn(tools)?);
            }
            match self.worker.as_mut().unwrap().send_build(stage, args) {
                Ok(()) => return Ok(()),
                Err(SendError::Build(err)) => return Err(err),
                Err(SendError::Transport { err, retryable }) => {
                    // Unconditionally drop & reap the unhealthy worker; no try_wait race.
                    self.worker = None;
                    if retryable && attempt == 0 {
                        continue;
                    }
                    return Err(err);
                }
            }
        }
        unreachable!()
    }
}

/// One checked bundle per development session. One-off builds pass no cache.
#[derive(Default)]
pub struct AppBundleCache {
    last: Option<Box<(BundleKey, Files)>>,
    stage: snapshot::StageCache,
    resident: ResidentSlot,
    builds: usize,
}

impl AppBundleCache {
    pub fn builds(&self) -> usize {
        self.builds
    }
}

#[derive(PartialEq)]
struct BundleKey {
    app: PathBuf,
    app_id: String,
    tools: Tools,
    sources: BTreeMap<PathBuf, [u8; 32]>,
    settings: BTreeMap<String, Option<String>>,
    contract_reads: BTreeMap<String, String>,
    types: String,
    exports: Vec<String>,
    factory: Option<Factory>,
    rust: Option<(RustModule, Vec<String>)>,
}

/// The app's Rust sources, compiled to WebAssembly (LLP 1185.002 D4).
#[derive(Clone, PartialEq)]
pub struct RustModule {
    /// The argument types and the answer type of each source, as `web-rust.mjs` reads them.
    pub types: serde_json::Value,
    pub wasm: Vec<u8>,
    /// The base64 SHA-256 of `wasm`.
    pub digest: String,
}

/// Builds the module that answers the named sources.
pub type RustBuild<'a> = &'a mut dyn FnMut(&[String]) -> Result<RustModule, BuildError>;

/// A page that must be able to start app.ts again gets a function in place of the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Factory {
    /// One instance per login.
    Login,
    /// The instance that `dataActor` keeps, and others. The page gives the first one the host of
    /// `exact-actor.mjs`, whose names `WebSocket` and `setTimeout` replace the browser's.
    Client,
}

/// Wrap a checked graph in the same factory as named app.ts sources.
pub fn factory_esm<'a>(

/// Wrap a checked graph in the same per-login factory as named app.ts sources.
pub fn account_esm<'a>(
    tools: &Tools,
    factory: Factory,
    entry: &str,
    files: impl IntoIterator<Item = (&'a str, &'a [u8])>,
    maps: Option<&mut Vec<crate::SourceMap>>,
) -> Result<Vec<u8>, BuildError> {
    let stage = tempfile::tempdir()?;
    for (i, (name, bytes)) in files.into_iter().enumerate() {
        if !Path::new(name)
            .components()
            .all(|part| matches!(part, std::path::Component::Normal(_)))
        {
            return Err(bundle_error("Invalid browser module path"));
        }
        let path = stage.path().join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        if let Some(inputs) = &maps {
            let map = inputs
                .get(i)
                .ok_or_else(|| bundle_error("missing browser input map"))?;
            let js = std::str::from_utf8(bytes).map_err(|e| bundle_error(e.to_string()))?;
            crate::maps::stage(&path, js, map)?;
        } else {
            fs::write(path, bytes)?;
        }
    }
    let mut files = emit(
        tools,
        None,
        Vec::new(),
        stage.path(),
        entry,
        Some(factory),
        maps.is_some(),
    )?;
    if let Some(inputs) = maps {
        crate::maps::compose(
            &stage.path().join("__exact_web/index.mjs.map"),
            inputs,
            true,
        )?;
    }
    files
        .remove("index.mjs")
        .ok_or_else(|| bundle_error("Missing account module"))
}

fn upload_grants(stage: &Path) -> Result<serde_json::Value, BuildError> {
    use exact_grants::{Grant, GrantSet};
    let source = fs::read_to_string(stage.join("app.ts"))?;
    let mut origins = Vec::new();
    let mut prefixes = Vec::new();
    if let Some(export) = crate::check_app_grants(&source).map_err(|e| bundle_error(e.message))? {
        let count = export.fetch.len();
        let lines = crate::filter_native_fetch_grants(export.fetch);
        if lines.len() != count {
            origins.push("self".to_owned());
        }
        let spec = lines
            .into_iter()
            .chain(export.files)
            .collect::<Vec<_>>()
            .join("\n");
        for grant in GrantSet::parse(&spec).map_err(bundle_error)?.iter() {
            match grant {
                Grant::Fetch(origin) => {
                    let port = match (origin.scheme.as_str(), origin.port) {
                        ("http", 80) | ("https", 443) => String::new(),
                        (_, port) => format!(":{port}"),
                    };
                    origins.push(format!("{}://{}{port}", origin.scheme, origin.host));
                }
                Grant::FsRead(path) => prefixes.push(path.components().join("/")),
                _ => {
                    return Err(bundle_error(
                        "For a web upload grant net.fetch self or one exact HTTP origin per line",
                    ))
                }
            }
        }
    }
    Ok(serde_json::json!({ "origins": origins, "prefixes": prefixes }))
}

/// Bundle the source methods and file `handlers` that the web host calls. Account pages instantiate the graph per login.
/// With `rust`, the sources that `app.ts` does not export are the Rust module's.
pub fn bundle_app_sources(
    tools: &Tools,
    app: &Path,
    app_id: &str,
    settings: &BTreeMap<String, Option<String>>,
    contract_reads: &BTreeMap<String, String>,
    contract_dts: &str,
    expected_sources: &[String],
    handlers: &[&str],
    factory: Option<Factory>,
    rust: Option<RustBuild<'_>>,
    cache: Option<&mut AppBundleCache>,
    mut observe: impl FnMut(&Path),
) -> Result<Files, BuildError> {
    let mut types = contract_dts.to_owned();
    crate::define::declare_settings(&mut types, settings);
    types.push_str(include_str!("web-storage.d.ts"));
    let mut probes = BTreeSet::new();
    let mut roots = snapshot::PackageRoots::default();
    let mut cache = cache;
    let staged = snapshot::stage_cached(
        app,
        "app.ts",
        Some(&mut roots),
        Some(&mut probes),
        cache.as_deref_mut().map(|c| &mut c.stage),
    );
    for path in probes {
        observe(&path);
    }
    let mut snapshot = staged?;
    if snapshot.work.http {
        types.insert_str(0, "/// <reference path=\"./__exact_http.d.ts\" />\n");
        let http_dts = include_str!("web-http.d.ts");
        fs::write(snapshot.path().join("__exact_http.d.ts"), http_dts)?;
        if cache.is_some() {
            snapshot.digests.insert(
                PathBuf::from("__exact_http.d.ts"),
                Sha256::digest(http_dts.as_bytes()).into(),
            );
        }
    }
    let mut own = expected_sources.to_vec();
    let mut module = None;
    if let Some(build) = rust {
        let source = fs::read_to_string(snapshot.path().join("app.ts"))?;
        let names;
        (own, names) = own
            .into_iter()
            .partition(|name| check::export_offset(&source, name).is_some());
        if !names.is_empty() {
            if check::exports_all(&source) {
                return Err(bundle_error(format!(
                    "`export *` in app.ts hides whether {} is in TypeScript or in the Rust module. Export each source by name, as in export {{ {} }} from './sources'",
                    names.join(", "),
                    names[0]
                )));
            }
            module = Some((build(&names)?, names));
        }
    }
    let req = BuildRequest {
        app_dir: app,
        entry_file: "app.ts",
        contract_dts: &types,
        expected_sources: &own,
        dep_root: None,
        grants: Default::default(),
        mode: BuildMode::Release,
    };
    let sources = own.iter().map(String::as_str);
    let exports: Vec<_> = sources.chain(handlers.iter().copied()).collect();
    let mut pending = if let Some(cache) = cache {
        let key = BundleKey {
            app: app.to_owned(),
            app_id: app_id.to_owned(),
            tools: tools.clone(),
            sources: std::mem::take(&mut snapshot.digests),
            settings: settings.clone(),
            contract_reads: contract_reads.clone(),
            types: types.clone(),
            exports: exports.iter().map(|name| name.to_string()).collect(),
            factory,
            rust: module.clone(),
        };
        if let Some((previous, files)) = cache.last.as_deref() {
            if *previous == key {
                return Ok(files.clone());
            }
        }
        Some((cache, key))
    } else {
        None
    };
    crate::define::check_settings(settings, &snapshot.work.env_reads, |key| {
        contract_reads.contains_key(key)
    })?;
    let stage = check_snapshot(tools, &req, &mut snapshot, Some(&roots))?;
    if crate::local::enabled(&stage) {
        return Err(bundle_error(
            "Use the plain app.ts path for local package calls",
        ));
    }
    // An entry point retains all its exports. Re-export just the selected methods.
    let exports = exports
        .iter()
        .map(|key| serde_json::json!(key).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let mut entry = format!("export {{ {exports} }} from './app.ts';\n");
    if let Some((_, names)) = &module {
        entry.push_str("import { run } from './__exact_rust.mjs';\n");
        for (i, name) in names.iter().enumerate() {
            let name = serde_json::json!(name);
            entry.push_str(&format!(
                "const rust{i} = (...args) => run({name}, args);\nexport {{ rust{i} as {name} }};\n"
            ));
        }
    }
    fs::write(stage.join("__exact_entry.mjs"), entry)?;
    let mut extra_args = Vec::new();
    let http = snapshot.work.runtime_http || module.is_some();
    if snapshot.work.storage || http {
        if app_id.is_empty() {
            let feature = if snapshot.work.storage {
                "import.meta.storage"
            } else if snapshot.work.runtime_http {
                "exact:http"
            } else {
                "a Rust source"
            };
            return Err(bundle_error(format!("Set app.id before using {feature}")));
        }
        let database = serde_json::json!(format!("exact:app-files:{app_id}")).to_string();
        let select = |source: &str, mark: &str, keep: bool| {
            source
                .split(mark)
                .enumerate()
                .filter_map(|(i, part)| (keep || i % 2 == 0).then_some(part))
                .collect::<String>()
        };
        let ends = |source: &str| select(source, "/*login*/", factory.is_some());
        let for_login = |source: &str| select(source, "/*login*/", factory == Some(Factory::Login));
        let source = for_login(include_str!("web-storage.mjs"))
            .replace("__EXACT_DATABASE_NAME__", &database);
        fs::write(stage.join("__exact_storage.mjs"), source)?;
        if snapshot.work.storage {
            extra_args.push("--inject:./__exact_storage.mjs".to_owned());
        }
        if http {
            let source = ends(include_str!("web-http.mjs"));
            let source = select(&source, "/*rust*/", module.is_some()).replace(
                "__EXACT_UPLOAD_GRANTS__",
                &upload_grants(&stage)?.to_string(),
            );
            fs::write(stage.join("__exact_http.mjs"), source)?;
            extra_args.push("--alias:exact:http=./__exact_http.mjs".to_owned());
        }
        if let Some((module, _)) = &module {
            let source = for_login(include_str!("web-rust.mjs"))
                .replace("__EXACT_RUST_SOURCES__", &module.types.to_string())
                .replace(
                    "__EXACT_RUST_INTEGRITY__",
                    &serde_json::json!(format!("sha256-{}", module.digest)).to_string(),
                )
                .replace(
                    "__EXACT_RUST_WORKER__",
                    &serde_json::json!(include_str!("web-rust-worker.js")).to_string(),
                );
            fs::write(stage.join("__exact_rust.mjs"), source)?;
        }
    }
    extra_args.extend(crate::define::setting_args(settings));
    let mut files = emit(
        tools,
        pending.as_mut().map(|(c, _)| &mut c.resident),
        extra_args,
        &stage,
        "__exact_entry.mjs",
        factory,
        false,
    )?;
    if let Some((module, _)) = module {
        files.insert("exact-rust.wasm".into(), module.wasm);
    }
    if let Some((cache, key)) = pending {
        cache.last = Some(Box::new((key, files.clone())));
        cache.builds += 1;
    }
    Ok(files)
}

fn emit(
    tools: &Tools,
    resident: Option<&mut ResidentSlot>,
    mut args: Vec<String>,
    stage: &Path,
    entry: &str,
    factory: Option<Factory>,
    source_map: bool,
) -> Result<Files, BuildError> {
    if source_map {
        args.extend([
            "--sourcemap=external".to_owned(),
            "--sources-content=false".to_owned(),
        ]);
    }
    if let Some(factory) = factory {
        // A fresh entry URL would still share its dependencies through the browser's
        // module map. Cache only the factory. Its body owns every module initializer.
        let path = serde_json::json!(format!("./{entry}"));
        let source = format!("import * as app from {path}; __exactLogin.sources = app;");
        fs::write(stage.join("__exact_login.mjs"), source)?;
        let banner = "--banner:js=export async function create(__exactLogin){";
        if factory == Factory::Client {
            fs::write(stage.join(ACTOR_GLOBALS), include_str!("exact-actor.mjs"))?;
            args.push(format!("--inject:./{ACTOR_GLOBALS}"));
            args.push(format!(
                "{banner}const __exact_turn_host=__exactLogin.host;"
            ));
        } else {
            args.push(banner.to_owned());
        }
        args.extend([
            "./__exact_login.mjs".to_owned(),
            "--supported:top-level-await=true".to_owned(),
            "--footer:js=return __exactLogin.sources;}".to_owned(),
        ]);
    } else {
        args.push(format!("./{entry}"));
        args.push("--splitting".to_owned());
    }
    args.extend([
        "--bundle".to_owned(),
        "--format=esm".to_owned(),
        "--minify".to_owned(),
        "--platform=browser".to_owned(),
        "--tsconfig-raw={}".to_owned(),
        "--entry-names=index".to_owned(),
        "--chunk-names=chunk-[hash]".to_owned(),
        "--out-extension:.js=.mjs".to_owned(),
        "--log-level=error".to_owned(),
        "--metafile=meta.json".to_owned(),
        "--outdir=__exact_web".to_owned(),
        format!("--target={TARGET_ECMASCRIPT_EDITION}"),
    ]);
    if let Some(slot) = resident {
        slot.run(tools, stage, &args)?;
    } else {
        let mut bundler = tools.web_bundler("rolldown.ts")?;
        let program = PathBuf::from(bundler.get_program());
        let out = bundler
            .current_dir(stage)
            .args(&args)
            .env_remove("NODE_PATH")
            .output()
            .map_err(|error| crate::cannot_start(&program, error))?;
        if !out.status.success() {
            return Err(bundle_error(String::from_utf8_lossy(&out.stderr).trim()));
        }
    }
    let meta = crate::checked_metafile(stage)?;
    let mut files = BTreeMap::new();
    for path in meta.outputs.keys() {
        if source_map && path == "__exact_web/index.mjs.map" {
            continue;
        }
        let name = path
            .strip_prefix("__exact_web/")
            .filter(|s| s.ends_with(".mjs"))
            .ok_or_else(|| bundle_error(format!("Unexpected web output {path}")))?;
        let bytes = fs::read(snapshot::input(stage, path)?)?;
        if factory.is_some() {
            let source = std::str::from_utf8(&bytes).map_err(|e| bundle_error(e.to_string()))?;
            let alloc = oxc_allocator::Allocator::default();
            let parsed =
                oxc_parser::Parser::new(&alloc, source, oxc_span::SourceType::mjs()).parse();
            if !parsed.diagnostics.is_empty()
                || !parsed.module_record.requested_modules.is_empty()
                || !parsed.module_record.dynamic_imports.is_empty()
            {
                return Err(bundle_error(
                    "Use static import paths, so that every module of app.ts can start again with it",
                ));
            }
        }
        files.insert(name.to_owned(), bytes);
    }
    Ok(files)
}

#[test]
fn web_upload_grants_preserve_non_default_ports() {
    let stage = tempfile::tempdir().unwrap();
    let source = "export const grants = `net.fetch self
net.fetch http://example.org:80
net.fetch https://api.example.org
net.fetch https://api.example.org:8443`";
    fs::write(stage.path().join("app.ts"), source).unwrap();
    let grants = upload_grants(stage.path()).unwrap();
    assert_eq!(
        grants["origins"],
        serde_json::json!([
            "self",
            "http://example.org",
            "https://api.example.org",
            "https://api.example.org:8443"
        ])
    );
}

#[test]
fn web_uploads_exclude_the_native_reader() {
    let app = tempfile::tempdir().unwrap();
    fs::write(
        app.path().join("app.ts"),
        "import { fetch } from 'exact:fetch'",
    )
    .unwrap();
    let snapshot = snapshot::stage(app.path(), "app.ts", None, None, None).unwrap();
    assert!(snapshot.work.reader);
    assert!(!snapshot.work.runtime_http);

#[cfg(test)]
mod resident_tests {
    use super::*;

    fn stage_app(dir: &Path, body: &str) {
        fs::write(dir.join("app.ts"), body).unwrap();
        fs::write(dir.join("__exact_entry.mjs"), r#"export { "greet" } from "./app.ts""#).unwrap();
    }

    #[test]
    fn resident_worker_reuses_child_across_edits_and_matches_oneshot() {
        let tools = Tools::resolve_web().unwrap();
        let stage = tempfile::tempdir().unwrap();
        let stage_path = stage.path().canonicalize().unwrap();
        stage_app(&stage_path, "export const greet = (n: string): string => `hi ${n}`;\n");

        let oneshot = emit(&tools, None, Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        let mut cache = AppBundleCache::default();
        let first = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        assert_eq!(first, oneshot);
        let pid1 = cache.resident.worker.as_ref().expect("resident spawned").child.id();

        // Second edit reuses the exact same resident child PID
        stage_app(&stage_path, "export const greet = (n: string): string => `hello ${n}`;\n");
        let second = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        let pid2 = cache.resident.worker.as_ref().expect("resident kept").child.id();
        assert_eq!(pid1, pid2);
        assert!(std::str::from_utf8(second.get("index.mjs").unwrap()).unwrap().contains("hello "));

        // Build diagnostic fails without killing the resident worker, then recovers on next edit
        stage_app(&stage_path, "export const greet = ;\n");
        let err = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap_err();
        assert!(err.to_string().contains("PARSE_ERROR"), "unexpected err: {err}");
        assert_eq!(cache.resident.worker.as_ref().expect("still alive after build error").child.id(), pid1);

        stage_app(&stage_path, "export const greet = (n: string): string => `ok ${n}`;\n");
        let recovered = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        assert!(std::str::from_utf8(recovered.get("index.mjs").unwrap()).unwrap().contains("ok "));
    }

    #[test]
    fn resident_worker_auto_recovers_after_child_crash() {
        let tools = Tools::resolve_web().unwrap();
        let stage = tempfile::tempdir().unwrap();
        let stage_path = stage.path().canonicalize().unwrap();
        stage_app(&stage_path, "export const greet = (): number => 1;\n");

        let mut cache = AppBundleCache::default();
        let _ = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        let pid1 = cache.resident.worker.as_ref().unwrap().child.id();

        // Simulate unexpected child crash before next build (without calling try_wait first)
        let _ = cache.resident.worker.as_mut().unwrap().child.kill();

        stage_app(&stage_path, "export const greet = (): number => 2;\n");
        let rebuilt = emit(&tools, Some(&mut cache.resident), Vec::new(), &stage_path, "__exact_entry.mjs", false, false).unwrap();
        let pid2 = cache.resident.worker.as_ref().unwrap().child.id();
        assert_ne!(pid1, pid2, "must respawn after crash");
        assert!(rebuilt.contains_key("index.mjs"));
    }
}
