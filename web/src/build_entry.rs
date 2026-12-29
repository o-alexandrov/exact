//! Public build entrypoints and publication wrappers for `exact-static-web`.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

static DEV_IOS_EMIT_ENABLED: AtomicBool = AtomicBool::new(false);
static DEV_IOS_EMIT_ACTIVE: OnceLock<Mutex<HashSet<PathBuf>>> = OnceLock::new();

fn dev_ios_emit_active() -> &'static Mutex<HashSet<PathBuf>> {
    DEV_IOS_EMIT_ACTIVE.get_or_init(|| Mutex::new(HashSet::new()))
}

pub fn enable_dev_ios_emit() {
    DEV_IOS_EMIT_ENABLED.store(true, Ordering::Relaxed);
}

fn dev_ios_emit_enabled() -> bool {
    DEV_IOS_EMIT_ENABLED.load(Ordering::Relaxed)
        || std::env::var_os("EXACT_DEV_EMIT_IOS").is_some()
}

use exact_op::{Envelope, Outcome, Receipt};
use serde_json::json;

use crate::{
    app_data, build_record, census, control, drawing, list_hint, output, prepare_for, Build,
    ColdEntries, Compiled, Measure,
};

/// Run publication preparation, collecting its refusals without writing output.
pub fn check(options: &Build) -> Vec<exact_diag::Diagnostic> {
    crate::prepare(options).err().unwrap_or_default()
}

pub fn build(options: &Build) -> Envelope {
    build_recorded(options, None)
}

/// Build without measuring Brotli-11 sizes (`Measure::RawOnly`), for `exact dev`
/// and human-readable `--dev` CLI runs (`LLP 1243.001` D1).
pub fn build_unmeasured(options: &Build) -> Envelope {
    build_recorded_with_measure(options, None, Measure::RawOnly)
}

/// Publish a development page with the state reader and app source interceptor.
pub fn build_with_test_hooks(options: &Build) -> Envelope {
    build_recorded_with_test_hooks(options, None, Measure::RawOnly)
}

pub fn build_recorded_with_test_hooks(
    options: &Build,
    recording: Option<&build_record::Recording<'_>>,
    measure: Measure,
) -> Envelope {
    if !options.development {
        return crate::usage("--test-hooks needs --dev");
    }
    if options.fragment.is_some() {
        return crate::usage("--test-hooks needs a standalone page. Remove --fragment");
    }
    let mut census = census::Census::default();
    census.test_hooks = true;
    build_for(
        options,
        recording,
        ColdEntries::Automatic,
        drawing::Transport::Worker,
        measure,
        &mut census,
    )
}

/// Only the publisher owns these files, under one run on one filesystem.
#[derive(Default)]
pub struct DevSession {
    compiler: contract::CompileSession,
    cache: DevCache,
}

#[derive(Default)]
struct DevCache {
    assets: std::sync::Arc<crate::assets::Cache>,
    app_bundle: exact_js_ts_build::AppBundleCache,
    app_code: crate::app_data::code::Cache,
    surfaces: Option<crate::world::Compile>,
    last_ts_fast: Option<LastTsFast>,
}

struct LastTsFast {
    out: PathBuf,
    plan_bytes_sha256: [u8; 32],
    app_id: String,
    settings: BTreeMap<String, Option<String>>,
    api_bases: BTreeMap<String, String>,
    contract_dts: String,
    names: Vec<String>,
    file_picker: bool,
    save_file: bool,
    shares_files: bool,
    account: bool,
}

impl DevSession {
    /// A session whose builds compile the types under `surfaces` in `app.json`.
    pub fn with_surfaces(compile: crate::world::Compile) -> Self {
        let mut session = Self::default();
        session.cache.surfaces = Some(compile);
        session
    }

    #[cfg(test)]
    pub(crate) fn bundle_builds(&self) -> usize {
        self.cache.app_bundle.builds()
    }

    #[cfg(test)]
    pub(crate) fn app_code_builds(&self) -> usize {
        self.cache.app_code.builds()
    }

    /// Report the actual lookups of this generation even when publication fails.
    pub fn build_observed(&mut self, options: &Build) -> (Envelope, Vec<PathBuf>) {
        self.compiler.observe_source_paths(|session| {
            build_cached(options, session, Measure::RawOnly, Some(&mut self.cache))
        })
    }
}

pub fn build_dev(options: &Build, dev: &mut DevSession) -> Envelope {
    build_cached(
        options,
        &mut dev.compiler,
        Measure::RawOnly,
        Some(&mut dev.cache),
    )
}

/// Build inside an explicit [`contract::CompileSession`] so `exact dev` reuses Layer 1
/// parsed-file, design, and static-data caches across rebuilds (`LLP 1243.003` D2/D3).
pub fn build_in_session(
    options: &Build,
    session: &mut contract::CompileSession,
    measure: Measure,
) -> Envelope {
    build_cached(options, session, measure, None)
}

fn build_cached(
    options: &Build,
    session: &mut contract::CompileSession,
    measure: Measure,
    mut cache: Option<&mut DevCache>,
) -> Envelope {
    let mut census = census::Census::default();
    if let Some(cache) = &mut cache {
        census.asset_cache = Some(std::mem::take(&mut cache.assets));
        census.app_bundle = Some(std::mem::take(&mut cache.app_bundle));
        census.app_code = Some(std::mem::take(&mut cache.app_code));
        census.surfaces = crate::world::Compiler::new(cache.surfaces);
    }
    let prof = std::env::var_os("EXACT_DEV_PROFILE").is_some();
    let start = Instant::now();
    let prev_plan_hits = session.cache_stats().plan_hits;
    let compiled;
    let mut compiled_ref: Option<&Compiled> = None;
    let checked = match options.app.canonicalize() {
        Ok(app)
            if options
                .fragment
                .as_ref()
                .is_none_or(|id| crate::static_pages::valid_root(id)) =>
        {
            let entry = app.join("app.contract");
            match session.compile_path_mapped_with_omissions(&entry, options.development) {
                Ok(pair) => {
                    compiled = pair;
                    compiled_ref = Some(&compiled);
                    Ok(Some(&compiled))
                }
                Err(errors) => Err(errors
                    .into_iter()
                    .map(|error| {
                        crate::diagnostic::compiler_refusal(error, &entry, &app, Some(session))
                    })
                    .collect()),
            }
        }
        _ => Ok(None),
    };
    let plan_reused = session.cache_stats().plan_hits > prev_plan_hits;
    if prof {
        eprintln!("[exact-profile] web.contract_compile (plan_reused={plan_reused}): {:.1}ms", start.elapsed().as_secs_f64() * 1000.0);
    }
    if options.development && plan_reused {
        if let (Some(cache), Some((plan, _))) = (cache.as_deref_mut(), compiled_ref) {
            if let Some(prev) = &cache.last_ts_fast {
                use sha2::{Digest, Sha256};
                let sha: [u8; 32] = Sha256::digest(plan.encode()).into();
                if sha == prev.plan_bytes_sha256
                    && prev.out.join("index.html").is_file()
                    && prev.out.join("exact-app-modules").is_dir()
                {
                    if let Ok(app_dir) = options.app.canonicalize() {
                        let mut app_bundle = census.app_bundle.take().unwrap_or_default();
                        let bundled = crate::app_data::types::required(&app_dir).and_then(|tools| {
                            exact_js_ts_build::bundle_app_sources(
                                &tools,
                                &app_dir,
                                &prev.app_id,
                                &prev.settings,
                                &prev.api_bases,
                                &prev.contract_dts,
                                &prev.names,
                                &[
                                    (prev.file_picker, "pickFiles"),
                                    (prev.save_file, "saveFile"),
                                    (prev.shares_files, "shareFiles"),
                                ]
                                .into_iter()
                                .filter_map(|(used, name)| used.then_some(name))
                                .collect::<Vec<_>>(),
                                prev.account.then_some(exact_js_ts_build::Factory::Login),
                                None,
                                Some(&mut app_bundle),
                                |path| session.record_input_lookup(path),
                            )
                        });
                        if let Ok(files) = bundled {
                            if copy_dev_gen_without_modules(&prev.out, &options.out).is_ok()
                                && write_app_modules(&options.out, &files).is_ok()
                            {
                                cache.assets = census.asset_cache.unwrap_or_default();
                                cache.app_bundle = app_bundle;
                                if let Some(prev_mut) = cache.last_ts_fast.as_mut() {
                                    prev_mut.out = options.out.clone();
                                }
                                spawn_ios_emit(options, &app_dir);
                                return Envelope::new(
                                    Some("build"),
                                    Outcome::new(
                                        json!({"fast_ts": true}),
                                        "dev fast TS rebuild\n",
                                    ),
                                    Receipt {
                                        tool: "exact-static-web".into(),
                                        version: env!("CARGO_PKG_VERSION").into(),
                                        argv: Vec::new(),
                                        input: json!({
                                            "app": options.app,
                                            "out": options.out,
                                            "dev": options.development,
                                            "fast_ts": true,
                                        }),
                                        elapsed_ms: 0,
                                    },
                                    false,
                                );
                            }
                        }
                        census.app_bundle = Some(app_bundle);
                    }
                }
            }
        }
    }
    let t_prep = prof.then(Instant::now);
    let prepared = match checked {
        Ok(checked) => prepare_for(
            options,
            &mut census,
            None,
            ColdEntries::Automatic,
            drawing::Transport::Worker,
            checked,
            Some(session),
            &mut Path::canonicalize,
        ),
        Err(errors) => Err(errors),
    };
    if let Some(t) = t_prep {
        eprintln!("[exact-profile] web.prepare_for: {:.1}ms", t.elapsed().as_secs_f64() * 1000.0);
    }
    let t_pub = prof.then(Instant::now);
    let result = publish(options, &mut census, measure, start, prepared);
    if let Some(t) = t_pub {
        eprintln!("[exact-profile] web.publish_disk: {:.1}ms (total {:.1}ms)", t.elapsed().as_secs_f64() * 1000.0, start.elapsed().as_secs_f64() * 1000.0);
    }
    if let Some(cache) = cache {
        cache.app_code = census.app_code.unwrap_or_default();
        if result.exit_code == 0 {
            cache.assets = census.asset_cache.unwrap_or_default();
            cache.app_bundle = census.app_bundle.unwrap_or_default();
            if options.development {
                if let Some((plan, map)) = compiled_ref {
                    if let (Ok((contract_dts, names)), Ok(settings)) = (
                        crate::app_data::types::signatures(plan, map),
                        map.app_settings(),
                    ) {
                        use sha2::{Digest, Sha256};
                        let plan_bytes_sha256: [u8; 32] = Sha256::digest(plan.encode()).into();
                        let web_plan = crate::plan::Plan::new(plan);
                        let file_drop = web_plan.view_handlers().any(|h| {
                            h.event == exact_plan::EventKind::Drop
                                && web_plan.action(h.action).params.len > h.args.len
                        });
                        let file_picker = file_drop
                            || web_plan.view_nodes().any(|(site, node)| {
                                node.node_type == exact_kernel_style::NodeType::Control as u8
                                    && crate::projection::props::literal(
                                        &web_plan,
                                        site,
                                        exact_kernel_style::PropId::Type,
                                    )
                                    .as_deref()
                                        == Some("file")
                            });
                        cache.last_ts_fast = Some(LastTsFast {
                            out: options.out.clone(),
                            plan_bytes_sha256,
                            app_id: census.app_id.clone().unwrap_or_default(),
                            settings,
                            api_bases: map.api_bases().clone(),
                            contract_dts,
                            names,
                            file_picker: file_picker
                                || web_plan
                                    .view_handlers()
                                    .any(|h| web_plan.reads_paste_files(&h)),
                            save_file: crate::commands::reaches_command(&web_plan, "saveFile"),
                            shares_files: crate::outbound::shares_files(&web_plan),
                            account: crate::admission::auth::declared(&web_plan),
                        });
                    }
                }
            }
        }
    }
    if options.development && result.exit_code == 0 && dev_ios_emit_enabled() {
        if let Ok(app_dir) = options.app.canonicalize() {
            spawn_ios_emit(options, &app_dir);
        }
    }
    result
}

fn copy_dev_gen_without_modules(src: &Path, dst: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dst)?;
    for entry in std::fs::read_dir(src)? {
        let entry = entry?;
        if entry.file_name() == "exact-app-modules" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(entry.file_name());
        let meta = entry.metadata()?;
        if meta.is_dir() {
            copy_dev_gen_without_modules(&from, &to)?;
        } else if meta.is_file() {
            if std::fs::hard_link(&from, &to).is_err() {
                std::fs::copy(&from, &to)?;
            }
        }
    }
    Ok(())
}

fn write_app_modules(out: &Path, files: &BTreeMap<String, Vec<u8>>) -> std::io::Result<()> {
    let root = out.join("exact-app-modules");
    std::fs::create_dir_all(&root)?;
    for (name, bytes) in files {
        let target = root.join(name);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(target, bytes)?;
    }
    Ok(())
}

fn spawn_ios_emit(options: &Build, app_dir: &Path) {
    if !dev_ios_emit_enabled() {
        return;
    }
    spawn_ios_emit_for_dir(app_dir, &options.out);
}

pub fn spawn_ios_emit_for_dir(app_dir: &Path, out: &Path) {
    if out.join("ios.ready").is_file() {
        return;
    }
    let Ok(app_dir) = app_dir.canonicalize() else {
        return;
    };
    let out = out.to_owned();
    {
        let mut active = dev_ios_emit_active().lock().unwrap_or_else(|e| e.into_inner());
        if !active.insert(out.clone()) {
            return;
        }
    }
    std::thread::spawn(move || {
        struct ActiveGuard(PathBuf);
        impl Drop for ActiveGuard {
            fn drop(&mut self) {
                if let Ok(mut active) = dev_ios_emit_active().lock() {
                    active.remove(&self.0);
                }
            }
        }
        let _guard = ActiveGuard(out.clone());
        let mut session = contract::CompileSession::new();
        let entry = app_dir.join("app.contract");
        match session.compile_path_ported_for_target(&entry, "ios") {
            Ok(contract::PortCompiled::Ordinary(mut ios_plan, ios_map)) => {
                ios_map.select_native_scroll_views(&mut ios_plan, "ios", |_, _| ());
                let tmp_plan = out.join("ios.plan.tmp");
                if std::fs::write(&tmp_plan, ios_plan.encode()).is_ok() {
                    let _ = std::fs::rename(&tmp_plan, out.join("ios.plan"));
                }
                let sources = exact_core_plan::app_sources(&ios_plan);
                if !sources.is_empty() && app_dir.join("app.ts").is_file() {
                    if let Ok(Some(declarations)) =
                        ios_map.publication_declarations(&ios_plan, true, false)
                    {
                        let expected = exact_core_plan::app_sources(
                            declarations.widget_sources.as_ref().unwrap_or(&ios_plan),
                        );
                        if let Ok(settings) = ios_map.app_settings() {
                            let env = exact_js_ts_build::PublicEnv::for_app(
                                settings,
                                ios_map.api_bases().keys().cloned(),
                            );
                            let actor = ios_map
                                .admitted_manifest()
                                .map(|(m, _)| m.data_actor())
                                .unwrap_or_default();
                            match exact_js_ts_build::calls::compile_app(
                                &app_dir,
                                &declarations.text,
                                &expected,
                                false,
                                &env,
                                &actor,
                            ) {
                                Ok(ibc) => {
                                    let tmp_ibc = out.join("ios.ibc.tmp");
                                    if std::fs::write(&tmp_ibc, ibc).is_ok() {
                                        let _ = std::fs::rename(&tmp_ibc, out.join("ios.ibc"));
                                    }
                                }
                                Err(err) => {
                                    eprintln!("exact dev: skipped ios.ibc ({err})");
                                }
                            }
                        }
                    }
                }
                let _ = std::fs::write(out.join("ios.ready"), b"1");
            }
            Ok(_) => {}
            Err(errs) => {
                eprintln!("exact dev: skipped ios.plan ({} errors)", errs.len());
            }
        }
    });
}

/// Build a recorded publication with explicit measurement policy (`LLP 1243.001` D1).
pub fn build_recorded_with_measure(
    options: &Build,
    recording: Option<&build_record::Recording<'_>>,
    measure: Measure,
) -> Envelope {
    build_for(
        options,
        recording,
        ColdEntries::Automatic,
        drawing::Transport::Worker,
        measure,
        &mut Default::default(),
    )
}

pub fn build_with_cold_entries(options: &Build, cold_entries: ColdEntries) -> Envelope {
    build_for(
        options,
        None,
        cold_entries,
        drawing::Transport::Worker,
        Measure::ExactBrotli,
        &mut Default::default(),
    )
}

pub fn build_recorded(
    options: &Build,
    recording: Option<&build_record::Recording<'_>>,
) -> Envelope {
    build_recorded_with_measure(options, recording, Measure::ExactBrotli)
}

/// Builds the page-thread comparison publication for the drawer lab.
#[doc(hidden)]
pub fn build_with_page_drawer_for_lab(options: &Build) -> Envelope {
    build_for(
        options,
        None,
        ColdEntries::Automatic,
        drawing::Transport::PageTrial,
        Measure::ExactBrotli,
        &mut Default::default(),
    )
}

pub(crate) fn build_for(
    options: &Build,
    recording: Option<&build_record::Recording<'_>>,
    cold_entries: ColdEntries,
    drawing_transport: drawing::Transport,
    measure: Measure,
    census: &mut census::Census,
) -> Envelope {
    let start = Instant::now();
    census.offline = true;
    census.surfaces = crate::world::Compiler::new(recording.and_then(|r| r.surfaces));
    let prepared = prepare_for(
        options,
        census,
        recording,
        cold_entries,
        drawing_transport,
        None,
        None,
        &mut Path::canonicalize,
    );
    publish(options, census, measure, start, prepared)
}

fn publish(
    options: &Build,
    census: &mut census::Census,
    measure: Measure,
    start: Instant,
    prepared: Result<crate::Prepared, Vec<exact_diag::Diagnostic>>,
) -> Envelope {
    let (outcome, hash, wasm) = match prepared {
        Ok(mut prepared) => {
            #[cfg(test)]
            crate::unbound_tests::check(&prepared.files);
            let published = output::emit_plan(&options.out, &prepared.plan).and_then(|()| {
                output::publish_recorded(
                    &options.out,
                    prepared.files,
                    prepared.receipt,
                    &mut prepared.assets,
                    measure,
                )
            });
            match published {
                Ok(mut outcome) => {
                    if census.asset_cache.is_some() || census.paint.is_some() {
                        census.asset_cache = Some(std::sync::Arc::new(prepared.assets));
                    }
                    outcome.result["closure"] = prepared.closure;
                    if let Some(maps) = prepared.app_source_maps {
                        outcome.result["app_source_maps"] =
                            serde_json::Value::Object(maps.into_iter().collect());
                    }
                    for warning in &prepared.warnings {
                        if warning.id == crate::app_data::types::SKIPPED.name {
                            outcome
                                .text
                                .push_str(&format!("\nwarning: {}", warning.message));
                        }
                    }
                    outcome.findings = prepared.warnings;
                    if !prepared.control_needs.is_empty() {
                        outcome.text += &control::large_presses::notes(
                            prepared.control_needs.iter().filter_map(|(file, needs)| {
                                Some((file.as_str(), needs.early_presses.as_ref()?))
                            }),
                        );
                        outcome.text +=
                            &control::admission::notes(prepared.control_needs.iter().filter_map(
                                |(file, needs)| Some((file.as_str(), needs.early_input.as_ref()?)),
                            ));
                        outcome.result["control_needs"] = json!(prepared.control_needs);
                    }
                    if !prepared.layout_warnings.is_empty() {
                        for warning in &prepared.layout_warnings {
                            outcome.text.push_str(&format!("\nwarning: {warning}"));
                        }
                        outcome.result["layout_warnings"] = json!(prepared.layout_warnings);
                    }
                    if !prepared.static_route_reasons.is_empty() {
                        outcome.result["static_route_reasons"] =
                            json!(prepared.static_route_reasons);
                    }
                    if let Some(loading) = &prepared.route_loading {
                        let carried: Vec<&str> = loading.carried().collect();
                        if !carried.is_empty() {
                            outcome.text.push_str(&format!(
                                "\nOther pages carry the views of: {}. See route_loading in --json",
                                carried.join(", ")
                            ));
                        }
                        outcome.result["route_loading"] = json!(loading);
                    }
                    list_hint::attach(&mut outcome.result, &prepared.long_list_hints);
                    if let Some(regions) = prepared.regions {
                        outcome.result["regions"] = regions;
                    }
                    if let Some(policies) = prepared.head_policies {
                        outcome.result["head_policies"] = policies;
                    }
                    if prepared.local_workers {
                        outcome.result["local_workers"] = true.into();
                    }
                    if let Some((policies, worker)) = prepared.reader_policies {
                        if let Some(name) = worker {
                            outcome.result["reader_worker"] = name.into();
                        }
                        outcome.result["reader_policies"] = policies;
                    }
                    if !prepared.statuses.is_empty() {
                        outcome.result["statuses"] = json!(prepared.statuses);
                    }
                    if !prepared.enumerated_urls.is_empty() {
                        outcome.result["enumerated_urls"] = json!(prepared.enumerated_urls);
                    }
                    if let Some(witness) = prepared.lowering_witness {
                        outcome.result["lowering_witness"] = json!(witness);
                    }
                    (
                        outcome,
                        Some(prepared.inputs_sha256),
                        prepared.app_data_wasm_sha256,
                    )
                }
                Err(d) => (
                    Outcome::refused(vec![*d]),
                    Some(prepared.inputs_sha256),
                    None,
                ),
            }
        }
        Err(d) => (Outcome::refused(d), None, None),
    };
    let mut outcome = outcome;
    if outcome
        .findings
        .iter()
        .any(|d| d.severity == exact_diag::Severity::Error)
    {
        let mut counts = BTreeMap::<&str, usize>::new();
        for finding in &outcome.findings {
            *counts.entry(&finding.id).or_default() += 1;
        }
        outcome.text = counts
            .into_iter()
            .map(|(name, count)| format!("{name}: {count}"))
            .collect::<Vec<_>>()
            .join("; ");
    }
    let absent = control::admission::absent();
    control::admission::mark(&mut outcome.text, &mut outcome.result, absent);
    let mut input = json!({
        "app": options.app, "out": options.out, "dev": options.development,
        "fragment": options.fragment, "inputs_sha256": hash,
    });
    if let Some(digest) = wasm {
        input[app_data::WASM_DIGEST] = json!(digest);
    }
    Envelope::new(
        Some("build"),
        outcome,
        Receipt {
            tool: "exact-static-web".into(),
            version: env!("CARGO_PKG_VERSION").into(),
            argv: Vec::new(),
            input,
            elapsed_ms: start.elapsed().as_millis() as u64,
        },
        false,
    )
}

#[cfg(test)]
pub(super) fn compile_publication(
    entry: &Path,
    census: &mut census::Census,
) -> Result<(exact_plan::Plan, contract::SourceMap), Vec<contract::CompileError>> {
    compile_publication_warned(entry, census, None).map(|(source, _)| source)
}

pub(super) fn compile_publication_warned(
    entry: &Path,
    census: &mut census::Census,
    session: Option<&mut contract::CompileSession>,
) -> Result<(Compiled, Vec<String>), Vec<contract::CompileError>> {
    let development = census.development;
    #[cfg(test)]
    let development = development || census.seed_release_omissions;
    let mut lowered_warnings = Vec::new();
    let source = match session.or(census.compile_session.as_mut()) {
        Some(session) => session.compile_path_mapped_with_omissions_and_warnings(
            entry,
            development,
            &mut lowered_warnings,
        )?,
        None => contract::compile_path_mapped_with_omissions_and_warnings(
            entry,
            development,
            &mut lowered_warnings,
        )?,
    };
    let file = entry
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("app.contract");
    let (layout, others): (Vec<_>, Vec<_>) = lowered_warnings.into_iter().partition(|w| {
        matches!(
            w.id.as_str(),
            "lower-width-padding" | "lower-visible-ellipsis"
        )
    });
    let mut layout_warnings: Vec<_> = layout
        .into_iter()
        .map(|w| {
            format!(
                "{file}:{}:{}: [{}] {}",
                w.span.line, w.span.col, w.id, w.message
            )
        })
        .collect();
    if !others.is_empty() {
        let (n, s) = (others.len(), if others.len() == 1 { "" } else { "s" });
        layout_warnings.push(format!(
            "run `exact check web` to read {n} compiler warning{s}"
        ));
    }
    #[cfg(test)]
    {
        census.omitted_records += source.1.omitted_style_record_count();
    }
    Ok((source, layout_warnings))
}

#[cfg(test)]
#[path = "build_entry_tests.rs"]
mod tests;
