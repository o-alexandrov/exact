//! TypeScript bindings in the private build snapshot. A type-only import
//! needs the declarations without linking an adapter or a runtime hook.

use crate::{bundle_error, BuildError};
use exact_module_schema::codegen::{declared_ids, id_type, typescript_id};
use exact_module_schema::{FieldDecl, ModuleSchema, TypeRef};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

mod bytes;
mod standard;

pub(super) use standard::generated;

pub(super) const BRIDGE: &str = "node_modules/local/_bridge.ts";
/// The bundle exports it only if a call to a module is left in the code.
pub(super) const PUMP: &str = "__exactLocalPump";
pub(super) const REEXPORT: &str = "\nexport { __exactLocalPump } from 'local/_bridge';\n";

pub(super) fn binding(path: &str) -> bool {
    path != BRIDGE
        && path
            .strip_prefix("node_modules/")
            .and_then(|path| path.strip_suffix(".ts"))
            .is_some_and(generated)
}

pub(super) fn enabled(stage: &Path) -> bool {
    stage.join(BRIDGE).is_file()
}

pub(super) fn ensure_bridge(stage: &Path) -> Result<(), BuildError> {
    let bridge = stage.join(BRIDGE);
    if !bridge.is_file() {
        if let Some(parent) = bridge.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&bridge, format!("{BRIDGE_TS}{CODEC}"))?;
    }
    Ok(())
}

pub(super) fn stage(
    app: &Path,
    stage: &Path,
    id: &str,
    runtime: bool,
    mut digests: Option<&mut BTreeMap<PathBuf, [u8; 32]>>,
) -> Result<(), BuildError> {
    let schema = standard::interface(app, id).map_err(bundle_error)?;
    let mut write = |rel: PathBuf, text: String| -> std::io::Result<()> {
        let file = stage.join(&rel);
        fs::create_dir_all(file.parent().expect("a package import has a scope"))?;
        fs::write(file, &text)?;
        if let Some(map) = &mut digests {
            map.insert(rel, Sha256::digest(text.as_bytes()).into());
        }
        Ok(())
    };
    if runtime {
        write(BRIDGE.into(), format!("{BRIDGE_TS}{CODEC}"))?;
    }
    write(
        format!("node_modules/{id}.ts").into(),
        module(&schema, runtime, true),
    )?;
    Ok(())
}

/// The TypeScript module behind an import. A native call crosses as JSON,
/// where `encode` turns bytes into text.
fn module(schema: &ModuleSchema, runtime: bool, encode: bool) -> String {
    let id = &schema.package_id;
    let mut text = String::new();
    let mut codec = bytes::Conversions::new(schema, encode);
    if runtime {
        text.push_str("import {invoke as $invoke} from '../local/_bridge';\n");
        if schema.operations.iter().any(|op| codec.carries(op)) {
            text.push_str("import {exchange as $exchange,encodeBytes as $encodeBytes,decodeBytes as $decodeBytes} from '../local/_bridge';\n");
        }
    }
    for entity in declared_ids(schema) {
        writeln!(text, "{}", typescript_id(entity)).unwrap();
    }
    for shape in &schema.shapes {
        writeln!(
            text,
            "export interface {} {{ {} }}",
            shape.name,
            fields(&shape.fields)
        )
        .unwrap();
    }
    for e in &schema.enums {
        let members = e
            .members
            .iter()
            .map(|m| format!("{m:?}"))
            .collect::<Vec<_>>()
            .join(" | ");
        writeln!(text, "export type {} = {members};", e.name).unwrap();
    }
    if runtime {
        for op in schema.operations.iter().filter(|op| !op.read_only) {
            let (withheld, offered): (Vec<_>, Vec<_>) =
                (op.args.iter().cloned()).partition(|f| standard::contract_only(id, &f.name));
            let args = if op.args.is_empty() {
                String::new()
            } else {
                format!("options: {{ {} }}", fields(&offered))
            };
            let name = &op.name;
            let reply = ty(&op.result);
            let options = match (op.args.is_empty(), encode) {
                (false, false) => "options".to_owned(),
                _ => codec.args(&offered),
            };
            // The wire names every option.
            let options = withheld.iter().fold(options, |options, f| {
                format!("{{...{options},{}:null}}", f.name)
            });
            let call = if codec.carries(op) {
                format!("$exchange('{id}#{name}',()=>({options}))")
            } else {
                format!("$invoke('{id}#{name}',{options})")
            };
            let body = codec.reply(&op.result, call);
            writeln!(
                text,
                "function _{name}({args}): Promise<{reply}> {{ return {body}; }}"
            )
            .unwrap();
            writeln!(text, "export {{ _{name} as {name} }};").unwrap();
        }
        codec.emit(schema, &mut text);
    }
    text
}

fn fields(args: &[FieldDecl]) -> String {
    args.iter()
        .map(|f| {
            format!(
                "{}{}: {}",
                f.name,
                if f.optional { "?" } else { "" },
                ty(bytes::present(f))
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn ty(t: &TypeRef) -> String {
    match t {
        TypeRef::Unit => "void".into(),
        TypeRef::Bool => "boolean".into(),
        TypeRef::Int { .. } | TypeRef::Float { .. } | TypeRef::Handle { .. } => "number".into(),
        TypeRef::Id { entity } => id_type(entity).to_string(),
        TypeRef::String { .. } => "string".into(),
        TypeRef::Bytes { .. } => "Uint8Array".into(),
        TypeRef::Option { inner } => format!("{} | null", ty(inner)),
        TypeRef::List { item, .. } => format!("Array<{}>", ty(item)),
        TypeRef::Named { name } => name.clone(),
    }
}

// This module lives in the call's realm. The carrier pumps only when the
// exported promise is pending and parks that realm between completions.
const BRIDGE_TS: &str = r#"
import { fetch as __exactHttpFetch } from "exact:http";
declare function __exact_turn_host(op:string, value:any): any;
const pending = new Map<string, [(v:any)=>void, (error:Error)=>void]>();
export function invoke(op:string, args:unknown):Promise<any> {
    return new Promise((resolve,reject) => {
        const id=__exact_turn_host(op,JSON.stringify(args));
        pending.set(id,[resolve,reject]);
    });
}
const g = globalThis as any;
if (typeof g.exactHost !== "function") {
    g.exactHost = () => "native";
}
if (typeof g.localStorage === "undefined") {
    g.localStorage = {
        getItem(k: string) {
            const v = __exact_turn_host("storage_get", String(k));
            return v === "" ? null : v.slice(1);
        },
        setItem(k: string, v: string) {
            __exact_turn_host("storage_set", String(k) + "\0" + String(v));
        },
        removeItem(k: string) {
            __exact_turn_host("storage_remove", String(k));
        },
    };
}
if (typeof g.sessionStorage === "undefined") {
    g.sessionStorage = {
        getItem(k: string) {
            const v = __exact_turn_host("mem_get", String(k));
            return v === "" ? null : v.slice(1);
        },
        setItem(k: string, v: string) {
            __exact_turn_host("mem_set", String(k) + "\0" + String(v));
        },
        removeItem(k: string) {
            __exact_turn_host("mem_remove", String(k));
        },
    };
    g.__exactMemKeys = (prefix: string) => {
        const raw = __exact_turn_host("mem_keys", String(prefix || ""));
        return raw === "" ? [] : raw.split("\0");
    };
}
if (typeof g.Intl === "undefined") {
    const currencySymbol = (cur?: string) => {
        const c = String(cur || "USD").toUpperCase();
        if (c === "USD") return "$";
        if (c === "EUR") return "€";
        if (c === "GBP") return "£";
        if (c === "JPY" || c === "CNY") return "¥";
        if (c === "KRW") return "₩";
        return c + " ";
    };
    class SimpleNumberFormat {
        opts: any;
        constructor(_locales?: any, opts?: any) { this.opts = opts || {}; }
        format(n: number) {
            const v = Number(n);
            if (!Number.isFinite(v)) return String(v);
            const minF = this.opts.minimumFractionDigits ?? (this.opts.style === "currency" ? 2 : 0);
            const maxF = this.opts.maximumFractionDigits ?? (this.opts.style === "currency" ? 2 : 3);
            const fixed = v.toFixed(Math.max(minF, Math.min(maxF, minF === maxF ? minF : maxF)));
            const parts = fixed.split(".");
            const intPart = parts[0].replace(/\B(?=(\d{3})+(?!\d))/g, ",");
            const frac = parts[1] && Number(parts[1]) !== 0 ? "." + parts[1].replace(/0+$/, "") : (minF > 0 && parts[1] ? "." + parts[1].slice(0, minF) : "");
            const num = intPart + frac;
            if (this.opts.style === "currency") return currencySymbol(this.opts.currency) + num;
            if (this.opts.style === "percent") return Math.round(v * 100) + "%";
            return num;
        }
        formatToParts(n: number) { return [{ type: "literal", value: this.format(n) }]; }
        resolvedOptions() { return { locale: "en-US", ...this.opts }; }
    }
    class SimpleDateTimeFormat {
        opts: any;
        constructor(_locales?: any, opts?: any) { this.opts = opts || {}; }
        format(d: any) {
            const dt = d instanceof Date ? d : new Date(d);
            if (Number.isNaN(dt.getTime())) return "";
            return dt.toISOString().slice(0, 10);
        }
        formatRange(a: any, b: any) { return this.format(a) + " – " + this.format(b); }
        resolvedOptions() { return { locale: "en-US", timeZone: "UTC", ...this.opts }; }
    }
    class SimpleLocale {
        baseName: string;
        language: string;
        region: string | undefined;
        constructor(tag: string) {
            this.baseName = String(tag || "en-US");
            const parts = this.baseName.split(/[-_]/);
            this.language = (parts[0] || "en").toLowerCase();
            const reg = parts.find((p, i) => i > 0 && p.length === 2);
            this.region = reg ? reg.toUpperCase() : undefined;
        }
        maximize() { return this; }
        toString() { return this.baseName; }
    }
    class SimpleDisplayNames {
        of(code: string) { return String(code); }
    }
    class SimpleCollator {
        compare(a: string, b: string) { return a < b ? -1 : a > b ? 1 : 0; }
    }
    class SimplePluralRules {
        select(n: number) { return n === 1 ? "one" : "other"; }
    }
    g.Intl = {
        NumberFormat: SimpleNumberFormat,
        DateTimeFormat: SimpleDateTimeFormat,
        Locale: SimpleLocale,
        DisplayNames: SimpleDisplayNames,
        Collator: SimpleCollator,
        PluralRules: SimplePluralRules,
    };
}
if (typeof g.setTimeout !== "function") {
    g.setTimeout = (fn: () => void) => {
        Promise.resolve().then(fn);
        return 0;
    };
    g.clearTimeout = () => {};
}
if (typeof g.atob !== "function") {
    const ALPHA = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    g.atob = (input: string) => {
        const clean = String(input).replace(/[\s=]+/g, "");
        let out = "";
        for (let i = 0; i < clean.length; i += 4) {
            const a = ALPHA.indexOf(clean[i] || "A");
            const b = ALPHA.indexOf(clean[i + 1] || "A");
            const c = i + 2 < clean.length ? ALPHA.indexOf(clean[i + 2]) : -1;
            const d = i + 3 < clean.length ? ALPHA.indexOf(clean[i + 3]) : -1;
            const n = (a << 18) | (b << 12) | ((c < 0 ? 0 : c) << 6) | (d < 0 ? 0 : d);
            out += String.fromCharCode((n >> 16) & 255);
            if (c >= 0) out += String.fromCharCode((n >> 8) & 255);
            if (d >= 0) out += String.fromCharCode(n & 255);
        }
        return out;
    };
    g.btoa = (input: string) => {
        const s = String(input);
        let out = "";
        for (let i = 0; i < s.length; i += 3) {
            const a = s.charCodeAt(i);
            const b = i + 1 < s.length ? s.charCodeAt(i + 1) : -1;
            const c = i + 2 < s.length ? s.charCodeAt(i + 2) : -1;
            out += ALPHA[a >> 2];
            out += ALPHA[((a & 3) << 4) | (b < 0 ? 0 : b >> 4)];
            out += b < 0 ? "=" : ALPHA[((b & 15) << 2) | (c < 0 ? 0 : c >> 6)];
            out += c < 0 ? "=" : ALPHA[c & 63];
        }
        return out;
    };
}
if (typeof g.fetch !== "function") {
    const decoder = new TextDecoder();
    class NativeResponse {
        status: number;
        statusText: string;
        ok: boolean;
        url: string;
        headers: any;
        exactBodyTo: string | undefined;
        private _buf: ArrayBuffer;
        constructor(raw: any, url: string) {
            this.status = Number(raw?.status ?? 0);
            this.statusText = "";
            this.ok = this.status >= 200 && this.status < 300;
            this.url = url;
            this.exactBodyTo = typeof raw?.exactBodyTo === "string" ? raw.exactBodyTo : undefined;
            this._buf = raw?.body instanceof ArrayBuffer ? raw.body : new ArrayBuffer(0);
            const hdrObj = raw?.headers && typeof raw.headers === "object" ? raw.headers : {};
            const setCookies: string[] = Array.isArray(raw?.setCookies) ? raw.setCookies.map(String) : [];
            const pairs: [string, string][] = [];
            for (const k of Object.keys(hdrObj)) {
                const v = hdrObj[k];
                if (v === undefined) continue;
                if (k.toLowerCase() === "set-cookie" && setCookies.length > 0) continue;
                pairs.push([k, String(v)]);
            }
            for (const c of setCookies) pairs.push(["set-cookie", c]);
            const base = typeof g.Headers === "function" ? new g.Headers(pairs) : {
                get(k: string) {
                    const v = hdrObj[String(k).toLowerCase()];
                    return v === undefined ? null : String(v);
                },
                has(k: string) {
                    return hdrObj[String(k).toLowerCase()] !== undefined;
                },
                getSetCookie() {
                    return setCookies.slice();
                },
            };
            this.headers = base;
        }
        arrayBuffer() { return Promise.resolve(this._buf); }
        text() { return Promise.resolve(decoder.decode(new Uint8Array(this._buf))); }
        json() { return this.text().then((t) => JSON.parse(t)); }
        clone() { return this; }
    }
    g.Response = NativeResponse;
    g.fetch = (input: any, init?: any) => {
        const url = String(input && typeof input === "object" && "url" in input ? input.url : input);
        const opts: any = { method: String(init?.method ?? "GET").toUpperCase() };
        if (init?.headers) {
            const h: Record<string, string> = {};
            if (typeof init.headers.forEach === "function") {
                init.headers.forEach((v: string, k: string) => { h[String(k)] = String(v); });
            } else if (Array.isArray(init.headers)) {
                for (const p of init.headers) if (Array.isArray(p) && p.length >= 2) h[String(p[0])] = String(p[1]);
            } else if (typeof init.headers === "object") {
                for (const k of Object.keys(init.headers)) h[k] = String(init.headers[k]);
            }
            opts.headers = h;
        }
        if (typeof init?.exactBodyTo === "string") {
            opts.exactBodyTo = init.exactBodyTo;
        }
        if (init?.exactBodyFrom != null) {
            opts.exactBodyFrom = init.exactBodyFrom;
        } else if (init?.body != null) {
            opts.body = typeof init.body === "string" || init.body instanceof ArrayBuffer || ArrayBuffer.isView(init.body)
                ? init.body
                : String(init.body);
        }
        return Promise.resolve().then(() => {
            if (typeof init?.exactStream === "function") {
                try {
                    const resp = new NativeResponse(__exactHttpFetch(url, opts), url);
                    return init.exactStream({ type: "load", status: resp.status });
                } catch (err) {
                    return init.exactStream({ type: "error", error: err });
                }
            }
            return new NativeResponse(__exactHttpFetch(url, opts), url);
        });
    };
}
export function __exactLocalPump():boolean {
    const result=__exact_turn_host("poll","");
    if (!result) return false;
    const split=result.indexOf(":");
    const id=result.slice(0,split);
    const pair=pending.get(id)!;
    pending.delete(id);
    const payload=result.slice(split+2);
    const kind=result.charAt(split+1);
    if(kind=="+") pair[0](JSON.parse(payload));
    else if(kind=="!") {
        const space=payload.indexOf(" ");
        const error:Error & {code?:string}=new Error(payload.slice(space+1));
        error.code=payload.slice(0,space);
        pair[1](error);
    } else pair[1](new Error(payload));
    return true;
}
// A host that takes arrays keeps each one beside the text, which then holds its place. Encoding
// a call and decoding its reply end before another call or reply can start.
let beside=false;
export function exchange(op:string, args:()=>unknown):Promise<any> {
    try { __exact_turn_host("@open",""); beside=true; } catch { beside=false; }
    return new Promise((resolve,reject) => {
        let text;
        try {
            text=JSON.stringify(args());
            if (text===undefined) throw new TypeError("expected module arguments");
        } catch (error) {
            if (beside) __exact_turn_host("@discard","");
            throw error;
        }
        pending.set(__exact_turn_host(op,text),[resolve,reject]);
    });
}
"#;

const CODEC: &str = r#"
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
export function encodeBytes(bytes:Uint8Array):string {
    if (!(bytes instanceof Uint8Array)) throw new TypeError("expected Uint8Array");
    return beside ? __exact_turn_host("@give",bytes) : base64(bytes);
}
function base64(bytes:Uint8Array):string {
    let value=0,bits=0;
    const chars:string[]=[];
    for(const b of bytes) {
        value=(value<<8)|b;
        bits+=8;
        while(bits>=6) {
            bits-=6;
            chars.push(alphabet.charAt((value>>>bits)&63));
        }
    }
    if(bits) chars.push(alphabet.charAt((value<<(6-bits))&63));
    while(chars.length%4) chars.push("=");
    return chars.join("");
}
export function decodeBytes(text:string):Uint8Array {
    if (beside && text.startsWith("@")) return new Uint8Array(__exact_turn_host("@take",text));
    if (typeof text!=="string" || text.length%4) throw new TypeError("invalid base64");
    const bytes:number[]=[];
    let value=0,bits=0;
    for (const c of text) {
        if (c==="=") break;
        const n=alphabet.indexOf(c);
        if (n<0) throw new TypeError("invalid base64");
        value=(value<<6)|n;
        bits+=6;
        if(bits>=8) {
            bits-=8;
            bytes.push((value>>>bits)&255);
        }
    }
    const result=new Uint8Array(bytes);
    if (base64(result)!==text) throw new TypeError("invalid base64");
    return result;
}
"#;

const WEB_BRIDGE_TS: &str = r##"
declare function __exact_turn_host(op:string, value:any): any;
const beside=false;
export function invoke(op:string,args:unknown) {
    const i=op.indexOf("#"), id=op.slice(0,i);
    // The page names a standard package without its scope.
    const reply=__exactNativeCall(id.replace("@exact/",""),op.slice(i+1),args);
    if(!id.startsWith("@exact/")) return reply;
    // A standard adapter can report a refusal as an error record.
    return reply.then((value:any) => {
        if(typeof value?.error==="string") throw Object.assign(new Error(value.error),{code:value.error});
        return value;
    });
}
export function exchange(op:string,args:()=>unknown) {
    return invoke(op,args());
}
"##;

/// Bind a graph of admitted browser modules to a particular app root.
/// The generated module factory closes over its host when the root loads the
/// app. Multiple roots may import the same hashed asset concurrently.
pub fn bundle_local_esm(
    tools: &crate::Tools,
    req: &crate::BuildRequest<'_>,
    modules: &[&str],
    maps: Option<&mut Vec<crate::SourceMap>>,
) -> Result<String, BuildError> {
    let mut snapshot = crate::snapshot::copy(req)?;
    let stage = crate::web::check_snapshot(tools, req, &mut snapshot, None)?;
    // Only bundle the modules the browser compiler has admitted and linked.
    let linked = tempfile::tempdir_in(&stage)?;
    for (i, js) in modules.iter().enumerate() {
        let path = linked.path().join(format!("m{i}.mjs"));
        if let Some(inputs) = &maps {
            let map = inputs
                .get(i)
                .ok_or_else(|| bundle_error("missing browser input map"))?;
            crate::maps::stage(&path, js, map)?;
        } else {
            fs::write(path, js)?;
        }
    }
    fs::write(stage.join(BRIDGE), format!("{WEB_BRIDGE_TS}{CODEC}"))?;
    // The page decodes a call to an app-owned module. A standard package's
    // adapter runs in this realm and takes the bytes themselves.
    for (id, _) in standard::DECLARATIONS {
        let file = stage.join(format!("node_modules/{id}.ts"));
        if file.is_file() {
            let schema = standard::interface(req.app_dir, id).map_err(bundle_error)?;
            fs::write(file, module(&schema, true, false))?;
        }
    }
    let mut command = std::process::Command::new(tools.bundler());
    if maps.is_some() {
        command.args([
            "--sourcemap=external",
            "--sources-content=false",
            "--outfile=app.mjs",
        ]);
    }
    let out = command
        .current_dir(linked.path())
        .args([
            "./m0.mjs",
            "--bundle",
            "--global-name=__exactApp",
            "--format=iife",
            "--minify",
            "--platform=browser",
            "--target=es2020",
            "--tsconfig-raw={}",
        ])
        .env_remove("NODE_PATH")
        .output()
        .map_err(|error| crate::cannot_start(tools.bundler(), error))?;
    if !out.status.success() {
        return Err(bundle_error(String::from_utf8_lossy(&out.stderr).trim()));
    }
    let bundle = if let Some(inputs) = maps {
        crate::maps::compose(&linked.path().join("app.mjs.map"), inputs, false)?;
        fs::read_to_string(linked.path().join("app.mjs"))?
    } else {
        String::from_utf8(out.stdout).map_err(|e| bundle_error(e.to_string()))?
    };
    Ok(format!(
        "export function bind(__exactNativeCall){{\n{bundle}\nreturn __exactApp;\n}}\n"
    ))
}
