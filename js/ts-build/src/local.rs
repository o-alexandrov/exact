//! TypeScript bindings in the private build snapshot. A type-only import
//! needs the declarations without linking an adapter or a runtime hook.

use crate::{bundle_error, BuildError};
use exact_module_schema::{local, FieldDecl, TypeRef};
use std::fmt::Write;
use std::fs;
use std::path::Path;

mod bytes;

pub(super) const BRIDGE: &str = "node_modules/local/_bridge.ts";
pub(super) const REEXPORT: &str = "\nexport { __exactLocalPump } from 'local/_bridge';\n";

pub(super) fn binding(path: &str) -> bool {
    path != BRIDGE && path.starts_with("node_modules/local/")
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
        fs::write(&bridge, BRIDGE_TS)?;
    }
    Ok(())
}

pub(super) fn stage(app: &Path, stage: &Path, id: &str, runtime: bool) -> Result<(), BuildError> {
    let schema = local::interface(app, id).map_err(bundle_error)?;
    let dir = stage.join("node_modules/local");
    fs::create_dir_all(&dir)?;
    let mut text = String::new();
    if runtime {
        fs::write(stage.join(BRIDGE), BRIDGE_TS)?;
        text.push_str("import {invoke as $invoke} from './_bridge';\n");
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
        let mut codec = bytes::Conversions::new(&schema);
        for op in &schema.operations {
            let args = if op.args.is_empty() {
                String::new()
            } else {
                format!("options: {{ {} }}", fields(&op.args))
            };
            let name = &op.name;
            let reply = ty(&op.result);
            let options = codec.args(&op.args);
            let body = codec.reply(&op.result, format!("$invoke('{id}#{name}',{options})"));
            writeln!(
                text,
                "export function {name}({args}): Promise<{reply}> {{ return {body}; }}"
            )
            .unwrap();
        }
        codec.emit(&schema, &mut text);
    }
    fs::write(stage.join(format!("node_modules/{id}.ts")), text)?;
    Ok(())
}

fn fields(args: &[FieldDecl]) -> String {
    args.iter()
        .map(|f| {
            format!(
                "{}{}: {}",
                f.name,
                if f.optional { "?" } else { "" },
                ty(&f.ty)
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
declare function __exact_turn_host(op:string, text:string): string;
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
    class NativeResponse {
        status: number;
        statusText: string;
        ok: boolean;
        url: string;
        headers: any;
        private _body: string;
        constructor(raw: any, url: string) {
            this.status = Number(raw?.status ?? 0);
            this.statusText = String(raw?.statusText ?? "");
            this.ok = this.status >= 200 && this.status < 300;
            this.url = String(raw?.url ?? url);
            this._body = String(raw?.body ?? "");
            const pairs: [string, string][] = Array.isArray(raw?.headers) ? raw.headers : [];
            const setCookies = pairs
                .filter(([n]) => String(n).toLowerCase() === "set-cookie")
                .map(([, v]) => String(v));
            const base = typeof g.Headers === "function" ? new g.Headers(pairs) : {
                get(k: string) {
                    const lo = k.toLowerCase();
                    const hit = pairs.find(([n]) => String(n).toLowerCase() === lo);
                    return hit ? String(hit[1]) : null;
                },
            };
            if (typeof base.getSetCookie !== "function") {
                base.getSetCookie = () => setCookies;
            }
            this.headers = base;
        }
        text() { return Promise.resolve(this._body); }
        json() { return Promise.resolve().then(() => JSON.parse(this._body)); }
        clone() { return this; }
    }
    g.Response = NativeResponse;
    g.fetch = (input: any, init?: any) => {
        const url = String(input && typeof input === "object" && "url" in input ? input.url : input);
        const method = String(init?.method ?? "GET").toUpperCase();
        const headers: [string, string][] = [];
        if (init?.headers) {
            if (typeof init.headers.forEach === "function") {
                init.headers.forEach((v: string, k: string) => headers.push([String(k), String(v)]));
            } else if (Array.isArray(init.headers)) {
                for (const p of init.headers) if (Array.isArray(p) && p.length >= 2) headers.push([String(p[0]), String(p[1])]);
            } else if (typeof init.headers === "object") {
                for (const k of Object.keys(init.headers)) headers.push([k, String(init.headers[k])]);
            }
        }
        const body = init?.body == null ? null : String(init.body);
        return invoke("exact/http#fetch", { url, method, headers, body }).then((raw: any) => new NativeResponse(raw, url));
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
    if(result.charAt(split+1)=="+") pair[0](JSON.parse(payload));
    else pair[1](new Error(payload));
    return true;
}
"#;

/// Bind a graph of admitted browser modules to a particular app root.
/// The generated module factory closes over its host when the root loads the
/// app. Multiple roots may import the same hashed asset concurrently.
pub fn bundle_local_esm(
    req: &crate::BuildRequest<'_>,
    modules: &[&str],
) -> Result<String, BuildError> {
    let tools = crate::Tools::resolve()?;
    let mut snapshot = crate::snapshot::copy(req)?;
    let stage = crate::web::check_snapshot(&tools, req, &mut snapshot, None)?;
    // Only bundle the modules the browser compiler has admitted and linked.
    let linked = tempfile::tempdir_in(&stage)?;
    for (i, js) in modules.iter().enumerate() {
        fs::write(linked.path().join(format!("m{i}.mjs")), js)?;
    }
    fs::write(
        stage.join(BRIDGE),
        r##"
export function invoke(op:string,args:unknown) {
    const i=op.indexOf("#");
    return __exactNativeCall(op.slice(0,i),op.slice(i+1),args);
}
"##,
    )?;
    let out = std::process::Command::new(tools.bundler())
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
        .output()?;
    if !out.status.success() {
        return Err(bundle_error(String::from_utf8_lossy(&out.stderr).trim()));
    }
    let bundle = String::from_utf8(out.stdout).map_err(|e| bundle_error(e.to_string()))?;
    Ok(format!(
        "export function bind(__exactNativeCall){{\n{bundle}\nreturn __exactApp;\n}}\n"
    ))
}
