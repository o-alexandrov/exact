//! Automatic route/section code splitting for externalized `assets/session.<hash>.js` bundles.
//!
//! Parses the classic IIFE with `oxc_parser` so top-level `function jN`/`dN` spans and
//! top-level IIFE bindings (`const`/`let`/`var`/`function`, including destructuring and
//! comma-separated declarators) are extracted with full JS syntax accuracy (comments, regexes,
//! template literal `${...}` interpolations, and block scoping).
use oxc_ast::ast;
use oxc_span::GetSpan;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Minimum session script size before automatic route/section splitting runs (2 MiB).
const MIN_SESSION_BYTES: usize = 2 * 1024 * 1024;
/// Minimum reachable subtree size to extract as a lazy chunk (64 KiB).
const MIN_CHUNK_BYTES: usize = 64 * 1024;
/// Subtrees larger than this are descended through so giant container shells split by section.
const MAX_CHUNK_BYTES: usize = 4 * 1024 * 1024;

struct FnSpan {
    name: String,
    start: usize,
    end: usize,
    params: String,
    is_j: bool,
}

pub(crate) struct SplitResult {
    pub(crate) core: String,
    /// Per-locale `(url, base64_sha256_sri)` computed from the single SHA-256 digest used for the filename.
    pub(crate) text_assets: BTreeMap<String, (String, String)>,
}

/// Externalize inline `$textsRaw` (into per-locale `assets/texts.<locale>.<hash>.js`) and
/// inline base64 `live_markdown` WASM (into `assets/live-markdown.<hash>.wasm`).
pub(crate) fn externalize_assets(
    script: &str,
    files: &mut BTreeMap<String, Vec<u8>>,
) -> (Option<String>, BTreeMap<String, (String, String)>) {
    let mut out: Option<String> = None;
    let mut text_assets = BTreeMap::new();

    // 1. Externalize `const $textsRaw={...};` into per-locale deferred scripts.
    if let Some(pos) = script.find("const $textsRaw={") {
        let obj_start = pos + "const $textsRaw=".len();
        if let Some(end_rel) = script[obj_start..].find("};const $texts=") {
            let obj_end = obj_start + end_rel + 1;
            if let Ok(map) = serde_json::from_str::<BTreeMap<String, String>>(&script[obj_start..obj_end]) {
                if map.len() > 1 {
                    use base64::Engine as _;
                    let mut urls_json = String::from("{");
                    for (i, (loc, raw_json)) in map.iter().enumerate() {
                        let loc_json = serde_json::to_string(loc).unwrap();
                        let js = format!(
                            "globalThis.__exactTexts=globalThis.__exactTexts||{{}};globalThis.__exactTexts[{loc_json}]={raw_json};globalThis.__exactTextsLoad?.({loc_json},globalThis.__exactTexts[{loc_json}]);",
                        );
                        let digest = Sha256::digest(js.as_bytes());
                        let integrity = base64::engine::general_purpose::STANDARD.encode(digest);
                        let safe_loc: String = loc
                            .chars()
                            .map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { '_' })
                            .collect();
                        let file = format!("assets/texts.{safe_loc}.{}.js", &format!("{digest:x}")[..12]);
                        files.insert(file.clone(), js.into_bytes());
                        let url = format!("/{file}");
                        if i > 0 {
                            urls_json.push(',');
                        }
                        urls_json.push_str(&loc_json);
                        urls_json.push(':');
                        urls_json.push_str(&serde_json::to_string(&url).unwrap());
                        text_assets.insert(loc.clone(), (url, integrity));
                    }
                    urls_json.push('}');
                    let replacement = format!("const $textsRaw={{}};const $textsUrls={urls_json}");
                    let buf = out.get_or_insert_with(|| script.to_owned());
                    buf.replace_range(pos..obj_end, &replacement);
                }
            }
        }
    }

    // 2. Externalize inline base64 `live_markdown` WASM (~332 KB) into a fetched `.wasm` asset.
    const WASM_PREFIX: &str = "WebAssembly.instantiate(Uint8Array.from(atob('";
    const WASM_SUFFIX: &str = "'),c=>c.charCodeAt(0)))";
    let cur = out.as_deref().unwrap_or(script);
    if let Some(pos) = cur.find(WASM_PREFIX) {
        let b64_start = pos + WASM_PREFIX.len();
        if let Some(b64_rel_end) = cur[b64_start..].find(WASM_SUFFIX) {
            let b64 = &cur[b64_start..b64_start + b64_rel_end];
            if b64.len() > 8192 {
                use base64::Engine as _;
                if let Ok(wasm) = base64::engine::general_purpose::STANDARD.decode(b64) {
                    let digest = format!("{:x}", Sha256::digest(&wasm));
                    let file = format!("assets/live-markdown.{}.wasm", &digest[..12]);
                    files.insert(file.clone(), wasm);
                    let replacement = format!(
                        "fetch('/{file}').then(r=>r.arrayBuffer()).then(b=>WebAssembly.instantiate(b))"
                    );
                    let buf = out.get_or_insert_with(|| script.to_owned());
                    buf.replace_range(pos..b64_start + b64_rel_end + WASM_SUFFIX.len(), &replacement);
                }
            }
        }
    }

    (out, text_assets)
}

/// Split an externalized classic `session.js` IIFE into a slim core script + lazy `assets/chunk.<hash>.js`
/// files (plus per-locale text scripts and external WASM). Returns `Some(SplitResult)` when modified.
pub(crate) fn split_session(script: &str, files: &mut BTreeMap<String, Vec<u8>>) -> Option<SplitResult> {
    let (ext_script, text_assets) = externalize_assets(script, files);
    let script = ext_script.as_deref().unwrap_or(script);
    let fallback = || {
        ext_script.as_ref().map(|core| SplitResult {
            core: core.clone(),
            text_assets: text_assets.clone(),
        })
    };
    if script.len() < MIN_SESSION_BYTES {
        return fallback();
    }
    let allocator = oxc_allocator::Allocator::default();
    let parsed = oxc_parser::Parser::new(&allocator, script, oxc_span::SourceType::script()).parse();
    if !parsed.diagnostics.is_empty() {
        return fallback();
    }
    let Some(body_stmts) = iife_body_statements(&parsed.program) else { return fallback(); };

    // Extract top-level j/d functions, top-level bindings, and the `const view=` statement span.
    let mut fns: Vec<FnSpan> = Vec::new();
    let mut consts: BTreeSet<String> = BTreeSet::new();
    let mut lets: BTreeSet<String> = BTreeSet::new();
    let mut view_stmt_span: Option<(usize, usize)> = None;

    for stmt in body_stmts {
        let sp = stmt.span();
        let (start, end) = (sp.start as usize, sp.end as usize);
        match stmt {
            ast::Statement::FunctionDeclaration(f) => {
                let Some(id) = &f.id else { continue };
                let name = id.name.as_str();
                let is_jd = ((name.starts_with('j') || name.starts_with('d'))
                    && name.len() > 1
                    && name.as_bytes()[1..].iter().all(u8::is_ascii_digit))
                    || (name.starts_with("_c")
                        && name.len() > 2
                        && name.as_bytes()[2..].iter().all(u8::is_ascii_digit))
                    || (name.starts_with("_fn")
                        && name.len() > 3
                        && name.as_bytes()[3..].iter().all(u8::is_ascii_digit));
                if is_jd {
                    let ps = f.params.span.start as usize;
                    let pe = f.params.span.end as usize;
                    let raw_params = script.get(ps..pe)?;
                    let inner = raw_params
                        .strip_prefix('(')
                        .and_then(|s| s.strip_suffix(')'))
                        .unwrap_or(raw_params);
                    fns.push(FnSpan {
                        name: name.to_owned(),
                        start,
                        end,
                        params: inner.to_owned(),
                        is_j: name.starts_with('j'),
                    });
                } else if !name.starts_with("$__") {
                    consts.insert(name.to_owned());
                }
            }
            ast::Statement::VariableDeclaration(decl) => {
                let is_mut = matches!(
                    decl.kind,
                    ast::VariableDeclarationKind::Let | ast::VariableDeclarationKind::Var
                );
                for d in &decl.declarations {
                    let mut names = Vec::new();
                    collect_binding_names(&d.id, &mut names);
                    for name in names {
                        if name == "view" {
                            view_stmt_span = Some((start, end));
                        }
                        if !name.starts_with("$__") {
                            if is_mut {
                                lets.insert(name);
                            } else {
                                consts.insert(name);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let Some((view_pos, view_end)) = view_stmt_span else { return fallback(); };
    if fns.len() < 64 {
        return fallback();
    }
    let by_name: BTreeMap<&str, usize> = fns
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();

    let Some(root_view) = find_root_j(&script[view_pos..view_end], &fns, &by_name) else { return fallback(); };

    // Build call graph among j/d functions.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
    let mut rev_count: Vec<u32> = vec![0; fns.len()];
    for (i, f) in fns.iter().enumerate() {
        let body_start = f.start + "function ".len() + f.name.len() + 1;
        let body = &script[body_start..f.end];
        let mut seen = BTreeSet::new();
        scan_jd_refs(body, &by_name, |to| {
            if to != i && seen.insert(to) {
                edges[i].push(to);
                rev_count[to] = rev_count[to].saturating_add(1);
            }
        });
    }

    // Walk top-down from root_view to pick maximal conditional arm roots in [MIN_CHUNK_BYTES, MAX_CHUNK_BYTES].
    let mut chosen: BTreeSet<usize> = BTreeSet::new();
    let mut visited: BTreeSet<usize> = BTreeSet::new();
    let mut stack = vec![root_view];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) || chosen.contains(&cur) {
            continue;
        }
        let f = &fns[cur];
        let body = &script[f.start..f.end];
        let cond_kids = scan_ternary_j_calls(body, &by_name);
        for &kid in &edges[cur] {
            if cond_kids.contains(&kid)
                && rev_count[kid] == 1
                && fns[kid].is_j
                && !is_pure_dispatch(&script[fns[kid].start..fns[kid].end])
            {
                let (_, bytes) = reach(kid, &fns, &edges, &BTreeSet::new());
                if (MIN_CHUNK_BYTES..=MAX_CHUNK_BYTES).contains(&bytes) {
                    chosen.insert(kid);
                    continue;
                }
            }
            if !visited.contains(&kid) {
                stack.push(kid);
            }
        }
    }
    if chosen.is_empty() {
        return fallback();
    }

    // Everything reachable from any non-j/d code (before, between, or after j/d functions,
    // e.g. `initialize()`, `_c*()`, `resources`, and `const view=`) stays in core.
    let mut core_seeds = BTreeSet::new();
    core_seeds.insert(root_view);
    let mut cursor = 0usize;
    for f in &fns {
        if f.start > cursor {
            scan_jd_refs(&script[cursor..f.start], &by_name, |id| {
                core_seeds.insert(id);
            });
        }
        cursor = cursor.max(f.end);
    }
    if cursor < script.len() {
        scan_jd_refs(&script[cursor..], &by_name, |id| {
            core_seeds.insert(id);
        });
    }
    let mut core_set = BTreeSet::new();
    let mut core_stack: Vec<usize> = core_seeds.into_iter().collect();
    while let Some(cur) = core_stack.pop() {
        if chosen.contains(&cur) || !core_set.insert(cur) {
            continue;
        }
        for &to in &edges[cur] {
            if !chosen.contains(&to) && !core_set.contains(&to) {
                core_stack.push(to);
            }
        }
    }

    // Compute each chunk's exclusive functions (not in core_set and not shared by 2+ chunks).
    let mut chunk_reach: Vec<(usize, BTreeSet<usize>)> = Vec::with_capacity(chosen.len());
    let mut owner_count: BTreeMap<usize, u32> = BTreeMap::new();
    for &root in &chosen {
        let (seen, _) = reach(root, &fns, &edges, &core_set);
        for &id in &seen {
            *owner_count.entry(id).or_insert(0) += 1;
        }
        chunk_reach.push((root, seen));
    }
    // Functions shared by 2+ lazy chunks (and NOT in core_set) go into one lazy `chunk.shared`
    // bundle loaded on demand before the first lazy chunk executes, keeping core `session.js` slim.
    let mut shared_set: BTreeSet<usize> = BTreeSet::new();
    let mut shared_stack: Vec<usize> = owner_count
        .iter()
        .filter_map(|(&id, &cnt)| (cnt > 1 && !core_set.contains(&id)).then_some(id))
        .collect();
    while let Some(cur) = shared_stack.pop() {
        if core_set.contains(&cur) || !shared_set.insert(cur) {
            continue;
        }
        for &to in &edges[cur] {
            if !core_set.contains(&to) && !shared_set.contains(&to) {
                shared_stack.push(to);
            }
        }
    }

    // Emit chunks for every chosen root whose exclusive bytes >= MIN_CHUNK_BYTES.
    let mut chunk_urls: BTreeMap<usize, String> = BTreeMap::new();
    let mut moved_fns: BTreeSet<usize> = BTreeSet::new();
    let mut chunk_idents: BTreeSet<String> = BTreeSet::new();
    let mut rejected_roots: Vec<usize> = Vec::new();
    for (root, seen) in &chunk_reach {
        let excl: Vec<usize> = seen
            .iter()
            .copied()
            .filter(|id| !core_set.contains(id) && !shared_set.contains(id))
            .collect();
        let excl_bytes: usize = excl.iter().map(|&i| fns[i].end - fns[i].start).sum();
        if excl_bytes < MIN_CHUNK_BYTES || !excl.contains(root) {
            rejected_roots.push(*root);
            continue;
        }
        let root_name = &fns[*root].name;
        let mut chunk_js = String::with_capacity(excl_bytes + 256);
        chunk_js.push_str("globalThis.__exactChunk(");
        chunk_js.push_str(&serde_json::to_string(root_name).unwrap());
        chunk_js.push_str(",function($__){with($__){ ");
        for &id in &excl {
            let slice = &script[fns[id].start..fns[id].end];
            collect_ident_tokens(slice, &mut chunk_idents);
            chunk_js.push_str(slice);
            moved_fns.insert(id);
        }
        chunk_js.push_str(&format!("return {root_name};}}}});"));
        let digest = format!("{:x}", Sha256::digest(chunk_js.as_bytes()));
        let file = format!("assets/chunk.{}.js", &digest[..12]);
        files.insert(file.clone(), chunk_js.into_bytes());
        chunk_urls.insert(*root, format!("/{file}"));
    }

    if chunk_urls.is_empty() {
        return fallback();
    }

    // Anything reachable from rejected roots must remain in core (not in shared_set).
    while let Some(cur) = rejected_roots.pop() {
        if !core_set.insert(cur) {
            continue;
        }
        shared_set.remove(&cur);
        for &to in &edges[cur] {
            if !core_set.contains(&to) && !moved_fns.contains(&to) {
                rejected_roots.push(to);
            }
        }
    }

    // Emit `chunk.shared.<hash>.js` if `shared_set` is non-empty.
    let mut shared_url = String::new();
    if !shared_set.is_empty() {
        let shared_bytes: usize = shared_set.iter().map(|&i| fns[i].end - fns[i].start).sum();
        let mut shared_js = String::with_capacity(shared_bytes + 512);
        shared_js.push_str("globalThis.__exactShared(function($__){with($__){ ");
        let mut export_names = Vec::with_capacity(shared_set.len());
        for &id in &shared_set {
            let slice = &script[fns[id].start..fns[id].end];
            collect_ident_tokens(slice, &mut chunk_idents);
            shared_js.push_str(slice);
            export_names.push(fns[id].name.as_str());
            moved_fns.insert(id);
        }
        shared_js.push_str("return {");
        shared_js.push_str(&export_names.join(","));
        shared_js.push_str("};}});");
        let digest = format!("{:x}", Sha256::digest(shared_js.as_bytes()));
        let file = format!("assets/chunk.shared.{}.js", &digest[..12]);
        files.insert(file.clone(), shared_js.into_bytes());
        shared_url = format!("/{file}");
    }

    // Include only chunk-referenced non-moved functions and bindings in `$__scope`.
    for (i, f) in fns.iter().enumerate() {
        if (!moved_fns.contains(&i) || chunk_urls.contains_key(&i)) && chunk_idents.contains(&f.name) {
            consts.insert(f.name.clone());
        }
    }
    consts.retain(|name| chunk_idents.contains(name));
    lets.retain(|name| chunk_idents.contains(name));
    for name in &lets {
        consts.remove(name);
    }

    // Build the core script: keep non-moved functions, replace chunk roots with lazy stubs,
    // and inject `$__scope` + chunk loader right before `const view=`.
    let mut core = String::with_capacity(script.len().saturating_sub(moved_fns.len() * 200));
    let mut cursor = 0usize;
    for (i, f) in fns.iter().enumerate() {
        if moved_fns.contains(&i) {
            core.push_str(&script[cursor..f.start]);
            if let Some(url) = chunk_urls.get(&i) {
                let name = &f.name;
                let params = &f.params;
                core.push_str(&format!(
                    "function {name}({params}){{return $__call('{name}','{url}',[{params}]);}}"
                ));
            }
            cursor = f.end;
        }
    }
    core.push_str(&script[cursor..view_pos]);
    core.push_str(&format_scope_bridge(&consts, &lets));
    core.push_str(&format!("const $__sharedUrl={};", serde_json::to_string(&shared_url).unwrap()));
    core.push_str(CHUNK_LOADER);
    let tail = &script[view_pos..];
    let mut tail_out = tail.to_owned();
    if let Some(cv) = tail_out.find("function commitView(){") {
        let insert_at = cv + "function commitView(){".len();
        tail_out.insert_str(insert_at, "if($__bootHold){if($__loading.size>0||$__flush)return;$__bootHold=false;}");
    }
    const DIALOG_MISS: &str = "if(!(node instanceof HTMLDialogElement)||node.matches(':popover-open'))return;";
    if let Some(dm) = tail_out.find(DIALOG_MISS) {
        let replacement = "if(!(node instanceof HTMLDialogElement)||node.matches(':popover-open')){if(command==='showModal'&&typeof $__loading!=='undefined'&&($__loading.size>0||$__flush))$__pendingDialogs.set(id,[id,key]);return;}";
        tail_out.replace_range(dm..dm + DIALOG_MISS.len(), replacement);
    }
    core.push_str(&tail_out);
    Some(SplitResult { core, text_assets })
}

fn collect_ident_tokens(text: &str, out: &mut BTreeSet<String>) {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        let b = bytes[i];
        // Conservative identifier scan (never skips regex literals containing quotes).
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let start = i;
            i += 1;
            while i < len && is_ident_cont(bytes[i]) {
                i += 1;
            }
            if start == 0 || bytes[start - 1] != b'.' || (start >= 2 && bytes[start - 2] == b'.') {
                out.insert(text[start..i].to_owned());
            }
            continue;
        }
        i += 1;
    }
}

const CHUNK_LOADER: &str = concat!(
    "const $__loaded=new Map(),$__loading=new Map(),$__failed=new Set(),$__pending=new Map(),$__pendingDialogs=new Map();let $__flush=false,$__sharedReady=!$__sharedUrl,$__sharedPromise=null,$__bootHold=!!(typeof document!=='undefined'&&document.querySelector('[data-k]'));",
    "function flushPendingDialogs(){if(!$__pendingDialogs.size)return;const items=[...$__pendingDialogs.values()];$__pendingDialogs.clear();for(const [id,key]of items)mountedDialog(['showModal',id],key);}",
    "globalThis.__exactShared=(factory)=>{if($__sharedReady)return;const exp=factory($__scope);for(const [k,v]of Object.entries(exp)){if(!Object.hasOwn($__scope,k))$__scope[k]=v;}$__sharedReady=true;for(const [n,f]of $__pending){$__loaded.set(n,f($__scope));}$__pending.clear();};",
    "globalThis.__exactChunk=(name,factory)=>{if($__sharedReady)$__loaded.set(name,factory($__scope));else $__pending.set(name,factory);};",
    "function $__ensureShared(){if($__sharedReady)return Promise.resolve();if(!$__sharedPromise){$__sharedPromise=new Promise((res,rej)=>{const s=document.createElement('script');s.src=$__sharedUrl;s.async=true;s.onload=()=>{$__sharedReady?res():($__sharedPromise=null,rej(Error('shared chunk did not register')));};s.onerror=(e)=>{$__sharedPromise=null;rej(e);};document.head.appendChild(s);});}return $__sharedPromise;}",
    // Both outcomes re-commit: a failed chunk's stub answers [], and $__bootHold waits on $__loading.
    "function $__settled(name){$__loading.delete(name);if($__flush)return;$__flush=true;setTimeout(()=>{if(typeof bindingCache!=='undefined')bindingCache.clear();if(typeof regionCache!=='undefined')regionCache.clear();if(typeof deriveCache!=='undefined')deriveCache.clear();$__flush=false;if(typeof turn==='function')turn(()=>{if(typeof $bv!=='undefined')for(let i=0;i<$bv.length;i++)$bv[i]++;});if(typeof flushPendingDialogs==='function')flushPendingDialogs();},0);}",
    "function $__call(name,url,args){",
    "const fn=$__loaded.get(name);if(fn)return fn(...args);",
    "if(!$__loading.has(name)&&!$__failed.has(name)){",
    "const s=document.createElement('script');s.src=url;s.async=true;",
    "const p=Promise.all([$__ensureShared(),new Promise((res,rej)=>{s.onload=res;s.onerror=rej;})]);",
    "$__loading.set(name,p);",
    "p.then(()=>$__settled(name),e=>{$__failed.add(name);console.error('chunk load failed',url,e);$__settled(name);});",
    "document.head.appendChild(s);",
    "}return [];}"
);

fn iife_body_statements<'a>(program: &'a ast::Program<'a>) -> Option<&'a [ast::Statement<'a>]> {
    let [ast::Statement::ExpressionStatement(expr_stmt)] = program.body.as_slice() else {
        return None;
    };
    let ast::Expression::CallExpression(call) = &expr_stmt.expression else {
        return None;
    };
    let mut callee = &call.callee;
    while let ast::Expression::ParenthesizedExpression(p) = callee {
        callee = &p.expression;
    }
    match callee {
        ast::Expression::ArrowFunctionExpression(f) => match &f.body {
            ast::ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
            _ => None,
        },
        ast::Expression::FunctionExpression(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        _ => None,
    }
}

fn collect_binding_names(pat: &ast::BindingPattern<'_>, out: &mut Vec<String>) {
    match pat {
        ast::BindingPattern::BindingIdentifier(id) => out.push(id.name.to_string()),
        ast::BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        ast::BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                collect_binding_names(elem, out);
            }
            if let Some(rest) = &arr.rest {
                collect_binding_names(&rest.argument, out);
            }
        }
        ast::BindingPattern::AssignmentPattern(assign) => {
            collect_binding_names(&assign.left, out);
        }
    }
}

fn format_scope_bridge(consts: &BTreeSet<String>, lets: &BTreeSet<String>) -> String {
    let mut out = String::with_capacity((consts.len() + lets.len()) * 28);
    out.push_str("const $__scope={");
    for name in consts {
        out.push_str(&format!("get {name}(){{return {name}}},"));
    }
    for name in lets {
        out.push_str(&format!("get {name}(){{return {name}}},set {name}(v){{{name}=v}},"));
    }
    out.push_str("};");
    out
}

fn find_root_j(view_slice: &str, fns: &[FnSpan], by_name: &BTreeMap<&str, usize>) -> Option<usize> {
    let mut last_j = None;
    scan_jd_refs(view_slice, by_name, |id| {
        if fns[id].is_j {
            last_j = Some(id);
        }
    });
    last_j
}

fn scan_jd_refs(text: &str, by_name: &BTreeMap<&str, usize>, mut visit: impl FnMut(usize)) {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        let b = bytes[i];
        // Conservative identifier scan (never skips regex literals containing quotes).
        let prefix_len = if (b == b'j' || b == b'd') && i + 1 < len && bytes[i + 1].is_ascii_digit() {
            1
        } else if b == b'_' && i + 2 < len && bytes[i + 1] == b'c' && bytes[i + 2].is_ascii_digit() {
            2
        } else if b == b'_' && i + 3 < len && bytes[i + 1] == b'f' && bytes[i + 2] == b'n' && bytes[i + 3].is_ascii_digit() {
            3
        } else {
            0
        };
        if prefix_len > 0 && (i == 0 || !is_ident_cont(bytes[i - 1])) {
            let start = i;
            i += prefix_len + 1;
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == len || !is_ident_cont(bytes[i]) {
                if let Some(&id) = by_name.get(&text[start..i]) {
                    visit(id);
                }
            }
            continue;
        }
        i += 1;
    }
}

fn scan_ternary_j_calls(body: &str, by_name: &BTreeMap<&str, usize>) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let bytes = body.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        let b = bytes[i];
        // Conservative identifier scan (never skips regex literals containing quotes).
        if (b == b'?' || b == b':')
            && i + 3 < len
            && bytes[i + 1] == b'j'
            && bytes[i + 2].is_ascii_digit()
        {
            let ns = i + 1;
            let mut ne = i + 3;
            while ne < len && bytes[ne].is_ascii_digit() {
                ne += 1;
            }
            if ne + 2 < len
                && bytes[ne] == b'('
                && bytes[ne + 1] == b'k'
                && bytes[ne + 2] == b','
            {
                if let Some(&id) = by_name.get(&body[ns..ne]) {
                    out.insert(id);
                }
            }
            i = ne;
            continue;
        }
        i += 1;
    }
    out
}

fn is_pure_dispatch(body: &str) -> bool {
    body.len() <= 4096 && body.contains("){return [...(") && !body.contains("false?[]:")
}

fn reach(
    seed: usize,
    fns: &[FnSpan],
    edges: &[Vec<usize>],
    stop: &BTreeSet<usize>,
) -> (BTreeSet<usize>, usize) {
    let mut seen = BTreeSet::new();
    let mut stack = vec![seed];
    let mut bytes = 0usize;
    while let Some(cur) = stack.pop() {
        if stop.contains(&cur) || !seen.insert(cur) {
            continue;
        }
        bytes += fns[cur].end - fns[cur].start;
        for &to in &edges[cur] {
            if !stop.contains(&to) && !seen.contains(&to) {
                stack.push(to);
            }
        }
    }
    (seen, bytes)
}



fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}
