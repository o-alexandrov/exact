//! Compiler-owned event wrapper sharing backed by `oxc` AST scope analysis (`chunk_api::handler_scope`)
//! and `shapes::environment(plan, scope)` metadata.
use crate::chunk_api;
use crate::plan::Plan;
use std::collections::{BTreeMap, HashMap};

const MARK_PREFIX: &str = "$__ew_";
const MARK_SUFFIX: &str = "__";
const BOIL_OPEN: &str = "e=>{e.stopPropagation();turn((mode)=>{";
const BOIL_RET_OPEN: &str = "e=>{e.stopPropagation();return turn((mode)=>{";
const BOIL_CLOSE: &str = "})}";
// Distinct void vs returning helpers so `turn(...)` return values (`'Accepted'`, etc.) never leak
// out of originally void `e=>{e.stopPropagation();turn(...)}` handlers.
const EW0_DECL: &str = "const $ew0=f=>e=>{e.stopPropagation();turn(f)};";
const EW1_DECL: &str = "const $ew1=f=>e=>{e.stopPropagation();turn(m=>f(e,m))};";
const EWR0_DECL: &str = "const $ewr0=f=>e=>{e.stopPropagation();return turn(f)};";
const EWR1_DECL: &str = "const $ewr1=f=>e=>{e.stopPropagation();return turn(m=>f(e,m))};";

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum BoilerKind {
    VoidNoE,
    VoidWithE,
    RetNoE,
    RetWithE,
}

impl BoilerKind {
    fn decl(self) -> &'static str {
        match self {
            Self::VoidNoE => EW0_DECL,
            Self::VoidWithE => EW1_DECL,
            Self::RetNoE => EWR0_DECL,
            Self::RetWithE => EWR1_DECL,
        }
    }
    fn helper(self) -> &'static str {
        match self {
            Self::VoidNoE => "$ew0",
            Self::VoidWithE => "$ew1",
            Self::RetNoE => "$ewr0",
            Self::RetWithE => "$ewr1",
        }
    }
    fn uses_e(self) -> bool {
        matches!(self, Self::VoidWithE | Self::RetWithE)
    }
}

#[derive(Clone, Debug)]
struct BoilerInfo {
    inner: String,
    returns: bool,
    uses_e: bool,
    uses_mode: bool,
}

impl BoilerInfo {
    fn kind(&self) -> BoilerKind {
        match (self.returns, self.uses_e) {
            (false, false) => BoilerKind::VoidNoE,
            (false, true) => BoilerKind::VoidWithE,
            (true, false) => BoilerKind::RetNoE,
            (true, true) => BoilerKind::RetWithE,
        }
    }
    fn render(&self) -> String {
        let h = self.kind().helper();
        match (self.uses_e, self.uses_mode) {
            (false, false) => format!("{h}(()=>{{{}}})", self.inner),
            (false, true) => format!("{h}(mode=>{{{}}})", self.inner),
            (true, false) => format!("{h}(e=>{{{}}})", self.inner),
            (true, true) => format!("{h}((e,mode)=>{{{}}})", self.inner),
        }
    }
}

#[derive(Clone, Debug)]
struct Recorded {
    raw: String,
    scope: Option<chunk_api::HandlerScope>,
    boiler: Option<BoilerInfo>,
}

#[derive(Default, Clone)]
pub(crate) struct EventWrappers {
    entries: Vec<Recorded>,
    /// Memoize `oxc` semantic scope analyses by `(sorted_env, body)` to avoid re-parsing identical bodies.
    scope_cache: HashMap<(Vec<String>, String), Option<chunk_api::HandlerScope>>,
    #[cfg(test)]
    analyses_run: usize,
}

/// Advance `i` past a quoted JS string (`'...'` or `"..."`) or template literal (`` `...` ``),
/// leaving placeholder-like text inside user string/template literals untouched.
fn skip_js_string(bytes: &[u8], mut i: usize) -> usize {
    let q = bytes[i];
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] == q {
            return i + 1;
        }
        i += 1;
    }
    bytes.len()
}

fn for_each_marker(s: &str, mut f: impl FnMut(usize)) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if matches!(b, b'"' | b'\'' | b'`') {
            i = skip_js_string(bytes, i);
            continue;
        }
        if s[i..].starts_with(MARK_PREFIX) {
            let d_start = i + MARK_PREFIX.len();
            if let Some(end_rel) = s[d_start..].find(MARK_SUFFIX) {
                if let Ok(idx) = s[d_start..d_start + end_rel].parse::<usize>() {
                    f(idx);
                    i = d_start + end_rel + MARK_SUFFIX.len();
                    continue;
                }
            }
        }
        i += 1;
    }
}

fn replace_markers(s: &str, mut f: impl FnMut(usize) -> String) -> String {
    if !s.contains(MARK_PREFIX) {
        return s.to_owned();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut cursor = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if matches!(b, b'"' | b'\'' | b'`') {
            i = skip_js_string(bytes, i);
            continue;
        }
        if s[i..].starts_with(MARK_PREFIX) {
            let d_start = i + MARK_PREFIX.len();
            if let Some(end_rel) = s[d_start..].find(MARK_SUFFIX) {
                if let Ok(idx) = s[d_start..d_start + end_rel].parse::<usize>() {
                    out.push_str(&s[cursor..i]);
                    out.push_str(&f(idx));
                    i = d_start + end_rel + MARK_SUFFIX.len();
                    cursor = i;
                    continue;
                }
            }
        }
        i += 1;
    }
    out.push_str(&s[cursor..]);
    out
}

impl EventWrappers {
    /// Collect the compiler-tracked environment names (`v1`, `x2`, `items`, `indices`, ...)
    /// captured by any `$__ew_<idx>__` event-wrapper markers embedded in `body`.
    /// Must be merged into `ViewFunctions::declare_with_env` before emitting `const <name>=env.at(-N);`
    /// because marker resolution runs later in `take()`.
    pub(crate) fn marker_captures(&self, body: &str) -> Vec<String> {
        let mut out = Vec::new();
        if !body.contains(MARK_PREFIX) {
            return out;
        }
        for_each_marker(body, |idx| {
            if let Some(entry) = self.entries.get(idx) {
                if let Some(scope) = &entry.scope {
                    for cap in &scope.captures {
                        if !out.contains(cap) {
                            out.push(cap.clone());
                        }
                    }
                }
            }
        });
        out
    }

    fn cached_scope(&mut self, body: &str, env_names: &[&str]) -> Option<chunk_api::HandlerScope> {
        let mut key_env: Vec<String> = env_names.iter().map(|&s| s.to_owned()).collect();
        key_env.sort();
        let key = (key_env, body.to_owned());
        if let Some(hit) = self.scope_cache.get(&key) {
            return hit.clone();
        }
        #[cfg(test)]
        {
            self.analyses_run += 1;
        }
        let computed = chunk_api::handler_scope(body, env_names);
        self.scope_cache.insert(key, computed.clone());
        computed
    }

    pub(crate) fn record(&mut self, raw: String, env_names: &[&str]) -> String {
        let Some(inner) = raw.strip_prefix("e=>{").and_then(|s| s.strip_suffix('}')) else {
            return raw;
        };
        if inner.contains("/*") || raw.contains(MARK_PREFIX) {
            return raw;
        }
        let scope = self.cached_scope(inner, env_names);
        let boiler = if scope.is_some() {
            let (inner_turn, returns) = if let Some(rest) = raw.strip_prefix(BOIL_OPEN) {
                (rest.strip_suffix(BOIL_CLOSE), false)
            } else if let Some(rest) = raw.strip_prefix(BOIL_RET_OPEN) {
                (rest.strip_suffix(BOIL_CLOSE), true)
            } else {
                (None, false)
            };
            inner_turn.and_then(|it| {
                let bs = self.cached_scope(it, env_names)?;
                Some(BoilerInfo {
                    inner: it.to_owned(),
                    returns,
                    uses_e: bs.uses_e,
                    uses_mode: bs.uses_mode,
                })
            })
        } else {
            None
        };
        if scope.is_none() && boiler.is_none() {
            return raw;
        }
        let idx = self.entries.len();
        self.entries.push(Recorded { raw, scope, boiler });
        format!("{MARK_PREFIX}{idx}{MARK_SUFFIX}")
    }

    pub(crate) fn record_in_scope(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        raw: String,
    ) -> String {
        if scope.component_def.is_some() {
            return raw;
        }
        let env = crate::shapes::environment(plan, scope);
        let mut allowed: Vec<&str> = Vec::with_capacity(env.len() + 2);
        allowed.push("k");
        allowed.push("$ids");
        for name in &env {
            if !allowed.contains(&name.as_str()) {
                allowed.push(name.as_str());
            }
        }
        self.record(raw, &allowed)
    }

    pub(crate) fn merge_from(&mut self, other: &Self, other_bodies: &mut [String]) {
        if other.entries.is_empty() {
            return;
        }
        let offset = self.entries.len();
        self.entries.extend(other.entries.iter().cloned());
        if offset == 0 {
            return;
        }
        for body in other_bodies {
            if body.contains(MARK_PREFIX) {
                *body = replace_markers(body, |idx| format!("{MARK_PREFIX}{}{MARK_SUFFIX}", idx + offset));
            }
        }
    }

    pub(crate) fn finalize(&mut self, bodies: &mut Vec<String>, view: &mut String, prefix: &str) {
        if self.entries.is_empty() {
            return;
        }
        let entries = std::mem::take(&mut self.entries);
        let mut live_counts = vec![0usize; entries.len()];
        for s in bodies.iter().chain([&*view]) {
            if s.contains(MARK_PREFIX) {
                for_each_marker(s, |idx| {
                    if idx < live_counts.len() {
                        live_counts[idx] += 1;
                    }
                });
            }
        }

        // Pass 1: deduplicate by exact `(proven_captures, raw_handler)`.
        let mut groups: BTreeMap<(Vec<String>, String), Vec<usize>> = BTreeMap::new();
        for (idx, rec) in entries.iter().enumerate() {
            if live_counts[idx] == 0 {
                continue;
            }
            if let Some(sc) = &rec.scope {
                groups
                    .entry((sc.captures.clone(), rec.raw.clone()))
                    .or_default()
                    .push(idx);
            }
        }

        let mut resolved: Vec<Option<String>> = vec![None; entries.len()];
        let mut decls: Vec<String> = Vec::new();
        for ((caps, raw), idxs) in groups {
            let total_uses: usize = idxs.iter().map(|&i| live_counts[i]).sum();
            if total_uses < 2 {
                continue;
            }
            let inner = &raw["e=>{".len()..raw.len() - 1];
            let name = format!("$ev{prefix}{}", decls.len());
            let (params, call) = if caps.is_empty() {
                ("e".to_owned(), name.clone())
            } else {
                let p = format!("e,{}", caps.join(","));
                let c = format!("e=>{name}({p})");
                (p, c)
            };
            let decl = format!("function {name}({params}){{{inner}}}");
            if decl.len() + total_uses * call.len() < total_uses * raw.len() {
                decls.push(decl);
                for i in idxs {
                    resolved[i] = Some(call.clone());
                }
            }
        }

        // Pass 2: independently amortized void (`$ew0`/`$ew1`) and returning (`$ewr0`/`$ewr1`) helpers.
        let mut save_by_kind: HashMap<BoilerKind, usize> = HashMap::new();
        for (idx, rec) in entries.iter().enumerate() {
            let uses = live_counts[idx];
            if uses == 0 || resolved[idx].is_some() {
                continue;
            }
            if let Some(b) = &rec.boiler {
                let rep_len = b.render().len();
                let save = uses * rec.raw.len().saturating_sub(rep_len);
                *save_by_kind.entry(b.kind()).or_insert(0) += save;
            }
        }
        let active = |k: BoilerKind| save_by_kind.get(&k).copied().unwrap_or(0) > k.decl().len();
        for k in [BoilerKind::VoidNoE, BoilerKind::VoidWithE, BoilerKind::RetNoE, BoilerKind::RetWithE] {
            if active(k) {
                decls.push(k.decl().to_owned());
            }
        }
        for (idx, rec) in entries.iter().enumerate() {
            if resolved[idx].is_some() {
                continue;
            }
            let final_expr = match &rec.boiler {
                Some(b) if active(b.kind()) => b.render(),
                _ => rec.raw.clone(),
            };
            resolved[idx] = Some(final_expr);
        }

        let lookup: HashMap<usize, &str> = resolved
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.as_deref().map(|s| (i, s)))
            .collect();
        for s in bodies.iter_mut().chain([view]) {
            if s.contains(MARK_PREFIX) {
                *s = replace_markers(s, |idx| lookup[&idx].to_owned());
            }
        }
        bodies.extend(decls);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ast_scope_separates_same_text_different_captures_caches_analyses_and_protects_literal_markers() {
        let same_text = "e=>{e.stopPropagation();turn((mode)=>{write(1,`${k}:${e.currentTarget.id}`);})}";
        let mut ew = EventWrappers::default();
        let a0 = ew.record(same_text.into(), &["k", "items"]);
        let a1 = ew.record(same_text.into(), &["k", "items"]);
        let a2 = ew.record(same_text.into(), &["k", "items"]);
        // Repeated identical bodies in the same scope must hit `scope_cache` (2 analyses: outer + inner, NOT 6).
        assert_eq!(ew.analyses_run, 2, "expected cached scope analyses, got {}", ew.analyses_run);
        let b0 = ew.record(same_text.into(), &[]);
        let b1 = ew.record(same_text.into(), &[]);
        let shadowed = "e=>{const {k}=e.detail;turn((mode)=>{write(2,k);})}";
        let s0 = ew.record(shadowed.into(), &["k"]);
        let s1 = ew.record(shadowed.into(), &["k"]);
        // Include placeholder-like literal strings in both double-quoted text and template literal!
        let mut view = format!("{{text:\"$__ew_0__\",tpl:`${{k}}:$__ew_0__`,h:[{a0},{a1},{a2},{b0},{b1},{s0},{s1}]}}");
        let mut bodies = Vec::new();
        ew.finalize(&mut bodies, &mut view, "");
        let decls = bodies.join("");
        assert!(view.contains("text:\"$__ew_0__\""), "literal string marker was corrupted: {view}");
        assert!(view.contains("tpl:`${k}:$__ew_0__"), "template literal marker was corrupted: {view}");
        assert!(decls.contains("function $ev0(e){"), "closed scope must have (e) sig: {decls}");
        assert!(decls.contains("function $ev2(e,k){") || decls.contains("function $ev1(e,k){"), "open scope must capture k from template: {decls}");
        assert!(!decls.contains("function $ev0(e,k){const {k}") && !decls.contains("function $ev1(e,k){const {k}"), "destructured k must not be captured: {decls}");
    }

    #[test]
    fn preserves_void_vs_return_turn_values_against_emitted_originals_and_split_isolation() {
        // Compare actual emitted originals against shared output in Bun:
        // - Void `e=>{e.stopPropagation();turn((mode)=>{...})}` MUST return `undefined` even though `turn()` returns `'Accepted'`!
        // - Explicit-return `e=>{e.stopPropagation();return turn((mode)=>{...})}` MUST return `'Accepted'`!
        let void_h = [
            "e=>{e.stopPropagation();turn((mode)=>{write(10,1);})}",
            "e=>{e.stopPropagation();turn((mode)=>{write(11,2);})}",
            "e=>{e.stopPropagation();turn((mode)=>{write(12,3);})}",
            "e=>{e.stopPropagation();turn((mode)=>{write(13,4);})}",
        ];
        let ret_h = [
            "e=>{e.stopPropagation();return turn((mode)=>{write(20,1);})}",
            "e=>{e.stopPropagation();return turn((mode)=>{write(21,2);})}",
            "e=>{e.stopPropagation();return turn((mode)=>{write(22,3);})}",
            "e=>{e.stopPropagation();return turn((mode)=>{write(23,4);})}",
        ];
        let closed_void = "e=>{e.stopPropagation();turn((mode)=>{write(30,9);})}";
        let with_this = "e=>{e.stopPropagation();turn((mode)=>{this.x=1;})}";

        let orig_list: Vec<&str> = void_h.iter().copied()
            .chain(ret_h.iter().copied())
            .chain([closed_void, closed_void, closed_void, with_this])
            .collect();
        let raw_view = format!("[{}]", orig_list.join(","));
        let raw_bytes = raw_view.len();

        let mut ew = EventWrappers::default();
        let tokens: Vec<String> = orig_list.iter().map(|&h| ew.record(h.into(), &["k"])).collect();
        let mut shared_view = format!("[{}]", tokens.join(","));
        let mut bodies = Vec::new();
        ew.finalize(&mut bodies, &mut shared_view, "_r1");
        let decls = bodies.join("");
        let after_bytes = shared_view.len() + decls.len();
        eprintln!("AST_EVENT_WRAPPERS_VOID_RET raw={raw_bytes}B after={after_bytes}B saved={}B ({:.1}%)", raw_bytes - after_bytes, (raw_bytes - after_bytes) as f64 / raw_bytes as f64 * 100.0);
        assert!(after_bytes < raw_bytes, "expected net savings including both $ew0 and $ewr0 helpers");
        assert!(decls.contains("const $ew0=f=>e=>{e.stopPropagation();turn(f)};"), "void $ew0 must not return turn(f): {decls}");
        assert!(decls.contains("const $ewr0=f=>e=>{e.stopPropagation();return turn(f)};"), "returning $ewr0 must return turn(f): {decls}");
        assert!(decls.contains("function $ev_r10(e){"), "split prefix _r1 preserved: {decls}");
        assert!(!decls.contains("this.x"), "lexical this must stay unshared: {decls}");

        let run_in_bun = |decls_js: &str, view_js: &str| {
            let script = format!(
                r#"
                const log = [];
                const write = (s, v) => log.push([s, v]);
                const turn = (fn) => {{ fn('M'); return 'Accepted'; }};
                const ev = (id) => ({{ stopPropagation() {{ log.push(['stop', id]); }} }});
                {decls_js}
                const arr = {view_js};
                const results = arr.slice(0, 11).map((fn, i) => {{
                  const r = fn(ev(i));
                  return r === undefined ? 'UNDEFINED' : r;
                }});
                console.log(JSON.stringify({{ results, log, closedSame: arr[8] === arr[9] }}));
                "#,
            );
            let r = crate::tests::bun::run(&script);
            assert!(r.status.success(), "bun failed: {}", String::from_utf8_lossy(&r.stderr));
            String::from_utf8(r.stdout).unwrap()
        };
        let orig_out = run_in_bun("", &raw_view);
        let shared_out = run_in_bun(&decls, &shared_view);
        // Verify exact return-value parity (void -> UNDEFINED, explicit return -> Accepted) AND log parity.
        assert!(shared_out.contains(r#"["UNDEFINED","UNDEFINED","UNDEFINED","UNDEFINED","Accepted","Accepted","Accepted","Accepted","UNDEFINED","UNDEFINED","UNDEFINED"]"#), "return behavior mismatch: {shared_out}");
        assert!(shared_out.contains(r#""closedSame":true"#));
        // Compare results + log (originals have distinct inline closures, shared has deduplicated closed handler).
        let orig_prefix = orig_out.split(",\"closedSame\"").next().unwrap();
        let shared_prefix = shared_out.split(",\"closedSame\"").next().unwrap();
        assert_eq!(orig_prefix, shared_prefix, "behavior diverged from emitted originals");
    }
}
