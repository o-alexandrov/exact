//! Explicit sibling sites share their three node functions (LLP 1172.011 §1a).
use crate::control_emission::{choose, pick};
use crate::events::Template;
use crate::{census::Census, plan::Plan};
use exact_kernel_style::{NodeType, PropId, StyleId};
use exact_plan::{ArmsId, BindingKind, EventKind, NodesId, Opcode, Stdlib};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    collections::{BTreeMap, HashMap},
};

#[derive(Clone, Copy)]
pub(crate) struct Site {
    pub level: usize,
    group: usize,
    first: bool,
    fast: bool,
    stringify: bool,
}

#[derive(Default)]
pub(crate) struct Shapes {
    sites: BTreeMap<usize, Site>,
    groups: Vec<Vec<Value>>,
    bodies: RefCell<BTreeMap<(Option<exact_plan::ActionsId>, String), usize>>,
}

/// The environment keeps version inputs first and the lexical frame at the end.
/// Slots in the session stay live. Items, indices and the instance key keep
/// the values they had when the view prepared the record.
fn fast_referenced_names(body: &str, candidates: &[&str]) -> Vec<String> {
    let bytes = body.as_bytes();
    let is_id_start = |b: u8| b.is_ascii_alphabetic() || b == b'_' || b == b'$';
    let is_id_cont = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut found = Vec::new();
    let mut i = 0;
    let mut prev_sig = 0u8;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if b == b'\'' || b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            prev_sig = quote;
            continue;
        }
        if is_id_start(b) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_id_cont(bytes[i]) {
                i += 1;
            }
            let mut next = i;
            while next < bytes.len() && bytes[next].is_ascii_whitespace() {
                next += 1;
            }
            let is_prop_key = matches!(prev_sig, b'{' | b',')
                && next < bytes.len()
                && bytes[next] == b':';
            if prev_sig != b'.' && !is_prop_key {
                let ident = &body[start..i];
                if candidates.contains(&ident) && !found.iter().any(|s: &String| s == ident) {
                    found.push(ident.to_owned());
                }
            }
            prev_sig = b'a';
            continue;
        }
        if !b.is_ascii_whitespace() {
            prev_sig = b;
        }
        i += 1;
    }
    found.sort();
    found
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DescriptorHole {
    Expr(String),
    /// Reference to an already-emitted lower-index entry `a[idx]` in the same `_vd<prefix>` table.
    SelfIndex(usize),
}

#[derive(Clone)]
enum DescriptorEntry {
    Raw(String),
    Holes(Vec<DescriptorHole>),
}

#[derive(Default, Clone)]
pub(crate) struct ViewFunctions {
    prefix: String,
    bodies: Vec<String>,
    descriptors: Vec<DescriptorEntry>,
    interned: HashMap<String, String>,
    merged_aliased: usize,
    merged_saved: usize,
    /// Indices into `bodies` emitted by `declare()` (8 bytes each; zero extra body copies).
    declared_indices: Vec<usize>,
    /// Set when any `constant()` declaration exists, which could execute an initializer
    /// before a `const` alias in TDZ order.
    has_constants: bool,
    merged_workers: bool,
    action_uses: Option<HashMap<exact_plan::Code, usize>>,
    retained: bool,
    literals: bool,
    event_wrappers: crate::event_wrappers::EventWrappers,
}

/// Deterministic base-62 encoding (`0-9a-zA-Z`, excludes `_`) shared by compact binding keys and short worker IDs.
pub(crate) fn base62(mut n: usize) -> String {
    const ALPHABET: &[u8; 62] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    if n == 0 {
        return "0".to_owned();
    }
    let mut buf = [0u8; 12];
    let mut i = buf.len();
    while n > 0 {
        i -= 1;
        buf[i] = ALPHABET[n % 62];
        n /= 62;
    }
    std::str::from_utf8(&buf[i..]).expect("ascii").to_owned()
}

fn base62_len(mut n: usize) -> usize {
    let mut len = 1;
    while n >= 62 {
        n /= 62;
        len += 1;
    }
    len
}
/// Split `function <name>(<params>){<body>}` into `(<name>, <sig_and_body>)` with zero allocations.
fn split_declared_fn(decl: &str) -> Option<(&str, &str)> {
    let rest = decl.strip_prefix("function ")?;
    let open_paren = rest.find('(')?;
    let name = &rest[..open_paren];
    if name.is_empty() {
        return None;
    }
    Some((name, &rest[open_paren..]))
}

/// Reject bodies that could observe function identity/name/receiver or still hold unresolved event-wrapper markers.
fn alias_safe_body(sig_and_body: &str) -> bool {
    !sig_and_body.contains(".name")
        && !sig_and_body.contains("arguments")
        && !sig_and_body.contains("this")
        && !sig_and_body.contains("WeakMap")
        && !sig_and_body.contains("Object.is")
        && !sig_and_body.contains("$__ew_")
}
impl ViewFunctions {
    // Quoted JS strings escape NUL, so only a marked argument can delimit a literal.
    pub fn literal(&mut self, value: &str) -> String {
        self.literals = true;
        format!("\0{value}\0")
    }

    /// Count calls after interning the functions in this view.
    pub fn share_literals(&mut self, view: &mut String) {
        if !std::mem::take(&mut self.literals) {
            return;
        }
        let mut counts = BTreeMap::new();
        for body in self.bodies.iter().chain([&*view]) {
            for value in body.split('\0').skip(1).step_by(2) {
                *counts.entry(value).or_insert(0usize) += 1;
            }
        }
        let mut names = HashMap::new();
        let mut declarations = Vec::new();
        for (value, count) in counts {
            let name = format!("j{}", self.bodies.len() + declarations.len());
            if (count - 1) * value.len() > (count + 1) * name.len() + "const =;".len() {
                declarations.push(format!("const {name}={value};"));
                names.insert(value.to_owned(), name);
            }
        }
        for body in self.bodies.iter_mut().chain([view]) {
            if body.contains('\0') {
                *body = body
                    .split('\0')
                    .enumerate()
                    .map(|(i, part)| {
                        if i % 2 == 0 {
                            part
                        } else {
                            names.get(part).map_or(part, String::as_str)
                        }
                    })
                    .collect();
            }
        }
        self.bodies.extend(declarations);
    }

    pub fn record_event_wrapper(&mut self, plan: &Plan, scope: &crate::expr::Scope, raw: String) -> String {
        self.event_wrappers.record_in_scope(plan, scope, raw)
    }

    pub fn share_event_wrappers(&mut self, view: &mut String) {
        self.event_wrappers.finalize(&mut self.bodies, view, &self.prefix);
    }

    fn local_id(&self) -> String {
        if self.prefix.is_empty() {
            self.bodies.len().to_string()
        } else {
            base62(self.bodies.len())
        }
    }

    pub fn next_name_len(&self) -> usize {
        let id_len = if self.prefix.is_empty() {
            self.bodies.len().max(1).ilog10() as usize + 1
        } else {
            base62_len(self.bodies.len())
        };
        1 + self.prefix.len() + id_len
    }

    pub fn with_prefix(prefix: String) -> Self {
        Self {
            prefix,
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn test_snapshot(&self) -> (Vec<String>, bool, bool) {
        let mut bodies = self.bodies.clone();
        bodies.sort();
        (bodies, self.retained, self.literals)
    }

    pub(crate) fn prefix(&self) -> &str {
        &self.prefix
    }

    fn descriptor_decl(prefix: &str, descriptors: &[DescriptorEntry]) -> Option<String> {
        if descriptors.is_empty() {
            return None;
        }
        let has_self_ref = descriptors.iter().any(|entry| match entry {
            DescriptorEntry::Holes(holes) => holes
                .iter()
                .any(|h| matches!(h, DescriptorHole::SelfIndex(_))),
            DescriptorEntry::Raw(_) => false,
        });
        let format_entry = |idx: usize, entry: &DescriptorEntry, out: &mut String| {
            use std::fmt::Write;
            match entry {
                DescriptorEntry::Raw(s) => out.push_str(s),
                DescriptorEntry::Holes(holes) => {
                    out.push('[');
                    for (j, hole) in holes.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        match hole {
                            DescriptorHole::Expr(e) => out.push_str(e),
                            DescriptorHole::SelfIndex(k) => {
                                debug_assert!(*k < idx, "descriptor self-ref {k} must precede {idx}");
                                let _ = write!(out, "a[{k}]");
                            }
                        }
                    }
                    out.push(']');
                }
            }
        };
        if has_self_ref {
            // Build into local `a` and publish `_vd{prefix}=a` only after all entries succeed
            // (no partial table on error); compiler-owned lower-index refs emit `a[k]` directly.
            let mut out = format!("let _vd{prefix};function _v{prefix}(i){{if(!_vd{prefix}){{const a=[];");
            for (idx, d) in descriptors.iter().enumerate() {
                use std::fmt::Write;
                let _ = write!(out, "a[{idx}]=");
                format_entry(idx, d, &mut out);
                out.push(';');
            }
            out.push_str(&format!("_vd{prefix}=a;}}return _vd{prefix}[i]}}"));
            return Some(out);
        }
        let mut out = format!("let _vd{prefix};function _v{prefix}(i){{return (_vd{prefix}??=[");
        for (idx, d) in descriptors.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            format_entry(idx, d, &mut out);
        }
        out.push_str("])[i]}");
        Some(out)
    }

    pub fn static_descriptor(&mut self, expr: String) -> String {
        let idx = self.descriptors.len();
        self.descriptors.push(DescriptorEntry::Raw(expr));
        format!("_v{}({idx})", self.prefix)
    }

    /// Record a structured descriptor whose same-table child references are compiler-owned
    /// lower-index `DescriptorHole::SelfIndex(k)` slots (`k < idx`).
    pub(crate) fn static_descriptor_holes(&mut self, holes: Vec<DescriptorHole>) -> String {
        let idx = self.descriptors.len();
        debug_assert!(holes.iter().all(|h| !matches!(h, DescriptorHole::SelfIndex(k) if *k >= idx)));
        self.descriptors.push(DescriptorEntry::Holes(holes));
        format!("_v{}({idx})", self.prefix)
    }

    pub fn body_count(&self) -> usize {
        self.bodies.len()
    }

    pub fn rewrite_const_refs_range(&mut self, start: usize, renames: &[(String, String)]) {
        if renames.is_empty() {
            return;
        }
        for body in &mut self.bodies[start..] {
            crate::expr::fns::rewrite_const_refs(body, renames);
        }
    }

    pub fn merge_from(&mut self, other: &Self) {
        let base = self.bodies.len();
        self.has_constants |= other.has_constants;
        let skip_retained = if other.retained && !self.retained {
            self.retained = true;
            None
        } else if other.retained && self.retained {
            Some(crate::tokens::retained(true))
        } else {
            None
        };
        let mut skipped_retained = false;
        let mut decl_cursor = 0usize;
        let other_decls = &other.declared_indices;
        self.bodies.reserve(other.bodies.len());
        for (i, b) in other.bodies.iter().enumerate() {
            let is_declared = other_decls.get(decl_cursor).copied() == Some(i);
            if is_declared {
                decl_cursor += 1;
            }
            if !skipped_retained && skip_retained.as_deref() == Some(b.as_str()) {
                skipped_retained = true;
                continue;
            }
            if is_declared {
                if let Some((name, sig)) = split_declared_fn(b) {
                    if alias_safe_body(sig) {
                        if let Some(canon) = self.interned.get(sig) {
                            if !self.has_constants && name > canon.as_str() {
                                let alias_len = "const =;".len() + name.len() + canon.len();
                                if b.len() > alias_len {
                                    // Zero-clone merge-time alias: `canon` is already lexicographically smaller.
                                    self.merged_aliased += 1;
                                    self.merged_saved += b.len() - alias_len;
                                    self.bodies.push(format!("const {name}={canon};"));
                                    continue;
                                }
                            }
                        } else {
                            self.interned.insert(sig.to_owned(), name.to_owned());
                        }
                    }
                }
                self.declared_indices.push(self.bodies.len());
            }
            self.bodies.push(b.clone());
        }
        self.merged_workers = true;
        self.literals |= other.literals;
        self.event_wrappers
            .merge_from(&other.event_wrappers, &mut self.bodies[base..]);
        if let Some(decl) = Self::descriptor_decl(&other.prefix, &other.descriptors) {
            self.bodies.push(decl);
        }
    }

    /// Replace remaining exact duplicate `declare()` functions merged from parallel workers with
    /// same-scope `const <dup>=<canon>;` aliases, picking the lexicographically smallest symbol
    /// name as canonical regardless of cold/warm merge order.
    ///
    /// Most duplicates (when a lexicographically larger worker merges after the canonical one)
    /// are already aliased in `merge_from` without cloning the long body string. This pass
    /// handles reverse merge orders and bodies whose event-wrapper markers resolved after merge.
    pub fn alias_merged_duplicates(&mut self) -> (usize, usize) {
        let mut aliased = std::mem::take(&mut self.merged_aliased);
        let mut net_saved = std::mem::take(&mut self.merged_saved);
        if !self.merged_workers || self.has_constants || self.declared_indices.len() < 2 {
            return (aliased, net_saved);
        }
        let mut groups: HashMap<&str, Vec<(usize, &str)>> = HashMap::new();
        for &idx in &self.declared_indices {
            let decl = self.bodies[idx].as_str();
            let Some((name, sig_and_body)) = split_declared_fn(decl) else {
                continue;
            };
            if !alias_safe_body(sig_and_body) {
                continue;
            }
            groups.entry(sig_and_body).or_default().push((idx, name));
        }
        let mut replacements: Vec<(usize, String)> = Vec::new();
        for entries in groups.values() {
            if entries.len() < 2 {
                continue;
            }
            let canon_name = entries.iter().map(|(_, n)| *n).min().unwrap();
            for &(idx, name) in entries {
                if name == canon_name {
                    continue;
                }
                let alias = format!("const {name}={canon_name};");
                let old_len = self.bodies[idx].len();
                if old_len > alias.len() {
                    net_saved += old_len - alias.len();
                    aliased += 1;
                    replacements.push((idx, alias));
                }
            }
        }
        for (idx, alias) in replacements {
            self.bodies[idx] = alias;
        }
        (aliased, net_saved)
    }
    pub fn constant(&mut self, value: &str, template: Option<&mut String>) -> String {
        let prefix = template.as_ref().map_or("j", |_| "routeMemberTable");
        let name = format!("{prefix}{}{}", self.prefix, self.local_id());
        let declaration = format!("const {name}={value};");
        if let Some(template) = template {
            template.push_str(&declaration);
        }
        self.has_constants = true;
        self.bodies.push(declaration);
        name
    }

    pub fn declare(&mut self, params: &str, body: &str) -> String {
        let key = format!("({params}){{{body}}}");
        if let Some(existing) = self.interned.get(&key) {
            return existing.clone();
        }
        let idx = self.bodies.len();
        let name = format!("j{}{}", self.prefix, self.local_id());
        self.bodies.push(format!("function {name}{key}"));
        self.declared_indices.push(idx);
        self.interned.insert(key, name.clone());
        name
    }

    pub fn declare_named(&mut self, name: &str, params: &str, body: &str) {
        self.bodies
            .push(format!("function {name}({params}){{{body}}}"));
    }

    /// Keep site arguments in the event handler or component callback. Only the
    /// free row and event names in the shared body need to cross the call.
    pub fn hoist_action(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        action: exact_plan::ActionsId,
        body: String,
    ) -> Result<String, String> {
        // A page without regions has no outer row to capture.
        let root =
            plan.regions.is_empty() && plan.router.is_none() && scope.component_def.is_none();
        if body.len() <= 64 || !(scope.flat || root) {
            return Ok(body);
        }
        let action = plan.action(action);
        let uses = self.action_uses.get_or_insert_with(|| {
            let mut uses = HashMap::new();
            for h in plan.view_handlers() {
                *uses.entry(plan.action(h.action).body).or_default() += 1;
            }
            for passed in &plan.component_use_actions {
                *uses.entry(plan.action(passed.target).body).or_default() += 1;
            }
            uses
        });
        let count = uses.get(&action.body).copied().unwrap_or(0);
        if count < 2 && (!scope.flat || body.len() < crate::chunk_api::HOIST_THRESHOLD_BYTES) {
            return Ok(body);
        }
        let names = action_names(plan, scope, action);
        let required: Vec<_> = names.iter().map(String::as_str).collect();
        let (params, args, body) = crate::chunk_api::action_call(&body, &required)?;
        Ok(format!("{}({args});", self.declare(&params, &body)))
    }

    /// Hoist an action body with `params` positional parameters into a shared function call.
    pub fn hoist_body(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        params: u32,
        body: &str,
    ) -> Result<String, String> {
        let mut locals = environment(plan, scope);
        locals.extend((0..params).map(|i| format!("p{i}")));
        let mut names = vec!["e", "k", "$ids", crate::window_mode::argument(plan)];
        names.extend(locals.iter().map(String::as_str));
        let needs_semantic = body.contains('`')
            || body.contains("const ")
            || body.contains("let ")
            || body.contains("var ")
            || body.contains("catch(")
            || body.contains("catch ")
            || body.contains("=>")
            || body.contains("function(")
            || body.contains("function ")
            || body.contains('/');
        let params = if needs_semantic {
            crate::chunk_api::missing_session_helpers(body, &names)?.join(",")
        } else {
            fast_referenced_names(body, &names).join(",")
        };
        Ok(format!("{}({params});", self.declare(&params, body)))
    }

    pub fn callback(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        sheet: &crate::css_sheet::Sheet,
        expr: &str,
    ) -> String {
        self.compute(plan, scope, sheet, &format!("return {expr}"))
    }

    pub fn callback_with_site(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        sheet: &crate::css_sheet::Sheet,
        expr: &str,
    ) -> String {
        self.compute_with_site(plan, scope, sheet, "s", &format!("return {expr}"))
    }

    pub fn compute(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        sheet: &crate::css_sheet::Sheet,
        body: &str,
    ) -> String {
        self.compute_with_site(plan, scope, sheet, "_", body)
    }

    fn compute_with_site(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        sheet: &crate::css_sheet::Sheet,
        site_param: &str,
        body: &str,
    ) -> String {
        if scope.root_text {
            return self.declare(&format!("{site_param},k"), body);
        }
        let env = environment(plan, scope);
        // A route's text and styles can mention a row name. Treating them as
        // reads gives otherwise shared startup functions different signatures.
        let ew_caps = self.event_wrappers.marker_captures(body);
        let mut used: Vec<_> = env
            .iter()
            .filter(|n| body.contains(n.as_str()) || ew_caps.contains(n))
            .cloned()
            .collect();
        // Component factories in a joined route session also share startup chunks; parse JS reads so CSS/token substrings (e.g. `x1` inside a var hash) never fork a chunk.
        if !used.is_empty() && (scope.uses_route_frames(plan) || plan.router.is_some()) {
            let names: Vec<_> = used.iter().map(String::as_str).collect();
            // Parse plain JavaScript. Keep the marks in the body we intern for literal sharing.
            let mut js = sheet.parseable(&format!("()=>{{{body}}}"));
            if self.literals {
                js.retain(|c| c != '\0');
            }
            let read = crate::chunk_api::missing_session_helpers(&js, &names);
            debug_assert!(read.is_ok(), "{read:?} in {js}");
            used = read.unwrap_or(used);
            // Preserve compiler-tracked captures inside unresolved `$__ew_<idx>__` markers,
            // which `missing_session_helpers` cannot see until `EventWrappers::finalize` expands them.
            for cap in &ew_caps {
                if env.contains(cap) && !used.contains(cap) {
                    used.push(cap.clone());
                }
            }
        }
        if crate::routes::joined(plan) && scope.component_def.is_none() {
            match env.as_slice() {
                [a, b] => {
                    let params = match (used.contains(a), used.contains(b)) {
                        (false, false) => format!("{site_param},k"),
                        (true, false) => format!("{site_param},k,$e,{a},$u"),
                        (false, true) => format!("{site_param},k,$e,$u,{b}"),
                        (true, true) => format!("{site_param},k,$e,{a},{b}"),
                    };
                    return self.declare(&params, body);
                }
                [only] => {
                    let params = if used.contains(only) {
                        format!("{site_param},k,$e,$u,{only}")
                    } else {
                        format!("{site_param},k")
                    };
                    return self.declare(&params, body);
                }
                _ => {}
            }
        }
        let locals = env
            .iter()
            .enumerate()
            .filter(|(_, name)| used.contains(name))
            .map(|(at, name)| format!("const {name}=env.at(-{});", env.len() - at))
            .collect::<String>();
        let params = if locals.is_empty() && crate::routes::joined(plan) {
            format!("{site_param},k")
        } else {
            format!("{site_param},k,env")
        };
        self.declare(&params, &format!("{locals}{body}"))
    }

    pub fn read(&mut self, plan: &Plan, scope: &crate::expr::Scope, expr: &str) -> String {
        self.read_with(plan, scope, "", expr)
    }

    pub fn read_with(
        &mut self,
        plan: &Plan,
        scope: &crate::expr::Scope,
        flag: &str,
        expr: &str,
    ) -> String {
        let env = environment(plan, scope);
        let params = match env.as_slice() {
            [] => "_,k".into(),
            [one] => format!("{one},k"),
            _ => format!("[{}],k", env.join(",")),
        };
        self.declare(&format!("{params}{flag}"), &format!("return {expr}"))
    }

    pub fn retained(&mut self) -> &'static str {
        if !self.retained {
            self.bodies.push(crate::tokens::retained(true));
            self.retained = true;
        }
        "retainedRegion"
    }

    pub fn take(&mut self) -> String {
        let mut taken = std::mem::take(self);
        if let Some(decl) = Self::descriptor_decl(&taken.prefix, &taken.descriptors) {
            taken.bodies.push(decl);
        }
        taken.bodies.concat()
    }
}

pub(crate) fn environment(plan: &Plan, scope: &crate::expr::Scope) -> Vec<String> {
    if let Some((def, _, len, _)) = scope.component_def {
        let mut env = Vec::new();
        if len > 0 {
            env.push("$p".into());
        }
        if scope.component_def_has_actions {
            env.push("$f".into());
        }
        if scope.component_def_has_slot {
            env.push("$s".into());
        }
        for role in crate::control::submit::parameters(plan, def) {
            env.push(role.parameter().into());
        }
        env.extend(scope.values(plan));
        return env;
    }
    if scope.root_text {
        Vec::new()
    } else if !crate::routes::joined(plan) {
        scope.values(plan)
    } else if crate::expr::indexed(plan) {
        vec!["items".into(), "indices".into()]
    } else {
        vec!["items".into()]
    }
}

pub(crate) fn inputs(plan: &Plan, scope: &crate::expr::Scope, mut deps: Vec<String>) -> String {
    if scope.flat {
        deps.extend(environment(plan, scope));
    }
    format!("[{}]", deps.join(","))
}

pub(crate) fn capture(plan: &Plan, scope: &crate::expr::Scope) -> String {
    match environment(plan, scope).as_slice() {
        [] => String::new(),
        [one] => format!(",{one}"),
        many => format!(",[{}]", many.join(",")),
    }
}

struct Column {
    nodes: [usize; 3],
    record: Value,
    key: ShapeKey,
}

#[derive(PartialEq)]
struct ShapeKey {
    properties: Vec<(usize, BindingKind, u16, Option<Value>)>,
    stringify: bool,
    action: exact_plan::ActionsId,
    fast: bool,
}

fn column(plan: &Plan, proof: &Plan, census: &Census, id: usize) -> Option<Column> {
    let literal = |code| {
        exact_plan::bytecode::is_literal(proof, proof.code(code)).then_some(())?;
        serde_json::from_str::<Value>(&crate::expr::expr(proof, code).ok()?).ok()
    };
    let root = plan.node(NodesId(id as u32));
    let children = |id: usize| plan.sole_children(Some(NodesId(id as u32)), root.arm);
    let only_child = |site| match children(site) {
        Some((&[child], [])) => Some(child),
        _ => None,
    };
    let button = only_child(id)?;
    let text = only_child(button)?;
    matches!(children(text), Some(([], []))).then_some(())?;
    let nodes = [id, button, text];
    let mut properties = Vec::new();
    let mut test_id = Value::Null;
    let mut text_binding = None;
    let (mut is_column, mut is_button) = (false, false);
    for (level, (site, kind)) in nodes
        .into_iter()
        .zip([NodeType::View, NodeType::Control, NodeType::Text])
        .enumerate()
    {
        let node = plan.node(NodesId(site as u32));
        if node.node_type != kind as u8
            || node.surface.is_some()
            || node.handlers.len != u32::from(level == 1)
            || census
                .sites
                .get(site)
                .is_some_and(|s| s.get("selections").is_some())
        {
            return None;
        }
        for index in node.bindings.iter() {
            let b = plan.binding(index);
            if crate::projection::props::hatch(&b) {
                continue;
            }
            if level == 2 && b.kind == BindingKind::Prop && b.id == PropId::Text as u16 {
                text_binding = Some(index);
                continue;
            }
            let value = literal(b.expr)?;
            if level == 1 && b.kind == BindingKind::Prop && b.id == PropId::TestId as u16 {
                value.as_str()?;
                test_id = value;
                properties.push((level, b.kind, b.id, None));
                continue;
            }
            (!b.written).then_some(())?;
            if level == 0 && b.kind == BindingKind::Style && b.id == StyleId::FlexDirection as u16 {
                is_column = value == "column";
            }
            if level == 1 && b.kind == BindingKind::Prop && b.id == PropId::Type as u16 {
                is_button = value == "button";
            }
            properties.push((level, b.kind, b.id, Some(value)));
        }
    }
    (is_column && is_button).then_some(())?;
    let binding = text_binding?;
    let expr = plan.binding(binding).expr;
    let (slot, stringify) = crate::bindings::stops::slot_text(plan, expr)?;
    (plan.slots[slot as usize].owner.is_none() && plan.router.is_none_or(|r| r.0 != slot))
        .then_some(())?;
    let slot = crate::resource::slots(plan).binary_search(&slot).ok()?;
    let handler_id = plan.node(NodesId(button as u32)).handlers.iter().next()?;
    let dialogs = &plan.facts.dialog_row_handlers;
    (!dialogs.borrow().contains(&handler_id.0)).then_some(())?;
    let handler = plan.handler(handler_id);
    (handler.event == EventKind::Press && !crate::routes::slide::press(plan, &handler))
        .then_some(())?;
    let action = plan.action(handler.action);
    (handler.args.len == action.params.len).then_some(())?;
    let body = action.body;
    crate::active::walk(plan, vec![body])
        .iter()
        .all(|i| match i.op {
            Opcode::LoadItem | Opcode::LoadBound | Opcode::LoadIndex => false,
            Opcode::LoadDerive => plan.derives[i.args[0] as usize].owner.is_none(),
            Opcode::LoadSlot | Opcode::StoreSlot => plan.slots[i.args[0] as usize].owner.is_none(),
            _ => true,
        })
        .then_some(())?;
    let mut record = vec![
        json!(id),
        json!(button),
        json!(text),
        json!(crate::bindings::runtime_id(plan, binding)),
        test_id,
        json!(slot),
    ];
    for arg in handler.args.iter() {
        record.push(literal(plan.arg(arg).expr)?);
    }
    let fast = !crate::leaf_updates::indices(plan, &[expr]).is_empty();
    Some(Column {
        nodes,
        record: Value::Array(record),
        key: ShapeKey {
            properties,
            stringify,
            action: handler.action,
            fast,
        },
    })
}

impl Shapes {
    pub fn select(plan: &Plan, census: &Census) -> Self {
        let mut out = Self::default();
        // A fragment can run in a shadow root, where currentScript cannot locate the table.
        if census.fragment.is_some()
            || !plan.facts.binding_graph.get()
            || crate::regions::eligible(plan)
        {
            return out;
        }
        // Literal projection cannot register a helper in the page being inspected.
        let proof = Plan::new(plan);
        let mut siblings: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (id, n) in plan.nodes.iter().enumerate().filter(|(_, n)| {
            n.node_type == NodeType::View as u8 && crate::regions::included(plan, n.parent, n.arm)
        }) {
            if let Some(row) = column(plan, &proof, census, id) {
                if in_list(plan, n.parent, n.arm) {
                    continue;
                }
                siblings
                    .entry((n.parent.map(|p| p.0), n.arm.map(|a| a.0)))
                    .or_default()
                    .push((n.order, row));
            }
        }
        for rows in siblings.values_mut() {
            rows.sort_by_key(|(order, _)| *order);
            for run in rows
                .chunk_by(|(a, x), (b, y)| a + 1 == *b && x.key == y.key)
                .filter(|r| r.len() > 1)
            {
                let group = out.groups.len();
                for (i, (_, row)) in run.iter().enumerate() {
                    for (level, id) in row.nodes.into_iter().enumerate() {
                        out.sites.insert(
                            id,
                            Site {
                                level,
                                group,
                                first: i == 0,
                                fast: row.key.fast,
                                stringify: row.key.stringify,
                            },
                        );
                    }
                }
                out.groups
                    .push(run.iter().map(|(_, r)| r.record.clone()).collect());
            }
        }
        out
    }
    pub fn site(&self, id: usize) -> Option<Site> {
        self.sites.get(&id).copied()
    }
    fn function(&self, action: Option<exact_plan::ActionsId>, body: String) -> String {
        let mut bodies = self.bodies.borrow_mut();
        let next = bodies.len();
        format!("shape{}", bodies.entry((action, body)).or_insert(next))
    }
    pub fn action(&self, handler: &exact_plan::HandlersRow, body: &str, mode_arg: &str) -> String {
        let params = (0..handler.args.len)
            .map(|i| format!("const p{i}=s[{}];", 6 + i))
            .collect::<String>();
        let result = pick(handler.event == exact_plan::EventKind::Hover, "return ");
        self.function(
            Some(handler.action),
            format!(
                "(e,s,k){{e.stopPropagation();{result}turn(({mode_arg})=>{{{params}{body}}})}}"
            ),
        )
    }
    // A shared row receives the site record, the instance key and the ordered
    // environment. The environment holds the values `kept` compares: current
    // dependencies followed by any lexical captures. These shapes capture no
    // lexical values beyond the key; a leaf supplies its dependencies on refresh.
    fn row_function(&self, body: &str) -> String {
        self.function(None, format!("(s,k,env){{{body}}}"))
    }
    pub fn row(&self, site: Site, row: String) -> Option<String> {
        let func = self.row_function(&format!("return {row}"));
        let at = site.level;
        let value = pick(!site.fast || at == 2, "shapeSlot(s[5])");
        let deps = format!("[{value}]");
        let call = if site.fast && at == 2 {
            let version = self.function(None, format!("(s){{return {deps}}}"));
            format!("leaf('n'+s[2],k,{version},{func},[s[5]],s,shapeEnv)")
        } else {
            format!("kept('n'+s[{at}],k,{deps},{func},s)")
        };
        if at > 0 {
            Some(call)
        } else if site.first {
            Some(format!("...shapeSites[{}].map(s=>{call})", site.group))
        } else {
            None
        }
    }
    pub fn text(&self, site: Site, dev: bool) -> String {
        let slot = "shapeSlot(s[5])";
        let value = choose(site.stringify, "String(env[0])", "env[0]");
        let count = if dev { "$work.bindings++;" } else { "" };
        let read = self.row_function(&format!("{count}return {value}"));
        format!("kept('binding:'+s[2]+':'+s[3],k,[{slot}],{read},s)")
    }
    pub fn data(&self) -> String {
        if self.groups.is_empty() {
            return String::new();
        }
        let data = crate::sanitize::escape_inline_script(&self.group_data());
        format!("<script type=\"application/json\">{data}</script>")
    }
    fn group_data(&self) -> String {
        serde_json::to_string(&self.groups).unwrap()
    }
    pub fn runtime(&self, plan: &Plan, slots: usize, inline: bool) -> String {
        if self.groups.is_empty() {
            return String::new();
        }
        // The page already declares one scalar per reached slot. The indexed read has
        // the same layout for every selection of sites over those declarations.
        let cases = (0..slots)
            .map(|i| format!("case {i}:return s{i};"))
            .collect::<String>();
        let mut js = if inline {
            format!(
                "const shapeSites={};",
                crate::sanitize::escape_inline_script(&self.group_data())
            )
        } else {
            "const shapeData=document.currentScript.previousElementSibling,shapeSites=JSON.parse(shapeData.textContent);shapeData.remove();".into()
        };
        let blocked = crate::control::Inert::for_plan(plan).blocks("this");
        js.push_str(&format!("function shapeSlot(i){{switch(i){{{cases}}}throw Error('Unknown shape slot; rebuild the page')}}function shapeDoor(e){{const row=this._row;if((this._k??this.dataset.k)!==row.key||this.disabled||{blocked})return 'Dropped';return row.action(e,row.site,row.instance)}}"));
        js.push_if(
            self.sites.values().any(|site| site.fast),
            "const shapeEnv=[];",
        );
        for ((_, body), i) in self.bodies.borrow().iter() {
            js.push_str(&format!("function shape{i}{body}"));
        }
        js
    }
    pub fn selected(&self) -> bool {
        !self.groups.is_empty()
    }
}

// Only iteration through the router's tabs and visit stacks supplies a visit key.
// A collection, including a collection nested directly in a routed document, keeps its row lowering.
fn in_list(plan: &Plan, parent: Option<NodesId>, arm: Option<ArmsId>) -> bool {
    let first = crate::mode::dom_parent(plan, parent, arm);
    if crate::mode::ancestry(plan, first).any(|id| plan.node(id).node_type == NodeType::List as u8)
    {
        return true;
    }
    let ancestry: Vec<_> = plan.arm_path(arm).map(|(_, id)| plan.region(id)).collect();
    let mut frames: Vec<Option<exact_plan::TypesId>> = Vec::new();
    for region in ancestry.into_iter().rev() {
        let mut item = None;
        if region.kind == exact_plan::RegionKind::Each {
            let Some(router) = plan.router else {
                return true;
            };
            let Some([load, operation]) = crate::plan::pair(plan, region.subject) else {
                return true;
            };
            let record = match load.op {
                Opcode::LoadSlot if load.args[0] == u64::from(router.0) => {
                    Some(plan.slot(router).ty)
                }
                Opcode::LoadItem => frames
                    .iter()
                    .rev()
                    .nth(load.args[0] as usize)
                    .copied()
                    .flatten(),
                _ => None,
            };
            if operation.op == Opcode::Field {
                item = record
                    .and_then(|ty| plan.type_(ty).fields.iter().nth(operation.args[0] as usize))
                    .map(|id| plan.field(id))
                    .filter(|field| matches!(plan.str(field.name), "tabs" | "stack"))
                    .and_then(|field| plan.type_(field.ty).elem);
            }
            if item.is_none()
                && !(load.op == Opcode::LoadSlot
                    && record.is_some()
                    && operation.op == Opcode::Call
                    && operation.args[0] == Stdlib::Stack as u64)
            {
                return true;
            }
        }
        frames.push(item);
    }
    false
}

/// Whether a shared function draws several sites, so that the caches pass the site and its inputs.
pub(crate) fn shared(plan: &Plan) -> bool {
    plan.facts.flat_view.get() || plan.facts.shapes.get().is_some_and(Shapes::selected)
}

#[cfg(test)]
mod alias_tests {
    use super::ViewFunctions;

    #[test]
    fn aliases_exact_cross_arm_duplicates_deterministically() {
        let shared_body = "const $stores=[];$stores.push(()=>{write(1,p0);});for(const s of $stores)s();";
        let make_worker = |prefix: &str, with_retained: bool| {
            let mut vf = ViewFunctions::with_prefix(prefix.into());
            if with_retained {
                let _ = vf.retained();
            }
            let a = vf.declare("k,p0", shared_body);
            let b = vf.declare("k,p0,p1", shared_body);
            (vf, a, b)
        };

        // Merge in order (arm 10, arm 2) vs (arm 2, arm 10) to simulate cold vs warm cache order.
        let (w10, n10, n10_diff) = make_worker("ca10_", true);
        let (w2, n2, _) = make_worker("ca2_", true);

        let mut order_a = ViewFunctions::default();
        order_a.merge_from(&w10);
        order_a.merge_from(&w2);
        let (aliased_a, saved_a) = order_a.alias_merged_duplicates();

        let mut order_b = ViewFunctions::default();
        order_b.merge_from(&w2);
        order_b.merge_from(&w10);
        let (aliased_b, saved_b) = order_b.alias_merged_duplicates();

        assert_eq!(aliased_a, 2);
        assert_eq!(aliased_a, aliased_b);
        assert_eq!(saved_a, saved_b);
        assert!(saved_a > 0);
        assert_eq!(order_a.test_snapshot(), order_b.test_snapshot());

        let js = order_a.take();
        // Lexicographically smaller name (`jca10_1` < `jca2_1`) is always canonical.
        assert!(js.contains(&format!("function {n10}(k,p0){{{shared_body}}}")));
        assert!(js.contains(&format!("const {n2}={n10};")));
        assert!(!js.contains(&format!("function {n2}(")));
        // Different parameter list is never merged with `(k,p0)`.
        assert!(js.contains(&format!("function {n10_diff}(k,p0,p1){{{shared_body}}}")));
    }

    #[test]
    fn rejects_identity_or_receiver_observable_callbacks_and_tiny_bodies() {
        // Long worker prefixes make empty-body `function jca20000_3(){}` (23 B) <= `const jca20000_3=jca10000_3;` (28 B),
        // pinning the exact `old_len > alias.len()` threshold alongside identity/receiver-observable rejections.
        let mut w1 = ViewFunctions::with_prefix("ca10000_".into());
        let mut w2 = ViewFunctions::with_prefix("ca20000_".into());
        let name_body = "return selfFn.name + ':' + p0 + '012345678901234567890123456789';";
        let this_body = "return this.dataset.k + ':' + p0 + '012345678901234567890123456789';";
        let args_body = "return arguments.length + p0 + '012345678901234567890123456789';";
        for body in [name_body, this_body, args_body] {
            w1.declare("p0", body);
            w2.declare("p0", body);
        }
        w1.declare("", "");
        w2.declare("", "");
        let mut merged = ViewFunctions::default();
        merged.merge_from(&w1);
        merged.merge_from(&w2);
        let (aliased, saved) = merged.alias_merged_duplicates();
        assert_eq!(aliased, 0);
        assert_eq!(saved, 0);

        // With short worker IDs, `return p0;` (31 B) > `const jca2_0=jca1_0;` (20 B) is legitimately profitable.
        let mut s1 = ViewFunctions::with_prefix("ca1_".into());
        let mut s2 = ViewFunctions::with_prefix("ca2_".into());
        let n1 = s1.declare("p0", "return p0;");
        let n2 = s2.declare("p0", "return p0;");
        let mut short_merged = ViewFunctions::default();
        short_merged.merge_from(&s1);
        short_merged.merge_from(&s2);
        let (s_aliased, s_saved) = short_merged.alias_merged_duplicates();
        assert_eq!(s_aliased, 1);
        assert_eq!(s_saved, format!("function {n2}(p0){{return p0;}}").len() - format!("const {n2}={n1};").len());
    }

    #[test]
    fn aliases_cross_prefix_worker_and_root_declarations_preserving_share_literals() {
        let body = "const items=env.at(-2);return ($work.bindings++,\0\"color:red;background:blue;\"\0);";
        let mut worker = ViewFunctions::with_prefix("ca9_".into());
        let worker_name = worker.declare("_,k,env", body);
        worker.literals = true;

        let mut root = ViewFunctions::default();
        let root_name = root.declare("_,k,env", body);
        root.merge_from(&worker);
        let (aliased, saved) = root.alias_merged_duplicates();
        assert_eq!(aliased, 1);
        assert!(saved > 0);

        let mut view = format!("[{root_name},{worker_name}]");
        root.share_literals(&mut view);
        let js = root.take();
        assert!(!js.contains('\0'));
        assert!(js.contains(&format!("const {worker_name}={root_name};")));
    }

    #[test]
    fn rejects_aliasing_when_constant_initializers_exist() {
        let body = "const $stores=[];$stores.push(()=>{write(1,p0);});for(const s of $stores)s();";
        let mut w1 = ViewFunctions::with_prefix("ca1_".into());
        let n1 = w1.declare("k,p0", body);
        let _ = w1.constant(&format!("{{press:{n1}}}"), None);
        let mut w2 = ViewFunctions::with_prefix("ca2_".into());
        let _ = w2.declare("k,p0", body);

        let mut merged = ViewFunctions::default();
        merged.merge_from(&w1);
        merged.merge_from(&w2);
        let (aliased, saved) = merged.alias_merged_duplicates();
        assert_eq!(aliased, 0);
        assert_eq!(saved, 0);
    }

    #[test]
    fn adversarial_identical_placeholder_numbers_with_different_closures_never_cross_alias() {
        // Worker A and Worker B both start with placeholder `$__ew_0__`, but bind DIFFERENT closures.
        // Worker C also starts with `$__ew_0__` and binds the SAME closure as Worker A.
        let mut wa = ViewFunctions::with_prefix("_a_".into());
        let mut wb = ViewFunctions::with_prefix("_b_".into());
        let mut wc = ViewFunctions::with_prefix("_c_".into());
        let tok_a = wa.event_wrappers.record(
            "e=>{e.stopPropagation();turn((mode)=>{write(1,111);})}".into(),
            &["k"],
        );
        let tok_b = wb.event_wrappers.record(
            "e=>{e.stopPropagation();turn((mode)=>{write(2,222);})}".into(),
            &["k"],
        );
        let tok_c = wc.event_wrappers.record(
            "e=>{e.stopPropagation();turn((mode)=>{write(1,111);})}".into(),
            &["k"],
        );
        assert_eq!(tok_a, "$__ew_0__");
        assert_eq!(tok_b, "$__ew_0__");
        assert_eq!(tok_c, "$__ew_0__");
        let body_a = format!("return {{tag:'button',key:'n1'+k,press:{tok_a}}}");
        let body_b = format!("return {{tag:'button',key:'n1'+k,press:{tok_b}}}");
        let body_c = format!("return {{tag:'button',key:'n1'+k,press:{tok_c}}}");
        // Bodies are byte-identical strings BEFORE marker remapping!
        assert_eq!(body_a, body_b);
        let na = wa.declare("_,k", &body_a);
        let nb = wb.declare("_,k", &body_b);
        let nc = wc.declare("_,k", &body_c);

        // Test both cold `(A, B, C)` and warm-reordered `(C, B, A)` merge orders.
        let run_order = |workers: [&ViewFunctions; 3]| {
            let mut root = ViewFunctions::default();
            for w in workers {
                root.merge_from(w);
            }
            let mut view = format!("[{na}('',''),{nb}('',''),{nc}('','')]");
            root.share_event_wrappers(&mut view);
            let (aliased, saved) = root.alias_merged_duplicates();
            (root.test_snapshot(), root.take(), view, aliased, saved)
        };
        let (snap1, js1, view1, aliased1, saved1) = run_order([&wa, &wb, &wc]);
        let (snap2, js2, _view2, aliased2, saved2) = run_order([&wc, &wb, &wa]);
        assert_eq!(snap1, snap2, "cold vs warm merge snapshot diverged");
        assert_eq!(aliased1, 1, "only C==A should alias, never B: {js1}");
        assert_eq!(aliased1, aliased2);
        assert_eq!(saved1, saved2);
        assert!(js1.contains(&format!("const {nc}={na};")), "C should alias canonical A: {js1}");
        assert!(js1.contains("write(2,222)") && js1.contains("write(1,111)"), "both closures must survive: {js1}");
        assert!(!js1.contains("$__ew_"), "no unresolved markers may remain: {js1}");

        // Execute in Bun to verify A & C invoke write(1,111) while B invokes write(2,222)!
        let script = format!(
            "const log=[];const write=(s,v)=>log.push([s,v]);const turn=f=>f();const ev={{stopPropagation(){{}}}};{js1}const rows={view1};rows.forEach(r=>r.press(ev));console.log(JSON.stringify(log));"
        );
        let r = crate::tests::bun::run(&script);
        assert!(r.status.success(), "bun failed: {}", String::from_utf8_lossy(&r.stderr));
        let out = String::from_utf8(r.stdout).unwrap();
        assert!(out.contains("[[1,111],[2,222],[1,111]]"), "wrong closure dispatch: {out}");
    }
}

#[cfg(test)]
mod vnode_family_tests {
    use super::ViewFunctions;
    use crate::{css_sheet::Sheet, expr::Scope, plan::Plan};

    #[test]
    fn leaf_vnode_and_container_b1_share_bodies_with_literal_child_keys() {
        let raw = exact_plan::Plan::default();
        let plan = Plan::new(&raw);
        let mut scope = Scope::at_arm(&plan, None);
        scope.flat = true;
        let sheet = Sheet::default();
        let mut vf = ViewFunctions::with_prefix("ca9_".into());

        let leaf = "{tag:'div',key:s+k,attrs:{'aria-hidden':true},text:\"icon\"}";
        assert_eq!(
            vf.callback_with_site(&plan, &scope, &sheet, leaf),
            vf.callback_with_site(&plan, &scope, &sheet, leaf)
        );

        let row_a = "{tag:'div',key:'n10'+k,attrs:{class:'e32'},text:kept(\"binding:10:100\",k,[d1(''),items,indices],jca9_0),children:[kept('n11',k,[],jca9_1)]}";
        let row_b = "{tag:'div',key:'n20'+k,attrs:{class:'e32'},text:kept(\"binding:20:100\",k,[d2(''),items,indices],jca9_2),children:[kept('n11',k,[],jca9_3)]}";
        let (tpl_a, desc_a) = crate::binding_elide::parameterize_container_row(10, row_a).unwrap();
        let (tpl_b, desc_b) = crate::binding_elide::parameterize_container_row(20, row_b).unwrap();
        assert_eq!(tpl_a, tpl_b);
        assert!(tpl_a.contains("kept('n11',"));
        assert_eq!(desc_a, "['n10','binding:10:100',d1,jca9_0,jca9_1]");
        assert_eq!(desc_b, "['n20','binding:20:100',d2,jca9_2,jca9_3]");
        assert_eq!(vf.static_descriptor(desc_a), "_vca9_(0)");
        assert_eq!(vf.static_descriptor(desc_b), "_vca9_(1)");
        assert_eq!(
            vf.callback_with_site(&plan, &scope, &sheet, &tpl_a),
            vf.callback_with_site(&plan, &scope, &sheet, &tpl_b)
        );

        let mut root = ViewFunctions::default();
        root.merge_from(&vf);
        let js = root.take();
        assert!(js.contains("let _vdca9_;function _vca9_(i){return (_vdca9_??=["));
        assert_eq!(js.matches("function jca9_").count(), 2);
        assert!(crate::binding_elide::parameterize_container_row(10, "{tag:'div',key:'n10'+k,text:s+d1('')}").is_none());
        assert!(crate::binding_elide::parameterize_container_row(10, "{tag:'div',key:'n10'+k,text:`${d1('')}`}").is_none());
        // Supports shortened base-62 worker prefixes `j_<b62>_<b62>` and `jd<b62>_<b62>`.
        let row_b62 = "{tag:'div',key:'n30'+k,children:[kept('n31',k,[],j_2a_0),kept('n32',k,[],jd1Z_9a)]}";
        let (_, desc_b62) = crate::binding_elide::parameterize_container_row(30, row_b62).unwrap();
        assert_eq!(desc_b62, "['n30',j_2a_0,jd1Z_9a]");
    }

    #[test]
    fn multi_derive_distinguishes_callfn_dedups_slots_and_guards_templates() {
        use std::collections::HashSet;
        let allowed_d = HashSet::from([10u32, 20u32]);
        let allowed_l = HashSet::from([3599u32]);
        let expr_a = "($work.bindings++,((routeLocal(3599,k).value)?(d10(k)+d20(k)+d10(k)):d7(k)))";
        let (tpl_a, holes_a) = crate::bindings::rewrite_binding_refs(expr_a, &allowed_d, &allowed_l, None, None).unwrap();
        assert_eq!(holes_a, vec!["3599", "d10", "d20"]);
        assert_eq!(tpl_a, "($work.bindings++,((routeLocal(s[0],k).value)?(s[1](k)+s[2](k)+s[1](k)):d7(k)))");
        let with_str = "($work.bindings++,\"d10(routeLocal(3599,\"+`d10(`+d10(k)+d20(k))";
        let (tpl_s, holes_s) = crate::bindings::rewrite_binding_refs(with_str, &allowed_d, &allowed_l, None, None).unwrap();
        assert!(tpl_s.contains("\"d10(routeLocal(3599,\"") && tpl_s.contains("`d10(`"));
        assert_eq!(holes_s, vec!["d10", "d20"]);
        assert!(crate::bindings::rewrite_binding_refs("($work.bindings++,`${d10(k)}`+d20(k))", &allowed_d, &allowed_l, None, None).is_none());
        assert!(crate::bindings::rewrite_binding_refs("($work.bindings++,s+d10(k)+d20(k))", &allowed_d, &allowed_l, None, None).is_none());
        // Single-routeLocal zero-derive binding (`site = <slot_id>` without descriptor array).
        let rl_only = "($work.bindings++,$mcss('height',((routeLocal(4063,k).value)?2:1),'px'))";
        let (tpl_rl, holes_rl) = crate::bindings::rewrite_binding_refs(rl_only, &HashSet::new(), &HashSet::from([4063u32]), None, Some(4063)).unwrap();
        assert_eq!(tpl_rl, "($work.bindings++,$mcss('height',((routeLocal(s,k).value)?2:1),'px'))");
        assert!(holes_rl.is_empty());
    }

    #[test]
    fn integrated_vnode_binding_and_region_helpers_preserve_identity_reachability_and_routes() {
        let source = r#"routes nav:
  home "/" render=build:
    detail "/detail" render=build
type Item = { id: string, tags: string[], note: string? }
component App:
  state flag = true
  state x = 1
  state y = 2
  derive da = x * 10
  derive db = y * 20
  derive d_dead = x + 774411
  state items: Item[] = [Item(id="a", tags=["t1", "t2"], note=some("hi")), Item(id="b", tags=["t3"], note=none)]
  action toggle:
    flag = !flag
    x = x + 1
    y = y + 1
  action go_detail:
    nav = push(nav, path("detail"))
  view:
    column navigationKey=`${top(nav).id}`:
      button press=toggle:
        text "Toggle"
      button press=go_detail:
        text "Detail"
      for entry in stack(nav) key=entry.id:
        column navigationKey=`${entry.id}`:
          if entry.name == "home":
            column:
              text `${da + db}`
              text `${da + db}`
              if flag:
                text "Yes1"
              else:
                text "No1"
              if flag:
                text "Yes2"
              for row in items key=row.id:
                column:
                  match row.note:
                    some(n):
                      text `${n}`
                    none:
                      text "empty"
                  for tag in row.tags key=tag:
                    text `${row.id}:${tag}`
          if entry.name == "detail":
            text "DetailPage"
"#;
        let manifest = r#"{"name":"Combo","app":{"id":"test.combo","name":"Combo"}}"#;
        for development in [false, true] {
            let (dir, built) = crate::tests::build_app(manifest, source, development);
            assert_eq!(built.exit_code, 0, "dev={development}: {:?}", built.findings);
            let html = std::fs::read_to_string(dir.path().join("out/index.html")).unwrap();
            assert!(html.contains("return (c?y:n)(k,[undefined,...a]"), "dev={development}");
            assert!(html.contains("return c?y(k,[undefined,...a]"), "dev={development}");
            assert!(html.contains("return v===null?n(k,[undefined,...a]"), "dev={development}");
            assert!(html.contains("\"home\"))?j") || html.contains("\"home\")?j"), "dev={development}: route selector must stay literal");
            for expected in [">50<", "Yes1", "Yes2", "hi", "empty", "a:t1", "a:t2", "b:t3"] {
                assert!(html.contains(expected), "dev={development}: missing {expected}");
            }
            if development {
                let desc_body = html.split("let _vd").nth(1).unwrap_or("").split('}').next().unwrap_or("");
                assert!(desc_body.contains("d0") && desc_body.contains("d1"), "live derives must stay reachable via _vd: {desc_body}");
                assert!(!desc_body.contains("d2"), "dead derive d2 must not enter _vd: {desc_body}");
            }
        }
    }

    #[test]
    fn compact_binding_key_avoids_node_bloat_for_unique_ids_and_separates_shared_ids() {
        let src = "component App:\n  state x = 1\n  action bump:\n    x = x + 1\n  view:\n    column:\n      button \"B\" press=bump\n      text `${x}`\n      text `${x + 1}`\n      text `${x + 2}`\n";
        let mut raw = contract::compile(src).unwrap();
        let bound_nodes: Vec<_> = raw
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.bindings.len > 0)
            .map(|(i, n)| (i, n.bindings))
            .collect();
        assert!(bound_nodes.len() >= 3);
        let (n_unique, r_unique) = bound_nodes[0];
        let (n_shared_a, r_shared) = bound_nodes[1];
        let (n_shared_b, _) = bound_nodes[2];
        let b_unique = r_unique.iter().next().unwrap();
        let b_shared = r_shared.iter().next().unwrap();
        // Share `b_shared` across `n_shared_a` and `n_shared_b` (simulating dynamic binding range sharing).
        raw.nodes.to_mut()[n_shared_b].bindings = r_shared;
        let plan = Plan::new(&raw);
        // Unique binding emits compact `"binding:<b62>"` (2 parts, no node prefix).
        let ku = crate::bindings::compact_binding_key(&plan, n_unique, b_unique);
        assert!(ku.starts_with("\"binding:") && ku.matches(':').count() == 1, "unique key: {ku}");
        // Shared binding across two nodes emits distinct node-qualified base-62 keys (3 parts).
        let ka = crate::bindings::compact_binding_key(&plan, n_shared_a, b_shared);
        let kb = crate::bindings::compact_binding_key(&plan, n_shared_b, b_shared);
        assert!(ka.starts_with("\"binding:") && ka.matches(':').count() == 2, "shared a: {ka}");
    #[test]
    fn nested_descriptor_decl_avoids_self_recursion_and_keeps_table_atomic_on_error() {
        let mut vf = crate::shapes::ViewFunctions::with_prefix("_2Fn_".to_owned());
        let child = vf.static_descriptor("['n9611','binding:drC']".to_owned());
        assert_eq!(child, "_v_2Fn_(0)");
        let parent = vf.static_descriptor(format!("['n9609','n9610',{child}]"));
        assert_eq!(parent, "_v_2Fn_(1)");
        let emitted = vf.take();
        assert!(emitted.contains("const a=[];"), "expected atomic local array init: {emitted}");
        assert!(emitted.contains("a[1]=['n9609','n9610',a[0]];"), "expected lower-index rewrite: {emitted}");
        let ok_script = format!(
            "{emitted}\nconst p = _v_2Fn_(1); const c = _v_2Fn_(0); if (!Array.isArray(p) || p[2] !== c || c[0] !== 'n9611') throw Error('bad nested descriptor');"
        );
        let status = std::process::Command::new("node")
            .args(["-e", &ok_script])
            .status()
            .expect("node available");
        assert!(status.success(), "nested descriptor Node runtime check failed");
        let mut vf_err = crate::shapes::ViewFunctions::with_prefix("_err_".to_owned());
        let c0 = vf_err.static_descriptor("['ok']".to_owned());
        let _ = vf_err.static_descriptor(format!("[{c0},boom()]"));
        let emitted_err = vf_err.take();
        let err_script = format!(
            "let n=0; function boom(){{ if (++n === 1) throw Error('transient'); return 42; }}\n{emitted_err}\nlet threw=false; try{{ _v_err_(1); }}catch(e){{ threw=true; }}\nif (!threw) throw Error('expected throw');\nconst retry = _v_err_(1); if (retry[0][0] !== 'ok' || retry[1] !== 42) throw Error('partial table leaked');"
        );
        let status_err = std::process::Command::new("node")
            .args(["-e", &err_script])
            .status()
            .expect("node available");
        assert!(status_err.success(), "atomic _vd error recovery check failed");
    }
        assert!(kb.starts_with("\"binding:") && kb.matches(':').count() == 2, "shared b: {kb}");
        assert_ne!(ka, kb);
        // Base-62 compactness check for large node ID.
        let big_shared = crate::bindings::compact_binding_key(&plan, 40000, b_shared);
        assert!(big_shared.starts_with("\"binding:") && big_shared.len() < format!("\"binding:40000:{}\"", b_shared.0).len());

        // Warm-edit transition: unique -> shared -> unique must produce disjoint keys (never alias old slot)
        // and change `is_shared_binding` (which is hashed into `dev_preemit_cache`).
        let mut raw_u = contract::compile(src).unwrap();
        let k_before = {
            let plan_u = Plan::new(&raw_u);
            assert!(!crate::bindings::is_shared_binding(&plan_u, b_shared));
            crate::bindings::compact_binding_key(&plan_u, n_shared_a, b_shared)
        };
        assert_eq!(k_before.matches(':').count(), 1);

        raw_u.nodes.to_mut()[n_shared_b].bindings = r_shared;
        let (k_during_a, k_during_b) = {
            let plan_s = Plan::new(&raw_u);
            assert!(crate::bindings::is_shared_binding(&plan_s, b_shared));
            (
                crate::bindings::compact_binding_key(&plan_s, n_shared_a, b_shared),
                crate::bindings::compact_binding_key(&plan_s, n_shared_b, b_shared),
            )
        };
        assert_ne!(k_before, k_during_a, "shared key must not alias prior unique key");
        assert_ne!(k_during_a, k_during_b, "two nodes sharing BindingsId must get distinct keys");

        // Revert back to unique: key returns cleanly without colliding with either shared key.
        let orig_b = bound_nodes[2].1;
        raw_u.nodes.to_mut()[n_shared_b].bindings = orig_b;
        let plan_back = Plan::new(&raw_u);
        let k_after = crate::bindings::compact_binding_key(&plan_back, n_shared_a, b_shared);
        assert!(!crate::bindings::is_shared_binding(&plan_back, b_shared));
        assert_eq!(k_after, k_before);
        assert_ne!(k_after, k_during_a);

        // Actual UTF-8 size comparison vs unconditional decimal `"binding:<node>:<rid>"` on this fixture.
        let mut compact_bytes = 0usize;
        let mut decimal_node_bytes = 0usize;
        for (nid, range) in &bound_nodes {
            for bid in range.iter() {
                compact_bytes += crate::bindings::compact_binding_key(&plan_back, *nid, bid).len();
                decimal_node_bytes += format!("\"binding:{nid}:{}\"", crate::bindings::runtime_id(&plan_back, bid)).len();
            }
        }
        assert!(compact_bytes < decimal_node_bytes, "expected compact={compact_bytes} < decimal={decimal_node_bytes}");
        eprintln!("COMPACT_KEY_FIXTURE_UTF8 compact={compact_bytes}B decimal_node={decimal_node_bytes}B saved={}B", decimal_node_bytes - compact_bytes);
    }
}

#[cfg(test)]
#[path = "shapes_tests.rs"]
mod tests;

/// The lexical inputs an action would lose if moved out of the view.
pub(crate) fn action_inputs(
    plan: &Plan,
    scope: &crate::expr::Scope,
    action: &exact_plan::ActionsRow,
    js: &str,
) -> Result<Vec<String>, String> {
    let names = action_names(plan, scope, action);
    let required: Vec<_> = names.iter().map(String::as_str).collect();
    crate::chunk_api::missing_session_helpers(js, &required)
}

fn action_names(
    plan: &Plan,
    scope: &crate::expr::Scope,
    action: &exact_plan::ActionsRow,
) -> Vec<String> {
    let mut locals = environment(plan, scope);
    locals.extend((0..action.params.len).map(|i| format!("p{i}")));
    let prefix = ["e", "k", "$ids", crate::window_mode::argument(plan)];
    locals.extend(prefix.map(str::to_owned));
    locals
}

