//! Route, conditional and keyed arms share the lexical layout used by the view.
use crate::control_emission::{choose, optional};
use crate::{
    census::Census,
    expr::Scope,
    plan::Plan,
    shapes::{capture, environment},
};
use exact_plan::{ArmsId, RegionKind, RegionsId};

pub(super) fn initializers(
    plan: &Plan,
    owner: ArmsId,
    census: &mut Census,
    scope: &Scope,
) -> Vec<String> {
    let mut initializers = Vec::new();
    #[cfg(test)]
    crate::census::record_visit(&plan.facts.publication_work.arm_emissions);
    let locals = plan.local_slots(owner);
    if locals.is_empty() {
        return initializers;
    }
    if scope.instances
        || locals.iter().any(|&(_, id)| plan.delayed_slot(id as usize))
        || plan
            .component_def_frames
            .iter()
            .any(|df| df.slots.len > 0 && plan.component_def(df.def).arm == owner)
    {
        for &(i, id) in locals {
            let slot = &plan.slots[id as usize];
            let mutation = plan.conditional_mutations().get(&id);
            initializers.push(if let Some(&index) = mutation {
                if plan.mutation_status(index).is_some() {
                    let args = environment(plan, scope).join(",");
                    format!("routeLocal({i},k).args=[{args}]")
                } else {
                    format!("routeLocal({i},k).mutation={index}")
                }
            } else if plan.delayed_slot(id as usize) {
                let value = crate::list_maximum::admit(
                    plan,
                    slot.ty,
                    census.expression(plan, slot.init, scope, &format!("slot:{id}")),
                    plan.str(slot.name),
                );
                format!("routeLocal({i},k,()=>{value})")
            } else if plan.direct_local_defaults() {
                format!("routeLocal({i},k,()=>s{i})")
            } else {
                format!("routeLocal({i},k)")
            });
        }
    }
    initializers
}

// A sibling push replaces the tab's stack. A visit that reads no tab item
// can keep its descriptor and membership inputs on the same lexical values.
fn unused_tab(plan: &Plan, scope: &Scope, visit: RegionsId) -> bool {
    let Some(tab) = crate::route_scroll::entry_tabs(plan, visit).flatten() else {
        return false;
    };
    if !scope.only_item_frame(tab)
        || plan
            .facts
            .outer_item_reads
            .borrow()
            .contains_key(&(tab, visit))
    {
        return false;
    }
    // A surrounding declaration can read the tab from its own scope even
    // when the visit only reads the declaration's result.
    let inherited = |owner: Option<ArmsId>| {
        owner.is_some_and(|arm| scope.in_region_scope(plan.arm(arm).region))
    };
    !plan.slots.iter().any(|slot| inherited(slot.owner))
        && !plan.derives.iter().any(|derive| inherited(derive.owner))
}

// A key and body reading only a group label need not compare the entire
// list of siblings once per row. Project the group once, outside the loop.
fn group_inputs(plan: &Plan, scope: &Scope, row: RegionsId) -> Option<String> {
    use exact_plan::Opcode;
    let subject = plan.region(row).subject;
    let (base, offset) = match crate::plan::direct(plan, subject) {
        Some(op) if op.op == Opcode::LoadDerive => {
            let d = &plan.derives[op.args[0] as usize];
            (d.body, scope.owner(plan, d.owner).ok()?.shift())
        }
        _ => (subject, 0),
    };
    let [load, field] = crate::plan::pair(plan, base)?;
    if load.op != Opcode::LoadItem || field.op != Opcode::Field {
        return None;
    }
    let depth = load.args[0] + u64::from(offset);
    let group = scope.frame_region(depth)?;
    if plan.region(group).kind != RegionKind::Each
        || crate::route_scroll::visits(plan, row).is_some()
        || crate::route_scroll::router_tabs(plan, group)
        || crate::route_scroll::visits(plan, group).is_some()
        || plan.presenting_stack(group).is_some()
    {
        return None;
    }
    let value = match plan.facts.outer_item_reads.borrow().get(&(group, row)) {
        None => "undefined".into(),
        Some(fields) if fields.contains(&None) || fields.contains(&Some(field.args[0])) => {
            return None
        }
        Some(fields) => {
            let used = fields
                .iter()
                .flatten()
                .map(|i| format!("j==={i}"))
                .collect::<Vec<_>>()
                .join("||");
            format!("v.map((x,j)=>{used}?x:undefined)")
        }
    };
    let at = scope.frame_offset(plan, depth);
    Some(format!(",items.map((v,i)=>i==={at}?{value}:v)"))
}

#[allow(clippy::too_many_arguments, reason = "Grouping adds a one-use type.")]
/// Parse a single-element `[kept(<key>,k,[<deps>],<fn>[,<extra>])]` arm-array expression.
fn parse_single_kept_arm(expr: &str) -> Option<(&str, &str, &str, Option<&str>)> {
    let inner = expr.strip_prefix("[kept(")?.strip_suffix(")]")?;
    let mut args = Vec::with_capacity(5);
    let bytes = inner.as_bytes();
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' | b'"' | b'`' => {
                let q = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                continue;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                args.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    args.push(&inner[start..]);
    if (args.len() != 4 && args.len() != 5) || args[1] != "k" {
        return None;
    }
    let deps = args[2].strip_prefix('[')?.strip_suffix(']')?;
    Some((args[0], deps, args[3], args.get(4).copied()))
}

/// Check whether `s` mentions identifier `ident` (outside property access).
fn mentions_ident(s: &str, ident: &str) -> bool {
    let bytes = s.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = s[from..].find(ident) {
        let at = from + rel;
        let before_ok = at == 0 || !matches!(bytes[at - 1], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'$' | b'.');
        let end = at + ident.len();
        let after_ok = end == bytes.len() || !matches!(bytes[end], b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'$');
        if before_ok && after_ok {
            return true;
        }
        from = at + 1;
    }
    false
}
pub(super) fn emit(
    plan: &Plan,
    census: &mut Census,
    scope: &Scope,
    id: usize,
    kind: RegionKind,
    subject: &str,
    key: impl FnOnce(&Scope) -> Result<String, String>,
    item: &str,
    index: Option<&str>,
    arms: &[(Option<String>, Scope)],
    lazy: Option<crate::list_window::Window>,
) -> Result<String, String> {
    let joined = scope.uses_route_frames(plan);
    // Shared route modules and whole documents must agree on every sibling ID.
    let compact = !census.development && plan.router.is_none();
    let env = environment(plan, scope);
    let params: String = env.iter().map(|name| format!(",{name}")).collect();
    // A condition binds no row. Keep short branches in the caller unless the
    // loader can move views to route modules. Split panes use one document.
    let inline = kind == RegionKind::When
        && joined
        && !scope.root_text
        && !census.development
        && *plan.facts.inline_arms.get_or_init(|| {
            crate::routes::split::selected(plan) || !crate::regions::data_blockers(plan).is_empty()
        });
    let mut render = |expr: &Option<String>, arm: &Scope, args: &str| {
        let Some(expr) = expr else {
            return "[]".to_owned();
        };
        if expr == "[]" || (inline && expr.len() <= 128) {
            return expr.clone();
        }
        let names = environment(plan, arm);
        // Compact single-element `[kept(...)]` arm-array wrappers when `names == ["items", "indices"]`.
        // Stays a hoisted `function` declaration so route-arm splitting (`data_arms::split`) and
        // `_w`/`_m` helpers work identically, while sharing repeated `[kept(n,k,[a,b],f,...)]` bodies.
        if names.len() == 2 && names[0] == "items" && names[1] == "indices" {
            if let Some((key, deps, f, extra)) = parse_single_kept_arm(expr) {
                let compact = if deps == "items,indices" {
                    match extra {
                        Some(e) if e == key => {
                            let h = census.view_functions.declare("n,k,a,b,f", "return [kept(n,k,[a,b],f,n)]");
                            Some(("k,a,b", format!("return {h}({key},k,a,b,{f})")))
                        }
                        None => {
                            let h = census.view_functions.declare("n,k,a,b,f", "return [kept(n,k,[a,b],f)]");
                            Some(("k,a,b", format!("return {h}({key},k,a,b,{f})")))
                        }
                        Some(s) => {
                            let h = census.view_functions.declare("n,k,a,b,f,s", "return [kept(n,k,[a,b],f,s)]");
                            Some(("k,a,b", format!("return {h}({key},k,a,b,{f},{s})")))
                        }
                    }
                } else if let Some(prefix) = deps.strip_suffix(",items,indices") {
                    if !mentions_ident(prefix, "items") && !mentions_ident(prefix, "indices") {
                        match extra {
                            Some(e) if e == key => {
                                let h = census.view_functions.declare("n,k,d,f", "return [kept(n,k,d,f,n)]");
                                Some(("k,a,b", format!("return {h}({key},k,[{prefix},a,b],{f})")))
                            }
                            None => Some(("k,a,b", format!("return [kept({key},k,[{prefix},a,b],{f})]"))),
                            Some(s) => Some(("k,a,b", format!("return [kept({key},k,[{prefix},a,b],{f},{s})]"))),
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((c_params, c_body)) = compact {
                    let orig_len = "k,items,indices".len() + "return ".len() + expr.len();
                    if c_params.len() + c_body.len() < orig_len {
                        let name = census.view_functions.declare(c_params, &c_body);
                        return format!("{name}(k{args})");
                    }
                }
            }
        }
        let mut params = vec!["k".to_owned()];
        params.extend(names);
        let name = census
            .view_functions
            .declare(&params.join(","), &format!("return {expr}"));
        format!("{name}(k{args})")
    };
    // The documents together determine the routes that can select this arm.
    let selects = |census: &mut Census, yes: &str| {
        if census.route_targets.contains(id) {
            if let Some((arm, _)) = yes.split_once('(') {
                census
                    .route_selectors
                    .insert((subject.into(), arm.into()), id);
            }
        }
    };
    let got = match (kind, arms) {
        (RegionKind::When, arms) => {
            let mut side = |index: usize| match arms.get(index) {
                Some((arm, scope)) => render(arm, scope, &params),
                None => "[]".into(),
            };
            if let Some(&branch) = plan.baked_arms().get(&RegionsId(id as u32)) {
                side(branch)
            } else {
                let (yes, no) = (side(0), side(1));
                if yes == "[]" && no == "[]" {
                    return Ok("...[]".into());
                }
                selects(census, &yes);
                let route_selector = census.route_targets.contains(id)
                    || (plan.router.is_some()
                        && crate::regions::data_arms::subject_reads_route(plan, id, false));
                if joined && !route_selector {
                    let yes_fn = yes.strip_suffix(&format!("(k{params})"));
                    let no_fn = no.strip_suffix(&format!("(k{params})"));
                    let frame_args = if index.is_some() {
                        "[undefined,...a],[undefined,...b]"
                    } else {
                        "[undefined,...a]"
                    };
                    let helper_params = if index.is_some() { "c,k,a,b,y,n" } else { "c,k,a,y,n" };
                    let call_env = if index.is_some() { "items,indices" } else { "items" };
                    match (yes_fn, no_fn) {
                        (Some(yf), Some(nf)) => {
                            let h = census.view_functions.declare(
                                helper_params,
                                &format!("return (c?y:n)(k,{frame_args})"),
                            );
                            format!("{h}({subject},k,{call_env},{yf},{nf})")
                        }
                        (Some(yf), None) if no == "[]" => {
                            let h_params = if index.is_some() { "c,k,a,b,y" } else { "c,k,a,y" };
                            let h = census.view_functions.declare(
                                h_params,
                                &format!("return c?y(k,{frame_args}):[]"),
                            );
                            format!("{h}({subject},k,{call_env},{yf})")
                        }
                        _ => format!("({subject}?{yes}:{no})"),
                    }
                } else {
                    format!("({subject}?{yes}:{no})")
                }
            }
        }
        (RegionKind::Match, [(some, some_scope), (none, none_scope)]) => {
            let some_args = if joined {
                let position = choose(index.is_some(), ",undefined", "");
                format!(",[{item}{position},...items]")
            } else {
                format!("{params},{item}")
            };
            let some = render(some, some_scope, &some_args);
            let none = render(none, none_scope, &params);
            if some == "[]" && none == "[]" {
                return Ok("...[]".into());
            }
            if joined {
                let some_fn = some.strip_suffix(&format!("(k{some_args})"));
                let none_fn = none.strip_suffix(&format!("(k{params})"));
                let some_frame = if index.is_some() {
                    "[v,...a],[undefined,...b]"
                } else {
                    "[v,...a]"
                };
                let none_frame = if index.is_some() {
                    "[undefined,...a],[undefined,...b]"
                } else {
                    "[undefined,...a]"
                };
                let call_env = if index.is_some() { "items,indices" } else { "items" };
                match (some_fn, none_fn) {
                    (Some(sf), Some(nf)) => {
                        let hp = if index.is_some() { "v,k,a,b,s,n" } else { "v,k,a,s,n" };
                        let h = census.view_functions.declare(
                            hp,
                            &format!("return v===null?n(k,{none_frame}):s(k,{some_frame})"),
                        );
                        format!("{h}({subject},k,{call_env},{sf},{nf})")
                    }
                    (Some(sf), None) if none == "[]" => {
                        let hp = if index.is_some() { "v,k,a,b,s" } else { "v,k,a,s" };
                        let h = census.view_functions.declare(
                            hp,
                            &format!("return v===null?[]:s(k,{some_frame})"),
                        );
                        format!("{h}({subject},k,{call_env},{sf})")
                    }
                    _ => {
                        let select = census.view_functions.declare(
                            &format!("k{params},{item}"),
                            &format!("return {item}===null?{none}:{some}"),
                        );
                        format!("{select}(k{params},{subject})")
                    }
                }
            } else {
                let select = census.view_functions.declare(
                    &format!("k{params},{item}"),
                    &format!("return {item}===null?{none}:{some}"),
                );
                format!("{select}(k{params},{subject})")
            }
        }
        (RegionKind::Each, [(arm, _)]) => {
            let item_scope = scope
                .with(Some(item.into()), index.map(str::to_owned), false)
                .in_region(id as u32);
            // In an indexed view each key would copy the parent array.
            let key_arguments = joined && index.is_some() && !census.development;
            let key_expr = if key_arguments {
                key(&item_scope.clone().key_arguments())?
            } else {
                key(&item_scope)?
            };
            let row = RegionsId(id as u32);
            let parent = if joined && scope.instances && unused_tab(plan, scope, row) {
                // Only the tab index may still be read in this visit.
                choose(
                    index.is_some(),
                    ",items.map((v,i)=>i%2?v:undefined)",
                    ",[],",
                )
                .into()
            } else if joined && scope.flat && lazy.is_none() {
                group_inputs(plan, scope, row).unwrap_or_else(|| capture(plan, scope))
            } else {
                capture(plan, scope)
            };
            let pattern = index.map_or_else(|| item.into(), |i| format!("[{item},{i}]"));
            let layout = match (joined, env.as_slice()) {
                (true, _) => ",a".into(),
                (false, []) => String::new(),
                (false, [one]) => format!(",{one}"),
                (false, many) => format!(",[{}]", many.join(",")),
            };
            let frames = optional(joined, || {
                let position = index.map_or_else(String::new, |i| format!(",{i}"));
                format!("const items=[{item}{position},...a];")
            });
            // Match the lowered expression so a guard or a projection on an
            // outer frame can never be dropped with the unused parameters.
            let simple = key_expr.strip_prefix(item).filter(|path| {
                path.is_empty()
                    || path
                        .strip_prefix('[')
                        .and_then(|s| s.strip_suffix(']'))
                        .is_some_and(|field| field.parse::<u32>().is_ok())
            });
            // A single list outside a component has no other key function to share.
            let share = compact
                && !joined
                && (scope.component_def.is_some()
                    || *plan.facts.multiple_lists.get_or_init(|| {
                        plan.regions
                            .iter()
                            .filter(|r| r.kind == RegionKind::Each)
                            .nth(1)
                            .is_some()
                    }));
            let key = if share && index == Some(key_expr.as_str()) {
                census.view_functions.declare("v", "return v[1]")
            } else if let Some(path) = simple.filter(|_| share) {
                let value = choose(index.is_some(), "v[0]", "v");
                census
                    .view_functions
                    .declare("v", &format!("return {value}{path}"))
            } else {
                // Calls to a derived value can still pass the complete frame.
                let key_frames = choose(!key_arguments || key_expr.contains("items"), &frames, "");
                census.view_functions.declare(
                    &format!("{pattern},[k{layout}]"),
                    &format!("{key_frames}return {key_expr}"),
                )
            };
            let compared = plan.facts.compared_rows.borrow();
            let instance = if scope.qualified_keys {
                if compared.contains_key(&id) {
                    // A root item supplies the complete key. Its numeric spelling
                    // and occurrence count need no further JSON escaping.
                    format!(
                        r#"typeof {item}==='number'?'[[{id},"'+key+'"]]':JSON.stringify([[{id},key]])"#
                    )
                } else if compact && scope.component_def.is_some() {
                    format!("parentKey.slice(0,-1)+',[{id},'+JSON.stringify(key)+']]'")
                } else if compact
                    && (plan.facts.release_single_session || !plan.component_uses.is_empty())
                    && plan.keyed_fills().is_empty()
                    && !plan
                        .lexical_arms(plan.regions[id].arm)
                        .into_iter()
                        .any(|(_, region)| plan.region(region).kind == RegionKind::Each)
                {
                    format!("'[[{id},'+JSON.stringify(key)+']]'")
                } else if plan.facts.tx_split || plan.facts.release_single_session {
                    format!(
                        "(parentKey?parentKey.slice(0,-1)+',':'[')+'[{id},'+JSON.stringify(key)+']]'"
                    )
                } else if census.development {
                    let qk = census.view_functions.declare(
                        "p,r,k",
                        "return JSON.stringify([...JSON.parse(p||'[]'),[r,k]])",
                    );
                    format!("{qk}(parentKey,{id},key)")
                } else {
                    format!("JSON.stringify([...JSON.parse(parentKey||'[]'),[{id},key]])")
                }
            } else {
                format!("'r{id}:'+key")
            };
            let parent_key = choose(
                joined && plan.facts.parent_keys.borrow().contains(&row),
                "items.parentKey=parentKey;",
                "",
            );
            let arm = arm.as_deref().unwrap_or("[]");
            let mut row_function = |value: &str| {
                census.view_functions.declare(
                    &format!("{pattern},key,[parentKey{layout}]"),
                    &format!("const k={instance};{frames}{parent_key}return {value}"),
                )
            };
            let row = row_function(arm);
            if let Some(window) = lazy {
                census.list_windows.include_lazy(window);
                // A row out of view keeps its height without a new drawing while these stay the same.
                let inputs = if window.row_content() {
                    let (_, row_scope) = &arms[0];
                    let deps = plan
                        .facts
                        .binding_graph
                        .get()
                        .then(|| crate::bindings::row_plan(plan, window.row_root, row_scope))
                        .transpose()?;
                    match deps {
                        Some(row) => {
                            let values = crate::shapes::inputs(plan, row_scope, row.deps);
                            let name = row_function(&values);
                            format!(",{name}")
                        }
                        None => ",null".into(),
                    }
                } else {
                    String::new()
                };
                let labelled = match window.section_gap {
                    Some(gap) => {
                        let shown = gap.labelled(plan, &item_scope)?;
                        let name = census.view_functions.declare(
                            &format!("{pattern},[k{layout}]"),
                            &format!("{frames}return {shown}"),
                        );
                        format!(",{name}")
                    }
                    None => String::new(),
                };
                return Ok(format!(
                    "windowEach({subject},{key},{row},[k{parent}],'n{}',{id},{}{inputs}{labelled})",
                    window.row_root,
                    usize::from(window.item_only_key)
                ));
            }
            let list_expr = if census.data_regions {
                if let Some(gate) = crate::regions::data_split::tab_panel_active_expr(
                    plan,
                    RegionsId(id as u32),
                    scope,
                ) {
                    format!("(({gate})?{subject}:[])")
                } else {
                    subject.to_owned()
                }
            } else {
                subject.to_owned()
            };
            if let Some(slots) = compared.get(&id) {
                let selectors = crate::resource::comma(slots.iter().map(|s| format!("s{s}")));
                let source = super::range_rows::filter_source(plan, id)
                    .filter(|id| plan.facts.derive_functions.borrow().contains_key(id))
                    .map(|id| {
                        plan.facts.filtered_rows.set(true);
                        format!(",deriveCache.get('{id}|')?.value")
                    })
                    .unwrap_or_default();
                format!(
                    "viewportEach({id},[{selectors}],{list_expr},{key},{row},[k{parent}]{source})"
                )
            } else {
                format!("each({list_expr},{key},{row},[k{parent}])")
            }
        }
        _ => return Err("resource region beyond keyed each and option match".into()),
    };
    Ok(format!("...{got}"))
}

pub(crate) fn repeat_keys_qualified(plan: &Plan, instances: bool, census: &Census) -> bool {
    // A path captured before the first link must also identify the row in its route template.
    if plan.facts.variable_address
        || plan.facts.tx_split && crate::url_inputs::needed(plan)
        || plan.facts.cold_region.is_some()
        || census.region_template && !plan.facts.tx_split
        || census.session_selection && !plan.component_uses.is_empty()
        || crate::control::submit::repeated(plan)
    {
        return true;
    }
    let joined = crate::routes::joined(plan);
    if joined && !crate::expr::indexed(plan) {
        instances
    } else {
        crate::bindings::scoped(plan)
            || plan.component_def_frames.iter().any(|df| df.slots.len > 0)
            || plan
                .slots
                .iter()
                .enumerate()
                .any(|(id, s)| s.owner.is_some() && (joined || plan.delayed_slot(id)))
            // Each copy of repeated children finds the state around them by its key.
            || plan.keyed_fill_arms().any(|arm| plan.slots.iter().any(|s| s.owner == Some(arm)))
    }
}

pub(super) fn regions(
    view: super::View<'_>,
    census: &mut Census,
    lazy_window: Option<crate::list_window::Window>,
    rows: &mut super::Rows,
) -> super::Checked<Option<String>> {
    use super::{key_expr, range_rows};
    let super::View {
        plan,
        parent,
        arm,
        scope,
        split,
    } = view;
    // A sparse selection visits only the route guards its own route can emit here.
    let candidates = census
        .shared_region_url
        .then(|| crate::regions::route_candidates(plan, parent, arm))
        .flatten();
    let regions: Box<dyn Iterator<Item = (usize, &exact_plan::RegionsRow)>> = match &candidates {
        Some(ids) => Box::new(ids.iter().map(|&id| (id, &plan.regions[id]))),
        None => Box::new(plan.regions_at(parent, arm)),
    };
    for (id, region) in regions {
        #[cfg(test)]
        {
            let count = &plan.facts.publication_work.route_candidates;
            count.set(count.get() + 1);
        }
        let selected = plan.route_arm(id as u32);
        // A selected route's empty arms add no rows. Their guards are pure
        // route-name reads, so other routes add no code to this view.
        if (census.shared_region_url || plan.facts.tx_split || census.region_template)
            && selected.is_some_and(|index| {
                region
                    .arms
                    .iter()
                    .nth(index)
                    .is_none_or(|arm| plan.empty_arm(arm))
            })
        {
            continue;
        }

        let baked_row = crate::markup::row::subject(census, id as u32);
        let reader = baked_row.is_some();
        let page = lazy_window
            .filter(|window| !reader && window.item_only_key)
            .and_then(|_| crate::derive::page_view(plan, region.subject));
        let subject = if let Some(subject) = baked_row {
            subject
        } else if let Some(ref view) = page {
            census.list_windows.page_items_indexed = Some(crate::expr::indexed(plan));
            view.clone()
        } else {
            match plan.baked_arms().get(&exact_plan::RegionsId(id as u32)) {
                Some(&branch) => {
                    let Some(arm) = region.arms.iter().nth(branch) else {
                        continue;
                    };
                    if plan.empty_arm(arm) {
                        continue;
                    }
                    (branch == 0).to_string()
                }
                None => census.expression(plan, region.subject, scope, &format!("region:{id}")),
            }
        };
        let joined = scope.uses_route_frames(plan);
        let v = scope.next(joined);
        let index = crate::expr::indexed(plan).then(|| format!("x{}", v.trim_start_matches('v')));
        let indexed = joined && index.is_some();
        let key = |scope: &Scope| {
            if reader {
                Ok(format!("{v}[0]"))
            } else {
                key_expr(plan, region.key, scope)
            }
        };
        let (subject, row) = match &index {
            Some(x) if region.kind == RegionKind::Each && page.is_none() => {
                (format!("{subject}.map((v,i)=>[v,i])"), format!("[{v},{x}]"))
            }
            _ => (subject, v.clone()),
        };
        if scope.flat
            && (joined || range_rows::viewport_text(plan, id))
            && scope.qualified_keys
            && !split
            && !reader
            && !indexed
        {
            match range_rows::emit(plan, census, scope, id, &subject)? {
                Some(range_rows::Output::Children(value)) => return Ok(Some(value)),
                Some(range_rows::Output::Entry(value)) => {
                    rows.push((region.order, value));
                    continue;
                }
                None => {}
            }
        }
        let inputs = crate::viewport_list::inputs(plan, id, scope)?;
        let mut arms = Vec::with_capacity(region.arms.len as usize);
        for (n, a) in region.arms.iter().enumerate() {
            let skipped = !plan.baked_arm(a)
                || crate::bindings::dead_length_arms(plan).contains(&a)
                || selected.is_some_and(|selected| selected != n)
                || census.literal_regions && plan.empty_arm(a);
            // Store the scope with its arm before descending into its children.
            let arm = || {
                if skipped {
                    let empty = (!census.literal_regions).then(|| "[]".to_owned());
                    return (empty, scope.clone());
                }
                (None, scope.clone().in_arm(plan, a))
            };
            let (body, inner) = arms.push_mut(arm());
            if !skipped {
                if scope.flat && !plan.facts.development && scope.uses_route_frames(plan) {
                    inner.enclosing_list = inputs.clone();
                }
                #[cfg(not(test))]
                let cached = census.preemitted_arms.remove(&a);
                #[cfg(test)]
                let cached: Option<String> = None;
                *body = Some(match cached {
                    Some(pre) => pre,
                    None => super::nested(plan, None, Some(a), census, inner, split)?,
                });
            }
        }
        if census.literal_regions && arms.iter().all(|(arm, _)| arm.is_none()) {
            continue;
        }
        let value = if scope.flat {
            emit(
                plan,
                census,
                scope,
                id,
                region.kind,
                &subject,
                key,
                &v,
                index.as_deref(),
                &arms,
                lazy_window.filter(|_| region.kind == RegionKind::Each),
            )?
        } else {
            // The inline formatter needs its temporaries only after every arm returns.
            let inline = || -> super::Checked<String> {
                let arms = arms
                    .into_iter()
                    .map(|(body, _)| body.unwrap_or_else(|| "[]".into()))
                    .collect::<Vec<_>>();
                let key = || key(&scope.with(Some(v.clone()), index.clone(), false));
                Ok(match (region.kind, arms.as_slice()) {
                    (RegionKind::When, arms) => {
                        let side = |index: usize| arms.get(index).map_or("[]", String::as_str);
                        match plan.baked_arms().get(&RegionsId(id as u32)) {
                            Some(&branch) => format!("...{}", side(branch)),
                            None => format!("...({subject}?{}:{})", side(0), side(1)),
                        }
                    }
                    (RegionKind::Each, [a]) => {
                        let (names, values) = if indexed {
                            ("items", "[v,x,...items]")
                        } else if joined {
                            ("items", "[v,...items]")
                        } else {
                            ("", "")
                        };
                        let (open, close) = if joined {
                            (format!("(({names})=>"), format!(")({values})"))
                        } else {
                            (String::new(), String::new())
                        };
                        let param = if index.is_some() {
                            format!("({row})")
                        } else {
                            row.clone()
                        };
                        let key = format!("{param}=>{open}{}{close}", key()?);
                        if scope.qualified_keys {
                            let comma = choose(joined, ",", "");
                            format!(
                                "...each({subject},{key},({row},key)=>(({names}{comma}parentKey)=>{{const k=JSON.stringify([...JSON.parse(parentKey||'[]'),[{id},key]]);return {a}}})({values}{comma}k))"
                            )
                        } else if plan.facts.each_prefix.get() {
                            let prefix = if crate::viewport_list::nested_each(plan, id) {
                                "k+':'".into()
                            } else {
                                format!("'r{id}:'")
                            };
                            format!("...each({prefix},{subject},{key},({row},k)=>{open}{a}{close})")
                        } else {
                            format!("...each({subject},{key},({row},key)=>{open}{{const k='r{id}:'+key;return {a}}}{close})")
                        }
                    }
                    (RegionKind::Match, [a, b]) if indexed => format!(
                        "...(({v})=>{v}===null?{b}:((items)=>{a})([{v},undefined,...items]))({subject})"
                    ),
                    (RegionKind::Match, [a, b]) => format!("...(({v})=>{v}===null?{b}:{a})({subject})"),
                    _ => return Err("resource region beyond keyed each and option match".into()),
                })
            };
            inline()?
        };
        if region.kind == RegionKind::Each
            && lazy_window.is_none()
            && !crate::viewport_list::retained(plan, id)
        {
            plan.facts.view_each.set(true);
        }
        rows.push((
            region.order,
            crate::viewport_list::region(plan, id, scope, value, census, inputs)?,
        ));
    }
    Ok(None)
}

#[cfg(test)]
mod arm_array_wrapper_tests {
    #[test]
    fn repeated_single_kept_arm_arrays_share_hoisted_helpers_and_preserve_keys_and_laziness() {
        let source = concat!(
            "routes nav:\n",
            "  home \"/\" render=build:\n",
            "    about \"/about\" render=build\n",
            "  notfound render=build\n",
            "component App:\n",
            "  state show = false\n",
            "  state rows = [\"a\", \"b\"]\n",
            "  action flip:\n",
            "    show = !show\n",
            "  view:\n",
            "    column:\n",
            "      button \"toggle\" press=flip()\n",
            "      if top(nav).name == \"home\":\n",
            "        for row, idx in rows key=row:\n",
            "          if show:\n",
            "            text `${row}:${idx}`\n",
        );
        let compiled = contract::compile(source).unwrap();
        let plan = crate::plan::Plan::new(&compiled);
        let _ = plan.facts.joined.set(true);
        let mut scope = crate::expr::Scope::default();
        scope.flat = true;
        scope.instances = true;
        let when_id = plan.regions.iter().rposition(|r| r.kind == exact_plan::RegionKind::When).unwrap();
        let mut census = crate::census::Census::default();
        let mut calls = Vec::new();
        for i in 0..8 {
            let expr = if i % 2 == 0 {
                format!("[kept('n{i}',k,[items,indices],j_cb_{i},'n{i}')]")
            } else {
                format!("[kept('n{i}',k,[s0,items,indices],j_cb_{i},'n{i}')]")
            };
            let arms = [(Some(expr), scope.clone())];
            let c = super::emit(&plan, &mut census, &scope, when_id, exact_plan::RegionKind::When, "s0", |_| Ok(String::new()), "v", Some("x"), &arms, None).unwrap();
            calls.push(c);
        }
        let fns = census.view_functions.take();
        let total_bytes = fns.len() + calls.iter().map(String::len).sum::<usize>();
        eprintln!("ARM_ARRAY_WRAPPER_8 total_bytes={} fns_bytes={}", total_bytes, fns.len());
        // All 8 arm wrappers stay hoisted `function jN(k,a,b)` declarations (safe for `data_arms::split`)!
        assert_eq!(fns.matches("(k,a,b){return ").count(), 8, "expected 8 compact hoisted wrappers: {fns}");
        assert_eq!(fns.matches("[kept(n,k,[a,b],f,n)]").count(), 1, "expected 1 shared frame-only helper: {fns}");
        assert_eq!(fns.matches("[kept(n,k,d,f,n)]").count(), 1, "expected 1 shared prefixed-deps helper: {fns}");

        // Execute in Bun to verify lazy evaluation, per-row keys, and exact `[items, indices]` frame forwarding!
        let mut cb_defs = String::new();
        for i in 0..8 {
            cb_defs.push_str(&format!("function j_cb_{i}(s,k,e){{return {{site:s,key:k,row:e.at(-2)[1],idx:e.at(-1)[1]}};}}"));
        }
        let script = format!(
            "let s0=1;function kept(n,k,d,f,s){{return f(s,k,d);}}{cb_defs}{fns}const r0=[{}];s0=0;const rOff=[{}];console.log(JSON.stringify({{len:r0.length,first:r0[0],second:r0[1],lazyOff:rOff.length}}));",
            calls.join(",").replace("k,items,indices", "':r1',['A'],[0]"),
            calls.join(",").replace("k,items,indices", "':r2',['B'],[1]"),
        );
        let r = crate::tests::bun::run(&script);
        assert!(r.status.success(), "bun failed: {}", String::from_utf8_lossy(&r.stderr));
        let out = String::from_utf8(r.stdout).unwrap();
        assert!(out.contains(r#""len":8"#) && out.contains(r#""site":"n0""#) && out.contains(r#""row":"A""#) && out.contains(r#""lazyOff":0"#), "unexpected runtime output: {out}");
    }
}
