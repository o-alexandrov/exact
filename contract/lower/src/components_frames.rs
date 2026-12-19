//! Slice-B closed-interface framed component admission and helpers (`LLP 1243.002` D1/D4).
//!
//! Extends compiled-once components beyond pure display when `ComponentTier::Frames` is active:
//! - local `state` slots owned by `def.arm` (`component_def_frames.slots`)
//! - local `action` bodies writing local slots
//! - typed `action(...)` props (`component_def_frames.action_props` + `component_use_actions`)
//! - nested `Node::Use` DAGs up to depth 16
//! - `slot` / `Node::Children` (`component_slots` + `component_use_frames.slot_arm`)
//! - interactive controls (`button`, `link`, `input`, `scroll`) and inline `Node::WithStyle`

use contract_syntax::{Attr, Component, Expanded, Expr, Node, Span, Stmt};
use contract_types::{ComponentTypes, Ty};
use std::collections::{BTreeMap, BTreeSet};

/// Tags allowed inside a Slice-B framed component body.
/// Note: `scroll` is excluded because `scroll_bounds::check` inspects the caller's enclosing
/// layout (`parent_stacks`, `parent_bounded_column`), so a `scroll`-bearing component must stay
/// inline to match inline expansion (`scroll-root-under-row`).
const FRAMED_BODY_TAGS: &[&str] = &[
    "view", "column", "row", "text", "image", "hr", "progress", "button", "link", "input",
    "textarea", "label", "h1", "h2", "h3", "h4", "h5", "h6", "code", "pre", "section",
    "article", "header", "footer", "aside", "nav", "dialog", "scroll", "form", "video",
    "audio", "ul", "ol", "li", "svg", "g", "path", "circle", "rect", "line", "polyline", "polygon",
];

pub(crate) const SVG_INNER_TAGS: &[&str] =
    &["g", "path", "circle", "rect", "line", "polyline", "polygon"];

/// Attributes whose lowering depends on enclosing placement or document-root rules.
const FRAMED_PLACED_ATTRS: &[&str] = &[
    "-exact-menu-keys",
    "-exact-menu-remove",
    "contextTarget",
    "delete",
    "historyswipe",
    "listStyle",
    "navigate",
    "surface",
    "swipeLeading",
    "swipeTrailing",
    "wheel",
    "wrap-flow",
];

/// Static ARIA roles whose lowering has no ancestor/sibling/document-root dependency.
const FRAMED_SAFE_ROLES: &[&str] = &[
    "progressbar",
    "presentation",
    "none",
    "status",
    "img",
    "separator",
    "group",
    "region",
    "combobox",
    "listbox",
    "option",
    "menu",
    "menuitem",
    "menuitemcheckbox",
    "menuitemradio",
    "spinbutton",
    "checkbox",
    "switch",
    "radio",
    "radiogroup",
    "button",
    "heading",
    "alert",
    "toolbar",
    "list",
    "listitem",
    "log",
    "search",
    "searchbox",
    "link",
    "grid",
    "dialog",
    "tab",
    "tablist",
    "tabpanel",
    "navigation",
    "tooltip",
];

/// Host commands safe inside a framed component's local action (no navigation, origin writes,
/// root-mode mutations, iframe/canvas messaging, or module effects).
const FRAMED_SAFE_COMMANDS: &[&str] = &[
    "showPopover",
    "hidePopover",
    "togglePopover",
    "format",
    "showModal",
    "close",
    "focus",
    "blur",
    "selectText",
    "setSelectionRange",
    "setRangeText",
    "scrollTo",
    "scrollIntoView",
    "copyText",
    "preventDefault",
    "stopPropagation",
];

fn expr_safe_role(e: &Expr) -> bool {
    match e {
        Expr::Str(r, _) => FRAMED_SAFE_ROLES.contains(&r.as_str()),
        Expr::Ident(..) => true,
        Expr::Ternary(_, then, otherwise, _) => expr_safe_role(then) && expr_safe_role(otherwise),
        Expr::Match { some, none, .. } => expr_safe_role(some) && expr_safe_role(none),
        _ => false,
    }
}

fn framed_placed(a: &Attr) -> bool {
    if a.name == "role" {
        return !expr_safe_role(&a.value);
    }
    FRAMED_PLACED_ATTRS.contains(&a.name.as_str()) || a.name.starts_with("navigation")
}

/// Check the closed interface before pruning nested uses. The result records
/// whether the body needs a frame or why it must stay inline.
pub(crate) fn framed_candidate(
    c: &Component,
    ct: &ComponentTypes,
    classes: bool,
) -> Result<bool, &'static str> {
    // Disallow constructs that require root-lifted host infrastructure or ambient context.
    // Ungated device-fact resources (`exactViewport()`, `exactPage()`) are hoisted once onto
    // the root (`contract_syntax::inline::hoisted`) and shared identically across every use,
    // so a framed def can read them directly via `LoadResource`.
    let tasks_ok = c.tasks.iter().all(|t| {
        c.actions.iter().any(|a| a.name == t.timer.1)
            || c.props.iter().zip(&ct.props).any(|(p, ty)| p.name == t.timer.1 && matches!(ty, Ty::Action(_)))
    });
    let own = c.resources.iter().all(contract_syntax::inline::reads_device)
        && c.mutations.is_empty()
        && tasks_ok
        && c.sequences.is_empty()
        && c.tools.is_empty()
        && c.provides.is_empty()
        && c.params.list.is_empty()
        && c.anatomy.is_empty();
    if !own {
        return Err("has-host-or-ambient-decls");
    }
    // Check that all value props, action prop parameters, local states, derives, and local
    // action parameters have complete types.
    // Props and injects (`c.injects`, trailing in `ct.props`) must have complete value types
    // or typed `action(...)` parameter lists.
    let props_ok = c
        .props
        .iter()
        .chain(&c.injects)
        .zip(&ct.props)
        .all(|(p, t)| match t {
            Ty::Action(Some(params)) => params.iter().all(Ty::is_complete),
            Ty::Action(None) => untyped_action_prop_is_nullary(c, &p.name),
            other => other.is_complete(),
        });
    let states_ok =
        ct.slots.iter().all(Ty::is_complete) && c.states.iter().all(|s| !c.persists(&s.name));
    let derives_ok = ct.derives.iter().all(Ty::is_complete);
    let actions_ok = ct
        .actions
        .iter()
        .all(|params| params.iter().all(Ty::is_complete))
        && c.actions.iter().all(|a| {
            a.effects()
                .iter()
                .all(|e| c.states.iter().any(|s| s.name == e.target))
                && stmts_pure_local(&a.body, c, ct)
        });
    if !(props_ok && states_ok && derives_ok && actions_ok) {
        return Err("incomplete-types-or-impure-action");
    }
    // If a component has local actions, inline expansion captures every value prop in the
    // lifted root action's call expression (evaluated at dispatch), so a prop that is never
    // read by the component body would still be evaluated on tap if the caller passed a
    // trapping expression (`handler-capture-evaluated-at-dispatch`). Keep components with
    // unread value props alongside local actions inline so dispatch-time trap parity holds.
    if !framed_root_ok(&c.view) {
        return Err("disallowed-view-root");
    }
    let svg_root = root_element_tag(&c.view) == Some("svg");
    let mut saw_framed_feature = !c.states.is_empty()
        || !c.actions.is_empty()
        || !c.tasks.is_empty()
        || !c.resources.is_empty()
        || !c.injects.is_empty()
        || ct.props.iter().any(|t| matches!(t, Ty::Action(_)));

    framed_view_ok(&c.view, svg_root, svg_root, classes, &mut saw_framed_feature)?;
    Ok(saw_framed_feature)
}

fn framed_view_ok(
    nodes: &[Node],
    svg_root: bool,
    in_svg: bool,
    classes: bool,
    saw_framed_feature: &mut bool,
) -> Result<(), &'static str> {
    for n in nodes {
        match n {
            // Build-time SVG vector baking (`exact-vector`) needs constant geometry, so an
            // `<svg>`-root component with conditional children stays inline. A nested `<svg>`
            // under a non-`<svg>` root (e.g. a button's shape layer) lowers dynamically.
            Node::When { .. } | Node::Match { .. } | Node::Each { .. } if svg_root => {
                return Err("conditional-svg");
            }
            Node::Element {
                tag,
                attrs,
                children,
                ..
            } => {
                *saw_framed_feature |= matches!(tag.as_str(), "button" | "link" | "input" | "textarea");
                // Native buttons require the caller's popover or dialog context.
                if tag == "button"
                    && attrs.iter().any(|a| {
                        a.name == "appearance" && matches!(&a.value, Expr::Str(s, _) if s == "auto")
                    })
                {
                    return Err("native-button");
                }
                if !FRAMED_BODY_TAGS.contains(&tag.as_str())
                    || (!in_svg && SVG_INNER_TAGS.contains(&tag.as_str()))
                    || (in_svg && tag != "svg" && !SVG_INNER_TAGS.contains(&tag.as_str()))
                {
                    return Err("disallowed-body-tag");
                }
                if attrs.iter().any(|a| {
                    framed_placed(a)
                        || (!classes && a.name == "class")
                        || a.value.walk().any(|e| {
                            matches!(e, Expr::Ident(id, _) if id == contract_syntax::EXACT_RM_RESOURCE)
                        })
                }) {
                    return Err("placed-or-ambient-attr");
                }
                let child_in_svg = in_svg || tag == "svg";
                framed_view_ok(children, svg_root, child_in_svg, classes, saw_framed_feature)?;
            }
            Node::Use { children, .. } => {
                *saw_framed_feature = true;
                framed_view_ok(children, svg_root, in_svg, classes, saw_framed_feature)?;
            }
            Node::Children { .. } => *saw_framed_feature = true,
            Node::WithStyle { body, .. } => {
                *saw_framed_feature = true;
                framed_view_ok(body, svg_root, in_svg, classes, saw_framed_feature)?;
            }
            Node::MatchArms { .. }
            | Node::Empty(_)
            | Node::Section { .. }
            | Node::Slot { .. }
            | Node::Hole(_) => return Err("disallowed-body-node"),
            other => {
                for kids in other.child_lists() {
                    framed_view_ok(kids, svg_root, in_svg, classes, saw_framed_feature)?;
                }
            }
        }
    }
    Ok(())
}

fn root_element_tag(view: &[Node]) -> Option<&str> {
    if view.len() != 1 {
        return None;
    }
    match &view[0] {
        Node::Element { tag, .. } => Some(tag.as_str()),
        Node::WithStyle { body, .. } => root_element_tag(body),
        _ => None,
    }
}

/// Whether a framed component's top-level view shape lowers into `def.arm`.
fn framed_root_ok(view: &[Node]) -> bool {
    !view.is_empty()
        && view.iter().all(|n| match n {
            Node::Element { tag, .. } => {
                FRAMED_BODY_TAGS.contains(&tag.as_str())
                    && !SVG_INNER_TAGS.contains(&tag.as_str())
            }
            Node::Use { .. } => true,
            Node::WithStyle { body, .. } => framed_root_ok(body),
            Node::When {
                then, otherwise, ..
            } => framed_root_ok(then) && (otherwise.is_empty() || framed_root_ok(otherwise)),
            Node::Match { some, none, .. } => {
                framed_root_ok(&some.1) && (none.is_empty() || framed_root_ok(none))
            }
            Node::Each { body, .. } => framed_root_ok(body),
            Node::Children { .. } => true,
            _ => false,
        })
}

/// Restrict local actions in Slice B to local state writes, control flow, same-component
/// inlined calls, calls to own `action(...)` props, and safe UI host commands.
fn stmts_pure_local(stmts: &[Stmt], c: &Component, ct: &ComponentTypes) -> bool {
    let is_action_prop = |name: &str| {
        !contract_syntax::HOST_COMMANDS.contains(&name)
            && c.props
                .iter()
                .zip(&ct.props)
                .any(|(p, ty)| p.name == name && matches!(ty, Ty::Action(_)))
    };
    let is_local_action = |name: &str| {
        !contract_syntax::HOST_COMMANDS.contains(&name)
            && c.actions.iter().any(|a| a.name == name)
    };
    stmts.iter().all(|s| match s {
        Stmt::Assign { .. } | Stmt::Let { .. } => true,
        Stmt::Command { name, .. } => {
            is_action_prop(name)
                || is_local_action(name)
                || FRAMED_SAFE_COMMANDS.contains(&name.as_str())
        }
        Stmt::Call { body, .. } => stmts_pure_local(body, c, ct),
        Stmt::If {
            then, otherwise, ..
        } => stmts_pure_local(then, c, ct) && stmts_pure_local(otherwise, c, ct),
        Stmt::Match { some, none, .. } => {
            stmts_pure_local(&some.1, c, ct) && stmts_pure_local(none, c, ct)
        }
        Stmt::MatchArms { arms, .. } => arms.iter().all(|a| stmts_pure_local(&a.body, c, ct)),
        _ => false,
    })
}

/// Whether every non-action prop of `c` is actually read somewhere in `c`'s states, derives,
/// actions, or view.
fn all_value_props_read(c: &Component, ct: &ComponentTypes) -> bool {
    let mut names = BTreeSet::new();
    extra_framed_reads(c, &mut names);
    for d in &c.derives {
        collect_expr_idents(&d.expr, &mut names);
    }
    for n in Node::walk(&c.view) {
        if let Node::Element { positional, .. } = n {
            for e in positional {
                collect_expr_idents(e, &mut names);
            }
        } else {
            for e in n.exprs() {
                collect_expr_idents(e, &mut names);
            }
        }
    }
    c.props
        .iter()
        .chain(&c.injects)
        .zip(&ct.props)
        .filter(|(_, ty)| !matches!(ty, Ty::Action(_)))
        .all(|(p, _)| names.contains(p.name.as_str()))
}

/// Whether an untyped `name: action` prop is only ever bound/called with 0 arguments
/// (either as a bare handler `press=name`, a bare forwarded prop `press=name`, or `name()`),
/// so it is provably equivalent to `action()` without requiring explicit `action()` annotation.
pub(crate) fn untyped_action_prop_is_nullary(c: &Component, prop_name: &str) -> bool {
    fn stmts_ok(stmts: &[Stmt], name: &str) -> bool {
        for s in stmts {
            match s {
                Stmt::Command { name: cmd, args, .. } if cmd == name => {
                    if !args.is_empty() {
                        return false;
                    }
                }
                Stmt::Call { body, .. } => {
                    if !stmts_ok(body, name) {
                        return false;
                    }
                }
                Stmt::If { then, otherwise, .. } => {
                    if !stmts_ok(then, name) || !stmts_ok(otherwise, name) {
                        return false;
                    }
                }
                Stmt::Match { some, none, .. } => {
                    if !stmts_ok(&some.1, name) || !stmts_ok(none, name) {
                        return false;
                    }
                }
                Stmt::MatchArms { arms, .. } => {
                    if arms.iter().any(|a| !stmts_ok(&a.body, name)) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }
    if !c.actions.iter().all(|a| stmts_ok(&a.body, prop_name)) {
        return false;
    }
    for node in Node::walk(&c.view) {
        match node {
            Node::Element { attrs, .. } => {
                for a in attrs {
                    if let Expr::Call(callee, args, _) = &a.value {
                        if callee == prop_name && !args.is_empty() {
                            return false;
                        }
                    }
                    if matches!(&a.value, Expr::Ident(id, _) if id == prop_name) {
                        // Only safe on zero-arg events like `press`/`close`/`cancel`/`submit`.
                        if !matches!(a.name.as_str(), "press" | "close" | "cancel" | "submit" | "reachend" | "reachstart" | "load") {
                            return false;
                        }
                    }
                }
            }
            Node::Use { args, .. } => {
                for a in args {
                    if let Expr::Call(callee, cargs, _) = &a.value {
                        if callee == prop_name && !cargs.is_empty() {
                            return false;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    true
}

/// Whether `c` has any `Node::Children` slot yield site.
pub(crate) fn has_children_slot(c: &Component) -> bool {
    Node::walk(&c.view).any(|n| matches!(n, Node::Children { .. }))
}

/// Collect all `Node::Use` target component names referenced directly inside `c`'s view.
pub(crate) fn direct_use_targets(c: &Component) -> Vec<&str> {
    let mut out = Vec::new();
    for n in Node::walk(&c.view) {
        if let Node::Use { name, .. } = n {
            out.push(name.as_str());
        }
    }
    out
}

/// Filter `keep` to a valid acyclic DAG of depth <= 16.
///
/// A kept component may reference either:
/// - another component in `keep` (compiled as a nested `component_use`), or
/// - a stateless, pure-display, slot-free component NOT in `keep` (e.g., a conditional `<svg>`
///   icon like `Icon`), which `expand_selective_sites` selectively inlines into the kept
///   component's body before lowering.
pub(crate) fn prune_nested_dag(file: &contract_syntax::File, keep: &mut BTreeSet<String>) {
    let by_name: BTreeMap<&str, &Component> = file
        .components
        .iter()
        .skip(1)
        .map(|c| (c.name.as_str(), c))
        .collect();
    let inlineable_pure_child = |name: &str| -> bool {
        let Some(&c) = by_name.get(name) else {
            return false;
        };
        c.states.is_empty()
            && c.actions.is_empty()
            && c.resources.is_empty()
            && c.mutations.is_empty()
            && c.tasks.is_empty()
            && c.sequences.is_empty()
            && c.tools.is_empty()
            && c.provides.is_empty()
            && c.injects.is_empty()
            && c.params.list.is_empty()
            && c.anatomy.is_empty()
            && direct_use_targets(c).is_empty()
            && !has_children_slot(c)
            // A wheel veto depends on the caller's action, even through a wrapper.
            && !Node::walk(&c.view).any(|n| {
                matches!(n, Node::Element { attrs, .. } if attrs.iter().any(|a| a.name == "wheel"))
            })
    };
    // 1. Fixpoint: drop any component whose body contains a `Node::Use` that is neither in `keep`
    //    nor a self-contained stateless helper safe to inline into the def body.
    //    An injected value provided uniquely by the root component (not overridden by any
    //    other component in `file`, e.g. `frameClock`) can be lowered directly from the root
    //    slot/derive at nested uses without requiring the caller to declare it.
    let root_only_provides: BTreeSet<&str> = file
        .components
        .first()
        .map(|root| {
            root.provides
                .iter()
                .filter(|b| {
                    matches!(&b.expr, Expr::Ident(id, _) if root.states.iter().any(|s| s.name == *id))
                        && file.components.iter().skip(1).all(|other| {
                            !other.provides.iter().any(|ob| ob.name == b.name)
                        })
                })
                .map(|b| b.name.as_str())
                .collect()
        })
        .unwrap_or_default();
    loop {
        let mut drop_list = Vec::new();
        for name in keep.iter() {
            let Some(&c) = by_name.get(name.as_str()) else {
                drop_list.push(name.clone());
                continue;
            };
            let bad_use = Node::walk(&c.view).any(|n| match n {
                Node::Use {
                    name: target, args, ..
                } => {
                    let child = by_name.get(target.as_str());
                    (!keep.contains(target)
                        && (has_children_slot(c)
                            || !inlineable_pure_child(target)
                            || child.is_some_and(|child| {
                                crate::components_svg_tint::has_inline_unproved_svg_tint(
                                    child, args,
                                )
                            })))
                        || child.is_some_and(|child| {
                            child.injects.iter().any(|inj| {
                                !root_only_provides.contains(inj.name.as_str())
                                    && !c.injects.iter().any(|ci| ci.name == inj.name)
                            })
                        })
                }
                _ => false,
            });
            if bad_use {
                drop_list.push(name.clone());
            }
        }
        if drop_list.is_empty() {
            break;
        }
        for name in drop_list {
            keep.remove(&name);
        }
    }
    // 2. Drop cycles or DAG chains deeper than 16.
    let names: Vec<String> = keep.iter().cloned().collect();
    let mut color: BTreeMap<&str, u8> = BTreeMap::new();
    let mut depth: BTreeMap<&str, usize> = BTreeMap::new();
    let mut bad = BTreeSet::new();
    fn visit<'a>(
        u: &'a str,
        by_name: &BTreeMap<&'a str, &'a Component>,
        keep: &BTreeSet<String>,
        color: &mut BTreeMap<&'a str, u8>,
        depth: &mut BTreeMap<&'a str, usize>,
        bad: &mut BTreeSet<String>,
    ) -> Option<usize> {
        match color.get(u).copied().unwrap_or(0) {
            1 => {
                bad.insert(u.to_owned());
                return None;
            }
            2 => return depth.get(u).copied(),
            _ => {}
        }
        color.insert(u, 1);
        let mut best = 1usize;
        if let Some(&c) = by_name.get(u) {
            for v in direct_use_targets(c) {
                if !keep.contains(v) {
                    continue;
                }
                match visit(v, by_name, keep, color, depth, bad) {
                    Some(d) if d + 1 <= 16 => best = best.max(d + 1),
                    _ => {
                        bad.insert(u.to_owned());
                        color.insert(u, 2);
                        return None;
                    }
                }
            }
        }
        color.insert(u, 2);
        depth.insert(u, best);
        Some(best)
    }
    for name in &names {
        let _ = visit(
            name.as_str(),
            &by_name,
            keep,
            &mut color,
            &mut depth,
            &mut bad,
        );
    }
    if !bad.is_empty() {
        for name in bad {
            keep.remove(&name);
        }
        // Re-prune dependents of dropped nodes.
        prune_nested_dag(file, keep);
    }
}

/// A shared body needs a definition for each nested call. Drop parents
/// with uncovered sites, then prune any parents that depend on them.
pub(crate) fn drop_uncovered_nested_parents(
    file: &contract_syntax::File,
    next_keep: &mut BTreeSet<String>,
    body_sites: &BTreeMap<(&str, Span), BTreeSet<&str>>,
    site_contexts: &BTreeMap<(String, Span), crate::components::ContextKey>,
) -> Vec<(String, &'static str)> {
    let mut bad_parents = BTreeSet::new();
    for (&(name, span), owners) in body_sites {
        if !next_keep.contains(name) || site_contexts.contains_key(&(name.to_owned(), span)) {
            continue;
        }
        bad_parents.extend(owners.iter().copied());
    }
    if bad_parents.is_empty() {
        return Vec::new();
    }
    let mut dropped = Vec::with_capacity(bad_parents.len());
    for parent in bad_parents {
        next_keep.remove(parent);
        dropped.push((parent.to_owned(), "nested-parent-uncovered-body-site"));
    }
    let after_parents = next_keep.clone();
    prune_nested_dag(file, next_keep);
    for extra in after_parents.difference(next_keep) {
        dropped.push((extra.clone(), "nested-dag-pruned"));
    }
    dropped
}

/// Resolve an action-prop argument expression (`actionName` or `actionName(arg0, arg1, ...)`)
/// into `(action_name, curried_arg_exprs)`.
pub(crate) fn split_action_arg(expr: &Expr) -> Option<(&str, &[Expr])> {
    match expr {
        Expr::Ident(name, _) => Some((name.as_str(), &[])),
        Expr::Call(name, args, _) => Some((name.as_str(), args.as_slice())),
        _ => None,
    }
}

/// Collect identifiers read by `c`'s states, derives, actions, and view (including action-prop
/// references inside handler attributes) so `component_reads` retains every needed prop and derive.
/// Collect identifiers read by conditions inside a nested `class=(c1 ? A : c2 ? B : C)` ternary
/// without treating the leaf style names (`A`, `B`, `C`) as value-prop reads.
fn collect_class_cond_idents<'a>(e: &'a Expr, names: &mut BTreeSet<&'a str>) {
    if let Expr::Ternary(cond, yes, no, _) = e {
        collect_expr_idents(cond, names);
        collect_class_cond_idents(yes, names);
        collect_class_cond_idents(no, names);
    }
}

pub(crate) fn extra_framed_reads<'a>(c: &'a Component, names: &mut BTreeSet<&'a str>) {
    for s in &c.states {
        collect_expr_idents(&s.expr, names);
    }
    for a in &c.actions {
        collect_stmt_idents(&a.body, names);
    }
    for t in &c.tasks {
        if let Some(g) = &t.gate {
            collect_expr_idents(g, names);
        }
        if let Some(k) = &t.key {
            collect_expr_idents(k, names);
        }
    }
    // Handler attributes on elements (e.g. `press=open(card.handle)`) and `Node::Use` args.
    // Use `attribute_values` so style-name references like `class=unused` are never misread
    // as value-prop reads (`a_class_name_is_not_a_read_of_the_same_named_prop`).
    for n in Node::walk(&c.view) {
        match n {
            Node::Element { attrs, .. } => {
                for a in attrs {
                    if a.name == "class" {
                        collect_class_cond_idents(&a.value, names);
                    } else {
                        for value in contract_syntax::inline::attribute_values(a) {
                            collect_expr_idents(value, names);
                        }
                    }
                    if contract_analyze::is_handler(&a.name, &a.value) {
                        collect_expr_idents(&a.value, names);
                    }
                }
            }
            Node::Use { args, .. } => {
                for a in args {
                    collect_expr_idents(&a.value, names);
                }
            }
            Node::WithStyle { attrs, .. } => {
                for a in attrs {
                    for value in contract_syntax::inline::attribute_values(a) {
                        collect_expr_idents(value, names);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_expr_idents<'a>(e: &'a Expr, names: &mut BTreeSet<&'a str>) {
    for node in e.walk() {
        match node {
            Expr::Ident(n, _) => {
                names.insert(n.as_str());
            }
            Expr::Call(n, _, _) => {
                names.insert(n.as_str());
            }
            _ => {}
        }
    }
}

fn collect_stmt_idents<'a>(stmts: &'a [Stmt], names: &mut BTreeSet<&'a str>) {
    for s in stmts {
        match s {
            Stmt::Assign { expr, .. } | Stmt::Let { expr, .. } => {
                collect_expr_idents(expr, names);
            }
            Stmt::Command { args, .. } => {
                for arg in args {
                    collect_expr_idents(arg, names);
                }
            }
            Stmt::Call { args, body, .. } => {
                for arg in args {
                    collect_expr_idents(arg, names);
                }
                collect_stmt_idents(body, names);
            }
            Stmt::If {
                cond,
                then,
                otherwise,
                ..
            } => {
                collect_expr_idents(cond, names);
                collect_stmt_idents(then, names);
                collect_stmt_idents(otherwise, names);
            }
            Stmt::Match {
                subject,
                some,
                none,
                ..
            } => {
                collect_expr_idents(subject, names);
                collect_stmt_idents(&some.1, names);
                collect_stmt_idents(none, names);
            }
            Stmt::MatchArms { subject, arms, .. } => {
                collect_expr_idents(subject, names);
                for arm in arms {
                    collect_stmt_idents(&arm.body, names);
                }
            }
            _ => {}
        }
    }
}

/// Count total static use occurrences of each component in `file` across the root and all
/// components reachable from it — without needing exponential full inlining first!
/// Used for `ComponentTier::Frames` so even a depth-12 binary-branch `slot` wrapper gets
/// admitted before full expansion blows up.
pub(crate) fn reachable_component_use_counts<'a>(
    file: &'a contract_syntax::File,
) -> BTreeMap<&'a str, usize> {
    let by_name: BTreeMap<&str, &Component> = file
        .components
        .iter()
        .map(|c| (c.name.as_str(), c))
        .collect();
    let mut visited = BTreeSet::new();
    let mut stack: Vec<&str> = file
        .components
        .first()
        .map(|c| vec![c.name.as_str()])
        .unwrap_or_default();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    while let Some(name) = stack.pop() {
        if !visited.insert(name) {
            continue;
        }
        let Some(&c) = by_name.get(name) else {
            continue;
        };
        for target in direct_use_targets(c) {
            *counts.entry(target).or_default() += 1;
            stack.push(target);
        }
    }
    counts
}

/// Link each selectively inlined use to the same child of the same checked
/// instance. Retaining a use can remove a whole subtree from the traversal.
fn checked_instances(full: &Expanded, selected: &Expanded) -> Vec<Option<usize>> {
    fn children(ex: &Expanded) -> Vec<BTreeMap<(&str, Option<Span>), Vec<usize>>> {
        let mut children =
            vec![BTreeMap::<(&str, Option<Span>), Vec<usize>>::new(); ex.instances.len()];
        for (i, site) in ex.instances.iter().enumerate().skip(1) {
            if let Some(parent) = site.parent {
                children[parent as usize]
                    .entry((&site.component, site.span))
                    .or_default()
                    .push(i);
            }
        }
        children
    }

    let checked = children(full);
    let remaining = children(selected);
    let mut corresponding = vec![None; selected.instances.len()];
    corresponding[0] = Some(0);
    for (parent, children) in remaining.iter().enumerate() {
        let Some(checked_parent) = corresponding[parent] else {
            continue;
        };
        for (component, siblings) in children {
            let Some(original) = checked[checked_parent].get(component) else {
                continue;
            };
            if siblings.len() == original.len() {
                for (&child, &other) in siblings.iter().zip(original) {
                    corresponding[child] = Some(other);
                }
            } else if siblings.len() < original.len() && !original.is_empty() {
                // Selective per-context retention may keep some occurrences of a component
                // compiled once while inlining others at the same (parent, span); every
                // remaining inlined occurrence still has the same component definition.
                for (&child, &other) in siblings.iter().zip(original.iter()) {
                    corresponding[child] = Some(other);
                }
            }
        }
    }
    corresponding
}

/// A lifted declaration's numeric suffix belongs to one expansion. Its
/// checked type belongs to the declaring instance and the written name.
pub(crate) fn project_types(
    full: &Expanded,
    types: &contract_types::Types,
    selected: &Expanded,
) -> Result<Option<contract_types::Types>, ()> {
    let has_lifted = |ex: &Expanded| {
        ex.state_instances.last().is_some_and(|&i| i != 0)
            || ex.action_instances.last().is_some_and(|&i| i != 0)
            || !ex.requests.is_empty()
            || ex.root.resources.iter().any(|r| r.name.contains('#'))
    };
    if !has_lifted(full) && !has_lifted(selected) {
        return Ok(None);
    }
    let instances = checked_instances(full, selected);
    type Row<'a> = (&'a str, Span, u32);
    fn key((name, span, _): Row<'_>, owner: usize) -> (&str, Span, usize) {
        let name = name
            .rsplit_once('#')
            .and_then(|(base, suffix)| suffix.parse::<u32>().ok().map(|_| base))
            .unwrap_or(name);
        (name, span, owner)
    }
    fn indices<'a, T: PartialEq>(
        types: &[T],
        full: impl Iterator<Item = Row<'a>>,
        selected: impl Iterator<Item = Row<'a>>,
        instances: &[Option<usize>],
    ) -> Option<Vec<usize>> {
        let mut by_id = BTreeMap::new();
        for (i, row) in full.enumerate() {
            let entry = by_id.entry(key(row, row.2 as usize)).or_insert(Some(i));
            // Route-list resources belong to the root and can repeat one source
            // declaration. A shared key is usable only if every type agrees.
            if entry.is_some_and(|j| types[i] != types[j]) {
                *entry = None;
            }
        }
        selected
            .map(|row| *by_id.get(&key(row, instances[row.2 as usize]?))?)
            .collect()
    }
    fn states(ex: &Expanded) -> impl Iterator<Item = Row<'_>> {
        ex.root
            .states
            .iter()
            .zip(&ex.state_instances)
            .map(|(b, &i)| (b.name.as_str(), b.span, i))
    }
    fn actions(ex: &Expanded) -> impl Iterator<Item = Row<'_>> {
        ex.root
            .actions
            .iter()
            .zip(&ex.action_instances)
            .map(|(a, &i)| (a.name.as_str(), a.span, i))
    }
    fn resources(ex: &Expanded) -> impl Iterator<Item = Row<'_>> {
        ex.root.resources.iter().map(|r| {
            (
                r.name.as_str(),
                r.span,
                ex.requests.get(&r.name).map_or(0, |p| p.1),
            )
        })
    }
    fn mutations(ex: &Expanded) -> impl Iterator<Item = Row<'_>> {
        ex.root.mutations.iter().map(|m| {
            (
                m.name.as_str(),
                m.span,
                ex.requests.get(&m.name).map_or(0, |p| p.1),
            )
        })
    }
    let root = &types.components[0];
    let slots = indices(&root.slots, states(full), states(selected), &instances).ok_or(())?;
    let action_ids =
        indices(&root.actions, actions(full), actions(selected), &instances).ok_or(())?;
    let request_ids = indices(
        &root.resources,
        resources(full),
        resources(selected),
        &instances,
    )
    .ok_or(())?;
    let mutation_ids = indices(
        &root.mutations,
        mutations(full),
        mutations(selected),
        &instances,
    )
    .ok_or(())?;
    if action_ids
        .iter()
        .zip(&selected.root.actions)
        .any(|(&i, a)| root.actions[i].len() != a.params.len())
    {
        return Err(());
    }
    let pick = |items: &[Ty], ids: &[usize]| ids.iter().map(|&i| items[i].clone()).collect();
    let kept_order = |ids: &[usize], n: usize| ids.iter().copied().eq(0..n);
    if kept_order(&slots, root.slots.len())
        && kept_order(&action_ids, root.actions.len())
        && kept_order(&request_ids, root.resources.len())
        && kept_order(&mutation_ids, root.mutations.len())
    {
        return Ok(None);
    }
    let mut projected = types.clone();
    let target = &mut projected.components[0];
    target.slots = pick(&root.slots, &slots);
    target.actions = action_ids
        .into_iter()
        .map(|i| root.actions[i].clone())
        .collect();
    target.resources = pick(&root.resources, &request_ids);
    target.mutations = pick(&root.mutations, &mutation_ids);
    Ok(Some(projected))
}

/// Whether `value` on a `PropSyntax::Symbol` prop (`image(src)` / `tipImage`) is guaranteed
/// to stay non-literal even after inlining (e.g., `card.image` from a shape prop), so
/// `symbols::roles` never rewrites it to a literal role alias (`"symbol:gear"` -> `"symbol:settings"`).
pub(crate) fn is_non_literal_symbol_expr(
    value: &Expr,
    props: &BTreeMap<&str, &Ty>,
    derives: &BTreeMap<&str, &Expr>,
) -> bool {
    match value {
        // Record field read (e.g. `card.image`) or indexed read on a prop/local is never a
        // literal `Expr::Str` or constant `Expr::Template` after substitution.
        Expr::Member(base, _, _) => {
            matches!(base.as_ref(), Expr::Ident(name, _) if props.contains_key(name.as_str()) && !derives.contains_key(name.as_str()))
        }
        _ => false,
    }
}

pub(crate) fn style_results(value: &Expr) -> impl Iterator<Item = &Expr> {
    let mut pending = vec![value];
    std::iter::from_fn(move || {
        while let Some(value) = pending.pop() {
            match value {
                Expr::Ternary(_, yes, no, _)
                | Expr::Match {
                    some: yes,
                    none: no,
                    ..
                } => {
                    pending.push(no);
                    pending.push(yes);
                }
                Expr::Let { body, .. } => pending.push(body),
                _ => return Some(value),
            }
        }
        None
    })
}

pub(crate) fn style_prop_reads<'a>(
    value: &'a Expr,
    derives: &BTreeMap<&str, &'a Expr>,
) -> BTreeSet<&'a str> {
    let mut names = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        for result in style_results(value) {
            for operand in result.walk() {
                let Expr::Ident(name, _) = operand else {
                    continue;
                };
                if let Some(&derive) = derives.get(name.as_str()) {
                    if seen.insert(name.as_str()) {
                        pending.push(derive);
                    }
                } else {
                    names.insert(name.as_str());
                }
            }
        }
    }
    names
}

pub(crate) fn bundled_family(
    file: &contract_syntax::File,
    family_tokens: &BTreeMap<String, Vec<String>>,
    attrs: &[Attr],
) -> bool {
    let class = if attrs.iter().any(|attr| attr.name == "font-family") {
        None
    } else {
        let style = |name: &str| {
            file.styles
                .iter()
                .rfind(|style| style.name == name)
                .map(|style| style.attrs.as_slice())
        };
        match crate::class::rows(attrs, &style, &[]) {
            Ok(class) => class,
            Err(_) => return true,
        }
    };
    let attrs = class.as_ref().map_or(attrs, |(_, rows)| rows.as_slice());
    if attrs
        .iter()
        .find(|attr| attr.name == "font-family")
        .is_some_and(|family| !crate::Lowerer::literal_family_arms(&family.value))
    {
        return true;
    }
    crate::fonts::font_uses(
        attrs,
        |name| {
            family_tokens
                .get(name.trim())
                .cloned()
                .map(|stacks| (exact_forma::Kind::Family, stacks))
        },
        |name| {
            file.fonts
                .iter()
                .any(|font| font.name.eq_ignore_ascii_case(name))
                .then_some(())
        },
    )
    .map_or(true, |fonts| !fonts.is_empty())
}
