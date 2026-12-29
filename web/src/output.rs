use crate::control_emission::{choose, optional, pick};
use crate::diagnostic::{invalid, refusal, IO};
use crate::output_measure::{brotli_bytes, measure_brotli_parallel, Measure};
use crate::plan::Plan;
use crate::projection::{escape, Page};
use base64::{engine::general_purpose::STANDARD, Engine};
use exact_diag::Diagnostic;
use exact_op::{Artifact, Outcome};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::OpenOptions,
    io::Write,
    path::Path,
};

pub(crate) const DOCUMENT_END: &str = "</body></html>";

pub(crate) fn plan_has_tabpanel(plan: &Plan) -> bool {
    *plan
        .facts
        .has_tabpanel
        .get_or_init(|| (0..plan.nodes.len()).any(|site| is_tabpanel(plan, site)))
}

/// True when a row with an authored `inert` can also be covered. Only a visit and a container
/// made of visits are covered.
pub(crate) fn covered_inert(plan: &Plan) -> bool {
    use exact_kernel_style::PropId::{Inert, NavigationKey};
    let has = |site, prop| crate::projection::props::has_prop(plan, site, prop);
    (0..plan.nodes.len()).any(|site| {
        has(site, Inert)
            && (has(site, NavigationKey)
                || crate::resource::navigation_shell(plan, exact_plan::NodesId(site as u32)))
    })
}

/// Whether a node is a page of a stack. The view's first element, whose key reads the router, is
/// the box around all pages.
pub(crate) fn is_page(plan: &Plan, node: &exact_plan::NodesRow) -> bool {
    use exact_plan::{Opcode, SlotsId};
    let key = crate::plan::first_prop(plan, node, exact_kernel_style::PropId::NavigationKey);
    key.is_some_and(|key| {
        let first = node.parent.is_none() && node.arm.is_none();
        Some(key.expr) != crate::resource::outlet_key(plan)
            && !(first
                && plan.any_instruction(vec![key.expr], |op| {
                    op.op == Opcode::LoadSlot && plan.router == Some(SlotsId(op.args[0] as u32))
                }))
    })
}

/// Whether a document without a split marks this page where it shows it. A covered page always
/// has the mark.
pub(crate) fn marks_page(plan: &Plan, node: &exact_plan::NodesRow) -> bool {
    crate::routes::joined(plan)
        && (plan_has_tabpanel(plan) || page_in_flow(plan) && is_page(plan, node))
}

/// Whether a page that another can cover, or the tab panel around it, stands in the flow. An
/// absolute or fixed box takes no room there. A page that is a part of a table collapses in it.
pub(crate) fn page_in_flow(plan: &Plan) -> bool {
    use exact_kernel_style::{PropId, StyleId};
    *plan.facts.page_in_flow.get_or_init(|| {
        if !crate::routes::joined(plan) {
            return false;
        }
        let flows = |site: usize, node: &exact_plan::NodesRow| {
            let tag = crate::projection::props::literal(plan, site, PropId::SemanticTag);
            let position = crate::plan::first_style(plan, node, StyleId::PositionType)
                .and_then(|style| crate::plan::scalar_literal(plan, style.expr));
            !tag.is_some_and(|tag| matches!(&*tag, "thead" | "tbody" | "tfoot" | "tr"))
                && !position.is_some_and(|v| matches!(v.as_str(), Some("absolute" | "fixed")))
        };
        // A shared component that a declared split shows gets its key from the publisher.
        let shared = plan.component_uses.iter().any(|site| {
            let arm = plan.component_defs[site.def.0 as usize].arm;
            let mut roots = plan.nodes_at(None, Some(arm)).peekable();
            crate::routes::split::visit_depth(plan, site).is_some()
                && (roots.peek().is_none() || roots.any(|(id, node)| flows(id, &node)))
        });
        shared
            || plan.nodes.iter().enumerate().any(|(site, node)| {
                (is_page(plan, &node) || is_tabpanel(plan, site)) && flows(site, &node)
            })
    })
}

/// Whether an element can hold a size while it is covered: a page, or the panel around pages. Its
/// row always names its styles, because `hold_size` adds the size to them, and only a row that
/// names them takes the size away again.
pub(crate) fn holds_size(plan: &Plan, id: exact_plan::NodesId) -> bool {
    page_in_flow(plan)
        && (is_page(plan, &plan.node(id)) || crate::resource::navigation_shell(plan, id))
}

/// Whether a page can lie under a modal: inert, but shown and still in the flow.
fn has_overlay(plan: &Plan) -> bool {
    crate::routes::split::declared_sheets(plan)
        || plan.bindings.iter().any(|b| {
            b.kind == exact_plan::BindingKind::Prop
                && b.id == exact_kernel_style::PropId::NavigationPresentation as u16
                && crate::routes::split::literal_value(plan, b.expr)
                    .is_none_or(|v| matches!(v, "modal" | "sheet"))
        })
}

/// Whether an element that holds a size can have scroll bars of its own. A shared page may take its
/// first element from another component, so there any scroller counts.
fn page_scrolls(plan: &Plan) -> bool {
    let shared = plan.component_uses.iter().any(|site| {
        let arm = plan.component_defs[site.def.0 as usize].arm;
        let mut roots = plan.nodes_at(None, Some(arm)).peekable();
        let scrolls = |(id, node)| crate::route_scroll::is_scroller(plan, id, &node);
        crate::routes::split::visit_depth(plan, site).is_some()
            && (roots.peek().is_none() || roots.any(scrolls))
    });
    plan.nodes.iter().enumerate().any(|(site, node)| {
        crate::route_scroll::is_scroller(plan, site, &node)
            && (shared || holds_size(plan, exact_plan::NodesId(site as u32)))
    })
}

/// Before another page comes on top, record the size of each page in the flow: a covered page
/// keeps it, for its own lists and scrollers. A page that starts covered has its own styles' size.
pub(crate) fn hold_pages(plan: &Plan) -> String {
    if !page_in_flow(plan) {
        return String::new();
    }
    let split = crate::routes::split::selected(plan);
    // A page under a modal is inert and must not keep the size there, nor may a list beside its
    // detail, so an app with modals or a split holds it in properties that only the covering
    // style reads.
    let below = split || has_overlay(plan);
    let (width, height) = if below {
        ("--exact-page-w", "--exact-page-h")
    } else {
        ("width", "height")
    };
    // Elsewhere only a covered page is inert, unless the app sets `inert` itself.
    let declared = |b: exact_plan::BindingsRow| {
        b.kind == exact_plan::BindingKind::Prop && b.id == exact_kernel_style::PropId::Inert as u16
    };
    let (inert, fixed) = if below || plan.bindings.iter().any(declared) {
        ("", "if(at.position!=='fixed')")
    } else {
        ("if(!n.inert)", "")
    };
    // The computed size of a content box leaves its scroll bars out, so there they go while it is
    // covered.
    let bars = choose(below, "--exact-page-bars:0", "scrollbar-width:none");
    let bars = optional(page_scrolls(plan), || {
        format!("+(at.boxSizing==='content-box'?';{bars}':'')")
    });
    let top = pick(split, ",[data-route-top]");
    format!(
        "if(r._top!==(r._top=routeTop()[0]))\
         for(const n of r.querySelectorAll('[data-route-pane]{top}')){inert}{{\
         const at=getComputedStyle(n);{fixed}n._box=';{height}:'+at.height+';{width}:'+at.width{bars};}}"
    )
}

/// Adds the recorded size to the styles of a covered page before the patch compares them, so an
/// update that leaves the page alone writes nothing. A kept row starts from its own styles again.
/// A list in a split has no `inert` here.
pub(crate) fn hold_size(plan: &Plan, split: bool) -> String {
    let covered = choose(split, "row.attrs['data-route-top']===false", "row.inert");
    optional(page_in_flow(plan), || {
        format!(
            "if({covered}&&node._box)\
             row.attrs={{...row._attrs??=row.attrs,style:row._attrs.style+node._box}};"
        )
    })
}

// Cancelling an inherited transition can start another one level down.
// Count descendants only when a second pass is necessary.
const PANE_INPUT: &str = "for(let c=1,k=0,n=1;c&&k<=n;k++){c=0;\
for(const a of node.getAnimations?.({subtree:true})||[])\
if(a.transitionProperty==='interactivity'||a.transitionProperty==='pointer-events'){a.cancel();c++;}\
if(c&&!k)n=node.querySelectorAll?.('*').length||0;}";
const PANEL_INPUT: &str = "if(node.parentElement?.getAttribute?.('role')==='tabpanel')\
for(const a of node.parentElement.getAnimations?.()||[])\
if(a.transitionProperty==='pointer-events'||a.transitionProperty==='interactivity')a.cancel();";

pub(crate) fn split_input_js(plan: &Plan) -> String {
    let tab = pick(plan_has_tabpanel(plan), PANEL_INPUT);
    format!("function routeSettleInput(node){{{tab}{PANE_INPUT}}}")
}

pub(crate) fn inert_patch(plan: &Plan, control_end: bool, split: bool) -> (&'static str, String) {
    let has_tabpanel = plan_has_tabpanel(plan);
    let has_inert = covered_inert(plan);
    let tab = pick(has_tabpanel && !split, PANEL_INPUT);
    let snap = choose(split, "routeSettleInput(node);", PANE_INPUT);
    let end = pick(control_end, "if(node.inert)controlInside(node,controlEnd);");
    if has_tabpanel && has_inert && !split {
        let guard = "if(name==='inert'&&row.inert!==undefined)continue;if(name==='data-route-pane'&&node._cov===undefined)node._cov=node.getAttribute(name)==='';";
        let patch = format!(
            "if(row.inert!==undefined){{\
             const cov=!!row.inert,inert=cov||row.attrs.inert==='',\
             flip=node.inert!==inert,cf=node._cov!==undefined&&node._cov!==cov;\
             node._cov=cov;if(flip)node.inert=inert;\
             if(flip||cf){{{tab}}}if(flip){{{snap}{end}}}}}"
        );
        return (guard, patch);
    }
    let guard = pick(
        has_inert,
        "if(name==='inert'&&row.inert!==undefined)continue;",
    );
    let authored = pick(has_inert, "||row.attrs.inert===''");
    // The split commit owns visible lists. A push can turn the top pane into
    // another list. Covering it mid-patch would end gestures and flush layout
    // before the detail regains its width.
    let outside_list = pick(
        split && !plan.route_splits.is_empty(),
        "&&!routeSplitPanes.includes(node)&&!(row.inert&&node===routeSplitCandidate)",
    );
    let patch = format!("if(row.inert!==undefined{outside_list}){{const inert=!!row.inert{authored};if(node.inert!==inert){{node.inert=inert;{tab}{snap}{end}}}}}");
    (guard, patch)
}

pub(crate) fn is_tabpanel(plan: &Plan, site: usize) -> bool {
    crate::projection::props::literal(plan, site, exact_kernel_style::PropId::AccessibilityRole)
        .is_some_and(|role| role == "tabpanel")
}

/// Takes a covered page out of the flow, in the size that `hold_pages` left in properties.
/// `fixed` keeps it out of the scroll range as well. A page that the script has not measured keeps
/// its own styles; a fallback of `revert-layer` would drop them.
pub(crate) fn out_of_flow(plan: &Plan, covered: &str, sized: bool) -> String {
    let bars = pick(
        page_scrolls(plan),
        format!("{covered}[style*=\"--exact-page-bars\"]{{scrollbar-width:none!important}}"),
    );
    let size = pick(
        sized,
        format!(
            "{covered}[style*=\"--exact-page\"]{{width:var(--exact-page-w)!important;\
             height:var(--exact-page-h)!important}}{bars}"
        ),
    );
    format!("{covered}{{inset-inline:0;position:fixed!important}}{size}")
}

/// A page that another one hides. A modal leaves its immediate presenter inert but visible. A retained
/// modal in another tab is itself inert and must reveal nothing.
pub(crate) const COVERED_UNDER_MODALS: &str = r#"[data-route-pane=""][inert]:not(:has(+[data-route-modal]:not([inert],[navigationpresentation=fullscreen])))"#;

// Normal declarations in the first layer yield to authored table collapse.
// Important declarations there keep later layers from delaying the clip.
pub(crate) fn covering_css<'a>(plan: &'a Plan) -> &'a str {
    plan.facts.covering_css.get_or_init(|| {
        let overlay = has_overlay(plan);
        let covered = if overlay {
            COVERED_UNDER_MODALS
        } else {
            r#"[data-route-pane=""][inert]"#
        };
        let inactive = r#"[role=tabpanel]:has(>[data-route-pane=""][inert]):not(:has(>[data-route-pane]:not([data-route-pane=""][inert])))"#;
        let tabs = plan_has_tabpanel(plan);
        let panel = pick(
            tabs,
            format!("{inactive}{{pointer-events:none!important}}"),
        );
        let mut css = format!(
            "@layer{{:where({covered}){{visibility:hidden}}\
             [data-route-pane]{{transition-behavior:normal!important}}\
             {covered}{{clip-path:polygon(0 0)!important}}{panel}}}"
        );
        if page_in_flow(plan) {
            let panel = pick(
                tabs,
                format!("{inactive}{{position:fixed!important;clip-path:polygon(0 0)!important}}"),
            );
            css.push_str(&format!("@layer{{{}{panel}}}", out_of_flow(plan, covered, overlay)));
        }
        css
    })
}

pub(crate) fn covering_script_if(plan: &Plan, needed: bool) -> String {
    if !needed {
        return String::new();
    }
    let css = crate::sanitize::escape_inline_style(covering_css(plan));
    format!("document.head.insertAdjacentHTML('afterbegin','<style>{css}</style>');")
}

pub(crate) fn append_scheme(css: &mut String, scheme: &str) {
    use std::fmt::Write;
    write!(css, "html{{color-scheme:{scheme}}}").expect("writing CSS into a string");
}

const DOCUMENT_BASE_CSS: &str = "body{margin:0;font:1rem system-ui,sans-serif}";

pub(crate) fn document_sheet(css: &str) -> String {
    format!("{css}{DOCUMENT_BASE_CSS}")
}

fn strip_script_tag(activation: &str) -> Option<&str> {
    let script = activation
        .strip_prefix("<script>")?
        .strip_suffix("</script>")?;
    (!script.contains("</script>")).then_some(script)
}

/// Keep the script in place so it can still read its parent through document.currentScript.
pub(crate) fn session_asset(activation: &str) -> Option<(String, String, &[u8])> {
    let script = strip_script_tag(activation)?;
    let digest = Sha256::digest(script.as_bytes());
    let file = format!("assets/session.{}.js", &format!("{digest:x}")[..12]);
    let integrity = STANDARD.encode(digest);
    let tag = format!(r#"<script src="/{file}" integrity="sha256-{integrity}"></script>"#);
    Some((file, tag, script.as_bytes()))
}

/// Hash the final script after CSS expansion. Keep its position and execution order.
/// A script of 2 MiB or more is split into lazy `assets/chunk.<hash>.js` scripts, and its
/// per-locale texts and live Markdown WASM move to their own assets (`session_split`).
pub(crate) fn cache_session(
    files: &mut BTreeMap<String, Vec<u8>>,
    activations: &BTreeMap<String, std::ops::Range<usize>>,
    deferred_activations: BTreeMap<String, std::sync::Arc<String>>,
    lang: &str,
) {
    // Deduplicate scripts across documents first, then split unique scripts in parallel.
    // Borrow `&deferred_activations` during hashing so every `Arc<String>` stays alive
    // (preventing recycled-pointer collisions) and each shared `Arc` is hashed once.
    let mut unique: BTreeMap<[u8; 32], String> = BTreeMap::new();
    let mut doc_keys: Vec<(String, Option<std::ops::Range<usize>>, [u8; 32])> = Vec::new();
    let mut deferred_hashes: std::collections::HashMap<usize, Option<[u8; 32]>> = Default::default();
    for (document, activation) in &deferred_activations {
        let ptr = std::sync::Arc::as_ptr(activation) as usize;
        let raw = if let Some(&cached) = deferred_hashes.get(&ptr) {
            cached
        } else {
            let computed = strip_script_tag(activation).map(|script| {
                let raw: [u8; 32] = Sha256::digest(script.as_bytes()).into();
                unique.entry(raw).or_insert_with(|| script.to_owned());
                raw
            });
            deferred_hashes.insert(ptr, computed);
            computed
        };
        if let Some(raw) = raw {
            doc_keys.push((document.clone(), None, raw));
        } else {
            let html = files.get_mut(document).expect("a published document exists");
            html.extend_from_slice(activation.as_bytes());
        }
    }
    drop(deferred_activations);
    for (document, range) in activations {
        let html = files.get(document).expect("a published document exists");
        let activation = std::str::from_utf8(&html[range.clone()]).expect("generated script");
        let Some(script) = strip_script_tag(activation) else {
            continue;
        };
        let raw: [u8; 32] = Sha256::digest(script.as_bytes()).into();
        unique.entry(raw).or_insert_with(|| script.to_owned());
        doc_keys.push((document.clone(), Some(range.clone()), raw));
    }
    let unique_vec: Vec<([u8; 32], String)> = unique.into_iter().collect();
    let split_results: Vec<([u8; 32], String, BTreeMap<String, Vec<u8>>)> =
        if unique_vec.len() <= 1 {
            unique_vec
                .into_iter()
                .map(|(raw, script)| split_one_session(raw, script, lang))
                .collect()
        } else {
            std::thread::scope(|scope| {
                let handles: Vec<_> = unique_vec
                    .into_iter()
                    .map(|(raw, script)| scope.spawn(move || split_one_session(raw, script, lang)))
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };
    let mut tags = BTreeMap::<[u8; 32], String>::new();
    for (raw, tag, emitted) in split_results {
        tags.insert(raw, tag);
        files.extend(emitted);
    }
    for (document, range, raw) in doc_keys {
        let tag = &tags[&raw];
        let html = files.get_mut(&document).expect("a published document exists");
        match range {
            Some(range) => { html.splice(range, tag.bytes()); }
            None => html.extend_from_slice(tag.as_bytes()),
        }
    }
}

fn split_one_session(
    raw: [u8; 32],
    script: String,
    lang: &str,
) -> ([u8; 32], String, BTreeMap<String, Vec<u8>>) {
    let mut emitted = BTreeMap::new();
    let result = crate::session_split::split_session(&script, &mut emitted);
    let (body_bytes, digest, texts) = match result {
        Some(r) => {
            let digest: [u8; 32] = Sha256::digest(r.core.as_bytes()).into();
            let texts = pick_locale_url(lang, &r.text_assets)
                .map(|(url, sri)| (url.clone(), sri.clone()));
            (r.core.into_bytes(), digest, texts)
        }
        None => (script.into_bytes(), raw, None),
    };
    let hex_prefix = format!(
        "{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5]
    );
    let file = format!("assets/session.{hex_prefix}.js");
    let integrity = STANDARD.encode(digest);
    emitted.insert(file.clone(), body_bytes);
    let texts_tag = texts.as_ref().map_or_else(String::new, |(url, text_integrity)| {
        format!(r#"<script src="{url}" integrity="sha256-{text_integrity}"></script>"#)
    });
    let tag = format!(r#"{texts_tag}<script src="/{file}" integrity="sha256-{integrity}"></script>"#);
    (raw, tag, emitted)
}

/// The links that ask for the visible images of high priority before the markup arrives.
pub(crate) fn image_preloads(page: &Page) -> String {
    let link = |href| {
        format!(
            r#"<link rel="preload" as="image" href="{}" fetchpriority="high">"#,
            escape(href)
        )
    };
    page.hero_preloads.iter().map(|href| link(href)).collect()
}

fn pick_locale_url<'a, T>(lang: &str, urls: &'a BTreeMap<String, T>) -> Option<&'a T> {
    if urls.is_empty() {
        return None;
    }
    if let Some(u) = urls.get(lang) {
        return Some(u);
    }
    let prefix = lang.split('-').next().unwrap_or(lang);
    if let Some((_, u)) = urls.iter().find(|(k, _)| k.eq_ignore_ascii_case(lang) || k.split('-').next().is_some_and(|p| p.eq_ignore_ascii_case(prefix))) {
        return Some(u);
    }
    urls.get("en-US").or_else(|| urls.values().next())
}

pub(crate) fn open_document(
    title: &str,
    (lang, rtl): (&str, bool),
    page: &Page,
    styles: (&str, &str, &str),
    viewport: &str,
    editable_sheet: bool,
) -> String {
    open_document_inner(title, (lang, rtl), page, styles, viewport, editable_sheet, true)
}

pub(crate) fn open_document_without_activation(
    title: &str,
    (lang, rtl): (&str, bool),
    page: &Page,
    styles: (&str, &str, &str),
    viewport: &str,
    editable_sheet: bool,
) -> String {
    open_document_inner(title, (lang, rtl), page, styles, viewport, editable_sheet, false)
}

fn open_document_inner(
    title: &str,
    (lang, rtl): (&str, bool),
    page: &Page,
    styles: (&str, &str, &str),
    viewport: &str,
    editable_sheet: bool,
    include_activation: bool,
) -> String {
    let (order, css, sizes) = styles;
    let editable = pick(editable_sheet, " data-exact-edit-sheet");
    let mode = crate::window_mode::attribute(&page.root_mode);
    let title = page.head.title.as_deref().unwrap_or(title);
    let metadata = crate::head::tags(&page.head);
    let launch = &page.request_head.html;
    let (markup, scripts) = if launch.is_empty() {
        (page.html.as_str(), "")
    } else {
        // The launch starts before the data and scripts that follow the markup.
        page.html.split_at(page.html.len() - page.tail)
    };
    let css = crate::sanitize::escape_inline_style(css);
    let preconnect = &page.request_head.preconnect;
    let preloads = image_preloads(page);
    // Preserve comparison operators in the media prelude. Only raw-text
    // terminators need escaping in the generated size sheet.
    let sizes = if sizes.is_empty() || !page.media_styles {
        String::new()
    } else {
        format!(
            "<style>{}</style>",
            crate::sanitize::escape_inline_style(sizes)
        )
    };
    let app_head = &page.app_head;
    let root = pick(
        !app_head.is_empty() && !markup.contains(r#" id="exact-root""#),
        r#" id="exact-root""#,
    );
    let icon = if app_head.contains(r#"<link rel="icon""#) {
        ""
    } else {
        r#"<link rel="icon" href="data:,">"#
    };
    let dir = pick(rtl, r#" dir="rtl""#);
    let mut html = format!("<!doctype html><html lang=\"{}\"{dir}><head><meta charset=\"utf-8\">{}<title>{}</title><meta name=\"viewport\" content=\"width=device-width,initial-scale=1{viewport}\">{icon}{preconnect}{preloads}{order}<style{editable}>{css}{DOCUMENT_BASE_CSS}</style>{sizes}{metadata}{}{app_head}</head><body{mode}{root}>", escape(lang), page.past_page, escape(title), page.host_head);
    let activation = if include_activation { page.activation.as_str() } else { "" };
    // Leave room for the closing tags before retaining the document for assembly.
    html.reserve_exact(
        page.html.len() + activation.len() + launch.len() + DOCUMENT_END.len(),
    );
    html.push_str(markup);
    html.push_str(launch);
    html.push_str(scripts);
    html.push_str(activation);
    html
}

#[cfg(test)]
pub(crate) fn publish(
    out: &Path,
    files: BTreeMap<String, Vec<u8>>,
) -> Result<Outcome, Box<Diagnostic>> {
    publish_with_measure(out, files, Measure::ExactBrotli)
}

#[cfg(test)]
pub(crate) fn publish_with_measure(
    out: &Path,
    files: BTreeMap<String, Vec<u8>>,
    measure: Measure,
) -> Result<Outcome, Box<Diagnostic>> {
    publish_recorded(out, files, None, &mut Default::default(), measure)
}

/// The name a case-insensitive filesystem that ignores canonical Unicode equivalence
/// compares: the canonical caseless key, NFD(case fold(NFD(name))).
pub(crate) fn folded(name: &str) -> String {
    if name.is_ascii() {
        return name.to_ascii_lowercase();
    }
    let nfd = icu_normalizer::DecomposingNormalizerBorrowed::new_nfd();
    let fold = icu_casemap::CaseMapper::new();
    nfd.normalize(&fold.fold_string(&nfd.normalize(name)))
        .into_owned()
}

/// The refusal for an external entry that collides with a published file: a
/// prefix that covers one, or an exact path that names one or the directory of
/// an `index.html` in any letter case.
pub(crate) fn external_collision<'a>(
    paths: &contract_syntax::ExternalPaths,
    names: impl Iterator<Item = &'a String> + Clone,
) -> Option<Box<Diagnostic>> {
    for prefix in &paths.prefixes {
        let covered = |f: &&String| contract_types::routes::under_prefix(f, &prefix[1..]);
        if let Some(file) = names.clone().find(covered) {
            return Some(invalid(
                format!("web_routes.external_paths covers /{file}"),
                "Remove the overlapping prefix from app.json",
            ));
        }
    }
    if paths.exact.is_empty() {
        return None;
    }
    let published: BTreeMap<_, _> = names.map(|f| (folded(f), f)).collect();
    paths.exact.iter().find_map(|path| {
        let file = folded(&path[1..]);
        let index = if file.is_empty() {
            "index.html".into()
        } else {
            format!("{file}/index.html")
        };
        let name = published.get(&file).or_else(|| published.get(&index))?;
        Some(invalid(
            format!("web_routes.external_exact entry {path} overlaps /{name}"),
            "Remove the overlapping path from app.json",
        ))
    })
}

fn overlap(previous: &str, name: &str) -> Box<Diagnostic> {
    invalid(
        format!("Publication paths overlap: {previous} and {name}"),
        "Choose output paths that differ on a case-insensitive filesystem",
    )
}

// Exact route rows take precedence over files. Decode one segment as the
// host does, so an escaped slash never turns into a path separator.
fn check_path(kind: &str, url: &str) -> Result<(), Box<Diagnostic>> {
    let Some(path) = url.strip_prefix('/') else {
        return Ok(());
    };
    let root = path.split(['/', '?', '#']).next().unwrap();
    let decoded = root
        .contains('%')
        .then(|| exact_location::decode_url(root, false));
    let root = decoded.as_deref().unwrap_or(root);
    // A script at the root has a digest between its name and its extension.
    let parts: Vec<_> = root.split('.').collect();
    let plain = match parts[..] {
        [name, digest, extension]
            if digest.len() == 12 && digest.bytes().all(|b| b.is_ascii_hexdigit()) =>
        {
            format!("{name}.{extension}")
        }
        _ => root.to_owned(),
    };
    let suffix = if contract::WEB_OUTPUT_DIRECTORIES.contains(&root) {
        "/"
    } else if matches!(
        &*plain,
        "404.html"
            | "delivery.js"
            | "delivery.json"
            | "exact-offline.js"
            | "exact-modules.mjs"
            | "exact-motion.mjs"
            | "exact-preview.mjs"
            | "index.html"
            | "index.js"
            | "motion.wasm"
            | "provenance.json"
            | "routes.json"
            | "sdui-csp.json"
    ) {
        ""
    } else {
        return Ok(());
    };
    Err(invalid(
        format!("{kind} {url} uses reserved prefix /{root}{suffix}"),
        "Choose a path outside the web publisher's reserved paths",
    ))
}

pub(crate) fn check_declared_paths(
    plan: &Plan,
    manifest: &serde_json::Value,
) -> Result<(), Box<Diagnostic>> {
    for row in &plan.routes {
        check_path("Route", plan.str(row.pattern))?;
    }
    for row in &plan.redirects {
        check_path("Redirect", plan.str(row.from_pattern))?;
    }
    if let Some(entries) = manifest["web_entries"].as_array() {
        for entry in entries.iter().filter_map(serde_json::Value::as_str) {
            check_path("web_entries URL", entry)?;
        }
    }
    Ok(())
}

/// Check before generated documents enter the file map or reach staging.
pub(crate) fn check_document_assets(
    documents: &[(String, String)],
    assets: &crate::assets::Cache,
) -> Result<(), Box<Diagnostic>> {
    let mut keys: BTreeMap<_, _> = BTreeMap::new();
    for authored in assets.keys() {
        keys.insert(folded(authored), authored.as_str());
    }
    for file in crate::assets::published(assets) {
        keys.insert(folded(&file.path), file.path.as_str());
    }
    for (url, doc) in documents {
        // A capture can materialize a reserved name through pages, links or snapshots.
        check_path("Document", url)?;
        let fdoc = folded(doc);
        if let Some(file) = keys.get(&fdoc) {
            return Err(invalid(
                format!("Generated document overlaps referenced asset {file}"),
                "Move the asset or choose a route with a different output path",
            ));
        }
        // Also refuse routes whose directory prefix collides with any authored asset file name.
        for (end, _) in fdoc.match_indices('/') {
            if let Some(previous) = keys.get(&fdoc[..end]) {
                return Err(overlap(previous, doc));
            }
        }
    }
    Ok(())
}

fn io_error(action: &'static str, fix: &'static str) -> impl FnOnce(std::io::Error) -> Diagnostic {
    move |error| refusal(IO, format!("Cannot {action}: {error}"), fix)
}

/// Writes the plan to the file that `EXACT_EMIT_PLAN` names, before anything is published.
pub(crate) fn emit_plan(out: &Path, plan: &[u8]) -> Result<(), Box<Diagnostic>> {
    let Some(path) = std::env::var_os("EXACT_EMIT_PLAN").filter(|path| !path.is_empty()) else {
        return Ok(());
    };
    let cannot = || {
        io_error(
            "write the plan to EXACT_EMIT_PLAN",
            "Set EXACT_EMIT_PLAN to a writable file, or unset it",
        )
    };
    let path = std::path::absolute(path).map_err(cannot())?;
    // The next build would refuse to replace a directory that holds a file it did not publish.
    if path.starts_with(std::path::absolute(out).map_err(cannot())?) {
        return Err(refusal(
            IO,
            "EXACT_EMIT_PLAN names a file inside the output directory",
            "Set EXACT_EMIT_PLAN to a file outside the output directory",
        )
        .into());
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(cannot())?;
    }
    std::fs::write(&path, plan).map_err(cannot())?;
    Ok(())
}

pub(crate) fn publish_recorded(
    out: &Path,
    files: BTreeMap<String, Vec<u8>>,
    receipt: Option<crate::build_record::Receipt>,
    assets: &mut crate::assets::Cache,
    measure: Measure,
) -> Result<Outcome, Box<Diagnostic>> {
    let mut assets: BTreeMap<_, _> = assets
        .values_mut()
        .flat_map(|asset| &mut asset.files)
        .map(|file| (file.path.clone(), file))
        .collect();
    let names: BTreeSet<_> = files.keys().chain(assets.keys()).cloned().collect();
    let mut keys = BTreeMap::new();

    for name in &names {
        if let Some(previous) = keys.insert(folded(name), name) {
            return Err(overlap(previous, name));
        }
    }
    for (path, name) in &keys {
        for (end, _) in path.match_indices('/') {
            if let Some(previous) = keys.get(&path[..end]) {
                return Err(overlap(previous, name));
            }
        }
    }
    let check_replaceable = || match &receipt {
        _ if !out.exists() || out.read_dir().is_ok_and(|mut files| files.next().is_none()) => {
            Ok(None)
        }
        Some(receipt) => receipt.check_replaceable(out).map(Some),
        None => Err("This build keeps no record".into()),
    };
    let unrelated = |reason| {
        refusal(
            IO,
            format!("Output already exists; a build cannot erase unrelated files. {reason}"),
            "Move or delete the output directory, or choose a new output destination",
        )
    };
    check_replaceable().map_err(unrelated)?;
    let parent = out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent).map_err(io_error(
        "create output parent",
        "Choose a writable output parent directory",
    ))?;
    let mut stage = tempfile::Builder::new()
        .prefix(".exact-site-")
        .tempdir_in(parent)
        .map_err(io_error(
            "create staging directory",
            "Choose a writable output parent",
        ))?;
    // Pre-hash all in-memory artifacts and deduplicate distinct blobs so
    // ExactBrotli runs in parallel across distinct digests while RawOnly
    // skips Brotli compression altogether (`LLP 1243.001` D1).
    let mut revisions: BTreeMap<&str, String> = BTreeMap::new();
    let mut distinct_blobs: BTreeMap<String, &[u8]> = BTreeMap::new();
    for (name, bytes) in &files {
        let revision = assets.get(name).map_or_else(
            || format!("{:x}", Sha256::digest(bytes)),
            |asset| asset.digest.clone(),
        );
        if measure == Measure::ExactBrotli {
            distinct_blobs.entry(revision.clone()).or_insert(bytes);
        }
        revisions.insert(name, revision);
    }
    let (compressed, compression_bytes) = match measure {
        Measure::ExactBrotli => measure_brotli_parallel(distinct_blobs.into_iter().collect())?,
        Measure::RawOnly => (BTreeMap::new(), 0),
    };
    #[cfg(not(test))]
    let _ = compression_bytes;
    let mut artifacts = Vec::new();
    let mut measured = Vec::new();
    for name in &names {
        let path = stage.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).map_err(io_error(
            "create artifact directory",
            "Restore write access to the output parent and retry",
        ))?;
        let write_refusal = |e| {
            refusal(
                IO,
                format!("Cannot write artifact {name}: {e}"),
                "Restore output write access and free disk space, then retry",
            )
        };
        let published = out.join(name);
        let asset = assets.get_mut(name);
        let (raw, brotli, revision) = if let Some(bytes) = files.get(name) {
            let revision = revisions
                .remove(name.as_str())
                .expect("precomputed revision for in-memory file");
            let brotli = (measure == Measure::ExactBrotli).then(|| compressed[&revision]);
            let cache_dir = parent.join(".asset-cache");
            let cached = (measure == Measure::RawOnly && bytes.len() >= 4096)
                .then(|| cache_dir.join(&revision));
            let linked = cached
                .as_ref()
                .is_some_and(|cpath| cpath.is_file() && std::fs::hard_link(cpath, &path).is_ok());
            if !linked {
                OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&path)
                    .and_then(|mut file| file.write_all(bytes))
                    .map_err(write_refusal)?;
                if let Some(ref cpath) = cached {
                    let _ = std::fs::create_dir_all(&cache_dir);
                    let _ = std::fs::hard_link(&path, cpath);
                }
            }
            (bytes.len() as u64, brotli, revision)
        } else {
            let asset = asset
                .as_ref()
                .expect("only a retained asset can lack file bytes");
            let (raw, cached_brotli) = asset.reuse(&path).map_err(write_refusal)?;
            let brotli = match (measure, cached_brotli) {
                (Measure::RawOnly, _) => None,
                (_, Some(size)) => Some(size),
                (_, None) => Some(brotli_bytes(&std::fs::read(&path).map_err(write_refusal)?)?),
            };
            (raw, brotli, asset.digest.clone())
        };
        if let Some(asset) = asset {
            asset
                .installed(&path, published.clone(), brotli)
                .map_err(write_refusal)?;
        }
        artifacts.push(Artifact {
            path: published.to_string_lossy().into_owned(),
            revision,
            bytes: raw,
        });
        let entry = match brotli {
            Some(b) => json!({"file": name, "raw": raw, "brotli": b}),
            None => json!({"file": name, "raw": raw}),
        };
        measured.push(entry);
    }
    // Files may have been added while this build was staged.
    let replaced = check_replaceable().map_err(unrelated)?;
    let digests = artifacts.iter().map(|a| a.revision.clone());
    let digests = names.iter().cloned().zip(digests).collect();
    let mut receipt = receipt
        .map(|r| r.stage(out, stage.path(), digests))
        .transpose()?;
    let publish_error = || {
        io_error(
            "publish staging directory",
            "Choose a new output destination in a writable parent and retry",
        )
    };
    if let Some(record) = replaced {
        let mut old = tempfile::Builder::new()
            .prefix(".exact-site-")
            .tempdir_in(parent)
            .map_err(publish_error())?;
        let kept = old.path().join("site");
        std::fs::rename(out, &kept).map_err(publish_error())?;
        if let Err(error) = std::fs::rename(stage.path(), out) {
            // Without the restore, the old site stays in its temporary directory.
            old.disable_cleanup(std::fs::rename(&kept, out).is_err());
            return Err(publish_error()(error).into());
        }
        let _ = std::fs::remove_file(record);
    } else {
        // A rename does not replace a folder on every system. This removes only an empty one.
        let _ = std::fs::remove_dir(out);
        std::fs::rename(stage.path(), out).map_err(publish_error())?;
    }
    stage.disable_cleanup(true);
    if let Some(receipt) = &mut receipt {
        receipt.disable_cleanup(true);
    }
    let mut outcome = Outcome::new(
        json!({"files":measured}),
        format!("Built {} files", names.len()),
    );
    outcome.artifacts = artifacts;
    #[cfg(test)]
    {
        outcome.result["compression_work"] = json!({
            "artifacts": compressed.len(), "bytes": compression_bytes
        });
    }
    Ok(outcome)
}

#[cfg(test)]
#[path = "publication_tests.rs"]
pub(crate) mod tests;

#[cfg(test)]
#[path = "output_tests.rs"]
mod list_maximum_tests;

#[cfg(test)]
mod session_72b_tests {
    use super::*;
    use base64::engine::general_purpose::STANDARD;
    use sha2::{Digest, Sha256};
    use std::sync::Arc;

    #[test]
    fn deferred_72b_css_and_cache_session_share_resolved_arcs_release_sources_and_preserve_sri() {
        let mut sheet = crate::css_sheet::Sheet::test_new_enabled();
        let slot = sheet.test_slot().to_owned();
        let tok_shared_h = sheet.test_attr(b'H', "display:flex;gap:8px");
        let tok_shared_j = sheet.test_attr(b'J', "display:flex;gap:8px");
        let tok_non_session = sheet.test_attr(b'H', "padding:16px");

        let shared_act_raw = Arc::new(format!(
            r#"<script>(()=>{{const s={{{tok_shared_j}}};const $textsRaw={{"en-US":"{{\"hi\":\"Hello\"}}","ja-JP":"{{\"hi\":\"こんにちは\"}}"}};const $texts={{}};console.log(s,$texts);}})();</script>"#
        ));
        let distinct_act_raw = Arc::new(format!(
            r#"<script>(()=>{{const s={{{tok_shared_j}}};console.log("distinct",s);}})();</script>"#
        ));
        let shared_weak = Arc::downgrade(&shared_act_raw);
        let distinct_weak = Arc::downgrade(&distinct_act_raw);

        let page_a = format!("<!doctype html><html><head><style>{slot}</style></head><body><div {tok_shared_h}>A</div>");
        let page_b = format!("<!doctype html><html><head><style>{slot}</style></head><body><div {tok_shared_h}>B</div>");
        let page_c = format!("<!doctype html><html><head><style>{slot}</style></head><body><div>C</div>");
        let page_static = format!("<!doctype html><html><head><style>{slot}</style></head><body><div {tok_non_session}>Static</div></body></html>");

        let documents = std::collections::BTreeSet::from([
            "index.html".to_owned(),
            "about/index.html".to_owned(),
            "settings/index.html".to_owned(),
            "static/index.html".to_owned(),
        ]);
        let mut files = BTreeMap::from([
            ("index.html".to_owned(), page_a.into_bytes()),
            ("about/index.html".to_owned(), page_b.into_bytes()),
            ("settings/index.html".to_owned(), page_c.into_bytes()),
            ("static/index.html".to_owned(), page_static.into_bytes()),
        ]);
        let mut region_scripts = BTreeMap::new();
        let mut activations = BTreeMap::new();
        let mut deferred = BTreeMap::from([
            ("index.html".to_owned(), Arc::clone(&shared_act_raw)),
            ("about/index.html".to_owned(), Arc::clone(&shared_act_raw)),
            ("settings/index.html".to_owned(), Arc::clone(&distinct_act_raw)),
        ]);
        let mut boots = BTreeMap::new();
        drop(shared_act_raw);
        drop(distinct_act_raw);

        sheet.finalize_files(
            &documents,
            &mut files,
            &mut region_scripts,
            &mut activations,
            &mut deferred,
            &mut boots,
        );

        // Source pre-CSS Arcs must be released immediately (no unnecessary retained buffers).
        assert_eq!(shared_weak.strong_count(), 0, "pre-CSS shared source Arc must be released");
        assert_eq!(distinct_weak.strong_count(), 0, "pre-CSS distinct source Arc must be released");
        // Shared deferred docs must now point to the exact same post-CSS Arc<String>.
        assert!(Arc::ptr_eq(&deferred["index.html"], &deferred["about/index.html"]));
        assert!(!Arc::ptr_eq(&deferred["index.html"], &deferred["settings/index.html"]));
        // Non-session static doc keeps its own per-document CSS class without pulling session-only classes.
        let static_html = std::str::from_utf8(&files["static/index.html"]).unwrap();
        assert!(static_html.contains("padding:16px"), "non-session doc keeps its own CSS: {static_html}");
        assert!(!static_html.contains("display:flex;gap:8px"), "non-session doc must not inherit session CSS");

        let resolved_shared_weak = Arc::downgrade(&deferred["index.html"]);
        cache_session(&mut files, &activations, deferred, "ja-JP");
        // Deferred Arcs must be dropped after cache_session completes.
        assert_eq!(resolved_shared_weak.strong_count(), 0, "deferred Arc must not leak after cache_session");

        // Verify 2 distinct session assets (shared + distinct) + locale texts asset with exact SRI.
        let sessions: Vec<_> = files
            .iter()
            .filter(|(p, _)| p.starts_with("assets/session."))
            .collect();
        assert_eq!(sessions.len(), 2, "expected 1 shared + 1 distinct session asset");

        let (ja_path, ja_bytes) = files
            .iter()
            .find(|(p, _)| p.starts_with("assets/texts.ja-JP."))
            .expect("ja-JP texts asset");
        let ja_digest = Sha256::digest(ja_bytes);
        assert_eq!(ja_path, &format!("assets/texts.ja-JP.{}.js", &format!("{ja_digest:x}")[..12]));
        let ja_sri = STANDARD.encode(ja_digest);

        let idx_html = std::str::from_utf8(&files["index.html"]).unwrap();
        let about_html = std::str::from_utf8(&files["about/index.html"]).unwrap();
        let set_html = std::str::from_utf8(&files["settings/index.html"]).unwrap();
        let expected_texts_tag = format!(r#"<script src="/{ja_path}" integrity="sha256-{ja_sri}"></script>"#);
        assert!(idx_html.contains(&expected_texts_tag));
        assert!(about_html.contains(&expected_texts_tag));
        assert!(!set_html.contains(&expected_texts_tag));

        for (path, bytes) in &sessions {
            let d = Sha256::digest(bytes);
            assert_eq!(*path, &format!("assets/session.{}.js", &format!("{d:x}")[..12]));
            let sri = STANDARD.encode(d);
            let tag = format!(r#"<script src="/{path}" integrity="sha256-{sri}"></script>"#);
            assert!(idx_html.contains(&tag) || set_html.contains(&tag), "missing SRI tag for {path}");
        }
    }
}
