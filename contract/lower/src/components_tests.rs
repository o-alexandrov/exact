//! Admission unit tests for compiled-once components (`contract/lower/src/components.rs`).

use super::*;
use std::time::Instant;

fn admission_work(components: usize, calls: usize, repetitions: usize) -> AdmissionWork {
    let mut source = String::from("component App\n  view\n    column\n");
    for i in 0..components {
        for gap in 1..=calls {
            source += &format!("      Badge{i}(gap={gap})\n");
        }
    }
    for i in 0..components {
        source += &format!(
            "component Badge{i}\n  props\n    gap: number\n  view\n    text \"Badge\" margin-top=gap margin-bottom=(gap + 1)\n"
        );
    }
    let file = contract_syntax::parse(&source).unwrap();
    let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
    assert_eq!(checked.expanded.instances.len(), 1 + components * calls);
    let mut work = AdmissionWork::default();
    let start = Instant::now();
    for _ in 0..repetitions {
        let prepared = prepare(&checked, false, &mut work);
        assert_eq!(
            prepared.as_ref().map(|p| p.defs.len()),
            (calls >= 2).then_some(components)
        );
    }
    println!(
        "{components} components with {calls} calls each: {work:?} in {:?}",
        start.elapsed()
    );
    work
}

fn bounded(work: &AdmissionWork, expanded_nodes: usize, has_candidates: bool) -> bool {
    work.walks == usize::from(has_candidates)
        && work.nodes == if has_candidates { expanded_nodes } else { 0 }
}

#[test]
fn expanded_style_admission_walks_at_most_once() {
    for components in [8, 64] {
        for calls in [1, 2] {
            let expanded_nodes = 1 + components * calls;
            assert!(bounded(
                &admission_work(components, calls, 1),
                expanded_nodes,
                calls == 2
            ));
        }
    }
}

fn designed(source: &str, design: Option<&str>) -> contract_syntax::File {
    let mut file = contract_syntax::parse(source).unwrap();
    file.design = design.map(|text| contract_syntax::DesignSource {
        path: "app.forma".into(),
        home: "app.forma".into(),
        text: text.into(),
        source_id: 1,
        bindable: false,
        package: None,
        root: None,
    });
    file
}

/// The components admission keeps compiled once, and its work.
fn kept(file: &contract_syntax::File) -> (Vec<String>, AdmissionWork) {
    let checked = contract_types::check(file, crate::is_module_tag).unwrap();
    let mut work = AdmissionWork::default();
    let prepared = prepare(&checked, true, &mut work);
    let kept = prepared.map_or_else(Vec::new, |p| {
        p.defs
            .into_keys()
            .map(|(name, ctx)| ctx.def_name(&name))
            .collect()
    });
    (kept, work)
}

const CHOOSING: &str = "component App\n  view\n    column\n      Badge(on=true)\n      Badge(on=false)\ncomponent Badge\n  props\n    on: bool\n  view\n    text \"Badge\" color=(on ? \"ink\" : \"accent\") margin-top=(on ? \"pad\" : \"4px\") -exact-mode=(on ? \"density=compact\" : \"density=roomy\")\n";
const CHOOSING_DESIGN: &str = "forma app\n\naxes\n  density = compact | roomy\n\ntheme\n  ink = #112233\n  accent = #445566\n  pad = 8px\n";
const OTHER_DESIGN: &str =
    "forma other\n\naxes\n  size = small | large\n\ntheme\n  gap.big = 24px\n";

#[test]
fn a_component_choosing_its_designs_tokens_and_modes_stays_compiled_once() {
    let file = designed(CHOOSING, Some(CHOOSING_DESIGN));
    assert_eq!(kept(&file).0, ["Badge"]);
    // Another design bound in its own context changes nothing for `file`.
    let other = designed(
        "component App\n  view\n    text \"x\"\n",
        Some(OTHER_DESIGN),
    );
    let mut other_cx = crate::cx::LowerCx::default();
    crate::theme::bind_axes(&mut other_cx, &other);
    let _scope = crate::theme::lint_scope(&mut other_cx, &other);
    assert_eq!(kept(&file).0, ["Badge"]);
}

#[test]
fn optional_tints_can_choose_literal_colors_but_the_payload_needs_the_caller() {
    let source = r##"type Viewport = { width: number }
component App:
  view:
    column:
      Label(tint=some("#123456"))
      Label(tint=none)
component Label(tint: string?, t: number = 1):
  resource vp = exactViewport() as shape Viewport
  derive fill = match tint { case some(t) => t, case none => "#abcdef" }
  view:
    column:
      text `${vp.width}` color=fill
"##;
    let retained = |src: &str| kept(&contract_syntax::parse(src).unwrap()).0;
    assert!(retained(source).is_empty());
    let literal = source.replace("=> t,", "=> \"#123456\",");
    assert_eq!(retained(&literal), ["Label"]);
    let arm = literal.replace(
        "      text `${vp.width}` color=fill",
        "      match tint:\n        some(t):\n          text \"Label\" color=t\n        case none",
    );
    assert_eq!(retained(&arm), ["Label"]);
}

#[test]
fn admission_reads_no_measures_an_earlier_design_left() {
    let source = "component App\n  view\n    column\n      Badge(on=true)\n      Badge(on=false)\ncomponent Badge\n  props\n    on: bool\n  view\n    text \"Badge\" margin-top=(on ? \"gap.big\" : \"4px\")\n";
    let file = designed(source, None);
    assert!(kept(&file).0.is_empty());
    let other = designed(
        "component App\n  view\n    text \"x\"\n",
        Some(OTHER_DESIGN),
    );
    let mut other_cx = crate::cx::LowerCx::default();
    let _scope = crate::theme::lint_scope(&mut other_cx, &other);
    assert!(crate::theme::measure_named(&other_cx, "gap.big").is_some());
    assert!(kept(&file).0.is_empty());
    let mut file_cx = crate::cx::LowerCx::default();
    let _none = crate::theme::lint_scope(&mut file_cx, &file);
    assert!(crate::theme::measure_named(&file_cx, "gap.big").is_none());
}

#[test]
fn admission_folds_the_design_only_for_a_shared_component() {
    let fonts = "font \"Bundled\"\n  400 = \"assets/fixture.ttf\"\n";
    let once = format!("{fonts}component App\n  view\n    column\n      Badge(weight=400)\n      Other()\ncomponent Badge\n  props\n    weight: number\n  view\n    text \"Badge\" font-weight=weight\ncomponent Other\n  view\n    text \"Other\"\n");
    let (kept_once, work) = kept(&designed(&once, Some(CHOOSING_DESIGN)));
    assert!(kept_once.is_empty());
    assert_eq!(work.foldings, 0);
    let shared = once.replace("      Other()\n", "      Badge(weight=700)\n");
    let (_, work) = kept(&designed(&shared, Some(CHOOSING_DESIGN)));
    assert_eq!(work.foldings, 1);
}

#[test]
fn admission_checks_each_distinct_expanded_style_value_once() {
    let checks = |values: &[&str]| {
        let mut source =
            String::from("enum Size = Small | Large\ncomponent App\n  view\n    column\n");
        for value in values {
            source += &format!("      Badge(gap={value})\n");
        }
        source += "component Badge\n  props\n    gap: number\n  view\n    text \"Badge\" margin-top=gap\n";
        let (names, work) = kept(&contract_syntax::parse(&source).unwrap());
        assert_eq!(names, ["Badge"]);
        work.style_checks
    };
    assert_eq!(checks(&["4"; 64]), 1);
    assert_eq!(checks(&["4", "8", "4", "8", "12"]), 3);
    // The same operands with different match patterns must not share a check.
    let small = "(match Size.Small { case Small => 4, case Large => 8 })";
    let large = "(match Size.Small { case Large => 4, case Small => 8 })";
    assert_eq!(checks(&[small, small, large]), 2);
}

#[test]
fn expanded_styles_share_checks_only_within_a_declaration() {
    let source = r#"type Viewport = { width: number }
component App
  state gap = 1
  view
    column
      Badge(n=gap)
      Card()
      Card()
      Tile()
      Tile()
component Card
  state gap = 2
  resource vp = exactViewport() when gap > 0 as shape Viewport
  mutation save as shape number
  view
    column
      Badge(n=gap)
      Badge(n=vp.width)
      Badge(n=(match save { case some(n) => n, case none => 0 }))
component Tile
  state gap = 3
  view
    column
      Badge(n=gap)
component Badge(n: number)
  view
    text "Badge" margin-top=n margin-bottom=(n + 1)
"#;
    let (names, work) = kept(&contract_syntax::parse(source).unwrap());
    assert_eq!(names, ["Badge"]);
    assert_eq!(
        work.style_checks, 10,
        "two attributes read three states, a resource and a mutation"
    );
}

#[test]
fn admission_indexes_distinct_style_values() {
    let work = admission_work(1, 64, 1);
    assert_eq!(work.style_checks, 128);
    assert!(work.style_probes <= 64, "{work:?}");
    let repeated = admission_work(16, 64, 1);
    assert_eq!(repeated.style_checks, work.style_checks);
    assert!(repeated.style_probes <= 16 * 64, "{repeated:?}");
}

#[test]
fn admission_checks_a_later_invalid_value_for_each_attribute() {
    let source = r#"component App
  view
    column
      Badge(n=2)
      Badge(n=2)
      Badge(n=0)
component Badge
  props
    n: number
  view
    text "Badge" margin-top=n widows=n
"#;
    // Zero is a valid margin. The minimum for widows is one.
    let (names, work) = kept(&contract_syntax::parse(source).unwrap());
    assert_eq!(work.style_checks, 4);
    assert!(names.is_empty());
}

#[test]
fn a_repeated_expanded_style_admission_walk_exceeds_its_bound() {
    for components in [8, 64] {
        let work = admission_work(components, 2, 2);
        assert_eq!(work.walks, 2);
        assert!(!bounded(&work, 1 + components * 2, true));
    }
}

fn lower_with_census(
    source: &str,
    design: Option<&str>,
    tier: crate::ComponentTier,
    capture_census: bool,
) -> (exact_plan::Plan, Option<crate::FramingCensus>) {
    let file = designed(source, design);
    let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
    let analysis = contract_analyze::check(&checked).unwrap();
    let mut capture = crate::LowerCapture::default();
    let options = crate::LowerOptions {
        capture_framing_census: capture_census,
        ..crate::LowerOptions::default()
    };
    let (plan, _) = crate::lower_all_with_options(
        &checked,
        &analysis,
        None,
        false,
        crate::Profile::default(),
        None,
        tier,
        options,
        Some(&mut capture),
    )
    .unwrap();
    (plan, capture.framing_census)
}

#[test]
fn repeated_component_uses_the_default_only_for_an_omitted_prop() {
    let source = r#"component App
  view
    column
      Badge()
      Badge(label="Sale")

component Badge(label: string = "New")
  view
    text label
"#;
    let lower = |src| lower_with_census(src, None, crate::ComponentTier::Frames, false).0;
    let plan = lower(source);
    assert_eq!(plan.component_defs.len(), 1);
    assert_eq!(plan.component_uses.len(), 2);
    let explicit = source
        .replace("Badge()", r#"Badge(label="New")"#)
        .replace(r#" = "New""#, "");
    assert_eq!(plan, lower(&explicit));
}

#[test]
fn a_shared_body_admits_an_own_role_and_an_element_command() {
    let source = r#"component App
  view
    column
      Field(id="a")
      Field(id="b")

component Field(id: string)
  action go
    focus(id)
  view
    row role="region" aria-label=id
      input id=id aria-label=id
      button press=go appearance="none"
        text id
"#;
    let reason = |src: &str| {
        let (plan, census) = lower_with_census(src, None, crate::ComponentTier::Frames, true);
        let reason = census.unwrap().components[0].rejection_reason.clone();
        assert_eq!(
            plan.component_defs.len(),
            usize::from(reason.is_none()),
            "{src}"
        );
        reason
    };
    for role in [
        "img",
        "log",
        "none",
        "presentation",
        "progressbar",
        "region",
        "separator",
    ] {
        assert_eq!(reason(&source.replace("region", role)), None, "{role}");
    }
    for command in [
        "blur()",
        "blur(id)",
        "selectText(id)",
        "setSelectionRange(id, 0, 1)",
        r#"setSelectionRange(id, 0, 1, "forward")"#,
    ] {
        assert_eq!(
            reason(&source.replace("focus(id)", command)),
            None,
            "{command}"
        );
    }
    for command in ["focus()", "selectText()", "openURL(id)"] {
        assert_eq!(
            reason(&source.replace("focus(id)", command)).as_deref(),
            Some("incomplete-types-or-impure-action"),
            "{command}"
        );
    }
    assert_eq!(
        // Commit 2f816c65d7 (`contract-framed-components`) intentionally added `tab` to
        // `FRAMED_ROLES`; verify a role outside `FRAMED_ROLES` (e.g. `menubar`) stays refused.
        reason(&source.replace("region", "menubar")).as_deref(),
        Some("placed-or-ambient-attr")
    );
}

#[test]
fn an_untyped_action_prop_with_one_signature_is_shared() {
    let source = r#"component App
  state taps = 0
  action add(step: number)
    taps = taps + step
  view
    column
      text `${taps}`
      Retry(label="A", retry=add(2))
      Retry(label="B", retry=add(5))

component Retry(label: string, retry: action)
  view
    button press=retry appearance="none"
      text label
"#;
    let unbound = |src: &str| src.replace("add(2)", "add").replace("add(5)", "add");
    let direct = unbound(source)
        .replace("add(step: number)", "add")
        .replace("taps + step", "taps + 1");
    let local = source.replace(
        "  view\n    button press=retry",
        "  action tap\n    retry()\n  view\n    button press=tap",
    );
    let lower = |src: &str| lower_with_census(src, None, crate::ComponentTier::Frames, false).0;
    for src in [source, &direct, &local] {
        let plan = lower(src);
        assert_eq!(plan.component_defs.len(), 1);
        assert_eq!(plan.component_uses.len(), 2);
        assert_eq!(
            plan,
            lower(&src.replace("retry: action", "retry: action()"))
        );
    }

    // A press can supply a MouseEvent even when the handler binds no arguments.
    let mixed = source
        .replace(
            "  action add",
            "  action click(e: MouseEvent)\n    taps = taps + e.detail\n  action add",
        )
        .replace(
            "    column",
            r#"    column
      Retry(label="C", retry=click)"#,
        );
    let plan = lower(&mixed);
    assert!(plan.takes_mouse_record());
    assert_eq!(plan.component_uses.len(), 2);
    assert!(plan
        .component_use_actions
        .iter()
        .all(|a| a.curried.len == plan.action(a.target).params.len));

    for src in [
        unbound(source).replace("press=retry", "press=retry(2)"),
        unbound(source)
            .replace("press=retry", "hover=retry")
            .replace("step: number", "step: bool")
            .replace("taps + step", "step ? 1 : 0"),
    ] {
        assert_eq!(lower(&src).component_uses.len(), 2, "{src}");
    }

    // A child and a statement supply the parameters too.
    let passed = source.replace(
        "    button press=retry",
        r#"    column
      Child(label=label, retry=retry)
component Child(label: string, retry: action)
  view
    button press=retry"#,
    );
    assert_eq!(lower(&passed).component_uses.len(), 3);
    let stated = unbound(&local).replace("retry()", "retry(2)");
    assert_eq!(lower(&stated).component_uses.len(), 2);
}

// A shared body's width query read `@exact_rm` through the `Ref::Resource(u32::MAX)`
// placeholder and panicked when the root's own `exactViewport()` answered the query.
#[test]
fn a_shared_body_reads_the_root_viewport_behind_a_width_query() {
    let source = r#"type Viewport = { width: number }
component App
  resource viewport = exactViewport() as shape Viewport
  view
    column
      Badge(label="A")
      Badge(label="B")

style Wide
  opacity=1
  @media (max-width: 744.9px)
    opacity=0.5

component Badge(label: string)
  view
    row
      text(label, class=Wide)
"#;
    let lower = |src| lower_with_census(src, None, crate::ComponentTier::Frames, false).0;
    assert_eq!(lower(source).component_defs.len(), 1);
    // Without an authored viewport the queries read a synthetic one on the root.
    let synthetic = source.replace(
        "  resource viewport = exactViewport() as shape Viewport\n",
        "",
    );
    assert_eq!(lower(&synthetic).component_defs.len(), 1);
}

/// The plan of a routed app, and how many elements carry a `navigationKey`.
fn routed(source: &str) -> (exact_plan::Plan, usize) {
    let plan = lower_with_census(source, None, crate::ComponentTier::Frames, false).0;
    // Count per-node `navigationKey` bindings (identical literal binding ranges may share
    // one `plan.bindings` row across nodes).
    let keys = plan
        .nodes
        .iter()
        .flat_map(|n| n.bindings.iter().map(|id| plan.binding(id)))
        .filter(|b| b.kind == exact_plan::BindingKind::Prop)
        .filter(|b| b.id == exact_kernel_style::PropId::NavigationKey as u16)
        .count();
    (plan, keys)
}

/// The root element of a page carries its visit's key. A body that several pages share
/// would lose it.
#[test]
fn the_root_of_a_page_stays_out_of_a_shared_body() {
    let routes = |home: &str, far: &str| {
        format!(
            "routes nav\n  home \"/\" {home}\n  far \"/far\" {far}\n  notfound Lost\n\
             component App\n  view\n    column\n      outlet\n\
             component Lost\n  view\n    text \"Lost\"\n"
        )
    };
    let page = "component Page\n  view\n    column\n      text \"Page\"\n      text \"Text\"\n";
    let frame =
        "component Frame\n  slot\n  view\n    column\n      text \"Title\"\n      children\n\
                 component Badge\n  view\n    column\n      text \"One\"\n      text \"Two\"\n";
    let using = |name: &str, body: &str| format!("component {name}\n  view\n    {body}\n");
    let home = using("Home", "Page()");
    let far = using("Far", "Page()");
    let fill = "Frame()\n      Badge()\n      Badge()";
    let filled = [using("Home", fill), using("Far", fill)].concat();
    // Eight calls of one component let the checks keep it unexpanded.
    let many = "Frame()\n      Badge()\n      Badge()\n      Badge()\n      Badge()";
    let often = [using("Home", many), using("Far", many)].concat();
    let shell = "component Shell\n  slot\n  view\n    Pass()\n      children\n\
                 component Pass\n  slot\n  view\n    children\n";
    let passed = [
        using("Home", "Shell()\n      Page()"),
        using("Far", "Shell()\n      Page()"),
    ];
    let named = "component Panel\n  slot\n  slot body\n  view\n    @body\n";
    let body = "Panel()\n      @body\n        Page()";
    let bodies = [using("Home", body), using("Far", body)].concat();
    for (source, uses) in [
        (format!("{}{page}", routes("Page", "Page")), 0),
        (format!("{}{page}{home}{far}", routes("Home", "Far")), 0),
        (format!("{}{frame}{filled}", routes("Home", "Far")), 4),
        (format!("{}{frame}{often}", routes("Home", "Far")), 8),
        (
            format!("{}{page}{shell}{}", routes("Home", "Far"), passed.concat()),
            0,
        ),
        (format!("{}{page}{named}{bodies}", routes("Home", "Far")), 0),
    ] {
        let (plan, keys) = routed(&source);
        // One on each of the three pages, and one on the app's root.
        assert_eq!(keys, 4, "{source}");
        assert_eq!(plan.component_uses.len(), uses, "{source}");
    }
}

/// Neither a keyed frame, a field called `stack` nor a list of the visits is a page.
#[test]
fn only_a_page_leaves_its_shared_body() {
    let keyed = r#"routes nav
  home "/" Home
  item "/items/:id" Item
  far "/far/:id" Far
component App
  view
    column
      outlet
component Home
  view
    text "Home"
component Item(id: string)
  view
    Editor() key=id
component Far(id: string)
  view
    Editor() key=id
component Editor
  state count = 0
  view
    column
      text `${count}`
"#;
    assert_eq!(routed(keyed).0.component_uses.len(), 2);
    let listed = r#"type Deck = { stack: string[] }
routes nav
  home "/" Home
  far "/far" Far
component App
  state deck: Deck = Deck(stack=["a", "b"])
  view
    column
      for card in deck.stack key=card
        Crumb(name=card)
      row
        for e in stack(nav) key=e.id
          Crumb(name=e.name)
      outlet
component Crumb(name: string)
  view
    column
      text name
component Home
  view
    text "Home"
component Far
  view
    text "Far"
"#;
    assert_eq!(routed(listed).0.component_uses.len(), 2);
}

/// A page component that does not read the router can be copied into a keyed frame.
#[test]
fn a_page_component_stands_in_a_keyed_frame() {
    let source = r#"routes nav
  home "/" Home
  notfound Lost
component App
  state selected = "a"
  view
    column
      Card(name=selected) key=selected
      outlet
component Home
  view
    text "Home"
component Lost
  view
    column role="note"
      text "Lost"
component Card(name: string)
  state count = 0
  view
    column
      text `${name} ${count}`
      Lost()
"#;
    assert_eq!(routed(source).0.component_uses.len(), 1);
}

/// A record's field called `stack` is not the router's, also around an inline component.
#[test]
fn a_field_called_stack_draws_no_pages() {
    let source = r#"type Deck = { stack: string[] }
routes nav
  home "/" Home
  far "/far" Far
component App
  state deck: Deck = Deck(stack=["a", "b"])
  view
    column
      for card in deck.stack key=card
        Crumb(name=card)
      outlet
component Crumb(name: string)
  view
    column
      text name
component Home
  view
    with style(color="red")
      Crumb(name="Home")
component Far
  view
    text "Far"
"#;
    // One on each page, and one on the app's root.
    assert_eq!(routed(source).1, 3);
}

/// A component that a route names reads the app's router wherever it stands, also in the
/// label that a shared caller merges from it.
#[test]
fn a_page_component_reads_the_router_at_its_other_uses() {
    let source = r#"routes nav
  home "/" Name
  both "/both" Both
  notfound Name
component App
  view
    column
      outlet
component Both
  view
    column
      Name()
      Name()
      Summary()
      Summary()
component Summary
  view
    column a11y-merge=true
      Name()
component Name
  STATE
  view
    column
      text top(nav).name
"#;
    for state in ["", "state count = 0"] {
        let (plan, _) = routed(&source.replace("STATE", state));
        assert_eq!(plan.component_uses.len(), 0, "{state}");
    }
}

#[test]
fn framing_census_is_off_by_default_and_reports_stages_reasons_and_counts() {
    let design = "forma app\n\ntheme\n  brand = #2563eb\n";
    let src = r##"component App
  view
    column
      ShellIcon(size=16, color="#ef4444")
      ShellIcon(size=16, color="brand")
      ShellIcon(size=16, color="light-dark(#111111, #eeeeee)")
      ShellIcon(size=16, color="currentColor")
      Counter(label="A")
      Counter(label="B")
      CondIcon(filled=true)
      CondIcon(filled=false)
      Solo(label="one")

component ShellIcon
  props
    size: number
    color: string
  view
    svg width=size height=size viewBox="0 0 24 24" color=color
      path d="M2 2h20v20H2z" fill="currentColor"

component Counter
  props
    label: string
  state count = 0
  action inc
    count = count + 1
  view
    button appearance="none" press=inc
      text `${label}:${count}`

component CondIcon
  props
    filled: bool
  view
    svg width=16 height=16 viewBox="0 0 24 24"
      if filled
        path d="M2 2h20v20H2z" fill="currentColor"
      else
        path d="M4 4h16v16H4z" fill="none" stroke="currentColor"

component Solo
  props
    label: string
  view
    text label
"##;
    // Off by default (P9): no census captured.
    let (_plan_off, census_off) =
        lower_with_census(src, Some(design), crate::ComponentTier::Frames, false);
    assert!(census_off.is_none());

    // Opt-in census captures every component's stage, span, reason, context counts, and totals.
    let (plan, census) = lower_with_census(src, Some(design), crate::ComponentTier::Frames, true);
    let census = census.expect("opt-in framing census captured");
    assert_eq!(census.plan_nodes, plan.nodes.len());
    assert_eq!(census.total_compiled_uses, plan.component_uses.len());
    assert!(!census.used_entry_fallback);
    assert_eq!(census.final_defs, vec!["Counter", "ShellIcon"]);

    let by_name = |name: &str| {
        census
            .components
            .iter()
            .find(|c| c.name == name)
            .unwrap_or_else(|| panic!("missing census entry for {name}"))
    };

    let icon = by_name("ShellIcon");
    assert_eq!(icon.stage, crate::FramingStage::Display);
    assert_eq!(icon.rejection_reason, None);
    assert_eq!(icon.final_defs, vec!["ShellIcon"]);
    assert_eq!(icon.remaining_inline_uses, 0);
    assert_eq!(icon.context_counts.get("default"), Some(&4));
    assert!(icon.span.line > 1);

    let counter = by_name("Counter");
    assert_eq!(counter.stage, crate::FramingStage::Frame);
    assert_eq!(counter.rejection_reason, None);
    assert_eq!(counter.final_defs, vec!["Counter"]);
    assert_eq!(counter.remaining_inline_uses, 0);
    assert_eq!(counter.context_counts.get("default"), Some(&2));

    let cond = by_name("CondIcon");
    assert_eq!(cond.stage, crate::FramingStage::Fallback);
    assert_eq!(cond.rejection_reason.as_deref(), Some("conditional-svg"));
    assert!(cond.final_defs.is_empty());
    assert_eq!(cond.remaining_inline_uses, 2);

    let solo = by_name("Solo");
    assert_eq!(solo.stage, crate::FramingStage::Fallback);
    assert_eq!(solo.rejection_reason.as_deref(), Some("single-use"));
    assert_eq!(solo.remaining_inline_uses, 1);

    // JSON serialization round-trips cleanly.
    let json: serde_json::Value = serde_json::from_str(&census.to_json_string()).unwrap();
    assert_eq!(json["plan_nodes"].as_u64(), Some(plan.nodes.len() as u64));
    assert_eq!(json["remaining_inline_uses"].as_u64(), Some(3));

    // Inline tier records tier-inline cleanly.
    let (_inline_plan, inline_census) =
        lower_with_census(src, Some(design), crate::ComponentTier::Inline, true);
    let inline_census = inline_census.unwrap();
    assert!(inline_census.final_defs.is_empty());
    assert!(inline_census
        .components
        .iter()
        .all(|c| c.stage == crate::FramingStage::Fallback
            && c.rejection_reason.as_deref() == Some("tier-inline")));
}

#[test]
fn svg_tint_admission_accepts_direct_svg_and_path_tint_and_keeps_others_strict() {
    let design = "forma app\n\ntheme\n  brand = #2563eb\n";
    let src = r##"component App
  state on = false
  state dyn_tint = "#ef4444"
  view
    column
      SvgIcon(size=16, color="#ef4444")
      SvgIcon(size=16, color="brand")
      SvgIcon(size=16, color=(on ? "#16a34a" : "#64748b"))
      SvgIcon(size=16, color=dyn_tint)
      PathIcon(size=16, color="#111111")
      PathIcon(size=16, color="brand")
      VarIcon(size=16, color="#ef4444")
      VarIcon(size=16, color="light-dark(var(--brand), #ffffff)")
      FillIcon(size=16, tint="#ef4444")
      FillIcon(size=16, tint="#2563eb")
      DerivedTintIcon(size=16, color="#ef4444")
      DerivedTintIcon(size=16, color="#2563eb")
      TextTint(label="a", color="#ef4444")
      TextTint(label="b", color="#2563eb")

component SvgIcon
  props
    size: number
    color: string
  view
    svg width=size height=size viewBox="0 0 24 24" color=color
      path d="M2 2h20v20H2z" fill="currentColor"

component PathIcon
  props
    size: number
    color: string
  view
    svg width=size height=size viewBox="0 0 24 24"
      path d="M2 2h20v20H2z" color=color fill="currentColor"

component VarIcon
  props
    size: number
    color: string
  view
    svg width=size height=size viewBox="0 0 24 24" color=color
      path d="M2 2h20v20H2z" fill="currentColor"

component FillIcon
  props
    size: number
    tint: string
  view
    svg width=size height=size viewBox="0 0 24 24"
      path d="M2 2h20v20H2z" fill=tint

component DerivedTintIcon
  props
    size: number
    color: string
  derive resolved = color
  view
    svg width=size height=size viewBox="0 0 24 24" color=resolved
      path d="M2 2h20v20H2z" fill="currentColor"

component TextTint
  props
    label: string
    color: string
  view
    text label color=color
"##;
    let (plan, census) = lower_with_census(src, Some(design), crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    assert_eq!(
        census.final_defs,
        vec!["DerivedTintIcon", "FillIcon", "PathIcon", "SvgIcon", "TextTint"],
        "unexpected census: {census:#?}"
    );
    assert_eq!(plan.component_uses.len(), 11);

    let by_name = |name: &str| census.components.iter().find(|c| c.name == name).unwrap();
    let svg_icon = by_name("SvgIcon");
    assert_eq!(svg_icon.stage, crate::FramingStage::Display);
    assert_eq!(svg_icon.remaining_inline_uses, 1);
    assert_eq!(svg_icon.context_counts.get("default"), Some(&3));
    assert_eq!(svg_icon.context_counts.get("unproved_tint"), Some(&1));

    let path_icon = by_name("PathIcon");
    assert_eq!(path_icon.stage, crate::FramingStage::Display);
    assert_eq!(path_icon.remaining_inline_uses, 0);

    let var_icon = by_name("VarIcon");
    assert_eq!(var_icon.stage, crate::FramingStage::Fallback);
    assert_eq!(var_icon.remaining_inline_uses, 2);

    for proved in ["FillIcon", "DerivedTintIcon", "TextTint"] {
        let entry = by_name(proved);
        assert_eq!(entry.stage, crate::FramingStage::Display, "{proved}");
        assert_eq!(entry.remaining_inline_uses, 0, "{proved}");
    }
}

#[test]
fn selective_nested_parent_fallback_preserves_siblings_and_depth_boundary() {
    let src = r##"component App
  state dyn_tint = "#ef4444"
  view
    column
      Wrapper(label="bad1")
      Wrapper(label="bad2")
      BadTintParent(tint=dyn_tint)
      BadTintParent(tint="#2563eb")
      GoodCard(title="one")
      GoodCard(title="two")
      Badge(label="root1")
      Badge(label="root2")
      ShellIcon(size=16, color="#111111")
      ShellIcon(size=16, color="#222222")

component Badge
  props
    label: string
  view
    text label

component ShellIcon
  props
    size: number
    color: string
  view
    svg width=size height=size viewBox="0 0 24 24" color=color
      path d="M2 2h20v20H2z" fill="currentColor"

component Wrapper(label: string)
  view
    row
      BadButtonParent(label=label)

component BadButtonParent
  props
    label: string
  view
    button
      Badge(label=label)

component BadTintParent
  props
    tint: string
  view
    row
      ShellIcon(size=16, color=tint)

component GoodCard
  props
    title: string
  state open = false
  action toggle
    open = !open
  view
    column
      button appearance="none" press=toggle
        Badge(label=title)
      if open
        ShellIcon(size=16, color="#16a34a")
"##;
    let (_plan, census) = lower_with_census(src, None, crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    assert_eq!(census.final_defs, vec!["Badge", "GoodCard", "ShellIcon"]);
    let by_name = |name: &str| census.components.iter().find(|c| c.name == name).unwrap();
    assert_eq!(
        by_name("Wrapper").rejection_reason.as_deref(),
        Some("nested-dag-pruned")
    );
    assert_eq!(
        by_name("BadButtonParent").rejection_reason.as_deref(),
        Some("nested-parent-uncovered-body-site")
    );
    assert_eq!(
        by_name("BadTintParent").rejection_reason.as_deref(),
        Some("nested-parent-uncovered-body-site")
    );
    assert_eq!(by_name("GoodCard").stage, crate::FramingStage::Frame);
    assert_eq!(by_name("Badge").stage, crate::FramingStage::Display);
    assert_eq!(by_name("ShellIcon").stage, crate::FramingStage::Display);

    // Depth 16 vs depth 17 boundary: depth 16 compiles all 16 defs; depth 17 prunes D0 and keeps 16.
    let chain = |depth: usize| -> String {
        let mut s = String::from(
            "component App\n  view\n    column\n      D0(label=\"a\")\n      D0(label=\"b\")\n",
        );
        for i in 0..depth {
            if i + 1 < depth {
                s.push_str(&format!(
                    "component D{i}\n  props\n    label: string\n  view\n    column\n      D{}(label=label)\n",
                    i + 1
                ));
            } else {
                s.push_str(&format!(
                    "component D{i}\n  props\n    label: string\n  view\n    text label\n"
                ));
            }
        }
        s
    };
    let (p16, c16) = lower_with_census(&chain(16), None, crate::ComponentTier::Frames, true);
    assert_eq!(p16.component_defs.len(), 16);
    assert_eq!(c16.unwrap().final_defs.len(), 16);

    let (p17, c17) = lower_with_census(&chain(17), None, crate::ComponentTier::Frames, true);
    let c17 = c17.unwrap();
    assert_eq!(p17.component_defs.len(), 16);
    let d0 = c17.components.iter().find(|c| c.name == "D0").unwrap();
    assert_eq!(d0.stage, crate::FramingStage::Fallback);
    assert_eq!(d0.rejection_reason.as_deref(), Some("nested-dag-pruned"));
}

#[test]
fn expanded_style_refusals_deduplicates_lifted_identifiers_across_instances() {
    let src = r#"component App
  view
    column
      Chip(label="a")
      Chip(label="b")
      Chip(label="c")
      Chip(label="d")
      Chip(label="e")
      Chip(label="f")

component Chip
  props
    label: string
  state active = false
  derive w = active ? 120 : 80
  action toggle
    active = !active
  view
    button appearance="none" press=toggle width=(w + 4)
      text label
"#;
    let file = contract_syntax::parse(src).unwrap();
    let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
    let mut work = AdmissionWork::default();
    let prepared = prepare_with_expanded_tier(
        &file,
        &checked.types,
        &checked.expanded,
        true,
        true,
        &Default::default(),
        None,
        &mut Default::default(),
        &Default::default(),
        None,
        &mut work,
    );
    assert_eq!(prepared.unwrap().defs.len(), 1);
    assert_eq!(work.style_checks, 1);
}

#[test]
fn local_id_belongs_to_one_component() {
    let source = r#"component App:
  view:
    column:
      Entry(title="Front")
      Entry(title="Back")

component Entry(title: string):
  derive fieldID = localId("field")
  action edit:
    focus(fieldID)
  view:
    column:
      input id=fieldID aria-label=title
      button "Edit" press=edit
"#;
    let (plan, _) = lower_with_census(source, None, crate::ComponentTier::Frames, false);
    assert_eq!(plan.component_uses.len(), 2);
    lower_with_census(source, None, crate::ComponentTier::Inline, false);
    let read = source.replace(
        "    focus(fieldID)",
        "    focus(fieldID)\n    lang = canonicalLocale(langOf(fieldID))",
    );
    let read = read.replace("  derive fieldID", "  state lang = \"\"\n  derive fieldID");
    lower_with_census(&read, None, crate::ComponentTier::Frames, false);
    // An app's own function of that name could hand the id on.
    let own = format!("fn langOf(id: string) -> string = id\n{read}");
    let error = contract_syntax::parse(&own).unwrap_err();
    assert!(error.message.contains("private"), "{error:?}");
    let keyed = source.replace(r#"Entry(title="Back")"#, r#"Entry(title="Back") key="b""#);
    lower_with_census(&keyed, None, crate::ComponentTier::Frames, false);
    let routed = source.replace(
        "component App:",
        r#"routes nav:
  home "/" HomePage

component App:
  view:
    column:
      outlet

component HomePage:"#,
    );
    lower_with_census(&routed, None, crate::ComponentTier::Frames, false);
    let tools = format!(
        r#"{source}
preview "Entry":
  for row in ["a", "b"] key=row:
    Entry(title="Front")
assert Entry(title="Front"):
  expect title === "Front"
"#
    );
    lower_with_census(&tools, None, crate::ComponentTier::Frames, false);
    let placeholders = routed.replace(
        "routes nav:\n  home \"/\" HomePage",
        r#"routes nav pending=HomePage:
  home "/" split HomePage width=240 minWidth=600 empty=HomePage:
    child "/c" Detail
component Detail:
  view:
    text "Detail""#,
    );
    lower_with_census(&placeholders, None, crate::ComponentTier::Frames, false);
    for (from, to, hint) in [
        ("localId(\"field\")", "localId(title)", "literal"),
        ("localId(\"field\")", "localId(\"\")", "nonempty"),
        (
            "  action edit:",
            "  derive other = localId(\"field\")\n  action edit:",
            "once",
        ),
        ("id=fieldID ", "", "id=fieldID"),
        (
            "input id=fieldID",
            "for key in [1, 2] key=key:\n        input id=fieldID",
            "loop",
        ),
        (
            "input id=fieldID aria-label=title\n      button \"Edit\" press=edit",
            r#"Frame():
        input id=fieldID aria-label=title
      button "Edit" press=edit
component Frame:
  slot
  view:
    text "Loading""#,
            "id=fieldID",
        ),
        (
            "input id=fieldID aria-label=title\n      button \"Edit\" press=edit",
            r#"Frame():
        input id=fieldID aria-label=title
component Frame:
  slot
  view:
    column:
      children
      children"#,
            "slot",
        ),
        (
            "input id=fieldID aria-label=title\n      button \"Edit\" press=edit",
            r#"Frame():
        @body(id=fieldID):
          input aria-label=title
component Frame(@body: view):
  view:
    column:
      @body"#,
            "private",
        ),
        ("button \"Edit\"", "button \"Edit\" id=fieldID", "once"),
        (
            "button \"Edit\" press=edit",
            "Other(target=fieldID)\n\ncomponent Other(target: string):\n  view:\n    text target",
            "private",
        ),
        (
            "  action edit:",
            "  derive copy = fieldID\n  action edit:",
            "private",
        ),
    ] {
        let changed = source.replace(from, to);
        let error = contract_syntax::parse(&changed).unwrap_err();
        assert!(
            error.message.contains("localId") && error.message.contains(hint),
            "{error:?}"
        );
    }
}

#[test]
fn local_id_keeps_list_row_roots() {
    let source = r#"component App:
  state marked = ""
  action move(item: string, before: string?):
    marked = item
  action remove(id: string):
    marked = id
  view:
    column:
      list virtualized=true height=200:
        for x in ["a", "b"] key=x:
          column:
            Entry(title=x)
      list id="tiles" display="grid" grid-template-columns="100px 100px" reorderdrop=move:
        for x in ["a", "b"] key=x:
          column width=100 height=100 reorderFor="tiles":
            Entry(title=x)
      list flex=1:
        for x in ["a", "b"] key=x:
          row delete=remove(x):
            Entry(title=x)

component Entry(title: string):
  derive fieldID = localId("field")
  view:
    input id=fieldID aria-label=title
"#;
    let (plan, _) = lower_with_census(source, None, crate::ComponentTier::Frames, false);
    assert!(plan.strings.iter().any(|s| s == "exact-swipe-delete"));
}

#[test]
fn local_id_keeps_a_keyed_wrapper_and_independent_slots() {
    let src = r#"component App:
  state selected = "a"
  view:
    column:
      Frame() key=selected:
        Entry()
component Frame:
  slot
  view:
    column:
      children
component Entry:
  derive fieldID = localId("field")
  view:
    Layout():
      @head:
        text "Title"
      @body:
        input id=fieldID aria-label="Title"
component Layout(@head: view, @body: view):
  view:
    column:
      @head
      @body
"#;
    lower_with_census(src, None, crate::ComponentTier::Frames, false);
    for change in ["", "      @body\n      @body\n"] {
        let err = contract_syntax::parse(&src.replace("      @body\n", change)).unwrap_err();
        assert_eq!(err.id, "syntax-local-id");
    }
}

#[test]
fn local_id_does_not_capture_an_action_or_record() {
    for src in [
        r#"component App:
  state label = ""
  action localId(x: string):
    label = x
  view:
    button "Save" press=localId("x")
"#,
        r#"type localId = { value: string }
component App:
  derive item = localId(value="hello")
  view:
    text item.value
"#,
    ] {
        lower_with_census(src, None, crate::ComponentTier::Frames, false);
    }
}

#[test]
fn preview_checks_the_key_in_the_row_scope() {
    for key in ["missing", "[row]"] {
        let src = format!(
            r#"component App:
  view:
    text "Here"
preview "List":
  for row in ["a"] key={key}:
    text row
"#
        );
        let file = contract_syntax::parse(&src).unwrap();
        assert!(contract_types::check(&file, crate::is_module_tag).is_err());
    }
}

#[test]
fn a_call_around_the_page_scroller_stays_inline() {
    for (word, shared) in [("document", 2), ("document=true", 2), ("document=false", 3)] {
        let source = format!(
            r#"component App:
  view:
    column height="100%":
      Frame():
        scroll {word} flex=1 min-height=0:
          column:
            Frame():
              text "One"
            Frame():
              text "Two"
component Frame:
  slot
  view:
    column flex=1 min-height=0:
      children
"#
        );
        let (plan, _) = lower_with_census(&source, None, crate::ComponentTier::Frames, false);
        assert_eq!(plan.component_uses.len(), shared, "{word}");
    }
}

#[test]
fn repeated_styles_share_the_verdict_across_components() {
    for (style, valid) in [("margin-top=(gap + 1)", true), ("widows=gap", false)] {
        let source = format!(
            r#"component App
  view
    column
      Tag(gap=0)
      Tag(gap=0)
      Badge(gap=0)
      Badge(gap=0)
component Tag(gap: number)
  view
    text "Tag" {style}
component Badge(gap: number)
  view
    text "Badge" {style}
"#
        );
        let (names, work) = kept(&contract_syntax::parse(&source).unwrap());
        assert_eq!(names.len(), if valid { 2 } else { 0 }, "{style}");
        assert_eq!(work.style_checks, 1, "{style}");
    }
}

/// A state that a color reads starts from what its component is given, so the props that its start
/// value reads count as the color's own. A length can stay in a shared body.
#[test]
fn a_color_reads_the_props_that_its_state_starts_from() {
    for (start, style, shared) in [
        ("name", "background-color", 0),
        ("(size > 1 ? \"red\" : name)", "background-color", 0),
        ("\"red\"", "background-color", 2),
        ("name", "height", 2),
    ] {
        let source = format!(
            r#"component App:
  view:
    column:
      Dot(name="red", size=1)
      Dot(name="blue", size=2)
component Dot(name: string, size: number):
  state start = {start}
  state room = size
  view:
    column width=room {style}=start
"#
        );
        let (plan, _) = lower_with_census(&source, None, crate::ComponentTier::Frames, false);
        assert_eq!(plan.component_uses.len(), shared, "{start} {style}");
    }
}

#[test]
fn publication_reuses_each_selection_and_literal_style() {
    for (extra, expansions) in [("", 1), ("      Icon(tint=shade)", 2)] {
        let source = format!(
            r##"component App:
  state shade = "red"
  view:
    column width=321:
      Icon(tint="red")
      Icon(tint="blue")
{extra}
      Label(flag=false)
component Label(flag: bool):
  view:
    column:
      if flag:
        text "Discard"
      else:
        text "Keep"
component Icon(tint: string):
  view:
    svg width=16 height=16 viewBox="0 0 24 24" color=tint:
      path d="M2 2h20v20H2z" fill="currentColor"
"##
        );
        crate::components_admit::EXPANSIONS.set(0);
        crate::cx::STYLE_PROBES.set(0);
        let (plan, _) = lower_with_census(&source, None, crate::ComponentTier::Frames, false);
        assert_eq!(plan.component_uses.len(), 2);
        assert!(!plan.strings.iter().any(|s| s == "Discard"));
        assert_eq!(crate::components_admit::EXPANSIONS.get(), expansions);
        // The column width and both SVG dimensions are checked once each.
        assert_eq!(crate::cx::STYLE_PROBES.get(), 3);
    }
}

#[test]
fn literal_helper_calls_keep_only_the_chosen_text() {
    let source = r#"fn label(n: number) -> string = n < 0 ? "Below" : "Above"
component App:
  view:
    text label(-2)
"#;
    let (plan, _) = lower_with_census(source, None, crate::ComponentTier::Inline, false);
    let labels: Vec<_> = plan
        .strings
        .iter()
        .filter(|s| matches!(*s, "Below" | "Above"))
        .collect();
    assert_eq!(labels, ["Below"]);
}

#[test]
fn settled_grouped_labels_keep_the_else_text() {
    for (condition, written) in [
        ("flag", "false"),
        ("!enabled", "!true"),
        (r#"name == "b""#, r#""a" == "b""#),
    ] {
        for tag in ["header", "footer"] {
            let source = format!(
                r#"component App:
  view:
    Labels(flag=false, enabled=true, name="a")
component Labels(flag: bool, enabled: bool, name: string):
  view:
    list listStyle="inset-grouped":
      section:
        {tag}:
          if {condition}:
            text "Excluded"
          else:
            text "Visible"
      section:
        {tag}:
          if {written}:
            text "Other"
          else:
            text "Written"
"#
            );
            let file = designed(&source, None);
            let mut checked = contract_types::check(&file, crate::is_module_tag).unwrap();
            assert!(checked.expanded.decided_arms);
            for publish in [false, true] {
                checked.expanded.decided_arms = publish;
                let analysis = contract_analyze::check(&checked).unwrap();
                let plan = crate::lower(&checked, &analysis, None).unwrap();
                assert!(plan.strings.iter().any(|s| s == "Written"), "{source}");
                assert!(plan.strings.iter().any(|s| s == "Visible"), "{source}");
                // Commit 74af57ce3a (`contract-const-eval`) folds constant-false ternaries in
                // `expr.rs` on both passes, so the dead `"Excluded"` arm is never emitted.
                assert!(!plan.strings.iter().any(|s| s == "Excluded"), "{source}");
            }
        }
    }
}

#[path = "components_forwarded.rs"]
mod forwarded_actions;

#[path = "components_sizes.rs"]
mod sizes;

#[test]
fn single_value_sides_fn_admits_skeleton_while_unsafe_sides_stay_rejected() {
    // Covers `Skeleton`'s actual `skeletonRadius(variant)` + `animation=...` pattern across
    // web and native shortcut arms with `keep_keyed_calls = true`, and verifies that arbitrary
    // string parameters, passthrough `fn`s, mixed conditional branches, and multi-value
    // literal branches remain rejected from framing.
    let src = r##"enum SkeletonVariant = "text" | "rectangular" | "rounded" | "large" | "circular"

keyframes skeletonPulse:
  50% opacity=0.5

fn radiusExtraSmall() -> number = 4
fn radiusMedium() -> number = 12
fn radiusLarge() -> number = 16
fn skeletonRadius(v: SkeletonVariant) -> string = v == "rounded" ? `${radiusMedium()}px` : v == "large" ? `${radiusLarge()}px` : v == "circular" ? "50%" : `${radiusExtraSmall()}px`
fn passthroughRadius(raw: string) -> string = raw

component App:
  state reduced = false
  view:
    column:
      SkeletonLike(variant="rounded", reduced=reduced)
      SkeletonLike(variant="circular", reduced=reduced)
      ArbitraryStringBox(raw="12px")
      ArbitraryStringBox(raw="8px")
      PassthroughFnBox(raw="12px")
      PassthroughFnBox(raw="8px")
      MixedBranchBox(flag=true, raw="12px")
      MixedBranchBox(flag=false, raw="8px")
      MultiTemplateBox(n=4)
      MultiTemplateBox(n=8)

component SkeletonLike(variant: SkeletonVariant, reduced: bool):
  view:
    view border-radius=skeletonRadius(variant)
      width=40
      height=40
      animation=(reduced ? "none" : "skeletonPulse 2s ease-in-out infinite")

component ArbitraryStringBox(raw: string):
  view:
    view border-radius=raw width=40 height=40

component PassthroughFnBox(raw: string):
  view:
    view border-radius=passthroughRadius(raw) width=40 height=40

component MixedBranchBox(flag: bool, raw: string):
  view:
    view border-radius=(flag ? raw : "4px") width=40 height=40

component MultiTemplateBox(n: number):
  view:
    view border-radius=`${n}px 8px` width=40 height=40
"##;
    for platform in [Some("web"), Some("ios")] {
        let mut file = designed(src, None);
        file.names.vnext_mut().keep_keyed_calls = true;
        let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
        let analysis = contract_analyze::check(&checked).unwrap();
        let mut capture = crate::LowerCapture::default();
        let options = crate::LowerOptions {
            capture_framing_census: true,
            shortcut_platform: platform,
            ..crate::LowerOptions::default()
        };
        let (_plan, _) = crate::lower_all_with_options(
            &checked,
            &analysis,
            None,
            false,
            crate::Profile::default(),
            None,
            crate::ComponentTier::Frames,
            options,
            Some(&mut capture),
        )
        .unwrap();
        let census = capture.framing_census.unwrap();
        assert!(
            census.final_defs.iter().any(|d| d == "SkeletonLike"),
            "SkeletonLike should be framed on {platform:?}: {census:#?}"
        );
        for bad in [
            "ArbitraryStringBox",
            "PassthroughFnBox",
            "MixedBranchBox",
            "MultiTemplateBox",
        ] {
            assert!(
                !census.final_defs.iter().any(|d| d == bad),
                "{bad} must stay rejected on {platform:?}: {census:#?}"
            );
        }
    }
    // Computed multi-value `fn` and elliptical radii must still be refused by lowering.
    for invalid_src in [
        r##"enum K = "a" | "b"
fn multi(k: K) -> string = k == "a" ? "4px 8px" : "4px"
component App:
  view:
    column:
      Box(k="a")
      Box(k="b")
component Box(k: K):
  view:
    view border-radius=multi(k) width=40 height=40
"##,
        r##"component App:
  view:
    column:
      Box(flag=true)
      Box(flag=false)
component Box(flag: bool):
  view:
    view border-radius=(flag ? "4px / 8px" : "4px") width=40 height=40
"##,
    ] {
        let mut file = designed(invalid_src, None);
        file.names.vnext_mut().keep_keyed_calls = true;
        let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
        let analysis = contract_analyze::check(&checked).unwrap();
        let res = crate::lower_all_with_options(
            &checked,
            &analysis,
            None,
            false,
            crate::Profile::default(),
            None,
            crate::ComponentTier::Frames,
            crate::LowerOptions::default(),
            None,
        );
        assert!(res.is_err(), "invalid border-radius must still fail lowering");
    }
}

#[test]
fn style_expr_pure_fn_and_closed_enum_admit_while_pass_through_stays_refused() {
    let design = "forma app\n\ntheme\n  brand = #2563eb\n  danger = #dc2626\n  ink = #111827\n";
    let src = r##"enum Tone = "brand" | "danger" | "neutral"
enum Size = "sm" | "md"

fn toneInk(c: Tone?) -> string = match c { case some(x) => x == "danger" ? "danger" : x == "brand" ? "brand" : "ink", case none => "ink" }
fn sizeFont(s: Size) -> number = (s == "sm" ? 14 : 16) * 1.08
fn sizeLine(s: Size) -> number = (s == "sm" ? 20 : 24) * 1.08
fn passThroughColor(c: string) -> string = c

component App:
  view:
    column:
      MenuRow(label="One", tone=some("brand"))
      MenuRow(label="Two", tone=none)
      SizedLabel(label="Small", size="sm")
      SizedLabel(label="Medium", size="md")
      LeakColor(label="A", raw="#111111")
      LeakColor(label="B", raw="#222222")
      BadTone(label="X", tone=some("danger"))
      BadTone(label="Y", tone=none)

component MenuRow(label: string, tone: Tone?):
  view:
    text label color=toneInk(tone)

component SizedLabel(label: string, size: Size):
  view:
    text label font-size=sizeFont(size) line-height=`${sizeLine(size)}px`

component LeakColor(label: string, raw: string):
  view:
    text label color=passThroughColor(raw)

component BadTone(label: string, tone: Tone?):
  derive ink = toneInk(tone)
  view:
    text label color=ink
"##;
    let (plan, census) = lower_with_census(src, Some(design), crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    assert_eq!(
        census.final_defs,
        vec!["BadTone", "LeakColor", "MenuRow", "SizedLabel"],
        "unexpected census: {census:#?}"
    );
    assert_eq!(plan.component_uses.len(), 8);
    let leak = census.components.iter().find(|c| c.name == "LeakColor").unwrap();
    assert_eq!(leak.stage, crate::FramingStage::Display);
    assert_eq!(leak.remaining_inline_uses, 0);
}

#[test]
fn closed_color_prop_mixed_sites_inline_unbounded_state_and_refuse_multi_side_lists() {
    let src = r##"component App:
  state dyn_color = "#ef4444"
  view:
    column:
      ColorBox(tint="#111111")
      ColorBox(tint="#222222")
      ColorBox(tint=dyn_color)
      ColorBox(tint="#111111 #222222")
      StateColorBox(tint="#111111")
      StateColorBox(tint="#222222")
      DeriveAliasStateColorBox(tint="#111111")
      DeriveAliasStateColorBox(tint="#222222")

component ColorBox(tint: string):
  view:
    view border-color=tint:
      text "x"

component StateColorBox(tint: string):
  state cur = tint
  view:
    view background-color=cur:
      text "y"

component DeriveAliasStateColorBox(tint: string):
  state cur = tint
  derive bg = cur
  view:
    view background-color=bg:
      text "z"
"##;
    let (plan, census) = lower_with_census(src, None, crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    assert_eq!(census.final_defs, vec!["ColorBox"], "{census:#?}");
    assert_eq!(plan.component_uses.len(), 2);
    let cbox = census.components.iter().find(|c| c.name == "ColorBox").unwrap();
    assert_eq!(cbox.remaining_inline_uses, 2, "dyn_color and multi-side list must stay inline");
    assert_eq!(cbox.context_counts.get("unproved_tint"), Some(&2));
    let sbox = census.components.iter().find(|c| c.name == "StateColorBox").unwrap();
    assert_eq!(sbox.stage, crate::FramingStage::Fallback);
    assert_eq!(sbox.rejection_reason.as_deref(), Some("literal-input"));
    let dbox = census.components.iter().find(|c| c.name == "DeriveAliasStateColorBox").unwrap();
    assert_eq!(dbox.stage, crate::FramingStage::Fallback);
    assert_eq!(dbox.rejection_reason.as_deref(), Some("literal-input"));
}

#[test]
fn style_expr_proved_dimension_prop_forwards_through_wrapper_and_inlines_unproved_site() {
    let src = r#"fn boxWidth(w: number, h: number, maxH: string) -> string = w <= 0 ? "auto" : h > 0 && maxH.endsWith("px") ? `min(100%, ${w}px, calc(${maxH} * ${w} / ${h}))` : `${w}px`

component App:
  state dynH = "200px"
  view:
    column:
      OuterPic(w=320, h=180, maxH="100%")
      OuterPic(w=400, h=200, maxH="240px")
      InnerPic(w=100, h=100, maxH="100%")
      InnerPic(w=100, h=100, maxH=dynH)

component OuterPic(w: number, h: number, maxH: string = "100%"):
  view:
    view width="100%":
      InnerPic(w=w, h=h, maxH=maxH)

component InnerPic(w: number, h: number, maxH: string):
  view:
    view width=boxWidth(w, h, maxH) max-height=maxH:
      text "pic"
"#;
    let (plan, census) = lower_with_census(src, None, crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    assert_eq!(
        census.final_defs,
        vec!["InnerPic", "OuterPic"],
        "unexpected census: {census:#?}"
    );
    let inner = census.components.iter().find(|c| c.name == "InnerPic").unwrap();
    assert_eq!(inner.remaining_inline_uses, 1, "dynamic state maxH call site must stay inline");
    assert_eq!(inner.context_counts.get("unproved_tint"), Some(&1));
    assert!(plan.component_uses.len() >= 3);
}

#[test]
fn rating_component_stays_framed_with_mixed_callers_while_invalid_aria_checked_still_refuses() {
    let source = concat!(
        "enum RatingSize = \"sm\" | \"md\" | \"lg\"\n",
        "fn ratingPx(s: RatingSize) -> number = s == \"sm\" ? 18 : s == \"lg\" ? 30 : 24\n",
        "fn ratingStars(n: number) -> string = n == 1 ? \"1 Star\" : `${n} Stars`\n",
        "fn ratingFraction(v: number, i: number) -> number = max(0, min(1, v - i))\n",
        "component App:\n",
        "  state stars = 3\n",
        "  action setStars(n: number):\n",
        "    stars = n\n",
        "  action noop(n: number):\n",
        "    stars = stars\n",
        "  view:\n",
        "    column:\n",
        "      Rating(value=stars, readOnly=false, change=setStars, testId=\"edit\")\n",
        "      Rating(value=4.5, size=\"sm\", readOnly=true, change=noop)\n",
        "      Rating(value=2, max=some(10), size=\"lg\", readOnly=true, change=noop)\n",
        "component Rating:\n",
        "  props:\n",
        "    value: number\n",
        "    max: number? = none\n",
        "    size: RatingSize = \"md\"\n",
        "    readOnly: bool\n",
        "    change: action(number)\n",
        "    testId: string = \"\"\n",
        "  state hovered = 0\n",
        "  action aim(star: number, on: bool):\n",
        "    hovered = on ? star : hovered\n",
        "  action leave(on: bool):\n",
        "    hovered = on ? hovered : 0\n",
        "  derive px = ratingPx(size)\n",
        "  derive shown = !readOnly && hovered > 0 ? hovered : value\n",
        "  derive count = match max { case some(x) => x, case none => 5 }\n",
        "  view:\n",
        "    row role=(readOnly ? \"img\" : \"radiogroup\") aria-label=(readOnly ? ratingStars(value) : \"\") align-items=\"center\" line-height=0 hover=leave:\n",
        "      for i in range(count) key=i:\n",
        "        view position=\"relative\" display=\"flex\" flex-shrink=0:\n",
        "          button appearance=\"none\" border-width=0 padding=0 background-color=\"transparent\" role=(readOnly ? \"none\" : \"radio\") aria-checked=(!readOnly && value == i + 1) aria-label=(readOnly ? \"\" : ratingStars(i + 1)) press=change(value == i + 1 ? 0 : i + 1) hover=aim(i + 1) testId=(testId == \"\" ? \"\" : `${testId}-${i + 1}`) display=\"flex\" color=\"#888\" cursor=(readOnly ? \"default\" : \"pointer\") pointer-events=(readOnly ? \"none\" : \"auto\"):\n",
        "            text \"*\" font-size=px display=\"block\"\n",
        "          if ratingFraction(shown, i) > 0:\n",
        "            view position=\"absolute\" top=0 bottom=0 left=0 width=`${ratingFraction(shown, i) * 100}%` overflow=\"hidden\" display=\"flex\" color=\"#f90\" pointer-events=\"none\":\n",
        "              text \"*\" font-size=px display=\"block\"\n",
    );
    let file = contract_syntax::parse(source).unwrap();
    let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
    let analysis = contract_analyze::check(&checked).unwrap();
    let plan = crate::lower(&checked, &analysis, None).unwrap();
    let defs: Vec<&str> = plan.component_defs.iter().map(|d| plan.str(d.name)).collect();
    eprintln!("RATING_TEST defs={:?} uses={} nodes={} plan_bytes={}", defs, plan.component_uses.len(), plan.nodes.len(), plan.encode().len());
    assert!(defs.contains(&"Rating"), "Rating must stay framed: defs={defs:?}");
    assert_eq!(plan.component_uses.len(), 3, "all 3 mixed callers must reuse Rating");

    // Negative safety check: an invalid string literal passed to `aria-checked` via a string prop MUST still refuse!
    let bad = concat!(
        "component App:\n",
        "  view:\n",
        "    column:\n",
        "      BadCheck(chk=\"bogus\")\n",
        "      BadCheck(chk=\"true\")\n",
        "component BadCheck:\n",
        "  props:\n",
        "    chk: string\n",
        "  view:\n",
        "    button aria-checked=chk:\n",
        "      text \"x\"\n",
    );
    let bad_file = contract_syntax::parse(bad).unwrap();
    let bad_checked = contract_types::check(&bad_file, crate::is_module_tag).unwrap();
    let bad_analysis = contract_analyze::check(&bad_checked).unwrap();
    let err = crate::lower(&bad_checked, &bad_analysis, None).unwrap_err();
    assert!(err.id == "lower-attr-value" || err.id == "lower-attr-type", "invalid aria-checked string prop must still refuse: {err:?}");
}

#[test]
fn caller_derive_color_fn_proves_nested_dimension_prop_while_unsafe_derives_stay_rejected() {
    // Mirrors mixed `Chip` -> `ChipCore` (`derive fill = chipFill(...)`, `derive ink = chipInk(...)`)
    // -> `ButtonBase(fill=fill, fg=ink)` callers (pressable, non-pressable, deletable, omitted
    // default, keyed `for` loop). Verifies:
    // 1. Unshadowed caller derives backed by closed pure fns prove nested dimension/color props.
    // 2. Omitted callee defaults never resolve against caller derives.
    // 3. Pure fn parameters returned by a fn stay rejected.
    // 4. Same-named locals from `for`, `match`, or `let` hide caller derives, and an invalid
    //    shadowed value keeps inline lowering parity (produces the exact same refusal as inline).
    let src = r##"enum ChipColor = "default" | "primary"
fn chipFill(c: ChipColor, on: bool) -> string = c == "primary" ? "#cceeff" : (on ? "#2563eb" : "#eeeeee")
fn chipInk(c: ChipColor, on: bool) -> string = c == "primary" ? "#003366" : (on ? "#ffffff" : "#111111")
fn echoColor(s: string) -> string = s

component App:
  state hits = 0
  state items: string[] = ["#112233", "#445566"]
  state optColor: string? = some("#334455")
  action tap:
    hits = hits + 1
  view:
    column:
      ButtonBase(label="B1", fill="#2563eb", fg="#ffffff", press=tap):
        text "B1"
      ButtonBase(label="B2", fill="#eeeeee", fg="#111111", press=tap):
        text "B2"
      // Mixed Chip callers: pressable, non-pressable, deletable, omitted default color, loop
      Chip(label="One", color="primary", on=true, pressable=true, press=tap)
      Chip(label="Two", on=false, pressable=false, press=tap)
      for q in items key=q:
        Chip(label=q, color="primary", on=true, pressable=true, press=tap)
      // Negative: derive backed by mutable state, unproved prop, or passthrough fn param
      BadStateCaller(label="S1", press=tap)
      BadStateCaller(label="S2", press=tap)
      BadPropCaller(label="P1", raw="#111111", press=tap)
      BadPropCaller(label="P2", raw="#222222", press=tap)
      BadFnParamCaller(label="F1", raw="#111111", press=tap)
      BadFnParamCaller(label="F2", raw="#222222", press=tap)
      // Negative: caller derives shadowed by `for`, `match`, and `let` locals
      ForShadowCaller(items=items, press=tap)
      ForShadowCaller(items=items, press=tap)
      MatchShadowCaller(opt=optColor, press=tap)
      MatchShadowCaller(opt=optColor, press=tap)
      LetShadowCaller(raw="#111111", press=tap)
      LetShadowCaller(raw="#222222", press=tap)
      // Negative: omitted callee default (`outline`) must NOT resolve against caller derive
      DefaultShadowCaller(label="D1", press=tap)
      DefaultShadowCaller(label="D2", press=tap)

component ButtonBase(label: string, fill: string = "#eeeeee", fg: string = "#111111", press: action()):
  slot
  view:
    button appearance="none" aria-label=label press=press background-color=fill color=fg:
      children

component BadDefaultBtn(label: string, fill: string = "var(--missing)", press: action()):
  slot
  view:
    button appearance="none" aria-label=label press=press background-color=fill:
      children

component Chip(label: string, color: ChipColor = "default", on: bool = false, pressable: bool = true, press: action()):
  view:
    ChipCore(label=label, color=color, on=on, pressable=pressable, press=press)

component ChipCore(label: string, color: ChipColor, on: bool, pressable: bool, press: action()):
  derive fill = chipFill(color, on)
  derive ink = chipInk(color, on)
  view:
    row color=ink:
      if pressable:
        ButtonBase(label=label, fill=fill, fg=ink, press=press):
          text label
      else:
        row background-color=fill color=ink:
          text label

component BadStateCaller(label: string, press: action()):
  state dynFill = "#2563eb"
  derive fill = dynFill
  view:
    row:
      ButtonBase(label=label, fill=fill, fg="#ffffff", press=press):
        text label

component BadPropCaller(label: string, raw: string, press: action()):
  derive fill = raw
  view:
    row:
      ButtonBase(label=label, fill=fill, fg="#ffffff", press=press):
        text label

component BadFnParamCaller(label: string, raw: string, press: action()):
  derive fill = echoColor(raw)
  view:
    row:
      ButtonBase(label=label, fill=fill, fg="#ffffff", press=press):
        text label

component ForShadowCaller(items: string[], press: action()):
  derive fill = "#2563eb"
  view:
    column:
      for fill in items key=fill:
        ButtonBase(label=fill, fill=fill, fg="#ffffff", press=press):
          text fill

component MatchShadowCaller(opt: string?, press: action()):
  derive fill = "#2563eb"
  view:
    row:
      match opt:
        some(fill):
          ButtonBase(label=fill, fill=fill, fg="#ffffff", press=press):
            text fill
        case none

component LetShadowCaller(raw: string, press: action()):
  derive fill = "#2563eb"
  view:
    row:
      ButtonBase(label="L", fill=(match some(raw) { case some(fill) => fill, case none => "#ffffff" }), fg="#ffffff", press=press):
        text "L"

component DefaultShadowCaller(label: string, press: action()):
  derive fill = "#2563eb"
  view:
    row:
      ButtonBase(label=label, press=press):
        text label
"##;
    let (plan, census) = lower_with_census(src, None, crate::ComponentTier::Frames, true);
    let census = census.unwrap();
    let defs: Vec<&str> = plan.component_defs.iter().map(|d| plan.str(d.name)).collect();
    for expected in ["ButtonBase", "ChipCore", "Chip", "DefaultShadowCaller"] {
        assert!(defs.contains(&expected), "{expected} must be framed: defs={defs:?} census={census:#?}");
    }
    for rejected in [
        "BadStateCaller",
        "BadPropCaller",
        "BadFnParamCaller",
        "ForShadowCaller",
        "MatchShadowCaller",
        "LetShadowCaller",
    ] {
        assert!(!defs.contains(&rejected), "{rejected} must stay rejected: defs={defs:?} census={census:#?}");
    }

    // Invalid shadowed value parity: a `for`/`match`/`let` local shadowing a valid `derive fill`
    // with an invalid color MUST refuse identically under Frames and Inline lowering.
    for invalid_src in [
        r##"component App:
  state hits = 0
  action tap:
    hits = hits + 1
  view:
    column:
      ButtonBase(label="A", fill="#2563eb", press=tap):
        text "A"
      ButtonBase(label="B", fill="#eeeeee", press=tap):
        text "B"
      ShadowBad(press=tap)
      ShadowBad(press=tap)
component ButtonBase(label: string, fill: string, press: action()):
  slot
  view:
    button appearance="none" aria-label=label press=press background-color=fill:
      children
component ShadowBad(press: action()):
  derive fill = "#2563eb"
  view:
    row:
      ButtonBase(label="X", fill=(match some("not-a-color-xyz") { case some(fill) => fill, case none => "#ffffff" }), press=press):
        text "X"
"##,
        r##"component App:
  state hits = 0
  action tap:
    hits = hits + 1
  view:
    column:
      BadDefaultBtn(label="A", fill="#2563eb", press=tap):
        text "A"
      BadDefaultBtn(label="B", fill="#eeeeee", press=tap):
        text "B"
      OmitDefault(press=tap)
      OmitDefault(press=tap)
component BadDefaultBtn(label: string, fill: string = "not-a-color-xyz", press: action()):
  slot
  view:
    button appearance="none" aria-label=label press=press background-color=fill:
      children
component OmitDefault(press: action()):
  derive fill = "#2563eb"
  view:
    row:
      BadDefaultBtn(label="X", press=press):
        text "X"
"##,
    ] {
        let file = designed(invalid_src, None);
        let checked = contract_types::check(&file, crate::is_module_tag).unwrap();
        let analysis = contract_analyze::check(&checked).unwrap();
        let framed = crate::lower_all_with_options(
            &checked, &analysis, None, false, crate::Profile::default(), None,
            crate::ComponentTier::Frames, crate::LowerOptions::default(), None,
        );
        let inline = crate::lower_all_with_options(
            &checked, &analysis, None, false, crate::Profile::default(), None,
            crate::ComponentTier::Inline, crate::LowerOptions::default(), None,
        );
        match (&framed, &inline) {
            (Err(fe), Err(ie)) => assert_eq!(fe[0].id, ie[0].id, "framed and inline must refuse with identical error id"),
            (Ok((fp, _)), Ok(_)) => {
                let fdefs: Vec<&str> = fp.component_defs.iter().map(|d| fp.str(d.name)).collect();
                assert!(!fdefs.contains(&"ShadowBad") && !fdefs.contains(&"OmitDefault"), "invalid shadowed/default caller must stay inline: {fdefs:?}");
            }
            _ => panic!("framed ({:?}) vs inline ({:?}) verdict mismatch", framed.err(), inline.err()),
        }
    }
    // Direct unit check for `Expr::Let` shadowing a caller `derive` in `use_dimension_proved`.
    let let_file = designed(src, None);
    let caller = let_file.components.iter().find(|c| c.name == "ChipCore").unwrap();
    let fns: std::collections::BTreeMap<_, _> = let_file.fns.iter().map(|d| (d.name.as_str(), d)).collect();
    let dims = std::collections::BTreeMap::from([(
        "ButtonBase".to_owned(),
        std::collections::BTreeSet::from(["fill".to_owned()]),
    )]);
    let shadowed_let_arg = [contract_syntax::Attr {
        name: "fill".into(),
        value: contract_syntax::Expr::Let {
            name: "fill".into(),
            value: Box::new(contract_syntax::Expr::Str("not-a-color".into(), Default::default())),
            body: Box::new(contract_syntax::Expr::Ident("fill".into(), Default::default())),
            span: Default::default(),
        },
        span: Default::default(),
        written: false,
    }];
    assert!(!crate::components_svg_tint::use_dimension_proved(
        &let_file, "ButtonBase", &shadowed_let_arg, &dims, caller, &[], &fns,
    ), "Expr::Let local binding must shadow caller derive");
}
