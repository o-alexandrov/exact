//! The dialog transaction ships its popover stack only where a popover can be open when the
//! dialog opens (`popovers`): a node with a `popover`, or a fragment in a host's document.
use super::*;

/// Every spelling of the popover stack, as the helper and the turn hooks print it, with the fact
/// that admits it.
const GATED: (&str, [&str; 9]) = (
    "popovers",
    [
        "const pStack=new Map();",
        "addEventListener('beforetoggle',",
        "function prepareDialogs(o,p){",
        "document.querySelectorAll('[popover]:popover-open')",
        "function restoreDialogs(f,p){",
        "q.showPopover(",
        "_po=[]",
        "prepareDialogs(_d,_po)",
        "restoreDialogs(_df,_po)",
    ],
);

/// The spellings a script gets wrong against its fact: shipped while the fact is false, or
/// missing while it is true.
fn misplaced(script: &str, admitted: bool) -> Vec<&'static str> {
    GATED
        .1
        .into_iter()
        .filter(|spelling| script.contains(spelling) != admitted)
        .collect()
}

/// A dialog a refused turn can open, beside `view`.
fn source(view: &str) -> String {
    format!(
        "component App\n  state count = 0\n  action reveal\n    count = count + 1\n    showModal(\"confirm\")\n  view\n    column\n      button press=reveal testId=\"reveal\"\n        text \"Reveal\"\n      dialog id=\"confirm\" max-width=\"none\" max-height=\"none\"\n        text \"Confirm\"\n{view}"
    )
}

fn published(source: &str, development: bool, fragment: Option<&str>) -> String {
    let dir = tempfile::tempdir().unwrap();
    let manifest = serde_json::json!({
        "name": "Dialog popovers",
        "app": {"id": "dev.exact.fixture.dialog-popovers", "name": "Dialog popovers"},
    });
    std::fs::write(dir.path().join("app.json"), manifest.to_string()).unwrap();
    std::fs::write(dir.path().join("app.contract"), source).unwrap();
    let result = crate::build(&crate::Build {
        app: dir.path().into(),
        out: dir.path().join("site"),
        development,
        fragment: fragment.map(Into::into),
    });
    assert_eq!(result.exit_code, 0, "{:?}", result.findings);
    std::fs::read_to_string(dir.path().join("site/index.html")).unwrap()
}

#[test]
fn dialog_can_clear_both_browser_size_limits() {
    let page = published(&source(""), false, None);
    assert!(page.contains("max-width:none;"));
    assert!(page.contains("max-height:none;"));
}

/// A dialog page with no popover ships none of the stack, nor does one whose menu is not a
/// popover; a `popover` on any node, or a fragment build, ships all of it, in release and
/// development.
#[test]
fn seeded_popover_stack_ships_only_with_a_popover_source() {
    let bare = source("");
    let pages = [
        (bare.clone(), None, false),
        // A menu is in the top layer only as a popover.
        (
            source("      column role=\"menu\"\n        text \"Menu\"\n"),
            None,
            false,
        ),
        (
            source("      column popover=\"auto\" role=\"menu\"\n        text \"Menu\"\n"),
            None,
            true,
        ),
        (bare, Some("embed"), true),
    ];
    for (source, fragment, admitted) in &pages {
        let compiled = contract::compile(source).unwrap();
        let plan = Plan::new(&compiled);
        assert!(transactional(&plan), "{source}");
        assert_eq!(popovers(&plan, fragment.is_some()), *admitted, "{source}");
        for development in [false, true] {
            let html = published(source, development, *fragment);
            assert_eq!(
                misplaced(&html, *admitted),
                Vec::<&str>::new(),
                "{} {source} {fragment:?} development={development}",
                GATED.0
            );
        }
    }
}

/// The same check refuses the stack forced onto a page without a popover, and the stack
/// dropped from a page with one, through the hooks and helper a page's script is written from.
#[test]
fn seeded_popover_stack_refuses_a_forced_fact() {
    let script = |source: &str, popovers: bool| {
        let compiled = contract::compile(source).unwrap();
        let plan = Plan::new(&compiled);
        let template = turn_template(&plan, include_str!("mutation.js"), popovers).unwrap();
        wire(&plan, template, false, popovers, false).unwrap()
    };
    let bare = source("");
    let menu = source("      column popover=\"auto\" role=\"menu\"\n        text \"Menu\"\n");
    assert_eq!(misplaced(&script(&bare, false), false), Vec::<&str>::new());
    assert_eq!(misplaced(&script(&menu, true), true), Vec::<&str>::new());
    // Seed: the stack emitted on a popover-free page.
    assert_eq!(misplaced(&script(&bare, true), false), GATED.1);
    // Seed: the stack dropped from a page with a popover.
    assert_eq!(misplaced(&script(&menu, false), true), GATED.1);
}

/// A component that receives its dialog's id as a prop closes the dialog with the folded constant,
/// as it opens it.
#[test]
fn a_prop_dialog_id_folds_for_close_as_for_show_modal() {
    let page = published(
        "component App\n  view\n    Confirm(id=\"confirm\")\ncomponent Confirm\n  props\n    id: string\n  action open\n    showModal(id)\n  action dismiss\n    close(id)\n  view\n    column\n      button press=open\n        text \"Open\"\n      dialog id=id\n        button press=dismiss\n          text \"Close\"\n",
        false,
        None,
    );
    assert!(page.contains("[openBrowserDialog,\"confirm\"]"));
    assert!(page.contains("[closeBrowserDialog,\"confirm\"]"));
}

#[test]
fn static_web_lowering_regressions() {
    // 1. Wrapper dialog component with mutually exclusive platform arms + prop-forwarded close(id)
    //    and caller showModal(id) targeting a dialog inside child wrappers.
    let dialog_src = r#"component App:
  state web = true
  action open:
    showModal("confirm")
  view:
    column:
      button press=open:
        text "Open"
      DialogWrap(id="confirm", web=web)

component DialogWrap:
  props:
    id: string
    web: bool
  view:
    DialogInner(id=id, web=web)

component DialogInner:
  props:
    id: string
    web: bool
  action dismiss:
    close(id)
  view:
    if !web:
      dialog id=id
        text "Native"
    else:
      dialog id=id
        -exact-exit-animation="none"
        timeline-scope="--dialog-sheet"
        button press=dismiss
          text "Close"
"#;
    let html = published(dialog_src, false, None);
    assert!(html.contains("openBrowserDialog"), "{html}");
    assert!(html.contains("closeBrowserDialog"), "{html}");
    assert!(html.contains("timeline-scope:--dialog-sheet"), "{html}");

    // 2. Runtime numeric templates: calc(), repeat(#, ...), transform-origin, aspect-ratio,
    //    transition with dynamic ms delay, transition property "translate", string_choices on
    //    template literals, and SVG geometry lengths + layout-transition no-op.
    let styles_src = r#"component App:
  state d = 4
  state n = 3
  state x = 10
  state y = 20
  state w = 16
  state h = 9
  state wait = 225
  state held = false
  state active = false
  action toggle:
    held = !held
    active = !active
  view:
    column
      width=`calc(100% - ${2 * d}px)`
      grid-template-columns=`repeat(${n}, minmax(0, 1fr))`
      transform-origin=`${x}px ${y}px`
      aspect-ratio=(w > 0 && h > 0 ? `${w} / ${h}` : "auto")
      transition=(held ? "none" : `opacity 375ms linear ${wait}ms`)
      -exact-layout-transition="250ms ease"
      view
        translate=(active ? "0px -8px" : "0px 0px")
        transition=`translate 200ms ease, color ${active ? "100ms" : "200ms"} ease`
        text "Label"
      svg width=20 height=20
        rect x=d y=d width=10 height=10 rx=d ry=d
      button press=toggle
        text "Toggle"
"#;
    let html2 = published(styles_src, false, None);
    assert!(html2.contains("calc(100% - "), "{html2}");
    assert!(html2.contains("repeat("), "{html2}");
    assert!(html2.contains("transform-origin:"), "{html2}");
    assert!(html2.contains("aspect-ratio:"), "{html2}");
    assert!(html2.contains("transition:"), "{html2}");

    // 3. filter transition, rotate deg, line-height px, sibling dialog wrapper + child button
    //    trigger, dead-branch elimination on enum string choices, and empty-list record fields.
    let extra_src = r##"type Mark = { d: string, fill: string, rule: string }
fn chipFill(c: string) -> string = c == "default" ? "#ffffff" : "#eeeeee"
fn tone(c: string) -> string = c == "primary" ? "primary" : "default"
component App:
  state angle = 45
  state line = 24
  state c = "primary"
  view:
    Page(angle=angle, line=line, c=c)

component Page:
  props:
    angle: number
    line: number
    c: string
  action open:
    showModal("msg")
  view:
    column:
      view transition="filter 200ms ease" rotate=`${angle}deg`:
        text "Spin" line-height=`${line}px`
      ChipWrap(color=some(tone(c)), mark=[])
      BtnWrap(press=open)
      MsgWrap(id="msg")

component ChipWrap:
  props:
    color: string? = none
    mark: Mark[] = []
  derive c = match color { case some(x) => x, case none => "default" }
  derive fill = chipFill(c)
  view:
    view background-color=fill:
      if mark.length > 0:
        svg width=18 height=18:
          for m, i in mark key=i:
            path d=m.d fill=m.fill fill-rule=m.rule

component BtnWrap:
  props:
    press: action
  view:
    button press=press:
      text "Open"

component MsgWrap:
  props:
    id: string
  action dismiss:
    close(id)
  view:
    DialogWrap(id=id, web=true)
    BtnWrap(press=dismiss)

component DialogWrap:
  props:
    id: string
    web: bool
  view:
    if !web:
      dialog id=id:
        text "Native"
    else:
      dialog id=id:
        text "Web"
"##;
    let html3 = published(extra_src, false, None);
    assert!(html3.contains("filter 0.2s ease"), "{html3}");
    assert!(html3.contains("rotate:"), "{html3}");
    assert!(html3.contains("line-height:"), "{html3}");
    assert!(html3.contains("openBrowserDialog"), "{html3}");
    assert!(html3.contains("closeBrowserDialog"), "{html3}");

    // 4. font-variation-settings, scroll-timeline-name, exit-animation with motion enabled,
    //    head image/canonical/robots, native host-shell props, retainFocus on div, and
    //    formatNumber in a state initializer.
    let misc_src = r#"keyframes fadeOut:
  from opacity=1
  to opacity=0
fn dollars(cents: number) -> string = cents == 0 ? "" : formatNumber(cents / 100, "currency", "USD").replaceAll("$", "")
component App:
  state bid = dollars(1250)
  state open = false
  action toggle:
    open = !open
  view:
    scroll document height="100vh" scroll-restoration="auto" scroll-timeline="--page y":
      head title="Test" description="Desc" image="https://example.com/og.png" canonical="https://example.com/" robots="index, follow"
      text "Axis" font-variation-settings="\"wght\" 600"
      view glassGroup="auto" navigationSource="root" navigationTabAccessory=true:
        view retainFocus=true:
          text bid
        if open:
          view -exact-exit-animation="fadeOut 150ms ease" translate=(open ? "0px 0px" : "0px 8px"):
            text "Panel"
      button press=toggle:
        text "Toggle"
"#;
    let html4 = published(misc_src, false, None);
    assert!(html4.contains("font-variation-settings:"), "{html4}");
    assert!(html4.contains("scroll-timeline-name:--page"), "{html4}");
    assert!(html4.contains(r#"property="og:image" content="https://example.com/og.png""#), "{html4}");
    assert!(html4.contains("data-exact-retain-focus"), "{html4}");

    // 5. Stdlib::T with localized strings tables and #locale read in a state initializer.
    let dir = tempfile::tempdir().unwrap();
    let manifest = serde_json::json!({
        "name": "Strings test",
        "app": {"id": "dev.exact.fixture.strings-test", "name": "Strings test"},
        "strings": {"base": "en"},
    });
    std::fs::create_dir_all(dir.path().join("strings")).unwrap();
    std::fs::write(
        dir.path().join("strings/en.json"),
        r#"{"hello": "Hello {name}!", "greeting": "Welcome"}"#,
    )
    .unwrap();
    std::fs::write(dir.path().join("app.json"), manifest.to_string()).unwrap();
    std::fs::write(
        dir.path().join("app.contract"),
        r#"component App:
  state who = "World"
  state initial = t("greeting")
  state shown = false
  action swap:
    who = "Exact"
    shown = true
    showModal("info")
  view:
    column:
      text initial
      text t("hello", name=who)
      button press=swap:
        text "Swap"
      dialog id="info":
        text t("hello", name=who)
"#,
    )
    .unwrap();
    let res = crate::build(&crate::Build {
        app: dir.path().into(),
        out: dir.path().join("site"),
        development: false,
        fragment: None,
    });
    assert_eq!(res.exit_code, 0, "{:?}", res.findings);
    let html5 = std::fs::read_to_string(dir.path().join("site/index.html")).unwrap();
    assert!(html5.contains(r#""greeting":"Welcome""#), "{html5}");
    assert!(html5.contains(r#""hello":"Hello {name}!""#), "{html5}");
    assert!(html5.contains(r#"$t(s3,"greeting",[])"#), "{html5}");
    assert!(html5.contains(r#"$t(s3,"hello",["name",s0])"#), "{html5}");
    assert!(html5.contains(r#"/\{([\s\S]*?)\}/g"#), "{html5}");
}
