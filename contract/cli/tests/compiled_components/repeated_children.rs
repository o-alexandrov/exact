//! Pages whose component draws its `children` twice.

use super::{boot, compare, exact_runner, snap_tree, Outcome};

/// `Frame` draws its fill twice, and `Save` needs a copy of its action for each place. The
/// fill beside it keeps the style, the bounds and the label of each place, as it does
/// inline, and a page the expansion refuses is refused.
#[test]
fn a_fill_drawn_twice_keeps_what_each_place_gives_it() {
    let twice = "children\n      children";
    let styled = "with style(color=\"#112233\"):\n        children\n      children";
    let merged = "row a11y-merge=true:\n        children\n      children";
    for (places, fill, refusal) in [
        (styled, "Tag(name=\"x\")", None),
        (styled, "text \"x\"", None),
        (merged, "Save(done=add)", None),
        (twice, "Box():\n          Scrolls(done=add)", None),
        (
            twice,
            "scroll:\n          text \"long\"",
            Some("lower-scroll-unbounded"),
        ),
    ] {
        let src = format!(
            r#"component App:
  state count = 0
  action add:
    count = count + 1
  view:
    row height=90:
      Frame():
        Save(done=add)
      Frame():
        {fill}
      Frame():
        text "plain"

component Frame:
  slot
  state taps = 0
  action tap:
    taps = taps + 1
  view:
    column:
      button `${{taps}}` press=tap
      {places}

component Save(done: action):
  action send:
    done()
  view:
    row role="group" aria-label="save":
      button "Save" press=send

component Tag(name: string):
  view:
    row:
      text name

component Box:
  slot
  view:
    column height=90:
      children

component Scrolls(done: action):
  action send:
    done()
  view:
    scroll role="group" aria-label="s":
      button "Save" press=send
"#
        );
        let [shared, inline] =
            [contract::compile(&src), contract::compile_inline(&src)].map(|plan| {
                plan.map(|plan| snap_tree(&boot(plan.redecode().unwrap()).unwrap()))
                    .map_err(|e| e.id)
            });
        assert_eq!(shared, inline, "{fill} in {places}");
        assert_eq!(shared.err().as_deref(), refusal, "{fill} in {places}");
    }
}

/// A component that draws its `children` twice can frame when its fills are shareable (each
/// outlet dispatches its own fill actions to the right owner independently), and when a fill
/// is genuinely non-shareable (lifting an action into the caller) `Frame` falls back to inline
/// (`apart`) while leaving unrelated components (`Card`) shared.
#[test]
fn a_fill_drawn_twice_leaves_the_other_components_shared() {
    let arms = "if wide:\n        row:\n          children\n      else:\n        children";
    for places in [arms, "children\n      children"] {
        // 1. Shareable fill (`Save` framed): `Frame` and `Save` frame cleanly, and pressing
        //    either outlet copy dispatches to the right owner (`App.count` and `Card.open`)
        //    with exact parity against inline expansion.
        let src = format!(
            r#"component App:
  state count = 0
  action add:
    count = count + 1
  view:
    column:
      text `${{count}}` testId="count"
      Frame():
        Save(done=add)
        Card(name="in a frame")
      Panel():
        Save(done=add)
      Frame():
        text "plain"
{}
component Frame:
  slot
  state wide = false
  action turn:
    wide = !wide
  view:
    column:
      button "turn" press=turn testId="turn"
      {places}

component Panel:
  slot
  view:
    column:
      Frame():
        children

component Save(done: action):
  action send:
    done()
  view:
    row role="group" aria-label="save":
      button "Save" press=send testId="save"

component Card(name: string):
  state open = false
  action flip:
    open = !open
  view:
    column:
      button name press=flip testId="card"
      text (open ? "Open" : "Closed")
"#,
            "      Card(name=\"beside\")\n".repeat(20),
        );
        let shared = contract::compile(&src).unwrap();
        let bodies = shared.component_defs.iter().map(|def| shared.str(def.name));
        assert_eq!(bodies.collect::<Vec<_>>(), ["Card", "Frame", "Save"], "{places}");
        let inline = contract::compile_inline(&src).unwrap();
        // Verify actions from both copies of the repeated fill dispatch to their own owners.
        let mut s_run = boot(shared.redecode().unwrap()).unwrap();
        let mut i_run = boot(inline.redecode().unwrap()).unwrap();
        let collect_test_ids = |r: &exact_runner::Runner<super::StubData>, tid: &str| {
            fn walk(
                r: &exact_runner::Runner<super::StubData>,
                v: exact_runner::ViewId,
                tid: &str,
                out: &mut Vec<exact_runner::ViewId>,
            ) {
                let Some(node) = r.kernel().node(v) else {
                    return;
                };
                if matches!(
                    node.props.get(exact_kernel_style::PropId::TestId),
                    Some(exact_kernel_style::PropValue::Str(s)) if s.as_str() == tid
                ) {
                    out.push(v);
                }
                for child in node.children() {
                    walk(r, child, tid, out);
                }
            }
            let mut out = Vec::new();
            for root in r.roots() {
                walk(r, root, tid, &mut out);
            }
            out
        };
        let press_all = |r: &mut exact_runner::Runner<super::StubData>, tid: &str| {
            let count = collect_test_ids(r, tid).len();
            for i in 0..count {
                let id = collect_test_ids(r, tid)[i];
                r.dispatch(id, exact_runner::Event::Press)
                    .unwrap_or_else(|e| panic!("{places}: dispatch({tid}[{i}], {id:?}) failed: {e}"));
            }
            count
        };
        let s_saves = press_all(&mut s_run, "save");
        let i_saves = press_all(&mut i_run, "save");
        assert_eq!(s_saves, i_saves, "{places}: save button count");
        assert!(s_saves >= 2, "{places}: expected >= 2 save buttons, got {s_saves}");
        // Press only the first repeated Card copy inside Frame so independent per-copy state
        // ownership (`Card.open` flips on the pressed copy only) is verified against inline.
        let s_cards = collect_test_ids(&s_run, "card");
        let i_cards = collect_test_ids(&i_run, "card");
        assert_eq!(s_cards.len(), i_cards.len(), "{places}: card count");
        s_run.dispatch(s_cards[0], exact_runner::Event::Press).unwrap();
        i_run.dispatch(i_cards[0], exact_runner::Event::Press).unwrap();
        if places == arms {
            // Toggle `wide` so the second arm draws the fill and press again.
            let _ = press_all(&mut s_run, "turn");
            let _ = press_all(&mut i_run, "turn");
            assert_eq!(press_all(&mut s_run, "save"), press_all(&mut i_run, "save"));
        }
        assert_eq!(snap_tree(&s_run), snap_tree(&i_run), "{places}: runtime dispatch parity");
        let both = (Outcome::Accepted(shared), Outcome::Accepted(inline));
        compare(places, both, &[]).unwrap();

        // 2. Genuinely non-shareable fill (`UnsharedSave` uses `provide` + local action
        //    so it lifts its action into the caller): `Frame` cannot hold lifted fill actions
        //    once across two outlets, so `Frame` stays inline (`apart`) while unrelated `Card`
        //    stays shared.
        let unshared_src = format!(
            r#"component App:
  state count = 0
  action add:
    count = count + 1
  view:
    column:
      text `${{count}}`
      Frame():
        UnsharedSave(done=add)
        Card(name="in a frame")
      Panel():
        UnsharedSave(done=add)
      Frame():
        text "plain"
{}
component Frame:
  slot
  state wide = false
  action turn:
    wide = !wide
  view:
    column:
      button "turn" press=turn
      {places}

component Panel:
  slot
  view:
    column:
      Frame():
        children

component UnsharedSave(done: action):
  state hits = 0
  provide:
    savedHits = hits
  action send:
    hits = hits + 1
    done()
  view:
    row role="group" aria-label="save":
      button `Save ${{hits}}` press=send

component Card(name: string):
  state open = false
  action flip:
    open = !open
  view:
    column:
      button name press=flip
      text (open ? "Open" : "Closed")
"#,
            "      Card(name=\"beside\")\n".repeat(20),
        );
        let u_shared = contract::compile(&unshared_src).unwrap();
        let u_bodies = u_shared.component_defs.iter().map(|def| u_shared.str(def.name));
        assert_eq!(u_bodies.collect::<Vec<_>>(), ["Card"], "unshared fill in {places}");
        let u_inline = contract::compile_inline(&unshared_src).unwrap();
        let u_both = (Outcome::Accepted(u_shared), Outcome::Accepted(u_inline));
        compare(places, u_both, &[]).unwrap();
    }
}

/// Beside such a fill a component is shared under the same rules as on any other page: the
/// name that a caller leaves empty is refused, and a title used once still labels its input.
#[test]
fn a_page_with_a_fill_drawn_twice_is_admitted_like_any_other() {
    for (calls, refusal) in [
        ("Named(name=\"\")", Some("lower-control-unnamed")),
        (
            "Title()\n      input bind=mail aria-labelledby=\"mail\"",
            None,
        ),
    ] {
        let src = format!(
            r#"component App:
  state count = 0
  state mail = ""
  action add:
    count = count + 1
  view:
    column:
      Twice():
        Save(done=add)
      Twice():
        text "plain"
      Named(name="a")
      Named(name="b")
      {calls}

component Twice:
  slot
  state taps = 0
  action tap:
    taps = taps + 1
  view:
    column:
      button `${{taps}}` press=tap
      children
      children

component Save(done: action):
  action send:
    done()
  view:
    row role="group" aria-label="save":
      button "Save" press=send

component Named(name: string):
  view:
    button name appearance="none"

component Title:
  view:
    text "Email" id="mail"
"#
        );
        let [shared, inline] =
            [contract::compile(&src), contract::compile_inline(&src)].map(|plan| {
                plan.map(|plan| snap_tree(&boot(plan.redecode().unwrap()).unwrap()))
                    .map_err(|e| e.id)
            });
        assert_eq!(shared, inline, "{calls}");
        assert_eq!(shared.err().as_deref(), refusal, "{calls}");
    }
}

/// A merged label includes the text of `children`, which only the caller has.
pub const MERGED: &str = r#"component App:
  state n = 0
  action go:
    n = n + 1
  view:
    column:
      Merged(go=go, id="a"):
        text "A"
      Merged(go=go, id="b"):
        text `${n}`
component Merged(go: action, id: string):
  slot
  view:
    button appearance="none" a11y-merge=true press=go testId=id:
      text "Item"
      children
test "names":
  expect name "a" == "Item, A"
  expect name "b" == "Item, 0"
  tap "a"
  expect name "b" == "Item, 1"
"#;

/// A shared component bounds a `scroll` among its `children` as the same boxes do in place.
#[test]
fn a_scroll_among_children_is_bounded_by_the_boxes_of_the_component() {
    let unbounded = Some("lower-scroll-unbounded");
    let inner = "\ncomponent Inner:\n  slot\n  view:\n    column min-height=0:\n      children\n";
    for (panel, refusal) in [
        ("column height=300:\n      children", None),
        ("column class=Tall:\n      children", None),
        ("column height=300:\n      Inner():\n        children", None),
        // A row bounds one place, and a column with a height the other.
        (
            "column height=300:\n      row:\n        children\n      children",
            None,
        ),
        ("column:\n      children", unbounded),
        ("column:\n      Inner():\n        children", unbounded),
        (
            "column height=300:\n      column flex-shrink=0:\n        children\n      children",
            unbounded,
        ),
        // The caller bounds a column that can shrink.
        ("column min-height=0:\n      children", None),
    ] {
        let calls = "        Panel():\n          scroll:\n            text \"long\"\n".repeat(2);
        let src = format!(
            "style Tall:\n  height=300\ncomponent App:\n  view:\n    column:\n      column height=600:\n{calls}component Panel:\n  slot\n  view:\n    {panel}\n{inner}"
        );
        let shared = contract::compile(&src);
        let inline = contract::compile_inline(&src).map_err(|e| e.id);
        assert_eq!(inline.err().as_deref(), refusal, "{panel}");
        match shared {
            Ok(plan) => assert_eq!((refusal, plan.component_uses.is_empty()), (None, false)),
            Err(e) => assert_eq!(Some(e.id.as_ref()), refusal, "{panel}"),
        }
    }
}

/// A box around `children` that reads a prop bounds a `scroll` by the value at the call.
#[test]
fn a_box_that_reads_a_prop_bounds_a_scroll_by_the_value_of_the_call() {
    let unbounded = Some("lower-scroll-unbounded");
    let page = |props: &str, call: &str, panel: &str| {
        let calls = format!("      {call}:\n        scroll:\n          text \"long\"\n").repeat(2);
        format!(
            "style Tall:
  height=300
style Flat:
  min-height=0
component App:
  view:
    column height=600:
{calls}component Panel({props}):
  slot
  {panel}
component Inner(low: number):
  slot
  view:
    column min-height=low:
      children
"
        )
    };
    for (props, call, panel, refusal) in [
        (
            "low: number",
            "Panel(low=0)",
            "view:\n    column min-height=low:\n      children",
            None,
        ),
        (
            "shrink: number",
            "Panel(shrink=0)",
            "view:\n    column min-height=0 flex-shrink=shrink:\n      children",
            unbounded,
        ),
        (
            "tall: bool",
            "Panel(tall=false)",
            "view:\n    column class=(tall ? Tall : none):\n      children",
            unbounded,
        ),
        (
            "tall: bool",
            "Panel(tall=true)",
            "view:\n    column class=(tall ? Tall : none):\n      children",
            None,
        ),
        (
            "low: number",
            "Panel(low=0)",
            "derive least = low\n  view:\n    column min-height=least:\n      children",
            None,
        ),
        (
            "low: number",
            "Panel(low=0)",
            "view:\n    column min-height=0:\n      Inner(low=low):\n        children",
            None,
        ),
        (
            "style: sizing?",
            "Panel(style=[Flat])",
            "view:\n    column style=[style]:\n      children",
            None,
        ),
    ] {
        let src = page(props, call, panel);
        for plan in [contract::compile(&src), contract::compile_inline(&src)] {
            assert_eq!(plan.err().map(|e| e.id).as_deref(), refusal, "{panel}");
        }
    }
    // A call with `key=` stays shared, so the bake measures a height that the body cannot read.
    let keyed = page(
        "low: number",
        "Panel(low=0) key=\"a\"",
        "view:\n    column min-height=low:\n      children",
    );
    contract::compile(&keyed.replacen("\"a\"", "\"b\"", 1)).unwrap();
}

/// Eight uses let the checker keep a component shared. A component that draws no `children`
/// drops them there too.
#[test]
fn children_that_a_component_drops_compile_at_any_number_of_uses() {
    for uses in [3, 8, 20] {
        let calls = "      Fold():\n        Discard():\n          Ask()\n".repeat(uses);
        let src = format!(
            "component App:
  view:
    column:
{calls}component Fold:
  slot
  view:
    column:
      children
component Discard:
  slot
  view:
    text \"kept\"
component Ask:
  view:
    text \"dropped\"
"
        );
        let [shared, inline] =
            [contract::compile(&src), contract::compile_inline(&src)].map(|plan| {
                let plan = plan.unwrap_or_else(|e| panic!("{uses} uses: {e}"));
                snap_tree(&boot(plan.redecode().unwrap()).unwrap())
            });
        assert_eq!(shared, inline, "{uses} uses");
    }
}

/// A call-sized slot wrapper (like ButtonCore/CardSurface/FieldLabel) shares its frame for
/// callers whose `children` hold no `scroll`, while keeping scroll-bearing callers inline
/// so `lower-scroll-unbounded` and height propagation match inline expansion identically.
#[test]
fn sized_children_frames_scroll_free_callers_and_keeps_scroll_callers_inline() {
    let src = r#"component App:
  state clicks = 0
  action bump:
    clicks = clicks + 1
  view:
    column:
      BtnWrap(h=40, press=bump):
        text "Save"
      BtnWrap(h=48, press=bump):
        text "Cancel"
      BtnWrap(h=36, press=bump):
        text `${clicks}`

component BtnWrap(h: number, press: action):
  slot
  view:
    BtnCore(height=h, press=press):
      children

component BtnCore(height: number, press: action):
  slot
  view:
    button appearance="none" height=height min-height=height press=press:
      row:
        children
"#;
    let shared = contract::compile(src).expect("framed compile");
    let inline = contract::compile_inline(src).expect("inline compile");
    assert!(!shared.component_uses.is_empty(), "scroll-free sized-children callers should frame");
    let r_shared = boot(shared.redecode().unwrap()).unwrap();
    let r_inline = boot(inline.redecode().unwrap()).unwrap();
    assert_eq!(snap_tree(&r_shared), snap_tree(&r_inline));
    // Mixed callers: two plain callers share the frame, while a scroll caller with shrink=0
    // stays inline and is still refused with `lower-scroll-unbounded`.
    let mixed_bad = r#"component App:
  view:
    column height=600:
      BoxWrap(shrink=1):
        text "One"
      BoxWrap(shrink=1):
        text "Two"
      BoxWrap(shrink=0):
        scroll:
          text "Unbounded"

component BoxWrap(shrink: number):
  slot
  view:
    column min-height=0 flex-shrink=shrink:
      children
"#;
    assert_eq!(contract::compile(mixed_bad).unwrap_err().id, "lower-scroll-unbounded");
    assert_eq!(contract::compile_inline(mixed_bad).unwrap_err().id, "lower-scroll-unbounded");
    // Mixed valid callers: plain callers share the frame, bounded scroll caller stays inline.
    let mixed_ok = mixed_bad.replace("BoxWrap(shrink=0):", "BoxWrap(shrink=1):");
    let m_shared = contract::compile(&mixed_ok).expect("mixed ok framed");
    let m_inline = contract::compile_inline(&mixed_ok).expect("mixed ok inline");
    assert_eq!(m_shared.component_uses.len(), 2, "only the 2 scroll-free callers frame");
    assert_eq!(
        snap_tree(&boot(m_shared.redecode().unwrap()).unwrap()),
        snap_tree(&boot(m_inline.redecode().unwrap()).unwrap()),
    );
}
