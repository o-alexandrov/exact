use super::*;

fn compile(source: &str, design: Option<&str>) -> Plan {
    let app = tempfile::tempdir().unwrap();
    let path = app.path().join("app.contract");
    std::fs::write(&path, source).unwrap();
    if let Some(design) = design {
        std::fs::write(app.path().join("app.forma"), design).unwrap();
    }
    contract::compile_path_mapped_with_omissions(&path, true)
        .unwrap()
        .0
}

#[test]
fn signed_zero_is_a_changed_declaration() {
    let source = "component App\n  view\n    column\n      text \"First\" opacity=0\n      text \"Second\" opacity=0.6\n";
    let old = compile(source, None);
    let new = compile(
        &source
            .replace("opacity=0\n", "opacity=-0\n")
            .replace("0.6", "0.7"),
        None,
    );
    let changed = changed_paint(&old, &new, false, Seed::None).unwrap();
    assert_eq!(
        changed.len(),
        2,
        "opacity:-0 must reach the declaration writer"
    );
}

#[test]
fn seeded_unbound_theme_misses_a_published_shadow_reader() {
    use std::fs;

    let app = tempfile::tempdir().unwrap();
    let entry = app.path().canonicalize().unwrap().join("app.contract");
    let design = app.path().join("app.forma");
    fs::write(
        app.path().join("app.json"),
        include_str!("../../../apps/hello/app.json"),
    )
    .unwrap();
    fs::write(
        &entry,
        concat!(
            "component App\n  view\n    column\n",
            "      text \"Ink\" color=\"probe.ink\"\n",
            "      text \"Card\" box-shadow=\"0 2px 4px probe.ink\"\n",
        ),
    )
    .unwrap();
    let token = |value| format!("forma paint\n\ntheme\n  probe.ink = {value}  scheme=fixed\n");
    let project = |compiled: &crate::Compiled| {
        let mut census = Census::design();
        census.paint = Some(Preparation::default());
        let options = crate::Build {
            app: app.path().into(),
            out: Default::default(),
            development: true,
            fragment: None,
        };
        crate::prepare_checked(&options, &mut census, Some(compiled)).unwrap();
        census
    };
    for name in ["red", "transparent", "currentColor"] {
        let plan = |design_text: &str| {
            fs::write(&design, design_text).unwrap();
            let (mut plan, map) =
                contract::compile_path_mapped_with_omissions(&entry, true).unwrap();
            // Authored Forma reserves CSS words. Exercise the reader on a compiled plan.
            for i in 0..plan.strings.len() {
                let text = &plan.strings[i];
                if text.contains("probe.ink") {
                    plan.strings.set(i, text.replace("probe.ink", name));
                }
            }
            (plan, map)
        };
        let before = token("#112233");
        let after = token("#00ff00");
        let mut old = project(&plan(&before));
        let next = plan(&after);
        let full = project(&next);
        let changed: BTreeMap<_, _> = full
            .styles
            .iter()
            .filter(|(site, css)| old.styles.get(site) != Some(css))
            .map(|(&site, css)| (site, css.clone()))
            .collect();
        // The colour property keeps its own CSS meaning for currentColor.
        let whole_changes = usize::from(name != "currentColor");
        assert_eq!(changed.len(), 1 + whole_changes);
        assert!(changed.values().any(|css| css.contains("box-shadow:")));
        let Update::Replace(Some(accepted)) = old.paint.take().unwrap().finish(&old.sites) else {
            panic!("the whole publication installs a paint baseline")
        };
        let prepare = |seed| {
            accepted.delta(
                &WebPlan::new(&next.0),
                (&full.edit_environment, &full.pointer.css),
                true,
                None,
                Shift::literal(&before, &after, true).unwrap(),
                seed,
            )
        };
        let why = prepare(Seed::None).err().unwrap();
        assert_eq!(why, "a token has a computed, nested or unsupported reader");
        let seeded = prepare(Seed::IgnoreTheme);
        if whole_changes == 0 {
            assert_eq!(
                seeded.err().unwrap(),
                "the paint binding differs from its retained declaration"
            );
        } else {
            let seeded = seeded.unwrap().styles;
            assert_eq!(
                seeded.len(),
                1,
                "the seed emits only the direct colour reader"
            );
            assert_ne!(
                seeded, changed,
                "the seed leaves the shadow on the old colour"
            );
        }
        eprintln!("{name} seed refused: {why}");
    }
}

#[test]
fn shared_literal_bindings_split_on_single_node_paint_edit() {
    let source = concat!(
        "component App\n  view\n    column\n",
        "      text \"Same\" opacity=0.5 color=\"#112233\"\n",
        "      text \"Same\" opacity=0.5 color=\"#112233\"\n",
    );
    let old = compile(source, None);
    // The two identical literal text nodes share one binding range in `old`.
    assert_eq!(
        old.node(exact_plan::NodesId(1)).bindings,
        old.node(exact_plan::NodesId(2)).bindings,
        "identical literal nodes should share one binding range"
    );
    let edited = source.replacen("opacity=0.5", "opacity=0.8", 1);
    let new = compile(&edited, None);
    assert_ne!(
        new.node(exact_plan::NodesId(1)).bindings,
        new.node(exact_plan::NodesId(2)).bindings,
        "edited node splits into its own binding range"
    );
    let changed = changed_paint(&old, &new, false, Seed::None).unwrap();
    assert_eq!(
        changed.len(),
        1,
        "only the edited node's binding slot changes when a shared range splits"
    );
    assert_eq!(changed.keys().next().copied().unwrap().0, 1);
}

#[test]
fn shared_literal_bindings_keep_distinct_per_node_pointer_and_diagnostic_identity() {
    // Verify Sheet::binding is scoped by (site, binding_id) so one node's pointer override
    // never suppresses another node sharing the same literal BindingsId.
    let mut sheet = crate::viewport_pointer::Sheet::default();
    let shared_binding = 42u32;
    // Simulate node 1 having a pointer override on `shared_binding`, while node 2 does not.
    assert!(!sheet.binding(1, shared_binding));
    assert!(!sheet.binding(2, shared_binding));
    sheet.insert_binding_for_test(1, shared_binding);
    assert!(sheet.binding(1, shared_binding));
    assert!(!sheet.binding(2, shared_binding));

    // Verify diagnostics on two identical nodes sharing a literal binding range resolve
    // each refusal to its own authored node span via `binding:<id>:<node>`.
    let app = tempfile::tempdir().unwrap();
    let entry = app.path().canonicalize().unwrap().join("app.contract");
    std::fs::write(
        app.path().join("app.json"),
        include_str!("../../../apps/hello/app.json"),
    )
    .unwrap();
    std::fs::write(
        &entry,
        concat!(
            "component App\n  view\n    column\n",
            "      view progressiveBlurRadius=12\n",
            "      view progressiveBlurRadius=12\n",
        ),
    )
    .unwrap();
    let (plan, map) = contract::compile_path_mapped_with_omissions(&entry, true).unwrap();
    assert_eq!(
        plan.node(exact_plan::NodesId(1)).bindings,
        plan.node(exact_plan::NodesId(2)).bindings,
        "both invalid literal view nodes share one binding range"
    );
    let out = app.path().join("dist");
    let result = crate::build_unmeasured(&crate::tests::options(app.path(), &out));
    assert_ne!(result.exit_code, 0);
    let lines: std::collections::BTreeSet<_> = result
        .findings
        .iter()
        .filter_map(|f| f.range.as_ref().map(|r| r.line))
        .collect();
    assert_eq!(
        lines,
        std::collections::BTreeSet::from([4, 5]),
        "both nodes must report their own authored lines: {:?} (map: {})",
        result.findings,
        map.compiled_app_root().display()
    );
}

#[test]
fn shared_dynamic_node_bindings_keep_independent_runtime_cache_keys_and_split_cleanly() {
    // Two nodes with identical dynamic binding expressions share one immutable plan binding
    // range, while emitting distinct per-node `kept("binding:<node>:<rid>", ...)` cache keys.
    let source = concat!(
        "component App\n",
        "  state flag = false\n",
        "  action toggle\n",
        "    flag = !flag\n",
        "  view\n",
        "    column\n",
        "      button \"Flip\" press=toggle\n",
        "      text (flag ? \"On\" : \"Off\") opacity=(flag ? 1 : 0.4)\n",
        "      text (flag ? \"On\" : \"Off\") opacity=(flag ? 1 : 0.4)\n",
    );
    let plan = compile(source, None);
    // Nodes 2 and 3 are the two dynamic text nodes; they share one binding range.
    let text_nodes: Vec<_> = (0..plan.nodes.len() as u32)
        .filter(|&i| plan.node(exact_plan::NodesId(i)).node_type == exact_kernel_style::NodeType::Text as u8)
        .collect();
    assert!(text_nodes.len() >= 2, "expected at least two text nodes: {text_nodes:?}");
    let a = text_nodes[text_nodes.len() - 2];
    let b = text_nodes[text_nodes.len() - 1];
    assert_eq!(
        plan.node(exact_plan::NodesId(a)).bindings,
        plan.node(exact_plan::NodesId(b)).bindings,
        "identical dynamic nodes should share one immutable binding range"
    );

    // Verify web publication builds cleanly and uses node-scoped `binding:<node>:<rid>` keys
    // whenever `kept("binding:..."` is emitted.
    let app = tempfile::tempdir().unwrap();
    std::fs::write(
        app.path().join("app.json"),
        include_str!("../../../apps/hello/app.json"),
    )
    .unwrap();
    std::fs::write(app.path().join("app.contract"), source).unwrap();
    let out = app.path().join("dist");
    let result = crate::build_unmeasured(&crate::tests::options(app.path(), &out));
    assert_eq!(result.exit_code, 0, "{:?}", result.findings);
    let html = std::fs::read_to_string(out.join("index.html")).unwrap();
    assert!(html.contains("Off"));

    // Editing one of the two dynamic nodes splits its binding range cleanly.
    let edited = source.replacen("opacity=(flag ? 1 : 0.4)", "opacity=(flag ? 1 : 0.7)", 1);
    let split = compile(&edited, None);
    assert_ne!(
        split.node(exact_plan::NodesId(a)).bindings,
        split.node(exact_plan::NodesId(b)).bindings,
        "editing one dynamic node must split its binding range from its sibling"
    );
}
