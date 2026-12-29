use super::*;

#[test]
fn share_all_code_preserves_cfg_local_depths_after_short_circuit_for_visit_writes() {
    // Regression for `[web.input-invalid] visit writes need a structured expression stack`:
    // When an action executes a short-circuit `&&` (emitting `DropLocal` on each branch arm)
    // before a repeated pure RHS span containing `BindLocal` + `LoadLocal`, linear scanning
    // double-counted `DropLocal` and computed a wrong `outer_locals`, causing `code_share_arms`
    // to hoist an inner `LoadLocal` above its own `BindLocal` into a `CallFn` argument.
    let source = r#"
component App:
  state secret = ""
  state a = false
  state b = false
  state out1 = false
  state out2 = false
  state out3 = false
  state out4 = false
  action setSecret(v: string):
    secret = v
  action run1(x: string):
    if a && b:
      out1 = false
    let p = x.trim()
    let q = p + "-alpha-beta-gamma-delta"
    out1 = q == "check-alpha-beta-gamma-delta" && p != ""
  action run2(x: string):
    if a && b:
      out2 = false
    let p = x.trim()
    let q = p + "-alpha-beta-gamma-delta"
    out2 = q == "check-alpha-beta-gamma-delta" && p != ""
  action run3(x: string):
    if a && b:
      out3 = false
    let p = x.trim()
    let q = p + "-alpha-beta-gamma-delta"
    out3 = q == "check-alpha-beta-gamma-delta" && p != ""
  action run4(x: string):
    if a && b:
      out4 = false
    let p = x.trim()
    let q = p + "-alpha-beta-gamma-delta"
    out4 = q == "check-alpha-beta-gamma-delta" && p != ""
  view:
    column:
      input type="password" value=secret input=setSecret aria-label="Password"
      button "1" press=run1("check")
      button "2" press=run2("check")
      button "3" press=run3("check")
      button "4" press=run4("check")
"#;
    let raw = contract::compile(source).expect("compile with share_all_code");
    raw.validate().expect("shared plan must remain valid");
    let leaks = addresses(&raw).expect("visit_writes::addresses must accept shared action spans");
    assert!(leaks.is_empty(), "no credential leak expected");
}

#[test]
fn credential_classification_bounds_eighteen_choices() {
    let mut source = String::from("component App\n  state draft = \"\"\n");
    for index in 0..18 {
        source.push_str(&format!("  state flag{index} = false\n"));
    }
    let alternatives = (0..18)
        .map(|index| format!(r#"(flag{index} ? "a" : "b")"#))
        .collect::<Vec<_>>()
        .join(" + ");
    source.push_str(&format!(
        r#"  action edit(value: string)
    draft = value
  view
    input autocomplete=({alternatives}) input=edit aria-label="Draft"
"#
    ));
    let raw = contract::compile(&source).unwrap();
    let (site, node) = raw
        .nodes
        .iter()
        .enumerate()
        .find(|(_, node)| address_payloads::control(node))
        .unwrap();
    let start = std::time::Instant::now();
    let is_credential = field_matches::<false>(&raw, &OnceCell::new(), site, &node);
    let elapsed = start.elapsed();
    eprintln!(
        "Eighteen credential choices: {:.3} ms",
        elapsed.as_secs_f64() * 1_000.
    );
    assert!(!is_credential);
    assert!(elapsed.as_millis() < 50, "{elapsed:?} exceeds 50 ms");
}

#[test]
fn seeded_visit_graph_follows_arguments_branches_and_continuations() {
    let source = r#"
type Reply = {
  value: string,
}
source write(value: string) -> Reply:
  url "https://routes.example/write/{value}"
  method "POST"
  body json
component App:
  state draft = ""
  state viaArgument = ""
  state viaBranch = ""
  state viaReply = ""
  state viaPaste = false
  state ordinary = ""
  mutation reply as shape Reply then finish
  action edit(value: string):
    draft = value
  action record(value: string):
    viaArgument = value
    if value.length > 0 && value != "":
      viaBranch = "filled"
    ordinary = "ordinary"
  action argument:
    openURL(viaArgument)
  action inspect:
    openURL(viaBranch)
  action request:
    send reply = write(draft)
  action finish:
    viaReply = match reply { case some(answer) => answer.value, case none => "" }
  action response:
    openURL(viaReply)
  action pasted:
    viaPaste = true
  action clipboard:
    openURL(`${viaPaste}`)
  view:
    column:
      input type="password" input=edit paste=pasted aria-label="Password"
      button press=record(draft):
        text "Record"
      button press=inspect:
        text "Inspect"
      button press=request:
        text "Request"
"#;
    let read = |source: &str| {
        let plan = contract::compile(source).unwrap();
        let mut actions: Vec<_> = addresses(&plan)
            .unwrap()
            .into_iter()
            .map(|(_, sink)| match sink {
                Sink::Command { action, .. } | Sink::Mutation { action, .. } => {
                    plan.str(plan.actions[action].name).to_owned()
                }
                _ => panic!("unexpected address sink"),
            })
            .collect();
        actions.sort();
        actions
    };
    // The branch condition, the paste event and the response carry no field value.
    assert_eq!(read(source), ["argument", "request"]);
    // A `share` for a mutation has an address as the statement has.
    for share in [
        "share(url=viaArgument)",
        "send told = share(url=viaArgument)",
    ] {
        let shared = source
            .replace(
                "  mutation reply",
                "  mutation told as shape string\n  mutation reply",
            )
            .replace("openURL(viaArgument)", share);
        assert_eq!(read(&shared), ["argument", "request"], "{share}");
    }
    let ordinary = source.replace("send reply = write(draft)", "send reply = write(ordinary)");
    assert_eq!(read(&ordinary), ["argument"]);
    let carried = source
        .replace("viaBranch = \"filled\"", "viaBranch = value")
        .replace("openURL(viaReply)", "openURL(viaReply + draft)")
        .replace("openURL(`${viaPaste}`)", "openURL(draft)");
    assert_eq!(
        read(&carried),
        ["argument", "clipboard", "inspect", "request", "response"]
    );
}

#[test]
fn seeded_password_reaches_an_address_through_beforeinput() {
    let source = |sent: &str| {
        format!(
            r#"component App:
  state shown = ""
  action before(e: InputEvent):
    shown = {sent}
  action next:
    openURL(shown)
  view:
    column:
      input type="password" beforeinput=before aria-label="Password"
      button "Next" press=next
"#
        )
    };
    let leaks = |source: &str| {
        let plan = contract::compile(source).unwrap();
        addresses(&plan).unwrap().len()
    };
    assert_eq!(leaks(&source("e.value")), 1);
    assert_eq!(leaks(&source("\"typed\"")), 0);
}

#[test]
fn seeded_unknown_type_keeps_path_protection_without_refusing_addresses() {
    let source = r#"
routes nav
  home "/"
    item "/items/:id"
component App
  state draft = ""
  state kind = "text"
  action edit(value: string)
    draft = value
  action next
    nav = push(nav, path("item", draft))
  view
    column
      input type="text" input=edit value=draft aria-label="Draft"
      text kind
      button press=next
        text "Next"
"#;
    let mut compiled = contract::compile(source).unwrap();
    let plan = Plan::new(&compiled);
    let (site, node) = plan
        .nodes
        .iter()
        .enumerate()
        .find(|(_, node)| node.node_type == NodeType::TextInput as u8)
        .unwrap();
    let type_binding = node
        .bindings
        .iter()
        .find(|&id| plan.binding(id).id == PropId::Type as u16)
        .unwrap();
    assert!(props::binding(&plan, site, PropId::Autocomplete).is_none());
    assert_eq!(first_sensitive_field(&plan), None);
    let unknown = plan
        .bindings
        .iter()
        .find(|binding| {
            binding.id == PropId::Text as u16
                && exact_plan::bytecode::instructions(plan.code(binding.expr))
                    .flatten()
                    .any(|op| op.op == Opcode::LoadSlot)
        })
        .unwrap()
        .expr;
    compiled.bindings.to_mut()[type_binding.0 as usize].expr = unknown;
    let plan = Plan::new(&compiled);
    assert_eq!(first_sensitive_field(&plan), Some(site));
    assert!(addresses(&plan).unwrap().is_empty());

    let known = source.replace("type=\"text\"", "type=\"password\"");
    let compiled = contract::compile(&known).unwrap();
    assert_eq!(addresses(&Plan::new(&compiled)).unwrap().len(), 1);
}

#[test]
fn action_props_carry_field_values_to_the_bound_parameter() {
    let plan = contract::compile_at_tier(
        r#"component App:
  state draft = ""
  action edit(value: string):
    draft = value
  action visit(prefix: string, value: string):
    openURL(prefix + value)
  view:
    column:
      input type="password" input=edit aria-label="Password"
      Link(value=draft, follow=visit("https://a.example/"))
      Link(value=draft, follow=visit("https://b.example/"))
component Link(value: string, follow: action(string)):
  action submit:
    follow(value)
  view:
    button "Visit" press=submit
"#,
        contract::ComponentTier::Frames,
    )
    .unwrap();
    assert_eq!(plan.component_defs.len(), 1);
    assert_eq!(addresses(&plan).unwrap().len(), 1);
}

#[test]
fn shared_component_action_props_do_not_cross_taint_unrelated_callers() {
    // Caller 1 passes a password-tainted value to a safe non-address action; Caller 2 passes
    // an ordinary value to an `openURL` action through the same shared component def.
    // Context-sensitive per-use propagation must report 0 leaks (no false cross-caller taint).
    let plan = contract::compile_at_tier(
        r#"component App:
  state secret = ""
  state saved = ""
  state publicPath = "home"
  action editSecret(value: string):
    secret = value
  action storeOnly(value: string):
    saved = value
  action openPublic(value: string):
    openURL("https://a.example/" + value)
  view:
    column:
      input type="password" input=editSecret aria-label="Password"
      Link(value=secret, follow=storeOnly)
      Link(value=publicPath, follow=openPublic)
component Link(value: string, follow: action(string)):
  action submit:
    follow(value)
  view:
    button "Go" press=submit
"#,
        contract::ComponentTier::Frames,
    )
    .unwrap();
    assert_eq!(plan.component_defs.len(), 1);
    assert!(addresses(&plan).unwrap().is_empty(), "unrelated caller must not inherit sibling taint");
}

#[test]
fn a_returned_field_value_reaches_the_receiver() {
    let source = r#"
routes nav:
  edit "/" Editor:
    pick "/pick" Picker
component App:
  view:
    main navigationKey=`${top(nav).id}`:
      outlet
component Editor:
  state key = ""
  action choose(value: string):
    key = value
  action show:
    nav = push(nav, path("pick"), result=choose)
  action visit:
    openURL("https://a.example/" + key)
  view:
    button "Pick" press=show
    button "Visit" press=visit
component Picker:
  state draft = ""
  action edit(value: string):
    draft = value
  action select:
    nav = back(nav, result=draft)
  view:
    input type="password" input=edit aria-label="Password"
    button "Use" press=select
"#;
    let leaks = |source: &str| {
        addresses(&contract::compile(source).unwrap())
            .unwrap()
            .len()
    };
    assert_eq!(leaks(source), 1);
    assert_eq!(leaks(&source.replace("result=draft", "result=\"a\"")), 0);
}

#[test]
fn a_returned_field_value_stays_with_the_receivers_of_its_picker() {
    let source = r#"
routes nav:
  edit "/" Editor:
    pick "/pick/:kind" Picker
    secret "/secret" Secret
component App:
  view:
    main navigationKey=`${top(nav).id}`:
      outlet
component Editor:
  state page = ""
  state key = ""
  state kind = "a"
  action choose(value: string):
    page = value
  action unlock(value: string):
    key = value
  action show:
    nav = push(nav, path("pick", kind), result=choose)
  action ask:
    nav = push(nav, path("secret"), result=unlock)
  action visit:
    openURL("https://a.example/" + page)
  view:
    button "Pick" press=show
    button "Ask" press=ask
    button "Visit" press=visit
component Picker(kind: string):
  action select:
    nav = back(nav, result="a")
  view:
    button "Use" press=select
component Secret:
  state draft = ""
  action edit(value: string):
    draft = value
  action select:
    nav = back(nav, result=draft)
  view:
    input type="password" input=edit aria-label="Password"
    button "Use" press=select
"#;
    let leaks = |edits: &[(&str, &str)]| {
        let source = edits.iter().fold(source.to_owned(), |source, (from, to)| {
            assert!(source.contains(from), "{from}");
            source.replace(from, to)
        });
        [
            contract::ComponentTier::Defs,
            contract::ComponentTier::Frames,
        ]
        .map(|tier| {
            let plan = contract::compile_at_tier(&source, tier).unwrap();
            addresses(&plan).unwrap().len()
        })
    };
    assert_eq!(leaks(&[]), [0, 0]);
    let chosen = r#"path("pick", (kind == "" ? "a" : kind))"#;
    assert_eq!(leaks(&[(r#"path("pick", kind)"#, chosen)]), [0, 0]);
    for (from, to) in [
        (
            r#"path("secret"), result=unlock"#,
            r#"path("secret"), result=choose"#,
        ),
        (r#"" + page)"#, r#"" + key)"#),
    ] {
        assert_eq!(leaks(&[(from, to)]), [1, 1], "{to}");
    }
    // The password goes to every receiver when nothing shows which page returns it (the end of an
    // animation, or no caller), and when an address outside `pages=` can open its page.
    let button = "aria-label=\"Password\"\n    button \"Use\" press=select\n";
    let field = "aria-label=\"Password\"\n";
    let back = "    nav = back(nav, result=draft)\n";
    let ending = format!("{back}  action leave:\n    motion(\"card\", then=select)\n");
    let card = "aria-label=\"Password\"\n    box id=\"card\" opacity=(draft == \"\" ? 0 : 1) transition=\"opacity 200ms\"\n    button \"Use\" press=select\n    button \"Leave\" press=leave\n";
    let pages = (
        "\"/pick/:kind\" Picker",
        "\"/pick/:kind\" render=build pages=[\"b\"] Picker",
    );
    let secret = "\"/secret\" Secret\n";
    let redirect = format!("{secret}  redirect \"/pick/a\" -> secret\n");
    let notfound = format!("{secret}  notfound Secret\n");
    assert_eq!(leaks(&[pages]), [0, 0]);
    let unsure = [
        leaks(&[(back, &ending), (button, card)]),
        leaks(&[(button, field)]),
        leaks(&[pages, (secret, &redirect)]),
        leaks(&[pages, (secret, &notfound)]),
    ];
    assert_eq!(unsure, [[1, 1]; 4]);
    // Without a page of its own, the password can return from either picker.
    let stack = "      for e in stack(nav) key=e.id:\n        if e.name == \"edit\":\n          Editor()\n        else:\n          Secret()\n";
    assert_eq!(leaks(&[("      outlet\n", stack)]), [1, 1]);
}

#[test]
fn settled_shared_text_field_input_types_admit_while_runtime_changing_non_password_refuses() {
    // Positive: shared `TextField` called with settled per-site static `type` props
    // (`text`, `email`, `tel`, `url`, `number`) keeps a single shared component def and
    // passes web admission (`props::password_type`) while preserving `number` typed_keys.
    let shared_static = r#"component App:
  state a = ""
  state b = ""
  state c = ""
  state d = ""
  state e = ""
  action setA(v: string):
    a = v
  action setB(v: string):
    b = v
  action setC(v: string):
    c = v
  action setD(v: string):
    d = v
  action setE(v: string):
    e = v
  view:
    column:
      Field(kind="email", value=a, input=setA, label="Email")
      Field(kind="tel", value=b, input=setB, label="Phone")
      Field(kind="url", value=c, input=setC, label="Site")
      Field(kind="number", value=d, input=setD, label="Count")
      Field(kind="text", value=e, input=setE, label="Name")
component Field(kind: string, value: string, input: action(string), label: string):
  view:
    input
      type=(kind == "email" ? "email" : kind == "tel" ? "tel" : kind == "url" ? "url" : kind == "number" ? "number" : "text")
      value=value
      input=input
      aria-label=label
"#;
    let raw = contract::compile_at_tier(shared_static, contract::ComponentTier::Frames).unwrap();
    assert_eq!(raw.component_defs.len(), 1, "Field must stay shared");
    let plan = Plan::new(&raw);
    let input_site = raw
        .nodes
        .iter()
        .position(|n| n.node_type == NodeType::TextInput as u8)
        .expect("shared input node");
    assert_eq!(props::password_type(&plan, input_site), Ok(false));
    let html = crate::expr_tests::build(shared_static).expect("settled shared TextField must publish cleanly");
    assert!(html.contains("controlKeys("), "shared Field with number caller must emit controlKeys");

    // Negative: runtime-changing state switching between "email" and "text" MUST STILL REFUSE.
    let runtime_changing = r#"component App:
  state mode = "email"
  state v = ""
  action toggle:
    mode = mode == "email" ? "text" : "email"
  action edit(next: string):
    v = next
  view:
    column:
      button "Switch" press=toggle
      input type=(mode == "email" ? "email" : "text") value=v input=edit aria-label="Field"
"#;
    let raw_dyn = contract::compile(runtime_changing).unwrap();
    let plan_dyn = Plan::new(&raw_dyn);
    let dyn_site = raw_dyn
        .nodes
        .iter()
        .position(|n| n.node_type == NodeType::TextInput as u8)
        .expect("dynamic input node");
    let err = props::password_type(&plan_dyn, dyn_site).unwrap_err();
    assert!(err.contains("text or password"), "runtime email/text switch must refuse: {err}");
}

