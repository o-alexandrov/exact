//! Plan bytes are untrusted. Every table operand of every opcode the evaluator
//! lowers, one past and far past its table, traps as malformed at its own
//! position when a body lowered without a plan runs against another plan.
use exact_core_eval::{lower, run, supported_opcode, write_linked_body, Frame, Scope, Step, Trap};
use exact_plan::{Opcode, Operand, Plan, SlotsId, Value};
use std::panic::{catch_unwind, AssertUnwindSafe};

/// The wire an opcode needs before it. Exhaustive, so an opcode added to the
/// format table does not compile until it has a case here.
fn before(op: Opcode) -> &'static [u8] {
    use Opcode::*;
    match op {
        SendKey | PendingKey => &[Unit as u8],
        StoreSlot | Some | Field | Concat | Eq | Map | Send | Command => &[Unit as u8, Unit as u8],
        Number | Bool | Str | None | Unit | LoadSlot | LoadDerive | LoadResource | LoadParam
        | LoadItem | LoadBound | Record | List | Add | Sub | Mul | Div | Rem | Neg | Ne | Lt
        | Le | Gt | Ge | Not | Jump | JumpIfFalse | JumpIfNone | Unwrap | Call | Pop
        | BindLocal | LoadLocal | DropLocal | Return | Refresh | PendingResource
        | PendingMutation | FailedResource | NativeProps | LoadIndex | Filter | FailureResource
        | FailedMutation | FailureMutation | CurrentResource | HasMoreResource | CappedResource
        | PendingMoreResource | FailedMoreResource | FailureMoreResource | MoreResource
        | RetryResource | CallActionProp | CallFn | CountScalars => &[],
    }
}

fn table(p: &Plan, operand: Operand) -> Option<usize> {
    Some(match operand {
        Operand::Str => p.strings.len(),
        Operand::Idx("actions") => p.actions.len(),
        Operand::Idx("slots") => p.slots.len(),
        Operand::Idx("derives") => p.derives.len(),
        Operand::Idx("types") => p.types.len(),
        Operand::Idx("resources") => p.resources.len(),
        Operand::Idx("mutations") => p.mutations.len(),
        Operand::Idx("functions") => p.functions.len(),
        Operand::Idx(other) => panic!("declare the length of table {other}"),
        _ => return Option::None,
    })
}

struct Snapshot;
impl Scope for Snapshot {
    fn executable(&self, _: u32) -> Option<std::rc::Rc<[exact_core_eval::Step]>> {
        None
    }
    fn cut(&self, region: Option<u32>) -> Option<u16> {
        region.is_none().then_some(0)
    }
    fn slot(&mut self, _: SlotsId, _: usize) -> Result<Value, Trap> {
        Ok(Value::Unit)
    }
    fn derive(&mut self, _: u32, _: usize) -> Result<Value, Trap> {
        Ok(Value::Unit)
    }
    fn store(&mut self, _: SlotsId, _: Value, _: usize) -> Result<(), Trap> {
        Ok(())
    }
}

fn plan() -> Plan {
    contract::compile(
        "type Pair = {\n  a: number,\n  b: number,\n}\n\ncomponent App:\n  state n = 1\n  state pair = Pair(a=1, b=2)\n  derive d = n\n  view:\n    text \"x\"\n",
    )
    .unwrap()
}

/// Every failure in one run, and the number of table cases that trapped.
fn failures(lowering: impl Fn(&[u8]) -> Result<Vec<Step>, String>) -> (Vec<String>, usize) {
    let p = plan();
    let mut failures = Vec::new();
    let mut trapped = 0;
    for op in Opcode::ALL.into_iter().filter(|op| supported_opcode(*op)) {
        let operands = op.operands();
        for (at, operand) in operands.iter().enumerate() {
            let len = table(&p, *operand);
            let indices = match len {
                Some(len) => vec![len as u32, len as u32 + 1, u32::MAX],
                Option::None => vec![u32::MAX],
            };
            for index in indices {
                let prelude = before(op);
                let mut wire = prelude.to_vec();
                wire.push(op as u8);
                for (i, operand) in operands.iter().enumerate() {
                    let value = if i == at { index } else { 0 };
                    match operand {
                        Operand::U8 | Operand::Enum(_) => wire.push(value as u8),
                        Operand::U16 => wire.extend((value as u16).to_le_bytes()),
                        Operand::F64 => wire.extend(0f64.to_le_bytes()),
                        _ => wire.extend(value.to_le_bytes()),
                    }
                }
                wire.push(Opcode::Return as u8);
                let case = format!("{op:?} operand {at} = {index}");
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    let natives = &mut Default::default();
                    let _ = write_linked_body(&wire, None, true, natives, &mut String::new());
                    lowering(&wire).map(|steps| run(&steps, &p, &mut Snapshot))
                }));
                match (outcome, len) {
                    (Err(_), _) => failures.push(format!("{case}: panicked")),
                    (Ok(Err(reason)), Some(_))
                        if op == Opcode::Send
                            && at < 2
                            && index >= 1 << 24
                            && reason == "send.operand-range" =>
                    {
                        trapped += 1;
                    }
                    (Ok(Ok(Err(Trap::Malformed { pc }))), Some(_)) if pc == prelude.len() => {
                        trapped += 1
                    }
                    (Ok(result), Some(_)) => failures.push(format!(
                        "{case}: {result:?}, not malformed at {}",
                        prelude.len()
                    )),
                    (Ok(_), Option::None) => {}
                }
            }
        }
    }
    (failures, trapped)
}

#[test]
fn every_table_operand_traps_as_malformed_at_its_position() {
    let (failures, trapped) = failures(lower);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    // Three invalid values per indexed operand.
    assert_eq!(trapped, 28 * 3);
}

/// A function call inside a list callback takes its arguments from the
/// callback's own values: one that reaches below them for the caller's
/// operand traps at the call instead of running on it.
#[test]
fn a_function_call_takes_no_operand_from_outside_its_callback() {
    let mut b = exact_plan::builder::PlanBuilder::from_plan(plan());
    let mut body = exact_plan::asm::Asm::new();
    body.load_local(0).load_local(1).simple(Opcode::Add);
    let code = b.code(body);
    b.function(2, code);
    let p = b.finish().unwrap();
    let number = |n: f64| [&[Opcode::Number as u8][..], &n.to_le_bytes()].concat();
    let op = |o: Opcode, arg: &[u8]| [&[o as u8][..], arg].concat();
    // 5, [1].map(x => { add(<5>, x); x }): the callback holds one operand.
    let mut wire = [
        number(5.0),
        number(1.0),
        op(Opcode::List, &1u32.to_le_bytes()),
    ]
    .concat();
    let map = wire.len();
    wire.extend(op(Opcode::Map, &0u32.to_le_bytes()));
    wire.extend(op(Opcode::LoadLocal, &0u16.to_le_bytes()));
    let call = wire.len();
    wire.extend(op(Opcode::CallFn, &0u32.to_le_bytes()));
    wire.extend([Opcode::Pop as u8]);
    wire.extend(op(Opcode::LoadLocal, &0u16.to_le_bytes()));
    let end = (wire.len() as u32).to_le_bytes();
    wire[map + 1..map + 5].copy_from_slice(&end);
    wire.push(Opcode::Return as u8);
    let steps = lower(&wire).unwrap();
    assert!(
        matches!(run(&steps, &p, &mut Snapshot), Err(Trap::Malformed { pc }) if pc == call),
        "{:?}",
        run(&steps, &p, &mut Snapshot)
    );
    let arithmetic = [
        number(5.0),
        number(1.0),
        op(Opcode::CallFn, &0u32.to_le_bytes()),
    ]
    .concat();
    let steps = lower(&[arithmetic, vec![Opcode::Return as u8]].concat()).unwrap();
    assert_eq!(run(&steps, &p, &mut Snapshot), Ok(Value::Number(6.0)));
}

/// The accessor this check replaced indexed the strings table directly.
#[test]
fn seeded_unchecked_string_lookup_is_refused() {
    fn unchecked(f: &mut Frame<'_>, s: &Step) -> Result<(), Trap> {
        let _ = f.plan.str(exact_plan::StrId(s.operand as u32));
        Err(Trap::NoResult)
    }
    let (failures, _) = failures(|wire| {
        let mut steps = lower(wire)?;
        if wire[0] == Opcode::Str as u8 {
            steps[0].run = unchecked;
        }
        Ok(steps)
    });
    assert_eq!(failures.len(), 3, "{failures:?}");
    assert!(failures
        .iter()
        .all(|f| f.starts_with("Str ") && f.ends_with("panicked")));
}

#[test]
fn multiplication_and_negation_preserve_signed_zero_and_trap_at_the_operator() {
    let p = plan();
    let eval = |bytes: &[u8]| run(&lower(bytes).unwrap(), &p, &mut Snapshot);
    let n = |v: f64| [vec![Opcode::Number as u8], v.to_le_bytes().to_vec()].concat();
    for (op, before, pc) in [
        (Opcode::Neg, vec![Opcode::Unit as u8], 1),
        (Opcode::Mul, [n(3.), vec![Opcode::Unit as u8]].concat(), 10),
    ] {
        assert_eq!(
            eval(&[before, vec![op as u8, Opcode::Return as u8]].concat()),
            Err(Trap::TypeMismatch { pc, op })
        );
    }
    let value = eval(
        &[
            n(0.),
            n(3.),
            vec![Opcode::Mul as u8, Opcode::Neg as u8, Opcode::Return as u8],
        ]
        .concat(),
    )
    .unwrap();
    assert_eq!(value.as_number().unwrap().to_bits(), (-0.0f64).to_bits());
}

#[test]
fn conditions_and_options_preserve_operands_and_trap_at_the_failed_instruction() {
    use Opcode::*;
    let p = plan();
    let eval = |mut bytes: Vec<u8>| {
        bytes.push(Return as u8);
        run(&lower(&bytes).unwrap(), &p, &mut Snapshot)
    };
    for op in [Gt, Lt, Not, JumpIfNone, Pop, Unwrap] {
        let tail = if op == JumpIfNone {
            vec![5, 0, 0, 0]
        } else {
            vec![]
        };
        assert_eq!(
            eval([vec![op as u8], tail].concat()),
            Err(Trap::StackUnderflow { pc: 0 })
        );
    }
    for op in [Gt, Lt, Not, JumpIfNone, Unwrap] {
        let tail = if op == JumpIfNone {
            vec![7, 0, 0, 0]
        } else {
            vec![]
        };
        assert_eq!(
            eval([vec![Unit as u8, Unit as u8, op as u8], tail].concat()),
            Err(Trap::TypeMismatch { pc: 2, op })
        );
    }
    assert_eq!(
        eval(vec![None as u8, Unwrap as u8]),
        Err(Trap::UnwrapNone { pc: 1 })
    );
    assert_eq!(
        eval(vec![
            Bool as u8,
            1,
            Some as u8,
            JumpIfNone as u8,
            9,
            0,
            0,
            0,
            Unwrap as u8,
            Not as u8
        ]),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval(vec![
            None as u8,
            JumpIfNone as u8,
            7,
            0,
            0,
            0,
            Unwrap as u8,
            Pop as u8
        ]),
        Ok(Value::Unit)
    );
}

#[cfg(debug_assertions)]
#[test]
fn filtering_reads_the_predicate_once_per_original_item() {
    struct Inputs {
        items: Value,
        reads: usize,
    }
    impl Scope for Inputs {
        fn slot(&mut self, id: SlotsId, _: usize) -> Result<Value, Trap> {
            match id.0 {
                0 => Ok(self.items.clone()),
                1 => {
                    self.reads += 1;
                    Ok(Value::Number(0.))
                }
                _ => panic!("unrelated slot"),
            }
        }
        fn executable(&self, _: u32) -> Option<std::rc::Rc<[Step]>> {
            None
        }
        fn cut(&self, region: Option<u32>) -> Option<u16> {
            region.is_none().then_some(0)
        }
    }

    let plan = contract::compile(
        "component App:\n  state items = [0]\n  state skip = 0\n  derive kept = items.filter((item, index) => item != skip && item == index)\n  view:\n    text `${kept.length}`\n",
    ).unwrap();
    let steps = lower(plan.code(plan.derives[0].body)).unwrap();
    for n in [8, 64] {
        let mut inputs = Inputs {
            items: Value::list((0..n).map(|i| Value::Number(i as f64)).collect()),
            reads: 0,
        };
        let bound = |reads| (reads == n).then_some(()).ok_or((reads, n));
        let start = std::time::Instant::now();
        let value = run(&steps, &plan, &mut inputs).unwrap();
        println!(
            "{n} items, {} predicate reads in {:?}",
            inputs.reads,
            start.elapsed()
        );
        assert_eq!(
            value,
            Value::list((1..n).map(|i| Value::Number(i as f64)).collect())
        );
        assert_eq!(bound(inputs.reads), Ok(()));
        assert_eq!(run(&steps, &plan, &mut inputs).unwrap(), value);
        assert_eq!(bound(inputs.reads), Err((2 * n, n)));
    }
}

#[test]
fn lowered_steps_keep_only_execution_storage_and_resolve_forward_targets() {
    use Opcode::*;
    let mut wire = vec![Bool as u8, 0, JumpIfFalse as u8, 0, 0, 0, 0];
    wire.extend([Unit as u8; 1025]);
    let target = wire.len() as u32;
    wire[3..7].copy_from_slice(&target.to_le_bytes());
    wire.extend([Bool as u8, 1, Return as u8]);
    let steps = lower(&wire).unwrap();
    assert_eq!(steps.len(), 1029);
    assert_eq!(steps[1].operand, 1027);
    let mut source = String::from("steps: ");
    let natives = &mut Default::default();
    write_linked_body(&wire, Option::None, true, natives, &mut source).unwrap();
    assert!(source.starts_with("steps: &[") && source.contains("pc: 2, operand: 1027"));
    assert_eq!(run(&steps, &plan(), &mut Snapshot), Ok(Value::Bool(true)));
    assert_eq!(steps.capacity(), steps.len());
    wire[3..7].copy_from_slice(&(target + 1).to_le_bytes());
    assert!(lower(&wire).is_err());
    let len = source.len();
    assert!(write_linked_body(&wire, Option::None, true, natives, &mut source).is_err());
    assert_eq!(source.len(), len);
}

#[test]
fn seeded_short_and_mistyped_operands_trap_at_the_read() {
    use Opcode::*;
    let p = plan();
    let eval = |bytes: &[u8]| run(&lower(bytes).unwrap(), &p, &mut Snapshot);
    for op in [Add, Sub, Mul, Div, Rem] {
        assert_eq!(
            eval(&[Unit as u8, op as u8]),
            Err(Trap::StackUnderflow { pc: 1 })
        );
        assert_eq!(
            eval(&[Unit as u8, Unit as u8, op as u8]),
            Err(Trap::TypeMismatch { pc: 2, op })
        );
    }
    assert_eq!(
        eval(&[Unit as u8, LoadLocal as u8, 1, 0]),
        Err(Trap::BadScope { pc: 1, depth: 1 })
    );
    assert_eq!(
        eval(&[DropLocal as u8]),
        Err(Trap::StackUnderflow { pc: 0 })
    );
}

struct Row {
    input: Value,
    item: Value,
    reads: usize,
    copies: std::cell::Cell<usize>,
}
impl Scope for Row {
    fn executable(&self, _: u32) -> Option<std::rc::Rc<[Step]>> {
        None
    }
    fn cut(&self, _: Option<u32>) -> Option<u16> {
        None
    }
    fn slot(&mut self, id: SlotsId, pc: usize) -> Result<Value, Trap> {
        assert_eq!((id.0, pc), (0, 0));
        self.reads += 1;
        Ok(self.input.clone())
    }
    fn item(&self, depth: u16, _: usize) -> Result<Value, Trap> {
        assert_eq!(depth, 0);
        self.copies.set(self.copies.get() + 1);
        Ok(self.item.clone())
    }
}

#[test]
fn seeded_projected_arithmetic_matches_the_selected_steps() {
    use exact_core_eval::row_number;
    use exact_plan::asm::{Arg, Asm};

    let plan = plan();
    let mut a = Asm::new();
    let other = a.label();
    let end = a.label();
    a.load_slot(SlotsId(0))
        .bind_local()
        .load_item(0)
        .op(Opcode::Field, &[Arg::U16(0)])
        .bind_local()
        .load_local(0)
        .load_local(1)
        .simple(Opcode::Lt)
        .jump_if_false(other)
        .load_local(0)
        .load_local(1)
        .simple(Opcode::Rem)
        .call(exact_plan::Stdlib::Floor)
        .jump(end)
        .place(other)
        .load_local(1)
        .simple(Opcode::Neg)
        .load_local(0)
        .call(exact_plan::Stdlib::Max)
        .place(end)
        .drop_local()
        .drop_local();
    let wire = a.finish();
    let steps = lower(&wire).unwrap();
    let fast = row_number(&wire, &steps).expect("a numeric local and a forward join");
    for n in [
        -0.,
        0.,
        -31.7,
        13.75,
        f64::NAN,
        f64::NEG_INFINITY,
        f64::INFINITY,
    ] {
        for (input, item, numeric) in [
            (
                Value::Number(n),
                Value::record(vec![Value::Number(2.)]),
                true,
            ),
            (
                Value::Number(n),
                Value::record(vec![Value::Number(-0.)]),
                true,
            ),
            (Value::Number(n), Value::record(vec![]), false),
            (
                Value::Number(n),
                Value::record(vec![Value::str("x")]),
                false,
            ),
            (Value::Number(n), Value::Unit, false),
            (Value::str("x"), Value::record(vec![Value::str("y")]), false),
        ] {
            let mut scope = Row {
                input,
                item: item.clone(),
                reads: 0,
                copies: 0.into(),
            };
            let expected = run(&steps, &plan, &mut scope);
            assert_eq!(scope.reads, 1);
            scope.reads = 0;
            scope.copies.set(0);
            let observed = fast(&plan, &mut scope, &item);
            assert_eq!(scope.reads, 1);
            assert_eq!(scope.copies.get(), usize::from(!numeric));
            match (expected, observed) {
                (Ok(Value::Number(x)), Ok(Value::Number(y))) => {
                    assert_eq!(x.to_bits(), y.to_bits())
                }
                (Err(x), Err(y)) => assert_eq!(x, y),
                pair => panic!("{pair:?}"),
            }
        }
    }
    let mut changed = steps.clone();
    changed[2].run = exact_core_eval::op::index;
    assert!(row_number(&wire, &changed).is_none());
    let mut changed = steps.clone();
    changed[3].operand = 1;
    assert!(row_number(&wire, &changed).is_none());
    for (at, to) in [
        (Opcode::Lt, Opcode::Div),
        (Opcode::Rem, Opcode::Eq),
        (Opcode::BindLocal, Opcode::DropLocal),
    ] {
        let mut broken = wire.clone();
        let pc = steps.iter().find(|s| wire[s.pc] == at as u8).unwrap().pc;
        broken[pc] = to as u8;
        assert!(row_number(&broken, &lower(&broken).unwrap()).is_none());
    }
}

#[test]
fn projected_operators_keep_numeric_results_and_stack_limits() {
    use exact_core_eval::{one_nan, row_number};
    use exact_plan::{asm::Asm, Stdlib};

    let plan = plan();
    let samples = [
        f64::NEG_INFINITY,
        -5.25,
        -1.,
        -0.,
        0.,
        f64::from_bits(1),
        1.,
        3.75,
        f64::MAX,
        f64::INFINITY,
        f64::NAN,
    ];
    for op in [
        Opcode::Add,
        Opcode::Sub,
        Opcode::Mul,
        Opcode::Div,
        Opcode::Rem,
        Opcode::Gt,
        Opcode::Lt,
        Opcode::Eq,
        Opcode::Call,
    ] {
        for &right in &samples {
            let mut a = Asm::new();
            a.load_slot(SlotsId(0)).bind_local().load_local(0);
            // Exercise each operator past the minimum body length without
            // rounding the input or losing the sign of zero.
            for _ in 0..6 {
                a.simple(Opcode::Neg).simple(Opcode::Neg);
            }
            a.number(right);
            if op == Opcode::Call {
                a.call(Stdlib::Min).call(Stdlib::Ceil);
            } else {
                a.simple(op);
            }
            if matches!(op, Opcode::Lt | Opcode::Gt | Opcode::Eq) {
                let other = a.label();
                let done = a.label();
                a.load_local(0)
                    .number(right)
                    .simple(Opcode::Gt)
                    .simple(Opcode::Eq)
                    .jump_if_false(other)
                    .number(1.)
                    .jump(done)
                    .place(other)
                    .number(-1.)
                    .place(done);
            }
            a.drop_local();
            let wire = a.finish();
            let steps = lower(&wire).unwrap();
            let fast = row_number(&wire, &steps).unwrap();
            for &left in &samples {
                let mut row = Row {
                    input: Value::Number(left),
                    item: Value::Unit,
                    reads: 0,
                    copies: 0.into(),
                };
                let bits = |v: Value| one_nan(v).as_number().unwrap().to_bits();
                let expected = run(&steps, &plan, &mut row).unwrap();
                let got = fast(&plan, &mut row, &Value::Unit).unwrap();
                assert_eq!(bits(expected), bits(got), "{left:?} {op:?} {right:?}");
                assert_eq!(row.reads, 2);
            }
        }
    }
    for depth in [32, 33] {
        let mut a = Asm::new();
        a.load_slot(SlotsId(0));
        for _ in 1..depth {
            a.number(1.);
        }
        for _ in 1..depth {
            a.simple(Opcode::Add);
        }
        let wire = a.finish();
        let steps = lower(&wire).unwrap();
        assert_eq!(row_number(&wire, &steps).is_some(), depth == 32);
    }
}

#[test]
fn projected_operands_keep_the_value_selected_at_a_join() {
    use exact_core_eval::{one_nan, row_number};
    use exact_plan::asm::Asm;

    let plan = plan();
    for join_at_operator in [false, true] {
        let mut a = Asm::new();
        let other = a.label();
        let join = a.label();
        a.load_slot(SlotsId(0))
            .bind_local()
            .number(7.)
            .bind_local()
            .load_local(0)
            .number(0.)
            .simple(Opcode::Lt)
            .jump_if_false(other)
            .load_local(0);
        if join_at_operator {
            a.load_local(1);
        }
        a.jump(join).place(other).load_local(1);
        if join_at_operator {
            a.load_local(0).place(join);
        } else {
            a.place(join).load_local(0);
        }
        a.simple(Opcode::Sub)
            .drop_local()
            .simple(Opcode::Neg)
            .drop_local();
        let wire = a.finish();
        let steps = lower(&wire).unwrap();
        let fast = row_number(&wire, &steps).unwrap();
        for n in [
            -f64::MAX,
            -3.,
            -0.,
            0.,
            f64::from_bits(1),
            f64::INFINITY,
            f64::NAN,
        ] {
            let mut row = Row {
                input: Value::Number(n),
                item: Value::Unit,
                reads: 0,
                copies: 0.into(),
            };
            let bits = |v| one_nan(v).as_number().unwrap().to_bits();
            let expected = run(&steps, &plan, &mut row).unwrap();
            let got = fast(&plan, &mut row, &Value::Unit).unwrap();
            assert_eq!(
                bits(expected),
                bits(got),
                "{n:?} join_at_operator={join_at_operator}"
            );
            assert_eq!(row.reads, 2);
        }
    }
}

#[test]
fn projected_literals_survive_full_stack_and_repeated_evaluation() {
    use exact_core_eval::{one_nan, row_number};
    use exact_plan::asm::{Arg, Asm};

    let plan = plan();
    let mut a = Asm::new();
    a.load_slot(SlotsId(0));
    for _ in 1..32 {
        a.load_item(0).op(Opcode::Field, &[Arg::U16(0)]);
    }
    for _ in 1..32 {
        a.simple(Opcode::Add);
    }
    for n in 1..=12 {
        a.number(n as f64).simple(Opcode::Sub);
    }
    let wire = a.finish();
    let steps = lower(&wire).unwrap();
    let fast = row_number(&wire, &steps).unwrap();
    let bits = |v| one_nan(v).as_number().unwrap().to_bits();
    for n in [2., -0., f64::MAX, f64::NEG_INFINITY, f64::NAN, -3.75] {
        let item = Value::record(vec![Value::Number(n)]);
        let mut row = Row {
            input: Value::Number(16.),
            item: item.clone(),
            reads: 0,
            copies: 0.into(),
        };
        let expected = run(&steps, &plan, &mut row).unwrap();
        row.copies.set(0);
        let got = fast(&plan, &mut row, &item).unwrap();
        assert_eq!(bits(expected), bits(got), "{n:?}");
        assert_eq!(row.reads, 2);
        assert_eq!(row.copies.get(), 0);
    }
}

#[test]
fn seeded_projected_drop_keeps_the_result_across_a_branch() {
    use exact_core_eval::{one_nan, row_number};
    use exact_plan::asm::Asm;

    let plan = plan();
    for branch_before_drop in [false, true] {
        let mut a = Asm::new();
        let other = a.label();
        let join = a.label();
        a.load_slot(SlotsId(0)).bind_local().number(7.).bind_local();
        if branch_before_drop {
            a.load_local(1).simple(Opcode::Neg);
        }
        a.load_local(0)
            .number(0.)
            .simple(Opcode::Lt)
            .jump_if_false(other);
        if branch_before_drop {
            // The preceding instruction consumes the condition, leaving the result below it.
            a.drop_local()
                .jump(join)
                .place(other)
                .drop_local()
                .place(join)
                .simple(Opcode::Neg);
        } else {
            // Either producer can reach the first drop. The second can reuse its move.
            a.load_local(0)
                .simple(Opcode::Neg)
                .jump(join)
                .place(other)
                .load_local(1)
                .simple(Opcode::Neg)
                .place(join)
                .drop_local();
        }
        a.drop_local();
        let wire = a.finish();
        let steps = lower(&wire).unwrap();
        let fast = row_number(&wire, &steps).unwrap();
        for n in [-3., 2., -0., f64::NEG_INFINITY, f64::NAN] {
            let mut row = Row {
                input: Value::Number(n),
                item: Value::Unit,
                reads: 0,
                copies: 0.into(),
            };
            let bits = |v| one_nan(v).as_number().unwrap().to_bits();
            let expected = run(&steps, &plan, &mut row).unwrap();
            let got = fast(&plan, &mut row, &Value::Unit).unwrap();
            assert_eq!(
                bits(expected),
                bits(got),
                "{n} branch_before_drop={branch_before_drop}"
            );
            assert_eq!(row.reads, 2);
        }
    }
}

#[test]
fn function_bodies_are_checked_when_a_plan_is_built_or_decoded() {
    use exact_plan::{asm::Asm, builder::PlanBuilder, FunctionsId};
    let mut b = PlanBuilder::from_plan(plan());
    let mut code = Asm::new();
    code.load_local(0).simple(Opcode::Neg);
    let valid = b.code(code);
    b.function(1, valid);
    let mut p = b.finish().unwrap();
    Plan::decode(&p.encode()).unwrap();
    let mut accepted = Vec::new();
    for (name, seed) in [
        ("NaN", Asm::new().number(f64::NAN)),
        ("infinity", Asm::new().number(f64::INFINITY)),
        ("foreign local", Asm::new().load_local(1)),
        ("state", Asm::new().load_slot(SlotsId(0))),
        ("side effect", Asm::new().number(1.).store_slot(SlotsId(0))),
        (
            "recursion",
            Asm::new().load_local(0).call_fn(FunctionsId(0)),
        ),
        ("underflow", Asm::new().number(1.).simple(Opcode::Add)),
        ("two results", Asm::new().number(1.).number(2.)),
        ("early return", Asm::new().number(1.).simple(Opcode::Return)),
        ("empty", &mut Asm::new()),
    ] {
        let bytes = std::mem::take(seed).finish();
        let body = exact_plan::Code {
            offset: p.code_len() as u32,
            len: bytes.len() as u32,
        };
        p.code_mut().extend(bytes);
        p.functions[0].body = body;
        if p.validate_semantics().is_ok() {
            accepted.push((name, "semantics"));
        }
        if p.validate().is_ok() {
            accepted.push((name, "validate"));
        }
        if Plan::decode(&p.encode()).is_ok() {
            accepted.push((name, "decode"));
        }
        p.code_mut().truncate(body.offset as usize);
    }
    assert!(accepted.is_empty(), "{accepted:?}");
}

#[test]
fn number_operands_keep_their_bits_and_report_the_start_of_a_short_read() {
    use exact_core_eval::instruction;
    use exact_plan::bytes::Reader;
    let mut body = vec![Opcode::Unit as u8, Opcode::Number as u8];
    body.extend((-0.0f64).to_le_bytes());
    for end in 1..=body.len() {
        let mut r = Reader::new(&body[..end]);
        assert_eq!(instruction(&mut r), Ok((Opcode::Unit, [0; 3])));
        let number = instruction(&mut r);
        if end == body.len() {
            assert_eq!(number, Ok((Opcode::Number, [(-0.0f64).to_bits(), 0, 0])));
        } else {
            assert_eq!(number, Err(Trap::Malformed { pc: 1 }));
        }
    }
}

#[test]
fn operands_keep_their_wire_order() {
    use exact_plan::bytes::Reader;
    let mut body = vec![Opcode::Send as u8];
    body.extend(7u32.to_le_bytes());
    body.extend(8u32.to_le_bytes());
    body.extend(9u16.to_le_bytes());
    let read = exact_core_eval::instruction(&mut Reader::new(&body));
    assert_eq!(read, Ok((Opcode::Send, [7, 8, 9])));
    let decoded = exact_plan::bytecode::decode(&mut Reader::new(&body)).unwrap();
    assert_eq!(decoded.args, [7, 8, 9]);
}

#[test]
fn shared_branching_function_evaluates_identically_to_unshared() {
    use exact_plan::{asm::Asm, builder::PlanBuilder, TypeKind};
    let mut b = PlanBuilder::new(0, 0);
    let num_ty = b.primitive(TypeKind::Number);
    let str_ty = b.primitive(TypeKind::String);
    let s_zero = b.str("zero-branch-long-text");
    let s_other = b.str("nonzero-branch-long-text");
    let s_tail = b.str("-tail");
    let mut derives = Vec::new();
    for i in 0..8usize {
        let init = b.constant(&Value::Number(i as f64));
        let slot = b.slot(&format!("s{i}"), num_ty, init);
        let mut asm = Asm::new();
        let else_lbl = asm.label();
        let end_lbl = asm.label();
        asm.load_slot(slot);
        asm.simple(Opcode::BindLocal);
        asm.load_local(0);
        asm.number(0.0);
        asm.simple(Opcode::Eq);
        asm.jump_if_false(else_lbl);
        asm.str(s_zero);
        asm.jump(end_lbl);
        asm.place(else_lbl);
        asm.str(s_other);
        asm.place(end_lbl);
        asm.str(s_tail);
        asm.simple(Opcode::Concat);
        asm.simple(Opcode::DropLocal);
        let body = b.code(asm);
        derives.push(b.derive(&format!("d{i}"), str_ty, body));
    }
    struct SlotScope(Vec<Value>);
    impl Scope for SlotScope {
        fn executable(&self, _: u32) -> Option<std::rc::Rc<[exact_core_eval::Step]>> { None }
        fn cut(&self, region: Option<u32>) -> Option<u16> { region.is_none().then_some(0) }
        fn slot(&mut self, id: SlotsId, _pc: usize) -> Result<Value, Trap> {
            Ok(self.0[id.0 as usize].clone())
        }
    }
    let orig = b.finish().unwrap();
    let mut shared = orig.clone();
    let report = shared.share_all_code();
    assert_eq!(report.functions_added, 1);
    shared.validate().unwrap();

    let vals: Vec<Value> = (0..8).map(|i| Value::Number(i as f64)).collect();
    let mut s1 = SlotScope(vals.clone());
    let mut s2 = SlotScope(vals);
    for &d in &derives {
        let r_orig = run(&lower(orig.code(orig.derive(d).body)).unwrap(), &orig, &mut s1);
        let r_shared = run(&lower(shared.code(shared.derive(d).body)).unwrap(), &shared, &mut s2);
        assert_eq!(r_shared, r_orig, "derive {d:?} must evaluate identically after share_code");
    }

    // Verify shared call-depth limit: running a general CallFn at MAX_CALL_DEPTH traps with CallDepth.
    let body = shared.code(shared.derive(derives[0]).body);
    let steps = lower(body).unwrap();
    let deep = exact_core_eval::run_at_depth(&steps, &shared, &mut s2, exact_core_eval::MAX_CALL_DEPTH);
    assert!(
        matches!(deep, Err(Trap::CallDepth { .. })),
        "expected CallDepth trap at MAX_CALL_DEPTH, got {deep:?}"
    );

    // Verify trap ordering: an argument slot read trap fires BEFORE entering the shared CallFn body.
    struct TrappingScope;
    impl Scope for TrappingScope {
        fn executable(&self, _: u32) -> Option<std::rc::Rc<[exact_core_eval::Step]>> { None }
        fn cut(&self, region: Option<u32>) -> Option<u16> { region.is_none().then_some(0) }
        fn slot(&mut self, id: SlotsId, pc: usize) -> Result<Value, Trap> {
            let _ = id; Err(Trap::Malformed { pc })
        }
    }
    let mut trap_orig = TrappingScope;
    let mut trap_shared = TrappingScope;
    let e_orig = run(&lower(orig.code(orig.derive(derives[0]).body)).unwrap(), &orig, &mut trap_orig);
    let e_shared = run(&steps, &shared, &mut trap_shared);
    assert_eq!(e_shared, e_orig, "argument trap ordering must match unshared body");
}

#[test]
fn conditional_arm_sharing_never_hoists_untaken_lazy_derive_or_trap() {
    use exact_plan::{asm::Asm, builder::PlanBuilder, TypeKind};
    let mut b = PlanBuilder::new(0, 0);
    let bool_ty = b.primitive(TypeKind::Bool);
    let num_ty = b.primitive(TypeKind::Number);
    let str_ty = b.primitive(TypeKind::String);
    let s_pre = b.str("arm-prefix-long-constant-");
    let s_mid = b.str("-middle-segment-");
    let s_end = b.str("-suffix-constant");
    let s_fallback = b.str("fallback");

    // Build 4 derives whose `else` arm is a >48B pure subexpression reading a lazy derive `lazy_d[i]`
    // that TRAPS if evaluated. When `cond[i]` is true (`then` arm taken), `lazy_d[i]` must NOT be read.
    let mut cond_slots = Vec::new();
    let mut lazy_derives = Vec::new();
    let mut out_derives = Vec::new();
    for i in 0..4usize {
        let c_init = b.constant(&Value::Bool(true));
        let c_slot = b.slot(&format!("c{i}"), bool_ty, c_init);
        cond_slots.push(c_slot);
        let n_init = b.constant(&Value::Number(i as f64));
        let n_slot = b.slot(&format!("n{i}"), num_ty, n_init);
        let mut d_asm = Asm::new();
        d_asm.load_slot(n_slot);
        let d_code = b.code(d_asm);
        let lazy_d = b.derive(&format!("lazy{i}"), num_ty, d_code);
        lazy_derives.push(lazy_d);

        // `cond ? "fallback" : (let v = lazy_d; (v == 0 ? s_pre : s_mid) + s_end + s_pre + s_mid)`
        let mut asm = Asm::new();
        let else_lbl = asm.label();
        let end_lbl = asm.label();
        asm.load_slot(c_slot);
        asm.jump_if_false(else_lbl);
        asm.str(s_fallback);
        asm.jump(end_lbl);
        asm.place(else_lbl);
        let inner_else = asm.label();
        let inner_end = asm.label();
        asm.load_derive(lazy_d);
        asm.simple(Opcode::BindLocal);
        asm.load_local(0);
        asm.number(0.0);
        asm.simple(Opcode::Eq);
        asm.jump_if_false(inner_else);
        asm.str(s_pre);
        asm.jump(inner_end);
        asm.place(inner_else);
        asm.str(s_mid);
        asm.place(inner_end);
        asm.str(s_end);
        asm.simple(Opcode::Concat);
        asm.str(s_pre);
        asm.simple(Opcode::Concat);
        asm.str(s_mid);
        asm.simple(Opcode::Concat);
        asm.simple(Opcode::DropLocal);
        asm.place(end_lbl);
        let out_code = b.code(asm);
        out_derives.push(b.derive(&format!("out{i}"), str_ty, out_code));
    }

    let orig = b.finish().unwrap();
    let mut shared = orig.clone();
    let r2 = shared.share_all_code();
    assert_eq!(r2.functions_added, 1, "share_all_code must extract the repeated else arm in place");
    assert_eq!(r2.bodies_rewritten, 4);
    assert!(r2.pool_bytes_after < r2.pool_bytes_before);
    shared.validate().unwrap();
    let rt = Plan::decode(&shared.encode()).unwrap();
    rt.validate().unwrap();
    assert_eq!(rt.structure(), shared.structure());

    struct BranchScope { cond: bool, trap_derive: bool, derive_reads: usize }
    impl Scope for BranchScope {
        fn executable(&self, _: u32) -> Option<std::rc::Rc<[exact_core_eval::Step]>> { None }
        fn cut(&self, region: Option<u32>) -> Option<u16> { region.is_none().then_some(0) }
        fn slot(&mut self, _: SlotsId, _: usize) -> Result<Value, Trap> { Ok(Value::Bool(self.cond)) }
        fn derive(&mut self, _: u32, pc: usize) -> Result<Value, Trap> {
            self.derive_reads += 1;
            if self.trap_derive { Err(Trap::Malformed { pc }) } else { Ok(Value::Number(0.0)) }
        }
    }

    let orig_steps = lower(orig.code(orig.derive(out_derives[0]).body)).unwrap();
    let shared_steps = lower(shared.code(shared.derive(out_derives[0]).body)).unwrap();

    // 1. Taken `then` arm (cond=true): untaken `else` arm's lazy derive MUST NOT be read or trap!
    let mut s_orig = BranchScope { cond: true, trap_derive: true, derive_reads: 0 };
    let mut s_shared = BranchScope { cond: true, trap_derive: true, derive_reads: 0 };
    assert_eq!(run(&shared_steps, &shared, &mut s_shared), run(&orig_steps, &orig, &mut s_orig));
    assert_eq!(s_shared.derive_reads, 0, "untaken arm must never evaluate lazy derive");

    // 2. Taken `else` arm (cond=false, non-trapping): produces identical concatenated string.
    let mut s_orig = BranchScope { cond: false, trap_derive: false, derive_reads: 0 };
    let mut s_shared = BranchScope { cond: false, trap_derive: false, derive_reads: 0 };
    assert_eq!(run(&shared_steps, &shared, &mut s_shared), run(&orig_steps, &orig, &mut s_orig));
    assert_eq!(s_shared.derive_reads, 1);

    // 3. Taken `else` arm (cond=false, trapping): traps identically to unshared.
    let mut s_orig = BranchScope { cond: false, trap_derive: true, derive_reads: 0 };
    let mut s_shared = BranchScope { cond: false, trap_derive: true, derive_reads: 0 };
    assert!(run(&orig_steps, &orig, &mut s_orig).is_err());
    assert!(run(&shared_steps, &shared, &mut s_shared).is_err());
    assert_eq!(s_shared.derive_reads, 1);
}

#[test]
fn action_subexpr_sharing_preserves_write_targets_command_order_and_params() {
    use exact_plan::{asm::Asm, builder::PlanBuilder, TypeKind};
    let mut b = PlanBuilder::new(0, 0);
    let num_ty = b.primitive(TypeKind::Number);
    let str_ty = b.primitive(TypeKind::String);
    let s_zero = b.str("action-zero-long-payload-");
    let s_pos = b.str("action-pos-long-payload-");
    let s_end = b.str("-action-suffix");
    let cmd_name = b.str("notify");

    let mut slots = Vec::new();
    let mut actions = Vec::new();
    for i in 0..4usize {
        let init = b.constant(&Value::str(""));
        let target = b.slot(&format!("dst{i}"), str_ty, init);
        slots.push(target);

        // Action with event param p0 (number): computes a >48B pure string RHS, writes `dst{i}`,
        // then emits `Command("notify", 0)` — write target & command must stay in place.
        let mut asm = Asm::new();
        let else_lbl = asm.label();
        let end_lbl = asm.label();
        asm.load_param(0);
        asm.simple(Opcode::BindLocal);
        asm.load_local(0);
        asm.number(0.0);
        asm.simple(Opcode::Eq);
        asm.jump_if_false(else_lbl);
        asm.str(s_zero);
        asm.jump(end_lbl);
        asm.place(else_lbl);
        asm.str(s_pos);
        asm.place(end_lbl);
        asm.str(s_end);
        asm.simple(Opcode::Concat);
        asm.str(s_zero);
        asm.simple(Opcode::Concat);
        asm.str(s_pos);
        asm.simple(Opcode::Concat);
        asm.simple(Opcode::DropLocal);
        asm.store_slot(target);
        asm.command(cmd_name, 0);
        asm.simple(Opcode::Unit);
        let code = b.code(asm);
        actions.push(b.action(&format!("act{i}"), &[("p", num_ty)], &[target], code));
    }

    let orig = b.finish().unwrap();
    let mut shared = orig.clone();
    let r2 = shared.share_all_code();
    assert_eq!(r2.functions_added, 1, "expected 1 shared pure RHS function across 4 actions");
    assert_eq!(r2.bodies_rewritten, 4);
    assert!(r2.pool_bytes_after < r2.pool_bytes_before);
    shared.validate().unwrap();
    let rt = Plan::decode(&shared.encode()).unwrap();
    rt.validate().unwrap();
    assert_eq!(rt.structure(), shared.structure());

    #[derive(Default, PartialEq, Debug)]
    struct ActionLog { param: f64, events: Vec<String> }
    impl Scope for ActionLog {
        fn executable(&self, _: u32) -> Option<std::rc::Rc<[exact_core_eval::Step]>> { None }
        fn cut(&self, region: Option<u32>) -> Option<u16> { region.is_none().then_some(0) }
        fn slot(&mut self, _: SlotsId, _: usize) -> Result<Value, Trap> { Ok(Value::Unit) }
        fn param(&self, index: u16, _pc: usize) -> Result<Value, Trap> {
            assert_eq!(index, 0);
            Ok(Value::Number(self.param))
        }
        fn store(&mut self, slot: SlotsId, value: Value, _pc: usize) -> Result<(), Trap> {
            self.events.push(format!("store:{}:{:?}", slot.0, value));
            Ok(())
        }
        fn command(&mut self, name: exact_plan::StrId, args: Vec<Value>, _pc: usize) -> Result<(), Trap> {
            self.events.push(format!("cmd:{}:{}", name.0, args.len()));
            Ok(())
        }
    }

    for (idx, &act) in actions.iter().enumerate() {
        for p in [0.0, 5.0] {
            let mut log_orig = ActionLog { param: p, events: Vec::new() };
            let mut log_shared = ActionLog { param: p, events: Vec::new() };
            let res_orig = run(&lower(orig.code(orig.action(act).body)).unwrap(), &orig, &mut log_orig);
            let res_shared = run(&lower(shared.code(shared.action(act).body)).unwrap(), &shared, &mut log_shared);
            assert_eq!(res_shared, res_orig);
            assert_eq!(log_shared, log_orig, "action {idx} param={p} write/command sequence must match");
            assert_eq!(log_shared.events.len(), 2);
            assert!(log_shared.events[0].starts_with(&format!("store:{}:", slots[idx].0)));
            assert!(log_shared.events[1].starts_with("cmd:"));
        }
    }
}
