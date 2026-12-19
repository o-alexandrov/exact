//! A native document is proved from a cold SSR snapshot and navigate action probe.
use crate::plan::Plan;
use exact_core_engine::DevStyleSnapshot;
use exact_core_eval::{lower as lower_eval, run as eval_run, Scope, Step, Trap};
use exact_kernel_style::PropId;
use exact_plan::{EventKind, Opcode, RenderPolicy, SlotsId, StrId, Value};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Proof {
    Static,
    NotCandidate,
    Refused(Reason),
}

impl Proof {
    pub(crate) fn is_static(&self) -> bool {
        matches!(self, Self::Static)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct NodeLocation {
    pub(crate) node: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) line: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) column: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum SlotReason {
    Owner,
    Persist,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum LinkEffect {
    Request,
    Command,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(crate) enum Reason {
    Resource {
        resource: String,
    },
    Mutation {
        mutation: String,
    },
    Slot {
        slot: String,
        why: SlotReason,
    },
    Timer {
        #[serde(skip_serializing_if = "Option::is_none")]
        task: Option<String>,
    },
    PendingRequest {
        #[serde(skip_serializing_if = "Option::is_none")]
        resource: Option<String>,
    },
    StateBinding {
        #[serde(flatten)]
        location: NodeLocation,
        slot: String,
    },
    UrlInputBinding {
        #[serde(flatten)]
        location: NodeLocation,
        input: &'static str,
    },
    Handler {
        #[serde(flatten)]
        location: NodeLocation,
        action: String,
    },
    LinkEffect {
        target: String,
        effect: LinkEffect,
    },
    LinkSlotWrite {
        target: String,
        slot: String,
    },
    LinkFailed {
        target: String,
    },
    BootFailed,
    UnmappedNode,
    MissingOwner {
        node: u32,
    },
    Unproved {
        why: &'static str,
    },
}

/// Route-invariant facts computed once per plan for `native_route::prove`.
pub(crate) struct PlanFacts {
    /// Persisted slots and any slot whose initializer transitively reads one.
    pub(crate) persisted: BTreeSet<u32>,
    /// Slot ids that back a mutation (`plan.mutations[i].slot`).
    pub(crate) mutation_slots: BTreeMap<u32, String>,
    /// Slots written by root-level post-boot actions (module events, tools, sequences, timers).
    pub(crate) boot_written: BTreeSet<u32>,
    /// Root-level actions already processed into `boot_written`.
    pub(crate) boot_actions: BTreeSet<u32>,
    /// Mutations already processed into `boot_written`.
    pub(crate) boot_sent_mutations: BTreeSet<u32>,
    /// First resource or timer input that reads a persisted slot, if any.
    pub(crate) persisted_root_refusal: Option<Reason>,
    /// Redirect `from_pattern` strings for O(1) per-route lookup.
    pub(crate) redirect_from: HashSet<String>,
    /// Route guards grouped by route index.
    pub(crate) guards_by_route: BTreeMap<usize, Vec<exact_plan::Code>>,
    /// Earliest unconditional non-change timer, if any (only safe to short-circuit before boot
    /// when no gated timer can beat its interval).
    pub(crate) unconditional_timer: Option<Option<String>>,
    pub(crate) has_gated_timer: bool,
    /// First resource with an empty gate (always active on every route).
    pub(crate) unconditional_resource: Option<String>,
}

/// What region splitting did to each document's script: the query shells it wrote, by the
/// document each came from, and the documents left with none.
#[derive(Default)]
pub(crate) struct SplitOutcome {
    pub shells: Vec<(String, String)>,
    pub stripped: BTreeSet<String>,
    /// The cold documents that carry a region boot, whose policies are read once each is final.
    pub scripted: Vec<String>,
    pub verified_template_modules: bool,
}

pub(crate) struct RouteRecord {
    url: String,
    file: String,
    proof: Option<Proof>,
    skip_why: Option<&'static str>,
    activation_script: bool,
    shape_script: bool,
    fixed_script: bool,
}

impl RouteRecord {
    pub(crate) fn new(
        url: String,
        file: String,
        proof: Option<Proof>,
        route_draws: bool,
        window_mode: bool,
        page: &crate::projection::Page,
        has_viewport_script: bool,
    ) -> Self {
        let skip_why = proof.is_none().then_some(()).and_then(|()| {
            route_draws
                .then_some("route draws")
                .or_else(|| window_mode.then_some("window mode"))
        });
        Self {
            url,
            file,
            proof,
            skip_why,
            activation_script: !page.activation.is_empty(),
            shape_script: !page.shape_data.is_empty(),
            fixed_script: page.has_inline_script
                || !page.request_head.html.is_empty()
                || page.host_head.contains("<script")
                || has_viewport_script,
        }
    }
}

fn candidate_route(plan: &Plan, url: &str) -> Option<usize> {
    if plan.router.is_none() {
        return None;
    }
    let selected = plan
        .route_pattern(url)
        .or_else(|| plan.route_index().fallback())?;
    let row = &plan.routes[selected];
    (crate::static_pages::is_static_pages_route(plan, row)
        || row.render == RenderPolicy::Build && !plan.str(row.pattern).contains(':'))
    .then_some(selected)
}

fn is_candidate(plan: &Plan, url: &str) -> bool {
    candidate_route(plan, url).is_some()
}

fn node_location(site: exact_plan::NodesId, map: &contract::SourceMap, app: &Path) -> NodeLocation {
    match map.node(site.0 as usize) {
        Some((path, (first, _))) => NodeLocation {
            node: site.0,
            file: path
                .strip_prefix(app)
                .ok()
                .map(|p| p.to_string_lossy().into_owned()),
            line: Some(first.line),
            column: Some(first.col),
        },
        None => NodeLocation {
            node: site.0,
            file: None,
            line: None,
            column: None,
        },
    }
}

fn authored_name(name: &str) -> String {
    name.split_once('#').map_or(name, |(name, _)| name).into()
}

fn persist_tainted_slots(plan: &Plan) -> BTreeSet<u32> {
    let mut tainted: BTreeSet<u32> = plan
        .slots
        .iter()
        .enumerate()
        .filter(|(_, s)| s.persist)
        .map(|(i, _)| i as u32)
        .collect();
    if tainted.is_empty() {
        return tainted;
    }
    loop {
        let before = tainted.len();
        for (i, slot) in plan.slots.iter().enumerate() {
            if !tainted.contains(&(i as u32))
                && crate::active::access(plan, slot.init, Opcode::LoadSlot)
                    .iter()
                    .any(|id| tainted.contains(id))
            {
                tainted.insert(i as u32);
            }
        }
        if tainted.len() == before {
            break;
        }
    }
    tainted
}

fn first_resource_read(plan: &Plan, code: exact_plan::Code) -> Option<u32> {
    crate::active::walk(plan, vec![code])
        .into_iter()
        .find_map(|i| {
            matches!(
                i.op,
                Opcode::LoadResource
                    | Opcode::PendingResource
                    | Opcode::FailedResource
                    | Opcode::FailureResource
                    | Opcode::CurrentResource
                    | Opcode::HasMoreResource
                    | Opcode::CappedResource
                    | Opcode::PendingMoreResource
                    | Opcode::FailedMoreResource
                    | Opcode::FailureMoreResource
            )
            .then_some(i.args[0] as u32)
        })
}

fn first_mutation_read(plan: &Plan, code: exact_plan::Code) -> Option<u32> {
    crate::active::walk(plan, vec![code])
        .into_iter()
        .find_map(|i| {
            matches!(
                i.op,
                Opcode::PendingMutation | Opcode::FailedMutation | Opcode::FailureMutation
            )
            .then_some(i.args[0] as u32)
        })
}

fn expr_may_change_post_boot(
    plan: &Plan,
    code: exact_plan::Code,
    persisted: &BTreeSet<u32>,
    written: &BTreeSet<u32>,
    mutation_slots: &BTreeMap<u32, String>,
) -> bool {
    first_resource_read(plan, code).is_some()
        || first_mutation_read(plan, code).is_some()
        || crate::url_inputs::reads(plan, code, false).is_some()
        || crate::active::access(plan, code, Opcode::LoadSlot)
            .into_iter()
            .filter(|&id| plan.router != Some(exact_plan::SlotsId(id)))
            .any(|slot| {
                let row = &plan.slots[slot as usize];
                row.owner.is_some()
                    || row.persist
                    || persisted.contains(&slot)
                    || written.contains(&slot)
                    || mutation_slots.contains_key(&slot)
            })
}

fn expand_post_boot_written_slots(
    plan: &Plan,
    persisted: &BTreeSet<u32>,
    mutation_slots: &BTreeMap<u32, String>,
    actions: &mut BTreeSet<u32>,
    written: &mut BTreeSet<u32>,
    sent_mutations: &mut BTreeSet<u32>,
    visited_actions: &mut BTreeSet<u32>,
    pending_actions: &mut Vec<u32>,
) {
    loop {
        let before = (actions.len(), written.len(), sent_mutations.len());
        while let Some(aid) = pending_actions.pop() {
            if !visited_actions.insert(aid) {
                continue;
            }
            let action = &plan.actions[aid as usize];
            for w in action.writes.iter() {
                written.insert(plan.write(w).slot.0);
            }
            for ins in crate::active::walk(plan, vec![action.body]) {
                if ins.op == Opcode::Send {
                    let mid = ins.args[0] as u32;
                    if sent_mutations.insert(mid) {
                        let m = &plan.mutations[mid as usize];
                        written.insert(m.slot.0);
                        if let Some(then) = m.then {
                            if actions.insert(then.0) {
                                pending_actions.push(then.0);
                            }
                        }
                    }
                }
            }
        }
        for t in &plan.timers {
            if actions.contains(&t.action.0) {
                continue;
            }
            if t.gate.len == 0
                || expr_may_change_post_boot(plan, t.gate, persisted, written, mutation_slots)
                || (t.change
                    && expr_may_change_post_boot(plan, t.key, persisted, written, mutation_slots))
            {
                if actions.insert(t.action.0) {
                    pending_actions.push(t.action.0);
                }
            }
        }
        if (actions.len(), written.len(), sent_mutations.len()) == before {
            break;
        }
    }
}

fn post_boot_written_slots_for_route<'a>(
    plan: &Plan,
    visible_sites: &BTreeSet<exact_plan::NodesId>,
    facts: &'a PlanFacts,
) -> std::borrow::Cow<'a, BTreeSet<u32>> {
    let mut pending = Vec::new();
    for &site in visible_sites {
        for id in plan.node(site).handlers.iter() {
            let h = plan.handler(id);
            if h.event != EventKind::Navigate && !facts.boot_actions.contains(&h.action.0) {
                pending.push(h.action.0);
            }
        }
    }
    if pending.is_empty() {
        return std::borrow::Cow::Borrowed(&facts.boot_written);
    }
    let mut actions = facts.boot_actions.clone();
    let mut visited = facts.boot_actions.clone();
    let mut written = facts.boot_written.clone();
    let mut sent_mutations = facts.boot_sent_mutations.clone();
    let mut dedup_pending = Vec::with_capacity(pending.len());
    for aid in pending {
        if actions.insert(aid) {
            dedup_pending.push(aid);
        }
    }
    expand_post_boot_written_slots(
        plan,
        &facts.persisted,
        &facts.mutation_slots,
        &mut actions,
        &mut written,
        &mut sent_mutations,
        &mut visited,
        &mut dedup_pending,
    );
    std::borrow::Cow::Owned(written)
}

fn plan_facts<'a>(plan: &'a Plan<'_>) -> &'a PlanFacts {
    plan.facts.native_route_facts.get_or_init(|| {
        let persisted = persist_tainted_slots(plan);
        let mut mutation_slots = BTreeMap::new();
        for m in &plan.mutations {
            mutation_slots
                .entry(m.slot.0)
                .or_insert_with(|| authored_name(plan.str(m.name)));
        }
        let mut boot_actions = BTreeSet::new();
        boot_actions.extend(plan.module_events.iter().map(|e| e.action.0));
        boot_actions.extend(plan.tools.iter().map(|t| t.action.0));
        boot_actions.extend(plan.sequences.iter().filter_map(|s| s.ended).map(|a| a.0));
        let mut boot_written = BTreeSet::new();
        let mut boot_sent_mutations = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut pending: Vec<u32> = boot_actions.iter().copied().collect();
        expand_post_boot_written_slots(
            plan,
            &persisted,
            &mutation_slots,
            &mut boot_actions,
            &mut boot_written,
            &mut boot_sent_mutations,
            &mut visited,
            &mut pending,
        );
        let mut persisted_root_refusal = None;
        if !persisted.is_empty() {
            'root_persist: {
                for r in &plan.resources {
                    for code in crate::active::resource_inputs(plan, r) {
                        if let Some(slot) = crate::active::access(plan, code, Opcode::LoadSlot)
                            .into_iter()
                            .find(|id| persisted.contains(id))
                        {
                            persisted_root_refusal = Some(Reason::Slot {
                                slot: authored_name(plan.str(plan.slots[slot as usize].name)),
                                why: SlotReason::Persist,
                            });
                            break 'root_persist;
                        }
                    }
                }
                for t in &plan.timers {
                    for code in [t.gate, t.key] {
                        if let Some(slot) = crate::active::access(plan, code, Opcode::LoadSlot)
                            .into_iter()
                            .find(|id| persisted.contains(id))
                        {
                            persisted_root_refusal = Some(Reason::Slot {
                                slot: authored_name(plan.str(plan.slots[slot as usize].name)),
                                why: SlotReason::Persist,
                            });
                            break 'root_persist;
                        }
                    }
                }
            }
        }
        let redirect_from = plan
            .redirects
            .iter()
            .map(|rd| plan.str(rd.from_pattern).to_string())
            .collect();
        let mut guards_by_route: BTreeMap<usize, Vec<exact_plan::Code>> = BTreeMap::new();
        for g in &plan.route_guards {
            guards_by_route
                .entry(g.route.0 as usize)
                .or_default()
                .push(g.predicate);
        }
        let mut best_timer: Option<(f64, String)> = None;
        let mut has_gated_timer = false;
        for timer in &plan.timers {
            if timer.change {
                continue;
            }
            if timer.gate.len != 0 {
                has_gated_timer = true;
                continue;
            }
            let due = f64::from(timer.interval_ms);
            let name = authored_name(plan.str(timer.name));
            if best_timer.as_ref().is_none_or(|(b, _)| due < *b) {
                best_timer = Some((due, name));
            }
        }
        let unconditional_timer = best_timer.map(|(_, name)| Some(name));
        let unconditional_resource = plan
            .resources
            .iter()
            .find(|r| r.gate.is_empty())
            .map(|r| authored_name(plan.str(r.name)));
        PlanFacts {
            persisted,
            mutation_slots,
            boot_written,
            boot_actions,
            boot_sent_mutations,
            persisted_root_refusal,
            redirect_from,
            guards_by_route,
            unconditional_timer,
            has_gated_timer,
            unconditional_resource,
        }
    })
}

fn check_expr_reason(
    plan: &Plan,
    code: exact_plan::Code,
    arm: Option<exact_plan::ArmsId>,
    persisted: &BTreeSet<u32>,
    written: &BTreeSet<u32>,
    mutation_slots: &BTreeMap<u32, String>,
    location: Option<NodeLocation>,
) -> Option<Reason> {
    let mut visiting = BTreeSet::new();
    check_expr_reason_inner(
        plan,
        code,
        arm,
        persisted,
        written,
        mutation_slots,
        location,
        &mut visiting,
    )
}

fn check_expr_reason_inner(
    plan: &Plan,
    code: exact_plan::Code,
    arm: Option<exact_plan::ArmsId>,
    persisted: &BTreeSet<u32>,
    written: &BTreeSet<u32>,
    mutation_slots: &BTreeMap<u32, String>,
    location: Option<NodeLocation>,
    visiting: &mut BTreeSet<u32>,
) -> Option<Reason> {
    if let Some(resource) = first_resource_read(plan, code) {
        return Some(Reason::Resource {
            resource: authored_name(plan.str(plan.resources[resource as usize].name)),
        });
    }
    if let Some(mutation) = first_mutation_read(plan, code) {
        return Some(Reason::Mutation {
            mutation: authored_name(plan.str(plan.mutations[mutation as usize].name)),
        });
    }
    for slot in crate::active::access(plan, code, Opcode::LoadSlot)
        .into_iter()
        .filter(|&id| plan.router != Some(exact_plan::SlotsId(id)))
    {
        if let Some(mutation) = mutation_slots.get(&slot) {
            return Some(Reason::Mutation {
                mutation: mutation.clone(),
            });
        }
        let row = &plan.slots[slot as usize];
        if row.owner.is_some() {
            return Some(Reason::Slot {
                slot: authored_name(plan.str(row.name)),
                why: SlotReason::Owner,
            });
        }
        if row.persist || persisted.contains(&slot) {
            return Some(Reason::Slot {
                slot: authored_name(plan.str(row.name)),
                why: SlotReason::Persist,
            });
        }
        if written.contains(&slot) {
            return Some(match location {
                Some(location) => Reason::StateBinding {
                    location,
                    slot: authored_name(plan.str(row.name)),
                },
                None => Reason::Unproved {
                    why: "dynamic region or guard state",
                },
            });
        }
        if visiting.insert(slot) {
            if let Some(reason) = check_expr_reason_inner(
                plan,
                row.init,
                None,
                persisted,
                written,
                mutation_slots,
                location.clone(),
                visiting,
            ) {
                return Some(reason);
            }
        }
    }
    if let Some(input) = crate::url_inputs::reads_in(plan, code, arm, false) {
        return Some(match location {
            Some(location) => Reason::UrlInputBinding { location, input },
            None => Reason::Unproved {
                why: "dynamic region or guard url input",
            },
        });
    }
    None
}

fn active_timer_task(plan: &Plan, snap: &DevStyleSnapshot) -> Option<Option<String>> {
    let mut best: Option<(f64, String)> = None;
    for timer in &plan.timers {
        if timer.change {
            continue;
        }
        let gate_ok =
            timer.gate.len == 0 || matches!(snap.eval_root(timer.gate), Ok(Value::Bool(true)));
        if !gate_ok {
            continue;
        }
        let due = f64::from(timer.interval_ms);
        let name = authored_name(plan.str(timer.name));
        if best.as_ref().is_none_or(|(b, _)| due < *b) {
            best = Some((due, name));
        }
    }
    best.map(|(_, name)| Some(name))
}

struct NavigateProbe<'a> {
    plan: &'a exact_plan::Plan,
    routes: Option<&'a exact_core_route::Routes>,
    slots: Vec<Value>,
    param: Value,
    sent: bool,
    commanded: bool,
}

impl Scope for NavigateProbe<'_> {
    fn routes(&self) -> Option<&exact_core_route::Routes> {
        self.routes
    }
    fn slot(&mut self, slot: SlotsId, pc: usize) -> Result<Value, Trap> {
        self.slots
            .get(slot.0 as usize)
            .cloned()
            .ok_or(Trap::Malformed { pc })
    }
    fn store(&mut self, slot: SlotsId, value: Value, pc: usize) -> Result<(), Trap> {
        let Some(cell) = self.slots.get_mut(slot.0 as usize) else {
            return Err(Trap::WriteNotDeclared { pc, slot: slot.0 });
        };
        *cell = value;
        Ok(())
    }
    fn derive(&mut self, index: u32, pc: usize) -> Result<Value, Trap> {
        let body = self
            .plan
            .derives
            .get(index as usize)
            .ok_or(Trap::Malformed { pc })?
            .body;
        let steps = lower_eval(self.plan.code(body)).map_err(|_| Trap::Malformed { pc })?;
        eval_run(&steps, self.plan, self)
    }
    fn executable(&self, id: u32) -> Option<std::rc::Rc<[Step]>> {
        let body = self.plan.derives.get(id as usize)?.body;
        lower_eval(self.plan.code(body)).ok().map(std::rc::Rc::from)
    }
    fn cut(&self, _region: Option<u32>) -> Option<u16> {
        Some(0)
    }
    fn param(&self, index: u16, pc: usize) -> Result<Value, Trap> {
        if index == 0 {
            Ok(self.param.clone())
        } else {
            Err(Trap::BadParam { pc, index })
        }
    }
    fn send(
        &mut self,
        _index: usize,
        _source: StrId,
        _args: Vec<Value>,
        _pc: usize,
    ) -> Result<(), Trap> {
        self.sent = true;
        Ok(())
    }
    fn command(&mut self, _name: StrId, _args: Vec<Value>, _pc: usize) -> Result<(), Trap> {
        self.commanded = true;
        Ok(())
    }
}

pub(crate) fn prove(
    plan: &Plan,
    map: &contract::SourceMap,
    app: &Path,
    url: &str,
    booted: Option<&DevStyleSnapshot>,
) -> Proof {
    let Some(selected_route) = candidate_route(plan, url) else {
        return Proof::NotCandidate;
    };
    let facts = plan_facts(plan);
    if facts.redirect_from.contains(url) {
        return Proof::Refused(Reason::Unproved {
            why: "route redirect",
        });
    }
    if let Some(guards) = facts.guards_by_route.get(&selected_route) {
        for &predicate in guards {
            if let Some(reason) = check_expr_reason(
                plan,
                predicate,
                None,
                &facts.persisted,
                &facts.boot_written,
                &facts.mutation_slots,
                None,
            ) {
                return Proof::Refused(reason);
            }
        }
    }
    if let Some(reason) = &facts.persisted_root_refusal {
        return Proof::Refused(reason.clone());
    }
    if !facts.has_gated_timer {
        if let Some(task) = &facts.unconditional_timer {
            return Proof::Refused(Reason::Timer { task: task.clone() });
        }
        if let Some(resource) = &facts.unconditional_resource {
            return Proof::Refused(Reason::PendingRequest {
                resource: Some(resource.clone()),
            });
        }
    }
    let owned_runner;
    let runner = match booted {
        Some(existing) => existing,
        None => match plan.boot(url) {
            Ok(r) => {
                owned_runner = r;
                &owned_runner
            }
            Err(_) => return Proof::Refused(Reason::BootFailed),
        },
    };
    if let Some(task) = active_timer_task(plan, &runner) {
        return Proof::Refused(Reason::Timer { task });
    }
    for r in &plan.resources {
        let active = r.gate.is_empty()
            || r.gate
                .iter()
                .all(|id| !matches!(runner.eval_root(plan.arg(id).expr), Ok(Value::Bool(false))));
        if active {
            return Proof::Refused(Reason::PendingRequest {
                resource: Some(authored_name(plan.str(r.name))),
            });
        }
    }
    let (mut owners, mut targets) = (BTreeSet::new(), BTreeSet::new());
    let (mut visible_sites, mut active_arms) = (BTreeSet::new(), BTreeSet::new());
    let list = crate::routes::split::selected(plan)
        .then(|| crate::routes::split::cold_root(plan, runner))
        .flatten();
    let visible_nodes = runner.visible_views(|id, props| {
        list.as_deref().is_some_and(|key| {
            props.str(PropId::NavigationKey) == Some(key)
                && runner.view_site(id).is_some_and(|site| {
                    crate::routes::split::width(plan, site.0 as usize).is_some()
                })
        })
    });
    for &id in &visible_nodes {
        let Some(site) = runner.view_site(id) else {
            return Proof::Refused(Reason::UnmappedNode);
        };
        visible_sites.insert(site);
        if let Some(arm) = plan.node(site).arm {
            active_arms.insert(arm);
        }
    }
    let written = post_boot_written_slots_for_route(plan, &visible_sites, facts);
    for id in visible_nodes {
        let site = runner.view_site(id).unwrap();
        let row = plan.node(site);
        let node = runner.view_node(id).unwrap();
        let arm = crate::projection::enclosing_arm(plan, site);
        for binding in row.bindings.iter().map(|b| plan.binding(b)) {
            if let Some(reason) = check_expr_reason(
                plan,
                binding.expr,
                arm,
                &facts.persisted,
                written.as_ref(),
                &facts.mutation_slots,
                Some(node_location(site, map, app)),
            ) {
                return Proof::Refused(reason);
            }
        }
        for handler in row.handlers.iter().map(|h| plan.handler(h)) {
            if handler.event == EventKind::Navigate {
                owners.insert(site.0);
            } else if !crate::snapshot::navigation(
                plan,
                site,
                node.props.str(PropId::Href).is_some(),
            ) {
                return Proof::Refused(Reason::Handler {
                    location: node_location(site, map, app),
                    action: authored_name(plan.str(plan.action(handler.action).name)),
                });
            }
        }
        if let Some(href) = node.props.str(PropId::Href) {
            let target = href.split('#').next().unwrap();
            if target.starts_with('/') && !target.starts_with("//") {
                targets.insert(target.to_string());
            }
        }
    }
    for region in &plan.regions {
        if region
            .parent
            .is_none_or(|parent| visible_sites.contains(&parent))
            && region.arm.is_none_or(|arm| active_arms.contains(&arm))
        {
            let location = region.parent.map(|site| node_location(site, map, app));
            let arm = crate::projection::enclosing_region_arm(plan, region);
            for code in [region.subject, region.key] {
                if let Some(reason) = check_expr_reason(
                    plan,
                    code,
                    arm,
                    &facts.persisted,
                    written.as_ref(),
                    &facts.mutation_slots,
                    location.clone(),
                )
                {
                    return Proof::Refused(reason);
                }
            }
        }
    }
    let initial_slots: Vec<Value> = plan
        .slots
        .iter()
        .map(|s| {
            runner
                .slot(plan.str(s.name))
                .cloned()
                .unwrap_or(Value::Unit)
        })
        .collect();
    let initial = plan
        .slots
        .iter()
        .enumerate()
        .filter(|(i, _)| plan.router != Some(exact_plan::SlotsId(*i as u32)))
        .map(|(i, s)| (i, plan.str(s.name), initial_slots[i].clone()))
        .collect::<Vec<_>>();
    let routes = plan.evaluation_router().ok().flatten();
    for owner in owners {
        let Some(handler) = plan
            .node(exact_plan::NodesId(owner))
            .handlers
            .iter()
            .map(|h| plan.handler(h))
            .find(|h| h.event == EventKind::Navigate)
        else {
            return Proof::Refused(Reason::MissingOwner { node: owner });
        };
        let action = plan.action(handler.action);
        let Ok(steps) = lower_eval(plan.code(action.body)) else {
            return Proof::Refused(Reason::BootFailed);
        };
        for target in &targets {
            let mut probe = NavigateProbe {
                plan,
                routes: routes.as_deref(),
                slots: initial_slots.clone(),
                param: Value::str(target),
                sent: false,
                commanded: false,
            };
            if eval_run(&steps, plan, &mut probe).is_err() {
                return Proof::Refused(Reason::LinkFailed {
                    target: target.clone(),
                });
            }
            if probe.sent {
                return Proof::Refused(Reason::LinkEffect {
                    target: target.clone(),
                    effect: LinkEffect::Request,
                });
            }
            if probe.commanded {
                return Proof::Refused(Reason::LinkEffect {
                    target: target.clone(),
                    effect: LinkEffect::Command,
                });
            }
            if let Some((_, name, _)) = initial
                .iter()
                .find(|(i, _, value)| probe.slots.get(*i) != Some(value))
            {
                return Proof::Refused(Reason::LinkSlotWrite {
                    target: target.clone(),
                    slot: authored_name(name),
                });
            }
        }
    }
    Proof::Static
}

pub(crate) fn settle_reasons(
    plan: &Plan,
    map: &contract::SourceMap,
    app: &Path,
    records: Vec<RouteRecord>,
    split: &SplitOutcome,
    tab_scripted: &BTreeSet<String>,
    literal_regions: bool,
) -> BTreeMap<String, Reason> {
    let mut reasons = BTreeMap::new();
    for record in records {
        if !is_candidate(plan, &record.url) {
            continue;
        }
        let stripped = split.stripped.contains(&record.file);
        let file_scripted = record.fixed_script
            || tab_scripted.contains(&record.file)
            || (record.activation_script && !stripped)
            || (record.shape_script && !(literal_regions && stripped));
        let mut targets = Vec::new();
        if file_scripted {
            targets.push(record.file.clone());
        }
        for (source, shell) in &split.shells {
            if *source == record.file {
                targets.push(shell.clone());
            }
        }
        if targets.is_empty() {
            continue;
        }
        let reason = match record.proof {
            Some(Proof::Refused(reason)) => reason,
            Some(Proof::Static) => Reason::Unproved {
                why: if tab_scripted.contains(&record.file) {
                    "tab keys helper script"
                } else {
                    "document helper script"
                },
            },
            Some(Proof::NotCandidate) => continue,
            None => {
                if let Some(why) = record.skip_why {
                    Reason::Unproved { why }
                } else {
                    match prove(plan, map, app, &record.url, None) {
                        Proof::Refused(reason) => reason,
                        Proof::Static => Reason::Unproved {
                            why: "scalar publisher kept script",
                        },
                        Proof::NotCandidate => continue,
                    }
                }
            }
        };
        for target in targets {
            reasons.insert(target, reason.clone());
        }
    }
    reasons
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projection_classifies_static_routes_without_decoding_pages_again() {
        let entry = Path::new("../apps/web-fixture/static-blog/app.contract");
        let (raw, _) = contract::compile_path_mapped(entry).unwrap();
        let plan = Plan::new(&raw);
        plan.route_table();
        // Keep the checked route table but remove the encoded list to catch a second decode.
        let mut booted = raw.clone();
        booted.routes[1].pages_args.len = 0;
        let projected = Plan::for_projection(&plan, &booted);
        assert!(crate::static_pages::has_static_pages(&projected));
        assert!(is_candidate(&projected, "/articles/layout-solvers"));
    }

    #[test]
    fn persisted_slot_and_parameterized_build_route_report_exact_outcomes() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("app.contract");
        std::fs::write(
            &entry,
            "routes nav\n  a \"/\" render=build\n  item \"/items/:id\"\n  notfound render=build\ncomponent Routes\n  state prefs = 0 persist\n  view\n    column\n      if top(nav).name == \"a\"\n        text \"Static\"\n      if top(nav).name == \"item\"\n        text `${prefs}`\n",
        )
        .unwrap();
        let (mut raw, map) = contract::compile_path_mapped(&entry).unwrap();
        // Parameterized route stays non-candidate even if marked RenderPolicy::Build.
        raw.routes[1].render = RenderPolicy::Build;
        let plan = Plan::new(&raw);
        assert_eq!(
            prove(&plan, &map, dir.path(), "/items/1", None),
            Proof::NotCandidate
        );
        assert_eq!(prove(&plan, &map, dir.path(), "/", None), Proof::Static);
        assert!(!is_candidate(&plan, "/items/1"));
        assert!(is_candidate(&plan, "/"));

        // When the static route visibly reads a persisted slot, it refuses with Slot::Persist.
        let reading = dir.path().join("reading.contract");
        std::fs::write(
            &reading,
            "routes nav\n  a \"/\" render=build\n  notfound render=build\ncomponent Routes\n  state prefs = 0 persist\n  view\n    column\n      if top(nav).name == \"a\"\n        if prefs > 0\n          text \"Returning\"\n        text \"Static\"\n",
        )
        .unwrap();
        let (raw_reading, map_reading) = contract::compile_path_mapped(&reading).unwrap();
        let plan_reading = Plan::new(&raw_reading);
        assert_eq!(
            prove(&plan_reading, &map_reading, dir.path(), "/", None),
            Proof::Refused(Reason::Slot {
                slot: "prefs".into(),
                why: SlotReason::Persist,
            })
        );
    }

    #[test]
    fn prove_checks_route_candidacy_and_per_route_resources() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("app.contract");
        std::fs::write(
            &entry,
            "type Item = {\n  title: string,\n}\nsource readItem() -> Item:\n  url \"https://example.test/item\"\nroutes nav:\n  home \"/\"\n  about \"/about\" render=build\ncomponent Routes:\n  resource item = readItem() when top(nav).name == \"home\" as shape Item else empty()\n  view:\n    column:\n      if top(nav).name == \"home\":\n        text item.title\n      if top(nav).name == \"about\":\n        text \"About\"\n",
        )
        .unwrap();
        let (raw, map) = contract::compile_path_mapped(&entry).unwrap();
        let plan = Plan::new(&raw);
        for (url, expected) in [
            ("/", Proof::NotCandidate),
            ("/unmatched", Proof::NotCandidate),
            ("/about", Proof::Static),
        ] {
            assert_eq!(is_candidate(&plan, url), expected == Proof::Static, "{url}");
            assert_eq!(prove(&plan, &map, dir.path(), url, None), expected, "{url}");
        }
    }
}
