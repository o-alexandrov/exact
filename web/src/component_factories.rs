//! Top-level ES component factory emission for `component_defs`/`component_uses`
//! (`LLP 1243.002` D3).
//!
//! Each compiled-once `component_defs` entry lowers once to a sibling top-level factory
//! `function _c<def_id>(k,$p){...}` inside `ViewFunctions`, and each `component_uses` site
//! emits one compact call `..._c<def_id>(<use_key>,[arg0,arg1,...])` interleaved by `order`.
//!
//! - Appends the JSON step `["u",<use>]` to a qualified path, or `:u<use>` otherwise, matching
//!   `web/src/resource.rs` and `web/src/route-instances.js`.
//! - A repeated fill replaces the component step with its slot site. Its row keys stay in
//!   order and the last component step still names the caller.
//! - Supports dynamic numeric/length/px/color/text/prop bindings fed by component value props
//!   (`$p[idx]`) and def-local derives.

use crate::control::submit;
use crate::control_emission::{choose, pick};
use crate::events::Template;
use crate::{
    census::Census,
    expr::{self, Scope},
    plan::Plan,
    projection::styles::{css_name, disposition, Disposition, Printer},
    resource::quote,
    routes::InstanceSlots,
    visit_writes::finite_writes,
};
use exact_core_engine::style_snapshot::SsrOccurrence;
use exact_kernel_style::StyleId;
use exact_plan::{BindingsRow, ComponentUsesId, DerivesId, Opcode, TypeKind};

enum ParallelWork {
    Def(usize),
    Arm(exact_plan::ArmsId),
}

struct CachedPreemitItem {
    facts: crate::plan::ViewWorkerDelta,
    view_fns: crate::shapes::ViewFunctions,
    mode_css: std::collections::BTreeMap<(String, usize), String>,
    list_windows: crate::list_window::Selection,
    root_height: bool,
    local_insets: u32,
    sides: crate::projection::styles::Sides,
    delta: crate::census::WorkerCensusDelta,
    arm_body: Option<String>,
}

const DEV_PREEMIT_CACHE_MAX_ENTRIES: usize = 4096;

#[derive(Default)]
struct DevPreemitCache {
    entries: std::collections::HashMap<[u8; 32], (u64, std::sync::Arc<CachedPreemitItem>)>,
    generation: u64,
}

impl DevPreemitCache {
    fn bump_generation(&mut self) -> u64 {
        self.generation = self.generation.wrapping_add(1);
        self.generation
    }

    fn get_and_touch(&mut self, key: &[u8; 32], epoch: u64) -> Option<std::sync::Arc<CachedPreemitItem>> {
        let (last_epoch, item) = self.entries.get_mut(key)?;
        *last_epoch = epoch;
        Some(std::sync::Arc::clone(item))
    }

    fn insert_batch(&mut self, items: impl IntoIterator<Item = ([u8; 32], std::sync::Arc<CachedPreemitItem>)>, epoch: u64) {
        for (key, item) in items {
            self.entries.insert(key, (epoch, item));
        }
        if self.entries.len() > DEV_PREEMIT_CACHE_MAX_ENTRIES {
            let target = DEV_PREEMIT_CACHE_MAX_ENTRIES - DEV_PREEMIT_CACHE_MAX_ENTRIES / 4;
            let mut ages: Vec<(u64, [u8; 32])> = self
                .entries
                .iter()
                .filter(|(_, (g, _))| *g != epoch)
                .map(|(&k, &(g, _))| (g, k))
                .collect();
            let excess = self.entries.len().saturating_sub(target);
            if excess > 0 && !ages.is_empty() {
                let drop_n = excess.min(ages.len());
                if drop_n < ages.len() {
                    ages.select_nth_unstable_by_key(drop_n, |&(g, _)| g);
                }
                for &(_, k) in &ages[..drop_n] {
                    self.entries.remove(&k);
                }
            }
        }
    }
}

fn dev_preemit_cache() -> &'static std::sync::Mutex<DevPreemitCache> {
    static CACHE: std::sync::OnceLock<std::sync::Mutex<DevPreemitCache>> =
        std::sync::OnceLock::new();
    CACHE.get_or_init(|| std::sync::Mutex::new(DevPreemitCache::default()))
}

fn hash_code_deep(
    plan: &Plan,
    code: exact_plan::Code,
    seen_derives: &mut std::collections::HashSet<u32>,
    seen_actions: &mut std::collections::HashSet<u32>,
    h: &mut sha2::Sha256,
) {
    use sha2::Digest;
    let bytes = plan.code(code);
    h.update((bytes.len() as u32).to_le_bytes());
    h.update(bytes);
    for ins in exact_plan::bytecode::instructions(bytes).flatten() {
        match ins.op {
            Opcode::Str => {
                if let Some(s) = plan.strings.get(ins.args[0] as usize) {
                    h.update(b"S");
                    h.update((s.len() as u32).to_le_bytes());
                    h.update(s.as_bytes());
                }
            }
            Opcode::LoadDerive | Opcode::CallFn => {
                let id = ins.args[0] as u32;
                h.update(b"D");
                h.update(id.to_le_bytes());
                if seen_derives.insert(id) {
                    if let Some(d) = plan.derives.get(id as usize) {
                        h.update(d.name.0.to_le_bytes());
                        h.update(plan.str(d.name).as_bytes());
                        hash_code_deep(plan, d.body, seen_derives, seen_actions, h);
                    }
                }
            }
            Opcode::LoadSlot | Opcode::StoreSlot => {
                let id = ins.args[0] as usize;
                if let Some(s) = plan.slots.get(id) {
                    h.update(b"L");
                    h.update((id as u32).to_le_bytes());
                    h.update(plan.str(s.name).as_bytes());
                    h.update(s.ty.0.to_le_bytes());
                    h.update(s.owner.map_or(u32::MAX, |a| a.0).to_le_bytes());
                    hash_code_deep(plan, s.init, seen_derives, seen_actions, h);
                }
            }
            Opcode::Record => {
                let id = ins.args[0] as u32;
                if let Some(ty) = plan.types.get(id as usize) {
                    h.update(b"T");
                    h.update(id.to_le_bytes());
                    h.update(ty.fields.len.to_le_bytes());
                }
            }
            Opcode::LoadResource
            | Opcode::PendingResource
            | Opcode::FailedResource
            | Opcode::FailureResource => {
                let id = ins.args[0] as usize;
                if let Some(r) = plan.resources.get(id) {
                    h.update(b"R");
                    h.update((id as u32).to_le_bytes());
                    h.update(plan.str(r.name).as_bytes());
                    h.update(plan.str(r.source).as_bytes());
                    h.update(r.ty.0.to_le_bytes());
                }
            }
            Opcode::Send => {
                let id = ins.args[0] as usize;
                if let Some(m) = plan.mutations.get(id) {
                    h.update(b"M");
                    h.update((id as u32).to_le_bytes());
                    h.update(plan.str(m.name).as_bytes());
                    h.update(m.ty.0.to_le_bytes());
                }
            }
            Opcode::CallActionProp => {
                let id = ins.args[0] as u32;
                h.update(b"P");
                h.update(id.to_le_bytes());
                if seen_actions.insert(id) {
                    if let Some(act) = plan.actions.get(id as usize) {
                        hash_code_deep(plan, act.body, seen_derives, seen_actions, h);
                    }
                }
            }
            Opcode::Command => {
                let id = ins.args[0] as usize;
                h.update(b"C");
                h.update((id as u32).to_le_bytes());
                if let Some(s) = plan.strings.get(id) {
                    h.update((s.len() as u32).to_le_bytes());
                    h.update(s.as_bytes());
                }
            }
            _ => {}
        }
    }
}

fn hash_subtree(
    plan: &Plan,
    ink: &[crate::mode::Ink],
    parent: Option<exact_plan::NodesId>,
    arm: Option<exact_plan::ArmsId>,
    seen_derives: &mut std::collections::HashSet<u32>,
    seen_actions: &mut std::collections::HashSet<u32>,
    h: &mut sha2::Sha256,
) {
    use sha2::Digest;
    let (nodes, regions, uses, slots) = plan.children_all(parent, arm);
    h.update((nodes.len() as u32).to_le_bytes());
    for &nid in nodes {
        let node = plan.node(exact_plan::NodesId(nid as u32));
        h.update((nid as u32).to_le_bytes());
        h.update([node.node_type]);
        h.update(node.order.to_le_bytes());
        if let Some(ik) = ink.get(nid) {
            h.update([
                u8::from(ik.reads),
                u8::from(ik.pin),
                u8::from(ik.carries),
                u8::from(ik.resets),
            ]);
        }
        h.update(node.bindings.len.to_le_bytes());
        for bid in node.bindings.iter() {
            let b = plan.binding(bid);
            h.update(bid.0.to_le_bytes());
            h.update([b.kind as u8, u8::from(b.written)]);
            h.update(b.id.to_le_bytes());
            hash_code_deep(plan, b.expr, seen_derives, seen_actions, h);
        }
        h.update(node.handlers.len.to_le_bytes());
        for hid in node.handlers.iter() {
            let hr = plan.handler(hid);
            h.update(hid.0.to_le_bytes());
            h.update([hr.event as u8]);
            h.update(hr.action.0.to_le_bytes());
            if seen_actions.insert(hr.action.0) {
                hash_code_deep(plan, plan.action(hr.action).body, seen_derives, seen_actions, h);
            }
            for aid in hr.args.iter() {
                hash_code_deep(plan, plan.arg(aid).expr, seen_derives, seen_actions, h);
            }
        }
        hash_subtree(
            plan,
            ink,
            Some(exact_plan::NodesId(nid as u32)),
            node.arm,
            seen_derives,
            seen_actions,
            h,
        );
    }
    h.update((regions.len() as u32).to_le_bytes());
    for &rid in regions {
        let r = &plan.regions[rid];
        h.update((rid as u32).to_le_bytes());
        h.update([r.kind as u8]);
        h.update(r.order.to_le_bytes());
        hash_code_deep(plan, r.subject, seen_derives, seen_actions, h);
        hash_code_deep(plan, r.key, seen_derives, seen_actions, h);
        for a in r.arms.iter() {
            h.update(a.0.to_le_bytes());
            hash_subtree(plan, ink, None, Some(a), seen_derives, seen_actions, h);
        }
    }
    h.update((uses.len() as u32).to_le_bytes());
    for &uid in uses {
        let u = &plan.component_uses[uid];
        h.update((uid as u32).to_le_bytes());
        h.update(u.def.0.to_le_bytes());
        h.update(u.order.to_le_bytes());
        for aid in u.args.iter() {
            hash_code_deep(plan, plan.arg(aid).expr, seen_derives, seen_actions, h);
        }
        if let Some(uf) = plan.use_frame(ComponentUsesId(uid as u32)) {
            for aid in uf.action_args.iter() {
                let ua = &plan.component_use_actions[aid.0 as usize];
                h.update(ua.target.0.to_le_bytes());
                if seen_actions.insert(ua.target.0) {
                    hash_code_deep(plan, plan.action(ua.target).body, seen_derives, seen_actions, h);
                }
                h.update(ua.curried.len.to_le_bytes());
                for ca in ua.curried.iter() {
                    hash_code_deep(plan, plan.arg(ca).expr, seen_derives, seen_actions, h);
                }
            }
            if let Some(sa) = uf.slot_arm {
                h.update(sa.0.to_le_bytes());
                hash_subtree(plan, ink, None, Some(sa), seen_derives, seen_actions, h);
            }
        }
    }
    h.update((slots.len() as u32).to_le_bytes());
    for &sid in slots {
        let sl = &plan.component_slots[sid];
        h.update(sl.def.0.to_le_bytes());
        h.update(sl.order.to_le_bytes());
    }
}

fn hash_preemit_item(
    plan: &Plan,
    ink: &[crate::mode::Ink],
    item: &ParallelWork,
    env_hash: [u8; 32],
) -> [u8; 32] {
    use sha2::Digest;
    let mut h = sha2::Sha256::new();
    let mut seen_derives = std::collections::HashSet::new();
    let mut seen_actions = std::collections::HashSet::new();
    h.update(env_hash);
    match *item {
        ParallelWork::Def(idx) => {
            h.update(b"DEF");
            h.update((idx as u32).to_le_bytes());
            let def_id = exact_plan::ComponentDefsId(idx as u32);
            let def = plan.component_def(def_id);
            h.update(def.arm.0.to_le_bytes());
            h.update(def.props.start.to_le_bytes());
            h.update(def.props.len.to_le_bytes());
            let has_slot = plan.component_slots.iter().any(|sl| sl.def == def_id);
            h.update([u8::from(has_slot)]);
            for &(slot_idx, slot_owner) in plan.local_slots(def.arm) {
                h.update((slot_idx as u32).to_le_bytes());
                h.update(slot_owner.to_le_bytes());
                if let Some(s) = plan.slots.get(slot_idx) {
                    hash_code_deep(plan, s.init, &mut seen_derives, &mut seen_actions, &mut h);
                }
            }
            if let Some(df) = plan.def_frame(def_id) {
                h.update(df.slots.start.to_le_bytes());
                h.update(df.slots.len.to_le_bytes());
                h.update(df.action_props.start.to_le_bytes());
                h.update(df.action_props.len.to_le_bytes());
            }
            if let Some(trow) = plan.component_def_timers.iter().find(|r| r.def == def_id) {
                h.update(b"TIMERS");
                h.update(trow.timers.len.to_le_bytes());
                for ti in trow.timers.start..trow.timers.start + trow.timers.len {
                    let t = &plan.timers[ti as usize];
                    h.update([u8::from(t.gated), u8::from(t.keyed), u8::from(t.once), u8::from(t.frame)]);
                    h.update(t.interval_ms.to_le_bytes());
                    h.update(t.action.0.to_le_bytes());
                    hash_code_deep(plan, plan.action(t.action).body, &mut seen_derives, &mut seen_actions, &mut h);
                    if t.gated {
                        hash_code_deep(plan, t.gate, &mut seen_derives, &mut seen_actions, &mut h);
                    }
                    if t.keyed {
                        hash_code_deep(plan, t.key, &mut seen_derives, &mut seen_actions, &mut h);
                    }
                }
            }
            hash_subtree(plan, ink, None, Some(def.arm), &mut seen_derives, &mut seen_actions, &mut h);
        }
        ParallelWork::Arm(arm_id) => {
            h.update(b"ARM");
            h.update(arm_id.0.to_le_bytes());
            for (a, r) in plan.lexical_arms(Some(arm_id)) {
                h.update(a.0.to_le_bytes());
                h.update(r.0.to_le_bytes());
                h.update([plan.region(r).kind as u8]);
            }
            hash_subtree(plan, ink, None, Some(arm_id), &mut seen_derives, &mut seen_actions, &mut h);
        }
    }
    h.finalize().into()
}

fn collect_parallel_arms(
    plan: &Plan,
    weights: &mut [u32],
    parent: Option<exact_plan::NodesId>,
    arm: Option<exact_plan::ArmsId>,
    def_arms: &std::collections::HashSet<u32>,
) -> u32 {
    let mut w = 0u32;
    let (nodes, regions, uses, _) = plan.children_all(parent, arm);
    w += (nodes.len() + uses.len()) as u32;
    for &nid in nodes {
        let node = plan.node(exact_plan::NodesId(nid as u32));
        w += collect_parallel_arms(
            plan,
            weights,
            Some(exact_plan::NodesId(nid as u32)),
            node.arm,
            def_arms,
        );
    }
    let dead = crate::bindings::dead_length_arms(plan);
    for &rid in regions {
        let region = &plan.regions[rid];
        let selected = plan.route_arm(rid as u32);
        for (n, a) in region.arms.iter().enumerate() {
            if def_arms.contains(&a.0)
                || !plan.baked_arm(a)
                || dead.contains(&a)
                || selected.is_some_and(|s| s != n)
            {
                continue;
            }
            let aw = collect_parallel_arms(plan, weights, None, Some(a), def_arms);
            weights[a.0 as usize] = aw;
            w += aw;
        }
    }
    w
}

fn pick_disjoint_arms(
    plan: &Plan,
    weights: &[u32],
    parent: Option<exact_plan::NodesId>,
    arm: Option<exact_plan::ArmsId>,
    def_arms: &std::collections::HashSet<u32>,
    min_w: u32,
    max_w: u32,
    out: &mut Vec<(u32, exact_plan::ArmsId)>,
) {
    let (nodes, regions, _, _) = plan.children_all(parent, arm);
    for &nid in nodes {
        let node = plan.node(exact_plan::NodesId(nid as u32));
        pick_disjoint_arms(
            plan,
            weights,
            Some(exact_plan::NodesId(nid as u32)),
            node.arm,
            def_arms,
            min_w,
            max_w,
            out,
        );
    }
    let dead = crate::bindings::dead_length_arms(plan);
    for &rid in regions {
        let region = &plan.regions[rid];
        let selected = plan.route_arm(rid as u32);
        for (n, a) in region.arms.iter().enumerate() {
            if def_arms.contains(&a.0)
                || !plan.baked_arm(a)
                || dead.contains(&a)
                || selected.is_some_and(|s| s != n)
            {
                continue;
            }
            let aw = weights[a.0 as usize];
            if aw >= min_w && aw <= max_w {
                out.push((aw, a));
            } else if aw > max_w {
                pick_disjoint_arms(plan, weights, None, Some(a), def_arms, min_w, max_w, out);
            }
        }
    }
}

/// Pre-emit framed `component_defs` and large disjoint root view arms in parallel during `--dev` builds.
pub(crate) fn parallel_preemit_defs(
    plan: &Plan,
    scope: &Scope,
    census: &mut Census,
    split: bool,
    emit_body: fn(&Plan, exact_plan::ArmsId, &mut Census, &Scope, bool) -> Result<String, String>,
) -> Result<(), String> {
    let threads = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(1)
        .min(12)
        .max(1);
    if threads <= 1 {
        return Ok(());
    }
    parallel_preemit_defs_impl(
        plan,
        scope,
        census,
        split,
        emit_body,
        threads,
        8,
        true,
        dev_preemit_cache(),
    )
    .map(|_| ())
}

#[allow(clippy::too_many_arguments)]
fn parallel_preemit_defs_impl(
    plan: &Plan,
    scope: &Scope,
    census: &mut Census,
    split: bool,
    emit_body: fn(&Plan, exact_plan::ArmsId, &mut Census, &Scope, bool) -> Result<String, String>,
    threads: usize,
    min_work_items: usize,
    amortize_worker: bool,
    cache: &std::sync::Mutex<DevPreemitCache>,
) -> Result<(usize, usize, usize), String> {
    let n = plan.component_defs.len();
    if !census.development
        || census.paint.is_some()
        || !census.sites.is_empty()
        || census.row_markup.is_some()
    {
        return Ok((0, 0, 0));
    }
    let tx_constant_derives = &plan.facts.tx_constant_derives;

    let mut work: Vec<(u32, ParallelWork)> = Vec::new();
    let mut def_arms = std::collections::HashSet::with_capacity(n);
    for (idx, d) in plan.component_defs.iter().enumerate() {
        def_arms.insert(d.arm.0);
        work.push((12, ParallelWork::Def(idx)));
    }
    let can_split_arms = !split
        && !census.literal_regions
        && !census.shared_region_url
        && !plan.facts.tx_split
        && !census.region_template
        && plan.nodes.len() >= 200;
    if can_split_arms {
        let mut weights = vec![0u32; plan.arms.len()];
        let total = collect_parallel_arms(plan, &mut weights, None, None, &def_arms);
        if total >= 200 {
            let max_w = (total / (threads as u32 * 3)).max(36);
            let min_w = 18u32;
            let mut picked = Vec::new();
            pick_disjoint_arms(plan, &weights, None, None, &def_arms, min_w, max_w, &mut picked);
            for (w, a) in picked {
                work.push((w, ParallelWork::Arm(a)));
            }
        }
    }
    if work.len() < min_work_items {
        return Ok((work.len(), 0, 0));
    }
    let shared_ink = plan
        .facts
        .ink_boundaries
        .get_or_init(|| crate::mode::ink_reach(plan).map(std::sync::Arc::new))
        .as_ref()
        .map_err(Clone::clone)?
        .clone();
    let shared_dead_length = crate::bindings::dead_length_arms(plan).clone();
    let shared_outlet = crate::resource_heading::outlet_key(plan);
    let _ = plan.children_all(None, None);
    let all_defs: std::collections::BTreeSet<u32> = (0..n as u32).collect();
    let raw: &exact_plan::Plan = plan;
    let facts_maker = plan.facts.worker();
    let flat_view = plan.facts.flat_view.get();
    let binding_graph = plan.facts.binding_graph.get();
    let derive_cache = plan.facts.derive_cache.get();
    let route_inputs = &plan.facts.route_inputs;
    let route_arms: &Option<std::collections::BTreeMap<u32, usize>> = &*plan.facts.route_arms;
    let local_actions = plan.facts.local_actions;
    let mounted_turn = plan.facts.mounted_turn;
    let live_length = plan.facts.live_length;
    let embed_non_doc = plan.facts.embed_non_doc.get();
    let scope_turns = scope.turns;
    let scope_flat = scope.flat;
    let scope_instances = scope.instances;
    let scope_qualified_keys = scope.qualified_keys;
    let scope_guarded_resource = scope.guarded_resource;
    let scope_shares_fns = scope.shares_fns;
    let t_par = std::env::var_os("EXACT_DEV_PROFILE").map(|_| std::time::Instant::now());
    let work_items = work.len();

    let env_hash: [u8; 32] = {
        use sha2::Digest;
        let mut h = sha2::Sha256::new();
        h.update([
            u8::from(census.css_sheet.enabled),
            u8::from(split),
            u8::from(flat_view),
            u8::from(binding_graph),
            u8::from(derive_cache),
            u8::from(local_actions),
            u8::from(mounted_turn),
            u8::from(live_length),
            u8::from(embed_non_doc),
            u8::from(scope_turns),
            u8::from(scope_flat),
            u8::from(scope_instances),
            u8::from(scope_qualified_keys),
            u8::from(scope_guarded_resource),
            u8::from(scope_shares_fns),
        ]);
        h.update(census.css_sheet.mark().as_bytes());
        h.update(plan.facts.tx_constant_derives.hash());
        if let Some(id) = &plan.facts.app_id {
            h.update(id.as_bytes());
        }
        h.update((plan.facts.asset_urls.len() as u32).to_le_bytes());
        for (k, v) in plan.facts.asset_urls.iter() {
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(v.as_bytes());
        }
        h.update((plan.facts.asset_dims.len() as u32).to_le_bytes());
        for (k, (w, ht)) in plan.facts.asset_dims.iter() {
            h.update(k.as_bytes());
            h.update(w.to_le_bytes());
            h.update(ht.to_le_bytes());
        }
        h.update((plan.facts.route_inputs.len() as u32).to_le_bytes());
        for &ri in &plan.facts.route_inputs {
            h.update((ri as u32).to_le_bytes());
        }
        if let Some(ra) = plan.facts.route_arms.as_ref() {
            h.update((ra.len() as u32).to_le_bytes());
            for (&r, &a) in ra {
                h.update(r.to_le_bytes());
                h.update((a as u32).to_le_bytes());
            }
        }
        h.update((plan.routes.len() as u32).to_le_bytes());
        for r in &plan.routes {
            h.update(plan.str(r.pattern).as_bytes());
        }
        h.update((plan.component_defs.len() as u32).to_le_bytes());
        h.update((plan.slots.len() as u32).to_le_bytes());
        h.update((plan.resources.len() as u32).to_le_bytes());
        h.update((plan.facts.tab_keys.authored.len() as u32).to_le_bytes());
        for &k in &plan.facts.tab_keys.authored {
            h.update(k.to_le_bytes());
        }
        h.update((plan.views.len() as u32).to_le_bytes());
        for v in &plan.views {
            h.update(plan.str(v.tag).as_bytes());
            h.update(plan.str(v.extension).as_bytes());
        }
        h.update((census.pointer.css.len() as u32).to_le_bytes());
        h.update(census.pointer.css.as_bytes());
        if let Some(fm) = &census.fragment_mode {
            h.update(fm.as_bytes());
        }
        h.update((census.deferred_route_hrefs.len() as u32).to_le_bytes());
        for id in &census.deferred_route_hrefs {
            h.update(id.0.to_le_bytes());
        }
        h.update(census.edit_scheme.as_bytes());
        h.update([
            u8::from(census.scheme_cookie.is_some()),
            u8::from(census.shortcuts.is_some()),
            u8::from(census.settings.is_some()),
            u8::from(census.mounted_refs),
            u8::from(census.test_hooks),
            u8::from(census.agent_manifest),
        ]);
        if let Some(code) = shared_outlet {
            h.update(b"O");
            h.update(plan.code(code));
        }
        h.finalize().into()
    };

    let keyed_work: Vec<(u32, [u8; 32], ParallelWork)> = work
        .into_iter()
        .map(|(w, item)| {
            let key = hash_preemit_item(plan, &shared_ink, &item, env_hash);
            (w, key, item)
        })
        .collect();
    let mut cached_hits: Vec<(Option<exact_plan::ArmsId>, std::sync::Arc<CachedPreemitItem>)> =
        Vec::new();
    let mut misses: Vec<(u32, [u8; 32], ParallelWork)> = Vec::new();
    let cache_epoch = {
        let mut guard = cache.lock().ok();
        let epoch = guard.as_deref_mut().map_or(0, DevPreemitCache::bump_generation);
        for (w, key, item) in keyed_work {
            if let Some(hit) = guard.as_mut().and_then(|g| g.get_and_touch(&key, epoch)) {
                let arm_id = match item {
                    ParallelWork::Arm(a) => Some(a),
                    ParallelWork::Def(_) => None,
                };
                cached_hits.push((arm_id, hit));
            } else {
                misses.push((w, key, item));
            }
        }
        epoch
    };
    let hit_count = cached_hits.len();
    let miss_count = misses.len();

    let merge_item = |census: &mut Census, arm_id: Option<exact_plan::ArmsId>, item: &CachedPreemitItem| {
        let const_renames = plan.facts.merge_view_worker_delta(&item.facts);
        let vf_start = census.view_functions.body_count();
        census.view_functions.merge_from(&item.view_fns);
        census.view_functions.rewrite_const_refs_range(vf_start, &const_renames);
        census
            .mode_css
            .extend(item.mode_css.iter().map(|(k, v)| (k.clone(), v.clone())));
        census.list_windows.merge_from(&item.list_windows);
        census.root_height |= item.root_height;
        census.local_insets = census.local_insets.max(item.local_insets);
        census.sides |= item.sides;
        census.merge_worker_ref(&item.delta, 0);
        if let (Some(a), Some(body)) = (arm_id, item.arm_body.as_ref()) {
            let mut body = body.clone();
            crate::expr::fns::rewrite_const_refs(&mut body, &const_renames);
            census.preemitted_arms.insert(a, body);
        }
    };
    for (arm_id, hit) in &cached_hits {
        merge_item(census, *arm_id, hit);
    }

    if !misses.is_empty() {
        let census_maker = census.worker();
        let active_threads = threads.min(misses.len()).max(1);
        misses.sort_by(|a, b| b.0.cmp(&a.0));
        let mut buckets: Vec<Vec<([u8; 32], ParallelWork)>> =
            (0..active_threads).map(|_| Vec::new()).collect();
        let mut bucket_loads = vec![0u64; active_threads];
        for (w, key, item) in misses {
            let best = bucket_loads
                .iter()
                .enumerate()
                .min_by_key(|&(_, load)| *load)
                .map(|(i, _)| i)
                .unwrap_or(0);
            bucket_loads[best] += u64::from(w.max(1));
            buckets[best].push((key, item));
        }
        let results: Vec<Result<Vec<([u8; 32], Option<exact_plan::ArmsId>, CachedPreemitItem)>, String>> =
            std::thread::scope(|s| {
                let handles: Vec<_> = buckets
                    .into_iter()
                    .enumerate()
                    .map(|(t, items)| {
                        let shared_ink = shared_ink.clone();
                        let shared_dead_length = shared_dead_length.clone();
                        let all_defs = &all_defs;
                        let facts_maker = &facts_maker;
                        let census_maker = &census_maker;
                        std::thread::Builder::new()
                            .stack_size(16 * 1024 * 1024)
                            .spawn_scoped(s, move || -> Result<_, String> {
                                let make_worker_state = || {
                                    let mut local_facts = facts_maker();
                                    local_facts.flat_view.set(flat_view);
                                    local_facts.binding_graph.set(binding_graph);
                                    local_facts.derive_cache.set(derive_cache);
                                    let _ = local_facts.ink_boundaries.set(Ok(shared_ink.clone()));
                                    let _ = local_facts
                                        .dead_length_arms
                                        .set(shared_dead_length.clone());
                                    let _ = local_facts.outlet_key.set(shared_outlet);
                                    local_facts.route_inputs = route_inputs.clone();
                                    local_facts.route_arms = route_arms.clone().into();
                                    local_facts.tx_constant_derives = tx_constant_derives.clone();
                                    local_facts.local_actions = local_actions;
                                    local_facts.mounted_turn = mounted_turn;
                                    local_facts.live_length = live_length;
                                    local_facts.embed_non_doc.set(embed_non_doc);
                                    let local_plan = Plan::with_facts(raw, local_facts);
                                    let mut local_census = census_maker();
                                    let initial_mixed = local_census.mixed;
                                    let base_control_paint = local_census.control_paint.clone();
                                    local_census.emitted_component_defs = all_defs.clone();
                                    (local_plan, local_census, initial_mixed, base_control_paint)
                                };
                                let _ = t;
                                let mut reused = amortize_worker.then(make_worker_state);
                                let mut out = Vec::with_capacity(items.len());
                                for (key, item) in items {
                                    let mut fresh = (!amortize_worker).then(make_worker_state);
                                    let (local_plan, local_census, initial_mixed, base_control_paint) =
                                        reused.as_mut().or(fresh.as_mut()).expect("worker state");
                                    local_plan.facts.binding_graph.set(binding_graph);
                                    local_plan.facts.derive_cache.set(derive_cache);
                                    local_plan.facts.embed_non_doc.set(embed_non_doc);
                                    let (arm_id, arm_body) = match item {
                                        ParallelWork::Def(idx) => {
                                            local_census.view_functions =
                                                crate::shapes::ViewFunctions::with_prefix(format!(
                                                    "cd{idx}_"
                                                ));
                                            let base_scope = Scope::view_worker(
                                                local_plan,
                                                None,
                                                scope_turns,
                                                scope_flat,
                                                scope_instances,
                                                scope_qualified_keys,
                                                scope_guarded_resource,
                                                scope_shares_fns,
                                            );
                                            emit_def_factory(
                                                local_plan,
                                                exact_plan::ComponentDefsId(idx as u32),
                                                &base_scope,
                                                local_census,
                                                split,
                                                emit_body,
                                            )?;
                                            (None, None)
                                        }
                                        ParallelWork::Arm(arm_id) => {
                                            local_census.view_functions =
                                                crate::shapes::ViewFunctions::with_prefix(format!(
                                                    "ca{}_",
                                                    arm_id.0
                                                ));
                                            let arm_scope = Scope::view_worker(
                                                local_plan,
                                                Some(arm_id),
                                                scope_turns,
                                                scope_flat,
                                                scope_instances,
                                                scope_qualified_keys,
                                                scope_guarded_resource,
                                                scope_shares_fns,
                                            );
                                            let body = emit_body(
                                                local_plan,
                                                arm_id,
                                                local_census,
                                                &arm_scope,
                                                split,
                                            )?;
                                            (Some(arm_id), Some(body))
                                        }
                                    };
                                    let view_fns = std::mem::take(&mut local_census.view_functions);
                                    let mode_css = std::mem::take(&mut local_census.mode_css);
                                    let list_windows =
                                        std::mem::take(&mut local_census.list_windows);
                                    let root_height = std::mem::take(&mut local_census.root_height);
                                    let local_insets = std::mem::take(&mut local_census.local_insets);
                                    let sides = std::mem::take(&mut local_census.sides);
                                    let delta = local_census.take_worker_delta(*initial_mixed, base_control_paint);
                                    let facts = local_plan.facts.take_view_worker_delta();
                                    out.push((
                                        key,
                                        arm_id,
                                        CachedPreemitItem {
                                            facts,
                                            view_fns,
                                            mode_css,
                                            list_windows,
                                            root_height,
                                            local_insets,
                                            sides,
                                            delta,
                                            arm_body,
                                        },
                                    ));
                                }
                                Ok(out)
                            })
                            .expect("spawn view worker")
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| h.join().expect("view worker panicked"))
                    .collect()
            });
        drop(census_maker);
        let mut produced: Vec<([u8; 32], Option<exact_plan::ArmsId>, std::sync::Arc<CachedPreemitItem>)> =
            Vec::with_capacity(miss_count);
        for res in results {
            for (key, arm_id, item) in res? {
                produced.push((key, arm_id, std::sync::Arc::new(item)));
            }
        }
        if let Ok(mut g) = cache.lock() {
            g.insert_batch(
                produced
                    .iter()
                    .map(|(key, _, item)| (*key, std::sync::Arc::clone(item))),
                cache_epoch,
            );
        }
        for (_, arm_id, item) in &produced {
            merge_item(census, *arm_id, item);
        }
    }
    census.emitted_component_defs.extend(0..n as u32);
    if let Some(t) = t_par {
        eprintln!(
            "[exact-profile]       parallel_preemit ({work_items} items, hits={hit_count}, misses={miss_count}, threads={threads}): {:.1}ms",
            t.elapsed().as_secs_f64() * 1000.0
        );
    }
    Ok((work_items, hit_count, miss_count))
}

/// Format a numeric or tint binding that reads a component prop.
pub(crate) fn dynamic_style(
    plan: &Plan,
    b: &BindingsRow,
    scope: &Scope,
    leaf: &mut impl FnMut(&exact_plan::Value) -> Result<String, String>,
) -> Result<Option<String>, String> {
    let Some((def, start, len, _)) = scope.component_def else {
        return Ok(None);
    };
    let Some(style_id) = StyleId::from_bit(u32::from(b.id)) else {
        return Ok(None);
    };
    let Disposition::Print(printer) = disposition(style_id) else {
        return Ok(None);
    };
    match printer {
        // A numeric prop can feed a string like `25%`. Let the checked length
        // printer keep the expression's unit, just as it does for an inline use.
        Printer::Length if crate::bindings::styles::numeric(b).is_some() => return Ok(None),
        Printer::Px | Printer::Length | Printer::Number | Printer::Percent => {}
        _ if style_id == StyleId::TextColor => {}
        _ => return Ok(None),
    }
    let ops = crate::plan::decode(plan, b.expr).map_err(|e| format!("{e:?}"))?;
    if style_id == StyleId::TextColor {
        let [load, ret] = ops.as_slice() else {
            return Ok(None);
        };
        if load.op != Opcode::LoadDerive || ret.op != Opcode::Return {
            return Ok(None);
        }
        let prop = load.args[0] as u32;
        if !(start..start + len).contains(&prop)
            || plan.type_(plan.derive(DerivesId(prop)).ty).kind != TypeKind::String
        {
            return Ok(None);
        }
        return svg_tint_style(plan, def, prop - start, leaf);
    }
    let reads_numeric_prop = ops.iter().any(|i| {
        i.op == Opcode::LoadDerive
            && plan
                .derives
                .get(i.args[0] as usize)
                .is_some_and(|d| plan.type_(d.ty).kind == TypeKind::Number)
    });
    if !reads_numeric_prop {
        return Ok(None);
    }
    // Text can carry its own unit. The checked printer keeps it, as for a single use.
    // A plain number style adds no unit, so its text prints as it is.
    if !matches!(printer, Printer::Number) && expr::has_text_arm(plan, b.expr, scope, style_id)? {
        return Ok(None);
    }
    let value = expr::lower(plan, b.expr, scope)?;
    let prop = css_name(style_id);
    let expr = match printer {
        Printer::Px | Printer::Length => {
            format!("'{prop}:'+(({value})===0?'0':({value})+'px')+';'")
        }
        Printer::Percent => format!("'{prop}:'+({value})+'%;'"),
        Printer::Number => format!("'{prop}:'+({value})+';'"),
        _ => unreachable!(),
    };
    Ok(Some(expr))
}

/// Format each possible tint once. The caller still passes the original string
/// because other bindings in the same body can also read the prop.
fn svg_tint_style(
    plan: &Plan,
    def: u32,
    index: u32,
    leaf: &mut impl FnMut(&exact_plan::Value) -> Result<String, String>,
) -> Result<Option<String>, String> {
    let mut colors = std::collections::BTreeMap::new();
    for u in plan.component_uses.iter().filter(|u| u.def.0 == def) {
        let arg = u
            .args
            .iter()
            .nth(index as usize)
            .ok_or("missing tint argument")?;
        match expr::finite(
            plan,
            plan.arg(arg).expr,
            &Scope::at_use(plan, u),
            &mut |v| {
                let key = quote(v.as_str().ok_or("expected a string tint")?);
                if let std::collections::btree_map::Entry::Vacant(entry) = colors.entry(key) {
                    entry.insert(leaf(v)?);
                }
                Ok(String::new())
            },
        ) {
            Ok(_) => {}
            Err(err) if err.contains("value needs finite constant alternatives") => return Ok(None),
            Err(err) => return Err(err),
        }
    }
    Ok(match colors.len() {
        0 => None,
        1 => colors.into_values().next(),
        _ => {
            let entries =
                crate::resource::comma(colors.into_iter().map(|(k, css)| format!("{k}:{css}")));
            Some(format!("({{{entries}}}[$p[{index}]])"))
        }
    })
}

/// Whether the page keeps the reached slot `index` with its visit, and not with its instance.
fn kept_apart(plan: &Plan, index: usize) -> Result<bool, String> {
    let slots = InstanceSlots::select(plan, plan.facts.development, true)?;
    Ok(slots.kept_depth(index).is_some())
}

/// Each render of an instance registers its def's timers with the page clock
/// (`component_def_timers`, `clock-instances.js`): the clock reads each gate, key and
/// delay before the turn commits and arms the instance's row as it arms the root's.
fn def_timers(
    body: &str,
    plan: &Plan,
    def: exact_plan::ComponentDefsId,
    scope: &Scope,
    census: &mut Census,
) -> Result<String, String> {
    let Some(row) = plan.component_def_timers.iter().find(|r| r.def == def) else {
        return Ok(format!("return {body}"));
    };
    let &(owner, _) = plan
        .local_slots(plan.component_def(def).arm)
        .first()
        .ok_or("a def's timers need its local state")?;
    // The clock looks for an instance's row in its frame, and kept state is outside of it.
    if kept_apart(plan, owner)? {
        return Err("a component on a page cannot run its own task in a browser".into());
    }
    let mut out = String::new();
    let mut places = String::new();
    for index in row.timers.start..row.timers.start + row.timers.len {
        let t = &plan.timers[index as usize];
        let site = format!("def_timer:{index}");
        let mut action_scope = scope.clone();
        action_scope.ordered = true;
        action_scope.timer_clock = crate::admission::clock::reads(plan, plan.action(t.action).body);
        let sample =
            crate::admission::clock::action_sample(plan, action_scope.timer_clock, t.frame);
        let gate = if t.gated {
            census.expression(plan, t.gate, scope, &format!("{site}:gate"))
        } else {
            "true".into()
        };
        let key = if t.keyed {
            census.expression(plan, t.key, scope, &format!("{site}:key"))
        } else {
            "true".into()
        };
        let (interval, delay) = match plan.delay_for_timer(exact_plan::TimersId(index)) {
            _ if t.frame => ("Infinity".into(), "null".into()),
            Some(code) if t.interval_ms == 0 => {
                let delay = census.expression(plan, code, scope, &format!("{site}:delay"));
                let delay = if t.once {
                    delay
                } else {
                    format!("clockInterval({delay})")
                };
                ("0".into(), format!("()=>{delay}"))
            }
            _ => (t.interval_ms.to_string(), "null".into()),
        };
        let action = census.action_expression(plan, t.action, &action_scope, &site);
        let name = quote(&format!(
            "{}.{}",
            plan.component_name(def),
            plan.str(t.name)
        ));
        // A child in the body mounts after this instance. Hold its place in the order.
        places.push_if(
            plan.component_def_timers.len() > 1,
            &format!("clockDraft.has(k+':t{index}')||clockDraft.set(k+':t{index}');"),
        );
        out.push_str(&format!(
            "clockTask($o,k+':t{index}',{name},{interval},{},{},()=>({gate})?[{key}]:null,{delay},()=>{{{sample}{action}}});",
            !t.once && !t.frame,
            t.frame
        ));
    }
    // The body initializes local state, including initializers that read props.
    Ok(format!(
        "{places}const $view={body};const $o=routeLocal({owner},k).identity;{out}return $view"
    ))
}

/// Emit one curried action-prop callback for a `component_use_actions` row.
///
/// The callback runs inside the caller's existing `turn(...)` started by the child's event
/// handler (so nested turns are never opened) and receives any remaining parameters from
/// the child (`p<k>, ...`), then the event when a callback acts on it.
fn emit_action_prop_arg(
    plan: &Plan,
    act_id: exact_plan::ComponentUseActionsId,
    use_id: ComponentUsesId,
    index: usize,
    scope: &Scope,
    census: &mut Census,
) -> String {
    let ua = plan.component_use_action(act_id);
    let target = plan.action(ua.target);
    let site = format!("use_action:{}:{index}", use_id.0);
    let curried_count = ua.curried.len as usize;
    let total_params = target.params.len as usize;
    let remaining = total_params.saturating_sub(curried_count);
    let rem_params: Vec<String> = (0..remaining)
        .map(|i| format!("p{}", curried_count + i))
        .collect();
    // The handler that calls the prop refuses an event that cannot be acted on.
    let event = |action| crate::commands::callback_event(plan, action, None).unwrap_or_default();
    let acts = event(ua.target);
    // A key handler leaves the event to a prop that acts on it for some use. The callback of
    // another use stops the key, as the handler does by itself.
    let prop = plan
        .def_frame(plan.component_use(use_id).def)
        .map(|frame| exact_plan::ActionsId(frame.action_props.start + index as u32));
    let stops = acts.is_none() && prop.and_then(event).is_some();
    let event = acts.clone().or_else(|| stops.then(|| "e".to_owned()));
    let mut action_scope = scope.clone();
    action_scope.ordered = true;
    let (bindings, mut checks, end) =
        expr::action_arguments(plan, ua.target, ua.curried, |ci, code| {
            census.expression(plan, code, &action_scope, &format!("{site}:c{ci}"))
        });
    let forwarded = plan.component_action_prop(ua.target);
    let mut call_body = if let Some((_caller_def, caller_action_idx)) = forwarded {
        let mut passed = Vec::with_capacity(curried_count + remaining);
        for ci in 0..curried_count {
            passed.push(format!("p{ci}"));
        }
        passed.extend(rem_params.iter().cloned().chain(acts));
        format!("$f[{caller_action_idx}]({});", passed.join(","))
    } else {
        action_scope.callback_event = acts.is_some();
        census.action_expression(plan, ua.target, &action_scope, &site)
    };
    for (index, param) in target.params.iter().enumerate().skip(curried_count) {
        let place = finite_writes::Site::Passed(act_id.0, index);
        if let Some(check) = finite_writes::argument_check(plan, ua.target, param, place) {
            let name = quote(plan.str(plan.param(param).name));
            checks.push_str(&format!("{check}(p{index},{name});"));
        }
    }
    if stops {
        let targets = plan.action_targets(vec![ua.target]);
        let runs = |handler: exact_plan::HandlersId| {
            let heard = plan.action_targets(vec![plan.handler(handler).action]);
            targets.iter().any(|target| heard.contains(target))
        };
        // A focus event goes on to an element around this one that reads `within`, and a press
        // to each element around it.
        let mut handlers = (0..plan.handlers.len() as u32).map(exact_plan::HandlersId);
        let stop = if plan.focus_paths().iter().any(|(_, id)| runs(*id)) {
            "e?.key&&e.stopPropagation();"
        } else if handlers
            .any(|id| crate::events::stop(plan.handler(id).event).is_empty() && runs(id))
        {
            "/r(down|up)$/.test(e?.type)||e?.stopPropagation();"
        } else {
            "e?.stopPropagation();"
        };
        checks.insert_str(0, stop);
    }
    let params = crate::resource::comma(rem_params.into_iter().chain(event));
    let callback = |body: &str| format!("({params})=>{{{bindings}{checks}{body}{end}}}");
    let within = plan.event_field_read(ua.target, crate::events::WITHIN);
    if within.is_none()
        && scope.flat
        && !census.development
        && plan.facts.binding_graph.get()
        && curried_count == 0
        && crate::shapes::action_inputs(plan, scope, target, &callback(&call_body))
            .is_ok_and(|v| v.is_empty())
    {
        // A fresh closure would invalidate bindings even when the row has not changed.
        return census
            .view_functions
            .declare(&params, &format!("{checks}{call_body}"));
    }
    if forwarded.is_none() {
        let shared = census
            .view_functions
            .hoist_action(plan, &action_scope, ua.target, call_body);
        call_body = census.take(site, shared, String::new());
    }
    let callback = callback(&call_body);
    match within {
        Some(test) => format!("Object.assign({callback},{{within:{test}}})"),
        None => callback,
    }
}

/// The fill reads state in its caller. Replace the innermost use with the outlet so that
/// state lookup finds the caller and repeated outlets still have distinct keys.
pub(crate) fn fill_key(plan: &Plan, census: &mut Census, scope: &Scope, slot: usize) -> String {
    if !plan.keyed_fills().contains(&plan.component_slots[slot].def) {
        return String::new();
    }
    if !scope.qualified_keys {
        return format!("k+':s{slot}'");
    }
    let fill = census.view_functions.declare(
        "k,i",
        "const p=JSON.parse(k);p[p.findLastIndex(s=>s[0]==='u')]=['s',i];return JSON.stringify(p)",
    );
    format!("{fill}(k,{slot})")
}

pub(crate) fn qualified_path<'a>(
    plan: &Plan,
    steps: impl Iterator<Item = SsrOccurrence<'a>>,
) -> String {
    let path = crate::resource::comma(steps.filter_map(|step| qualified_step(plan, step)));
    crate::control_emission::optional(!path.is_empty(), || format!("[{path}]"))
}

/// Match the factory and `fill_key` when the document publishes qualified keys.
fn qualified_step(plan: &Plan, step: SsrOccurrence<'_>) -> Option<String> {
    match step {
        SsrOccurrence::Component(id) => Some(format!(r#"["u",{}]"#, id.0)),
        SsrOccurrence::Row(region, key, ordinal) => {
            let key = crate::resource::row_key(key);
            Some(serde_json::to_string(&(region.0, format!("{key}:{ordinal}"))).unwrap())
        }
        SsrOccurrence::Fill(slot, shown) => plan
            .keyed_fills()
            .contains(&plan.component_slot(slot).def)
            .then(|| {
                let outlet = format!(r#"["s",{}]"#, slot.0);
                let tail = shown
                    .into_iter()
                    .skip(1)
                    .filter_map(|s| qualified_step(plan, s));
                crate::resource::comma(std::iter::once(outlet).chain(tail))
            }),
    }
}

/// Emit one `component_uses` call site (`<= 96 B` for typical pure-display uses) with
/// JSON-structured occurrence keys when `scope.qualified_keys` is active.
fn emit_def_factory(
    plan: &Plan,
    def_id: exact_plan::ComponentDefsId,
    scope: &Scope,
    census: &mut Census,
    split: bool,
    mut emit_body: impl FnMut(&Plan, exact_plan::ArmsId, &mut Census, &Scope, bool) -> Result<String, String>,
) -> Result<(), String> {
    let idx = def_id.0;
    let def = plan.component_def(def_id);
    let df = plan.def_frame(def_id);
    let has_props = !def.props.is_empty();
    let has_actions = df.is_some_and(|f| !f.action_props.is_empty());
    let has_slot = plan.component_slots.iter().any(|sl| sl.def == def_id);
    let carrier_region = plan.arm(def.arm).region.0;
    let mut def_scope = Scope::view_worker(
        plan,
        None,
        scope.turns,
        scope.flat,
        scope.instances || df.is_some_and(|f| f.slots.len > 0),
        scope.qualified_keys,
        scope.guarded_resource,
        scope.shares_fns,
    );
    def_scope.component_def = Some((idx, def.props.start, def.props.len, carrier_region));
    def_scope.component_def_has_actions = has_actions;
    def_scope.component_def_has_slot = has_slot;
    def_scope = def_scope.with(None, None, false).in_region(carrier_region);
    let body = emit_body(plan, def.arm, census, &def_scope, split)?;
    let body = def_timers(&body, plan, def_id, &def_scope, census)?;
    let mut params = String::from("k");
    params.push_if(has_props, ",$p");
    params.push_if(has_actions, ",$f");
    params.push_if(has_slot, ",$s");
    for role in submit::parameters(plan, idx) {
        params.push(',');
        params.push_str(role.parameter());
    }
    let factory = format!("_c{idx}");
    census
        .view_functions
        .declare_named(&factory, &params, &body);
    Ok(())
}

pub(crate) fn emit_use_call(
    plan: &Plan,
    use_id: ComponentUsesId,
    scope: &Scope,
    census: &mut Census,
    split: bool,
    mut emit_body: impl FnMut(
        &Plan,
        exact_plan::ArmsId,
        &mut Census,
        &Scope,
        bool,
    ) -> Result<String, String>,
) -> Result<String, String> {
    let u = plan.component_use(use_id);
    let def = plan.component_def(u.def);
    let df = plan.def_frame(u.def);
    let uf = plan.use_frame(use_id);
    let idx = u.def.0;
    let factory = format!("_c{idx}");
    let has_props = !def.props.is_empty();
    let has_actions = df.is_some_and(|f| !f.action_props.is_empty());
    let has_slot = plan.component_slots.iter().any(|sl| sl.def == u.def);
    // The declaration and every call use the same three optional arguments.
    if census.emitted_component_defs.insert(idx) {
        emit_def_factory(plan, u.def, scope, census, split, &mut emit_body)?;
    }
    let id = use_id.0;
    let key_expr = if !scope.qualified_keys {
        format!("k+':u{id}'")
    } else if !census.development
        && plan.router.is_none()
        && plan.caller_arm(u).is_none()
        && plan.keyed_fills().is_empty()
    {
        format!(r#"'[["u",{id}]]'"#)
    } else {
        crate::expr::Helper::UseKey.require(plan);
        format!("$uk(k,{id})")
    };
    let mut call_args = vec![key_expr];
    if has_props {
        let args = crate::resource::comma(u.args.iter().enumerate().map(|(i, arg)| {
            let site = format!("use:{}:{i}", use_id.0);
            let code = plan.arg(arg).expr;
            let value = census.expression(plan, code, scope, &site);
            // A route template can travel without this view's declarations.
            if !census.development
                && plan.router.is_none()
                && value.starts_with(['"', '['])
                && exact_plan::bytecode::instructions(plan.code(code)).all(|i| {
                    i.is_ok_and(|i| {
                        matches!(
                            i.op,
                            Opcode::Str
                                | Opcode::Bool
                                | Opcode::Number
                                | Opcode::List
                                | Opcode::Return
                        )
                    })
                })
            {
                census.view_functions.literal(&value)
            } else {
                value
            }
        }));
        call_args.push(format!("[{args}]"));
    }
    if has_actions {
        let ids = uf.into_iter().flat_map(|f| f.action_args.iter());
        let actions = crate::resource::comma(
            ids.enumerate()
                .map(|(i, id)| emit_action_prop_arg(plan, id, use_id, i, scope, census)),
        );
        call_args.push(format!("[{actions}]"));
    }
    if has_slot {
        let slot_expr = match uf.and_then(|f| f.slot_arm) {
            Some(slot_arm) => {
                // Evaluate slot fill in the caller's lexical scope (preserving caller `$p`/`$a`/`$s`
                // and item bindings) and hoist to a top-level view function when `scope.flat` is
                // active so nested closures never accumulate across deep slot-wrapper chains.
                let slot_body = emit_body(plan, slot_arm, census, scope, split)?;
                let param = choose(plan.keyed_fills().contains(&u.def), "k", "()");
                if scope.flat {
                    let env = crate::shapes::environment(plan, scope);
                    let params = crate::resource::comma(
                        std::iter::once("k").chain(env.iter().map(String::as_str)),
                    );
                    let helper = census
                        .view_functions
                        .declare(&params, &format!("return {slot_body}"));
                    format!("{param}=>{helper}({params})")
                } else {
                    format!("{param}=>{slot_body}")
                }
            }
            None => "null".into(),
        };
        call_args.push(slot_expr);
    }
    for role in submit::parameters(plan, idx) {
        call_args.push(submit::argument(
            plan,
            use_id,
            role,
            census.fragment.as_deref(),
        ));
    }
    let call = format!("{factory}({})", call_args.join(","));
    if let Some(depth) = crate::routes::split::visit_depth(plan, u).filter(|_| split) {
        let visit = scope.row_item(plan, depth).ok_or("missing split visit")?;
        let pane = census.view_functions.declare(
            "id,rows",
            &format!(
                "const top=id===routeTop()[0];return rows.map(row=>({{...row,inert:!top,attrs:{{{}...row.attrs,'data-route-top':top,'data-exact-visit':id}}}}))",
                pick(crate::output::page_in_flow(plan), "style:'',")
            ),
        );
        return Ok(format!("...{pane}({visit}[0],{call})"));
    }
    Ok(format!("...{call}"))
}

#[cfg(test)]
#[path = "../tests/support/component_dom.rs"]
pub(crate) mod component_dom;
#[cfg(test)]
#[path = "component_factories_tests.rs"]
mod length_tests;

#[cfg(test)]
#[path = "component_factories_unit_tests.rs"]
pub(crate) mod tests;
