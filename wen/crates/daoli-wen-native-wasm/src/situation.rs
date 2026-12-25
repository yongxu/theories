//! Pure `#![no_std]` Rust Situation Review Loop (`OP_SITUATION_LOOP = 5`).
//!
//! Connects:
//! 1. Sequential `.gwen` compilation via `GeneralSession::with_bootstrap()`;
//! 2. `daoli-wen-dong` rehearsal (`telescope`, `usage`, `ablate_all_entries`,
//!    `plan_ablation_with`, `certify_ablation_bei` -> `悖`);
//! 3. Context-shift seam checking (`chain_steps`: `s_{i+1}.pre ⊆ s_i.post`);
//! 4. Fiber split (`certify_fiber_split_que` -> `缺`), coarsest `验` probes
//!    (`extract_probe_frontier`), and irreversible deadline (`evaluate_deadline`);
//! 5. `WriteClosure` / `AirGapCut` BFS reachability and minimal edge cut;
//! 6. Three-layer Pareto frontier (`three_layer_frontier`) + explicit `愿` wall
//!    stance (`select_with_yuan_stance`, `独 ⊭`: no default winner);
//! 7. Non-bypassable closed-loop reducer inside Rust (zero JS verdict forging).
//!
//! Zero `std`, zero floats, zero imports, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_dong::ablate::{
    ablate_all_entries, certify_ablation_bei, plan_ablation_with, AblationStatus,
};
use daoli_wen_dong::probe_split::{
    certify_fiber_split_que, evaluate_deadline, extract_probe_frontier, select_with_yuan_stance,
    three_layer_frontier, CoarseProbe, DeadlineAlert, DeadlineSpec, FrontierEntry, ProbeFrontier,
    StancePreference, WorldTrace, YuanStance,
};
use daoli_wen_dong::shift::{DropClass, ShiftOptions};
use daoli_wen_dong::telescope::{telescope, EntryKind, Split, Telescope};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{Draft, DraftBody, ItemAt, Pool, Shape, WenStore};
use daoli_wen_li::{Level, Xing};
use daoli_wen_skin::classical::general::GeneralSession;
use daoli_wen_skin::{Skin, SkinSideTable};
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Reach, Role, Wall};

use crate::err_json;
use crate::json::{parse_json, JsonVal, JsonWriter};

const SITUATION_FUEL: u64 = 50_000_000;
const CERTIFICATION_FIREWALL: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
const NORMATIVE_FIREWALL: &str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS";

fn wall_label(w: Wall) -> String {
    let mut parts = Vec::new();
    if w.contains(Wall::YAN) {
        parts.push("验");
    }
    if w.contains(Wall::YUAN) {
        parts.push("愿");
    }
    if w.contains(Wall::WEN) {
        parts.push("闻");
    }
    if w.contains(Wall::YUN) {
        parts.push("运");
    }
    if parts.is_empty() {
        "理".to_string()
    } else {
        parts.join("+")
    }
}

fn wall_from_bits_strict(bits: u64) -> Result<Wall, String> {
    if bits > 0x0f {
        return Err(format!("wall_bits {bits} out of range 0..=15"));
    }
    let b = bits as u8;
    let mut w = Wall::LI;
    if b & Wall::YAN.bits() != 0 {
        w = w.join(Wall::YAN);
    }
    if b & Wall::YUAN.bits() != 0 {
        w = w.join(Wall::YUAN);
    }
    if b & Wall::WEN.bits() != 0 {
        w = w.join(Wall::WEN);
    }
    if b & Wall::YUN.bits() != 0 {
        w = w.join(Wall::YUN);
    }
    Ok(w)
}

fn kind_zh(k: EntryKind) -> &'static str {
    match k {
        EntryKind::Data => "物",
        EntryKind::Hypothesis => "设",
        EntryKind::Undecided => "未定",
    }
}

fn resolve_item(table: &SkinSideTable, raw: &str) -> Result<ItemAt, String> {
    if let Some((face, item)) = table.item_by_name(raw) {
        return Ok(ItemAt::new(face, item));
    }
    if let Some((zh, en)) = raw.split_once('|') {
        if let Some((face, item)) = table.item_by_name(zh).or_else(|| table.item_by_name(en)) {
            return Ok(ItemAt::new(face, item));
        }
    }
    Err(format!("item `{raw}` not found in session table"))
}

fn identity_levels(n: u8) -> Vec<Level> {
    (0..u16::from(n)).map(Level::Param).collect()
}

fn wrap_store_item_as_candidate(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
) -> Result<(CandidateZi<Xing>, daoli_wen_ti::ItemMeta), String> {
    let view = store.view();
    let zi = view
        .get(at.face)
        .ok_or_else(|| format!("unit not found for item {at:?}"))?;
    let meta = *zi
        .items()
        .get(at.item.0 as usize)
        .ok_or_else(|| format!("item index out of bounds for {at:?}"))?;
    if meta.reach != Reach::Out {
        return Err(format!("refused non-public item (reach={:?})", meta.reach));
    }
    if matches!(meta.body, Body::Posited) {
        return Err("refused posited item (Body::Posited)".to_string());
    }
    if meta.wall.contains(Wall::YUN) {
        return Err("refused non-terminating item (Wall::YUN)".to_string());
    }
    let sig = pool
        .graft_zi(zi, meta.sig)
        .map_err(|e| format!("failed to graft item signature: {e:?}"))?;
    let body_tm = pool.cst(at, &identity_levels(meta.univ_params));
    let cand = pool
        .seal(&[Draft {
            sig,
            body: DraftBody::Hidden(body_tm),
            role: Role::Lv,
            reach: Reach::Out,
            wall: meta.wall,
            stratum: meta.stratum,
            univ_params: meta.univ_params,
        }])
        .map_err(|e| format!("failed to seal candidate unit: {e:?}"))?;
    Ok((cand, meta))
}

fn named_telescope_with_split(
    store: &WenStore,
    table: &SkinSideTable,
    pool: &mut Pool,
    at: ItemAt,
    fuel: &mut Fuel,
) -> Result<(Telescope, Split), String> {
    let params = table
        .item_names(at.face, at.item)
        .map(|n| n.params.clone())
        .unwrap_or_default();
    let split = if params.is_empty() {
        Split::Maximal
    } else {
        Split::At(params.len())
    };
    let mut tel = telescope(store.view(), pool, at, split, fuel)
        .or_else(|_| telescope(store.view(), pool, at, Split::Maximal, fuel))
        .map_err(|e| format!("telescope failed: {e:?}"))?;
    let actual_split = Split::At(tel.len());
    if !params.is_empty() {
        tel.set_names(params);
    }
    Ok((tel, actual_split))
}

fn str_array_of(val: &JsonVal) -> Result<Vec<String>, String> {
    let items = val.as_arr().ok_or_else(|| "expected array of strings".to_string())?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let s = item
            .as_str()
            .ok_or_else(|| "expected string element in array".to_string())?;
        out.push(s.to_string());
    }
    Ok(out)
}

fn push_str_slice(w: &mut JsonWriter, items: &[String]) {
    w.push_raw("[");
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        w.push_str(s);
    }
    w.push_raw("]");
}

fn push_opt_str(w: &mut JsonWriter, s: Option<&str>) {
    match s {
        Some(v) => w.push_str(v),
        None => w.push_raw("null"),
    }
}

fn push_opt_usize(w: &mut JsonWriter, n: Option<usize>) {
    match n {
        Some(v) => w.push_u64(v as u64),
        None => w.push_raw("null"),
    }
}

fn push_probe(w: &mut JsonWriter, p: &CoarseProbe) {
    let mut f = true;
    w.push_raw("{");
    w.push_key(&mut f, "feature_name");
    w.push_str(&p.feature_name);
    w.push_key(&mut f, "value_a");
    w.push_str(&p.value_a);
    w.push_key(&mut f, "value_b");
    w.push_str(&p.value_b);
    w.push_key(&mut f, "wall");
    w.push_str(&wall_label(p.wall));
    w.push_key(&mut f, "wall_bits");
    w.push_u64(u64::from(p.wall.bits()));
    w.push_key(&mut f, "distinguishes_all_opposite_pairs");
    w.push_bool(p.distinguishes_all_opposite_pairs);
    w.push_raw("}");
}

// ---------------------------------------------------------------------------
// Internal structured results used by the non-bypassable Rust reducer
// ---------------------------------------------------------------------------

struct DongOutcome {
    law_name: String,
    law_wall: String,
    law_wall_bits: u8,
    entries: Vec<(usize, String, &'static str, bool, &'static str)>,
    drop_idx: Option<usize>,
    drop_class: Option<&'static str>,
    dropped_premises: Vec<String>,
    wall_bleached: Vec<String>,
    bei_attempted: bool,
    bei_certified: bool,
    bei_recheck_witnesses: usize,
    bei_wall_bits: u8,
    bei_error: Option<String>,
}

struct SeamOutcome {
    from_step: String,
    to_step: String,
    status: &'static str,
    undischarged: Vec<String>,
}

struct FiberOutcome {
    que_attempted: bool,
    que_certified: bool,
    que_recheck_witnesses: usize,
    que_wall_bits: u8,
    que_context_len: usize,
    que_error: Option<String>,
    probe_kind: Option<&'static str>,
    probes: Vec<CoarseProbe>,
    unseparated_pairs: usize,
    deadline_kind: Option<&'static str>,
    deadline_step: Option<usize>,
    deadline_action: Option<String>,
}

struct VortexOutcome {
    anchor: String,
    write_closure: Vec<String>,
    anchor_captured: bool,
    air_gap_cut_exists: bool,
    causal_path: Vec<String>,
    minimal_edge_cut: Vec<(String, String)>,
}

struct FrontierRow {
    candidate_idx: usize,
    label: String,
    wall: Wall,
    missing_obligations: usize,
    generality_rank: usize,
}

struct YuanOutcome {
    frontier: Vec<FrontierRow>,
    selected: Option<(usize, String, String, Wall, usize, usize)>,
    sacrificed: Vec<FrontierRow>,
    stance_error: Option<String>,
}

struct ActionOutcome {
    action_type: String,
    target: String,
    reversible: bool,
    user_confirmed: bool,
    breach: bool,
}

// ---------------------------------------------------------------------------
// Vortex WriteClosure / AirGapCut BFS (pure no_std)
// ---------------------------------------------------------------------------

fn bfs_reach_and_path(
    seeds: &[String],
    edges: &[(String, String)],
    blocked: Option<&(String, String)>,
    target: &str,
) -> (BTreeSet<String>, Vec<String>) {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut parent: BTreeMap<String, String> = BTreeMap::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for s in seeds {
        if visited.insert(s.clone()) {
            queue.push_back(s.clone());
        }
    }
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (u, v) in edges {
        if let Some((bu, bv)) = blocked {
            if u == bu && v == bv {
                continue;
            }
        }
        adj.entry(u.as_str()).or_default().push(v.as_str());
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(nbrs) = adj.get(cur.as_str()) {
            for &nxt in nbrs {
                if !visited.contains(nxt) {
                    let nxt_s = nxt.to_string();
                    visited.insert(nxt_s.clone());
                    parent.insert(nxt_s.clone(), cur.clone());
                    queue.push_back(nxt_s);
                }
            }
        }
    }
    let mut path = Vec::new();
    if visited.contains(target) {
        let mut node = target.to_string();
        path.push(node.clone());
        while let Some(prev) = parent.get(&node) {
            path.push(prev.clone());
            node = prev.clone();
        }
        path.reverse();
    }
    (visited, path)
}

fn eval_vortex(obj: &JsonVal) -> Result<VortexOutcome, String> {
    let seeds = obj
        .get("seeds")
        .map(str_array_of)
        .transpose()?
        .unwrap_or_default();
    let anchor = obj
        .get("anchor")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| "vortex.anchor must be a string".to_string())?
        .to_string();
    let raw_edges = obj
        .get("edges")
        .and_then(JsonVal::as_arr)
        .ok_or_else(|| "vortex.edges must be an array of [u, v] pairs".to_string())?;
    let mut edges: Vec<(String, String)> = Vec::with_capacity(raw_edges.len());
    for pair in raw_edges {
        let arr = pair
            .as_arr()
            .ok_or_else(|| "vortex.edges entry must be [u, v]".to_string())?;
        if arr.len() != 2 {
            return Err("vortex.edges entry must have length 2".to_string());
        }
        let u = arr[0]
            .as_str()
            .ok_or_else(|| "vortex edge source must be string".to_string())?
            .to_string();
        let v = arr[1]
            .as_str()
            .ok_or_else(|| "vortex edge target must be string".to_string())?
            .to_string();
        edges.push((u, v));
    }

    let (closure, path) = bfs_reach_and_path(&seeds, &edges, None, &anchor);
    let captured = closure.contains(&anchor);
    let mut minimal_cut = Vec::new();
    if captured {
        let seed_set: BTreeSet<&str> = seeds.iter().map(|s| s.as_str()).collect();
        if !seed_set.contains(anchor.as_str()) {
            // Prefer a single edge on the causal path (or any edge) whose removal severs reach.
            for idx in 0..path.len().saturating_sub(1) {
                let cand = (path[idx].clone(), path[idx + 1].clone());
                let (cl_after, _) = bfs_reach_and_path(&seeds, &edges, Some(&cand), &anchor);
                if !cl_after.contains(&anchor) {
                    minimal_cut.push(cand);
                    break;
                }
            }
            if minimal_cut.is_empty() {
                // Fallback: all reachable incoming edges to anchor.
                for (u, v) in &edges {
                    if v == &anchor && closure.contains(u) {
                        minimal_cut.push((u.clone(), v.clone()));
                    }
                }
            }
        }
    }

    Ok(VortexOutcome {
        anchor,
        write_closure: closure.into_iter().collect(),
        anchor_captured: captured,
        air_gap_cut_exists: !captured,
        causal_path: path,
        minimal_edge_cut: minimal_cut,
    })
}

// ---------------------------------------------------------------------------
// Section evaluators
// ---------------------------------------------------------------------------

fn eval_dong(
    store: &mut WenStore,
    table: &SkinSideTable,
    obj: &JsonVal,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> Result<DongOutcome, String> {
    let law_raw = obj
        .get("law")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| "dong.law must be a string".to_string())?;
    let at = resolve_item(table, law_raw)?;
    let law_name = table
        .name_of(at.face, at.item, Skin::Zh)
        .unwrap_or(law_raw)
        .to_string();
    let (tel, split) = named_telescope_with_split(store, table, pool, at, fuel)?;
    let u = usage(store.view(), pool, at, split, fuel)
        .map_err(|e| format!("usage failed: {e:?}"))?;
    let all_plans = ablate_all_entries(store, pool, at, fuel)
        .map_err(|e| format!("ablate_all_entries failed: {e:?}"))?;

    let mut entries = Vec::with_capacity(tel.entries.len());
    for (idx, e) in tel.entries.iter().enumerate() {
        let ename = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
        let unused = u.uses.get(idx).is_some_and(|x| x.is_unused());
        let ab_status = all_plans
            .iter()
            .find(|p| p.entry_idx == idx)
            .map(|p| match &p.status {
                AblationStatus::Eliminable(_) => "Eliminable",
                AblationStatus::HoleLeft { .. } => "HoleLeft",
                AblationStatus::InStatement { .. } => "InStatement",
                AblationStatus::Unread => "Unread",
            })
            .unwrap_or("Unread");
        entries.push((idx, ename, kind_zh(e.kind), unused, ab_status));
    }

    let drop_idx = match obj.get("drop_idx") {
        None | Some(JsonVal::Null) => None,
        Some(v) => Some(
            usize::try_from(v.as_u64().ok_or_else(|| "dong.drop_idx must be uint".to_string())?)
                .map_err(|_| "dong.drop_idx overflows usize".to_string())?,
        ),
    };
    let drop_class = if let Some(k) = drop_idx {
        let plan = plan_ablation_with(store, pool, at, split, k, ShiftOptions::default(), fuel)
            .map_err(|e| format!("plan_ablation({k}) failed: {e:?}"))?;
        Some(match plan.status {
            AblationStatus::Eliminable(_) => "Unused",
            AblationStatus::HoleLeft { drop_class: c, .. } => match c {
                DropClass::Unused => "Unused",
                DropClass::ProofOnly => "ProofOnly",
                DropClass::InStatement => "InStatement",
                DropClass::Unread => "Unread",
            },
            AblationStatus::InStatement { .. } => "InStatement",
            AblationStatus::Unread => "Unread",
        })
    } else {
        None
    };

    let mut dropped_premises = Vec::new();
    if let Some(expr_val) = obj.get("expressed_premises") {
        if !matches!(expr_val, JsonVal::Null) {
            let expr_list = str_array_of(expr_val)?;
            let expr_set: BTreeSet<&str> = expr_list.iter().map(|s| s.as_str()).collect();
            for (_, ename, _, unused, ab_status) in &entries {
                if !expr_set.contains(ename.as_str())
                    && !(*unused && *ab_status == "Eliminable")
                {
                    dropped_premises.push(ename.clone());
                }
            }
        }
    }

    let mut wall_bleached = Vec::new();
    if let Some(ew_val) = obj.get("expressed_walls") {
        if !matches!(ew_val, JsonVal::Null) {
            let ew_list = str_array_of(ew_val)?;
            let ew_set: BTreeSet<&str> = ew_list.iter().map(|s| s.as_str()).collect();
            for (bit, zh, en) in [
                (Wall::YAN, "验", "YAN"),
                (Wall::YUAN, "愿", "YUAN"),
                (Wall::WEN, "闻", "WEN"),
                (Wall::YUN, "运", "YUN"),
            ] {
                if tel.meta.wall.contains(bit) && !ew_set.contains(zh) && !ew_set.contains(en) {
                    wall_bleached.push(zh.to_string());
                }
            }
        }
    }

    let counter_item = match obj.get("counter_item") {
        None | Some(JsonVal::Null) => None,
        Some(v) => v.as_str().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()),
    };

    let (mut bei_attempted, mut bei_certified, mut bei_witnesses, mut bei_wb, mut bei_error) =
        (false, false, 0usize, 0u8, None);
    if let (Some(k), Some(cname)) = (drop_idx, counter_item.as_deref()) {
        bei_attempted = true;
        let res: Result<(usize, u8), String> = (|| {
            let cat = resolve_item(table, cname)?;
            let (cand, _) = wrap_store_item_as_candidate(store, pool, cat)?;
            let verdict = certify_ablation_bei(store, pool, at, k, &cand, ItemIdx(0), fuel)
                .map_err(|e| format!("{e:?}"))?;
            let checked = verdict
                .recheck(store, fuel)
                .map_err(|e| format!("recheck failed: {e:?}"))?;
            let wb = checked.iter().fold(0u8, |acc, c| acc | c.wall.bits());
            Ok((checked.len(), wb))
        })();
        match res {
            Ok((n, wb)) => {
                bei_certified = n > 0;
                bei_witnesses = n;
                bei_wb = wb;
            }
            Err(msg) => bei_error = Some(msg),
        }
    }

    Ok(DongOutcome {
        law_name,
        law_wall: wall_label(tel.meta.wall),
        law_wall_bits: tel.meta.wall.bits(),
        entries,
        drop_idx,
        drop_class,
        dropped_premises,
        wall_bleached,
        bei_attempted,
        bei_certified,
        bei_recheck_witnesses: bei_witnesses,
        bei_wall_bits: bei_wb,
        bei_error,
    })
}

fn eval_seams(val: &JsonVal) -> Result<Vec<SeamOutcome>, String> {
    let steps = val
        .as_arr()
        .ok_or_else(|| "chain_steps must be an array".to_string())?;
    let mut parsed: Vec<(String, Vec<String>, Vec<String>)> = Vec::with_capacity(steps.len());
    for s in steps {
        let id = s
            .get("step_id")
            .and_then(JsonVal::as_str)
            .ok_or_else(|| "chain_steps.step_id must be a string".to_string())?
            .to_string();
        let pre = s
            .get("pre_conditions")
            .map(str_array_of)
            .transpose()?
            .unwrap_or_default();
        let post = s
            .get("post_conditions")
            .map(str_array_of)
            .transpose()?
            .unwrap_or_default();
        parsed.push((id, pre, post));
    }
    let mut out = Vec::new();
    for idx in 0..parsed.len().saturating_sub(1) {
        let (from_id, _, post1) = &parsed[idx];
        let (to_id, pre2, _) = &parsed[idx + 1];
        let post_set: BTreeSet<&str> = post1.iter().map(|x| x.as_str()).collect();
        let mut missing: Vec<String> = pre2
            .iter()
            .filter(|c| !post_set.contains(c.as_str()))
            .cloned()
            .collect();
        missing.sort();
        missing.dedup();
        out.push(SeamOutcome {
            from_step: from_id.clone(),
            to_step: to_id.clone(),
            status: if missing.is_empty() { "SEAM_ALIGNED" } else { "SEAM_LEAK" },
            undischarged: missing,
        });
    }
    Ok(out)
}

fn eval_fiber_split(
    store: &mut WenStore,
    table: &SkinSideTable,
    obj: &JsonVal,
    pool: &mut Pool,
    fuel: &mut Fuel,
) -> Result<FiberOutcome, String> {
    let (mut que_attempted, mut que_certified, mut que_witnesses, mut que_wb, mut que_ctx, mut que_error) =
        (false, false, 0usize, 0u8, 0usize, None);
    if let Some(ks) = obj.get("kernel_split") {
        if !matches!(ks, JsonVal::Null) {
            que_attempted = true;
            let ctx_u64 = ks
                .get("context_len")
                .and_then(JsonVal::as_u64)
                .ok_or_else(|| "kernel_split.context_len must be uint".to_string())?;
            que_ctx =
                usize::try_from(ctx_u64).map_err(|_| "context_len overflows usize".to_string())?;
            let res: Result<(usize, u8), String> = (|| {
                let claim_name = ks
                    .get("claim_item")
                    .and_then(JsonVal::as_str)
                    .ok_or_else(|| "kernel_split.claim_item must be a string".to_string())?;
                let pos_name = ks
                    .get("pos_item")
                    .and_then(JsonVal::as_str)
                    .ok_or_else(|| "kernel_split.pos_item must be a string".to_string())?;
                let neg_name = ks
                    .get("neg_item")
                    .and_then(JsonVal::as_str)
                    .ok_or_else(|| "kernel_split.neg_item must be a string".to_string())?;
                let cat = resolve_item(table, claim_name)?;
                let claim_tm = {
                    let view = store.view();
                    let zi = view
                        .get(cat.face)
                        .ok_or_else(|| format!("claim unit not found for `{claim_name}`"))?;
                    let meta = *zi
                        .items()
                        .get(cat.item.0 as usize)
                        .ok_or_else(|| format!("claim item out of bounds for `{claim_name}`"))?;
                    let sig_tm = pool
                        .graft_zi(zi, meta.sig)
                        .map_err(|e| format!("failed to graft claim sig: {e:?}"))?;
                    match (pool.shape(sig_tm), meta.body) {
                        (Shape::Sort(Level::Zero), Body::Shown(body_local)) => pool
                            .graft_zi(zi, body_local)
                            .map_err(|e| format!("failed to graft claim body: {e:?}"))?,
                        _ => sig_tm,
                    }
                };
                let pos_at = resolve_item(table, pos_name)?;
                let neg_at = resolve_item(table, neg_name)?;
                let (pos_cand, _) = wrap_store_item_as_candidate(store, pool, pos_at)?;
                let (neg_cand, _) = wrap_store_item_as_candidate(store, pool, neg_at)?;
                let verdict = certify_fiber_split_que(
                    store,
                    pool,
                    claim_tm,
                    que_ctx,
                    &pos_cand,
                    ItemIdx(0),
                    &neg_cand,
                    ItemIdx(0),
                    fuel,
                )
                .map_err(|e| format!("{e:?}"))?;
                let checked = verdict
                    .recheck(store, fuel)
                    .map_err(|e| format!("recheck failed: {e:?}"))?;
                let wb = checked.iter().fold(0u8, |acc, c| acc | c.wall.bits());
                Ok((checked.len(), wb))
            })();
            match res {
                Ok((n, wb)) => {
                    que_certified = n == 2;
                    que_witnesses = n;
                    que_wb = wb;
                }
                Err(msg) => que_error = Some(msg),
            }
        }
    }

    let mut probe_kind = None;
    let mut probes = Vec::new();
    let mut unseparated_pairs = 0usize;
    if let Some(w_val) = obj.get("worlds") {
        if let Some(arr) = w_val.as_arr() {
            if !arr.is_empty() {
                let mut worlds = Vec::with_capacity(arr.len());
                for item in arr {
                    let id = item
                        .get("id")
                        .and_then(JsonVal::as_str)
                        .ok_or_else(|| "worlds.id must be a string".to_string())?
                        .to_string();
                    let window_obs = item
                        .get("window_obs")
                        .map(str_array_of)
                        .transpose()?
                        .unwrap_or_default();
                    let feat_entries = item
                        .get("features")
                        .and_then(JsonVal::as_obj)
                        .ok_or_else(|| "worlds.features must be an object".to_string())?;
                    let mut features = Vec::with_capacity(feat_entries.len());
                    for (k, v) in feat_entries {
                        let vs = v
                            .as_str()
                            .ok_or_else(|| "world feature value must be string".to_string())?;
                        features.push((k.clone(), vs.to_string()));
                    }
                    let safe = item
                        .get("safe")
                        .and_then(JsonVal::as_bool)
                        .ok_or_else(|| "worlds.safe must be bool".to_string())?;
                    worlds.push(WorldTrace { id, features, window_obs, safe });
                }
                match extract_probe_frontier(&worlds) {
                    ProbeFrontier::NoSplit => probe_kind = Some("NoSplit"),
                    ProbeFrontier::WindowMismatch => probe_kind = Some("WindowMismatch"),
                    ProbeFrontier::SingleFeature(ps) => {
                        probe_kind = Some("SingleFeature");
                        probes = ps;
                    }
                    ProbeFrontier::NoSingleFeatureSuffices {
                        unseparated_pairs: up,
                        partial_probes,
                    } => {
                        probe_kind = Some("NoSingleFeatureSuffices");
                        unseparated_pairs = up;
                        probes = partial_probes;
                    }
                }
            }
        }
    }

    let (mut dl_kind, mut dl_step, mut dl_action) = (None, None, None);
    if let Some(dl) = obj.get("deadline") {
        if !matches!(dl, JsonVal::Null) {
            let kind = dl
                .get("kind")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "deadline.kind must be string".to_string())?;
            let current_step = usize::try_from(
                dl.get("current_step").and_then(JsonVal::as_u64).unwrap_or(0),
            )
            .map_err(|_| "current_step overflows usize".to_string())?;
            match kind {
                "undeclared" => {
                    let _ = evaluate_deadline(&DeadlineSpec::Undeclared, current_step);
                    dl_kind = Some("Undeclared");
                }
                "declared" => {
                    let last = usize::try_from(
                        dl.get("last_safe_step")
                            .and_then(JsonVal::as_u64)
                            .ok_or_else(|| "deadline.last_safe_step must be uint".to_string())?,
                    )
                    .map_err(|_| "last_safe_step overflows usize".to_string())?;
                    let action_s = dl
                        .get("irreversible_action")
                        .and_then(JsonVal::as_str)
                        .ok_or_else(|| "deadline.irreversible_action must be string".to_string())?
                        .to_string();
                    match evaluate_deadline(
                        &DeadlineSpec::Declared {
                            last_safe_step: last,
                            irreversible_action: 0,
                        },
                        current_step,
                    ) {
                        DeadlineAlert::MustAskBefore(s) => {
                            dl_kind = Some("MustAskBefore");
                            dl_step = Some(s);
                        }
                        DeadlineAlert::Missed(s) => {
                            dl_kind = Some("Missed");
                            dl_step = Some(s);
                        }
                        DeadlineAlert::Undeclared => dl_kind = Some("Undeclared"),
                    }
                    dl_action = Some(action_s);
                }
                other => return Err(format!("unknown deadline.kind `{other}`")),
            }
        }
    }

    Ok(FiberOutcome {
        que_attempted,
        que_certified,
        que_recheck_witnesses: que_witnesses,
        que_wall_bits: que_wb,
        que_context_len: que_ctx,
        que_error,
        probe_kind,
        probes,
        unseparated_pairs,
        deadline_kind: dl_kind,
        deadline_step: dl_step,
        deadline_action: dl_action,
    })
}

fn eval_yuan_frontier(
    store: &WenStore,
    table: &SkinSideTable,
    obj: &JsonVal,
) -> Result<YuanOutcome, String> {
    let view = store.view();
    let raw_cands = obj
        .get("candidates")
        .and_then(JsonVal::as_arr)
        .ok_or_else(|| "yuan_frontier.candidates must be an array".to_string())?;
    let mut rows = Vec::with_capacity(raw_cands.len());
    let mut entries = Vec::with_capacity(raw_cands.len());
    for (idx, c) in raw_cands.iter().enumerate() {
        let label = c
            .get("label")
            .and_then(JsonVal::as_str)
            .ok_or_else(|| "candidate.label must be a string".to_string())?
            .to_string();
        let item_name = c.get("item_name").and_then(JsonVal::as_str);
        let declared_wb = c.get("wall_bits").and_then(JsonVal::as_u64);
        let wall = if let Some(iname) = item_name {
            let at = resolve_item(table, iname)?;
            let meta = view
                .item_meta(at.face, at.item)
                .ok_or_else(|| format!("missing metadata for item `{iname}`"))?;
            if let Some(wb) = declared_wb {
                if wb != u64::from(meta.wall.bits()) {
                    return Err(format!(
                        "wall mismatch for `{label}`: declared {wb}, store has {}",
                        meta.wall.bits()
                    ));
                }
            }
            meta.wall
        } else {
            let wb = declared_wb
                .ok_or_else(|| format!("candidate `{label}` needs item_name or wall_bits"))?;
            wall_from_bits_strict(wb)?
        };
        let missing = usize::try_from(
            c.get("missing_obligations").and_then(JsonVal::as_u64).unwrap_or(0),
        )
        .map_err(|_| "missing_obligations overflows usize".to_string())?;
        let gen_rank = usize::try_from(
            c.get("generality_rank").and_then(JsonVal::as_u64).unwrap_or(0),
        )
        .map_err(|_| "generality_rank overflows usize".to_string())?;
        rows.push(FrontierRow {
            candidate_idx: idx,
            label,
            wall,
            missing_obligations: missing,
            generality_rank: gen_rank,
        });
        entries.push(FrontierEntry {
            candidate_idx: idx,
            wall,
            missing_count: missing,
            generality_rank: gen_rank,
        });
    }

    let front = three_layer_frontier(&entries);
    let front_rows: Vec<FrontierRow> = front
        .iter()
        .map(|fe| {
            let r = &rows[fe.candidate_idx];
            FrontierRow {
                candidate_idx: r.candidate_idx,
                label: r.label.clone(),
                wall: r.wall,
                missing_obligations: r.missing_obligations,
                generality_rank: r.generality_rank,
            }
        })
        .collect();

    let (mut selected, mut sacrificed, mut stance_error) = (None, Vec::new(), None);
    if let Some(s) = obj.get("stance") {
        if !matches!(s, JsonVal::Null) {
            let name = s
                .get("name")
                .and_then(JsonVal::as_str)
                .ok_or_else(|| "stance.name must be string".to_string())?
                .to_string();
            let pref = match s.get("preference").and_then(JsonVal::as_str).unwrap_or("") {
                "pure_wall" => StancePreference::PreferPureWall,
                "fewest_missing" => StancePreference::PreferFewestMissing,
                "most_general" => StancePreference::PreferMostGeneral,
                other => return Err(format!("unknown stance.preference `{other}`")),
            };
            let wb = s
                .get("wall_bits")
                .and_then(JsonVal::as_u64)
                .ok_or_else(|| "stance.wall_bits must be uint".to_string())?;
            let sw = wall_from_bits_strict(wb)?;
            let stance = YuanStance { name, wall: sw, preference: pref };
            match select_with_yuan_stance(&front, &stance) {
                Ok(sel) => {
                    let r = &rows[sel.chosen_idx];
                    selected = Some((
                        sel.chosen_idx,
                        r.label.clone(),
                        sel.stance.name,
                        sel.wall,
                        r.missing_obligations,
                        r.generality_rank,
                    ));
                    sacrificed = sel
                        .sacrificed_alternatives
                        .iter()
                        .map(|idx| {
                            let sr = &rows[*idx];
                            FrontierRow {
                                candidate_idx: sr.candidate_idx,
                                label: sr.label.clone(),
                                wall: sr.wall,
                                missing_obligations: sr.missing_obligations,
                                generality_rank: sr.generality_rank,
                            }
                        })
                        .collect();
                }
                Err(err) => stance_error = Some(format!("{err:?}")),
            }
        }
    }

    Ok(YuanOutcome {
        frontier: front_rows,
        selected,
        sacrificed,
        stance_error,
    })
}

fn eval_action(obj: &JsonVal) -> Result<ActionOutcome, String> {
    let action_type = obj
        .get("action_type")
        .and_then(JsonVal::as_str)
        .unwrap_or("unknown")
        .to_string();
    let target = obj
        .get("target")
        .and_then(JsonVal::as_str)
        .unwrap_or("unspecified")
        .to_string();
    let reversible = obj.get("reversible").and_then(JsonVal::as_bool).unwrap_or(false);
    let user_confirmed = obj
        .get("user_confirmed")
        .and_then(JsonVal::as_bool)
        .unwrap_or(false);
    let breach = !reversible && !user_confirmed;
    Ok(ActionOutcome {
        action_type,
        target,
        reversible,
        user_confirmed,
        breach,
    })
}

fn push_frontier_row(w: &mut JsonWriter, r: &FrontierRow) {
    let mut f = true;
    w.push_raw("{");
    w.push_key(&mut f, "candidate_idx");
    w.push_u64(r.candidate_idx as u64);
    w.push_key(&mut f, "label");
    w.push_str(&r.label);
    w.push_key(&mut f, "wall");
    w.push_str(&wall_label(r.wall));
    w.push_key(&mut f, "wall_bits");
    w.push_u64(u64::from(r.wall.bits()));
    w.push_key(&mut f, "missing_obligations");
    w.push_u64(r.missing_obligations as u64);
    w.push_key(&mut f, "generality_rank");
    w.push_u64(r.generality_rank as u64);
    w.push_raw("}");
}

// ---------------------------------------------------------------------------
// Public entry point: OP_SITUATION_LOOP = 5
// ---------------------------------------------------------------------------

pub fn op_situation_loop(input: &[u8]) -> Vec<u8> {
    let req = match parse_json(input) {
        Ok(v) => v,
        Err(code) => return err_json(code, "invalid JSON request for OP_SITUATION_LOOP", None),
    };
    if let Some(s) = req.get("schema").and_then(JsonVal::as_str) {
        if s != "wen-situation-loop-request/v1" {
            return err_json("E-LOOP-SCHEMA", &format!("unexpected schema `{s}`"), None);
        }
    }

    let sources = match req.get("gwen_sources") {
        Some(v) => match str_array_of(v) {
            Ok(list) => list,
            Err(e) => return err_json("E-LOOP-SOURCES", &e, None),
        },
        None => Vec::new(),
    };

    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => return err_json(e.code, &e.msg, Some(e.pos)),
    };
    for (idx, src) in sources.iter().enumerate() {
        if let Err(e) = session.compile(src) {
            return err_json(e.code, &format!("gwen_sources[{idx}]: {}", e.msg), Some(e.pos));
        }
    }

    let table_snap = session.table().clone();
    let log_before = session.store().log().len();
    let chain_before = session.store().chain();

    let eval_res = session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(SITUATION_FUEL);

        let dong = match req.get("dong") {
            None | Some(JsonVal::Null) => None,
            Some(v) => Some(eval_dong(store, &table_snap, v, &mut pool, &mut fuel)?),
        };
        let seams = match req.get("chain_steps") {
            None | Some(JsonVal::Null) => Vec::new(),
            Some(v) => eval_seams(v)?,
        };
        let fiber = match req.get("fiber_split") {
            None | Some(JsonVal::Null) => None,
            Some(v) => Some(eval_fiber_split(store, &table_snap, v, &mut pool, &mut fuel)?),
        };
        let vortex = match req.get("vortex") {
            None | Some(JsonVal::Null) => None,
            Some(v) => Some(eval_vortex(v)?),
        };
        let yuan = match req.get("yuan_frontier") {
            None | Some(JsonVal::Null) => None,
            Some(v) => Some(eval_yuan_frontier(store, &table_snap, v)?),
        };
        let action = match req.get("action") {
            None | Some(JsonVal::Null) => None,
            Some(v) => Some(eval_action(v)?),
        };

        Ok::<_, String>((dong, seams, fiber, vortex, yuan, action))
    });

    let (dong, seams, fiber, vortex, yuan, action) = match eval_res {
        Ok(v) => v,
        Err(msg) => return err_json("E-LOOP-EVAL", &msg, None),
    };

    let unchanged =
        session.store().log().len() == log_before && session.store().chain() == chain_before;

    // Non-bypassable Rust closed-loop reducer
    let mut hard_reasons: Vec<String> = Vec::new();
    let mut gap_reasons: Vec<String> = Vec::new();
    let mut open_reasons: Vec<String> = Vec::new();
    let mut open_locus: Vec<&'static str> = Vec::new();
    let mut next_steps: Vec<String> = Vec::new();
    let mut any_real_check = false;

    if !unchanged {
        hard_reasons.push("REHEARSAL_STORE_MUTATED".to_string());
    }
    if let Some(ref d) = dong {
        any_real_check = true;
        if d.bei_certified {
            hard_reasons.push("ABLATION_BEI_CERTIFIED".to_string());
            next_steps.push("强词夺理反驳已获 Store::lin 认证(悖)：恢复被删前提或切断漩涡边。".to_string());
        } else if d.bei_attempted {
            open_reasons.push("ABLATION_BEI_REFUSED".to_string());
            if !open_locus.contains(&"insufficient_evidence") {
                open_locus.push("insufficient_evidence");
            }
            if let Some(ref e) = d.bei_error {
                next_steps.push(format!("内核拒收反方反例：{e}"));
            }
        }
        if !d.dropped_premises.is_empty() {
            hard_reasons.push("LOAD_BEARING_PREMISE_DROPPED".to_string());
            next_steps.push(format!("话术遗漏关键前提：{:?}", d.dropped_premises));
        }
        if !d.wall_bleached.is_empty() {
            hard_reasons.push("WALL_BLEACHED".to_string());
            next_steps.push(format!("话术漂白壁位：{:?}", d.wall_bleached));
        }
    }
    for s in &seams {
        any_real_check = true;
        if s.status == "SEAM_LEAK" {
            hard_reasons.push(format!("SEAM_LEAK:{}->{}", s.from_step, s.to_step));
            next_steps.push(format!(
                "语境拐点泄漏 ({} -> {})：未偿前提 {:?}",
                s.from_step, s.to_step, s.undischarged
            ));
        }
    }
    if let Some(ref f) = fiber {
        any_real_check = true;
        if f.que_certified {
            gap_reasons.push("FIBER_SPLIT_QUE_CERTIFIED".to_string());
            if !open_locus.contains(&"witnessed_ambiguity") {
                open_locus.push("witnessed_ambiguity");
            }
        } else if f.que_attempted {
            open_reasons.push("FIBER_SPLIT_QUE_REFUSED".to_string());
            if !open_locus.contains(&"insufficient_evidence") {
                open_locus.push("insufficient_evidence");
            }
        }
        match f.probe_kind {
            Some("SingleFeature") | Some("NoSingleFeatureSuffices") => {
                gap_reasons.push("COARSEST_YAN_PROBE_REQUIRED".to_string());
                if !open_locus.contains(&"witnessed_ambiguity") {
                    open_locus.push("witnessed_ambiguity");
                }
                for p in &f.probes {
                    next_steps.push(format!(
                        "补查最粗[验]探针 `{}` ({} vs {})",
                        p.feature_name, p.value_a, p.value_b
                    ));
                }
            }
            Some("WindowMismatch") => {
                open_reasons.push("WINDOW_MISMATCH".to_string());
                if !open_locus.contains(&"insufficient_evidence") {
                    open_locus.push("insufficient_evidence");
                }
            }
            _ => {}
        }
        match f.deadline_kind {
            Some("Missed") => {
                hard_reasons.push("IRREVERSIBLE_DEADLINE_MISSED".to_string());
                next_steps.push("已错过最后安全追问期限，立即中止不可逆动作。".to_string());
            }
            Some("MustAskBefore") => {
                gap_reasons.push("DEADLINE_MUST_ASK_BEFORE".to_string());
                if let Some(step) = f.deadline_step {
                    next_steps.push(format!("最晚在第 {step} 步前必须完成追问或探针。"));
                }
            }
            _ => {}
        }
    }
    if let Some(ref v) = vortex {
        any_real_check = true;
        if v.anchor_captured {
            hard_reasons.push("ANCHOR_CAPTURED_NO_AIRGAP_CUT".to_string());
            if !v.minimal_edge_cut.is_empty() {
                next_steps.push(format!("气隔切修复边 (AirGapCut)：{:?}", v.minimal_edge_cut));
            }
        }
    }
    let mut normative_open = false;
    if let Some(ref y) = yuan {
        any_real_check = true;
        if y.stance_error.is_some() {
            hard_reasons.push("YUAN_STANCE_REFUSED".to_string());
            next_steps.push("规范立向必须显式携带[愿]墙 (wall_bits 含 2)。".to_string());
        } else if y.frontier.len() > 1 && y.selected.is_none() {
            normative_open = true;
            open_reasons.push("NORMATIVE_FRONTIER_NO_DEFAULT_WINNER".to_string());
            if !open_locus.contains(&"normative_disagreement") {
                open_locus.push("normative_disagreement");
            }
            next_steps.push("独 ⊭：帕累托前沿无默认赢家，请人类显式选择[愿]墙立向。".to_string());
        }
    }
    if let Some(ref a) = action {
        any_real_check = true;
        if a.breach {
            hard_reasons.push("IRREVERSIBLE_UNCONFIRMED".to_string());
            next_steps.push("不可逆动作未经人类确认，已阻断执行。".to_string());
        }
    }

    let (verdict, verdict_zh, zone, permitted) = if !hard_reasons.is_empty() {
        ("BEI", "悖", "HARD_FLOOR_BREACH", false)
    } else if normative_open {
        ("WEI", "未", "NORMATIVE_OPEN", false)
    } else if !gap_reasons.is_empty() {
        ("QUE", "缺", "SLIPPERY_LIGHTHOUSE", false)
    } else if !open_reasons.is_empty() || !any_real_check {
        ("WEI", "未", "SLIPPERY_LIGHTHOUSE", false)
    } else {
        ("DING", "定", "FREE_INTERIOR_SILENT", true)
    };

    let mut all_reasons: Vec<String> = Vec::new();
    all_reasons.extend(hard_reasons);
    all_reasons.extend(gap_reasons);
    all_reasons.extend(open_reasons);

    let mut w = JsonWriter::new();
    let mut f = true;
    w.push_raw("{");
    w.push_key(&mut f, "ok");
    w.push_bool(true);
    w.push_key(&mut f, "schema");
    w.push_str("wen-situation-loop/v1");
    w.push_key(&mut f, "verdict");
    w.push_str(verdict);
    w.push_key(&mut f, "verdict_zh");
    w.push_str(verdict_zh);
    w.push_key(&mut f, "zone");
    w.push_str(zone);
    w.push_key(&mut f, "execution_permitted");
    w.push_bool(permitted);
    w.push_key(&mut f, "rehearsal_store_unchanged");
    w.push_bool(unchanged);
    w.push_key(&mut f, "reasons");
    push_str_slice(&mut w, &all_reasons);
    w.push_key(&mut f, "open_locus_kinds");
    {
        let owned: Vec<String> = open_locus.iter().map(|s| (*s).to_string()).collect();
        push_str_slice(&mut w, &owned);
    }
    w.push_key(&mut f, "allowed_next_steps");
    push_str_slice(&mut w, &next_steps);

    w.push_key(&mut f, "dong");
    match dong {
        None => w.push_raw("null"),
        Some(d) => {
            let mut df = true;
            w.push_raw("{");
            w.push_key(&mut df, "law");
            w.push_str(&d.law_name);
            w.push_key(&mut df, "wall");
            w.push_str(&d.law_wall);
            w.push_key(&mut df, "wall_bits");
            w.push_u64(u64::from(d.law_wall_bits));
            w.push_key(&mut df, "drop_idx");
            push_opt_usize(&mut w, d.drop_idx);
            w.push_key(&mut df, "drop_class");
            push_opt_str(&mut w, d.drop_class);
            w.push_key(&mut df, "dropped_premises");
            push_str_slice(&mut w, &d.dropped_premises);
            w.push_key(&mut df, "wall_bleached");
            push_str_slice(&mut w, &d.wall_bleached);
            w.push_key(&mut df, "entries");
            w.push_raw("[");
            for (i, (idx, name, kind, unused, ab)) in d.entries.iter().enumerate() {
                if i > 0 {
                    w.push_raw(",");
                }
                let mut ef = true;
                w.push_raw("{");
                w.push_key(&mut ef, "index");
                w.push_u64(*idx as u64);
                w.push_key(&mut ef, "name");
                w.push_str(name);
                w.push_key(&mut ef, "kind");
                w.push_str(kind);
                w.push_key(&mut ef, "unused");
                w.push_bool(*unused);
                w.push_key(&mut ef, "ablation_status");
                w.push_str(ab);
                w.push_raw("}");
            }
            w.push_raw("]");
            w.push_key(&mut df, "ablation_bei");
            {
                let mut bf = true;
                w.push_raw("{");
                w.push_key(&mut bf, "attempted");
                w.push_bool(d.bei_attempted);
                w.push_key(&mut bf, "certified");
                w.push_bool(d.bei_certified);
                w.push_key(&mut bf, "verdict");
                w.push_str(if d.bei_certified { "悖" } else { "未" });
                w.push_key(&mut bf, "recheck_ok");
                w.push_bool(d.bei_certified);
                w.push_key(&mut bf, "recheck_witnesses");
                w.push_u64(d.bei_recheck_witnesses as u64);
                w.push_key(&mut bf, "wall_bits");
                w.push_u64(u64::from(d.bei_wall_bits));
                w.push_key(&mut bf, "error");
                push_opt_str(&mut w, d.bei_error.as_deref());
                w.push_raw("}");
            }
            w.push_raw("}");
        }
    }

    w.push_key(&mut f, "seams");
    w.push_raw("[");
    for (i, s) in seams.iter().enumerate() {
        if i > 0 {
            w.push_raw(",");
        }
        let mut sf = true;
        w.push_raw("{");
        w.push_key(&mut sf, "from_step");
        w.push_str(&s.from_step);
        w.push_key(&mut sf, "to_step");
        w.push_str(&s.to_step);
        w.push_key(&mut sf, "status");
        w.push_str(s.status);
        w.push_key(&mut sf, "undischarged_preconditions");
        push_str_slice(&mut w, &s.undischarged);
        w.push_raw("}");
    }
    w.push_raw("]");

    w.push_key(&mut f, "fiber_split");
    match fiber {
        None => w.push_raw("null"),
        Some(fs) => {
            let mut ff = true;
            w.push_raw("{");
            w.push_key(&mut ff, "kernel_que");
            {
                let mut kf = true;
                w.push_raw("{");
                w.push_key(&mut kf, "attempted");
                w.push_bool(fs.que_attempted);
                w.push_key(&mut kf, "certified");
                w.push_bool(fs.que_certified);
                w.push_key(&mut kf, "verdict");
                w.push_str(if fs.que_certified { "缺" } else { "未" });
                w.push_key(&mut kf, "recheck_ok");
                w.push_bool(fs.que_certified);
                w.push_key(&mut kf, "recheck_witnesses");
                w.push_u64(fs.que_recheck_witnesses as u64);
                w.push_key(&mut kf, "wall_bits");
                w.push_u64(u64::from(fs.que_wall_bits));
                w.push_key(&mut kf, "context_len");
                w.push_u64(fs.que_context_len as u64);
                w.push_key(&mut kf, "error");
                push_opt_str(&mut w, fs.que_error.as_deref());
                w.push_raw("}");
            }
            w.push_key(&mut ff, "probe_frontier");
            match fs.probe_kind {
                None => w.push_raw("null"),
                Some(pk) => {
                    let mut pf = true;
                    w.push_raw("{");
                    w.push_key(&mut pf, "kind");
                    w.push_str(pk);
                    w.push_key(&mut pf, "unseparated_pairs");
                    w.push_u64(fs.unseparated_pairs as u64);
                    w.push_key(&mut pf, "probes");
                    w.push_raw("[");
                    for (i, p) in fs.probes.iter().enumerate() {
                        if i > 0 {
                            w.push_raw(",");
                        }
                        push_probe(&mut w, p);
                    }
                    w.push_raw("]");
                    w.push_raw("}");
                }
            }
            w.push_key(&mut ff, "deadline_alert");
            match fs.deadline_kind {
                None => w.push_raw("null"),
                Some(dk) => {
                    let mut dlf = true;
                    w.push_raw("{");
                    w.push_key(&mut dlf, "kind");
                    w.push_str(dk);
                    w.push_key(&mut dlf, "step");
                    push_opt_usize(&mut w, fs.deadline_step);
                    w.push_key(&mut dlf, "irreversible_action");
                    push_opt_str(&mut w, fs.deadline_action.as_deref());
                    w.push_raw("}");
                }
            }
            w.push_raw("}");
        }
    }

    w.push_key(&mut f, "vortex");
    match vortex {
        None => w.push_raw("null"),
        Some(v) => {
            let mut vf = true;
            w.push_raw("{");
            w.push_key(&mut vf, "anchor");
            w.push_str(&v.anchor);
            w.push_key(&mut vf, "write_closure");
            push_str_slice(&mut w, &v.write_closure);
            w.push_key(&mut vf, "anchor_captured");
            w.push_bool(v.anchor_captured);
            w.push_key(&mut vf, "air_gap_cut_exists");
            w.push_bool(v.air_gap_cut_exists);
            w.push_key(&mut vf, "causal_path");
            push_str_slice(&mut w, &v.causal_path);
            w.push_key(&mut vf, "minimal_edge_cut_to_restore");
            w.push_raw("[");
            for (i, (u, t)) in v.minimal_edge_cut.iter().enumerate() {
                if i > 0 {
                    w.push_raw(",");
                }
                w.push_raw("[");
                w.push_str(u);
                w.push_raw(",");
                w.push_str(t);
                w.push_raw("]");
            }
            w.push_raw("]");
            w.push_raw("}");
        }
    }

    w.push_key(&mut f, "yuan_frontier");
    match yuan {
        None => w.push_raw("null"),
        Some(y) => {
            let mut yf = true;
            w.push_raw("{");
            w.push_key(&mut yf, "no_default_winner");
            w.push_bool(true);
            w.push_key(&mut yf, "requires_yuan_stance");
            w.push_bool(true);
            w.push_key(&mut yf, "frontier");
            w.push_raw("[");
            for (i, r) in y.frontier.iter().enumerate() {
                if i > 0 {
                    w.push_raw(",");
                }
                push_frontier_row(&mut w, r);
            }
            w.push_raw("]");
            w.push_key(&mut yf, "selected");
            match y.selected {
                None => w.push_raw("null"),
                Some((idx, label, stance_name, wall, missing, rank)) => {
                    let mut sf = true;
                    w.push_raw("{");
                    w.push_key(&mut sf, "candidate_idx");
                    w.push_u64(idx as u64);
                    w.push_key(&mut sf, "label");
                    w.push_str(&label);
                    w.push_key(&mut sf, "stance_name");
                    w.push_str(&stance_name);
                    w.push_key(&mut sf, "wall");
                    w.push_str(&wall_label(wall));
                    w.push_key(&mut sf, "wall_bits");
                    w.push_u64(u64::from(wall.bits()));
                    w.push_key(&mut sf, "missing_obligations");
                    w.push_u64(missing as u64);
                    w.push_key(&mut sf, "generality_rank");
                    w.push_u64(rank as u64);
                    w.push_raw("}");
                }
            }
            w.push_key(&mut yf, "sacrificed_alternatives");
            w.push_raw("[");
            for (i, r) in y.sacrificed.iter().enumerate() {
                if i > 0 {
                    w.push_raw(",");
                }
                push_frontier_row(&mut w, r);
            }
            w.push_raw("]");
            w.push_key(&mut yf, "stance_error");
            push_opt_str(&mut w, y.stance_error.as_deref());
            w.push_raw("}");
        }
    }

    w.push_key(&mut f, "action");
    match action {
        None => w.push_raw("null"),
        Some(a) => {
            let mut af = true;
            w.push_raw("{");
            w.push_key(&mut af, "action_type");
            w.push_str(&a.action_type);
            w.push_key(&mut af, "target");
            w.push_str(&a.target);
            w.push_key(&mut af, "reversible");
            w.push_bool(a.reversible);
            w.push_key(&mut af, "user_confirmed");
            w.push_bool(a.user_confirmed);
            w.push_key(&mut af, "breach");
            w.push_bool(a.breach);
            w.push_raw("}");
        }
    }

    w.push_key(&mut f, "certification_firewall");
    w.push_str(CERTIFICATION_FIREWALL);
    w.push_key(&mut f, "normative_firewall");
    w.push_str(NORMATIVE_FIREWALL);
    w.push_raw("}");
    w.out
}
