//! Shared `#![no_std]` Stratum C Dong-Audit executor and non-bypassable
//! closed-loop verdict reducer.
//!
//! Eliminates duplication between `daoli-wen-native-wasm` (`OP_DONG_ASK_RECHECK`)
//! and `daoli-wen-m0` (`wen_m0 dong-audit`), with zero dependency on `daoli-wen-skin`,
//! zero floats, and `#![forbid(unsafe_code)]`.
//!
//! Critical soundness rule: [`wrap_store_item_as_candidate`] inspects the
//! store's own `ItemMeta` FIRST and rejects `Reach::In`, `Body::Posited`, and
//! `Wall::YUN` before sealing any candidate as `DraftBody::Hidden`.

#![forbid(unsafe_code)]

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, ItemMeta, Reach, Role, Wall};

use crate::ablate::{certify_ablation_bei, plan_ablation_with, AblationStatus};
use crate::probe_split::{
    certify_fiber_split_que, evaluate_deadline, extract_probe_frontier, select_with_yuan_stance,
    three_layer_frontier, CoarseProbe, DeadlineAlert, DeadlineSpec, FrontierEntry, ProbeFrontier,
    WorldTrace, YuanStance,
};
use crate::shift::{DropClass, ShiftOptions};
use crate::telescope::{telescope, EntryKind, Split};
use crate::usage::usage;
use crate::{Draft, DraftBody, ItemAt, Pool, Shape, WenStore};

pub const CERT_FIREWALL: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
pub const NORM_FIREWALL: &str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS";

pub fn wall_label(w: Wall) -> String {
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

pub fn wrap_store_item_as_candidate(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
) -> Result<(CandidateZi<Xing>, ItemMeta), String> {
    let view = store.view();
    let zi = view.get(at.face).ok_or_else(|| "unit not found".to_string())?;
    let meta = *zi
        .items()
        .get(at.item.0 as usize)
        .ok_or_else(|| "item index out of bounds".to_string())?;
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
        .map_err(|e| format!("graft sig failed: {e:?}"))?;
    let lv: Vec<Level> = (0..u16::from(meta.univ_params)).map(Level::Param).collect();
    let body_tm = pool.cst(at, &lv);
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
        .map_err(|e| format!("seal candidate failed: {e:?}"))?;
    Ok((cand, meta))
}

// =========================================================================
// Structured Audit Results
// =========================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeEntryInfo {
    pub index: usize,
    pub name: String,
    pub kind: &'static str,
    pub unused: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeAuditResult {
    pub ok: bool,
    pub wall: String,
    pub wall_bits: u8,
    pub entries: Vec<ScopeEntryInfo>,
    pub unused_entries: Vec<String>,
    pub dropped_premises: Vec<String>,
    pub wall_bleached: Vec<String>,
    pub error: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AblateAuditResult {
    pub ok: bool,
    pub drop_idx: usize,
    pub drop_class: &'static str,
    pub bei_certified: bool,
    pub bei_recheck_witnesses: usize,
    pub bei_error: Option<String>,
    pub error: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeamStepInput {
    pub id: String,
    pub pre: Vec<String>,
    pub post: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeamEdgeResult {
    pub from_step: String,
    pub to_step: String,
    pub status: &'static str,
    pub undischarged: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeamAuditResult {
    pub seams: Vec<SeamEdgeResult>,
    pub leak_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiberAuditResult {
    pub has_kernel: bool,
    pub que_certified: bool,
    pub que_recheck_witnesses: usize,
    pub que_error: Option<String>,
    pub probe_kind: Option<&'static str>,
    pub probes: Vec<CoarseProbe>,
    pub world_count: usize,
    pub deadline_kind: Option<&'static str>,
    pub deadline_step: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VortexAuditResult {
    pub anchor: String,
    pub write_closure: Vec<String>,
    pub anchor_captured: bool,
    pub air_gap_cut_exists: bool,
    pub causal_path: Vec<String>,
    pub minimal_edge_cut: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChooseAuditResult {
    pub ok: bool,
    pub open_frontier: bool,
    pub frontier_labels: Vec<String>,
    pub selected: Option<String>,
    pub stance_name: Option<String>,
    pub stance_wall: Option<String>,
    pub sacrificed_alternatives: Vec<String>,
    pub error: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedLoopSummary {
    pub verdict: &'static str,
    pub zone: &'static str,
    pub execution_permitted: bool,
}

// =========================================================================
// Shared Evaluators
// =========================================================================

pub fn eval_scope_audit(
    store: &WenStore,
    pool: &mut Pool,
    at: ItemAt,
    param_names: &[String],
    stated_ctx: &[String],
    stated_walls: &[Wall],
    fuel: &mut Fuel,
) -> ScopeAuditResult {
    let inner = (|| -> Result<ScopeAuditResult, String> {
        let split = if param_names.is_empty() {
            Split::Maximal
        } else {
            Split::At(param_names.len())
        };
        let mut tel = telescope(store.view(), pool, at, split, fuel)
            .or_else(|_| telescope(store.view(), pool, at, Split::Maximal, fuel))
            .map_err(|e| format!("{e:?}"))?;
        let actual_split = Split::At(tel.len());
        if !param_names.is_empty() {
            tel.set_names(param_names.to_vec());
        }
        let u = usage(store.view(), pool, at, actual_split, fuel)
            .map_err(|e| format!("{e:?}"))?;
        let mut entries = Vec::with_capacity(tel.entries.len());
        let mut unused_entries = Vec::new();
        for (idx, e) in tel.entries.iter().enumerate() {
            let name = e.name.clone().unwrap_or_else(|| format!("x{idx}"));
            let unused = u.uses.get(idx).is_some_and(|x| x.is_unused());
            if unused {
                unused_entries.push(name.clone());
            }
            let kind = match e.kind {
                EntryKind::Data => "物",
                EntryKind::Hypothesis => "设",
                EntryKind::Undecided => "未定",
            };
            entries.push(ScopeEntryInfo { index: idx, name, kind, unused });
        }
        let mut dropped_premises = Vec::new();
        if !stated_ctx.is_empty() {
            let set: BTreeSet<&str> = stated_ctx.iter().map(|s| s.as_str()).collect();
            for e in &entries {
                if !set.contains(e.name.as_str()) {
                    dropped_premises.push(e.name.clone());
                }
            }
        }
        let mut wall_bleached = Vec::new();
        if !stated_walls.is_empty() {
            for bit in [Wall::YAN, Wall::YUAN, Wall::WEN, Wall::YUN] {
                if tel.meta.wall.contains(bit) && !stated_walls.iter().any(|w| w.contains(bit)) {
                    wall_bleached.push(wall_label(bit));
                }
            }
        }
        Ok(ScopeAuditResult {
            ok: true,
            wall: wall_label(tel.meta.wall),
            wall_bits: tel.meta.wall.bits(),
            entries,
            unused_entries,
            dropped_premises,
            wall_bleached,
            error: None,
        })
    })();
    match inner {
        Ok(r) => r,
        Err(msg) => ScopeAuditResult {
            ok: false,
            wall: String::new(),
            wall_bits: 0,
            entries: Vec::new(),
            unused_entries: Vec::new(),
            dropped_premises: Vec::new(),
            wall_bleached: Vec::new(),
            error: Some(msg),
        },
    }
}

pub fn eval_ablate_audit(
    store: &mut WenStore,
    pool: &mut Pool,
    at: ItemAt,
    param_names: &[String],
    drop_idx: usize,
    counter: Option<ItemAt>,
    fuel: &mut Fuel,
) -> AblateAuditResult {
    let split = if param_names.is_empty() {
        Split::Maximal
    } else {
        Split::At(param_names.len())
    };
    let plan = match plan_ablation_with(store, pool, at, split, drop_idx, ShiftOptions::default(), fuel)
        .or_else(|_| plan_ablation_with(store, pool, at, Split::Maximal, drop_idx, ShiftOptions::default(), fuel))
    {
        Ok(p) => p,
        Err(e) => {
            return AblateAuditResult {
                ok: false,
                drop_idx,
                drop_class: "Unread",
                bei_certified: false,
                bei_recheck_witnesses: 0,
                bei_error: None,
                error: Some(format!("{e:?}")),
            };
        }
    };
    let drop_class = match plan.status {
        AblationStatus::Eliminable(_) => "Unused",
        AblationStatus::HoleLeft { drop_class: c, .. } => match c {
            DropClass::Unused => "Unused",
            DropClass::ProofOnly => "ProofOnly",
            DropClass::InStatement => "InStatement",
            DropClass::Unread => "Unread",
        },
        AblationStatus::InStatement { .. } => "InStatement",
        AblationStatus::Unread => "Unread",
    };
    let (mut bei_certified, mut bei_recheck_witnesses, mut bei_error) = (false, 0usize, None);
    if let Some(cat) = counter {
        let res = (|| -> Result<usize, String> {
            let (cand, _) = wrap_store_item_as_candidate(store, pool, cat)?;
            let v = certify_ablation_bei(store, pool, at, drop_idx, &cand, ItemIdx(0), fuel)
                .map_err(|e| format!("{e:?}"))?;
            let checked = v.recheck(store, fuel).map_err(|e| format!("{e:?}"))?;
            Ok(checked.len())
        })();
        match res {
            Ok(n) => {
                bei_certified = n > 0;
                bei_recheck_witnesses = n;
            }
            Err(e) => bei_error = Some(e),
        }
    }
    AblateAuditResult {
        ok: true,
        drop_idx,
        drop_class,
        bei_certified,
        bei_recheck_witnesses,
        bei_error,
        error: None,
    }
}

pub fn eval_seam_audit(steps: &[SeamStepInput]) -> SeamAuditResult {
    let mut seams = Vec::new();
    let mut leak_count = 0usize;
    for idx in 0..steps.len().saturating_sub(1) {
        let post_set: BTreeSet<&str> = steps[idx].post.iter().map(|s| s.as_str()).collect();
        let mut missing: Vec<String> = steps[idx + 1]
            .pre
            .iter()
            .filter(|c| !post_set.contains(c.as_str()))
            .cloned()
            .collect();
        missing.sort();
        missing.dedup();
        if !missing.is_empty() {
            leak_count += 1;
        }
        seams.push(SeamEdgeResult {
            from_step: steps[idx].id.clone(),
            to_step: steps[idx + 1].id.clone(),
            status: if missing.is_empty() { "SEAM_ALIGNED" } else { "SEAM_LEAK" },
            undischarged: missing,
        });
    }
    SeamAuditResult { seams, leak_count }
}

pub fn eval_fiber_audit(
    store: &mut WenStore,
    pool: &mut Pool,
    kernel: Option<(ItemAt, usize, ItemAt, ItemAt)>,
    worlds: &[WorldTrace],
    deadline: Option<(&DeadlineSpec, usize)>,
    fuel: &mut Fuel,
) -> FiberAuditResult {
    let has_kernel = kernel.is_some();
    let (mut que_certified, mut que_recheck_witnesses, mut que_error) = (false, 0usize, None);
    if let Some((cat, ctx_len, pat, nat)) = kernel {
        let res = (|| -> Result<usize, String> {
            let claim_tm = {
                let view = store.view();
                let zi = view.get(cat.face).ok_or_else(|| "claim unit not found".to_string())?;
                let meta = *zi
                    .items()
                    .get(cat.item.0 as usize)
                    .ok_or_else(|| "claim item out of bounds".to_string())?;
                let sig_tm = pool.graft_zi(zi, meta.sig).map_err(|e| format!("{e:?}"))?;
                match (pool.shape(sig_tm), meta.body) {
                    (Shape::Sort(Level::Zero), Body::Shown(bl)) => {
                        pool.graft_zi(zi, bl).map_err(|e| format!("{e:?}"))?
                    }
                    _ => sig_tm,
                }
            };
            let (pc, _) = wrap_store_item_as_candidate(store, pool, pat)?;
            let (nc, _) = wrap_store_item_as_candidate(store, pool, nat)?;
            let v = certify_fiber_split_que(
                store, pool, claim_tm, ctx_len, &pc, ItemIdx(0), &nc, ItemIdx(0), fuel,
            )
            .map_err(|e| format!("{e:?}"))?;
            let checked = v.recheck(store, fuel).map_err(|e| format!("{e:?}"))?;
            Ok(checked.len())
        })();
        match res {
            Ok(n) => {
                que_certified = n == 2;
                que_recheck_witnesses = n;
            }
            Err(e) => que_error = Some(e),
        }
    }

    let (probe_kind, probes) = if worlds.is_empty() {
        (None, Vec::new())
    } else {
        match extract_probe_frontier(worlds) {
            ProbeFrontier::NoSplit => (Some("NoSplit"), Vec::new()),
            ProbeFrontier::WindowMismatch => (Some("WindowMismatch"), Vec::new()),
            ProbeFrontier::SingleFeature(ps) => (Some("SingleFeature"), ps),
            ProbeFrontier::NoSingleFeatureSuffices { partial_probes, .. } => {
                (Some("NoSingleFeatureSuffices"), partial_probes)
            }
        }
    };

    let (deadline_kind, deadline_step) = match deadline {
        None => (None, None),
        Some((spec, cur)) => match evaluate_deadline(spec, cur) {
            DeadlineAlert::MustAskBefore(s) => (Some("MustAskBefore"), Some(s)),
            DeadlineAlert::Missed(s) => (Some("Missed"), Some(s)),
            DeadlineAlert::Undeclared => (Some("Undeclared"), None),
        },
    };

    FiberAuditResult {
        has_kernel,
        que_certified,
        que_recheck_witnesses,
        que_error,
        probe_kind,
        probes,
        world_count: worlds.len(),
        deadline_kind,
        deadline_step,
    }
}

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
                    let ns = nxt.to_string();
                    visited.insert(ns.clone());
                    parent.insert(ns.clone(), cur.clone());
                    queue.push_back(ns);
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

pub fn eval_vortex_bfs(
    seeds: &[String],
    edges: &[(String, String)],
    anchor: &str,
) -> VortexAuditResult {
    let (closure, path) = bfs_reach_and_path(seeds, edges, None, anchor);
    let captured = closure.contains(anchor);
    let mut minimal_edge_cut = Vec::new();
    if captured {
        let seed_set: BTreeSet<&str> = seeds.iter().map(|s| s.as_str()).collect();
        if !seed_set.contains(anchor) {
            for i in 0..path.len().saturating_sub(1) {
                let cand = (path[i].clone(), path[i + 1].clone());
                let (cl_after, _) = bfs_reach_and_path(seeds, edges, Some(&cand), anchor);
                if !cl_after.contains(anchor) {
                    minimal_edge_cut.push(cand);
                    break;
                }
            }
            if minimal_edge_cut.is_empty() {
                for (u, v) in edges {
                    if v == anchor && closure.contains(u) {
                        minimal_edge_cut.push((u.clone(), v.clone()));
                    }
                }
            }
        }
    }
    VortexAuditResult {
        anchor: anchor.to_string(),
        write_closure: closure.into_iter().collect(),
        anchor_captured: captured,
        air_gap_cut_exists: !captured,
        causal_path: path,
        minimal_edge_cut,
    }
}

pub fn eval_choose_audit(
    candidates: &[(String, Wall, usize, usize)],
    stance: Option<&YuanStance>,
) -> ChooseAuditResult {
    let entries: Vec<FrontierEntry> = candidates
        .iter()
        .enumerate()
        .map(|(i, (_, wall, gaps, cov))| FrontierEntry {
            candidate_idx: i,
            wall: *wall,
            missing_count: *gaps,
            generality_rank: *cov,
        })
        .collect();
    let front = three_layer_frontier(&entries);
    let frontier_labels: Vec<String> = front
        .iter()
        .map(|fe| candidates[fe.candidate_idx].0.clone())
        .collect();
    let Some(st) = stance else {
        return ChooseAuditResult {
            ok: true,
            open_frontier: true,
            frontier_labels,
            selected: None,
            stance_name: None,
            stance_wall: None,
            sacrificed_alternatives: Vec::new(),
            error: None,
        };
    };
    match select_with_yuan_stance(&front, st) {
        Ok(sel) => ChooseAuditResult {
            ok: true,
            open_frontier: false,
            frontier_labels,
            selected: Some(candidates[sel.chosen_idx].0.clone()),
            stance_name: Some(st.name.clone()),
            stance_wall: Some(wall_label(st.wall)),
            sacrificed_alternatives: sel
                .sacrificed_alternatives
                .iter()
                .map(|i| candidates[*i].0.clone())
                .collect(),
            error: None,
        },
        Err(e) => ChooseAuditResult {
            ok: false,
            open_frontier: false,
            frontier_labels,
            selected: None,
            stance_name: Some(st.name.clone()),
            stance_wall: Some(wall_label(st.wall)),
            sacrificed_alternatives: Vec::new(),
            error: Some(format!("{e:?}")),
        },
    }
}

/// Non-bypassable Rust closed-loop verdict reducer over all Stratum C audit results.
pub fn reduce_closed_loop_verdict(
    scopes: &[ScopeAuditResult],
    ablates: &[AblateAuditResult],
    seams: &[SeamAuditResult],
    fibers: &[FiberAuditResult],
    vortices: &[VortexAuditResult],
    choices: &[ChooseAuditResult],
) -> ClosedLoopSummary {
    let hard_breach = scopes.iter().any(|s| !s.ok || !s.wall_bleached.is_empty())
        || ablates.iter().any(|a| !a.ok || a.bei_certified)
        || seams.iter().any(|s| s.leak_count > 0)
        || vortices.iter().any(|v| v.anchor_captured)
        || choices.iter().any(|c| !c.ok);
    if hard_breach {
        return ClosedLoopSummary {
            verdict: "BEI",
            zone: "HARD_FLOOR_BREACH",
            execution_permitted: false,
        };
    }
    let slippery = fibers.iter().any(|f| {
        f.que_certified
            || matches!(f.probe_kind, Some("SingleFeature") | Some("NoSingleFeatureSuffices"))
            || matches!(f.deadline_kind, Some("MustAskBefore") | Some("Missed"))
    });
    if slippery {
        return ClosedLoopSummary {
            verdict: "QUE",
            zone: "SLIPPERY_LIGHTHOUSE",
            execution_permitted: false,
        };
    }
    let normative_open = choices.iter().any(|c| c.open_frontier);
    if normative_open {
        return ClosedLoopSummary {
            verdict: "WEI",
            zone: "NORMATIVE_OPEN",
            execution_permitted: false,
        };
    }
    ClosedLoopSummary {
        verdict: "DING",
        zone: "FREE_INTERIOR_SILENT",
        execution_permitted: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn vortex_finds_minimal_cut_when_anchor_captured() {
        let r = eval_vortex_bfs(
            &["pressure".into()],
            &[
                ("pressure".into(), "capture".into()),
                ("capture".into(), "anchor".into()),
            ],
            "anchor",
        );
        assert!(r.anchor_captured);
        assert!(!r.air_gap_cut_exists);
        assert_eq!(r.minimal_edge_cut, vec![("pressure".into(), "capture".into())]);
    }

    #[test]
    fn reducer_priority_bei_over_que_over_open_over_ding() {
        let clean = reduce_closed_loop_verdict(&[], &[], &[], &[], &[], &[]);
        assert_eq!(clean.verdict, "DING");
        assert!(clean.execution_permitted);

        let open_choice = ChooseAuditResult {
            ok: true,
            open_frontier: true,
            frontier_labels: vec!["a".into(), "b".into()],
            selected: None,
            stance_name: None,
            stance_wall: None,
            sacrificed_alternatives: vec![],
            error: None,
        };
        let r_open = reduce_closed_loop_verdict(&[], &[], &[], &[], &[], &[open_choice]);
        assert_eq!(r_open.verdict, "WEI");
        assert_eq!(r_open.zone, "NORMATIVE_OPEN");
        assert!(!r_open.execution_permitted);

        let seam_leak = SeamAuditResult {
            seams: vec![SeamEdgeResult {
                from_step: "s1".into(),
                to_step: "s2".into(),
                status: "SEAM_LEAK",
                undischarged: vec!["x".into()],
            }],
            leak_count: 1,
        };
        let r_bei = reduce_closed_loop_verdict(&[], &[], &[seam_leak], &[], &[], &[]);
        assert_eq!(r_bei.verdict, "BEI");
        assert_eq!(r_bei.zone, "HARD_FLOOR_BREACH");
        assert!(!r_bei.execution_permitted);
    }
}
