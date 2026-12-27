//! Depth-0 scoped canonical instance resolution (`{{x : T}}` + `典例` / `inst_def`).
//!
//! Tier B1 scope ONLY:
//! - Depth-0 resolution (NO recursive instance chaining, NO `outParam`, NO priority ranking).
//! - Rule A1 strictness: collect ALL matching local (`{{...}}`, visible `sc.in_sight()` only)
//!   and registered `典例` candidates. Never short-circuit, never guess unsolved metas in the
//!   target class goal, and never rank by declaration order or priority.
//!   - 0 matches → `E-GEN-NO-INSTANCE`.
//!   - ≥2 matching candidates → pairwise `def_eq_ground`; any mismatch or budget exhaustion →
//!     `E-GEN-INST-AMBIGUOUS` (naming competing instances + `(@ ...)` escape-hatch hint).
//!   - Candidate cap exceeded (`MAX_INST_CANDIDATES = 32`) or `sem.exhausted()` →
//!     `E-GEN-INST-LIMIT`.
//! - Plain `{...}` implicit parameters on a `典例` ARE supported when uniquely determined by
//!   unifying the `典例`'s conclusion type with the target class goal.
//! - Zero TCB: synthesized witnesses are ordinary `UTm` / `Xing` terms checked by `WenLiLaw`.
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats, deterministic `BTree*`.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::Reach;

use crate::engine::{Entry, Sem};

use super::rewrite::def_eq_ground;
use super::unify::{stopped, LevelMeta, MetaCtx, TermMeta, UTm};

/// Hard cap on matching/inspected candidates per instance goal (Tier B1).
/// Exceeding this cap fails closed with `E-GEN-INST-LIMIT` rather than truncating silently.
pub const MAX_INST_CANDIDATES: usize = 32;

/// Canonical snapshot of a registered `典例` / `inst_def` for bundle archival,
/// `surface_conventions_sha256` hashing, and G2 drift detection (`compare_bundles`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InstanceSnapshot {
    pub name: String,
    pub en_name: String,
    pub class_head: String,
    pub reach_out: bool,
    pub signature: String,
}

/// One registered canonical instance (`典例` / `inst_def`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceEntry {
    /// Primary (Chinese) declaration name used to resolve the instance target.
    pub name: String,
    /// Alternate (English) declaration name.
    pub en_name: String,
    /// Rigid (non-unfoldable) class head name if known; `None` when the return type
    /// head is a `Shown` definition (so pre-filtering never drops a match across unfolding).
    pub class_head: Option<String>,
    /// Export visibility (`Reach::Out` instances are exported across `引` library boundaries).
    pub reach: Reach,
    /// True if this `典例` itself declares `{{...}}` instance parameters (disallowed in B1).
    pub has_instance_params: bool,
    /// Implicit parameter mask for the `典例`'s own leading `{...}` parameters.
    pub implicit_mask: Vec<bool>,
    /// Human-readable canonical signature for diagnostics and G2 bundle snapshots.
    pub signature: String,
}

impl InstanceEntry {
    pub fn snapshot(&self) -> InstanceSnapshot {
        InstanceSnapshot {
            name: self.name.clone(),
            en_name: self.en_name.clone(),
            class_head: self.class_head.clone().unwrap_or_default(),
            reach_out: self.reach == Reach::Out,
            signature: self.signature.clone(),
        }
    }
}

/// Scoped table of registered depth-0 canonical instances, persisted across chapters
/// and snapshotted for transactional `compile` rollback.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InstanceTable {
    entries: Vec<InstanceEntry>,
}

impl InstanceTable {
    pub const fn new() -> Self {
        Self { entries: Vec::new() }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn entries(&self) -> &[InstanceEntry] {
        &self.entries
    }

    /// Register a new canonical instance.
    pub fn register(&mut self, entry: InstanceEntry) {
        self.entries.push(entry);
    }

    /// Import `Reach::Out` entries from another unit/table (deduplicating identical entries).
    pub fn extend_exported(&mut self, other: &[InstanceEntry]) {
        for e in other {
            if e.reach != Reach::Out {
                continue;
            }
            if !self.entries.iter().any(|x| x.name == e.name && x.en_name == e.en_name && x.signature == e.signature) {
                self.entries.push(e.clone());
            }
        }
    }

    /// Exported (`Reach::Out`) entries suitable for attaching to a `LibUnit`.
    pub fn exported_entries(&self) -> Vec<InstanceEntry> {
        self.entries.iter().filter(|e| e.reach == Reach::Out).cloned().collect()
    }

    /// Deterministic sorted snapshot of all active instances (for `GeneralBundle`).
    pub fn snapshot(&self) -> Vec<InstanceSnapshot> {
        let mut out: Vec<InstanceSnapshot> = self.entries.iter().map(InstanceEntry::snapshot).collect();
        out.sort();
        out
    }

    pub fn contains_name(&self, name: &str) -> bool {
        self.entries.iter().any(|e| e.name == name || e.en_name == name)
    }
}

/// Outcome of a depth-0 instance resolution attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ResolveOutcome {
    /// Unique (up to `def_eq_ground`) matching witness term.
    Resolved(UTm),
    /// A visible local `{{...}}` candidate still has unsolved metas in its type;
    /// caller may retry after later constraints solve them.
    Deferred,
}

/// Structured diagnostic error from depth-0 instance resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct InstanceError {
    pub(super) code: &'static str,
    pub(super) msg: String,
}

impl InstanceError {
    pub(super) fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }
}

/// Instantiated global `典例` candidate ready to unify with the target class goal.
pub(super) struct InstantiatedGlobal {
    pub(super) witness_head: UTm,
    pub(super) conclusion_ty: UTm,
    pub(super) fresh_term_metas: Vec<TermMeta>,
    pub(super) fresh_level_metas: Vec<LevelMeta>,
}

/// Resolve a ground target class goal `goal_z` at depth 0 under strict Rule A1.
///
/// - `local_candidates`: visible (`sc.in_sight()`) local `{{...}}` binders
///   `(label, db_idx, shifted_zonked_ty, rigid_head)`.
/// - `goal_rigid_head`: rigid (non-unfoldable) head name of `goal_z`, if any.
/// - `instantiate_global`: instantiates a `典例` entry with fresh universe/implicit metas inside `probe`.
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_instance_depth0<F>(
    table: &InstanceTable,
    local_candidates: &[(String, u32, UTm, Option<String>)],
    goal_rigid_head: Option<&str>,
    sem: &mut Sem,
    ctx: &[Entry],
    mctx: &MetaCtx,
    goal_z: &UTm,
    goal_desc: &str,
    site_label: &str,
    callee_name: &str,
    allow_defer: bool,
    mut instantiate_global: F,
) -> Result<ResolveOutcome, InstanceError>
where
    F: FnMut(&InstanceEntry, &mut MetaCtx, &mut Sem) -> Result<Option<InstantiatedGlobal>, InstanceError>,
{
    if sem.exhausted() {
        return Err(InstanceError::new(
            "E-GEN-INST-LIMIT",
            format!("{site_label}：实例搜索前步数预算已耗尽"),
        ));
    }

    let mut checked = 0usize;
    let mut matched: Vec<(String, UTm)> = Vec::new();
    let mut saw_local_meta = false;

    // 1. Collect ALL matching visible local `{{...}}` candidates.
    for (label, var_idx, cand_ty_z, local_rigid) in local_candidates {
        if let (Some(lh), Some(gh)) = (local_rigid.as_deref(), goal_rigid_head) {
            if lh != gh {
                continue;
            }
        }
        checked += 1;
        if checked > MAX_INST_CANDIDATES {
            return Err(InstanceError::new(
                "E-GEN-INST-LIMIT",
                format!("{site_label}：候选实例数量超过 Tier B1 上限 {MAX_INST_CANDIDATES}（目标：{goal_desc}）"),
            ));
        }
        if cand_ty_z.has_any_meta() {
            if allow_defer {
                saw_local_meta = true;
                continue;
            }
            return Err(InstanceError::new(
                "E-GEN-INST-AMBIGUOUS",
                format!(
                    "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」无法排除可见局部实例「{label}」（其类型仍含未解元变量）；请补充类型注解或改用 `(@ {callee_name} ...)` 显式指定"
                ),
            ));
        }
        let mut probe = mctx.clone();
        match probe.unify_tm(sem, ctx, cand_ty_z, goal_z) {
            Ok(()) => {
                if sem.exhausted() {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：比对局部实例「{label}」时步数预算耗尽"),
                    ));
                }
                matched.push((label.clone(), UTm::Var(*var_idx)));
            }
            Err(e) => {
                if sem.exhausted() || stopped(&e.msg) || e.code == "E-GEN-LIMIT" {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：比对局部实例「{label}」时预算耗尽：{}", e.msg),
                    ));
                }
            }
        }
    }

    // 2. Collect ALL matching registered `典例` candidates (depth-0: no chaining).
    for entry in table.entries() {
        if entry.has_instance_params {
            // Tier B1 defense-in-depth: never chain through instances with `{{...}}` params.
            continue;
        }
        if let (Some(eh), Some(gh)) = (entry.class_head.as_deref(), goal_rigid_head) {
            if eh != gh {
                continue;
            }
        }
        checked += 1;
        if checked > MAX_INST_CANDIDATES {
            return Err(InstanceError::new(
                "E-GEN-INST-LIMIT",
                format!("{site_label}：候选实例数量超过 Tier B1 上限 {MAX_INST_CANDIDATES}（目标：{goal_desc}）"),
            ));
        }
        let mut probe = mctx.clone();
        let Some(inst) = instantiate_global(entry, &mut probe, sem)? else {
            continue;
        };
        if sem.exhausted() {
            return Err(InstanceError::new(
                "E-GEN-INST-LIMIT",
                format!("{site_label}：实例化典例「{}」时步数预算耗尽", entry.name),
            ));
        }
        match probe.unify_tm(sem, ctx, &inst.conclusion_ty, goal_z) {
            Ok(()) => {
                if sem.exhausted() {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：比对典例「{}」时步数预算耗尽", entry.name),
                    ));
                }
                let witness_z = probe
                    .zonk_utm_at(&inst.witness_head, ctx.len())
                    .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                // Check that ALL fresh metas allocated for this `典例` were uniquely solved.
                let mut tms = BTreeSet::new();
                let mut lms = BTreeSet::new();
                witness_z.collect_metas(&mut tms, &mut lms);
                let unsolved_t = inst.fresh_term_metas.iter().any(|m| tms.contains(m));
                let unsolved_l = inst.fresh_level_metas.iter().any(|l| lms.contains(l));
                if unsolved_t || unsolved_l {
                    return Err(InstanceError::new(
                        "E-GEN-UNSOLVED-META",
                        format!(
                            "{site_label}：典例「{}」匹配目标「{goal_desc}」，但其自身隐式参数/宇宙阶未能唯一确定；请改用 `(@ {callee_name} ...)` 显式指定",
                            entry.name
                        ),
                    ));
                }
                matched.push((entry.name.clone(), witness_z));
            }
            Err(e) => {
                if sem.exhausted() || stopped(&e.msg) || e.code == "E-GEN-LIMIT" {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：比对典例「{}」时预算耗尽：{}", entry.name, e.msg),
                    ));
                }
            }
        }
    }

    if saw_local_meta && allow_defer {
        return Ok(ResolveOutcome::Deferred);
    }

    match matched.len() {
        0 => Err(InstanceError::new(
            "E-GEN-NO-INSTANCE",
            format!(
                "{site_label}：找不到匹配目标「{goal_desc}」的实例（局部 `{{{{...}}}}` 与已登记 `典例` 均无匹配）；请提供实例或改用 `(@ {callee_name} ...)` 显式传入"
            ),
        )),
        1 => Ok(ResolveOutcome::Resolved(matched.pop().unwrap().1)),
        _ => {
            let names: Vec<&str> = matched.iter().map(|(n, _)| n.as_str()).collect();
            let first_name = &matched[0].0;
            let w0 = mctx
                .zonk_tm_at(&matched[0].1, ctx.len())
                .map_err(|e| InstanceError::new("E-GEN-INST-AMBIGUOUS", format!(
                    "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」存在多个候选（{}），且首项「{first_name}」未能化为具体项（{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                    names.join("、"),
                    e.msg
                )))?;
            for (name_i, u_i) in &matched[1..] {
                let wi = mctx
                    .zonk_tm_at(u_i, ctx.len())
                    .map_err(|e| InstanceError::new("E-GEN-INST-AMBIGUOUS", format!(
                        "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」存在多个候选（{}），且「{name_i}」未能化为具体项（{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                        names.join("、"),
                        e.msg
                    )))?;
                match def_eq_ground(sem, ctx, &w0, &wi) {
                    Ok(true) => {
                        if sem.exhausted() {
                            return Err(InstanceError::new(
                                "E-GEN-INST-AMBIGUOUS",
                                format!(
                                    "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」候选「{first_name}」与「{name_i}」判定定义相等时预算耗尽；请改用 `(@ {callee_name} ...)` 显式指定"
                                ),
                            ));
                        }
                    }
                    Ok(false) => {
                        return Err(InstanceError::new(
                            "E-GEN-INST-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」存在多个不等价候选（{first_name} 与 {name_i}；全部候选：{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                                names.join("、")
                            ),
                        ));
                    }
                    Err(e) => {
                        return Err(InstanceError::new(
                            "E-GEN-INST-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」比对候选「{first_name}」与「{name_i}」时未及判定/预算耗尽（{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                                e.msg
                            ),
                        ));
                    }
                }
            }
            Ok(ResolveOutcome::Resolved(matched.swap_remove(0).1))
        }
    }
}
