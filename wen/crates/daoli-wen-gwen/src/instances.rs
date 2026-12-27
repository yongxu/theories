//! Scoped canonical instance resolution (`{{x : T}}` + `典例` / `inst_def`).
//!
//! Tier B2 scope:
//! - Bounded acyclic recursive chaining (`MAX_INST_DEPTH = 8`, `MAX_INST_NODES = 64`,
//!   `MAX_INST_CANDIDATES = 32`) with strict diamond `def_eq_ground` coherence.
//! - NO `outParam`, NO priority ranking, NO definitional proof irrelevance (`Prop`
//!   diamonds must still be strictly `def_eq_ground` equal).
//! - Rule A1 strictness: collect ALL matching local (`{{...}}`, visible `sc.in_sight()` only)
//!   and registered `典例` candidates. Never short-circuit, never guess unsolved metas in the
//!   target class goal or in a `典例`'s implicit/subgoal parameters, and never rank by
//!   declaration order or priority.
//!   - Cycle check: any ground ancestor goal `def_eq_ground` to the current goal kills ONLY
//!     that cyclic branch (not a finite derivation tree).
//!   - 0 finite matches → `E-GEN-NO-INSTANCE` (noting cycle if encountered).
//!   - ≥2 finite matches → pairwise `def_eq_ground`; any mismatch or budget exhaustion →
//!     `E-GEN-INST-AMBIGUOUS` (naming competing derivation paths + `(@ ...)` escape-hatch hint).
//!   - Depth/node/candidate caps exceeded or `sem.exhausted()` → fail closed immediately with
//!     `E-GEN-INST-LIMIT`.
//! - Hard errors (`E-GEN-INST-AMBIGUOUS`, `E-GEN-INST-LIMIT`, `E-GEN-UNSOLVED-META`) from
//!   subgoal resolution propagate immediately and are never hidden behind another candidate.
//! - Zero TCB: synthesized witnesses are ordinary `UTm` / `Xing` terms checked by `WenLiLaw`.
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats, deterministic `BTree*`.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_is_always_zero;
use daoli_wen_ti::{Fuel, Reach};

use daoli_wen_skin::engine::{Entry, Sem};

use super::rewrite::def_eq_ground;
use daoli_wen_skin::tm::T;
use super::unify::{stopped, LevelMeta, MetaCtx, TermMeta, UTm};

/// Hard cap on recursive instance chaining depth (Tier B2).
/// Exceeding this cap fails closed with `E-GEN-INST-LIMIT`.
pub const MAX_INST_DEPTH: usize = 8;

/// Hard cap on total DFS expansion nodes per root instance goal (Tier B2).
/// Exceeding this cap fails closed with `E-GEN-INST-LIMIT`.
pub const MAX_INST_NODES: usize = 64;

/// Hard cap on matching/inspected candidates per instance goal node.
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
    /// True if this `典例` itself declares `{{...}}` instance parameters.
    pub has_instance_params: bool,
    /// Implicit parameter mask for the `典例`'s leading `{...}` and `{{...}}` parameters.
    pub implicit_mask: Vec<bool>,
    /// Instance parameter mask for the `典例`'s leading `{{...}}` parameters
    /// (aligned with `implicit_mask`).
    pub instance_mask: Vec<bool>,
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

    /// Register a new canonical instance (deduplicating identical entries,
    /// matching [`Self::extend_exported`]).
    pub fn register(&mut self, entry: InstanceEntry) {
        if !self
            .entries
            .iter()
            .any(|x| x.name == entry.name && x.en_name == entry.en_name && x.signature == entry.signature)
        {
            self.entries.push(entry);
        }
    }

    /// Import `Reach::Out` entries from another unit/table (deduplicating identical entries).
    pub fn extend_exported(&mut self, other: &[InstanceEntry]) {
        for e in other {
            if e.reach != Reach::Out {
                continue;
            }
            self.register(e.clone());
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

/// Outcome of a scoped instance resolution attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ResolveOutcome {
    /// Unique (up to `def_eq_ground`) matching witness term.
    Resolved(UTm),
    /// A visible local `{{...}}` candidate still has unsolved metas in its type;
    /// caller may retry after later constraints solve them.
    Deferred,
}

enum RecResult {
    Resolved { witness: UTm, label: String },
    Deferred,
    NoInstance { saw_cycle: bool },
}

/// Structured diagnostic error from scoped instance resolution.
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
    /// Fresh term metas for plain `{...}` implicit parameters (solved by conclusion unification).
    pub(super) implicit_term_metas: Vec<TermMeta>,
    /// Fresh term metas for `{{...}}` instance subgoals in exact declaration order:
    /// `(meta, domain_ty_in_probe, label)`.
    pub(super) subgoal_metas: Vec<(TermMeta, UTm, String)>,
    pub(super) fresh_level_metas: Vec<LevelMeta>,
}

/// Resolve a ground target class goal `goal_z` under Tier B2 bounded acyclic Rule-A1 DFS
/// with pairwise diamond `def_eq_ground` coherence.
///
/// - `local_candidates`: visible (`sc.in_sight()`) local `{{...}}` binders
///   `(label, db_idx, shifted_zonked_ty, rigid_head)`.
/// - `goal_rigid_head`: rigid (non-unfoldable) head name of `goal_z`, if any.
/// - `rigid_head`: returns the rigid head name of a zonked subgoal type, if any.
/// - `instantiate_global`: instantiates a `典例` entry with fresh universe/implicit/subgoal
///   metas inside `probe`.
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_instance<H, F>(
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
    mut rigid_head: H,
    mut instantiate_global: F,
) -> Result<ResolveOutcome, InstanceError>
where
    H: FnMut(&mut Sem, &UTm) -> Option<String>,
    F: FnMut(&InstanceEntry, &mut MetaCtx, &mut Sem) -> Result<Option<InstantiatedGlobal>, InstanceError>,
{
    let mut nodes = 0usize;
    let mut active_goals: Vec<T> = Vec::new();
    match resolve_instance_rec(
        table,
        local_candidates,
        goal_rigid_head,
        sem,
        ctx,
        mctx,
        goal_z,
        goal_desc,
        site_label,
        callee_name,
        allow_defer,
        0,
        &mut nodes,
        &mut active_goals,
        &mut rigid_head,
        &mut instantiate_global,
    )? {
        RecResult::Resolved { witness, .. } => Ok(ResolveOutcome::Resolved(witness)),
        RecResult::Deferred => Ok(ResolveOutcome::Deferred),
        RecResult::NoInstance { saw_cycle } => {
            let cycle_note = if saw_cycle { "（检测到循环典例路径，已剪除无有限导出树的分支）" } else { "" };
            Err(InstanceError::new(
                "E-GEN-NO-INSTANCE",
                format!(
                    "{site_label}：找不到匹配目标「{goal_desc}」的实例（局部 `{{{{...}}}}` 与已登记 `典例` 均无有限导出匹配）{cycle_note}；请提供实例或改用 `(@ {callee_name} ...)` 显式传入"
                ),
            ))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_instance_rec<H, F>(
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
    depth: usize,
    nodes: &mut usize,
    active_goals: &mut Vec<T>,
    rigid_head: &mut H,
    instantiate_global: &mut F,
) -> Result<RecResult, InstanceError>
where
    H: FnMut(&mut Sem, &UTm) -> Option<String>,
    F: FnMut(&InstanceEntry, &mut MetaCtx, &mut Sem) -> Result<Option<InstantiatedGlobal>, InstanceError>,
{
    if depth > MAX_INST_DEPTH {
        return Err(InstanceError::new(
            "E-GEN-INST-LIMIT",
            format!(
                "{site_label}：实例链递归深度超过 Tier B2 上限 {MAX_INST_DEPTH}（目标：{goal_desc}）"
            ),
        ));
    }
    *nodes += 1;
    if *nodes > MAX_INST_NODES {
        return Err(InstanceError::new(
            "E-GEN-INST-LIMIT",
            format!(
                "{site_label}：实例搜索展开节点数超过 Tier B2 上限 {MAX_INST_NODES}（目标：{goal_desc}）"
            ),
        ));
    }
    if sem.exhausted() {
        return Err(InstanceError::new(
            "E-GEN-INST-LIMIT",
            format!("{site_label}：实例搜索前步数预算已耗尽（目标：{goal_desc}）"),
        ));
    }

    let goal_tm = mctx
        .zonk_tm_at(goal_z, ctx.len())
        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;

    // Cycle check: if any ground ancestor goal is definitionally equal to `goal_tm`,
    // prune ONLY this cyclic branch (not a valid finite derivation tree).
    for anc in active_goals.iter() {
        match def_eq_ground(sem, ctx, anc, &goal_tm) {
            Ok(true) => {
                if sem.exhausted() {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：实例环检测判定定义相等时预算耗尽（目标：{goal_desc}）"),
                    ));
                }
                return Ok(RecResult::NoInstance { saw_cycle: true });
            }
            Ok(false) => {
                if sem.exhausted() {
                    return Err(InstanceError::new(
                        "E-GEN-INST-LIMIT",
                        format!("{site_label}：实例环检测时步数预算耗尽（目标：{goal_desc}）"),
                    ));
                }
            }
            Err(e) => {
                return Err(InstanceError::new(
                    "E-GEN-INST-LIMIT",
                    format!("{site_label}：实例环检测未及判定/预算耗尽（{}；目标：{goal_desc}）", e.msg),
                ));
            }
        }
    }

    let effective_allow_defer = allow_defer && depth == 0;
    active_goals.push(goal_tm.clone());

    let body_res = (|| -> Result<RecResult, InstanceError> {
        let mut checked = 0usize;
        let mut matched: Vec<(String, UTm)> = Vec::new();
        let mut saw_local_meta = false;
        let mut saw_cycle = false;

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
                    format!(
                        "{site_label}：候选实例数量超过上限 {MAX_INST_CANDIDATES}（目标：{goal_desc}）"
                    ),
                ));
            }
            if cand_ty_z.has_any_meta() {
                if effective_allow_defer {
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
                    if e.code == "E-GEN-AMBIGUOUS" {
                        return Err(InstanceError::new(
                            "E-GEN-INST-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收实例歧义：{site_label} 比对局部实例「{label}」与目标「{goal_desc}」时产生歧义（{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                                e.msg
                            ),
                        ));
                    }
                }
            }
        }

        if saw_local_meta && effective_allow_defer {
            return Ok(RecResult::Deferred);
        }

        // 2. Collect ALL matching registered `典例` candidates (bounded acyclic chaining).
        for entry in table.entries() {
            if let (Some(eh), Some(gh)) = (entry.class_head.as_deref(), goal_rigid_head) {
                if eh != gh {
                    continue;
                }
            }
            checked += 1;
            if checked > MAX_INST_CANDIDATES {
                return Err(InstanceError::new(
                    "E-GEN-INST-LIMIT",
                    format!(
                        "{site_label}：候选实例数量超过上限 {MAX_INST_CANDIDATES}（目标：{goal_desc}）"
                    ),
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
                    // Verify ALL plain `{...}` implicit metas and fresh level metas are solved
                    // strictly by unifying `conclusion_ty` with `goal_z` (no `outParam` guessing).
                    for pm in &inst.implicit_term_metas {
                        let pz = probe
                            .zonk_utm_at(&UTm::Meta(*pm, vec![]), ctx.len())
                            .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                        let mut tms = BTreeSet::new();
                        let mut lms = BTreeSet::new();
                        pz.collect_metas(&mut tms, &mut lms);
                        let unsolved_t = tms.contains(pm)
                            || inst.implicit_term_metas.iter().any(|m| tms.contains(m));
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
                    }
                    if inst.fresh_level_metas.iter().any(|lm| probe.zonk_ulevel(&super::unify::ULevel::Meta(*lm)).has_meta()) {
                        return Err(InstanceError::new(
                            "E-GEN-UNSOLVED-META",
                            format!(
                                "{site_label}：典例「{}」匹配目标「{goal_desc}」，但其宇宙阶参数未能唯一确定；请改用 `(@ {callee_name} ...)` 显式指定",
                                entry.name
                            ),
                        ));
                    }

                    // Solve each `{{...}}` subgoal sequentially in exact declaration order.
                    let mut sub_labels: Vec<String> = Vec::with_capacity(inst.subgoal_metas.len());
                    let mut subgoals_ok = true;
                    for (sub_pm, sub_ty, sub_label) in &inst.subgoal_metas {
                        let sub_ty_z = probe
                            .zonk_utm_at(sub_ty, ctx.len())
                            .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                        if sub_ty_z.has_any_meta() {
                            return Err(InstanceError::new(
                                "E-GEN-UNSOLVED-META",
                                format!(
                                    "{site_label}：典例「{}」的子目标「{sub_label}」仍含未解元变量；请改用 `(@ {callee_name} ...)` 显式指定",
                                    entry.name
                                ),
                            ));
                        }
                        let sub_rigid = rigid_head(sem, &sub_ty_z);
                        let sub_desc = format!("{goal_desc} ⇒ {sub_label}");
                        match resolve_instance_rec(
                            table,
                            local_candidates,
                            sub_rigid.as_deref(),
                            sem,
                            ctx,
                            mctx,
                            &sub_ty_z,
                            &sub_desc,
                            site_label,
                            callee_name,
                            false,
                            depth + 1,
                            nodes,
                            active_goals,
                            rigid_head,
                            instantiate_global,
                        )? {
                            RecResult::Resolved { witness: sub_w, label: sub_l } => {
                                probe
                                    .assign_term_meta(*sub_pm, sub_w)
                                    .map_err(|e| InstanceError::new(
                                        "E-GEN-INST-LIMIT",
                                        format!(
                                            "{site_label}：回填典例「{}」子目标「{sub_label}」失败：{}",
                                            entry.name, e.msg
                                        ),
                                    ))?;
                                sub_labels.push(sub_l);
                            }
                            RecResult::NoInstance { saw_cycle: c } => {
                                saw_cycle |= c;
                                subgoals_ok = false;
                                break;
                            }
                            RecResult::Deferred => {
                                return Err(InstanceError::new(
                                    "E-GEN-INST-AMBIGUOUS",
                                    format!(
                                        "规则 A1 拒收实例歧义：{site_label} 典例「{}」的子目标「{sub_label}」未能排除含未解元变量的局部实例；请改用 `(@ {callee_name} ...)` 显式指定",
                                        entry.name
                                    ),
                                ));
                            }
                        }
                    }

                    if !subgoals_ok {
                        continue;
                    }

                    let witness_z = probe
                        .zonk_utm_at(&inst.witness_head, ctx.len())
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                    let mut wtms = BTreeSet::new();
                    let mut wlms = BTreeSet::new();
                    witness_z.collect_metas(&mut wtms, &mut wlms);
                    let leaked_t = inst.implicit_term_metas.iter().any(|m| wtms.contains(m))
                        || inst.subgoal_metas.iter().any(|(m, _, _)| wtms.contains(m));
                    let leaked_l = inst.fresh_level_metas.iter().any(|l| wlms.contains(l));
                    if leaked_t || leaked_l {
                        return Err(InstanceError::new(
                            "E-GEN-UNSOLVED-META",
                            format!(
                                "{site_label}：典例「{}」的见证项仍含未解元变量；请改用 `(@ {callee_name} ...)` 显式指定",
                                entry.name
                            ),
                        ));
                    }
                    let deriv_label = if sub_labels.is_empty() {
                        entry.name.clone()
                    } else {
                        format!("{}({})", entry.name, sub_labels.join(", "))
                    };
                    matched.push((deriv_label, witness_z));
                }
                Err(e) => {
                    if sem.exhausted() || stopped(&e.msg) || e.code == "E-GEN-LIMIT" {
                        return Err(InstanceError::new(
                            "E-GEN-INST-LIMIT",
                            format!("{site_label}：比对典例「{}」时预算耗尽：{}", entry.name, e.msg),
                        ));
                    }
                    if e.code == "E-GEN-AMBIGUOUS" {
                        return Err(InstanceError::new(
                            "E-GEN-INST-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收实例歧义：{site_label} 比对典例「{}」与目标「{goal_desc}」时产生歧义（{}）；请改用 `(@ {callee_name} ...)` 显式指定",
                                entry.name, e.msg
                            ),
                        ));
                    }
                }
            }
        }

        match matched.len() {
            0 => Ok(RecResult::NoInstance { saw_cycle }),
            1 => {
                let Some((label, witness)) = matched.pop() else {
                    return Ok(RecResult::NoInstance { saw_cycle });
                };
                Ok(RecResult::Resolved { witness, label })
            }
            _ => {
                let names: Vec<&str> = matched.iter().map(|(n, _)| n.as_str()).collect();
                let first_name = matched[0].0.clone();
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
                            let prop_note = match sem.sort_of(&mut ctx.to_vec(), &goal_tm) {
                                Ok(lvl) if matches!(level_is_always_zero(&lvl, &mut Fuel::new(1024)), Ok(true)) => {
                                    "（注：该目标位于 Prop，但 WenLiLaw 无定义级证明无关性，不同证明路径须定义相等）"
                                }
                                _ => "",
                            };
                            return Err(InstanceError::new(
                                "E-GEN-INST-AMBIGUOUS",
                                format!(
                                    "规则 A1 拒收实例歧义：{site_label} 目标「{goal_desc}」存在多个不等价导出路径（{first_name} 与 {name_i}；全部候选：{}）{prop_note}；请改用 `(@ {callee_name} ...)` 显式指定",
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
                Ok(RecResult::Resolved {
                    witness: matched.swap_remove(0).1,
                    label: first_name,
                })
            }
        }
    })();

    active_goals.pop();
    body_res
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_entry(name: &str, en_name: &str, signature: &str, reach: Reach) -> InstanceEntry {
        InstanceEntry {
            name: name.into(),
            en_name: en_name.into(),
            class_head: Some("Cls".into()),
            reach,
            has_instance_params: false,
            implicit_mask: vec![],
            instance_mask: vec![],
            signature: signature.into(),
        }
    }

    #[test]
    fn instance_table_register_deduplicates() {
        let mut table = InstanceTable::new();
        let e1 = mk_entry("例甲", "instA", "Cls Nat", Reach::Out);
        let e1_dup = mk_entry("例甲", "instA", "Cls Nat", Reach::Out);
        let e1_other_sig = mk_entry("例甲", "instA", "Cls Bool", Reach::Out);
        let e_local = mk_entry("例乙", "instB", "Cls Nat", Reach::In);

        table.register(e1);
        table.register(e1_dup);
        assert_eq!(table.len(), 1);

        table.register(e1_other_sig);
        assert_eq!(table.len(), 2);

        let mut other = InstanceTable::new();
        other.extend_exported(&[
            mk_entry("例甲", "instA", "Cls Nat", Reach::Out),
            mk_entry("例甲", "instA", "Cls Nat", Reach::Out),
            e_local,
        ]);
        assert_eq!(other.len(), 1);
    }
}
