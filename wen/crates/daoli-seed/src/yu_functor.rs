//! First-class `喻` Lax Functor (`Layer 1, Rank 2`) with Fidelity-Loss Dual Ledger
//! (`契` preserved invariants vs `▼ 裂蕴` discarded micro-fibers + exact `BigRat` `量容` slack)
//! and real-time `喻逾其界` (`E-YU-BEYOND-BOUND`) boundary enforcement.
//!
//! Strictly read-only evaluation (`&ReadOnlyStateView<'_>`), `#![no_std]` + `alloc`,
//! zero `unsafe`, zero floats, zero `Cell`/`RefCell`, zero hardcoded story words.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{
    dao_anchor_for_glyph, EpistemicVerdict, InfoPolarity, StateRootSlot,
};
use crate::combinator::{CombinatorFocusEvent, FocusEntry, FocusOrigin};
use crate::coprod_cover::{solve_cover_site, CoverGlueStatus, CoverSiteInput};
use crate::precond::{FieldVal, ObjectVal};
use crate::sealed_slab::{
    sealed_slab::ReadOnlyStateView, ClaimRecord, DeltaChangeAccount, DeltaInfoAccount,
    DeltaPhiAccount, LiveWorldState, MutationAtom, ProposedDelta, ScaleLedgerEntry, WindowRecord,
    WriteFootprint,
};

pub const ERROR_YU_BEYOND_BOUND: &str = "E-YU-BEYOND-BOUND";
pub const LABEL_YU_BEYOND_BOUND: &str = "喻逾其界";

/// First-class `喻` lax functor fidelity-loss dual ledger (`SPEC.md` §3.2, §4.3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct YuDualLedger {
    pub yu_name: String,
    pub source_domain: String,
    pub target_domain: String,
    /// Preserved invariants (`契`): structural relations / scale bounds guaranteed to commute.
    pub preserved_qi: Vec<String>,
    /// Discarded micro-fibers (`▼ 裂蕴`): dimensions / conservation laws / fields dropped by the analogy.
    pub discarded_lieyun: Vec<String>,
    /// Optional exact rational laxity bound (`量容`, zero float).
    pub lax_slack: Option<BigRat>,
    /// Optional explicit dimension-to-target map `(src_dim, tgt_dim)`.
    pub dim_map: Vec<(String, String)>,
}

impl YuDualLedger {
    pub fn polarity(&self) -> InfoPolarity {
        if self.discarded_lieyun.is_empty() {
            InfoPolarity::Conservative
        } else {
            InfoPolarity::CoarsenForget
        }
    }

    pub fn map_dim(&self, dim: &str) -> String {
        for (src, dst) in &self.dim_map {
            if src == dim {
                return dst.clone();
            }
        }
        dim.to_string()
    }

    pub fn preimage_dims(&self, target_dim: &str) -> Vec<String> {
        let mut out = Vec::new();
        for (src, dst) in &self.dim_map {
            if dst == target_dim && !out.iter().any(|x| x == src) {
                out.push(src.clone());
            }
        }
        if !out.iter().any(|x| x == target_dim) {
            out.push(target_dim.to_string());
        }
        out
    }

    /// Exact JSON wire format per `SPEC.md` §4.3 (`lax_slack` as `"n"` or `"p/q"` or `null`).
    pub fn to_json(&self) -> V {
        V::object(&[
            ("yu_name", V::String(self.yu_name.clone())),
            ("source_domain", V::String(self.source_domain.clone())),
            ("target_domain", V::String(self.target_domain.clone())),
            (
                "preserved_qi",
                V::Array(self.preserved_qi.iter().cloned().map(V::String).collect()),
            ),
            (
                "discarded_lieyun",
                V::Array(
                    self.discarded_lieyun
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "lax_slack",
                match &self.lax_slack {
                    Some(r) => V::String(r.to_display()),
                    None => V::Null,
                },
            ),
            (
                "dim_map",
                V::Array(
                    self.dim_map
                        .iter()
                        .map(|(a, b)| V::Array(vec![V::String(a.clone()), V::String(b.clone())]))
                        .collect(),
                ),
            ),
        ])
    }
}

/// Real-time `喻逾其界` violation payload (`SPEC.md` §3.3, §4.3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct YuBoundaryViolation {
    pub yu_name: String,
    pub target_entity: String,
    pub offending_dim: String,
    pub discarded_lieyun: Vec<String>,
    pub preserved_qi: Vec<String>,
}

impl YuBoundaryViolation {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("error_code", V::from(ERROR_YU_BEYOND_BOUND)),
            ("label", V::from(LABEL_YU_BEYOND_BOUND)),
            ("yu_name", V::String(self.yu_name.clone())),
            ("target_entity", V::String(self.target_entity.clone())),
            ("offending_dim", V::String(self.offending_dim.clone())),
            (
                "discarded_lieyun",
                V::Array(
                    self.discarded_lieyun
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "preserved_qi",
                V::Array(self.preserved_qi.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Result of checking a queried dimension on an entity against active `YuDualLedger`s.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum YuQueryOutcome {
    Preserved { yu_name: String, dim: String },
    BeyondBound(YuBoundaryViolation),
    Unconstrained,
}

/// Typed `喻` actions handled through `GlyphAction::YuAnalogy`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum YuActionKind {
    Declare(YuDualLedger),
    Apply {
        yu_name: String,
        source_entity: String,
        target_alias: Option<String>,
    },
    Compose {
        yu1_name: String,
        yu2_name: String,
        composed_name: Option<String>,
    },
    CheckBoundary {
        target_entity: String,
        queried_dim: String,
        claim_id: String,
    },
}

/// Lax functor composition `yu2 ∘ yu1 : A ~> C` (`SPEC.md` §3.2):
/// - `preserved_qi(yu2 ∘ yu1) = { inv ∈ yu1.preserved_qi | mapped(inv) ∈ yu2.preserved_qi }`
/// - `discarded_lieyun(yu2 ∘ yu1) = yu1.discarded_lieyun ∪ preimage(yu2.discarded_lieyun)` (monotone)
/// - `lax_slack(yu2 ∘ yu1) = yu1.lax_slack + yu2.lax_slack` (exact `BigRat` subadditivity).
pub fn yu_compose(yu1: &YuDualLedger, yu2: &YuDualLedger) -> Result<YuDualLedger, &'static str> {
    if yu1.target_domain != yu2.source_domain {
        return Err("YU_COMPOSE_DOMAIN_MISMATCH");
    }

    let mut discarded = Vec::new();
    let mut disc_set = BTreeSet::new();
    for d in &yu1.discarded_lieyun {
        if disc_set.insert(d.clone()) {
            discarded.push(d.clone());
        }
    }
    for d2 in &yu2.discarded_lieyun {
        for pre in yu1.preimage_dims(d2) {
            if disc_set.insert(pre.clone()) {
                discarded.push(pre);
            }
        }
        if disc_set.insert(d2.clone()) {
            discarded.push(d2.clone());
        }
    }

    let mut preserved = Vec::new();
    let mut pres_set = BTreeSet::new();
    for inv in &yu1.preserved_qi {
        let mapped = yu1.map_dim(inv);
        let kept_in_yu2 = yu2.preserved_qi.iter().any(|p| p == &mapped);
        let discarded_either = disc_set.contains(inv) || disc_set.contains(&mapped);
        if kept_in_yu2 && !discarded_either && pres_set.insert(inv.clone()) {
            preserved.push(inv.clone());
        }
    }

    let lax_slack = match (&yu1.lax_slack, &yu2.lax_slack) {
        (Some(a), Some(b)) => Some(a.add(b)?),
        (Some(a), None) => Some(a.clone()),
        (None, Some(b)) => Some(b.clone()),
        (None, None) => None,
    };

    let mut dim_map = Vec::new();
    let mut mapped_srcs = BTreeSet::new();
    for (s, m) in &yu1.dim_map {
        let t = yu2.map_dim(m);
        mapped_srcs.insert(s.clone());
        dim_map.push((s.clone(), t));
    }
    for (m, t) in &yu2.dim_map {
        if !mapped_srcs.contains(m) {
            dim_map.push((m.clone(), t.clone()));
        }
    }

    Ok(YuDualLedger {
        yu_name: format!("{}合{}", yu1.yu_name, yu2.yu_name),
        source_domain: yu1.source_domain.clone(),
        target_domain: yu2.target_domain.clone(),
        preserved_qi: preserved,
        discarded_lieyun: discarded,
        lax_slack,
        dim_map,
    })
}

/// Resolve the active `YuDualLedger` governing `entity_or_yu` (following tags, domains, and bridges).
pub fn resolve_yu_ledger_for_entity<'a>(
    world: &'a LiveWorldState,
    entity_or_yu: &str,
) -> Option<&'a YuDualLedger> {
    if let Some(yu_name) = world.yu_object_tags.get(entity_or_yu) {
        if let Some(ledger) = world.yu_ledgers.get(yu_name) {
            return Some(ledger);
        }
    }
    if let Some(ledger) = world.yu_ledgers.get(entity_or_yu) {
        return Some(ledger);
    }
    if let Some(obj) = world.objects.get(entity_or_yu) {
        if let Some(yu_name) = world.yu_object_tags.get(&obj.domain) {
            if let Some(ledger) = world.yu_ledgers.get(yu_name) {
                return Some(ledger);
            }
        }
        if let Some((bname, _)) = &obj.bridged_from {
            if let Some(ledger) = world.yu_ledgers.get(bname) {
                return Some(ledger);
            }
            if let Some(yu_name) = world.yu_object_tags.get(bname) {
                if let Some(ledger) = world.yu_ledgers.get(yu_name) {
                    return Some(ledger);
                }
            }
        }
    }
    None
}

/// Real-time `喻逾其界` boundary check on `(entity_or_yu, queried_dim)`.
/// Pure symbol-table match with zero hardcoded domain nouns (`SPEC.md` §3.3).
pub fn check_yu_boundary(
    world: &LiveWorldState,
    entity_or_yu: &str,
    queried_dim: &str,
) -> YuQueryOutcome {
    let Some(ledger) = resolve_yu_ledger_for_entity(world, entity_or_yu) else {
        return YuQueryOutcome::Unconstrained;
    };

    let hits_discarded = ledger.discarded_lieyun.iter().any(|d| d == queried_dim)
        || ledger
            .preimage_dims(queried_dim)
            .iter()
            .any(|pre| ledger.discarded_lieyun.iter().any(|d| d == pre));

    if hits_discarded {
        return YuQueryOutcome::BeyondBound(YuBoundaryViolation {
            yu_name: ledger.yu_name.clone(),
            target_entity: entity_or_yu.to_string(),
            offending_dim: queried_dim.to_string(),
            discarded_lieyun: ledger.discarded_lieyun.clone(),
            preserved_qi: ledger.preserved_qi.clone(),
        });
    }

    let hits_preserved = ledger.preserved_qi.iter().any(|p| {
        p == queried_dim || ledger.map_dim(p) == queried_dim
    });
    if hits_preserved {
        return YuQueryOutcome::Preserved {
            yu_name: ledger.yu_name.clone(),
            dim: queried_dim.to_string(),
        };
    }

    YuQueryOutcome::Unconstrained
}

/// Scan a downstream clause for any reference to a Yu-governed entity/bridge paired with a
/// discarded micro-fiber dimension `d ∈ ledger.discarded_lieyun` (longest-match, zero hardcoding).
pub fn scan_clause_yu_boundary(
    world: &LiveWorldState,
    clause: &str,
) -> Option<YuBoundaryViolation> {
    if world.yu_ledgers.is_empty() {
        return None;
    }

    // 1. Check tagged entities (longest entity name first for deterministic longest-match)
    let mut tagged_entities: Vec<(&String, &String)> = world.yu_object_tags.iter().collect();
    tagged_entities.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.0.cmp(b.0)));

    for (entity, yu_name) in &tagged_entities {
        if entity.is_empty() || !clause.contains(entity.as_str()) {
            continue;
        }
        if let Some(ledger) = world.yu_ledgers.get(yu_name.as_str()) {
            let mut dims: Vec<&String> = ledger.discarded_lieyun.iter().collect();
            dims.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
            for d in dims {
                if !d.is_empty() && clause.contains(d.as_str()) {
                    return Some(YuBoundaryViolation {
                        yu_name: ledger.yu_name.clone(),
                        target_entity: (*entity).clone(),
                        offending_dim: d.clone(),
                        discarded_lieyun: ledger.discarded_lieyun.clone(),
                        preserved_qi: ledger.preserved_qi.clone(),
                    });
                }
            }
        }
    }

    // 2. Check explicit `yu_name` or target domain citation paired with discarded dim
    let mut ledgers: Vec<&YuDualLedger> = world.yu_ledgers.values().collect();
    ledgers.sort_by(|a, b| {
        b.yu_name
            .len()
            .cmp(&a.yu_name.len())
            .then_with(|| a.yu_name.cmp(&b.yu_name))
    });
    for ledger in ledgers {
        let mentions_yu = (!ledger.yu_name.is_empty() && clause.contains(ledger.yu_name.as_str()))
            || (!ledger.target_domain.is_empty()
                && clause.contains(ledger.target_domain.as_str()));
        if !mentions_yu {
            continue;
        }
        let mut dims: Vec<&String> = ledger.discarded_lieyun.iter().collect();
        dims.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
        for d in dims {
            if !d.is_empty() && clause.contains(d.as_str()) {
                return Some(YuBoundaryViolation {
                    yu_name: ledger.yu_name.clone(),
                    target_entity: if clause.contains(ledger.yu_name.as_str()) {
                        ledger.yu_name.clone()
                    } else {
                        ledger.target_domain.clone()
                    },
                    offending_dim: d.clone(),
                    discarded_lieyun: ledger.discarded_lieyun.clone(),
                    preserved_qi: ledger.preserved_qi.clone(),
                });
            }
        }
    }

    None
}

/// Check if a clause references a Yu-governed entity and a `preserved_qi` dimension (without hitting discarded).
pub fn scan_clause_yu_preserved(
    world: &LiveWorldState,
    clause: &str,
) -> Option<(YuDualLedger, String, String)> {
    if world.yu_ledgers.is_empty() {
        return None;
    }
    let mut tagged_entities: Vec<(&String, &String)> = world.yu_object_tags.iter().collect();
    tagged_entities.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.0.cmp(b.0)));

    for (entity, yu_name) in tagged_entities {
        if entity.is_empty() || !clause.contains(entity.as_str()) {
            continue;
        }
        if let Some(ledger) = world.yu_ledgers.get(yu_name.as_str()) {
            for p in &ledger.preserved_qi {
                let mapped = ledger.map_dim(p);
                if (!p.is_empty() && clause.contains(p.as_str()))
                    || (!mapped.is_empty() && clause.contains(mapped.as_str()))
                {
                    return Some((ledger.clone(), entity.clone(), p.clone()));
                }
            }
        }
    }
    None
}

/// Pure read-only evaluator for `GlyphAction::YuAnalogy`.
/// Takes ONLY `&ReadOnlyStateView<'_>` and emits exact `WriteFootprint` + `ZoomSpan` micro-frames.
///
/// Compile-time purity proof: `propose_yu_action` accepts ONLY `&ReadOnlyStateView<'_>`,
/// never `&mut SessionSlab`:
/// ```compile_fail
/// use daoli_seed::yu_functor::{propose_yu_action, YuActionKind};
/// use daoli_seed::sealed_slab::sealed_slab::SessionSlab;
/// let mut slab = SessionSlab::new();
/// let op = YuActionKind::CheckBoundary {
///     target_entity: "a".into(),
///     queried_dim: "d".into(),
///     claim_id: "c".into(),
/// };
/// let _ = propose_yu_action("喻", (0, 3), &op, &mut slab);
/// ```
pub fn propose_yu_action(
    glyph: &str,
    span: (usize, usize),
    op: &YuActionKind,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    match op {
        YuActionKind::Declare(ledger) => {
            let polarity = ledger.polarity();
            let reg_atom = MutationAtom::RegisterYuLedger(ledger.clone());
            let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
                id: format!("立喻:{}", ledger.yu_name),
                verdict: EpistemicVerdict::Ding,
                detail: format!(
                    "立喻 {} : {} ~> {} (契={:?}, 裂={:?})",
                    ledger.yu_name,
                    ledger.source_domain,
                    ledger.target_domain,
                    ledger.preserved_qi,
                    ledger.discarded_lieyun
                ),
                fiber_split_pair: None,
            });
            let micro_env = ProposedDelta {
                glyph: String::from("映"),
                utf8_span: span,
                operator_kind: String::from("L0.Morphism(喻册登记)"),
                dao_anchor: String::from(dao_anchor_for_glyph("映")),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: vec![reg_atom.clone()],
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("登记松弛函子双账本 {}", ledger.yu_name)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(ledger.clone()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };
            let micro_claim = ProposedDelta {
                glyph: String::from("分"),
                utf8_span: span,
                operator_kind: String::from("L0.DualLedgerSplit(契/裂)"),
                dao_anchor: String::from(dao_anchor_for_glyph("分")),
                pre_digest64,
                polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![claim_atom.clone()],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(ledger.clone()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };
            ProposedDelta {
                glyph: glyph.to_string(),
                utf8_span: span,
                operator_kind: String::from("L1.YuLaxFunctor.Declare(立喻)"),
                dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                pre_digest64,
                polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::ClaimRoot),
                mutations: vec![reg_atom, claim_atom],
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!(
                        "立喻 {} : {} ~> {}",
                        ledger.yu_name, ledger.source_domain, ledger.target_domain
                    )],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(ledger.clone()),
                    notes: vec![format!(
                        "契({}) / ▼裂蕴({})",
                        ledger.preserved_qi.len(),
                        ledger.discarded_lieyun.len()
                    )],
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 2,
                zoom_micro_proposals: vec![micro_env, micro_claim],
            }
        }
        YuActionKind::Compose {
            yu1_name,
            yu2_name,
            composed_name,
        } => {
            let composed_res = match (world.yu_ledgers.get(yu1_name), world.yu_ledgers.get(yu2_name))
            {
                (Some(y1), Some(y2)) => yu_compose(y1, y2).map(|mut c| {
                    if let Some(cname) = composed_name {
                        c.yu_name = cname.clone();
                    }
                    c
                }),
                _ => Err("YU_LEDGER_NOT_FOUND"),
            };

            match composed_res {
                Ok(composed) => {
                    let polarity = composed.polarity();
                    let reg_atom = MutationAtom::RegisterYuLedger(composed.clone());
                    let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
                        id: format!("合喻:{}", composed.yu_name),
                        verdict: EpistemicVerdict::Ding,
                        detail: format!(
                            "合喻 {} := {} ∘ {} (契={:?}, ▼裂={:?})",
                            composed.yu_name,
                            yu2_name,
                            yu1_name,
                            composed.preserved_qi,
                            composed.discarded_lieyun
                        ),
                        fiber_split_pair: None,
                    });
                    let micro_env = ProposedDelta {
                        glyph: String::from("映"),
                        utf8_span: span,
                        operator_kind: String::from("L0.MorphismCompose(合喻)"),
                        dao_anchor: String::from(dao_anchor_for_glyph("映")),
                        pre_digest64,
                        polarity,
                        verdict: EpistemicVerdict::Ding,
                        footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                        mutations: vec![reg_atom.clone()],
                        delta_phi: DeltaPhiAccount::default(),
                        delta_info: DeltaInfoAccount {
                            wall_before,
                            wall_after: wall_before,
                            yu_ledger: Some(composed.clone()),
                            ..DeltaInfoAccount::default()
                        },
                        delta_change: DeltaChangeAccount {
                            goal_stack_depth_before: goal_before,
                            goal_stack_depth_after: goal_before,
                            lin_depth_before: lin_before,
                            lin_depth_after: lin_before,
                            ..DeltaChangeAccount::default()
                        },
                        unfold_rank: 0,
                        zoom_micro_proposals: Vec::new(),
                    };
                    let micro_claim = ProposedDelta {
                        glyph: String::from("分"),
                        utf8_span: span,
                        operator_kind: String::from("L0.MonotoneLossLedger(裂蕴单调)"),
                        dao_anchor: String::from(dao_anchor_for_glyph("分")),
                        pre_digest64,
                        polarity,
                        verdict: EpistemicVerdict::Ding,
                        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                        mutations: vec![claim_atom.clone()],
                        delta_phi: DeltaPhiAccount::default(),
                        delta_info: DeltaInfoAccount {
                            wall_before,
                            wall_after: wall_before,
                            yu_ledger: Some(composed.clone()),
                            ..DeltaInfoAccount::default()
                        },
                        delta_change: DeltaChangeAccount {
                            goal_stack_depth_before: goal_before,
                            goal_stack_depth_after: goal_before,
                            lin_depth_before: lin_before,
                            lin_depth_after: lin_before,
                            ..DeltaChangeAccount::default()
                        },
                        unfold_rank: 0,
                        zoom_micro_proposals: Vec::new(),
                    };
                    ProposedDelta {
                        glyph: glyph.to_string(),
                        utf8_span: span,
                        operator_kind: String::from("L1.YuLaxFunctor.Compose(合喻)"),
                        dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                        pre_digest64,
                        polarity,
                        verdict: EpistemicVerdict::Ding,
                        footprint: WriteFootprint::empty()
                            .with_root(StateRootSlot::EnvRoot)
                            .with_root(StateRootSlot::ClaimRoot),
                        mutations: vec![reg_atom, claim_atom],
                        delta_phi: DeltaPhiAccount {
                            notes: vec![format!("合喻 {} ∘ {} -> {}", yu2_name, yu1_name, composed.yu_name)],
                            ..DeltaPhiAccount::default()
                        },
                        delta_info: DeltaInfoAccount {
                            wall_before,
                            wall_after: wall_before,
                            yu_ledger: Some(composed),
                            ..DeltaInfoAccount::default()
                        },
                        delta_change: DeltaChangeAccount {
                            goal_stack_depth_before: goal_before,
                            goal_stack_depth_after: goal_before,
                            lin_depth_before: lin_before,
                            lin_depth_after: lin_before,
                            ..DeltaChangeAccount::default()
                        },
                        unfold_rank: 2,
                        zoom_micro_proposals: vec![micro_env, micro_claim],
                    }
                }
                Err(code) => ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("L1.YuLaxFunctor.Compose(缺)"),
                    dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                    pre_digest64,
                    polarity: InfoPolarity::ShockConflict,
                    verdict: EpistemicVerdict::Que,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: format!("合喻失败:{}∘{}", yu2_name, yu1_name),
                        verdict: EpistemicVerdict::Que,
                        detail: format!("合喻条件未满: {}", code),
                        fiber_split_pair: None,
                    })],
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        error_code: Some(code.to_string()),
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                },
            }
        }
        YuActionKind::Apply {
            yu_name,
            source_entity,
            target_alias,
        } => {
            let Some(base_ledger) = world.yu_ledgers.get(yu_name).cloned() else {
                return ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("L1.YuLaxFunctor.Apply(未登记喻)"),
                    dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                    pre_digest64,
                    polarity: InfoPolarity::ShockConflict,
                    verdict: EpistemicVerdict::Que,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: format!("施喻未登记:{}", yu_name),
                        verdict: EpistemicVerdict::Que,
                        detail: format!("未登记松弛函子 {}", yu_name),
                        fiber_split_pair: None,
                    })],
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        error_code: Some(String::from("YU_LEDGER_NOT_FOUND")),
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                };
            };

            let target_name = target_alias
                .clone()
                .unwrap_or_else(|| format!("{}喻{}", yu_name, source_entity));

            // Propagate & compose if `source_entity` is already governed by a prior `YuDualLedger`!
            let (effective_ledger, register_effective) =
                if let Some(prev_ledger) = resolve_yu_ledger_for_entity(world, source_entity) {
                    if let Ok(comp) = yu_compose(prev_ledger, &base_ledger) {
                        (comp, true)
                    } else {
                        // Even when intermediate domains differ by subtype, monotonically union discarded fibers!
                        let mut merged = base_ledger.clone();
                        merged.yu_name = format!("{}合{}", prev_ledger.yu_name, base_ledger.yu_name);
                        for d in &prev_ledger.discarded_lieyun {
                            if !merged.discarded_lieyun.iter().any(|x| x == d) {
                                merged.discarded_lieyun.push(d.clone());
                            }
                        }
                        merged
                            .preserved_qi
                            .retain(|p| !merged.discarded_lieyun.iter().any(|d| d == p));
                        if let (Some(s1), Some(s2)) = (&prev_ledger.lax_slack, &base_ledger.lax_slack) {
                            if let Ok(sum) = s1.add(s2) {
                                merged.lax_slack = Some(sum);
                            }
                        }
                        (merged, true)
                    }
                } else {
                    (base_ledger.clone(), false)
                };

            let mut target_obj = ObjectVal::new(
                target_name.clone(),
                effective_ledger.target_domain.clone(),
            );
            target_obj.bridged_from = Some((
                effective_ledger.yu_name.clone(),
                effective_ledger.source_domain.clone(),
            ));
            if let Some(src_obj) = world.objects.get(source_entity) {
                for (fk, fv) in &src_obj.fields {
                    if !effective_ledger.discarded_lieyun.iter().any(|d| d == fk) {
                        let mapped_k = effective_ledger.map_dim(fk);
                        target_obj.fields.insert(mapped_k, fv.clone());
                    }
                }
            }
            if let Some(t_schema) = world.domains.get(&effective_ledger.target_domain) {
                for f in &t_schema.fields {
                    if !effective_ledger.discarded_lieyun.iter().any(|d| d == f) {
                        target_obj
                            .fields
                            .entry(f.clone())
                            .or_insert_with(|| FieldVal::Rat(BigRat::one()));
                    }
                }
            }

            let polarity = effective_ledger.polarity();
            let scope_depth = world.focus_stack.current_scope_depth();
            let order_idx = world.focus_stack.next_order_idx;
            let focus_entry = FocusEntry {
                name: target_name.clone(),
                domain: effective_ledger.target_domain.clone(),
                weight: 1,
                scope_depth,
                order_idx,
                origin: FocusOrigin::MediatedResult,
            };
            let focus_event = CombinatorFocusEvent {
                action: String::from("push"),
                origin: String::from(FocusOrigin::MediatedResult.as_str()),
                candidates: vec![target_name.clone()],
                resolved: Some(target_name.clone()),
                scope_depth,
                weight: 1,
            };

            // Micro 1 (`映` transport on `EnvRoot`)
            let mut m1_atoms = Vec::new();
            if register_effective {
                m1_atoms.push(MutationAtom::RegisterYuLedger(effective_ledger.clone()));
            }
            m1_atoms.push(MutationAtom::RegisterObject(target_obj));
            m1_atoms.push(MutationAtom::TagYuObject {
                entity: target_name.clone(),
                yu_name: effective_ledger.yu_name.clone(),
            });
            let micro1 = ProposedDelta {
                glyph: String::from("映"),
                utf8_span: span,
                operator_kind: String::from("L0.Morphism(喻载体迁移)"),
                dao_anchor: String::from(dao_anchor_for_glyph("映")),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: m1_atoms.clone(),
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("{} := {}({})", target_name, effective_ledger.yu_name, source_entity)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(effective_ledger.clone()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            // Micro 2 (`境` quotient observation on `WindowRoot`)
            let win_atom = MutationAtom::RegisterWindow(WindowRecord {
                name: format!("喻境:{}", effective_ledger.yu_name),
                inner_domain: effective_ledger.source_domain.clone(),
                outer_domain: effective_ledger.target_domain.clone(),
                blocks: if effective_ledger.discarded_lieyun.is_empty() {
                    vec![vec![source_entity.clone()]]
                } else {
                    vec![
                        effective_ledger.preserved_qi.clone(),
                        effective_ledger.discarded_lieyun.clone(),
                    ]
                },
                is_closed: effective_ledger.discarded_lieyun.is_empty(),
            });
            let micro2 = ProposedDelta {
                glyph: String::from("境"),
                utf8_span: span,
                operator_kind: String::from("L0.Observation(喻商化视界)"),
                dao_anchor: String::from(dao_anchor_for_glyph("境")),
                pre_digest64,
                polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::WindowRoot),
                mutations: vec![win_atom.clone()],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    window_event: Some(format!("喻境:{}", effective_ledger.yu_name)),
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(effective_ledger.clone()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            // Micro 3 (`分` split of discarded micro-fibers on `ClaimRoot`)
            let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
                id: format!("施喻:{}->{}", effective_ledger.yu_name, target_name),
                verdict: EpistemicVerdict::Ding,
                detail: format!(
                    "施喻 {}({}) => {} | 契={:?} | ▼裂={:?}",
                    effective_ledger.yu_name,
                    source_entity,
                    target_name,
                    effective_ledger.preserved_qi,
                    effective_ledger.discarded_lieyun
                ),
                fiber_split_pair: if effective_ledger.discarded_lieyun.is_empty() {
                    None
                } else {
                    Some((
                        effective_ledger
                            .preserved_qi
                            .first()
                            .cloned()
                            .unwrap_or_else(|| String::from("契")),
                        effective_ledger.discarded_lieyun[0].clone(),
                    ))
                },
            });
            let micro3 = ProposedDelta {
                glyph: String::from("分"),
                utf8_span: span,
                operator_kind: String::from("L0.DiscardedFiberSplit(▼裂蕴入账)"),
                dao_anchor: String::from(dao_anchor_for_glyph("分")),
                pre_digest64,
                polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![claim_atom.clone()],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(effective_ledger.clone()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            // Micro 4 (`量`/`临`: optional slack ledger on `ScaleRoot` + focus push on `GoalRoot`)
            let focus_atom = MutationAtom::PushFocus {
                entry: Some(focus_entry),
                new_frame: false,
            };
            let mut m4_atoms = vec![focus_atom.clone()];
            let mut m4_fp = WriteFootprint::empty().with_root(StateRootSlot::GoalRoot);
            if let Some(slack) = &effective_ledger.lax_slack {
                m4_fp = m4_fp.with_root(StateRootSlot::ScaleRoot);
                m4_atoms.push(MutationAtom::UpdateScale(ScaleLedgerEntry {
                    entity: target_name.clone(),
                    storage: slack.clone(),
                    supply: BigRat::zero(),
                    drain: BigRat::zero(),
                    floor: BigRat::zero(),
                    within_bound: !slack.is_neg(),
                }));
            }
            let micro4 = ProposedDelta {
                glyph: String::from("量"),
                utf8_span: span,
                operator_kind: String::from("L0.OrderedScaleAndFocus(量容/临)"),
                dao_anchor: String::from(dao_anchor_for_glyph("量")),
                pre_digest64,
                polarity: InfoPolarity::Conservative,
                verdict: EpistemicVerdict::Ding,
                footprint: m4_fp.clone(),
                mutations: m4_atoms.clone(),
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event.clone()],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            let mut all_mutations = Vec::new();
            all_mutations.extend(m1_atoms);
            all_mutations.push(win_atom);
            all_mutations.push(claim_atom);
            all_mutations.extend(m4_atoms);

            let agg_fp = WriteFootprint::empty()
                .with_root(StateRootSlot::EnvRoot)
                .with_root(StateRootSlot::WindowRoot)
                .with_root(StateRootSlot::ClaimRoot)
                .union(&m4_fp);

            ProposedDelta {
                glyph: glyph.to_string(),
                utf8_span: span,
                operator_kind: format!("L1.YuLaxFunctor.Apply({})", effective_ledger.yu_name),
                dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                pre_digest64,
                polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: agg_fp,
                mutations: all_mutations,
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!(
                        "施喻 {}({}) => {}",
                        effective_ledger.yu_name, source_entity, target_name
                    )],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    window_event: Some(format!("喻境:{}", effective_ledger.yu_name)),
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: Some(effective_ledger),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!("施喻 {}", target_name)),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 2,
                zoom_micro_proposals: vec![micro1, micro2, micro3, micro4],
            }
        }
        YuActionKind::CheckBoundary {
            target_entity,
            queried_dim,
            claim_id,
        } => {
            let outcome = check_yu_boundary(world, target_entity, queried_dim);
            let ledger_opt = resolve_yu_ledger_for_entity(world, target_entity).cloned();
            match outcome {
                YuQueryOutcome::BeyondBound(violation) => ProposedDelta {
                    glyph: String::from("喻"),
                    utf8_span: span,
                    operator_kind: String::from("L1.YuBeyondBound(喻逾其界)"),
                    dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.yuBeyondBoundBlocked"),
                    pre_digest64,
                    polarity: InfoPolarity::ShockConflict,
                    verdict: EpistemicVerdict::Bei,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: claim_id.clone(),
                        verdict: EpistemicVerdict::Bei,
                        detail: format!(
                            "{} [{}]: 喻「{}」之靶「{}」禁止推演已弃微纤「{}」",
                            LABEL_YU_BEYOND_BOUND,
                            ERROR_YU_BEYOND_BOUND,
                            violation.yu_name,
                            violation.target_entity,
                            violation.offending_dim
                        ),
                        fiber_split_pair: Some((
                            violation
                                .preserved_qi
                                .first()
                                .cloned()
                                .unwrap_or_else(|| String::from("契")),
                            violation.offending_dim.clone(),
                        )),
                    })],
                    delta_phi: DeltaPhiAccount {
                        notes: vec![format!(
                            "{}: {} 不在 契 而在 ▼裂蕴",
                            LABEL_YU_BEYOND_BOUND, violation.offending_dim
                        )],
                        ..DeltaPhiAccount::default()
                    },
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        error_code: Some(String::from(ERROR_YU_BEYOND_BOUND)),
                        yu_ledger: ledger_opt,
                        yu_boundary_violation: Some(violation),
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                },
                YuQueryOutcome::Preserved { yu_name, dim } => ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("L1.YuPreservedQuery(契内推演)"),
                    dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.yuCompPreservedSound"),
                    pre_digest64,
                    polarity: InfoPolarity::Conservative,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: claim_id.clone(),
                        verdict: EpistemicVerdict::Ding,
                        detail: format!("喻「{}」保真维度「{}」∈ 契 -> 定", yu_name, dim),
                        fiber_split_pair: None,
                    })],
                    delta_phi: DeltaPhiAccount {
                        notes: vec![format!("{} ∈ 契({})", dim, yu_name)],
                        ..DeltaPhiAccount::default()
                    },
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        yu_ledger: ledger_opt,
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                },
                YuQueryOutcome::Unconstrained => ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("L1.YuBoundaryCheck(无越界)"),
                    dao_anchor: String::from(dao_anchor_for_glyph("喻")),
                    pre_digest64,
                    polarity: InfoPolarity::Conservative,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: claim_id.clone(),
                        verdict: EpistemicVerdict::Ding,
                        detail: format!("查界({}:{}) 无裂蕴违例", target_entity, queried_dim),
                        fiber_split_pair: None,
                    })],
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        yu_ledger: ledger_opt,
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                },
            }
        }
    }
}

/// Paired agent and its declared `立喻曰` bridge for intersubjective calibration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AgentMirrorBridge {
    pub agent_id: String,
    pub ledger: YuDualLedger,
}

/// Structural regime classified against `Dao.Core.Extensions.IntersubjectiveField`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntersubjectiveRegime {
    JointMirrorRestored,
    CoerciveUniformityBlind,
    IsolatedSilosBlind,
    CoverHolonomyObstructed,
    /// Fewer than two agents: no second perspective exists, so neither coercive uniformity
    /// nor a joint mirror can be read off; only the single view's own blind dims are reported.
    SingleAgentNoComparison,
}

impl IntersubjectiveRegime {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::JointMirrorRestored => "JOINT_MIRROR_RESTORED",
            Self::CoerciveUniformityBlind => "COERCIVE_UNIFORMITY_BLIND",
            Self::IsolatedSilosBlind => "ISOLATED_SILOS_BLIND",
            Self::CoverHolonomyObstructed => "COVER_HOLONOMY_OBSTRUCTED",
            Self::SingleAgentNoComparison => "SINGLE_AGENT_NO_COMPARISON",
        }
    }

    pub fn zh_label(&self) -> &'static str {
        match self {
            Self::JointMirrorRestored => "异质互镜照亮底座",
            Self::CoerciveUniformityBlind => "强迫齐同致盲",
            Self::IsolatedSilosBlind => "私域孤立漏失底座",
            Self::CoverHolonomyObstructed => "覆图环戾阻断互镜",
            Self::SingleAgentNoComparison => "单主体无互镜可比",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AgentCoverageSummary {
    pub agent_id: String,
    pub yu_name: String,
    pub covered_dims: Vec<String>,
    pub blind_dims: Vec<String>,
}

fn json_str_array(items: &[String]) -> V {
    let mut arr = Vec::with_capacity(items.len());
    for s in items {
        arr.push(V::String(s.clone()));
    }
    V::Array(arr)
}

impl AgentCoverageSummary {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("agent_id", V::String(self.agent_id.clone())),
            ("yu_name", V::String(self.yu_name.clone())),
            ("covered_dims", json_str_array(&self.covered_dims)),
            ("blind_dims", json_str_array(&self.blind_dims)),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntersubjectiveMirrorReport {
    pub regime: IntersubjectiveRegime,
    pub lean_anchor: &'static str,
    pub shared_base_dims: Vec<String>,
    pub agent_summaries: Vec<AgentCoverageSummary>,
    pub uniform_intersection_dims: Vec<String>,
    pub joint_mirror_union_dims: Vec<String>,
    pub remaining_blind_dims: Vec<String>,
    pub all_solo_blind: bool,
    pub strict_complementary_lift: bool,
    pub gluing_status: &'static str,
    pub synthesized_wen4: String,
}

impl IntersubjectiveMirrorReport {
    pub fn to_json(&self) -> V {
        let mut summaries = Vec::with_capacity(self.agent_summaries.len());
        for s in &self.agent_summaries {
            summaries.push(s.to_json());
        }
        V::object(&[
            ("ok", V::Bool(true)),
            ("regime", V::from(self.regime.as_str())),
            ("regime_zh", V::from(self.regime.zh_label())),
            ("lean_anchor", V::from(self.lean_anchor)),
            ("shared_base_dims", json_str_array(&self.shared_base_dims)),
            ("agent_summaries", V::Array(summaries)),
            (
                "uniform_intersection_dims",
                json_str_array(&self.uniform_intersection_dims),
            ),
            (
                "joint_mirror_union_dims",
                json_str_array(&self.joint_mirror_union_dims),
            ),
            (
                "remaining_blind_dims",
                json_str_array(&self.remaining_blind_dims),
            ),
            ("all_solo_blind", V::Bool(self.all_solo_blind)),
            (
                "strict_complementary_lift",
                V::Bool(self.strict_complementary_lift),
            ),
            ("gluing_status", V::from(self.gluing_status)),
            ("synthesized_wen4", V::String(self.synthesized_wen4.clone())),
            (
                "certification_boundary",
                V::from("NEVER_CERTIFIED_BY_FINITE_LOGS"),
            ),
            (
                "normative_boundary",
                V::from("NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"),
            ),
        ])
    }
}

/// Calibrate heterogeneous agent `立喻曰` dual-ledgers over shared base dimensions
/// against `Dao.Core.Extensions.IntersubjectiveField` (without coercive uniformity `齐同`).
pub fn calibrate_intersubjective_mirror(
    shared_base_dims: &[String],
    agents: &[AgentMirrorBridge],
    gluing_cover: Option<&CoverSiteInput>,
) -> Result<IntersubjectiveMirrorReport, &'static str> {
    if shared_base_dims.is_empty()
        || agents.is_empty()
        || shared_base_dims.iter().any(|d| d.trim().is_empty())
        || agents.iter().any(|a| a.agent_id.trim().is_empty())
    {
        return Err("E-INTERSUBJ-EMPTY");
    }

    let mut agent_summaries = Vec::with_capacity(agents.len());

    for agent in agents {
        let mut covered = Vec::new();
        let mut blind = Vec::new();
        for dim in shared_base_dims {
            let in_qi = agent
                .ledger
                .preserved_qi
                .iter()
                .any(|p| agent.ledger.map_dim(p) == *dim);
            let in_lie = agent
                .ledger
                .discarded_lieyun
                .iter()
                .any(|l| agent.ledger.map_dim(l) == *dim);
            if in_qi && !in_lie {
                covered.push(dim.clone());
            } else {
                blind.push(dim.clone());
            }
        }
        agent_summaries.push(AgentCoverageSummary {
            agent_id: agent.agent_id.clone(),
            yu_name: agent.ledger.yu_name.clone(),
            covered_dims: covered,
            blind_dims: blind,
        });
    }

    let all_same_view = agent_summaries
        .iter()
        .all(|s| s.covered_dims == agent_summaries[0].covered_dims);

    let mut uniform_intersection_dims = Vec::new();
    let mut joint_mirror_union_dims = Vec::new();
    let mut remaining_blind_dims = Vec::new();

    for dim in shared_base_dims {
        let in_all = agent_summaries
            .iter()
            .all(|s| s.covered_dims.iter().any(|d| d == dim));
        let in_any = agent_summaries
            .iter()
            .any(|s| s.covered_dims.iter().any(|d| d == dim));
        if in_all {
            uniform_intersection_dims.push(dim.clone());
        }
        if in_any {
            joint_mirror_union_dims.push(dim.clone());
        } else {
            remaining_blind_dims.push(dim.clone());
        }
    }

    let all_solo_blind = agent_summaries.iter().all(|s| !s.blind_dims.is_empty());

    let gluing_status = match gluing_cover {
        Some(site) => match solve_cover_site(site).status {
            CoverGlueStatus::HuanGuan => "preserved",
            CoverGlueStatus::HuanZu | CoverGlueStatus::HuanLi => "obstructed",
        },
        None => "preserved",
    };

    let (regime, lean_anchor, strict_complementary_lift, tail_clause) = if gluing_status
        == "obstructed"
    {
        (
            IntersubjectiveRegime::CoverHolonomyObstructed,
            "Dao.Core.Structure.CoveringAndGluing.coverTwistHolonomyRefutesGlue",
            false,
            "覆验环戾。",
        )
    } else if agents.len() < 2 {
        // A lone view agrees with itself trivially: that is not coerced uniformity, and one
        // view covering everything is not a joint mirror. Only its own blindness is named.
        if remaining_blind_dims.is_empty() {
            (
                IntersubjectiveRegime::SingleAgentNoComparison,
                "",
                false,
                "单主体无互镜可比，独观无盲。",
            )
        } else {
            (
                IntersubjectiveRegime::SingleAgentNoComparison,
                "Dao.Core.Kernel.Observation.agreeRefutesClosedCert",
                false,
                "单主体无互镜可比，独观仍缺。",
            )
        }
    } else if remaining_blind_dims.is_empty() {
        (
            IntersubjectiveRegime::JointMirrorRestored,
            "Dao.Core.Extensions.IntersubjectiveField.intersubjectiveJointMirrorRestoresSharedBase",
            all_solo_blind,
            "互镜无盲，覆验环贯。",
        )
    } else if all_same_view {
        (
            IntersubjectiveRegime::CoerciveUniformityBlind,
            "Dao.Core.Extensions.IntersubjectiveField.coerciveUniformityBlindsDistinctSlice",
            false,
            "强迫齐同致盲，互镜仍缺。",
        )
    } else {
        (
            IntersubjectiveRegime::IsolatedSilosBlind,
            "Dao.Core.Extensions.IntersubjectiveField.isolatedSilosFailSharedBase",
            false,
            "私域孤立，互镜仍缺。",
        )
    };

    let mut synthesized_wen4 = String::new();
    for a in agents {
        synthesized_wen4.push_str("立喻曰");
        synthesized_wen4.push_str(&a.ledger.yu_name);
        synthesized_wen4.push_str("，由");
        synthesized_wen4.push_str(&a.ledger.source_domain);
        synthesized_wen4.push_str("喻");
        synthesized_wen4.push_str(&a.ledger.target_domain);
        synthesized_wen4.push_str("，契");
        if a.ledger.preserved_qi.is_empty() {
            synthesized_wen4.push('空');
        } else {
            for (idx, item) in a.ledger.preserved_qi.iter().enumerate() {
                if idx > 0 {
                    synthesized_wen4.push('、');
                }
                synthesized_wen4.push_str(item);
            }
        }
        synthesized_wen4.push_str("，裂");
        if a.ledger.discarded_lieyun.is_empty() {
            synthesized_wen4.push('空');
        } else {
            for (idx, item) in a.ledger.discarded_lieyun.iter().enumerate() {
                if idx > 0 {
                    synthesized_wen4.push('、');
                }
                synthesized_wen4.push_str(item);
            }
        }
        synthesized_wen4.push_str("。\n");
    }
    synthesized_wen4.push_str("合观互镜，");
    synthesized_wen4.push_str(tail_clause);

    Ok(IntersubjectiveMirrorReport {
        regime,
        lean_anchor,
        shared_base_dims: shared_base_dims.to_vec(),
        agent_summaries,
        uniform_intersection_dims,
        joint_mirror_union_dims,
        remaining_blind_dims,
        all_solo_blind,
        strict_complementary_lift,
        gluing_status,
        synthesized_wen4,
    })
}

#[cfg(test)]
mod intersubjective_tests {
    use super::*;
    use crate::canon::WallTaint;
    use crate::coprod_cover::{CoverOverlap, CoverPatch, OverlapConstraint};

    fn mk_bridge(agent_id: &str, yu_name: &str, qi: &[&str], lie: &[&str]) -> AgentMirrorBridge {
        AgentMirrorBridge {
            agent_id: agent_id.to_string(),
            ledger: YuDualLedger {
                yu_name: yu_name.to_string(),
                source_domain: format!("{}域", agent_id),
                target_domain: String::from("共域"),
                preserved_qi: qi.iter().map(|s| s.to_string()).collect(),
                discarded_lieyun: lie.iter().map(|s| s.to_string()).collect(),
                lax_slack: None,
                dim_map: Vec::new(),
            },
        }
    }

    #[test]
    fn test_intersubjective_joint_mirror_restores_shared_base() {
        let base = vec![String::from("底一"), String::from("底二")];
        let agents = vec![
            mk_bridge("甲", "甲观喻", &["底一"], &["底二"]),
            mk_bridge("乙", "乙观喻", &["底二"], &["底一"]),
        ];
        let rep = calibrate_intersubjective_mirror(&base, &agents, None).unwrap();
        assert_eq!(rep.regime, IntersubjectiveRegime::JointMirrorRestored);
        assert!(rep.all_solo_blind);
        assert!(rep.strict_complementary_lift);
        assert!(rep.remaining_blind_dims.is_empty());
        assert_eq!(rep.joint_mirror_union_dims, base);
        assert!(rep.synthesized_wen4.contains("覆验环贯"));
    }

    #[test]
    fn test_intersubjective_coercive_uniformity_blinds_shared_base() {
        let base = vec![String::from("底一"), String::from("底二")];
        let agents = vec![
            mk_bridge("甲", "同观甲", &["底一"], &["底二"]),
            mk_bridge("乙", "同观乙", &["底一"], &["底二"]),
        ];
        let rep = calibrate_intersubjective_mirror(&base, &agents, None).unwrap();
        assert_eq!(rep.regime, IntersubjectiveRegime::CoerciveUniformityBlind);
        assert!(!rep.strict_complementary_lift);
        assert_eq!(rep.remaining_blind_dims, vec![String::from("底二")]);
    }

    #[test]
    fn test_intersubjective_single_agent_is_not_coercive_uniformity() {
        let base = vec![String::from("底一"), String::from("底二")];
        let solo_blind = vec![mk_bridge("甲", "独观甲", &["底一"], &["底二"])];
        let rep = calibrate_intersubjective_mirror(&base, &solo_blind, None).unwrap();
        assert_eq!(rep.regime, IntersubjectiveRegime::SingleAgentNoComparison);
        assert_ne!(rep.regime, IntersubjectiveRegime::CoerciveUniformityBlind);
        assert_eq!(rep.regime.as_str(), "SINGLE_AGENT_NO_COMPARISON");
        assert_eq!(rep.lean_anchor, "Dao.Core.Kernel.Observation.agreeRefutesClosedCert");
        assert!(!rep.strict_complementary_lift);
        assert_eq!(rep.remaining_blind_dims, vec![String::from("底二")]);
        assert!(!rep.synthesized_wen4.contains("齐同"));

        let solo_full = vec![mk_bridge("甲", "全观甲", &["底一", "底二"], &[])];
        let rep_full = calibrate_intersubjective_mirror(&base, &solo_full, None).unwrap();
        assert_eq!(rep_full.regime, IntersubjectiveRegime::SingleAgentNoComparison);
        assert!(!rep_full.strict_complementary_lift);
        assert!(rep_full.remaining_blind_dims.is_empty());
        assert!(!rep_full.synthesized_wen4.contains("互镜无盲"));
    }

    #[test]
    fn test_intersubjective_isolated_silos_still_miss_third_dim() {
        let base = vec![
            String::from("底一"),
            String::from("底二"),
            String::from("底三"),
        ];
        let agents = vec![
            mk_bridge("甲", "偏观甲", &["底一"], &["底二", "底三"]),
            mk_bridge("乙", "偏观乙", &["底二"], &["底一", "底三"]),
        ];
        let rep = calibrate_intersubjective_mirror(&base, &agents, None).unwrap();
        assert_eq!(rep.regime, IntersubjectiveRegime::IsolatedSilosBlind);
        assert_eq!(rep.remaining_blind_dims, vec![String::from("底三")]);
    }

    #[test]
    fn test_intersubjective_cover_holonomy_obstruction() {
        let base = vec![String::from("底一"), String::from("底二")];
        let agents = vec![
            mk_bridge("甲", "甲观喻", &["底一"], &["底二"]),
            mk_bridge("乙", "乙观喻", &["底二"], &["底一"]),
        ];
        let twisted = CoverSiteInput {
            atlas_id: String::from("覆::环戾"),
            patches: vec![
                CoverPatch {
                    name: String::from("片甲"),
                    local_valid: vec![0],
                    wall: WallTaint::pure_s1(),
                },
                CoverPatch {
                    name: String::from("片乙"),
                    local_valid: vec![0],
                    wall: WallTaint::pure_s1(),
                },
            ],
            values: vec![String::from("值零"), String::from("值一")],
            overlaps: vec![CoverOverlap {
                src: 0,
                dst: 1,
                constraint: OverlapConstraint::NotEqual,
                label: String::from("扭曲"),
            }],
        };
        let rep = calibrate_intersubjective_mirror(&base, &agents, Some(&twisted)).unwrap();
        assert_eq!(rep.regime, IntersubjectiveRegime::CoverHolonomyObstructed);
        assert_eq!(rep.gluing_status, "obstructed");
        assert!(rep.synthesized_wen4.contains("覆验环戾"));
    }
}
