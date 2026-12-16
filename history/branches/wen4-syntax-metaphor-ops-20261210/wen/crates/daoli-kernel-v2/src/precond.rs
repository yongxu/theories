//! Native unbounded open precondition fiber headers (`PrecondExpr` / `PrecondHeader`).
//!
//! Unlike fixed-width bitmasks, `PrecondExpr` is an arbitrarily nestable structural
//! expression tree encoding applicability fibers `Φ_g` (`Dao.Core.CoproductAndCovering.PrecondFiber`).
//! The kernel enforces:
//! 1. Antitone refinement (`Refines` must strengthen its parent's precondition fiber);
//! 2. Exact goal-root equivalence of `PrecondHeader` during `verify_dcert_v2` (defeating
//!    `G-ATK` precondition tampering).

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelErrorV2;
use crate::term::ConstId;

/// Open, arbitrarily nested precondition fiber expression (no fixed bit cap).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrecondExpr {
    /// Unconstrained top fiber `⊤`.
    Top,
    /// Carrier sub-domain constraint `sub ⊆ sup`.
    DomainSub { sub: String, sup: String },
    /// Observation horizon closure constraint (`闭蕴`).
    HorizonClosed { window: String, claim: String },
    /// Ordered scale inequality constraint `lhs ≤ rhs` (`量`).
    ScaleLeq { lhs: String, rhs: String },
    /// Surgical write-isolation constraint (`施`).
    SurgicalIso { channel: String, scope: String },
    /// Covering atlas compatibility / gluing constraint (`覆`).
    CoverGlued { atlas: String },
    /// Explicit normative permission guard (`愿`, orthogonal to physical compatibility).
    YuanPermitted { stance: String },
    /// Analogy / metaphor dual-ledger preservation constraint (`DECL-09 立喻曰`).
    AnalogyPreserved {
        bridge_id: String,
        preserved: Vec<String>,
        dropped: Vec<String>,
    },
    /// Conjunction of arbitrarily many constraints.
    And(Vec<PrecondExpr>),
    /// Disjunction of arbitrarily many constraint branches.
    Or(Vec<PrecondExpr>),
    /// Explicit antitone refinement adding `extra` onto `base` (`base ∧ extra`).
    Refines {
        base: Box<PrecondExpr>,
        extra: Box<PrecondExpr>,
    },
}

impl PrecondExpr {
    pub fn top() -> Self {
        Self::Top
    }

    pub fn domain_sub(sub: impl Into<String>, sup: impl Into<String>) -> Self {
        Self::DomainSub {
            sub: sub.into(),
            sup: sup.into(),
        }
    }

    pub fn horizon_closed(window: impl Into<String>, claim: impl Into<String>) -> Self {
        Self::HorizonClosed {
            window: window.into(),
            claim: claim.into(),
        }
    }

    pub fn scale_leq(lhs: impl Into<String>, rhs: impl Into<String>) -> Self {
        Self::ScaleLeq {
            lhs: lhs.into(),
            rhs: rhs.into(),
        }
    }

    pub fn surgical_iso(channel: impl Into<String>, scope: impl Into<String>) -> Self {
        Self::SurgicalIso {
            channel: channel.into(),
            scope: scope.into(),
        }
    }

    pub fn cover_glued(atlas: impl Into<String>) -> Self {
        Self::CoverGlued {
            atlas: atlas.into(),
        }
    }

    pub fn yuan_permitted(stance: impl Into<String>) -> Self {
        Self::YuanPermitted {
            stance: stance.into(),
        }
    }

    pub fn analogy_preserved(
        bridge_id: impl Into<String>,
        preserved: Vec<String>,
        dropped: Vec<String>,
    ) -> Self {
        Self::AnalogyPreserved {
            bridge_id: bridge_id.into(),
            preserved,
            dropped,
        }
    }

    pub fn and(items: Vec<PrecondExpr>) -> Self {
        Self::And(items)
    }

    pub fn or(items: Vec<PrecondExpr>) -> Self {
        Self::Or(items)
    }

    pub fn refines(base: PrecondExpr, extra: PrecondExpr) -> Self {
        Self::Refines {
            base: Box::new(base),
            extra: Box::new(extra),
        }
    }

    /// Check depth and traversal safety of this precondition expression.
    pub fn validate(&self, budget: &mut KernelBudget) -> Result<(), KernelErrorV2> {
        let mut stack: Vec<(&PrecondExpr, u32)> = alloc::vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Self::Top
                | Self::DomainSub { .. }
                | Self::HorizonClosed { .. }
                | Self::ScaleLeq { .. }
                | Self::SurgicalIso { .. }
                | Self::CoverGlued { .. }
                | Self::YuanPermitted { .. } => {}
                Self::AnalogyPreserved {
                    bridge_id,
                    preserved,
                    dropped,
                } => {
                    for p in preserved {
                        if dropped.iter().any(|d| d == p) {
                            return Err(KernelErrorV2::YuOutOfFidelity {
                                bridge: bridge_id.clone(),
                                dim: p.clone(),
                            });
                        }
                    }
                }
                Self::And(items) | Self::Or(items) => {
                    for item in items.iter().rev() {
                        stack.push((item, depth + 1));
                    }
                }
                Self::Refines { base, extra } => {
                    stack.push((extra, depth + 1));
                    stack.push((base, depth + 1));
                }
            }
        }
        Ok(())
    }

    /// Sound constructive entailment check: returns `true` only when `self` logically
    /// strengthens (implies) `parent`, guaranteeing antitone domain shrinking
    /// (`Dom(self) ⊆ Dom(parent)`).
    pub fn strengthens(
        &self,
        parent: &PrecondExpr,
        budget: &mut KernelBudget,
    ) -> Result<bool, KernelErrorV2> {
        strengthens_inner(self, parent, 0, budget)
    }
}

fn strengthens_inner(
    child: &PrecondExpr,
    parent: &PrecondExpr,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;

    // Any fiber strengthens Top.
    if matches!(parent, PrecondExpr::Top) {
        return Ok(true);
    }
    // Reflexivity.
    if child == parent {
        return Ok(true);
    }
    // Dual-ledger analogy monotonicity: preserved shrinks (c_p ⊆ p_p), dropped grows (p_d ⊆ c_d),
    // and c_p ∩ c_d = ∅.
    if let (
        PrecondExpr::AnalogyPreserved {
            preserved: c_p,
            dropped: c_d,
            ..
        },
        PrecondExpr::AnalogyPreserved {
            preserved: p_p,
            dropped: p_d,
            ..
        },
    ) = (child, parent)
    {
        let disjoint = !c_p.iter().any(|d| c_d.iter().any(|x| x == d));
        let preserved_sub = c_p.iter().all(|d| p_p.iter().any(|x| x == d));
        let dropped_sup = p_d.iter().all(|d| c_d.iter().any(|x| x == d));
        return Ok(disjoint && preserved_sub && dropped_sup);
    }
    // Right-conjunction rules: child implies (p_1 ∧ ... ∧ p_k) iff child implies every p_i.
    match parent {
        PrecondExpr::And(p_items) => {
            for p in p_items {
                if !strengthens_inner(child, p, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        PrecondExpr::Refines { base, extra } => {
            return Ok(strengthens_inner(child, base, depth + 1, budget)?
                && strengthens_inner(child, extra, depth + 1, budget)?);
        }
        _ => {}
    }

    // Left-conjunction rules: (c_1 ∧ ... ∧ c_k) implies parent if some c_i implies parent.
    match child {
        PrecondExpr::And(c_items) => {
            for c in c_items {
                if strengthens_inner(c, parent, depth + 1, budget)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        PrecondExpr::Refines { base, extra } => {
            if strengthens_inner(base, parent, depth + 1, budget)? {
                return Ok(true);
            }
            return strengthens_inner(extra, parent, depth + 1, budget);
        }
        PrecondExpr::Or(c_items) => {
            if c_items.is_empty() {
                return Ok(false);
            }
            for c in c_items {
                if !strengthens_inner(c, parent, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        _ => {}
    }

    // Right-disjunction rule: child implies (p_1 ∨ ... ∨ p_k) if child implies some p_i.
    if let PrecondExpr::Or(p_items) = parent {
        for p in p_items {
            if strengthens_inner(child, p, depth + 1, budget)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }

    Ok(false)
}

/// Precondition fiber header attached natively to declarations and goal frames in `daoli-kernel-v2`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecondHeader {
    pub expr: PrecondExpr,
    /// Optional parent declaration refined by this declaration (enforces antitone strengthening).
    pub refines_decl: Option<ConstId>,
}

impl Default for PrecondHeader {
    fn default() -> Self {
        Self::top()
    }
}

impl PrecondHeader {
    pub fn top() -> Self {
        Self {
            expr: PrecondExpr::Top,
            refines_decl: None,
        }
    }

    pub fn with_expr(expr: PrecondExpr) -> Self {
        Self {
            expr,
            refines_decl: None,
        }
    }

    pub fn refining(parent_id: ConstId, expr: PrecondExpr) -> Self {
        Self {
            expr,
            refines_decl: Some(parent_id),
        }
    }

    pub fn validate(&self, budget: &mut KernelBudget) -> Result<(), KernelErrorV2> {
        self.expr.validate(budget)
    }

    /// Exact goal-frame match check defending against `G-ATK` precondition fiber tampering.
    pub fn matches_goal(&self, expected: &PrecondHeader) -> bool {
        self == expected
    }
}

/// Native dual-ledger scientific analogy / metaphor bridge (`DECL-09 立喻曰`).
///
/// Enforces:
/// - `preserved` (`保真账`): dimensions faithfully transferred from `source_carrier` to `target_carrier`
/// - `dropped` (`失真账`): fibers explicitly discarded; extrapolating any returns `E-YU-OUT-OF-FIDELITY`
/// - Any dimension in neither ledger returns `E-YU-UNAUDITED-DIM`
/// - Chained composition (`喻₂ ∘ 喻₁`) intersects `preserved` and unions `dropped`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalogyBridgeHeader {
    pub id: ConstId,
    pub name: String,
    pub source_carrier: String,
    pub target_carrier: String,
    pub preserved: Vec<String>,
    pub dropped: Vec<String>,
}

impl AnalogyBridgeHeader {
    pub fn new(
        id: ConstId,
        name: impl Into<String>,
        source_carrier: impl Into<String>,
        target_carrier: impl Into<String>,
        preserved: Vec<String>,
        dropped: Vec<String>,
    ) -> Self {
        Self {
            id,
            name: name.into(),
            source_carrier: source_carrier.into(),
            target_carrier: target_carrier.into(),
            preserved,
            dropped,
        }
    }

    /// Reject any overlapping dimension between `preserved` and `dropped` (`E-YU-OUT-OF-FIDELITY`).
    pub fn validate(&self) -> Result<(), KernelErrorV2> {
        for p in &self.preserved {
            if self.dropped.iter().any(|d| d == p) {
                return Err(KernelErrorV2::YuOutOfFidelity {
                    bridge: self.name.clone(),
                    dim: p.clone(),
                });
            }
        }
        Ok(())
    }

    /// Check whether `dim` may transfer across this analogy bridge.
    /// Checking `dropped` before `preserved` guarantees fail-closed `E-YU-OUT-OF-FIDELITY`.
    pub fn check_transfer(&self, dim: &str) -> Result<(), KernelErrorV2> {
        if self.dropped.iter().any(|d| d == dim) {
            return Err(KernelErrorV2::YuOutOfFidelity {
                bridge: self.name.clone(),
                dim: String::from(dim),
            });
        }
        if self.preserved.iter().any(|d| d == dim) {
            return Ok(());
        }
        Err(KernelErrorV2::YuUnauditedDim {
            bridge: self.name.clone(),
            dim: String::from(dim),
        })
    }

    /// Monotone chained composition (`next ∘ self`):
    /// `preserved = self.preserved ∩ next.preserved` and `dropped = self.dropped ∪ next.dropped`.
    pub fn compose(
        &self,
        next: &AnalogyBridgeHeader,
        composed_id: ConstId,
        composed_name: impl Into<String>,
    ) -> Result<AnalogyBridgeHeader, KernelErrorV2> {
        self.validate()?;
        next.validate()?;
        if self.target_carrier != next.source_carrier {
            return Err(KernelErrorV2::TypeMismatch {
                detail: alloc::format!(
                    "analogy composition carrier mismatch: '{}' != '{}'",
                    self.target_carrier,
                    next.source_carrier
                ),
            });
        }
        let mut dropped = Vec::new();
        for d in self.dropped.iter().chain(next.dropped.iter()) {
            if !dropped.iter().any(|x| x == d) {
                dropped.push(d.clone());
            }
        }
        let mut preserved = Vec::new();
        for p in &self.preserved {
            if next.preserved.iter().any(|q| q == p)
                && !dropped.iter().any(|d| d == p)
                && !preserved.iter().any(|x| x == p)
            {
                preserved.push(p.clone());
            }
        }
        Ok(AnalogyBridgeHeader {
            id: composed_id,
            name: composed_name.into(),
            source_carrier: self.source_carrier.clone(),
            target_carrier: next.target_carrier.clone(),
            preserved,
            dropped,
        })
    }

    pub fn to_precond_expr(&self) -> PrecondExpr {
        PrecondExpr::AnalogyPreserved {
            bridge_id: self.name.clone(),
            preserved: self.preserved.clone(),
            dropped: self.dropped.clone(),
        }
    }
}

/// Entry on the `I × 临` FocusStack (`05-wen4-first-principles`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusEntry {
    pub name: String,
    pub carrier: String,
    pub rank: usize,
    pub fiber_tag: Option<String>,
}

/// Counterfactual rollback-capable `I × 临` FocusStack supporting unique-top resolution
/// and fail-closed `E-WEN4-ELLIPSIS-AMBIG` on zero or tied top candidates.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FocusStack {
    snapshots: Vec<(Vec<FocusEntry>, Option<String>, usize)>,
    entries: Vec<FocusEntry>,
    anchored_carrier: Option<String>,
    next_rank: usize,
}

impl FocusStack {
    pub fn enter_sandbox(&mut self) {
        self.snapshots.push((
            self.entries.clone(),
            self.anchored_carrier.clone(),
            self.next_rank,
        ));
    }

    pub fn rollback_sandbox(&mut self) -> bool {
        if let Some((entries, anchor, next_rank)) = self.snapshots.pop() {
            self.entries = entries;
            self.anchored_carrier = anchor;
            self.next_rank = next_rank;
            true
        } else {
            false
        }
    }

    pub fn anchor_carrier(&mut self, carrier: impl Into<String>) {
        self.anchored_carrier = Some(carrier.into());
    }

    pub fn clear_anchor(&mut self) {
        self.anchored_carrier = None;
    }

    pub fn push_unique(
        &mut self,
        name: impl Into<String>,
        carrier: impl Into<String>,
        fiber_tag: Option<String>,
    ) {
        let name = name.into();
        let carrier = carrier.into();
        self.entries.retain(|e| e.name != name);
        self.next_rank += 1;
        self.entries.push(FocusEntry {
            name,
            carrier,
            rank: self.next_rank,
            fiber_tag,
        });
    }

    pub fn push_tied_group(
        &mut self,
        items: &[(String, String)],
        fiber_tag: Option<String>,
    ) {
        if items.is_empty() {
            return;
        }
        self.next_rank += 1;
        let rank = self.next_rank;
        for (name, carrier) in items {
            self.entries.retain(|e| &e.name != name);
            self.entries.push(FocusEntry {
                name: name.clone(),
                carrier: carrier.clone(),
                rank,
                fiber_tag: fiber_tag.clone(),
            });
        }
    }

    pub fn entries(&self) -> &[FocusEntry] {
        &self.entries
    }

    pub fn anchored_carrier(&self) -> Option<&str> {
        self.anchored_carrier.as_deref()
    }

    pub fn sandbox_depth(&self) -> usize {
        self.snapshots.len()
    }

    /// Resolve the unique compatible top candidate on `临 FocusStack`.
    /// Zero candidates or tied maximum-rank candidates fail closed with `E-WEN4-ELLIPSIS-AMBIG`.
    pub fn resolve(&self, compatible_carriers: &[&str]) -> Result<&FocusEntry, KernelErrorV2> {
        let mut filtered: Vec<&FocusEntry> = self
            .entries
            .iter()
            .filter(|e| {
                compatible_carriers.is_empty()
                    || compatible_carriers.iter().any(|c| *c == e.carrier)
            })
            .filter(|e| {
                self.anchored_carrier
                    .as_deref()
                    .map_or(true, |a| a == e.carrier)
            })
            .collect();

        let Some(max_rank) = filtered.iter().map(|e| e.rank).max() else {
            return Err(KernelErrorV2::Wen4EllipsisAmbig {
                detail: String::from("zero compatible candidates on 临 FocusStack"),
            });
        };
        filtered.retain(|e| e.rank == max_rank);
        if filtered.len() == 1 {
            Ok(filtered[0])
        } else {
            let names: Vec<&str> = filtered.iter().map(|e| e.name.as_str()).collect();
            Err(KernelErrorV2::Wen4EllipsisAmbig {
                detail: alloc::format!("tied top candidates on 临 FocusStack: {:?}", names),
            })
        }
    }
}
