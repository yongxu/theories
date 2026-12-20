//! Native unbounded open precondition fiber headers (`PrecondExpr` / `PrecondHeader`).
//!
//! Unlike fixed-width bitmasks, `PrecondExpr` is an arbitrarily nestable structural
//! expression tree encoding applicability fibers `Φ_g` (`Dao.Core.Structure.CoveringAndGluing.PrecondFiber`).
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
    /// Conjunction of arbitrarily many constraints.
    And(Vec<PrecondExpr>),
    /// Disjunction of arbitrarily many constraint branches.
    Or(Vec<PrecondExpr>),
    /// Explicit antitone refinement adding `extra` onto `base` (`base ∧ extra`).
    Refines {
        base: Box<PrecondExpr>,
        extra: Box<PrecondExpr>,
    },
    /// First-class `喻` lax functor fidelity-loss dual ledger (`契` preserved vs `▼ 裂蕴` discarded).
    YuDualLedger {
        yu_name: String,
        preserved: Vec<String>,
        discarded: Vec<String>,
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

    pub fn yu_dual_ledger(
        yu_name: impl Into<String>,
        preserved: Vec<String>,
        discarded: Vec<String>,
    ) -> Self {
        Self::YuDualLedger {
            yu_name: yu_name.into(),
            preserved,
            discarded,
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
                | Self::YuanPermitted { .. }
                | Self::YuDualLedger { .. } => {}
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

    // Antitone rule for `YuDualLedger`: same `yu_name`, child retains every preserved invariant
    // and monotonically retains every discarded micro-fiber (`parent.preserved ⊆ child.preserved`,
    // `parent.discarded ⊆ child.discarded`).
    if let (
        PrecondExpr::YuDualLedger {
            yu_name: child_name,
            preserved: child_preserved,
            discarded: child_discarded,
        },
        PrecondExpr::YuDualLedger {
            yu_name: parent_name,
            preserved: parent_preserved,
            discarded: parent_discarded,
        },
    ) = (child, parent)
    {
        return Ok(child_name == parent_name
            && parent_preserved.iter().all(|p| child_preserved.contains(p))
            && parent_discarded.iter().all(|d| child_discarded.contains(d)));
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
