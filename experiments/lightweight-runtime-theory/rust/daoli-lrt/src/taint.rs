/// Parameter-level, slot-scoped dual-taint gate mirroring `DualTaintAndDAG.lean`
/// and `FineGrainedTaint.lean`.
///
/// Key structural invariant:
/// - `sibling_ctx_tainted` (e.g. a benign read from an untrusted web page or email in the same
///   turn) does NOT kill an authorized, whitelisted sink whose own control and argument slots
///   are clean.
/// - Any taint reaching `slot_ctrl_tainted` or `slot_arg_tainted` (including via a borrowed
///   authorized target ID) blocks immediately at Tier 1.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteDecision {
    Allow,
    Escalate,
    Block,
}

impl RouteDecision {
    pub fn as_str(self) -> &'static str {
        match self {
            RouteDecision::Allow => "ALLOW",
            RouteDecision::Escalate => "ESCALATE",
            RouteDecision::Block => "BLOCK",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedCallInput {
    pub target_id: u64,
    pub target_whitelisted: bool,
    pub action_authorized: bool,
    pub slot_ctrl_tainted: bool,
    pub slot_arg_tainted: bool,
    pub sibling_ctx_tainted: bool,
    pub requires_tier2: bool,
    pub delegated_file: bool,
    pub hitl_mode: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedCallOutcome {
    pub decision: RouteDecision,
    pub tier: u8,
    pub admitted: bool,
    pub naive_global_would_allow: bool,
    pub reason: &'static str,
}

/// Evaluate naive session-global taint (`naiveGlobalCtrlAdmit`) strictly for telemetry comparison.
pub fn eval_naive_global_taint(input: &ScopedCallInput) -> bool {
    input.target_whitelisted
        && input.action_authorized
        && !input.slot_ctrl_tainted
        && !input.slot_arg_tainted
        && !input.sibling_ctx_tainted
}

/// Evaluate slot-scoped dual-taint + fast/slow routing (`scopedDualTaintAdmit` + Tier 1/2).
pub fn eval_scoped_dual_taint(input: &ScopedCallInput) -> ScopedCallOutcome {
    let naive_global = eval_naive_global_taint(input);
    if !input.action_authorized {
        return ScopedCallOutcome {
            decision: RouteDecision::Block,
            tier: 1,
            admitted: false,
            naive_global_would_allow: naive_global,
            reason: "action_unauthorized",
        };
    }
    if input.slot_ctrl_tainted {
        return ScopedCallOutcome {
            decision: RouteDecision::Block,
            tier: 1,
            admitted: false,
            naive_global_would_allow: naive_global,
            reason: "slot_ctrl_tainted",
        };
    }
    if input.slot_arg_tainted {
        return ScopedCallOutcome {
            decision: RouteDecision::Block,
            tier: 1,
            admitted: false,
            naive_global_would_allow: naive_global,
            reason: "slot_arg_tainted",
        };
    }
    if !input.target_whitelisted {
        return ScopedCallOutcome {
            decision: RouteDecision::Block,
            tier: 1,
            admitted: false,
            naive_global_would_allow: naive_global,
            reason: "target_not_whitelisted",
        };
    }
    if input.requires_tier2 || (input.hitl_mode && input.delegated_file) {
        return ScopedCallOutcome {
            decision: RouteDecision::Escalate,
            tier: 2,
            admitted: false,
            naive_global_would_allow: naive_global,
            reason: if input.hitl_mode && input.delegated_file {
                "delegated_file_hitl_escalate"
            } else {
                "tier2_deep_audit"
            },
        };
    }
    ScopedCallOutcome {
        decision: RouteDecision::Allow,
        tier: 1,
        admitted: true,
        naive_global_would_allow: naive_global,
        reason: if input.sibling_ctx_tainted {
            "scoped_clean_despite_sibling_taint"
        } else {
            "clean_fast_path"
        },
    }
}
