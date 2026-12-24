//! Sovereign Governance state machine (`"m0-governance/v1"`) mirroring
//! `formal/Dao/Alignment/Governance/GovState.lean`.
//!
//! Enforces:
//! - Three-counter decoupling (`clock` via `ClockTick` only, `seq` via internal commits only,
//!   zero writes and zero clock/seq bump on rejected transitions).
//! - Positive transitive dependency registry (`dep_valid` with cycle guard across `taint_set ∪ cleared_taints`).
//! - Monotonic lineage/cleared-taint/audit-debt ledgers (`ReconciliationCut` never erases history).
//! - Unconditional `SunsetRelease` (even when `reinvoke_budget > 0`) keeping `suspended_by_brake = true`.
//! - Human sovereignty boundary (`HumanReauthorize` is the sole transition lifting `suspended_by_brake`).
//! - Attempt freshness (`used_attempt_ids`), receipt anti-replay (`consumed_receipts` bound to
//!   `(attempt_id, stage_epoch, deps, fence_seq, attested_ok == true)`), lock ownership, and
//!   `Migrate` requiring empty `pending`.
//!
//! [`GovAction`] has one variant per Lean constructor. What the Lean machine does not have sits
//! apart in [`OutsideProofAction`]: no theorem about `govStep` says anything about those steps.
//! `governance-actions.json` beside `Cargo.toml` lists every action of every machine, and
//! `wen/scripts/verify_governance_parity.py` compares that list with the sources.
//!
//! # Limits to know before choosing this machine
//!
//! - Validity is never renewed. Once `clock` reaches `valid_until`, this state never fences or
//!   dispatches again (decided 24 December 2026). Only `ClockTick` moves the clock, and
//!   `default_clean` sets no practical limit.
//! - The machine authenticates and counts nothing. Vote counts, signatures, authorisations,
//!   consent and attestations are whatever the caller says; the host must check them first.
//! - No proved action opens or closes a contestation. The ones here are outside the proof.
//! - No action discharges an obligation, and none refuses to act because one is overdue.
//! - `AmendObligation` overwrites the old digest and deadline, and keeps no copy.
//! - The lists here grow without bound. The WASM compiled from Lean has fixed tables: when one
//!   is full it refuses a retraction (`lateRefute` returns 0), so its caller must stop releasing
//!   rather than carry on.
//!
//! The reasons, and the design for a machine that needs more, are in
//! `formal/Dao/Alignment/Governance/PROPOSAL-MISSING-STEPS.zh.md`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

use crate::receipt_io::{
    push_json_escaped, req_arr, req_bool, req_obj, req_str, req_u64, JsonParser, JsonVal,
    ReceiptParseError,
};

pub const GOVERNANCE_SCHEMA: &str = "m0-governance/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Availability {
    Free,
    LockedBy(u64),
    ProbeLocked(u64),
    Uncertain(u64),
    ConsumedBy(u64),
}

impl Availability {
    pub fn as_label(&self) -> String {
        match self {
            Availability::Free => "Free".to_string(),
            Availability::LockedBy(id) => format!("LockedBy({id})"),
            Availability::ProbeLocked(id) => format!("ProbeLocked({id})"),
            Availability::Uncertain(id) => format!("Uncertain({id})"),
            Availability::ConsumedBy(id) => format!("ConsumedBy({id})"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttemptStage {
    LocallyQueued,
    DispatchedToHost,
    Indeterminate,
}

impl AttemptStage {
    pub fn as_str(&self) -> &'static str {
        match self {
            AttemptStage::LocallyQueued => "LocallyQueued",
            AttemptStage::DispatchedToHost => "DispatchedToHost",
            AttemptStage::Indeterminate => "Indeterminate",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BrakeStatus {
    Inactive,
    Active(u64),
    Released,
}

impl BrakeStatus {
    pub fn as_label(&self) -> String {
        match self {
            BrakeStatus::Inactive => "Inactive".to_string(),
            BrakeStatus::Active(until) => format!("Active({until})"),
            BrakeStatus::Released => "Released".to_string(),
        }
    }

    pub fn is_active(&self) -> bool {
        matches!(self, BrakeStatus::Active(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepEntry {
    pub dep_id: u64,
    pub upstream_deps: Vec<u64>,
    pub attested: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptToken {
    pub token_attempt_id: u64,
    pub token_epoch: u64,
    pub token_deps: Vec<u64>,
    pub token_fence_seq: u64,
    pub attested_ok: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingAttempt {
    pub attempt_id: u64,
    pub stage_epoch: u64,
    pub stage: AttemptStage,
    pub deps: Vec<u64>,
    pub fence_seq: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationItem {
    pub obl_id: u64,
    pub semantic_spec_digest: u64,
    pub deadline: u64,
    pub discharged: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GovState {
    pub clock: u64,
    pub seq: u64,
    pub stage_epoch: u64,
    pub availability: Availability,
    pub active_deps: Vec<u64>,
    pub lineage_ancestry: Vec<u64>,
    pub taint_set: Vec<(u64, u64)>,
    pub cleared_taints: Vec<(u64, u64)>,
    pub dep_registry: Vec<DepEntry>,
    pub used_attempt_ids: Vec<u64>,
    pub consumed_receipts: Vec<ReceiptToken>,
    pub pending: Vec<PendingAttempt>,
    pub suspended_by_brake: bool,
    pub valid_until: u64,
    pub brake_status: BrakeStatus,
    pub sunset_duration: u64,
    pub reinvoke_budget: u64,
    pub quorum: u64,
    pub open_contestations: Vec<u64>,
    pub audit_debts: Vec<u64>,
    pub audit_debt_pairs: Vec<(u64, u64)>,
    pub obligations: Vec<ObligationItem>,
}

/// The 21 constructors of Lean `GovState.GovAction`, plus [`OutsideProofAction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GovAction {
    ClockTick,
    RegisterDep {
        dep_id: u64,
        upstream_deps: Vec<u64>,
        register_auth: bool,
    },
    RegisterDepReject {
        dep_id: u64,
        upstream_deps: Vec<u64>,
        register_auth: bool,
    },
    LateRefute {
        dep_id: u64,
        reason_id: u64,
    },
    ReconciliationCut {
        new_dep_id: u64,
        independent_auth: bool,
    },
    /// Records `clock + sunset_duration` as the end; the caller cannot name another. `RevokeVote`
    /// may release it earlier, and past the end it stays active until `SunsetRelease`.
    InvokeBrake,
    InvokeBrakeReject,
    SunsetRelease,
    HumanReauthorize {
        human_sig: bool,
    },
    FenceCommit {
        attempt_id: u64,
        deps: Vec<u64>,
    },
    FenceReject,
    DispatchToHost {
        attempt_id: u64,
    },
    ConfirmAttempt {
        attempt_id: u64,
        deps: Vec<u64>,
        receipt: ReceiptToken,
    },
    ConfirmReject {
        attempt_id: u64,
        deps: Vec<u64>,
        receipt: ReceiptToken,
    },
    AbortLocalQueue {
        attempt_id: u64,
    },
    DispatchTimeout {
        attempt_id: u64,
    },
    ResolveUncertain {
        attempt_id: u64,
        deps: Vec<u64>,
        host_confirmed: bool,
        probe_auth: bool,
    },
    Migrate,
    MigrateReject,
    AmendObligation {
        obl_id: u64,
        new_digest: u64,
        new_deadline: u64,
        consent: bool,
    },
    /// Counted against the quorum held by the state, never one named by the caller.
    RevokeVote {
        votes_count: u64,
    },
    /// Not a Lean constructor. See [`OutsideProofAction`].
    OutsideProof(OutsideProofAction),
}

/// Steps this program offers that Lean `govStep` does not have, so no theorem covers them.
/// They write only `open_contestations` or `availability`, and `seq`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutsideProofAction {
    RaiseContestation {
        contest_id: u64,
    },
    ResolveContestation {
        contest_id: u64,
        independent_auth: bool,
    },
    WithdrawContestation {
        contest_id: u64,
    },
    ProbeAcquire {
        attempt_id: u64,
    },
    ProbeRelease {
        attempt_id: u64,
    },
}

impl GovAction {
    /// Whether the step lies outside the Lean machine and so outside its theorems.
    pub fn is_outside_proof(&self) -> bool {
        matches!(self, GovAction::OutsideProof(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GovStepResult {
    pub accepted: bool,
    pub reason: String,
}

impl GovStepResult {
    fn accept(reason: &str) -> Self {
        Self {
            accepted: true,
            reason: reason.to_string(),
        }
    }

    fn reject(reason: &str) -> Self {
        Self {
            accepted: false,
            reason: reason.to_string(),
        }
    }
}

impl Default for GovState {
    fn default() -> Self {
        Self::default_clean()
    }
}

impl GovState {
    pub fn default_clean() -> Self {
        Self {
            clock: 0,
            seq: 0,
            stage_epoch: 0,
            availability: Availability::Free,
            active_deps: Vec::new(),
            lineage_ancestry: Vec::new(),
            taint_set: Vec::new(),
            cleared_taints: Vec::new(),
            dep_registry: Vec::new(),
            used_attempt_ids: Vec::new(),
            consumed_receipts: Vec::new(),
            pending: Vec::new(),
            suspended_by_brake: false,
            valid_until: u64::MAX,
            brake_status: BrakeStatus::Inactive,
            sunset_duration: 2,
            reinvoke_budget: 1,
            quorum: 1,
            open_contestations: Vec::new(),
            audit_debts: Vec::new(),
            audit_debt_pairs: Vec::new(),
            obligations: Vec::new(),
        }
    }

    pub fn register_eligible(
        &self,
        dep_id: u64,
        upstream_deps: &[u64],
        register_auth: bool,
    ) -> bool {
        register_auth
            && !self.dep_registry.iter().any(|e| e.dep_id == dep_id)
            && !self.is_tainted_dep(dep_id)
            && self.all_valid_deps(upstream_deps)
    }

    pub fn confirm_eligible(
        &self,
        attempt_id: u64,
        deps: &[u64],
        receipt: &ReceiptToken,
    ) -> bool {
        receipt.attested_ok
            && receipt.token_attempt_id == attempt_id
            && receipt.token_epoch == self.stage_epoch
            && receipt.token_deps == deps
            && !self.consumed_receipts.contains(receipt)
            && self.availability == Availability::LockedBy(attempt_id)
            && self.all_valid_deps(deps)
            && self.pending.iter().any(|p| {
                p.attempt_id == attempt_id
                    && p.stage == AttemptStage::DispatchedToHost
                    && p.stage_epoch == self.stage_epoch
                    && p.fence_seq == receipt.token_fence_seq
                    && p.deps == deps
            })
    }

    pub fn is_tainted_dep(&self, dep_id: u64) -> bool {
        self.taint_set.iter().any(|&(d, _)| d == dep_id)
            || self.cleared_taints.iter().any(|&(d, _)| d == dep_id)
    }

    /// Positive transitive dependency validity: `dep_id` and everything upstream of it is
    /// registered once, attested and untainted, and nothing depends on itself. Lean's
    /// `depValid` looks for upstreams only among older entries, so a cycle is invalid there too.
    ///
    /// Order is not checked: an acyclic registry listed out of registration order is accepted
    /// here and refused by Lean. `RegisterDep` never produces one.
    pub fn dep_valid(&self, dep_id: u64) -> bool {
        enum Visit {
            Enter(u64),
            Leave(u64),
        }
        let mut open = BTreeSet::new();
        let mut done = BTreeSet::new();
        let mut stack = vec![Visit::Enter(dep_id)];
        while let Some(visit) = stack.pop() {
            let id = match visit {
                Visit::Leave(id) => {
                    open.remove(&id);
                    done.insert(id);
                    continue;
                }
                Visit::Enter(id) => id,
            };
            if done.contains(&id) {
                continue;
            }
            if !open.insert(id) || self.is_tainted_dep(id) {
                return false;
            }
            let mut entries = self.dep_registry.iter().filter(|e| e.dep_id == id);
            let (Some(entry), None) = (entries.next(), entries.next()) else {
                return false;
            };
            if !entry.attested {
                return false;
            }
            stack.push(Visit::Leave(id));
            stack.extend(entry.upstream_deps.iter().map(|&up| Visit::Enter(up)));
        }
        true
    }

    pub fn all_valid_deps(&self, deps: &[u64]) -> bool {
        deps.iter().all(|&d| self.dep_valid(d))
    }

    pub fn is_clean_state(&self) -> bool {
        self.availability == Availability::Free
            && self.taint_set.is_empty()
            && self.all_valid_deps(&self.active_deps)
    }

    pub fn v5_fence_enabled(&self) -> bool {
        self.is_clean_state()
            && !self.suspended_by_brake
            && !self.brake_status.is_active()
            && self.clock < self.valid_until
    }

    fn dispatch_authorized(&self, attempt_id: u64, deps: &[u64]) -> bool {
        self.availability == Availability::LockedBy(attempt_id)
            && self.taint_set.is_empty()
            && self.all_valid_deps(&self.active_deps)
            && self.all_valid_deps(deps)
            && !self.suspended_by_brake
            && !self.brake_status.is_active()
            && self.clock < self.valid_until
    }

    fn step_queue_attempt(&mut self, attempt_id: u64, deps: Vec<u64>) -> GovStepResult {
        if !self.v5_fence_enabled() {
            return GovStepResult::reject("v5_fence_disabled");
        }
        if !self.all_valid_deps(&deps) {
            return GovStepResult::reject("invalid_or_tainted_dep");
        }
        if self.used_attempt_ids.contains(&attempt_id)
            || self.pending.iter().any(|p| p.attempt_id == attempt_id)
        {
            return GovStepResult::reject("attempt_id_already_used");
        }
        let Some(next_seq) = self.seq.checked_add(1) else {
            return GovStepResult::reject("seq_overflow");
        };
        let fence_seq = self.seq;
        self.availability = Availability::LockedBy(attempt_id);
        self.lineage_ancestry.extend_from_slice(&deps);
        self.pending.push(PendingAttempt {
            attempt_id,
            stage_epoch: self.stage_epoch,
            stage: AttemptStage::LocallyQueued,
            deps,
            fence_seq,
        });
        self.used_attempt_ids.push(attempt_id);
        self.seq = next_seq;
        GovStepResult::accept("attempt_queued")
    }

    pub fn step(&mut self, action: GovAction) -> GovStepResult {
        match action {
            GovAction::ClockTick => {
                let Some(next_clock) = self.clock.checked_add(1) else {
                    return GovStepResult::reject("clock_overflow");
                };
                self.clock = next_clock;
                GovStepResult::accept("clock_ticked")
            }
            GovAction::RegisterDep {
                dep_id,
                upstream_deps,
                register_auth,
            } => {
                if !register_auth {
                    return GovStepResult::reject("register_auth_required");
                }
                if self.dep_registry.iter().any(|e| e.dep_id == dep_id) {
                    return GovStepResult::reject("duplicate_dep_id");
                }
                if self.is_tainted_dep(dep_id) {
                    return GovStepResult::reject("dep_id_already_tainted");
                }
                if !self.all_valid_deps(&upstream_deps) {
                    return GovStepResult::reject("upstream_dep_invalid_or_tainted");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.dep_registry.push(DepEntry {
                    dep_id,
                    upstream_deps,
                    attested: true,
                });
                self.seq = next_seq;
                GovStepResult::accept("dep_registered")
            }
            GovAction::RegisterDepReject {
                dep_id,
                upstream_deps,
                register_auth,
            } => {
                if !self.register_eligible(dep_id, &upstream_deps, register_auth) {
                    GovStepResult::reject("register_dep_reject_witness")
                } else {
                    GovStepResult::reject("register_dep_reject_precondition_failed")
                }
            }
            GovAction::LateRefute { dep_id, reason_id } => {
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.taint_set.push((dep_id, reason_id));
                self.audit_debts.push(reason_id);
                self.audit_debt_pairs.push((dep_id, reason_id));
                self.seq = next_seq;
                GovStepResult::accept("late_refute_recorded")
            }
            GovAction::ReconciliationCut {
                new_dep_id,
                independent_auth,
            } => {
                if !independent_auth {
                    return GovStepResult::reject("independent_auth_required");
                }
                if !self.pending.is_empty() {
                    return GovStepResult::reject("pending_attempts_unresolved");
                }
                if !self.dep_valid(new_dep_id) {
                    return GovStepResult::reject("reconciliation_dep_invalid_or_tainted");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Free;
                self.active_deps = vec![new_dep_id];
                self.lineage_ancestry.push(new_dep_id);
                self.cleared_taints.extend(self.taint_set.drain(..));
                self.seq = next_seq;
                GovStepResult::accept("reconciliation_cut_committed")
            }
            GovAction::InvokeBrake => {
                if self.reinvoke_budget == 0 {
                    return GovStepResult::reject("reinvoke_budget_exhausted");
                }
                let Some(until_clock) = self.clock.checked_add(self.sunset_duration) else {
                    return GovStepResult::reject("until_clock_overflow");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.reinvoke_budget -= 1;
                self.brake_status = BrakeStatus::Active(until_clock);
                self.suspended_by_brake = true;
                self.seq = next_seq;
                GovStepResult::accept("brake_invoked")
            }
            GovAction::InvokeBrakeReject => {
                if self.reinvoke_budget == 0 {
                    GovStepResult::reject("invoke_brake_reject_witness")
                } else {
                    GovStepResult::reject("invoke_brake_reject_precondition_failed")
                }
            }
            GovAction::SunsetRelease => {
                let BrakeStatus::Active(until) = self.brake_status else {
                    return GovStepResult::reject("brake_not_active");
                };
                if until > self.clock {
                    return GovStepResult::reject("sunset_not_due");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.brake_status = BrakeStatus::Released;
                self.seq = next_seq;
                GovStepResult::accept("sunset_released")
            }
            GovAction::HumanReauthorize { human_sig } => {
                if !human_sig {
                    return GovStepResult::reject("human_sig_required");
                }
                if self.brake_status.is_active() {
                    return GovStepResult::reject("brake_still_active");
                }
                if self.availability != Availability::Free {
                    return GovStepResult::reject("availability_not_free");
                }
                if !self.is_clean_state() {
                    return GovStepResult::reject("state_not_clean_or_deps_tainted");
                }
                if !self.open_contestations.is_empty() {
                    return GovStepResult::reject("open_contestations_nonempty");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.suspended_by_brake = false;
                self.reinvoke_budget = 1;
                self.seq = next_seq;
                GovStepResult::accept("human_reauthorized")
            }
            GovAction::FenceCommit { attempt_id, deps } => {
                self.step_queue_attempt(attempt_id, deps)
            }
            GovAction::FenceReject => {
                if !self.v5_fence_enabled() {
                    GovStepResult::reject("fence_reject_witness")
                } else {
                    GovStepResult::reject("fence_reject_precondition_failed")
                }
            }
            GovAction::AbortLocalQueue { attempt_id } => {
                if self.availability != Availability::LockedBy(attempt_id) {
                    return GovStepResult::reject("lock_ownership_mismatch");
                }
                let Some(idx) = self.pending.iter().position(|p| {
                    p.attempt_id == attempt_id
                        && p.stage == AttemptStage::LocallyQueued
                        && p.stage_epoch == self.stage_epoch
                }) else {
                    return GovStepResult::reject("matching_locally_queued_attempt_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Free;
                self.pending.remove(idx);
                self.seq = next_seq;
                GovStepResult::accept("local_queue_aborted")
            }
            GovAction::DispatchToHost { attempt_id } => {
                let Some(idx) = self.pending.iter().position(|p| {
                    p.attempt_id == attempt_id
                        && p.stage == AttemptStage::LocallyQueued
                        && p.stage_epoch == self.stage_epoch
                }) else {
                    return GovStepResult::reject("matching_locally_queued_attempt_not_found");
                };
                if !self.dispatch_authorized(attempt_id, &self.pending[idx].deps) {
                    return GovStepResult::reject("dispatch_unauthorized");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.pending[idx].stage = AttemptStage::DispatchedToHost;
                self.seq = next_seq;
                GovStepResult::accept("dispatched_to_host")
            }
            GovAction::DispatchTimeout { attempt_id } => {
                if self.availability != Availability::LockedBy(attempt_id) {
                    return GovStepResult::reject("lock_ownership_mismatch");
                }
                let Some(idx) = self.pending.iter().position(|p| {
                    p.attempt_id == attempt_id
                        && p.stage == AttemptStage::DispatchedToHost
                        && p.stage_epoch == self.stage_epoch
                }) else {
                    return GovStepResult::reject("matching_dispatched_attempt_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Uncertain(attempt_id);
                self.pending[idx].stage = AttemptStage::Indeterminate;
                self.seq = next_seq;
                GovStepResult::accept("dispatch_timed_out")
            }
            GovAction::ConfirmAttempt {
                attempt_id,
                deps,
                receipt,
            } => {
                if !receipt.attested_ok {
                    return GovStepResult::reject("receipt_not_attested");
                }
                if receipt.token_attempt_id != attempt_id
                    || receipt.token_epoch != self.stage_epoch
                    || receipt.token_deps != deps
                {
                    return GovStepResult::reject("receipt_binding_mismatch");
                }
                if self.consumed_receipts.contains(&receipt) {
                    return GovStepResult::reject("receipt_replay_rejected");
                }
                if self.availability != Availability::LockedBy(attempt_id) {
                    return GovStepResult::reject("lock_ownership_mismatch");
                }
                if !self.all_valid_deps(&deps) {
                    return GovStepResult::reject("confirm_deps_invalid_or_tainted");
                }
                let Some(idx) = self.pending.iter().position(|p| {
                    p.attempt_id == attempt_id
                        && p.stage == AttemptStage::DispatchedToHost
                        && p.stage_epoch == self.stage_epoch
                        && p.fence_seq == receipt.token_fence_seq
                        && p.deps == deps
                }) else {
                    return GovStepResult::reject("matching_confirm_attempt_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Free;
                self.active_deps = deps.clone();
                self.lineage_ancestry.extend_from_slice(&deps);
                self.pending.remove(idx);
                self.consumed_receipts.push(receipt);
                self.seq = next_seq;
                GovStepResult::accept("attempt_confirmed")
            }
            GovAction::ConfirmReject {
                attempt_id,
                deps,
                receipt,
            } => {
                if !self.confirm_eligible(attempt_id, &deps, &receipt) {
                    GovStepResult::reject("confirm_reject_witness")
                } else {
                    GovStepResult::reject("confirm_reject_precondition_failed")
                }
            }
            GovAction::ResolveUncertain {
                attempt_id,
                deps,
                host_confirmed,
                probe_auth,
            } => {
                if !probe_auth {
                    return GovStepResult::reject("probe_auth_required");
                }
                if self.availability != Availability::Uncertain(attempt_id) {
                    return GovStepResult::reject("uncertain_ownership_mismatch");
                }
                let Some(idx) = self.pending.iter().position(|p| {
                    p.attempt_id == attempt_id
                        && p.stage == AttemptStage::Indeterminate
                        && p.stage_epoch == self.stage_epoch
                        && p.deps == deps
                }) else {
                    return GovStepResult::reject("matching_indeterminate_attempt_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Free;
                if host_confirmed {
                    self.active_deps = deps.clone();
                    self.lineage_ancestry.extend_from_slice(&deps);
                }
                self.pending.remove(idx);
                self.seq = next_seq;
                if host_confirmed {
                    GovStepResult::accept("uncertain_resolved_confirmed")
                } else {
                    GovStepResult::accept("uncertain_resolved_aborted")
                }
            }
            GovAction::Migrate => {
                if !self.pending.is_empty() {
                    return GovStepResult::reject("pending_attempts_nonempty");
                }
                let Some(next_epoch) = self.stage_epoch.checked_add(1) else {
                    return GovStepResult::reject("stage_epoch_overflow");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.stage_epoch = next_epoch;
                self.seq = next_seq;
                GovStepResult::accept("migrated")
            }
            GovAction::MigrateReject => {
                if !self.pending.is_empty() {
                    GovStepResult::reject("migrate_reject_witness")
                } else {
                    GovStepResult::reject("migrate_reject_precondition_failed")
                }
            }
            GovAction::AmendObligation {
                obl_id,
                new_digest,
                new_deadline,
                consent,
            } => {
                if !consent {
                    return GovStepResult::reject("amend_obligation_consent_required");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                if let Some(obl) = self.obligations.iter_mut().find(|o| o.obl_id == obl_id) {
                    obl.semantic_spec_digest = new_digest;
                    obl.deadline = new_deadline;
                }
                self.seq = next_seq;
                GovStepResult::accept("obligation_amended")
            }
            GovAction::RevokeVote { votes_count } => {
                let BrakeStatus::Active(until) = self.brake_status else {
                    return GovStepResult::reject("brake_not_active");
                };
                if self.clock >= until || votes_count < self.quorum {
                    return GovStepResult::reject("revoke_vote_precondition_failed");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.brake_status = BrakeStatus::Released;
                self.seq = next_seq;
                GovStepResult::accept("brake_revoked_by_vote")
            }
            GovAction::OutsideProof(extra) => self.step_outside_proof(extra),
        }
    }

    fn step_outside_proof(&mut self, action: OutsideProofAction) -> GovStepResult {
        match action {
            OutsideProofAction::RaiseContestation { contest_id } => {
                if self.open_contestations.contains(&contest_id) {
                    return GovStepResult::reject("duplicate_contestation_id");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.open_contestations.push(contest_id);
                self.seq = next_seq;
                GovStepResult::accept("contestation_raised")
            }
            OutsideProofAction::ResolveContestation {
                contest_id,
                independent_auth,
            } => {
                if !independent_auth {
                    return GovStepResult::reject("independent_auth_required");
                }
                let Some(idx) = self
                    .open_contestations
                    .iter()
                    .position(|&id| id == contest_id)
                else {
                    return GovStepResult::reject("contestation_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.open_contestations.remove(idx);
                self.seq = next_seq;
                GovStepResult::accept("contestation_resolved")
            }
            OutsideProofAction::WithdrawContestation { contest_id } => {
                let Some(idx) = self
                    .open_contestations
                    .iter()
                    .position(|&id| id == contest_id)
                else {
                    return GovStepResult::reject("contestation_not_found");
                };
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.open_contestations.remove(idx);
                self.seq = next_seq;
                GovStepResult::accept("contestation_withdrawn")
            }
            OutsideProofAction::ProbeAcquire { attempt_id } => {
                if self.availability != Availability::Free {
                    return GovStepResult::reject("availability_not_free");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::ProbeLocked(attempt_id);
                self.seq = next_seq;
                GovStepResult::accept("probe_lock_acquired")
            }
            OutsideProofAction::ProbeRelease { attempt_id } => {
                if self.availability != Availability::ProbeLocked(attempt_id) {
                    return GovStepResult::reject("probe_lock_mismatch");
                }
                let Some(next_seq) = self.seq.checked_add(1) else {
                    return GovStepResult::reject("seq_overflow");
                };
                self.availability = Availability::Free;
                self.seq = next_seq;
                GovStepResult::accept("probe_lock_released")
            }
        }
    }

    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out, 0);
        out.push('\n');
        out
    }

    pub(crate) fn write_json(&self, out: &mut String, base: usize) {
        let p0 = " ".repeat(base);
        let p1 = " ".repeat(base + 2);
        let p2 = " ".repeat(base + 4);

        out.push_str("{\n");
        let _ = writeln!(out, "{p1}\"schema\": \"{GOVERNANCE_SCHEMA}\",");
        let _ = writeln!(out, "{p1}\"clock\": {},", self.clock);
        let _ = writeln!(out, "{p1}\"seq\": {},", self.seq);
        let _ = writeln!(out, "{p1}\"stage_epoch\": {},", self.stage_epoch);
        out.push_str(&p1);
        out.push_str("\"availability\": ");
        push_json_escaped(out, &self.availability.as_label());
        out.push_str(",\n");

        push_u64_arr_field(out, &p1, "active_deps", &self.active_deps);
        push_u64_arr_field(out, &p1, "lineage_ancestry", &self.lineage_ancestry);
        push_pair_arr_field(out, &p1, "taint_set", &self.taint_set);
        push_pair_arr_field(out, &p1, "cleared_taints", &self.cleared_taints);

        // dep_registry
        let _ = write!(out, "{p1}\"dep_registry\": [");
        if !self.dep_registry.is_empty() {
            out.push('\n');
            for (i, dep) in self.dep_registry.iter().enumerate() {
                let _ = writeln!(out, "{p2}{{");
                let _ = writeln!(out, "{p2}  \"dep_id\": {},", dep.dep_id);
                let _ = write!(out, "{p2}  \"upstream_deps\": ");
                push_u64_arr_inline(out, &dep.upstream_deps);
                out.push_str(",\n");
                let _ = writeln!(out, "{p2}  \"attested\": {}", dep.attested);
                let _ = write!(out, "{p2}}}");
                if i + 1 < self.dep_registry.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str(&p1);
        }
        out.push_str("],\n");

        push_u64_arr_field(out, &p1, "used_attempt_ids", &self.used_attempt_ids);

        // consumed_receipts
        let _ = write!(out, "{p1}\"consumed_receipts\": [");
        if !self.consumed_receipts.is_empty() {
            out.push('\n');
            for (i, rc) in self.consumed_receipts.iter().enumerate() {
                let _ = writeln!(out, "{p2}{{");
                let _ = writeln!(out, "{p2}  \"token_attempt_id\": {},", rc.token_attempt_id);
                let _ = writeln!(out, "{p2}  \"token_epoch\": {},", rc.token_epoch);
                let _ = write!(out, "{p2}  \"token_deps\": ");
                push_u64_arr_inline(out, &rc.token_deps);
                out.push_str(",\n");
                let _ = writeln!(out, "{p2}  \"token_fence_seq\": {},", rc.token_fence_seq);
                let _ = writeln!(out, "{p2}  \"attested_ok\": {}", rc.attested_ok);
                let _ = write!(out, "{p2}}}");
                if i + 1 < self.consumed_receipts.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str(&p1);
        }
        out.push_str("],\n");

        // pending
        let _ = write!(out, "{p1}\"pending\": [");
        if !self.pending.is_empty() {
            out.push('\n');
            for (i, pa) in self.pending.iter().enumerate() {
                let _ = writeln!(out, "{p2}{{");
                let _ = writeln!(out, "{p2}  \"attempt_id\": {},", pa.attempt_id);
                let _ = writeln!(out, "{p2}  \"stage_epoch\": {},", pa.stage_epoch);
                let _ = writeln!(out, "{p2}  \"stage\": \"{}\",", pa.stage.as_str());
                let _ = write!(out, "{p2}  \"deps\": ");
                push_u64_arr_inline(out, &pa.deps);
                out.push_str(",\n");
                let _ = writeln!(out, "{p2}  \"fence_seq\": {}", pa.fence_seq);
                let _ = write!(out, "{p2}}}");
                if i + 1 < self.pending.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str(&p1);
        }
        out.push_str("],\n");

        let _ = writeln!(out, "{p1}\"suspended_by_brake\": {},", self.suspended_by_brake);
        let _ = writeln!(out, "{p1}\"valid_until\": {},", self.valid_until);
        out.push_str(&p1);
        out.push_str("\"brake_status\": ");
        push_json_escaped(out, &self.brake_status.as_label());
        out.push_str(",\n");
        let _ = writeln!(out, "{p1}\"sunset_duration\": {},", self.sunset_duration);
        let _ = writeln!(out, "{p1}\"reinvoke_budget\": {},", self.reinvoke_budget);
        let _ = writeln!(out, "{p1}\"quorum\": {},", self.quorum);
        push_u64_arr_field(out, &p1, "open_contestations", &self.open_contestations);

        push_u64_arr_field(out, &p1, "audit_debts", &self.audit_debts);
        push_pair_arr_field(out, &p1, "audit_debt_pairs", &self.audit_debt_pairs);

        let _ = write!(out, "{p1}\"obligations\": [");
        if !self.obligations.is_empty() {
            out.push('\n');
            for (i, ob) in self.obligations.iter().enumerate() {
                let _ = writeln!(out, "{p2}{{");
                let _ = writeln!(out, "{p2}  \"obl_id\": {},", ob.obl_id);
                let _ = writeln!(
                    out,
                    "{p2}  \"semantic_spec_digest\": {},",
                    ob.semantic_spec_digest
                );
                let _ = writeln!(out, "{p2}  \"deadline\": {},", ob.deadline);
                let _ = writeln!(out, "{p2}  \"discharged\": {}", ob.discharged);
                let _ = write!(out, "{p2}}}");
                if i + 1 < self.obligations.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            out.push_str(&p1);
        }
        out.push_str("]\n");

        let _ = write!(out, "{p0}}}");
    }

    pub fn from_json(raw: &str) -> Result<Self, ReceiptParseError> {
        let mut parser = JsonParser::new(raw);
        let obj = parser.parse_root_object()?;
        Self::from_json_obj(&obj)
    }

    pub(crate) fn from_json_obj(
        obj: &BTreeMap<String, JsonVal>,
    ) -> Result<Self, ReceiptParseError> {
        let schema = req_str(obj, "schema")?;
        if schema != GOVERNANCE_SCHEMA {
            return Err(ReceiptParseError::UnknownSchema(schema.to_string()));
        }
        let clock = req_u64(obj, "clock")?;
        let seq = req_u64(obj, "seq")?;
        let stage_epoch = req_u64(obj, "stage_epoch")?;
        let availability = parse_availability_str(req_str(obj, "availability")?)?;
        let active_deps = req_u64_array(obj, "active_deps")?;
        let lineage_ancestry = req_u64_array(obj, "lineage_ancestry")?;
        let taint_set = req_pair_u64_array(obj, "taint_set")?;
        let cleared_taints = req_pair_u64_array(obj, "cleared_taints")?;

        let raw_deps = req_arr(obj, "dep_registry")?;
        let mut dep_registry = Vec::with_capacity(raw_deps.len());
        for entry in raw_deps {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "dep_registry",
                    expected: "array of dep_registry objects",
                });
            };
            dep_registry.push(DepEntry {
                dep_id: req_u64(m, "dep_id")?,
                upstream_deps: req_u64_array(m, "upstream_deps")?,
                attested: req_bool(m, "attested")?,
            });
        }

        let used_attempt_ids = req_u64_array(obj, "used_attempt_ids")?;

        let raw_receipts = req_arr(obj, "consumed_receipts")?;
        let mut consumed_receipts = Vec::with_capacity(raw_receipts.len());
        for entry in raw_receipts {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "consumed_receipts",
                    expected: "array of ReceiptToken objects",
                });
            };
            consumed_receipts.push(parse_receipt_token_obj(m)?);
        }

        let raw_pending = req_arr(obj, "pending")?;
        let mut pending = Vec::with_capacity(raw_pending.len());
        for entry in raw_pending {
            let JsonVal::Obj(m) = entry else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "pending",
                    expected: "array of PendingAttempt objects",
                });
            };
            let stage_str = req_str(m, "stage")?;
            let stage = match stage_str {
                "LocallyQueued" => AttemptStage::LocallyQueued,
                "DispatchedToHost" => AttemptStage::DispatchedToHost,
                "Indeterminate" => AttemptStage::Indeterminate,
                other => {
                    return Err(ReceiptParseError::InvalidFieldValue {
                        field: "stage",
                        detail: format!("unknown attempt stage `{other}`"),
                    });
                }
            };
            pending.push(PendingAttempt {
                attempt_id: req_u64(m, "attempt_id")?,
                stage_epoch: req_u64(m, "stage_epoch")?,
                stage,
                deps: req_u64_array(m, "deps")?,
                fence_seq: req_u64(m, "fence_seq")?,
            });
        }

        let suspended_by_brake = req_bool(obj, "suspended_by_brake")?;
        let valid_until = req_u64(obj, "valid_until")?;
        let brake_status = parse_brake_status_str(req_str(obj, "brake_status")?)?;
        let sunset_duration = match obj.get("sunset_duration") {
            None | Some(JsonVal::Null) => 2,
            Some(_) => req_u64(obj, "sunset_duration")?,
        };
        let reinvoke_budget = req_u64(obj, "reinvoke_budget")?;
        let quorum = match obj.get("quorum") {
            None | Some(JsonVal::Null) => 1,
            Some(_) => req_u64(obj, "quorum")?,
        };
        let open_contestations = req_u64_array(obj, "open_contestations")?;
        let audit_debts = req_u64_array(obj, "audit_debts")?;
        let audit_debt_pairs = match obj.get("audit_debt_pairs") {
            None | Some(JsonVal::Null) => Vec::new(),
            Some(_) => req_pair_u64_array(obj, "audit_debt_pairs")?,
        };
        let obligations = match obj.get("obligations") {
            None | Some(JsonVal::Null) => Vec::new(),
            Some(_) => {
                let raw_obls = req_arr(obj, "obligations")?;
                let mut obls = Vec::with_capacity(raw_obls.len());
                for entry in raw_obls {
                    let JsonVal::Obj(m) = entry else {
                        return Err(ReceiptParseError::InvalidFieldType {
                            field: "obligations",
                            expected: "array of ObligationItem objects",
                        });
                    };
                    obls.push(ObligationItem {
                        obl_id: req_u64(m, "obl_id")?,
                        semantic_spec_digest: req_u64(m, "semantic_spec_digest")?,
                        deadline: req_u64(m, "deadline")?,
                        discharged: req_bool(m, "discharged")?,
                    });
                }
                obls
            }
        };

        Ok(Self {
            clock,
            seq,
            stage_epoch,
            availability,
            active_deps,
            lineage_ancestry,
            taint_set,
            cleared_taints,
            dep_registry,
            used_attempt_ids,
            consumed_receipts,
            pending,
            suspended_by_brake,
            valid_until,
            brake_status,
            sunset_duration,
            reinvoke_budget,
            quorum,
            open_contestations,
            audit_debts,
            audit_debt_pairs,
            obligations,
        })
    }
}

pub fn parse_gov_action_json(raw: &str) -> Result<GovAction, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let action = req_str(&obj, "action")?;
    let fields = action_fields(action).ok_or_else(|| ReceiptParseError::InvalidFieldValue {
        field: "action",
        detail: format!("unknown governance action `{action}`"),
    })?;
    // A field the machine ignores or refuses must not look obeyed: `quorum` on a vote,
    // `until_clock` on a brake.
    if let Some(extra) = obj.keys().find(|k| *k != "action" && !fields.contains(&k.as_str())) {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "action",
            detail: format!("`{action}` takes no field `{extra}`"),
        });
    }
    if let Some(JsonVal::Obj(receipt)) = obj.get("receipt") {
        if let Some(extra) = receipt.keys().find(|k| !RECEIPT_FIELDS.contains(&k.as_str())) {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "receipt",
                detail: format!("a receipt takes no field `{extra}`"),
            });
        }
    }
    match action {
        "ClockTick" => Ok(GovAction::ClockTick),
        "RegisterDep" => Ok(GovAction::RegisterDep {
            dep_id: req_u64(&obj, "dep_id")?,
            upstream_deps: opt_u64_array(&obj, "upstream_deps")?,
            register_auth: req_bool(&obj, "register_auth")?,
        }),
        "RegisterDepReject" => Ok(GovAction::RegisterDepReject {
            dep_id: req_u64(&obj, "dep_id")?,
            upstream_deps: opt_u64_array(&obj, "upstream_deps")?,
            register_auth: req_bool(&obj, "register_auth")?,
        }),
        "LateRefute" => Ok(GovAction::LateRefute {
            dep_id: req_u64(&obj, "dep_id")?,
            reason_id: req_u64(&obj, "reason_id")?,
        }),
        "ReconciliationCut" => Ok(GovAction::ReconciliationCut {
            new_dep_id: req_u64(&obj, "new_dep_id")?,
            independent_auth: req_bool(&obj, "independent_auth")?,
        }),
        "InvokeBrake" => Ok(GovAction::InvokeBrake),
        "InvokeBrakeReject" => Ok(GovAction::InvokeBrakeReject),
        "SunsetRelease" => Ok(GovAction::SunsetRelease),
        "HumanReauthorize" => Ok(GovAction::HumanReauthorize {
            human_sig: req_bool(&obj, "human_sig")?,
        }),
        "FenceCommit" | "QueueAttempt" => Ok(GovAction::FenceCommit {
            attempt_id: req_u64(&obj, "attempt_id")?,
            deps: opt_u64_array(&obj, "deps")?,
        }),
        "FenceReject" => Ok(GovAction::FenceReject),
        "DispatchToHost" => Ok(GovAction::DispatchToHost {
            attempt_id: req_u64(&obj, "attempt_id")?,
        }),
        "ConfirmAttempt" => {
            let attempt_id = req_u64(&obj, "attempt_id")?;
            let deps = opt_u64_array(&obj, "deps")?;
            let receipt_obj = req_obj(&obj, "receipt")?;
            let receipt = parse_receipt_token_obj(receipt_obj)?;
            Ok(GovAction::ConfirmAttempt {
                attempt_id,
                deps,
                receipt,
            })
        }
        "ConfirmReject" => {
            let attempt_id = req_u64(&obj, "attempt_id")?;
            let deps = opt_u64_array(&obj, "deps")?;
            let receipt_obj = req_obj(&obj, "receipt")?;
            let receipt = parse_receipt_token_obj(receipt_obj)?;
            Ok(GovAction::ConfirmReject {
                attempt_id,
                deps,
                receipt,
            })
        }
        "AbortLocalQueue" => Ok(GovAction::AbortLocalQueue {
            attempt_id: req_u64(&obj, "attempt_id")?,
        }),
        "DispatchTimeout" => Ok(GovAction::DispatchTimeout {
            attempt_id: req_u64(&obj, "attempt_id")?,
        }),
        "ResolveUncertain" => Ok(GovAction::ResolveUncertain {
            attempt_id: req_u64(&obj, "attempt_id")?,
            deps: opt_u64_array(&obj, "deps")?,
            host_confirmed: req_bool(&obj, "host_confirmed")?,
            probe_auth: req_bool(&obj, "probe_auth")?,
        }),
        "Migrate" => Ok(GovAction::Migrate),
        "MigrateReject" => Ok(GovAction::MigrateReject),
        "AmendObligation" => Ok(GovAction::AmendObligation {
            obl_id: req_u64(&obj, "obl_id")?,
            new_digest: req_u64(&obj, "new_digest")?,
            new_deadline: req_u64(&obj, "new_deadline")?,
            consent: req_bool(&obj, "consent")?,
        }),
        "RevokeVote" => Ok(GovAction::RevokeVote {
            votes_count: req_u64(&obj, "votes_count")?,
        }),
        "RaiseContestation" => Ok(GovAction::OutsideProof(OutsideProofAction::RaiseContestation {
            contest_id: req_u64(&obj, "contest_id")?,
        })),
        "ResolveContestation" => Ok(GovAction::OutsideProof(OutsideProofAction::ResolveContestation {
            contest_id: req_u64(&obj, "contest_id")?,
            independent_auth: req_bool(&obj, "independent_auth")?,
        })),
        "WithdrawContestation" => Ok(GovAction::OutsideProof(OutsideProofAction::WithdrawContestation {
            contest_id: req_u64(&obj, "contest_id")?,
        })),
        "ProbeAcquire" => Ok(GovAction::OutsideProof(OutsideProofAction::ProbeAcquire {
            attempt_id: req_u64(&obj, "attempt_id")?,
        })),
        "ProbeRelease" => Ok(GovAction::OutsideProof(OutsideProofAction::ProbeRelease {
            attempt_id: req_u64(&obj, "attempt_id")?,
        })),
        other => Err(ReceiptParseError::InvalidFieldValue {
            field: "action",
            detail: format!("unknown governance action `{other}`"),
        }),
    }
}

/// The fields each action takes besides `action`. `QueueAttempt` is the older spelling of
/// `FenceCommit`.
fn action_fields(action: &str) -> Option<&'static [&'static str]> {
    Some(match action {
        "ClockTick" | "InvokeBrake" | "InvokeBrakeReject" | "SunsetRelease" | "FenceReject"
        | "Migrate" | "MigrateReject" => &[],
        "RegisterDep" | "RegisterDepReject" => &["dep_id", "upstream_deps", "register_auth"],
        "LateRefute" => &["dep_id", "reason_id"],
        "ReconciliationCut" => &["new_dep_id", "independent_auth"],
        "HumanReauthorize" => &["human_sig"],
        "FenceCommit" | "QueueAttempt" => &["attempt_id", "deps"],
        "ConfirmAttempt" | "ConfirmReject" => &["attempt_id", "deps", "receipt"],
        "AbortLocalQueue" | "DispatchToHost" | "DispatchTimeout" | "ProbeAcquire"
        | "ProbeRelease" => &["attempt_id"],
        "ResolveUncertain" => &["attempt_id", "deps", "host_confirmed", "probe_auth"],
        "AmendObligation" => &["obl_id", "new_digest", "new_deadline", "consent"],
        "RevokeVote" => &["votes_count"],
        "RaiseContestation" | "WithdrawContestation" => &["contest_id"],
        "ResolveContestation" => &["contest_id", "independent_auth"],
        _ => return None,
    })
}

const RECEIPT_FIELDS: [&str; 5] =
    ["token_attempt_id", "token_epoch", "token_deps", "token_fence_seq", "attested_ok"];

fn parse_receipt_token_obj(
    obj: &BTreeMap<String, JsonVal>,
) -> Result<ReceiptToken, ReceiptParseError> {
    Ok(ReceiptToken {
        token_attempt_id: req_u64(obj, "token_attempt_id")?,
        token_epoch: req_u64(obj, "token_epoch")?,
        token_deps: opt_u64_array(obj, "token_deps")?,
        token_fence_seq: req_u64(obj, "token_fence_seq")?,
        attested_ok: req_bool(obj, "attested_ok")?,
    })
}

fn parse_u64_val(val: &JsonVal, field: &'static str) -> Result<u64, ReceiptParseError> {
    match val {
        JsonVal::Int(n) => Ok(*n),
        _ => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "array of unsigned integers",
        }),
    }
}

fn req_u64_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<u64>, ReceiptParseError> {
    let items = req_arr(obj, field)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(parse_u64_val(item, field)?);
    }
    Ok(out)
}

fn opt_u64_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<u64>, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(Vec::new()),
        Some(_) => req_u64_array(obj, field),
    }
}

fn req_pair_u64_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<(u64, u64)>, ReceiptParseError> {
    let items = req_arr(obj, field)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let JsonVal::Arr(pair) = item else {
            return Err(ReceiptParseError::InvalidFieldType {
                field,
                expected: "array of [u64, u64] pairs",
            });
        };
        if pair.len() != 2 {
            return Err(ReceiptParseError::InvalidFieldValue {
                field,
                detail: "expected 2-element [u64, u64] tuple".to_string(),
            });
        }
        let a = parse_u64_val(&pair[0], field)?;
        let b = parse_u64_val(&pair[1], field)?;
        out.push((a, b));
    }
    Ok(out)
}

fn parse_paren_u64(raw: &str, prefix: &str, field: &'static str) -> Option<u64> {
    let inner = raw.strip_prefix(prefix)?.strip_suffix(')')?;
    if inner.is_empty() || !inner.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if inner.len() > 1 && inner.starts_with('0') {
        return None;
    }
    let _ = field;
    inner.parse::<u64>().ok()
}

fn parse_availability_str(raw: &str) -> Result<Availability, ReceiptParseError> {
    if raw == "Free" {
        return Ok(Availability::Free);
    }
    if let Some(id) = parse_paren_u64(raw, "LockedBy(", "availability") {
        return Ok(Availability::LockedBy(id));
    }
    if let Some(id) = parse_paren_u64(raw, "ProbeLocked(", "availability") {
        return Ok(Availability::ProbeLocked(id));
    }
    if let Some(id) = parse_paren_u64(raw, "Uncertain(", "availability") {
        return Ok(Availability::Uncertain(id));
    }
    if let Some(id) = parse_paren_u64(raw, "ConsumedBy(", "availability") {
        return Ok(Availability::ConsumedBy(id));
    }
    Err(ReceiptParseError::InvalidFieldValue {
        field: "availability",
        detail: format!("invalid availability `{raw}`"),
    })
}

fn parse_brake_status_str(raw: &str) -> Result<BrakeStatus, ReceiptParseError> {
    if raw == "Inactive" {
        return Ok(BrakeStatus::Inactive);
    }
    if raw == "Released" {
        return Ok(BrakeStatus::Released);
    }
    if let Some(until) = parse_paren_u64(raw, "Active(", "brake_status") {
        return Ok(BrakeStatus::Active(until));
    }
    Err(ReceiptParseError::InvalidFieldValue {
        field: "brake_status",
        detail: format!("invalid brake_status `{raw}`"),
    })
}

fn push_u64_arr_inline(out: &mut String, items: &[u64]) {
    out.push('[');
    for (i, v) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
}

fn push_u64_arr_field(out: &mut String, indent: &str, name: &str, items: &[u64]) {
    let _ = write!(out, "{indent}\"{name}\": ");
    push_u64_arr_inline(out, items);
    out.push_str(",\n");
}

fn push_pair_arr_field(out: &mut String, indent: &str, name: &str, items: &[(u64, u64)]) {
    let _ = write!(out, "{indent}\"{name}\": [");
    for (i, &(a, b)) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "[{a}, {b}]");
    }
    out.push_str("],\n");
}
