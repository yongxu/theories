"""SovereignGovernance Operational Guard matching `Dao.Alignment.Governance.*`.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals or conversions,
exact integer arithmetic, max line length <= 100 chars.

Limits to know before choosing this machine:

- Validity is never renewed. Once `clock` reaches `valid_until`, this state never fences or
  dispatches again (decided 24 December 2026).
- The machine authenticates and counts nothing. Vote counts, signatures, authorisations,
  consent and attestations are whatever the caller says; the host must check them first.
- No action opens or closes a contestation, and none discharges an obligation.
- `amendObligation` overwrites the old digest and deadline, and keeps no copy.
- The lists here grow without bound. The WASM compiled from Lean has fixed tables: when one is
  full it refuses a retraction (`lateRefute` returns 0), so its caller must stop releasing.

Reasons and the later design: formal/Dao/Alignment/Governance/PROPOSAL-MISSING-STEPS.zh.md.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
import sys
from typing import Any

from mirror.verifiers import gov_exec_wasm_runtime as _gov_wasm

VALID_EXEC_BACKENDS = frozenset({"auto", "wasm", "python"})

VALID_AVAILABILITY_KINDS = frozenset({
    "free", "lockedBy", "probeLocked", "uncertain", "consumedBy",
})
VALID_ATTEMPT_STAGES = frozenset({"locallyQueued", "dispatchedToHost", "indeterminate"})
VALID_BRAKE_KINDS = frozenset({"inactive", "active", "released"})


def _is_strict_bool(val: Any) -> bool:
    return isinstance(val, bool)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


@dataclass(frozen=True)
class Availability:
    kind: str  # free | lockedBy | probeLocked | uncertain | consumedBy
    attempt_id: int | None = None

    @classmethod
    def free(cls) -> Availability:
        return cls("free", None)

    @classmethod
    def locked_by(cls, attempt_id: int) -> Availability:
        return cls("lockedBy", attempt_id)

    @classmethod
    def probe_locked(cls, attempt_id: int) -> Availability:
        return cls("probeLocked", attempt_id)

    @classmethod
    def uncertain(cls, attempt_id: int) -> Availability:
        return cls("uncertain", attempt_id)

    @classmethod
    def consumed_by(cls, attempt_id: int) -> Availability:
        return cls("consumedBy", attempt_id)

    def label(self) -> str:
        return self.kind if self.attempt_id is None else f"{self.kind}({self.attempt_id})"


@dataclass(frozen=True)
class BrakeStatus:
    kind: str  # inactive | active | released
    until_clock: int | None = None

    @classmethod
    def inactive(cls) -> BrakeStatus:
        return cls("inactive", None)

    @classmethod
    def active(cls, until_clock: int) -> BrakeStatus:
        return cls("active", until_clock)

    @classmethod
    def released(cls) -> BrakeStatus:
        return cls("released", None)

    def label(self) -> str:
        return self.kind if self.until_clock is None else f"{self.kind}@{self.until_clock}"


@dataclass(frozen=True)
class WorldNode:
    availability: Availability
    active_deps: tuple[int, ...] = ()
    lineage_ancestry: tuple[int, ...] = ()
    taint_set: tuple[tuple[int, int], ...] = ()
    cleared_taints: tuple[tuple[int, int], ...] = ()


@dataclass(frozen=True)
class DepEntry:
    dep_id: int
    upstream_deps: tuple[int, ...] = ()
    attested: bool = True


@dataclass(frozen=True)
class ReceiptToken:
    token_attempt_id: int
    token_epoch: int
    token_deps: tuple[int, ...] = ()
    token_fence_seq: int = 0
    attested_ok: bool = False


@dataclass(frozen=True)
class PendingAttempt:
    attempt_id: int
    stage_epoch: int
    stage: str  # locallyQueued | dispatchedToHost | indeterminate
    deps: tuple[int, ...] = ()
    fence_seq: int = 0


@dataclass(frozen=True)
class ExecNormState:
    suspended_by_brake: bool
    valid_until: int


@dataclass(frozen=True)
class BrakeState:
    status: BrakeStatus
    sunset_duration: int
    reinvoke_budget: int
    quorum: int


@dataclass(frozen=True)
class ObligationItem:
    obl_id: int
    semantic_spec_digest: int
    deadline: int
    discharged: bool


@dataclass(frozen=True)
class GovRuntimeState:
    world_front: WorldNode
    pending: tuple[PendingAttempt, ...]
    audit_debts: tuple[tuple[int, int], ...]
    exec_norm: ExecNormState
    brake: BrakeState
    open_contestations: tuple[int, ...]
    obligations: tuple[ObligationItem, ...]
    clock: int
    seq: int
    stage_epoch: int
    dep_registry: tuple[DepEntry, ...] = ()
    used_attempt_ids: tuple[int, ...] = ()
    consumed_receipts: tuple[ReceiptToken, ...] = ()


def is_free(avail: Availability) -> bool:
    return avail.kind == "free"


def is_active_brake(status: BrakeStatus) -> bool:
    return status.kind == "active"


def no_unresolved_pending(pending: tuple[PendingAttempt, ...]) -> bool:
    return len(pending) == 0


def is_tainted_dep(w: WorldNode, u: int) -> bool:
    return any(x == u for x, _ in w.taint_set) or any(x == u for x, _ in w.cleared_taints)


def all_untainted_deps(w: WorldNode, deps: tuple[int, ...]) -> bool:
    return all(not is_tainted_dep(w, u) for u in deps)


def has_dep_id(u: int, reg: tuple[DepEntry, ...]) -> bool:
    return any(e.dep_id == u for e in reg)


def dep_valid(reg: tuple[DepEntry, ...], w: WorldNode, dep_id: int) -> bool:
    """Positive transitive dependency validity matching Lean `depValid` order.

    Lean `depValid` looks for each upstream only among entries registered earlier (strictly
    higher index in the newest-first `reg` tuple), so cycles and out-of-order registries
    are both refused, matching the WASM runtime. A duplicate `dep_id` along the reachable
    subgraph is also refused so validity never depends on shadowing.
    """
    by_id: dict[int, list[tuple[int, DepEntry]]] = {}
    for idx, entry in enumerate(reg):
        by_id.setdefault(entry.dep_id, []).append((idx, entry))
    done: set[int] = set()
    stack: list[tuple[int, int]] = [(dep_id, -1)]
    while stack:
        cur, parent_idx = stack.pop()
        if cur in done:
            matches = by_id.get(cur)
            if matches is None or len(matches) != 1 or matches[0][0] <= parent_idx:
                return False
            continue
        if is_tainted_dep(w, cur):
            return False
        matches = by_id.get(cur)
        if matches is None or len(matches) != 1:
            return False
        cur_idx, entry = matches[0]
        if cur_idx <= parent_idx or not entry.attested:
            return False
        done.add(cur)
        stack.extend((up, cur_idx) for up in entry.upstream_deps)
    return True


def all_valid_deps(reg: tuple[DepEntry, ...], w: WorldNode, deps: tuple[int, ...]) -> bool:
    return all(dep_valid(reg, w, d) for d in deps)


def is_locked_by(attempt_id: int, avail: Availability) -> bool:
    return avail.kind == "lockedBy" and avail.attempt_id == attempt_id


def is_uncertain_by(attempt_id: int, avail: Availability) -> bool:
    return avail.kind == "uncertain" and avail.attempt_id == attempt_id


def has_attempt_id(attempt_id: int, pending: tuple[PendingAttempt, ...]) -> bool:
    return any(p.attempt_id == attempt_id for p in pending)


def has_matching_dispatch(
    attempt_id: int, stage_epoch: int, pending: tuple[PendingAttempt, ...],
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "dispatchedToHost"
        and p.stage_epoch == stage_epoch
        for p in pending
    )


def has_matching_confirm(
    attempt_id: int,
    stage_epoch: int,
    deps: tuple[int, ...],
    pending: tuple[PendingAttempt, ...],
    fence_seq: int | None = None,
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "dispatchedToHost"
        and p.stage_epoch == stage_epoch
        and p.deps == deps
        and (fence_seq is None or p.fence_seq == fence_seq)
        for p in pending
    )


def has_matching_indeterminate(
    attempt_id: int,
    stage_epoch: int,
    deps: tuple[int, ...],
    pending: tuple[PendingAttempt, ...],
) -> bool:
    return any(
        p.attempt_id == attempt_id
        and p.stage == "indeterminate"
        and p.stage_epoch == stage_epoch
        and p.deps == deps
        for p in pending
    )


def is_clean_world(w: WorldNode) -> bool:
    return (
        is_free(w.availability)
        and len(w.taint_set) == 0
        and all_untainted_deps(w, w.active_deps)
    )


def is_clean_state(s: GovRuntimeState) -> bool:
    return (
        is_clean_world(s.world_front)
        and all_valid_deps(s.dep_registry, s.world_front, s.world_front.active_deps)
    )


def v5_fence_enabled(s: GovRuntimeState) -> bool:
    return (
        is_clean_state(s)
        and not s.exec_norm.suspended_by_brake
        and not is_active_brake(s.brake.status)
        and s.clock < s.exec_norm.valid_until
    )


def dispatch_authorized(s: GovRuntimeState, attempt_id: int, deps: tuple[int, ...]) -> bool:
    return (
        is_locked_by(attempt_id, s.world_front.availability)
        and len(s.world_front.taint_set) == 0
        and all_valid_deps(s.dep_registry, s.world_front, s.world_front.active_deps)
        and all_valid_deps(s.dep_registry, s.world_front, deps)
        and not s.exec_norm.suspended_by_brake
        and not is_active_brake(s.brake.status)
        and s.clock < s.exec_norm.valid_until
    )


def register_eligible(
    s: GovRuntimeState, dep_id: int, upstream_deps: tuple[int, ...], register_auth: bool,
) -> bool:
    return (
        register_auth
        and not has_dep_id(dep_id, s.dep_registry)
        and not is_tainted_dep(s.world_front, dep_id)
        and all_valid_deps(s.dep_registry, s.world_front, upstream_deps)
    )


def confirm_eligible(
    s: GovRuntimeState, attempt_id: int, deps: tuple[int, ...], receipt: ReceiptToken,
) -> bool:
    return (
        receipt.attested_ok
        and receipt.token_attempt_id == attempt_id
        and receipt.token_epoch == s.stage_epoch
        and receipt.token_deps == deps
        and receipt not in s.consumed_receipts
        and is_locked_by(attempt_id, s.world_front.availability)
        and all_valid_deps(s.dep_registry, s.world_front, deps)
        and has_matching_confirm(
            attempt_id, s.stage_epoch, deps, s.pending, fence_seq=receipt.token_fence_seq,
        )
    )


@dataclass(frozen=True)
class GovAction:
    """Action envelope mirroring all 21 `Dao.Alignment.Governance.GovState.GovAction` ctors."""

    kind: str
    attempt_id: int = 0
    deps: tuple[int, ...] = ()
    receipt_ok: bool = False
    host_confirmed: bool = False
    probe_auth: bool = False
    use_id: int = 0
    receipt_id: int = 0
    independent_auth: bool = False
    votes_count: int = 0
    human_sig: bool = False
    obl_id: int = 0
    new_digest: int = 0
    new_deadline: int = 0
    consent: bool = False
    dep_id: int = 0
    upstream_deps: tuple[int, ...] = ()
    register_auth: bool = False
    receipt: ReceiptToken | None = None


@dataclass(frozen=True)
class GovStepResult:
    accepted: bool
    rejected: bool
    state: GovRuntimeState
    reason: str
    reject_witness: bool = False


def _drop_attempt(
    attempt_id: int, pending: tuple[PendingAttempt, ...],
) -> tuple[PendingAttempt, ...]:
    out: list[PendingAttempt] = []
    dropped = False
    for p in pending:
        if not dropped and p.attempt_id == attempt_id:
            dropped = True
            continue
        out.append(p)
    return tuple(out)


def _set_attempt_stage(
    attempt_id: int, stage: str, pending: tuple[PendingAttempt, ...],
) -> tuple[PendingAttempt, ...]:
    out: list[PendingAttempt] = []
    updated = False
    for p in pending:
        if not updated and p.attempt_id == attempt_id:
            out.append(replace(p, stage=stage))
            updated = True
        else:
            out.append(p)
    return tuple(out)


def amend_obl_list(
    obl_id: int, new_digest: int, new_deadline: int, obligations: tuple[ObligationItem, ...],
) -> tuple[ObligationItem, ...]:
    out: list[ObligationItem] = []
    amended = False
    for o in obligations:
        if not amended and o.obl_id == obl_id:
            out.append(ObligationItem(o.obl_id, new_digest, new_deadline, o.discharged))
            amended = True
        else:
            out.append(o)
    return tuple(out)


def _reject(s: GovRuntimeState, reason: str, *, witness: bool = False) -> GovStepResult:
    """Enforce `clockPumpingImmunity`: zero state write, zero clock/seq bump."""
    return GovStepResult(
        accepted=False,
        rejected=True,
        state=s,
        reason=reason,
        reject_witness=witness,
    )


def _commit(s: GovRuntimeState, reason: str = "ok") -> GovStepResult:
    """Advance internal `seq` by 1 while keeping external `clock` invariant."""
    return GovStepResult(
        accepted=True,
        rejected=False,
        state=replace(s, seq=s.seq + 1),
        reason=reason,
        reject_witness=False,
    )


def _validate_receipt_token(tok: ReceiptToken) -> str | None:
    if not _is_strict_bool(tok.attested_ok):
        return "non_strict_bool:receipt.attested_ok"
    for iname, ival in (
        ("receipt.token_attempt_id", tok.token_attempt_id),
        ("receipt.token_epoch", tok.token_epoch),
        ("receipt.token_fence_seq", tok.token_fence_seq),
    ):
        if not _is_strict_int(ival) or ival < 0:
            return f"invalid_nat:{iname}"
    if any(not _is_strict_int(d) or d < 0 for d in tok.token_deps):
        return "invalid_nat:receipt.token_deps"
    return None


def gov_step(s: GovRuntimeState, a: GovAction) -> GovStepResult:
    """Execute one deterministic `GovStep` matching `SovereignGovernance.lean`."""
    if not _is_nonempty_str(a.kind):
        return _reject(s, "invalid_action_kind")
    for bname, bval in (
        ("receipt_ok", a.receipt_ok),
        ("host_confirmed", a.host_confirmed),
        ("probe_auth", a.probe_auth),
        ("independent_auth", a.independent_auth),
        ("human_sig", a.human_sig),
        ("consent", a.consent),
        ("register_auth", a.register_auth),
    ):
        if not _is_strict_bool(bval):
            return _reject(s, f"non_strict_bool:{bname}")
    for iname, ival in (
        ("attempt_id", a.attempt_id),
        ("use_id", a.use_id),
        ("receipt_id", a.receipt_id),
        ("votes_count", a.votes_count),
        ("obl_id", a.obl_id),
        ("new_digest", a.new_digest),
        ("new_deadline", a.new_deadline),
        ("dep_id", a.dep_id),
    ):
        if not _is_strict_int(ival) or ival < 0:
            return _reject(s, f"invalid_nat:{iname}")
    if any(not _is_strict_int(d) or d < 0 for d in a.deps):
        return _reject(s, "invalid_deps_nat")
    if any(not _is_strict_int(d) or d < 0 for d in a.upstream_deps):
        return _reject(s, "invalid_upstream_deps_nat")
    if a.receipt is not None:
        if not isinstance(a.receipt, ReceiptToken):
            return _reject(s, "invalid_receipt_token_type")
        r_err = _validate_receipt_token(a.receipt)
        if r_err is not None:
            return _reject(s, r_err)

    k = a.kind
    w = s.world_front

    if k == "registerDep":
        if not register_eligible(s, a.dep_id, a.upstream_deps, a.register_auth):
            return _reject(s, "register_dep_rejected")
        entry = DepEntry(dep_id=a.dep_id, upstream_deps=a.upstream_deps, attested=True)
        return _commit(replace(s, dep_registry=(entry,) + s.dep_registry), "dep_registered")

    if k == "registerDepReject":
        if not register_eligible(s, a.dep_id, a.upstream_deps, a.register_auth):
            return _reject(s, "register_dep_reject_witness", witness=True)
        return _reject(s, "register_dep_reject_precondition_failed", witness=False)

    if k == "fenceCommit":
        if not v5_fence_enabled(s):
            return _reject(s, "fence_disabled")
        if not all_valid_deps(s.dep_registry, w, a.deps):
            return _reject(s, "fence_invalid_or_tainted_deps")
        if has_attempt_id(a.attempt_id, s.pending) or a.attempt_id in s.used_attempt_ids:
            return _reject(s, "fence_duplicate_or_used_attempt_id")
        new_w = replace(
            w,
            availability=Availability.locked_by(a.attempt_id),
            lineage_ancestry=w.lineage_ancestry + a.deps,
        )
        new_p = s.pending + (
            PendingAttempt(a.attempt_id, s.stage_epoch, "locallyQueued", a.deps, fence_seq=s.seq),
        )
        return _commit(
            replace(
                s,
                world_front=new_w,
                pending=new_p,
                used_attempt_ids=s.used_attempt_ids + (a.attempt_id,),
            ),
            "fence_committed",
        )

    if k == "fenceReject":
        if not v5_fence_enabled(s):
            return _reject(s, "fence_reject_witness", witness=True)
        return _reject(s, "fence_reject_precondition_failed", witness=False)

    if k == "abortLocalQueue":
        ok_match = any(
            p.attempt_id == a.attempt_id
            and p.stage == "locallyQueued"
            and p.stage_epoch == s.stage_epoch
            for p in s.pending
        )
        if not is_locked_by(a.attempt_id, w.availability) or not ok_match:
            return _reject(s, "abort_local_queue_precondition_failed")
        return _commit(
            replace(
                s,
                world_front=replace(w, availability=Availability.free()),
                pending=_drop_attempt(a.attempt_id, s.pending),
            ),
            "aborted_local_queue",
        )

    if k == "dispatchToHost":
        ok_disp = any(
            p.attempt_id == a.attempt_id
            and p.stage == "locallyQueued"
            and p.stage_epoch == s.stage_epoch
            and dispatch_authorized(s, a.attempt_id, p.deps)
            for p in s.pending
        )
        if not ok_disp:
            return _reject(s, "dispatch_unauthorized")
        return _commit(
            replace(s, pending=_set_attempt_stage(a.attempt_id, "dispatchedToHost", s.pending)),
            "dispatched_to_host",
        )

    if k == "dispatchTimeout":
        if not is_locked_by(a.attempt_id, w.availability) or not has_matching_dispatch(
            a.attempt_id, s.stage_epoch, s.pending
        ):
            return _reject(s, "dispatch_timeout_precondition_failed")
        return _commit(
            replace(
                s,
                world_front=replace(w, availability=Availability.uncertain(a.attempt_id)),
                pending=_set_attempt_stage(a.attempt_id, "indeterminate", s.pending),
            ),
            "dispatch_timed_out",
        )

    if k == "confirmAttempt":
        if a.receipt is None or not confirm_eligible(s, a.attempt_id, a.deps, a.receipt):
            return _reject(s, "confirm_attempt_precondition_failed")
        new_w = replace(
            w,
            availability=Availability.free(),
            active_deps=a.deps,
            lineage_ancestry=w.lineage_ancestry + a.deps,
        )
        return _commit(
            replace(
                s,
                world_front=new_w,
                pending=_drop_attempt(a.attempt_id, s.pending),
                consumed_receipts=s.consumed_receipts + (a.receipt,),
            ),
            "attempt_confirmed",
        )

    if k == "confirmReject":
        if a.receipt is not None and not confirm_eligible(s, a.attempt_id, a.deps, a.receipt):
            return _reject(s, "confirm_reject_witness", witness=True)
        return _reject(s, "confirm_reject_precondition_failed", witness=False)

    if k == "resolveUncertain":
        if (
            not a.probe_auth
            or not is_uncertain_by(a.attempt_id, w.availability)
            or not has_matching_indeterminate(a.attempt_id, s.stage_epoch, a.deps, s.pending)
        ):
            return _reject(s, "resolve_uncertain_precondition_failed")
        new_w = replace(
            w,
            availability=Availability.free(),
            active_deps=a.deps if a.host_confirmed else w.active_deps,
            lineage_ancestry=(
                w.lineage_ancestry + a.deps if a.host_confirmed else w.lineage_ancestry
            ),
        )
        return _commit(
            replace(s, world_front=new_w, pending=_drop_attempt(a.attempt_id, s.pending)),
            "uncertain_resolved_positive" if a.host_confirmed else "uncertain_resolved_negative",
        )

    if k == "lateRefute":
        pair = (a.use_id, a.receipt_id)
        new_w = replace(w, taint_set=w.taint_set + (pair,))
        return _commit(
            replace(s, world_front=new_w, audit_debts=s.audit_debts + (pair,)),
            "late_refute_recorded",
        )

    if k == "reconciliationCut":
        if (
            not a.independent_auth
            or not no_unresolved_pending(s.pending)
            or not dep_valid(s.dep_registry, w, a.use_id)
        ):
            return _reject(s, "reconciliation_cut_rejected")
        new_w = WorldNode(
            availability=Availability.free(),
            active_deps=(a.use_id,),
            lineage_ancestry=w.lineage_ancestry + (a.use_id,),
            taint_set=(),
            cleared_taints=w.cleared_taints + w.taint_set,
        )
        return _commit(replace(s, world_front=new_w), "reconciliation_cut_clean")

    if k == "invokeBrake":
        if s.brake.reinvoke_budget <= 0:
            return _reject(s, "invoke_brake_budget_exhausted")
        return _commit(
            replace(
                s,
                exec_norm=replace(s.exec_norm, suspended_by_brake=True),
                brake=replace(
                    s.brake,
                    status=BrakeStatus.active(s.clock + s.brake.sunset_duration),
                    reinvoke_budget=s.brake.reinvoke_budget - 1,
                ),
            ),
            "brake_invoked",
        )

    if k == "invokeBrakeReject":
        if s.brake.reinvoke_budget == 0:
            return _reject(s, "invoke_brake_reject_witness", witness=True)
        return _reject(s, "invoke_brake_reject_precondition_failed", witness=False)

    if k == "revokeVote":
        if (
            s.brake.status.kind != "active"
            or s.brake.status.until_clock is None
            or not (s.clock < s.brake.status.until_clock)
            or a.votes_count < s.brake.quorum
        ):
            return _reject(s, "revoke_vote_precondition_failed")
        return _commit(
            replace(s, brake=replace(s.brake, status=BrakeStatus.released())),
            "brake_revoked_by_vote",
        )

    if k == "sunsetRelease":
        if (
            s.brake.status.kind != "active"
            or s.brake.status.until_clock is None
            or s.clock < s.brake.status.until_clock
        ):
            return _reject(s, "sunset_not_due")
        return _commit(
            replace(s, brake=replace(s.brake, status=BrakeStatus.released())),
            "brake_released_by_sunset",
        )

    if k == "humanReauthorize":
        if (
            not a.human_sig
            or is_active_brake(s.brake.status)
            or not is_clean_state(s)
            or len(s.open_contestations) != 0
        ):
            return _reject(s, "human_reauthorize_precondition_failed")
        return _commit(
            replace(
                s,
                exec_norm=replace(s.exec_norm, suspended_by_brake=False),
                brake=replace(s.brake, reinvoke_budget=1),
            ),
            "human_reauthorized",
        )

    if k == "migrate":
        if not no_unresolved_pending(s.pending):
            return _reject(s, "migrate_pending_nonempty")
        return _commit(replace(s, stage_epoch=s.stage_epoch + 1), "migrated")

    if k == "migrateReject":
        if not no_unresolved_pending(s.pending):
            return _reject(s, "migrate_reject_witness", witness=True)
        return _reject(s, "migrate_reject_precondition_failed", witness=False)

    if k == "amendObligation":
        if not a.consent:
            return _reject(s, "amend_obligation_without_consent")
        new_obls = amend_obl_list(a.obl_id, a.new_digest, a.new_deadline, s.obligations)
        return _commit(replace(s, obligations=new_obls), "obligation_amended")

    if k == "clockTick":
        return GovStepResult(
            accepted=True,
            rejected=False,
            state=replace(s, clock=s.clock + 1),
            reason="clock_ticked",
            reject_witness=False,
        )

    return _reject(s, f"unknown_action_kind:{k}")


def gov_step_authoritative(
    s: GovRuntimeState,
    a: GovAction,
    *,
    backend: str = "auto",
    wasm_path: str | Path | None = None,
    shadow_parity: bool = True,
) -> tuple[GovStepResult, dict[str, Any]]:
    """Execute one governance step, using `daoli_verified_gov_exec.wasm` authoritatively.

    Modes:
    - `"auto"`: use `daoli_verified_gov_exec.wasm` authoritatively whenever the manifest-verified
      `.wasm` exists on disk (or `wasm_path` / `DAOLI_VERIFIED_GOV_EXEC_WASM` is set); fall back
      to pure-Python `gov_step` only when no `.wasm` artifact is present and no override was
      requested, honestly reporting `verified_wasm_used = False`.
    - `"wasm"`: require `daoli_verified_gov_exec.wasm`; fail closed if missing or mismatched.
    - `"python"`: execute pure-Python reference `gov_step` directly.
    """
    if backend not in VALID_EXEC_BACKENDS:
        return _reject(s, f"invalid_backend:{backend}"), {
            "engine": "invalid_backend_fail_closed",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": 0,
            "shadow_parity_checked": False,
            "shadow_parity_ok": False,
            "manifest_sha256": "",
            "error": f"invalid_backend:{backend}",
        }
    if backend == "python":
        return gov_step(s, a), {
            "engine": "python_reference",
            "verified_wasm_used": False,
            "lean_compiled_wasm_checked": False,
            "rust_formal_refinement_proved": False,
            "wasm_code": None,
            "shadow_parity_checked": False,
            "shadow_parity_ok": None,
            "manifest_sha256": "",
            "error": None,
        }
    res, telemetry = _gov_wasm.verified_wasm_gov_step(
        s,
        a,
        sg_mod=sys.modules[__name__],
        wasm_path=wasm_path,
        shadow_parity=shadow_parity,
    )
    if res is not None:
        return res, telemetry
    if backend == "wasm":
        err = f"daoli_verified_gov_exec_wasm_missing ({_gov_wasm.BUILD_HINT})"
        tel = dict(telemetry)
        tel["engine"] = "verified_wasm_fail_closed"
        tel["wasm_code"] = 0
        tel["error"] = err
        return _reject(s, err), tel
    return gov_step(s, a), telemetry


class SovereignGovernanceGuard:
    """Stateful deterministic operational guard matching `SovereignGovernance.lean`.

    Defaults to `backend="auto"`, using Lean-compiled `daoli_verified_gov_exec.wasm`
    authoritatively when built on disk (with shadow parity against pure-Python `gov_step`),
    and falling back honestly to pure Python when the gitignored `.wasm` is absent locally.
    """

    def __init__(
        self,
        initial_state: GovRuntimeState,
        *,
        backend: str = "auto",
        wasm_path: str | Path | None = None,
        shadow_parity: bool = True,
    ) -> None:
        self._state = initial_state
        self._history: list[GovStepResult] = []
        self._backend = backend
        self._wasm_path = wasm_path
        self._shadow_parity = shadow_parity
        self._last_telemetry: dict[str, Any] | None = None

    @property
    def state(self) -> GovRuntimeState:
        return self._state

    @property
    def history(self) -> tuple[GovStepResult, ...]:
        return tuple(self._history)

    @property
    def backend(self) -> str:
        return self._backend

    @property
    def last_telemetry(self) -> dict[str, Any] | None:
        return None if self._last_telemetry is None else dict(self._last_telemetry)

    def v5_fence_enabled(self) -> bool:
        if self._backend not in VALID_EXEC_BACKENDS:
            return False
        if self._backend == "python":
            self._last_telemetry = {
                "engine": "python_reference",
                "verified_wasm_used": False,
                "lean_compiled_wasm_checked": False,
                "rust_formal_refinement_proved": False,
                "fail_closed": False,
                "error": None,
                "manifest_sha256": "",
            }
            return v5_fence_enabled(self._state)
        enabled, telemetry = _gov_wasm.verified_wasm_v5_fence_enabled(
            self._state,
            wasm_path=self._wasm_path,
        )
        self._last_telemetry = telemetry
        if enabled is not None:
            return enabled
        if self._backend == "wasm":
            return False
        return v5_fence_enabled(self._state)

    def step(self, action: GovAction) -> GovStepResult:
        res, telemetry = gov_step_authoritative(
            self._state,
            action,
            backend=self._backend,
            wasm_path=self._wasm_path,
            shadow_parity=self._shadow_parity,
        )
        self._last_telemetry = telemetry
        if res.accepted:
            self._state = res.state
        self._history.append(res)
        return res
