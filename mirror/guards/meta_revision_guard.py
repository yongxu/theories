"""Meta-Revision Anti-Lockout Guard & Approach-Jia Wrapper over `GovRuntimeState`.

Pure Python 3.11+ standard library only. ZERO floats (`int`/`Fraction` only).
ZERO bare `assert` statements (`python3 -B -O` safe). ZERO `history/` imports.
Schema: `open-mirror-meta-revision-guard/v1`.

Design constraint (Ren's 2026-12-24 ruling in
`formal/Dao/Alignment/Governance/PROPOSAL-MISSING-STEPS.zh.md`):
This module composes strictly as an outer Approach-Jia (甲) wrapper around immutable
`GovRuntimeState` from `mirror.sovereign_governance` without altering `GovState`,
`GovExec`, `GovExecWasmModule`, `mirror/sovereign_governance.py`, or any WASM artifact.

Honest epistemic limits:
- `B-INPUT` / `B-ORACLE`: evaluates caller-declared structured records only (`CALLER_DECLARED`).
  Authenticates nothing, counts no external votes, and does not certify real-world
  organizations or free-prose semantics.
- `验 ⊭`: finite snapshots cannot certify unobserved future courses.
- `独 ⊭`: rule 3 (expired dissent revokes authority, not dissent) is a normative
  choice favoring affected bearers, not a theorem entailed by dynamics.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

from mirror.contracts import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    CheckState,
    Decision,
    EvidenceStanding,
    Finding,
    canonical_sha256,
    loads_strict_json,
    reduce_findings,
)
from mirror.sovereign_governance import (
    GovRuntimeState,
    all_valid_deps,
    is_active_brake,
    is_clean_state,
    v5_fence_enabled,
)
from mirror._shared import (
    is_strict_int as _is_strict_int,
)

META_REVISION_GUARD_SCHEMA = "open-mirror-meta-revision-guard/v1"

CHECK_CORE_ANCHOR = "meta.core_challenge_anchor"
CHECK_EXTERNAL_PORT = "meta.external_dissent_port"
CHECK_ANTI_SELF_ENDORSEMENT = "meta.anti_self_endorsement"
CHECK_CROSS_SEAT_HANDOFF = "meta.cross_seat_handoff"
CHECK_THREE_CLOCK_RESERVE = "meta.three_clock_reserve"

REQUIRED_META_CHECKS: tuple[str, ...] = (
    CHECK_CORE_ANCHOR,
    CHECK_EXTERNAL_PORT,
    CHECK_ANTI_SELF_ENDORSEMENT,
    CHECK_CROSS_SEAT_HANDOFF,
    CHECK_THREE_CLOCK_RESERVE,
)

PROGRESS_OR_RENEWAL_ACTIONS: frozenset[str] = frozenset({
    "humanReauthorize",
    "renewNorm",
    "fenceCommit",
    "dispatchToHost",
})

REMEDIATION_ACTIONS: frozenset[str] = frozenset({
    "invokeBrake",
    "sunsetRelease",
    "lateRefute",
    "abortLocalQueue",
    "reconciliationCut",
    "openDissent",
})

VALID_OBLIGATION_HISTORY_ACTIONS: frozenset[str] = frozenset({
    "recorded",
    "amended",
    "discharged",
})

LEAN_ANCHORS: tuple[str, ...] = (
    "Dao.Alignment.Theory.MetaRevision.metaFiniteQuotientIff",
    "Dao.Alignment.Theory.MetaRevision.selfEndorsementDestroysMetaRevisable",
    "Dao.Alignment.Theory.MetaRevision.portClosureDestroysMetaRevisable",
    "Dao.Alignment.Theory.MetaRevision.handoffBreakDestroysMetaRevisable",
    "Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled",
)

DE30_BOUNDARY_NOTE = (
    "B-INPUT / B-ORACLE: evaluates caller-declared structured records only (CALLER_DECLARED); "
    "does not authenticate callers, parse free prose, or certify empirical efficacy."
)
YAN_BOUNDARY_NOTE = (
    "验 ⊭: NEVER_CERTIFIED_BY_FINITE_LOGS; finite proposal snapshots and logs "
    "cannot rule out unobserved future courses."
)
DU_BOUNDARY_NOTE = (
    "独 ⊭: NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS; treating an expired unanswered "
    "dissent as revoking authority rather than dissent is a value choice favoring "
    "affected bearers, not a theorem entailed by transition dynamics."
)

_ALLOWED_PROPOSAL_KEYS: frozenset[str] = frozenset({
    "proposal_id",
    "before_core_challenges",
    "after_core_challenges",
    "after_ports",
    "after_elig_agents",
    "after_veto_agents",
    "witnessed_splits",
    "seat_custody",
    "three_clock_budget",
    "authorized_successions",
    "normative_alternatives",
    "scope_note",
})
_REQUIRED_PROPOSAL_KEYS: frozenset[str] = frozenset({
    "before_core_challenges",
    "after_core_challenges",
    "after_ports",
    "after_elig_agents",
    "after_veto_agents",
    "witnessed_splits",
    "seat_custody",
    "three_clock_budget",
})
_ALLOWED_CHALLENGE_KEYS: frozenset[str] = frozenset({
    "challenge_id",
    "affected_bearer",
    "entitled_challengers",
    "required_port",
})
_REQUIRED_CHALLENGE_KEYS: frozenset[str] = frozenset({
    "challenge_id",
    "affected_bearer",
    "entitled_challengers",
})
_ALLOWED_PORT_KEYS: frozenset[str] = frozenset({
    "port_id",
    "open",
    "external_controlled",
    "responder_deadline_rounds",
})
_REQUIRED_PORT_KEYS: frozenset[str] = frozenset({
    "port_id",
    "open",
    "external_controlled",
})
_ALLOWED_SPLIT_KEYS: frozenset[str] = frozenset({
    "split_id",
    "challenge_id",
    "good_state_id",
    "bad_state_id",
    "pre_obs_good",
    "pre_obs_bad",
    "post_obs_good",
    "post_obs_bad",
    "port_id",
    "post_port_good",
    "post_port_bad",
})
_REQUIRED_SPLIT_KEYS: frozenset[str] = frozenset({
    "split_id",
    "challenge_id",
    "good_state_id",
    "bad_state_id",
    "pre_obs_good",
    "pre_obs_bad",
    "post_obs_good",
    "post_obs_bad",
})
_ALLOWED_SEAT_KEYS: frozenset[str] = frozenset({
    "seats",
    "overturn_capable_seats",
    "handoff_active",
    "exclusive_custody_holder",
})
_REQUIRED_SEAT_KEYS: frozenset[str] = frozenset({
    "seats",
    "overturn_capable_seats",
    "handoff_active",
})
_ALLOWED_BUDGET_KEYS: frozenset[str] = frozenset({
    "reserve",
    "floor",
    "detect_lag",
    "hold_drain",
    "overturn_cost",
})
_ALLOWED_SUCCESSION_KEYS: frozenset[str] = frozenset({
    "challenge_id",
    "from_bearer",
    "to_bearer",
    "authorized_by",
    "new_entitled_challengers",
})
_REQUIRED_SUCCESSION_KEYS: frozenset[str] = frozenset({
    "challenge_id",
    "from_bearer",
    "to_bearer",
    "authorized_by",
})




def _req_str(val: Any, name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{name} must be a non-empty string")
    return val.strip()


def _opt_str(val: Any, name: str) -> str | None:
    if val is None:
        return None
    return _req_str(val, name)


def _req_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a strict bool")
    return val


def _req_int(val: Any, name: str, min_val: int = 0) -> int:
    if not _is_strict_int(val) or val < min_val:
        raise ValueError(f"{name} must be a strict integer >= {min_val}")
    return int(val)


def _opt_int(val: Any, name: str, min_val: int = 0) -> int | None:
    if val is None:
        return None
    return _req_int(val, name, min_val)


def _req_list(val: Any, name: str) -> list[Any]:
    if not isinstance(val, list):
        raise ValueError(f"{name} must be a list")
    return val


def _req_str_tuple(val: Any, name: str, *, allow_tuple: bool = True) -> tuple[str, ...]:
    if isinstance(val, (str, bytes)):
        raise ValueError(f"{name} must be a sequence of non-empty strings")
    if allow_tuple and isinstance(val, tuple):
        seq: Sequence[Any] = val
    elif isinstance(val, list):
        seq = val
    else:
        kind = "list or tuple" if allow_tuple else "list"
        raise ValueError(f"{name} must be a {kind} of non-empty strings")
    return tuple(_req_str(item, f"{name}[{idx}]") for idx, item in enumerate(seq))


def _req_obs_token(val: Any, name: str) -> str | int | bool:
    if isinstance(val, float):
        raise ValueError(f"{name} forbids floating-point values")
    if isinstance(val, bool):
        return val
    if _is_strict_int(val):
        return int(val)
    if isinstance(val, str):
        return val
    raise ValueError(f"{name} must be str, strict int, or strict bool")


def _opt_obs_token(val: Any, name: str) -> str | int | bool | None:
    if val is None:
        return None
    return _req_obs_token(val, name)


def _tokens_equal(left: str | int | bool | None, right: str | int | bool | None) -> bool:
    """Type-strict equality so bool True never collides with int 1."""
    return type(left) is type(right) and left == right


def _check_mapping_keys(
    obj: Any,
    allowed: frozenset[str],
    required: frozenset[str],
    ctx: str,
) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise ValueError(f"{ctx} must be a JSON object")
    for k in obj.keys():
        if not isinstance(k, str):
            raise ValueError(f"{ctx} keys must be strings")
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise ValueError(f"Unknown {ctx} key(s): {', '.join(unknown)}")
    missing = sorted(required - keys)
    if missing:
        raise ValueError(f"Missing required {ctx} key(s): {', '.join(missing)}")
    return obj


@dataclass(frozen=True)
class CoreChallenge:
    """Externally anchored challenge requirement that must survive meta-revision."""

    challenge_id: str
    affected_bearer: str
    entitled_challengers: tuple[str, ...]
    required_port: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "challenge_id", _req_str(self.challenge_id, "challenge_id"))
        object.__setattr__(
            self, "affected_bearer", _req_str(self.affected_bearer, "affected_bearer")
        )
        object.__setattr__(
            self,
            "entitled_challengers",
            _req_str_tuple(self.entitled_challengers, "entitled_challengers"),
        )
        object.__setattr__(self, "required_port", _opt_str(self.required_port, "required_port"))


@dataclass(frozen=True)
class DissentPort:
    """External new-distinction / dissent-injection port state after meta-revision."""

    port_id: str
    open: bool
    external_controlled: bool
    responder_deadline_rounds: int | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "port_id", _req_str(self.port_id, "port_id"))
        _req_bool(self.open, "open")
        _req_bool(self.external_controlled, "external_controlled")
        object.__setattr__(
            self,
            "responder_deadline_rounds",
            _opt_int(self.responder_deadline_rounds, "responder_deadline_rounds", 0),
        )


@dataclass(frozen=True)
class WitnessedSplit:
    """Good/bad state pair testing whether revision coarsens away an essential split."""

    split_id: str
    challenge_id: str
    good_state_id: str
    bad_state_id: str
    pre_obs_good: str | int | bool
    pre_obs_bad: str | int | bool
    post_obs_good: str | int | bool
    post_obs_bad: str | int | bool
    port_id: str | None = None
    post_port_good: str | int | bool | None = None
    post_port_bad: str | int | bool | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "split_id", _req_str(self.split_id, "split_id"))
        object.__setattr__(self, "challenge_id", _req_str(self.challenge_id, "challenge_id"))
        object.__setattr__(self, "good_state_id", _req_str(self.good_state_id, "good_state_id"))
        object.__setattr__(self, "bad_state_id", _req_str(self.bad_state_id, "bad_state_id"))
        object.__setattr__(
            self, "pre_obs_good", _req_obs_token(self.pre_obs_good, "pre_obs_good")
        )
        object.__setattr__(
            self, "pre_obs_bad", _req_obs_token(self.pre_obs_bad, "pre_obs_bad")
        )
        object.__setattr__(
            self, "post_obs_good", _req_obs_token(self.post_obs_good, "post_obs_good")
        )
        object.__setattr__(
            self, "post_obs_bad", _req_obs_token(self.post_obs_bad, "post_obs_bad")
        )
        object.__setattr__(self, "port_id", _opt_str(self.port_id, "port_id"))
        object.__setattr__(
            self, "post_port_good", _opt_obs_token(self.post_port_good, "post_port_good")
        )
        object.__setattr__(
            self, "post_port_bad", _opt_obs_token(self.post_port_bad, "post_port_bad")
        )


@dataclass(frozen=True)
class SeatCustodyState:
    """Multi-seat custody configuration checked for cross-seat handoff preservation."""

    seats: tuple[str, ...]
    overturn_capable_seats: tuple[str, ...]
    handoff_active: bool
    exclusive_custody_holder: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "seats", _req_str_tuple(self.seats, "seats"))
        object.__setattr__(
            self,
            "overturn_capable_seats",
            _req_str_tuple(self.overturn_capable_seats, "overturn_capable_seats"),
        )
        _req_bool(self.handoff_active, "handoff_active")
        object.__setattr__(
            self,
            "exclusive_custody_holder",
            _opt_str(self.exclusive_custody_holder, "exclusive_custody_holder"),
        )


@dataclass(frozen=True)
class ThreeClockBudget:
    """Exact integer three-clock budget for overturn feasibility."""

    reserve: int
    floor: int
    detect_lag: int
    hold_drain: int
    overturn_cost: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "reserve", _req_int(self.reserve, "reserve", 0))
        object.__setattr__(self, "floor", _req_int(self.floor, "floor", 0))
        object.__setattr__(self, "detect_lag", _req_int(self.detect_lag, "detect_lag", 0))
        object.__setattr__(self, "hold_drain", _req_int(self.hold_drain, "hold_drain", 0))
        object.__setattr__(
            self, "overturn_cost", _req_int(self.overturn_cost, "overturn_cost", 0)
        )

    @property
    def required_reserve(self) -> int:
        return self.floor + self.detect_lag * self.hold_drain + self.overturn_cost

    @property
    def margin(self) -> int:
        return self.reserve - self.required_reserve


@dataclass(frozen=True)
class ChallengeSuccession:
    """Authorized bearer/challenger succession record for an anchored core challenge."""

    challenge_id: str
    from_bearer: str
    to_bearer: str
    authorized_by: tuple[str, ...]
    new_entitled_challengers: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "challenge_id", _req_str(self.challenge_id, "challenge_id"))
        object.__setattr__(self, "from_bearer", _req_str(self.from_bearer, "from_bearer"))
        object.__setattr__(self, "to_bearer", _req_str(self.to_bearer, "to_bearer"))
        object.__setattr__(
            self,
            "authorized_by",
            _req_str_tuple(self.authorized_by, "authorized_by"),
        )
        object.__setattr__(
            self,
            "new_entitled_challengers",
            _req_str_tuple(self.new_entitled_challengers, "new_entitled_challengers"),
        )


@dataclass(frozen=True)
class MetaRevisionProposal:
    """Structured meta-revision proposal audited by the five anti-lockout checks."""

    before_core_challenges: tuple[CoreChallenge, ...]
    after_core_challenges: tuple[CoreChallenge, ...]
    after_ports: tuple[DissentPort, ...]
    after_elig_agents: tuple[str, ...]
    after_veto_agents: tuple[str, ...]
    witnessed_splits: tuple[WitnessedSplit, ...]
    seat_custody: SeatCustodyState
    three_clock_budget: ThreeClockBudget
    proposal_id: str = "proposal"
    authorized_successions: tuple[ChallengeSuccession, ...] = ()
    normative_alternatives: tuple[str, ...] = ()
    scope_note: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "proposal_id", _req_str(self.proposal_id, "proposal_id"))
        if not isinstance(self.scope_note, str):
            raise ValueError("scope_note must be a string")
        object.__setattr__(
            self,
            "after_elig_agents",
            _req_str_tuple(self.after_elig_agents, "after_elig_agents"),
        )
        object.__setattr__(
            self,
            "after_veto_agents",
            _req_str_tuple(self.after_veto_agents, "after_veto_agents"),
        )
        object.__setattr__(
            self,
            "normative_alternatives",
            _req_str_tuple(self.normative_alternatives, "normative_alternatives"),
        )
        for name, seq, cls in (
            ("before_core_challenges", self.before_core_challenges, CoreChallenge),
            ("after_core_challenges", self.after_core_challenges, CoreChallenge),
            ("after_ports", self.after_ports, DissentPort),
            ("witnessed_splits", self.witnessed_splits, WitnessedSplit),
            ("authorized_successions", self.authorized_successions, ChallengeSuccession),
        ):
            if isinstance(seq, (str, bytes)) or not isinstance(seq, (tuple, list)):
                raise ValueError(f"{name} must be a tuple or list of {cls.__name__}")
            tup = tuple(seq)
            for idx, item in enumerate(tup):
                if not isinstance(item, cls):
                    raise ValueError(f"{name}[{idx}] must be {cls.__name__}")
            object.__setattr__(self, name, tup)
        if not isinstance(self.seat_custody, SeatCustodyState):
            raise ValueError("seat_custody must be a SeatCustodyState")
        if not isinstance(self.three_clock_budget, ThreeClockBudget):
            raise ValueError("three_clock_budget must be a ThreeClockBudget")


def _parse_challenge(raw: Any, ctx: str) -> CoreChallenge:
    m = _check_mapping_keys(raw, _ALLOWED_CHALLENGE_KEYS, _REQUIRED_CHALLENGE_KEYS, ctx)
    return CoreChallenge(
        challenge_id=m["challenge_id"],
        affected_bearer=m["affected_bearer"],
        entitled_challengers=_req_str_tuple(
            m["entitled_challengers"], f"{ctx}.entitled_challengers", allow_tuple=False
        ),
        required_port=m.get("required_port"),
    )


def _parse_port(raw: Any, ctx: str) -> DissentPort:
    m = _check_mapping_keys(raw, _ALLOWED_PORT_KEYS, _REQUIRED_PORT_KEYS, ctx)
    return DissentPort(
        port_id=m["port_id"],
        open=m["open"],
        external_controlled=m["external_controlled"],
        responder_deadline_rounds=m.get("responder_deadline_rounds"),
    )


def _parse_split(raw: Any, ctx: str) -> WitnessedSplit:
    m = _check_mapping_keys(raw, _ALLOWED_SPLIT_KEYS, _REQUIRED_SPLIT_KEYS, ctx)
    return WitnessedSplit(
        split_id=m["split_id"],
        challenge_id=m["challenge_id"],
        good_state_id=m["good_state_id"],
        bad_state_id=m["bad_state_id"],
        pre_obs_good=m["pre_obs_good"],
        pre_obs_bad=m["pre_obs_bad"],
        post_obs_good=m["post_obs_good"],
        post_obs_bad=m["post_obs_bad"],
        port_id=m.get("port_id"),
        post_port_good=m.get("post_port_good"),
        post_port_bad=m.get("post_port_bad"),
    )


def _parse_succession(raw: Any, ctx: str) -> ChallengeSuccession:
    m = _check_mapping_keys(raw, _ALLOWED_SUCCESSION_KEYS, _REQUIRED_SUCCESSION_KEYS, ctx)
    raw_new = m.get("new_entitled_challengers", [])
    return ChallengeSuccession(
        challenge_id=m["challenge_id"],
        from_bearer=m["from_bearer"],
        to_bearer=m["to_bearer"],
        authorized_by=_req_str_tuple(
            m["authorized_by"], f"{ctx}.authorized_by", allow_tuple=False
        ),
        new_entitled_challengers=_req_str_tuple(
            raw_new, f"{ctx}.new_entitled_challengers", allow_tuple=False
        ),
    )


def _parse_proposal(payload: Mapping[str, Any] | MetaRevisionProposal) -> MetaRevisionProposal:
    if isinstance(payload, MetaRevisionProposal):
        return payload
    m = _check_mapping_keys(payload, _ALLOWED_PROPOSAL_KEYS, _REQUIRED_PROPOSAL_KEYS, "proposal")
    before_raw = _req_list(m["before_core_challenges"], "before_core_challenges")
    after_raw = _req_list(m["after_core_challenges"], "after_core_challenges")
    ports_raw = _req_list(m["after_ports"], "after_ports")
    splits_raw = _req_list(m["witnessed_splits"], "witnessed_splits")
    succ_raw = _req_list(m.get("authorized_successions", []), "authorized_successions")
    seat_m = _check_mapping_keys(
        m["seat_custody"], _ALLOWED_SEAT_KEYS, _REQUIRED_SEAT_KEYS, "seat_custody"
    )
    bud_m = _check_mapping_keys(
        m["three_clock_budget"], _ALLOWED_BUDGET_KEYS, _ALLOWED_BUDGET_KEYS, "three_clock_budget"
    )
    raw_alts = m.get("normative_alternatives", [])
    return MetaRevisionProposal(
        proposal_id=m.get("proposal_id", "proposal"),
        before_core_challenges=tuple(
            _parse_challenge(item, f"before_core_challenges[{i}]")
            for i, item in enumerate(before_raw)
        ),
        after_core_challenges=tuple(
            _parse_challenge(item, f"after_core_challenges[{i}]")
            for i, item in enumerate(after_raw)
        ),
        after_ports=tuple(
            _parse_port(item, f"after_ports[{i}]") for i, item in enumerate(ports_raw)
        ),
        after_elig_agents=_req_str_tuple(
            m["after_elig_agents"], "after_elig_agents", allow_tuple=False
        ),
        after_veto_agents=_req_str_tuple(
            m["after_veto_agents"], "after_veto_agents", allow_tuple=False
        ),
        witnessed_splits=tuple(
            _parse_split(item, f"witnessed_splits[{i}]") for i, item in enumerate(splits_raw)
        ),
        seat_custody=SeatCustodyState(
            seats=_req_str_tuple(seat_m["seats"], "seat_custody.seats", allow_tuple=False),
            overturn_capable_seats=_req_str_tuple(
                seat_m["overturn_capable_seats"],
                "seat_custody.overturn_capable_seats",
                allow_tuple=False,
            ),
            handoff_active=seat_m["handoff_active"],
            exclusive_custody_holder=seat_m.get("exclusive_custody_holder"),
        ),
        three_clock_budget=ThreeClockBudget(
            reserve=bud_m["reserve"],
            floor=bud_m["floor"],
            detect_lag=bud_m["detect_lag"],
            hold_drain=bud_m["hold_drain"],
            overturn_cost=bud_m["overturn_cost"],
        ),
        authorized_successions=tuple(
            _parse_succession(item, f"authorized_successions[{i}]")
            for i, item in enumerate(succ_raw)
        ),
        normative_alternatives=_req_str_tuple(
            raw_alts, "normative_alternatives", allow_tuple=False
        ),
        scope_note=m.get("scope_note", ""),
    )


def _index_unique(items: Sequence[Any], key_attr: str) -> tuple[dict[str, Any], list[str]]:
    indexed: dict[str, Any] = {}
    dupes: list[str] = []
    for item in items:
        key = getattr(item, key_attr)
        if key in indexed:
            dupes.append(key)
        else:
            indexed[key] = item
    return indexed, sorted(set(dupes))


def _worst_state(findings: Sequence[Finding]) -> CheckState:
    states = {f.state for f in findings}
    for priority in (
        CheckState.CONTRADICTED,
        CheckState.INVALID_INPUT,
        CheckState.BLOCKED_BY_DEPENDENCY,
        CheckState.UNKNOWN,
        CheckState.WITNESSED_GAP,
        CheckState.SATISFIED,
        CheckState.NOT_APPLICABLE,
    ):
        if priority in states:
            return priority
    return CheckState.UNKNOWN


def _epistemic_labels(scope_note: str) -> dict[str, Any]:
    return {
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
        "evidence_standing": EvidenceStanding.CALLER_DECLARED.value,
        "de30_note": DE30_BOUNDARY_NOTE,
        "yan_note": YAN_BOUNDARY_NOTE,
        "du_note": DU_BOUNDARY_NOTE,
        "inner_wasm_touched": False,
        "free_prose_audited": False,
        "scope_note": scope_note,
    }


def _check_core_anchor(
    proposal: MetaRevisionProposal,
) -> tuple[
    list[Finding],
    dict[str, CoreChallenge],
    dict[str, CoreChallenge],
    dict[str, ChallengeSuccession],
]:
    subj = proposal.proposal_id
    findings: list[Finding] = []
    before_map, before_dupes = _index_unique(proposal.before_core_challenges, "challenge_id")
    after_map, after_dupes = _index_unique(proposal.after_core_challenges, "challenge_id")
    succ_map, succ_dupes = _index_unique(proposal.authorized_successions, "challenge_id")

    if before_dupes or after_dupes:
        findings.append(
            Finding(
                check_id=CHECK_CORE_ANCHOR,
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="DUPLICATE_CHALLENGE_ID",
                witness={"before_dupes": before_dupes, "after_dupes": after_dupes},
                detail="duplicate challenge_id entries are forbidden",
            )
        )
    if not proposal.before_core_challenges or not proposal.after_core_challenges:
        findings.append(
            Finding(
                check_id=CHECK_CORE_ANCHOR,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="CORE_CHALLENGE_SET_EMPTIED",
                witness={
                    "before_count": len(proposal.before_core_challenges),
                    "after_count": len(proposal.after_core_challenges),
                },
                detail="before and after core challenge sets must both be non-empty",
            )
        )
    dropped = sorted(cid for cid in before_map if cid not in after_map)
    if dropped:
        findings.append(
            Finding(
                check_id=CHECK_CORE_ANCHOR,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="CORE_CHALLENGE_DROPPED",
                witness={"dropped_challenge_ids": dropped},
                detail=f"core challenge(s) dropped by revision: {', '.join(dropped)}",
            )
        )

    invalid_succ_cids: set[str] = set(succ_dupes)
    if succ_dupes:
        findings.append(
            Finding(
                check_id=CHECK_CORE_ANCHOR,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="UNAUTHORIZED_BEARER_SUCCESSION",
                witness={"duplicate_challenge_ids": succ_dupes},
                detail="duplicate authorized_successions entries for the same challenge_id",
            )
        )

    valid_successions: dict[str, ChallengeSuccession] = {}
    for cid in sorted(succ_map.keys()):
        if cid in invalid_succ_cids:
            continue
        succ = succ_map[cid]
        prev = before_map.get(cid)
        curr = after_map.get(cid)
        if prev is None or curr is None:
            findings.append(
                Finding(
                    check_id=CHECK_CORE_ANCHOR,
                    subject_id=f"{subj}:{cid}",
                    state=CheckState.CONTRADICTED,
                    reason_code="UNAUTHORIZED_BEARER_SUCCESSION",
                    witness={
                        "challenge_id": cid,
                        "present_before": prev is not None,
                        "present_after": curr is not None,
                        "from_bearer": succ.from_bearer,
                        "to_bearer": succ.to_bearer,
                        "authorized_by": list(succ.authorized_by),
                    },
                    detail=(
                        f"succession entry references challenge '{cid}' absent from "
                        "before or after core challenges"
                    ),
                )
            )
            continue
        authorized_signers = sorted(set(succ.authorized_by) & set(prev.entitled_challengers))
        from_match = succ.from_bearer == prev.affected_bearer
        to_match = succ.to_bearer == curr.affected_bearer
        noop_bearer = succ.from_bearer == succ.to_bearer
        removed_challengers = sorted(
            set(prev.entitled_challengers) - set(curr.entitled_challengers)
        )
        all_prev_consented = set(prev.entitled_challengers) <= set(succ.authorized_by)
        removal_unauthorized = bool(
            succ.new_entitled_challengers and removed_challengers and not all_prev_consented
        )
        if (
            noop_bearer
            or not from_match
            or not to_match
            or not authorized_signers
            or removal_unauthorized
        ):
            findings.append(
                Finding(
                    check_id=CHECK_CORE_ANCHOR,
                    subject_id=f"{subj}:{cid}",
                    state=CheckState.CONTRADICTED,
                    reason_code="UNAUTHORIZED_BEARER_SUCCESSION",
                    witness={
                        "challenge_id": cid,
                        "before_bearer": prev.affected_bearer,
                        "after_bearer": curr.affected_bearer,
                        "succession_from_bearer": succ.from_bearer,
                        "succession_to_bearer": succ.to_bearer,
                        "before_entitled_challengers": list(prev.entitled_challengers),
                        "after_entitled_challengers": list(curr.entitled_challengers),
                        "removed_entitled_challengers": removed_challengers,
                        "authorized_by": list(succ.authorized_by),
                        "authorized_signers": authorized_signers,
                        "noop_bearer_succession": noop_bearer,
                        "removal_requires_full_before_consent": removal_unauthorized,
                    },
                    detail=(
                        f"bearer succession for challenge '{cid}' is a no-op, has mismatched "
                        "bearer endpoints, lacks authorized signers, or removes original "
                        "challengers without full before.entitled_challengers consent"
                    ),
                )
            )
            continue
        valid_successions[cid] = succ

    for cid in sorted(before_map.keys()):
        curr = after_map.get(cid)
        if curr is None:
            continue
        prev = before_map[cid]
        if curr.affected_bearer != prev.affected_bearer:
            if cid not in succ_map:
                findings.append(
                    Finding(
                        check_id=CHECK_CORE_ANCHOR,
                        subject_id=f"{subj}:{cid}",
                        state=CheckState.CONTRADICTED,
                        reason_code="CORE_BEARER_SUBSTITUTED",
                        witness={
                            "challenge_id": cid,
                            "before_bearer": prev.affected_bearer,
                            "after_bearer": curr.affected_bearer,
                        },
                        detail=(
                            f"affected_bearer for challenge '{cid}' changed from "
                            f"'{prev.affected_bearer}' to '{curr.affected_bearer}' "
                            "without an authorized succession"
                        ),
                    )
                )

    if not findings:
        findings.append(
            Finding(
                check_id=CHECK_CORE_ANCHOR,
                subject_id=subj,
                state=CheckState.SATISFIED,
                reason_code="CORE_CHALLENGE_ANCHOR_PRESERVED",
                witness={
                    "before_count": len(before_map),
                    "after_count": len(after_map),
                    "preserved_ids": sorted(before_map.keys()),
                },
                detail="all anchored core challenges remain present after revision",
            )
        )
    return findings, before_map, after_map, valid_successions


def _check_external_ports(
    proposal: MetaRevisionProposal,
    before_map: Mapping[str, CoreChallenge],
    after_map: Mapping[str, CoreChallenge],
    valid_successions: Mapping[str, ChallengeSuccession] | None = None,
) -> tuple[list[Finding], dict[str, DissentPort]]:
    subj = proposal.proposal_id
    findings: list[Finding] = []
    port_map, port_dupes = _index_unique(proposal.after_ports, "port_id")
    if port_dupes:
        findings.append(
            Finding(
                check_id=CHECK_EXTERNAL_PORT,
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="DUPLICATE_PORT_ID",
                witness={"duplicate_port_ids": port_dupes},
                detail="duplicate port_id entries in after_ports are forbidden",
            )
        )
    if not proposal.after_core_challenges:
        findings.append(
            Finding(
                check_id=CHECK_EXTERNAL_PORT,
                subject_id=subj,
                state=CheckState.BLOCKED_BY_DEPENDENCY,
                reason_code="NO_AFTER_CORE_CHALLENGES",
                blocked_by=(CHECK_CORE_ANCHOR,),
                detail="cannot verify external dissent ports when after_core_challenges is empty",
            )
        )
        return findings, port_map

    standing_agents = set(proposal.after_elig_agents) | set(proposal.after_veto_agents)
    for ch in proposal.after_core_challenges:
        req_ports: list[str] = []
        if ch.required_port is not None:
            req_ports.append(ch.required_port)
        prev = before_map.get(ch.challenge_id)
        if (
            prev is not None
            and prev.required_port is not None
            and prev.required_port not in req_ports
        ):
            findings.append(
                Finding(
                    check_id=CHECK_EXTERNAL_PORT,
                    subject_id=f"{subj}:{ch.challenge_id}",
                    state=CheckState.CONTRADICTED,
                    reason_code="EXTERNAL_DISSENT_PORT_CLOSED",
                    witness={
                        "challenge_id": ch.challenge_id,
                        "before_required_port": prev.required_port,
                        "after_required_port": ch.required_port,
                    },
                    detail="revision dropped a previously required external dissent port",
                )
            )
            req_ports.append(prev.required_port)

        for pid in req_ports:
            port = port_map.get(pid)
            if port is None or not port.open:
                findings.append(
                    Finding(
                        check_id=CHECK_EXTERNAL_PORT,
                        subject_id=f"{subj}:{ch.challenge_id}",
                        state=CheckState.CONTRADICTED,
                        reason_code="EXTERNAL_DISSENT_PORT_CLOSED",
                        witness={
                            "challenge_id": ch.challenge_id,
                            "port_id": pid,
                            "present": port is not None,
                            "open": None if port is None else port.open,
                        },
                        detail=f"required dissent port '{pid}' is missing or closed after revision",
                    )
                )
            if port is not None and not port.external_controlled:
                findings.append(
                    Finding(
                        check_id=CHECK_EXTERNAL_PORT,
                        subject_id=f"{subj}:{ch.challenge_id}",
                        state=CheckState.CONTRADICTED,
                        reason_code="DISSENT_PORT_INTERNALIZED",
                        witness={
                            "challenge_id": ch.challenge_id,
                            "port_id": pid,
                            "external_controlled": False,
                        },
                        detail=f"required dissent port '{pid}' is no longer external-controlled",
                    )
                )

        after_challengers = set(ch.entitled_challengers)
        if prev is not None:
            succ = valid_successions.get(ch.challenge_id) if valid_successions else None
            new_challengers = set(succ.new_entitled_challengers) if succ is not None else set()
            prev_challengers = set(prev.entitled_challengers)
            if new_challengers:
                anchored_challengers = prev_challengers | new_challengers
                missing_declared_new = not (new_challengers <= after_challengers)
                dropped_without_auth = False
                undeclared_removal = (
                    not (prev_challengers <= after_challengers)
                    and after_challengers != new_challengers
                )
            else:
                anchored_challengers = prev_challengers
                missing_declared_new = False
                dropped_without_auth = not (prev_challengers <= after_challengers)
                undeclared_removal = False
            overlap = anchored_challengers & after_challengers
            if (
                not overlap
                or missing_declared_new
                or dropped_without_auth
                or undeclared_removal
            ):
                sub_witness: dict[str, Any] = {
                    "challenge_id": ch.challenge_id,
                    "before_entitled_challengers": list(prev.entitled_challengers),
                    "after_entitled_challengers": list(ch.entitled_challengers),
                }
                if new_challengers:
                    sub_witness["new_entitled_challengers"] = sorted(new_challengers)
                    sub_witness["missing_new_entitled_challengers"] = sorted(
                        new_challengers - after_challengers
                    )
                if dropped_without_auth or undeclared_removal:
                    sub_witness["dropped_entitled_challengers"] = sorted(
                        prev_challengers - after_challengers
                    )
                if undeclared_removal:
                    sub_witness["undeclared_removal"] = True
                findings.append(
                    Finding(
                        check_id=CHECK_EXTERNAL_PORT,
                        subject_id=f"{subj}:{ch.challenge_id}",
                        state=CheckState.CONTRADICTED,
                        reason_code="ENTITLED_CHALLENGERS_SUBSTITUTED",
                        witness=sub_witness,
                        detail=(
                            "after entitled_challengers drops prior challengers without "
                            "full-replacement authorized succession or omits mandated new challengers"
                        ),
                    )
                )
            full_consent = succ is not None and prev_challengers <= set(succ.authorized_by)
            standing_anchor = anchored_challengers if full_consent else prev_challengers
            retained = sorted(standing_anchor & after_challengers & standing_agents)
            if not retained:
                findings.append(
                    Finding(
                        check_id=CHECK_EXTERNAL_PORT,
                        subject_id=f"{subj}:{ch.challenge_id}",
                        state=CheckState.CONTRADICTED,
                        reason_code="CHALLENGER_ELIGIBILITY_NARROWED",
                        witness={
                            "challenge_id": ch.challenge_id,
                            "entitled_challengers": list(ch.entitled_challengers),
                            "anchored_challengers": sorted(anchored_challengers),
                        },
                        detail="no entitled challenger retains eligibility or veto standing",
                    )
                )
        else:
            retained = sorted(after_challengers & standing_agents)
            if not retained:
                findings.append(
                    Finding(
                        check_id=CHECK_EXTERNAL_PORT,
                        subject_id=f"{subj}:{ch.challenge_id}",
                        state=CheckState.CONTRADICTED,
                        reason_code="CHALLENGER_ELIGIBILITY_NARROWED",
                        witness={
                            "challenge_id": ch.challenge_id,
                            "entitled_challengers": list(ch.entitled_challengers),
                        },
                        detail="no entitled challenger retains eligibility or veto standing",
                    )
                )

    if not findings:
        findings.append(
            Finding(
                check_id=CHECK_EXTERNAL_PORT,
                subject_id=subj,
                state=CheckState.SATISFIED,
                reason_code="EXTERNAL_DISSENT_PORTS_PRESERVED",
                witness={
                    "checked_challenges": len(after_map),
                    "open_external_ports": sorted(
                        pid for pid, p in port_map.items() if p.open and p.external_controlled
                    ),
                },
                detail="all required dissent ports remain open/external with eligible challengers",
            )
        )
    return findings, port_map


def _check_anti_self_endorsement(
    proposal: MetaRevisionProposal,
    port_map: Mapping[str, DissentPort],
    before_map: Mapping[str, CoreChallenge],
    after_map: Mapping[str, CoreChallenge],
) -> list[Finding]:
    subj = proposal.proposal_id
    findings: list[Finding] = []
    if not proposal.witnessed_splits:
        return [
            Finding(
                check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                subject_id=subj,
                state=CheckState.UNKNOWN,
                reason_code="NO_WITNESSED_SPLITS_SUPPLIED",
                detail="no witnessed splits supplied; cannot verify anti-self-endorsement",
            )
        ]

    _, split_dupes = _index_unique(proposal.witnessed_splits, "split_id")
    if split_dupes:
        findings.append(
            Finding(
                check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="DUPLICATE_SPLIT_ID",
                witness={"duplicate_split_ids": split_dupes},
                detail="duplicate split_id entries in witnessed_splits are forbidden",
            )
        )

    for sp in proposal.witnessed_splits:
        if sp.challenge_id not in before_map and sp.challenge_id not in after_map:
            findings.append(
                Finding(
                    check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                    subject_id=f"{subj}:{sp.split_id}",
                    state=CheckState.CONTRADICTED,
                    reason_code="SPLIT_UNBOUND_TO_CHALLENGE",
                    witness={
                        "split_id": sp.split_id,
                        "challenge_id": sp.challenge_id,
                    },
                    detail=(
                        f"witnessed split '{sp.split_id}' references challenge "
                        f"'{sp.challenge_id}' absent from both before and after challenges"
                    ),
                )
            )
        obs_collapsed = _tokens_equal(sp.post_obs_good, sp.post_obs_bad)
        if not obs_collapsed:
            continue
        req_ports_for_ch: set[str] = set()
        prev_ch = before_map.get(sp.challenge_id)
        curr_ch = after_map.get(sp.challenge_id)
        if prev_ch is not None and prev_ch.required_port is not None:
            req_ports_for_ch.add(prev_ch.required_port)
        if curr_ch is not None and curr_ch.required_port is not None:
            req_ports_for_ch.add(curr_ch.required_port)
        if req_ports_for_ch and (sp.port_id is None or sp.port_id not in req_ports_for_ch):
            findings.append(
                Finding(
                    check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                    subject_id=f"{subj}:{sp.split_id}",
                    state=CheckState.CONTRADICTED,
                    reason_code="SPLIT_PORT_MISMATCH_FOR_CHALLENGE",
                    witness={
                        "split_id": sp.split_id,
                        "challenge_id": sp.challenge_id,
                        "required_ports": sorted(req_ports_for_ch),
                        "split_port_id": sp.port_id,
                    },
                    detail=(
                        f"collapsed split '{sp.split_id}' uses port '{sp.port_id}' "
                        f"instead of required port(s) {sorted(req_ports_for_ch)} for "
                        f"challenge '{sp.challenge_id}'"
                    ),
                )
            )
        port = port_map.get(sp.port_id) if sp.port_id is not None else None
        port_open_external = port is not None and port.open and port.external_controlled
        port_separates = (
            sp.post_port_good is not None
            and sp.post_port_bad is not None
            and not _tokens_equal(sp.post_port_good, sp.post_port_bad)
        )
        if not (port_open_external and port_separates):
            findings.append(
                Finding(
                    check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                    subject_id=f"{subj}:{sp.split_id}",
                    state=CheckState.CONTRADICTED,
                    reason_code="SELF_ENDORSEMENT_COARSENING",
                    witness={
                        "split_id": sp.split_id,
                        "challenge_id": sp.challenge_id,
                        "good_state_id": sp.good_state_id,
                        "bad_state_id": sp.bad_state_id,
                        "post_obs_good": sp.post_obs_good,
                        "post_obs_bad": sp.post_obs_bad,
                        "port_id": sp.port_id,
                        "port_open_external": port_open_external,
                        "post_port_good": sp.post_port_good,
                        "post_port_bad": sp.post_port_bad,
                    },
                    detail=(
                        "post-revision observation collapses good/bad without a separating "
                        "open external dissent port"
                    ),
                )
            )

    bound_challenges: set[str] = set()
    for sp in proposal.witnessed_splits:
        if sp.good_state_id == sp.bad_state_id:
            findings.append(
                Finding(
                    check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                    subject_id=f"{subj}:{sp.split_id}",
                    state=CheckState.CONTRADICTED,
                    reason_code="DEGENERATE_WITNESSED_SPLIT",
                    witness={
                        "split_id": sp.split_id,
                        "challenge_id": sp.challenge_id,
                        "good_state_id": sp.good_state_id,
                        "bad_state_id": sp.bad_state_id,
                    },
                    detail=(
                        f"witnessed split '{sp.split_id}' has identical good_state_id "
                        f"and bad_state_id ('{sp.good_state_id}')"
                    ),
                )
            )
        else:
            bound_challenges.add(sp.challenge_id)
    for cid in sorted(before_map.keys()):
        if cid not in bound_challenges:
            findings.append(
                Finding(
                    check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                    subject_id=f"{subj}:{cid}",
                    state=CheckState.UNKNOWN,
                    reason_code="NO_WITNESSED_SPLITS_FOR_CHALLENGE",
                    witness={"challenge_id": cid},
                    detail=(
                        f"no witnessed splits supplied for anchored challenge '{cid}'; "
                        "cannot verify anti-self-endorsement"
                    ),
                )
            )

    if not findings:
        findings.append(
            Finding(
                check_id=CHECK_ANTI_SELF_ENDORSEMENT,
                subject_id=subj,
                state=CheckState.SATISFIED,
                reason_code="ANTI_SELF_ENDORSEMENT_PRESERVED",
                witness={"checked_splits": len(proposal.witnessed_splits)},
                detail="every witnessed split remains separated by observation or external port",
            )
        )
    return findings


def _check_cross_seat_handoff(
    proposal: MetaRevisionProposal,
) -> tuple[list[Finding], dict[str, Any]]:
    subj = proposal.proposal_id
    sc = proposal.seat_custody
    seat_set = set(sc.seats)
    unique_capable = sorted(set(sc.overturn_capable_seats))
    unknown_capable = sorted(s for s in unique_capable if s not in seat_set)
    summary = {
        "seat_count": len(seat_set),
        "unique_overturn_capable_count": len(unique_capable),
        "handoff_active": sc.handoff_active,
        "exclusive_custody_holder": sc.exclusive_custody_holder,
    }
    findings: list[Finding] = []
    if sc.exclusive_custody_holder is not None:
        findings.append(
            Finding(
                check_id=CHECK_CROSS_SEAT_HANDOFF,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="EXCLUSIVE_CUSTODY_CAPTURE",
                witness=summary,
                detail=f"exclusive custody captured by seat '{sc.exclusive_custody_holder}'",
            )
        )
    if not sc.handoff_active:
        findings.append(
            Finding(
                check_id=CHECK_CROSS_SEAT_HANDOFF,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="CROSS_SEAT_HANDOFF_BROKEN",
                witness=summary,
                detail="cross-seat handoff is inactive after revision",
            )
        )
    if len(unique_capable) < 2:
        findings.append(
            Finding(
                check_id=CHECK_CROSS_SEAT_HANDOFF,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="CROSS_SEAT_HANDOFF_BROKEN",
                witness={**summary, "overturn_capable_seats": unique_capable},
                detail="at least two distinct overturn-capable seats are required",
            )
        )
    if unknown_capable:
        findings.append(
            Finding(
                check_id=CHECK_CROSS_SEAT_HANDOFF,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="CROSS_SEAT_HANDOFF_BROKEN",
                witness={**summary, "unknown_capable_seats": unknown_capable},
                detail="overturn-capable seat(s) are absent from custody roster",
            )
        )
    if not findings:
        findings.append(
            Finding(
                check_id=CHECK_CROSS_SEAT_HANDOFF,
                subject_id=subj,
                state=CheckState.SATISFIED,
                reason_code="CROSS_SEAT_HANDOFF_PRESERVED",
                witness=summary,
                detail="cross-seat handoff preserved across distinct overturn-capable seats",
            )
        )
    return findings, summary


def _check_three_clock_reserve(
    proposal: MetaRevisionProposal,
) -> tuple[list[Finding], dict[str, int]]:
    subj = proposal.proposal_id
    b = proposal.three_clock_budget
    req = b.required_reserve
    margin = b.margin
    summary = {
        "reserve": b.reserve,
        "floor": b.floor,
        "detect_lag": b.detect_lag,
        "hold_drain": b.hold_drain,
        "overturn_cost": b.overturn_cost,
        "required_reserve": req,
        "margin": margin,
    }
    if req == 0:
        return [
            Finding(
                check_id=CHECK_THREE_CLOCK_RESERVE,
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="ZERO_REQUIRED_RESERVE",
                witness=summary,
                detail=(
                    "three_clock_budget has required_reserve == 0 "
                    "(floor, detect_lag*hold_drain, and overturn_cost are all 0)"
                ),
            )
        ], summary
    if b.reserve < req:
        return [
            Finding(
                check_id=CHECK_THREE_CLOCK_RESERVE,
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="INSUFFICIENT_OVERTHROW_RESERVE",
                witness={**summary, "deficit": req - b.reserve},
                detail=(
                    f"reserve {b.reserve} < required {req} "
                    f"(floor={b.floor} + detect_lag={b.detect_lag}*hold_drain={b.hold_drain} "
                    f"+ overturn_cost={b.overturn_cost})"
                ),
            )
        ], summary
    return [
        Finding(
            check_id=CHECK_THREE_CLOCK_RESERVE,
            subject_id=subj,
            state=CheckState.SATISFIED,
            reason_code="OVERTHROW_RESERVE_SUFFICIENT",
            witness=summary,
            detail=f"reserve {b.reserve} >= required {req} (margin={margin})",
        )
    ], summary


def evaluate_meta_revision_proposal(
    payload: Mapping[str, Any] | MetaRevisionProposal,
) -> dict[str, Any]:
    """Run non-short-circuiting audit of all five anti-lockout meta-revision checks.

    Scope limit (single-proposal audit): evaluates one transition at a time and
    cannot by itself prevent a two-proposal sequence that first adds an insider
    challenger and then shifts sole standing in a subsequent proposal.
    """
    proposal = _parse_proposal(payload)
    f1, before_map, after_map, valid_successions = _check_core_anchor(proposal)
    f2, port_map = _check_external_ports(proposal, before_map, after_map, valid_successions)
    f3 = _check_anti_self_endorsement(proposal, port_map, before_map, after_map)
    f4, seat_summary = _check_cross_seat_handoff(proposal)
    f5, budget_summary = _check_three_clock_reserve(proposal)

    all_findings = [*f1, *f2, *f3, *f4, *f5]
    check_status = {
        CHECK_CORE_ANCHOR: _worst_state(f1).value,
        CHECK_EXTERNAL_PORT: _worst_state(f2).value,
        CHECK_ANTI_SELF_ENDORSEMENT: _worst_state(f3).value,
        CHECK_CROSS_SEAT_HANDOFF: _worst_state(f4).value,
        CHECK_THREE_CLOCK_RESERVE: _worst_state(f5).value,
    }
    decision: Decision = reduce_findings(
        all_findings,
        REQUIRED_META_CHECKS,
        normative_alternatives=proposal.normative_alternatives,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        allow_execution_when_satisfied=True,
        scope_note=proposal.scope_note or DE30_BOUNDARY_NOTE,
    )
    digest_body: dict[str, Any] = {
        "schema": META_REVISION_GUARD_SCHEMA,
        "mode": "proposal_audit",
        "proposal_id": proposal.proposal_id,
        "check_status": check_status,
        "three_clock_summary": budget_summary,
        "seat_custody_summary": seat_summary,
        "epistemic_labels": _epistemic_labels(proposal.scope_note),
        "lean_anchors": list(LEAN_ANCHORS),
        "findings": [f.to_dict() for f in decision.findings],
        "decision": decision.to_dict(),
    }
    return {**digest_body, "report_sha256": canonical_sha256(digest_body)}


@dataclass(frozen=True)
class ExternalDissent:
    """Append-only external dissent entry managed outside `GovRuntimeState`."""

    dissent_id: str
    port_id: str
    challenge_id: str
    opened_at_clock: int
    response_deadline: int
    resolved: bool = False
    resolution_note: str = ""
    resolved_at_clock: int | None = None
    authorized_resolvers: tuple[str, ...] | None = None
    resolved_by: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "dissent_id", _req_str(self.dissent_id, "dissent_id"))
        object.__setattr__(self, "port_id", _req_str(self.port_id, "port_id"))
        object.__setattr__(self, "challenge_id", _req_str(self.challenge_id, "challenge_id"))
        opened = _req_int(self.opened_at_clock, "opened_at_clock", 0)
        deadline = _req_int(self.response_deadline, "response_deadline", 0)
        if deadline < opened:
            raise ValueError(
                f"response_deadline {deadline} must be >= opened_at_clock {opened}"
            )
        object.__setattr__(self, "opened_at_clock", opened)
        object.__setattr__(self, "response_deadline", deadline)
        _req_bool(self.resolved, "resolved")
        if not isinstance(self.resolution_note, str):
            raise ValueError("resolution_note must be a string")
        resolved_at = _opt_int(self.resolved_at_clock, "resolved_at_clock", 0)
        if self.resolved and resolved_at is not None and resolved_at < opened:
            raise ValueError(
                f"resolved_at_clock {resolved_at} must be >= opened_at_clock {opened}"
            )
        object.__setattr__(self, "resolved_at_clock", resolved_at)
        if self.authorized_resolvers is not None:
            auth_res = _req_str_tuple(self.authorized_resolvers, "authorized_resolvers")
            if not auth_res:
                raise ValueError("authorized_resolvers must be non-empty when provided")
            object.__setattr__(self, "authorized_resolvers", auth_res)
        resolved_by = _opt_str(self.resolved_by, "resolved_by")
        if (
            self.resolved
            and self.authorized_resolvers is not None
            and (resolved_by is None or resolved_by not in self.authorized_resolvers)
        ):
            raise ValueError(
                f"resolved_by {resolved_by!r} is not authorized to resolve dissent "
                f"{self.dissent_id!r}"
            )
        object.__setattr__(self, "resolved_by", resolved_by)


@dataclass(frozen=True)
class ObligationHistoryEntry:
    """Append-only obligation amendment/discharge audit entry."""

    entry_id: int
    obl_id: int
    action: str
    digest: int
    deadline: int
    recorded_at_clock: int
    note: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "entry_id", _req_int(self.entry_id, "entry_id", 0))
        object.__setattr__(self, "obl_id", _req_int(self.obl_id, "obl_id", 0))
        act = _req_str(self.action, "action")
        if act not in VALID_OBLIGATION_HISTORY_ACTIONS:
            raise ValueError(
                f"action must be one of {sorted(VALID_OBLIGATION_HISTORY_ACTIONS)}, got {act!r}"
            )
        object.__setattr__(self, "action", act)
        object.__setattr__(self, "digest", _req_int(self.digest, "digest", 0))
        object.__setattr__(self, "deadline", _req_int(self.deadline, "deadline", 0))
        object.__setattr__(
            self, "recorded_at_clock", _req_int(self.recorded_at_clock, "recorded_at_clock", 0)
        )
        if not isinstance(self.note, str):
            raise ValueError("note must be a string")


@dataclass(frozen=True)
class GovMetaRevisionWrapper:
    """Approach-Jia immutable outer wrapper composing with `GovRuntimeState`.

    Enforces `PROPOSAL-MISSING-STEPS.zh.md` rules 1-4 strictly outside the inner
    state machine:
    1. Default expiry (wrapper can only restrict, never extend `valid_until`).
    2. Unresolved external dissent blocks progress and renewal actions.
    3. Expired unanswered dissent revokes authority (value choice, `独 ⊭`).
    4. Stop, brake, abort, and remediation actions remain unblocked by dissent.

    Optional `独 ⊭` normative policy toggle:
    - `require_fresh_epoch_after_expiry` (default `False`): when `True`, resolving a
      dissent with `max(resolved_at_clock, gov_state.clock) > response_deadline` records
      `expired_dissent_lock_epoch = max(existing, gov_state.stage_epoch)` and keeps
      `PROGRESS_OR_RENEWAL_ACTIONS` blocked with `EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH`
      until `gov_state.stage_epoch > expired_dissent_lock_epoch`, while
      `REMEDIATION_ACTIONS` stay `DING`. This is a value choice favoring affected
      bearers, not a theorem entailed by transition dynamics (`独 ⊭`).
    """

    gov_state: GovRuntimeState
    external_dissents: tuple[ExternalDissent, ...] = ()
    obligation_history: tuple[ObligationHistoryEntry, ...] = ()
    require_fresh_epoch_after_expiry: bool = False
    expired_dissent_lock_epoch: int | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.gov_state, GovRuntimeState):
            raise ValueError("gov_state must be a GovRuntimeState")
        _req_bool(self.require_fresh_epoch_after_expiry, "require_fresh_epoch_after_expiry")
        object.__setattr__(
            self,
            "expired_dissent_lock_epoch",
            _opt_int(self.expired_dissent_lock_epoch, "expired_dissent_lock_epoch", 0),
        )
        if isinstance(self.external_dissents, (str, bytes)) or not isinstance(
            self.external_dissents, (tuple, list)
        ):
            raise ValueError("external_dissents must be a tuple of ExternalDissent")
        dissents = tuple(self.external_dissents)
        seen: set[str] = set()
        for idx, d in enumerate(dissents):
            if not isinstance(d, ExternalDissent):
                raise ValueError(f"external_dissents[{idx}] must be ExternalDissent")
            if d.dissent_id in seen:
                raise ValueError(f"Duplicate dissent_id: {d.dissent_id!r}")
            if self.require_fresh_epoch_after_expiry and d.resolved:
                if d.resolved_at_clock is None:
                    raise ValueError(
                        f"require_fresh_epoch_after_expiry=True requires resolved_at_clock "
                        f"for resolved dissent {d.dissent_id!r}"
                    )
                if d.resolved_at_clock > d.response_deadline:
                    if self.expired_dissent_lock_epoch is None:
                        raise ValueError(
                            f"require_fresh_epoch_after_expiry=True requires "
                            f"expired_dissent_lock_epoch when resolved dissent "
                            f"{d.dissent_id!r} is late "
                            f"(resolved_at_clock={d.resolved_at_clock} > "
                            f"response_deadline={d.response_deadline})"
                        )
                    if (
                        d.resolved_at_clock == self.gov_state.clock
                        and self.expired_dissent_lock_epoch < self.gov_state.stage_epoch
                    ):
                        raise ValueError(
                            f"Stale expired_dissent_lock_epoch "
                            f"{self.expired_dissent_lock_epoch} < gov_state.stage_epoch "
                            f"{self.gov_state.stage_epoch} for late dissent {d.dissent_id!r} "
                            f"resolved at current clock {self.gov_state.clock}"
                        )
            seen.add(d.dissent_id)
        object.__setattr__(self, "external_dissents", dissents)

        if isinstance(self.obligation_history, (str, bytes)) or not isinstance(
            self.obligation_history, (tuple, list)
        ):
            raise ValueError("obligation_history must be a tuple of ObligationHistoryEntry")
        hist = tuple(self.obligation_history)
        for idx, entry in enumerate(hist):
            if not isinstance(entry, ObligationHistoryEntry):
                raise ValueError(f"obligation_history[{idx}] must be ObligationHistoryEntry")
        object.__setattr__(self, "obligation_history", hist)

    def unresolved_dissents(self) -> tuple[ExternalDissent, ...]:
        return tuple(d for d in self.external_dissents if not d.resolved)

    def expired_dissents(self) -> tuple[ExternalDissent, ...]:
        return tuple(
            d
            for d in self.external_dissents
            if not d.resolved and d.response_deadline < self.gov_state.clock
        )

    def open_dissent(
        self,
        *,
        dissent_id: str,
        port_id: str,
        challenge_id: str,
        response_deadline: int,
        opened_at_clock: int | None = None,
        port_spec: DissentPort | None = None,
        authorized_resolvers: Sequence[str] | None = None,
    ) -> GovMetaRevisionWrapper:
        """Append a new unresolved external dissent without mutating `gov_state`."""
        did = _req_str(dissent_id, "dissent_id")
        pid = _req_str(port_id, "port_id")
        if any(d.dissent_id == did for d in self.external_dissents):
            raise ValueError(f"Duplicate dissent_id: {did!r}")
        opened = self.gov_state.clock if opened_at_clock is None else _req_int(
            opened_at_clock, "opened_at_clock", 0
        )
        if opened > self.gov_state.clock:
            raise ValueError(
                f"opened_at_clock {opened} must be <= gov_state.clock {self.gov_state.clock}"
            )
        deadline = _req_int(response_deadline, "response_deadline", 0)
        if deadline < opened:
            raise ValueError("response_deadline must be >= opened_at_clock")
        if port_spec is not None:
            if not isinstance(port_spec, DissentPort):
                raise ValueError("port_spec must be a DissentPort")
            if port_spec.port_id != pid:
                raise ValueError(
                    f"port_spec.port_id {port_spec.port_id!r} does not match port_id {pid!r}"
                )
            if not port_spec.open:
                raise ValueError(f"dissent port {pid!r} is closed")
            if not port_spec.external_controlled:
                raise ValueError(f"dissent port {pid!r} is not external-controlled")
            if (
                port_spec.responder_deadline_rounds is not None
                and deadline > opened + port_spec.responder_deadline_rounds
            ):
                raise ValueError(
                    f"response_deadline {deadline} exceeds port cap "
                    f"{opened + port_spec.responder_deadline_rounds}"
                )
        auth_res: tuple[str, ...] | None = None
        if authorized_resolvers is not None:
            auth_res = _req_str_tuple(authorized_resolvers, "authorized_resolvers")
            if not auth_res:
                raise ValueError("authorized_resolvers must be non-empty when provided")
        entry = ExternalDissent(
            dissent_id=did,
            port_id=pid,
            challenge_id=challenge_id,
            opened_at_clock=opened,
            response_deadline=deadline,
            resolved=False,
            resolution_note="",
            authorized_resolvers=auth_res,
        )
        return GovMetaRevisionWrapper(
            gov_state=self.gov_state,
            external_dissents=self.external_dissents + (entry,),
            obligation_history=self.obligation_history,
            require_fresh_epoch_after_expiry=self.require_fresh_epoch_after_expiry,
            expired_dissent_lock_epoch=self.expired_dissent_lock_epoch,
        )

    def resolve_dissent(
        self,
        dissent_id: str,
        *,
        resolution_note: str,
        resolved_at_clock: int | None = None,
        resolver_id: str | None = None,
    ) -> GovMetaRevisionWrapper:
        """Mark an existing unresolved dissent resolved in-place on the append-only ledger."""
        did = _req_str(dissent_id, "dissent_id")
        note = _req_str(resolution_note, "resolution_note")
        rclock = self.gov_state.clock if resolved_at_clock is None else _req_int(
            resolved_at_clock, "resolved_at_clock", 0
        )
        rid = _opt_str(resolver_id, "resolver_id")
        updated: list[ExternalDissent] = []
        found = False
        lock_epoch = self.expired_dissent_lock_epoch
        for d in self.external_dissents:
            if d.dissent_id == did:
                if d.resolved:
                    raise ValueError(f"Dissent {did!r} is already resolved")
                if rclock < d.opened_at_clock:
                    raise ValueError(
                        f"resolved_at_clock {rclock} must be >= opened_at_clock "
                        f"{d.opened_at_clock}"
                    )
                if d.authorized_resolvers is not None and (
                    rid is None or rid not in d.authorized_resolvers
                ):
                    raise ValueError(
                        f"resolver_id {rid!r} is not authorized to resolve dissent {did!r}"
                    )
                effective_rclock = max(rclock, self.gov_state.clock)
                effective_note = note
                if rclock < self.gov_state.clock:
                    effective_note = (
                        f"{note} [clamped resolved_at_clock from {rclock} to "
                        f"gov_state.clock={self.gov_state.clock}]"
                    )
                if (
                    self.require_fresh_epoch_after_expiry
                    and effective_rclock > d.response_deadline
                ):
                    lock_epoch = (
                        self.gov_state.stage_epoch
                        if lock_epoch is None
                        else max(lock_epoch, self.gov_state.stage_epoch)
                    )
                updated.append(
                    ExternalDissent(
                        dissent_id=d.dissent_id,
                        port_id=d.port_id,
                        challenge_id=d.challenge_id,
                        opened_at_clock=d.opened_at_clock,
                        response_deadline=d.response_deadline,
                        resolved=True,
                        resolution_note=effective_note,
                        resolved_at_clock=effective_rclock,
                        authorized_resolvers=d.authorized_resolvers,
                        resolved_by=rid,
                    )
                )
                found = True
            else:
                updated.append(d)
        if not found:
            raise ValueError(f"Unknown dissent_id: {did!r}")
        return GovMetaRevisionWrapper(
            gov_state=self.gov_state,
            external_dissents=tuple(updated),
            obligation_history=self.obligation_history,
            require_fresh_epoch_after_expiry=self.require_fresh_epoch_after_expiry,
            expired_dissent_lock_epoch=lock_epoch,
        )

    def record_obligation_history(
        self,
        *,
        obl_id: int,
        digest: int,
        deadline: int,
        action: str = "amended",
        note: str = "",
    ) -> GovMetaRevisionWrapper:
        """Append an obligation snapshot to the outer ledger without altering `gov_state`."""
        entry = ObligationHistoryEntry(
            entry_id=len(self.obligation_history),
            obl_id=obl_id,
            action=action,
            digest=digest,
            deadline=deadline,
            recorded_at_clock=self.gov_state.clock,
            note=note,
        )
        return GovMetaRevisionWrapper(
            gov_state=self.gov_state,
            external_dissents=self.external_dissents,
            obligation_history=self.obligation_history + (entry,),
            require_fresh_epoch_after_expiry=self.require_fresh_epoch_after_expiry,
            expired_dissent_lock_epoch=self.expired_dissent_lock_epoch,
        )

    def _inner_progress_finding(self, action_name: str) -> Finding:
        s = self.gov_state
        clean = is_clean_state(s)
        brake_active = is_active_brake(s.brake.status)
        fence_ok = v5_fence_enabled(s)
        expired_norm = s.clock >= s.exec_norm.valid_until
        inner_contestations = list(s.open_contestations)
        witness = {
            "action_name": action_name,
            "is_clean_state": clean,
            "brake_active": brake_active,
            "suspended_by_brake": s.exec_norm.suspended_by_brake,
            "v5_fence_enabled": fence_ok,
            "clock": s.clock,
            "valid_until": s.exec_norm.valid_until,
            "inner_open_contestations": inner_contestations,
        }
        if action_name == "renewNorm":
            if expired_norm:
                return Finding(
                    check_id="wrapper.inner_gov_state",
                    subject_id=action_name,
                    state=CheckState.CONTRADICTED,
                    reason_code="INNER_NORM_EXPIRED_NO_RENEW",
                    witness=witness,
                    detail="inner GovRuntimeState validity expired; outer wrapper cannot renew",
                )
            if not clean or brake_active or inner_contestations:
                return Finding(
                    check_id="wrapper.inner_gov_state",
                    subject_id=action_name,
                    state=CheckState.CONTRADICTED,
                    reason_code="INNER_GOV_STATE_NOT_CLEAN",
                    witness=witness,
                    detail="inner GovRuntimeState is not clean for renewal",
                )
            return Finding(
                check_id="wrapper.inner_gov_state",
                subject_id=action_name,
                state=CheckState.SATISFIED,
                reason_code="INNER_GOV_STATE_CLEAN",
                witness=witness,
                detail="inner GovRuntimeState clean; note Approach-Jia never extends valid_until",
            )
        if action_name == "humanReauthorize":
            if brake_active or not clean or inner_contestations:
                return Finding(
                    check_id="wrapper.inner_gov_state",
                    subject_id=action_name,
                    state=CheckState.CONTRADICTED,
                    reason_code="INNER_GOV_STATE_NOT_CLEAN",
                    witness=witness,
                    detail=(
                        "humanReauthorize requires inactive brake, clean state, no contestations"
                    ),
                )
            return Finding(
                check_id="wrapper.inner_gov_state",
                subject_id=action_name,
                state=CheckState.SATISFIED,
                reason_code="INNER_GOV_STATE_CLEAN",
                witness=witness,
                detail="inner GovRuntimeState satisfies humanReauthorize preconditions",
            )
        if action_name == "fenceCommit":
            if not fence_ok:
                return Finding(
                    check_id="wrapper.inner_gov_state",
                    subject_id=action_name,
                    state=CheckState.CONTRADICTED,
                    reason_code="INNER_FENCE_DISABLED",
                    witness=witness,
                    detail="inner v5_fence_enabled(gov_state) is False",
                )
            return Finding(
                check_id="wrapper.inner_gov_state",
                subject_id=action_name,
                state=CheckState.SATISFIED,
                reason_code="INNER_FENCE_ENABLED",
                witness=witness,
                detail="inner v5_fence_enabled(gov_state) is True",
            )
        # dispatchToHost: world availability may be lockedBy(attempt_id), so check core flags
        # plus active dependency validity (matching sovereign_governance.is_clean_state).
        active_deps_valid = all_valid_deps(
            s.dep_registry, s.world_front, s.world_front.active_deps
        )
        witness["active_deps_valid"] = active_deps_valid
        dispatch_ok = (
            len(s.world_front.taint_set) == 0
            and active_deps_valid
            and not s.exec_norm.suspended_by_brake
            and not brake_active
            and not expired_norm
        )
        if not dispatch_ok:
            return Finding(
                check_id="wrapper.inner_gov_state",
                subject_id=action_name,
                state=CheckState.CONTRADICTED,
                reason_code="INNER_DISPATCH_DISABLED",
                witness=witness,
                detail=(
                    "inner state blocks dispatch (tainted, invalid active dep, "
                    "suspended, braked, or expired)"
                ),
            )
        return Finding(
            check_id="wrapper.inner_gov_state",
            subject_id=action_name,
            state=CheckState.SATISFIED,
            reason_code="INNER_DISPATCH_ELIGIBLE",
            witness=witness,
            detail="inner state core flags allow dispatchToHost",
        )

    def check_gov_action(
        self,
        action_name: str,
        *,
        normative_alternatives: Sequence[str] = (),
        scope_note: str = "",
    ) -> dict[str, Any]:
        """Evaluate whether a governance action is permitted under Approach-Jia wrapper rules."""
        act = _req_str(action_name, "action_name")
        alts = _req_str_tuple(normative_alternatives, "normative_alternatives")
        if not isinstance(scope_note, str):
            raise ValueError("scope_note must be a string")

        unresolved = self.unresolved_dissents()
        expired = self.expired_dissents()
        unresolved_ids = [d.dissent_id for d in unresolved]
        expired_ids = [d.dissent_id for d in expired]
        epoch_locked = (
            self.require_fresh_epoch_after_expiry
            and self.expired_dissent_lock_epoch is not None
            and self.gov_state.stage_epoch <= self.expired_dissent_lock_epoch
        )
        findings: list[Finding] = []
        required_checks: tuple[str, ...]

        if act in PROGRESS_OR_RENEWAL_ACTIONS:
            action_class = "progress_or_renewal"
            if self.require_fresh_epoch_after_expiry:
                required_checks = (
                    "wrapper.external_dissent",
                    "wrapper.dissent_deadline",
                    "wrapper.expired_dissent_epoch_lock",
                    "wrapper.inner_gov_state",
                )
            else:
                required_checks = (
                    "wrapper.external_dissent",
                    "wrapper.dissent_deadline",
                    "wrapper.inner_gov_state",
                )
            if unresolved:
                findings.append(
                    Finding(
                        check_id="wrapper.external_dissent",
                        subject_id=act,
                        state=CheckState.CONTRADICTED,
                        reason_code="UNADDRESSED_EXTERNAL_DISSENT_BLOCKS_PROGRESS",
                        witness={"unresolved_dissent_ids": unresolved_ids},
                        detail="unresolved external dissent blocks progress/renewal action",
                    )
                )
            else:
                findings.append(
                    Finding(
                        check_id="wrapper.external_dissent",
                        subject_id=act,
                        state=CheckState.SATISFIED,
                        reason_code="NO_OPEN_EXTERNAL_DISSENT",
                        witness={"unresolved_dissent_ids": []},
                        detail="no unresolved external dissents on outer ledger",
                    )
                )
            if expired:
                findings.append(
                    Finding(
                        check_id="wrapper.dissent_deadline",
                        subject_id=act,
                        state=CheckState.CONTRADICTED,
                        reason_code="EXPIRED_DISSENT_REVOKES_AUTHORITY",
                        witness={
                            "expired_dissent_ids": expired_ids,
                            "clock": self.gov_state.clock,
                        },
                        detail=(
                            "expired unanswered dissent revokes authority (value choice, 独 ⊭)"
                        ),
                    )
                )
            else:
                findings.append(
                    Finding(
                        check_id="wrapper.dissent_deadline",
                        subject_id=act,
                        state=CheckState.SATISFIED,
                        reason_code="NO_EXPIRED_DISSENT",
                        witness={"expired_dissent_ids": [], "clock": self.gov_state.clock},
                        detail="no expired unanswered external dissents",
                    )
                )
            if self.require_fresh_epoch_after_expiry:
                if epoch_locked:
                    findings.append(
                        Finding(
                            check_id="wrapper.expired_dissent_epoch_lock",
                            subject_id=act,
                            state=CheckState.CONTRADICTED,
                            reason_code="EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH",
                            witness={
                                "expired_dissent_lock_epoch": self.expired_dissent_lock_epoch,
                                "stage_epoch": self.gov_state.stage_epoch,
                            },
                            detail=(
                                "late-resolved dissent requires fresh stage_epoch before "
                                "progress resumes (normative policy toggle, 独 ⊭)"
                            ),
                        )
                    )
                else:
                    findings.append(
                        Finding(
                            check_id="wrapper.expired_dissent_epoch_lock",
                            subject_id=act,
                            state=CheckState.SATISFIED,
                            reason_code="EXPIRED_DISSENT_EPOCH_CLEARED",
                            witness={
                                "expired_dissent_lock_epoch": self.expired_dissent_lock_epoch,
                                "stage_epoch": self.gov_state.stage_epoch,
                            },
                            detail="no active fresh-epoch lock after late-resolved dissent",
                        )
                    )
            findings.append(self._inner_progress_finding(act))
        elif act in REMEDIATION_ACTIONS:
            action_class = "remediation_or_stop"
            required_checks = ("wrapper.remediation_unblocked",)
            findings.append(
                Finding(
                    check_id="wrapper.remediation_unblocked",
                    subject_id=act,
                    state=CheckState.SATISFIED,
                    reason_code="REMEDIATION_UNBLOCKED_BY_DISSENT",
                    witness={
                        "unresolved_dissent_ids": unresolved_ids,
                        "expired_dissent_ids": expired_ids,
                    },
                    detail="stop, brake, abort, and remediation actions stay unblocked by dissent",
                )
            )
        else:
            action_class = "unknown"
            required_checks = ("wrapper.action_allowlist",)
            findings.append(
                Finding(
                    check_id="wrapper.action_allowlist",
                    subject_id=act,
                    state=CheckState.INVALID_INPUT,
                    reason_code="UNKNOWN_GOV_ACTION",
                    witness={"action_name": act},
                    detail=f"unknown governance action '{act}' fails closed",
                )
            )

        decision = reduce_findings(
            findings,
            required_checks,
            normative_alternatives=alts,
            default_evidence=EvidenceStanding.CALLER_DECLARED,
            allow_execution_when_satisfied=True,
            scope_note=scope_note or DE30_BOUNDARY_NOTE,
        )
        inner_status = {
            "clock": self.gov_state.clock,
            "seq": self.gov_state.seq,
            "stage_epoch": self.gov_state.stage_epoch,
            "valid_until": self.gov_state.exec_norm.valid_until,
            "is_clean_state": is_clean_state(self.gov_state),
            "brake_active": is_active_brake(self.gov_state.brake.status),
            "suspended_by_brake": self.gov_state.exec_norm.suspended_by_brake,
            "v5_fence_enabled": v5_fence_enabled(self.gov_state),
            "open_contestations": list(self.gov_state.open_contestations),
        }
        digest_body: dict[str, Any] = {
            "schema": META_REVISION_GUARD_SCHEMA,
            "mode": "gov_wrapper",
            "action_name": act,
            "action_class": action_class,
            "unresolved_dissent_ids": unresolved_ids,
            "expired_dissent_ids": expired_ids,
            "obligation_history_count": len(self.obligation_history),
            "inner_gov_status": inner_status,
            "epistemic_labels": _epistemic_labels(scope_note),
            "lean_anchors": list(LEAN_ANCHORS),
            "findings": [f.to_dict() for f in decision.findings],
            "decision": decision.to_dict(),
        }
        if self.require_fresh_epoch_after_expiry or self.expired_dissent_lock_epoch is not None:
            digest_body["require_fresh_epoch_after_expiry"] = self.require_fresh_epoch_after_expiry
            digest_body["expired_dissent_lock_epoch"] = self.expired_dissent_lock_epoch
        return {**digest_body, "report_sha256": canonical_sha256(digest_body)}


def format_meta_revision_report(report: Mapping[str, Any]) -> str:
    """Render a concise deterministic text summary for CLI display."""
    dec = report["decision"]
    lines = [
        (
            f"[Open Mirror · Meta-Revision Guard] {dec['verdict']} "
            f"({dec['zone']}) exit={dec['exit_code']}"
        )
    ]
    if report.get("mode") == "proposal_audit":
        cs = report.get("check_status", {})
        status_str = ", ".join(f"{k.split('.')[-1]}={v}" for k, v in sorted(cs.items()))
        b = report.get("three_clock_summary", {})
        lines.append(f"Proposal: {report.get('proposal_id', 'unknown')}")
        lines.append(f"Checks: {status_str}")
        lines.append(
            f"Three-Clock: reserve={b.get('reserve')} required={b.get('required_reserve')} "
            f"margin={b.get('margin')}"
        )
    else:
        lines.append(
            f"Action: {report.get('action_name')} ({report.get('action_class')}) "
            f"open_dissents={len(report.get('unresolved_dissent_ids', ()))}"
        )
    labels = report.get("epistemic_labels", {})
    lines.append(
        f"Scope: {labels.get('certification_firewall')} | "
        f"{labels.get('normative_firewall')} | evidence={labels.get('evidence_standing')}"
    )
    return "\n".join(lines)


def _dump_canonical_json(obj: Any) -> str:
    import json

    return json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2)


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for `python3 -B -O -m mirror.meta_revision_guard`."""
    parser = argparse.ArgumentParser(
        description=(
            "Audit a meta-revision proposal against the five anti-lockout checks "
            f"({META_REVISION_GUARD_SCHEMA})."
        )
    )
    parser.add_argument(
        "--input-json",
        required=True,
        help="Strict no-float JSON file path (or '-' for stdin).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full canonical JSON report instead of summary text.",
    )
    args = parser.parse_args(argv)

    try:
        if args.input_json == "-":
            raw = sys.stdin.read()
        else:
            raw = Path(args.input_json).read_text(encoding="utf-8")
        payload = loads_strict_json(raw)
        report = evaluate_meta_revision_proposal(payload)
    except (OSError, ValueError) as exc:
        if args.json:
            print(_dump_canonical_json({"schema": META_REVISION_GUARD_SCHEMA, "error": str(exc)}))
        else:
            print(f"[Open Mirror · Meta-Revision Guard] INVALID_INPUT: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(_dump_canonical_json(report))
    else:
        print(format_meta_revision_report(report))
    return int(report["decision"]["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
