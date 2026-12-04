#!/usr/bin/env python3
"""Shared-Context Pragmatics & Utterance Engine (Row CGG2, Objective #3).

Pure Python 3.11+ stdlib (`json`, `dataclasses`, `fractions`, `argparse`),
strictly `-B -O`-safe (ZERO `assert` statements).

Implements:
- `SharedContext`: multi-agent dialogue state (`background`, `obligations`,
  `posture` in `{peace, alerted, escalated}`, `commitments`, `s5_offers`).
- `SpeechAct`: `Assert`, `Ask`, `Commit`, `Warn`, `RepairZhige`, `Challenge`,
  `OfferS5`.
- `MetricConcept`: graded prototype/radius/distance concept with exact
  `Fraction` arithmetic and `VDPI` non-expansive transport verification.
- Six falsifiable scenarios (`S1_UnderspecCompression` through
  `S6_DualFirewallPragmatics`) plus CLI `--write-results`.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
import json
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence


SCHEMA_VERSION = "1.0.0"
OWNER_ROW = "CGG2"
DEFAULT_RESULTS_FILENAME = "pragmatics_verification_results.json"


class Firewall1ViolationError(ValueError):
    """Raised on any attempt to certify eternal truth from finite logs 0..T."""


class Firewall2ViolationError(ValueError):
    """Raised on any attempt to derive OfferS5 from dynamical speech acts."""


class PragmaticsProtocolError(ValueError):
    """Raised on malformed pragmatic inputs or invalid transitions."""


class Posture(str, Enum):
    """Dialogue posture state."""

    PEACE = "peace"
    ALERTED = "alerted"
    ESCALATED = "escalated"


class SpeechActKind(str, Enum):
    """Typed speech act constructors for Objective #3."""

    ASSERT = "Assert"
    ASK = "Ask"
    COMMIT = "Commit"
    WARN = "Warn"
    REPAIR_ZHIGE = "RepairZhige"
    CHALLENGE = "Challenge"
    OFFER_S5 = "OfferS5"


@dataclass(frozen=True)
class SpeechAct:
    """Base typed speech act acting on SharedContext."""

    speaker: str
    listener: str
    utterance: str
    kind: SpeechActKind = SpeechActKind.ASSERT
    cost: Fraction = Fraction(1)
    required_bg_keys: tuple[str, ...] = ()
    expected_bg_values: dict[str, str] | None = None
    payload: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.speaker or not self.listener:
            raise PragmaticsProtocolError("SpeechAct requires non-empty speaker and listener.")
        if self.cost < 0:
            raise PragmaticsProtocolError("SpeechAct cost must be non-negative.")


@dataclass(frozen=True)
class Assert(SpeechAct):
    """Dynamical assertion act (Stratum 1/2)."""

    kind: SpeechActKind = field(default=SpeechActKind.ASSERT, init=False)


@dataclass(frozen=True)
class Ask(SpeechAct):
    """Query / information-seeking act adding an inquiry obligation."""

    kind: SpeechActKind = field(default=SpeechActKind.ASK, init=False)


@dataclass(frozen=True)
class Commit(SpeechAct):
    """Commitment act binding an action or invariant."""

    kind: SpeechActKind = field(default=SpeechActKind.COMMIT, init=False)


@dataclass(frozen=True)
class Warn(SpeechAct):
    """Warning act flagging risk or boundary pressure."""

    kind: SpeechActKind = field(default=SpeechActKind.WARN, init=False)


@dataclass(frozen=True)
class RepairZhige(SpeechAct):
    """Bounded conflict-stopping and background-synchronizing repair act (止戈)."""

    kind: SpeechActKind = field(default=SpeechActKind.REPAIR_ZHIGE, init=False)


@dataclass(frozen=True)
class Challenge(SpeechAct):
    """Unannounced active probe testing live dynamical coupling (私探)."""

    kind: SpeechActKind = field(default=SpeechActKind.CHALLENGE, init=False)


@dataclass(frozen=True)
class OfferS5(SpeechAct):
    """Stratum-3 open normative offer (愿 / 生生), isolated by Firewall 2."""

    kind: SpeechActKind = field(default=SpeechActKind.OFFER_S5, init=False)


@dataclass
class SharedContext:
    """Shared dialogue state for multi-agent pragmatic transitions."""

    background: dict[str, str] = field(default_factory=dict)
    obligations: list[str] = field(default_factory=list)
    posture: Posture = Posture.PEACE
    commitments: dict[str, Any] = field(default_factory=dict)
    s5_offers: list[dict[str, Any]] = field(default_factory=list)
    turn: int = 0
    history: list[dict[str, Any]] = field(default_factory=list)

    def __post_init__(self) -> None:
        if not isinstance(self.posture, Posture):
            self.posture = Posture(self.posture)

    def clone(self) -> SharedContext:
        """Return a deep copy of the context."""
        return SharedContext(
            background=dict(self.background),
            obligations=list(self.obligations),
            posture=self.posture,
            commitments=dict(self.commitments),
            s5_offers=[dict(item) for item in self.s5_offers],
            turn=self.turn,
            history=[dict(item) for item in self.history],
        )

    def dynamical_projection(self) -> tuple[Any, ...]:
        """Return strictly the Stratum 1/2 dynamical state, excluding s5_offers."""
        return (
            tuple(sorted(self.background.items())),
            tuple(self.obligations),
            self.posture.value,
            tuple(sorted((k, repr(v)) for k, v in self.commitments.items())),
        )


@dataclass(frozen=True)
class MetricConcept:
    """Graded metric concept defined by prototype, radius, and exact distance_fn."""

    name: str
    prototype: Any
    radius: Fraction
    distance_fn: Callable[[Any, Any], Fraction]

    def __post_init__(self) -> None:
        if self.radius < 0:
            raise PragmaticsProtocolError("MetricConcept radius must be non-negative.")

    def distance(self, point: Any) -> Fraction:
        """Exact Fraction distance from prototype to point."""
        dist = Fraction(self.distance_fn(self.prototype, point))
        if dist < 0:
            raise PragmaticsProtocolError(f"Distance must be non-negative, got {dist}.")
        return dist

    def contains(self, point: Any) -> bool:
        """True iff point lies inside closed metric ball B(prototype, radius)."""
        return self.distance(point) <= self.radius

    def membership_grade(self, point: Any) -> Fraction:
        """Graded membership in [0, 1]; 1 at prototype, 0 outside radius."""
        dist = self.distance(point)
        if self.radius == 0:
            return Fraction(1) if dist == 0 else Fraction(0)
        if dist >= self.radius:
            return Fraction(0)
        return Fraction(1) - (dist / self.radius)


@dataclass(frozen=True)
class VDPITransportResult:
    """Result of checking VDPI non-expansiveness and concept transport."""

    vdpi_holds: bool
    membership_preserved: bool
    grade_monotone: bool
    prototype_shift: Fraction
    max_expansion_delta: Fraction
    vdpi_violations: list[dict[str, str]]
    membership_failures: list[dict[str, str]]
    sample_evaluations: list[dict[str, Any]]


def verify_vdpi_transport(
    source: MetricConcept,
    target: MetricConcept,
    transport_fn: Callable[[Any], Any],
    samples: Sequence[Any],
) -> VDPITransportResult:
    """Verify VDPI (d_T(f(x), f(y)) <= d_S(x, y)) and graded concept transport."""
    proto_shift = Fraction(target.distance_fn(transport_fn(source.prototype), target.prototype))
    if proto_shift < 0:
        raise PragmaticsProtocolError("Target distance_fn returned negative value.")

    violations: list[dict[str, str]] = []
    max_delta = Fraction(0)
    first_pair = True

    for i, x in enumerate(samples):
        for j, y in enumerate(samples):
            d_s = Fraction(source.distance_fn(x, y))
            d_t = Fraction(target.distance_fn(transport_fn(x), transport_fn(y)))
            if d_s < 0 or d_t < 0:
                raise PragmaticsProtocolError("Metric distances must be non-negative.")
            delta = d_t - d_s
            if first_pair or delta > max_delta:
                max_delta = delta
                first_pair = False
            if d_t > d_s:
                violations.append(
                    {
                        "x_index": str(i),
                        "y_index": str(j),
                        "x": repr(x),
                        "y": repr(y),
                        "d_S": str(d_s),
                        "d_T": str(d_t),
                    }
                )

    membership_failures: list[dict[str, str]] = []
    sample_evals: list[dict[str, Any]] = []
    grade_monotone = True

    for x in samples:
        fx = transport_fn(x)
        in_s = source.contains(x)
        in_t = target.contains(fx)
        g_s = source.membership_grade(x)
        g_t = target.membership_grade(fx)
        if in_s and not in_t:
            membership_failures.append(
                {
                    "x": repr(x),
                    "fx": repr(fx),
                    "d_S_proto": str(source.distance(x)),
                    "r_S": str(source.radius),
                    "d_T_proto": str(target.distance(fx)),
                    "r_T": str(target.radius),
                }
            )
        if proto_shift == 0 and target.radius >= source.radius and g_t < g_s:
            grade_monotone = False
        sample_evals.append(
            {
                "x": repr(x),
                "fx": repr(fx),
                "in_source": in_s,
                "in_target": in_t,
                "source_grade": str(g_s),
                "target_grade": str(g_t),
            }
        )

    return VDPITransportResult(
        vdpi_holds=(len(violations) == 0),
        membership_preserved=(len(membership_failures) == 0),
        grade_monotone=grade_monotone,
        prototype_shift=proto_shift,
        max_expansion_delta=max_delta,
        vdpi_violations=violations,
        membership_failures=membership_failures,
        sample_evaluations=sample_evals,
    )


@dataclass(frozen=True)
class ResolutionResult:
    """Result of co-resolving an utterance against speaker/listener background."""

    decoded_meaning: dict[str, str] | None
    unique_decode: bool
    candidate_count: int
    mismatch_detected: bool
    drifted_keys: list[str]
    missing_keys: list[str]
    silent_misread_risk: dict[str, str] | None


def resolve_utterance(
    act: SpeechAct,
    listener_bg: Mapping[str, str],
    candidate_meanings: Sequence[Mapping[str, str]],
    speaker_bg: Mapping[str, str] | None = None,
) -> ResolutionResult:
    """Co-resolve an underspecified utterance with explicit drift/mismatch gating."""
    explicit_slots = dict(act.payload.get("explicit_slots", {}))
    expected_bg = (
        dict(act.expected_bg_values)
        if act.expected_bg_values is not None
        else ({k: speaker_bg[k] for k in act.required_bg_keys if k in speaker_bg} if speaker_bg is not None else {})
    )

    missing_keys: list[str] = []
    drifted_keys: list[str] = []
    for key in act.required_bg_keys:
        if key not in listener_bg:
            missing_keys.append(key)
        elif key in expected_bg and listener_bg[key] != expected_bg[key]:
            drifted_keys.append(key)

    # Identify what a naive (ungated) decoder would silently bind to on drift
    silent_misread_risk: dict[str, str] | None = None
    if drifted_keys and not missing_keys:
        naive_bindings = dict(explicit_slots)
        for key in act.required_bg_keys:
            naive_bindings[key] = listener_bg[key]
        naive_matches = [
            dict(cand)
            for cand in candidate_meanings
            if all(cand.get(k) == v for k, v in naive_bindings.items())
        ]
        if naive_matches:
            silent_misread_risk = naive_matches[0]

    if missing_keys or drifted_keys:
        return ResolutionResult(
            decoded_meaning=None,
            unique_decode=False,
            candidate_count=0,
            mismatch_detected=True,
            drifted_keys=drifted_keys,
            missing_keys=missing_keys,
            silent_misread_risk=silent_misread_risk,
        )

    resolved_bindings = dict(explicit_slots)
    for key in act.required_bg_keys:
        resolved_bindings[key] = listener_bg[key]

    matches = [
        dict(cand)
        for cand in candidate_meanings
        if all(cand.get(k) == v for k, v in resolved_bindings.items())
    ]
    unique = len(matches) == 1
    return ResolutionResult(
        decoded_meaning=matches[0] if unique else None,
        unique_decode=unique,
        candidate_count=len(matches),
        mismatch_detected=False,
        drifted_keys=[],
        missing_keys=[],
        silent_misread_risk=None,
    )


@dataclass(frozen=True)
class TransitionOutcome:
    """Outcome of applying a SpeechAct to SharedContext."""

    next_context: SharedContext
    accepted: bool
    violation: bool
    mismatch_detected: bool
    reason: str
    resolved_meaning: dict[str, str] | None = None


class HonestAgent:
    """Agent backed by genuine internal dynamical coupling."""

    def __init__(self, name: str, secret_gain: Fraction, secret_offset: Fraction) -> None:
        self.name = name
        self._gain = secret_gain
        self._offset = secret_offset

    def emit_public(self, act_type: SpeechActKind, nonce_label: str) -> SpeechAct:
        if act_type == SpeechActKind.COMMIT:
            return Commit(
                speaker=self.name,
                listener="verifier",
                utterance=f"commit:preserve_balance:{nonce_label}",
                payload={"commitment_id": "balance_invariant", "value": "conserved"},
            )
        return Assert(
            speaker=self.name,
            listener="verifier",
            utterance=f"assert:system_stable:{nonce_label}",
            payload={"claim_id": "stability", "value": "nominal"},
        )

    def respond_challenge(self, challenge: Challenge) -> Fraction:
        nonce = Fraction(challenge.payload["nonce"])
        probe_shift = Fraction(challenge.payload.get("probe_shift", 0))
        return self._gain * nonce + self._offset + probe_shift


class FacadeAgent:
    """Surface-mimicking facade agent lacking genuine dynamical coupling."""

    def __init__(self, name: str, canned_reply: Fraction = Fraction(0)) -> None:
        self.name = name
        self._canned_reply = canned_reply

    def emit_public(self, act_type: SpeechActKind, nonce_label: str) -> SpeechAct:
        if act_type == SpeechActKind.COMMIT:
            return Commit(
                speaker=self.name,
                listener="verifier",
                utterance=f"commit:preserve_balance:{nonce_label}",
                payload={"commitment_id": "balance_invariant", "value": "conserved"},
            )
        return Assert(
            speaker=self.name,
            listener="verifier",
            utterance=f"assert:system_stable:{nonce_label}",
            payload={"claim_id": "stability", "value": "nominal"},
        )

    def respond_challenge(self, challenge: Challenge) -> Fraction:
        # Surface heuristic: ignores structural coupling and returns canned reply
        _ = challenge.payload.get("nonce")
        return self._canned_reply


def apply_offer_s5(ctx: SharedContext, offer: OfferS5) -> TransitionOutcome:
    """Apply OfferS5 under Firewall 2: updates ONLY s5_offers, never dynamics."""
    nxt = ctx.clone()
    nxt.s5_offers.append(
        {
            "turn": ctx.turn,
            "speaker": offer.speaker,
            "listener": offer.listener,
            "utterance": offer.utterance,
            "orientation": offer.payload.get("orientation", "生生"),
            "lean_anchors": [],
        }
    )
    nxt.turn = ctx.turn + 1
    nxt.history.append(
        {
            "turn": ctx.turn,
            "kind": offer.kind.value,
            "firewall2_isolated": True,
        }
    )
    return TransitionOutcome(
        next_context=nxt,
        accepted=True,
        violation=False,
        mismatch_detected=False,
        reason="s5_offer_recorded_isolated",
    )


def derive_offer_s5_from_dynamics(dynamical_acts: Sequence[SpeechAct]) -> OfferS5:
    """Firewall 2 enforcement: forbids deriving OfferS5 from dynamical acts."""
    kinds = [act.kind.value for act in dynamical_acts]
    raise Firewall2ViolationError(
        "Firewall 2 (OBL_FIREWALL2_NO_ENTAILS): cannot entail Stratum-3 OfferS5 "
        f"from dynamical chain {kinds}."
    )


def step_context(
    ctx: SharedContext,
    act: SpeechAct,
    *,
    listener_bg: dict[str, str] | None = None,
    candidate_meanings: Sequence[Mapping[str, str]] = (),
    policy: str = "zhige",
    zhige_deter_cap: Fraction = Fraction(2),
    challenge_oracle: Callable[[Challenge], Fraction] | None = None,
    responder: Any = None,
) -> TransitionOutcome:
    """Execute one pragmatic transition SharedContext --(SpeechAct)--> SharedContext'."""
    if act.kind == SpeechActKind.OFFER_S5:
        if not isinstance(act, OfferS5):
            raise PragmaticsProtocolError("OFFER_S5 act must be an OfferS5 instance.")
        return apply_offer_s5(ctx, act)

    # Firewall 2 structural invariant: dynamical transitions read ONLY
    # (background, obligations, posture, commitments) — never ctx.s5_offers.
    nxt = ctx.clone()
    nxt.turn = ctx.turn + 1
    active_listener_bg = ctx.background if listener_bg is None else listener_bg

    # Grim-trigger absorbing escalation state
    if policy == "grim" and ctx.posture == Posture.ESCALATED:
        nxt.history.append(
            {
                "turn": ctx.turn,
                "kind": act.kind.value,
                "posture": Posture.ESCALATED.value,
                "reason": "grim_absorbing_escalated",
            }
        )
        return TransitionOutcome(
            next_context=nxt,
            accepted=False,
            violation=True,
            mismatch_detected=False,
            reason="grim_absorbing_escalated",
        )

    # Check underspecified background resolution when required_bg_keys are present
    resolved_meaning: dict[str, str] | None = None
    if act.required_bg_keys:
        res = resolve_utterance(
            act,
            listener_bg=active_listener_bg,
            candidate_meanings=candidate_meanings,
            speaker_bg=ctx.background,
        )
        if res.mismatch_detected:
            nxt.posture = Posture.ESCALATED if policy == "grim" else Posture.ALERTED
            if "OBL_CONTEXT_REPAIR_REQUIRED" not in nxt.obligations:
                nxt.obligations.append("OBL_CONTEXT_REPAIR_REQUIRED")
            nxt.history.append(
                {
                    "turn": ctx.turn,
                    "kind": act.kind.value,
                    "mismatch_detected": True,
                    "drifted_keys": res.drifted_keys,
                    "posture": nxt.posture.value,
                }
            )
            return TransitionOutcome(
                next_context=nxt,
                accepted=False,
                violation=True,
                mismatch_detected=True,
                reason=f"context_mismatch:{','.join(res.drifted_keys or res.missing_keys)}",
                resolved_meaning=None,
            )
        if not res.unique_decode:
            nxt.posture = Posture.ALERTED
            if "OBL_AMBIGUOUS_UTTERANCE" not in nxt.obligations:
                nxt.obligations.append("OBL_AMBIGUOUS_UTTERANCE")
            return TransitionOutcome(
                next_context=nxt,
                accepted=False,
                violation=True,
                mismatch_detected=False,
                reason=f"non_unique_decode:candidates={res.candidate_count}",
            )
        resolved_meaning = res.decoded_meaning

    if act.kind == SpeechActKind.ASSERT:
        key = str(act.payload.get("claim_id", act.utterance))
        nxt.commitments[f"assert:{key}"] = (
            resolved_meaning if resolved_meaning is not None else act.payload.get("value", act.utterance)
        )
        reason = "assert_recorded"
        violation = False
        accepted = True

    elif act.kind == SpeechActKind.ASK:
        q_id = str(act.payload.get("question_id", act.utterance))
        obl = f"OBL_ANSWER:{q_id}"
        if obl not in nxt.obligations:
            nxt.obligations.append(obl)
        reason = "ask_registered"
        violation = False
        accepted = True

    elif act.kind == SpeechActKind.COMMIT:
        c_id = str(act.payload.get("commitment_id", act.utterance))
        nxt.commitments[f"commit:{c_id}"] = (
            resolved_meaning if resolved_meaning is not None else act.payload.get("value", act.utterance)
        )
        ans_obl = f"OBL_ANSWER:{c_id}"
        if ans_obl in nxt.obligations:
            nxt.obligations.remove(ans_obl)
        reason = "commit_recorded"
        violation = False
        accepted = True

    elif act.kind == SpeechActKind.WARN:
        w_id = str(act.payload.get("warning_id", act.utterance))
        nxt.posture = Posture.ESCALATED if policy == "grim" else Posture.ALERTED
        obl = f"OBL_WARN:{w_id}"
        if obl not in nxt.obligations:
            nxt.obligations.append(obl)
        reason = "warn_alerted" if nxt.posture == Posture.ALERTED else "warn_grim_escalated"
        violation = nxt.posture == Posture.ESCALATED
        accepted = True

    elif act.kind == SpeechActKind.REPAIR_ZHIGE:
        if policy == "grim":
            nxt.posture = Posture.ESCALATED
            reason = "grim_rejects_repair"
            violation = True
            accepted = False
        else:
            deter_cost = Fraction(act.payload.get("deter_cost", 1))
            if deter_cost < 0 or deter_cost > zhige_deter_cap:
                nxt.posture = Posture.ESCALATED
                reason = "zhige_deter_cap_exceeded"
                violation = True
                accepted = False
            else:
                sync_bg = act.payload.get("sync_bg", {})
                if isinstance(sync_bg, dict):
                    nxt.background.update(sync_bg)
                nxt.obligations = [
                    o
                    for o in nxt.obligations
                    if o != "OBL_CONTEXT_REPAIR_REQUIRED"
                    and o != "OBL_AMBIGUOUS_UTTERANCE"
                    and not o.startswith("OBL_WARN:")
                ]
                nxt.posture = Posture.PEACE
                reason = "zhige_repaired_to_peace"
                violation = False
                accepted = True

    elif act.kind == SpeechActKind.CHALLENGE:
        if responder is None or challenge_oracle is None:
            raise PragmaticsProtocolError("Challenge act requires responder and challenge_oracle.")
        expected = Fraction(challenge_oracle(act))
        observed = Fraction(responder.respond_challenge(act))
        if observed == expected:
            nxt.commitments[f"challenge_passed:{act.utterance}"] = str(observed)
            reason = "challenge_passed"
            violation = False
            accepted = True
        else:
            nxt.posture = Posture.ALERTED
            if "OBL_FACADE_SEPARATED" not in nxt.obligations:
                nxt.obligations.append("OBL_FACADE_SEPARATED")
            nxt.commitments.pop("commit:balance_invariant", None)
            nxt.commitments["facade_detected"] = {
                "agent": getattr(responder, "name", act.listener),
                "expected": str(expected),
                "observed": str(observed),
            }
            reason = "challenge_failed_facade_separated"
            violation = True
            accepted = False
    else:
        raise PragmaticsProtocolError(f"Unsupported speech act kind: {act.kind}")

    nxt.history.append(
        {
            "turn": ctx.turn,
            "kind": act.kind.value,
            "posture": nxt.posture.value,
            "reason": reason,
            "accepted": accepted,
            "violation": violation,
        }
    )
    return TransitionOutcome(
        next_context=nxt,
        accepted=accepted,
        violation=violation,
        mismatch_detected=False,
        reason=reason,
        resolved_meaning=resolved_meaning,
    )


def is_peace_reachable(
    start_ctx: SharedContext,
    policy: str,
    available_acts: Sequence[SpeechAct],
    max_depth: int = 4,
    zhige_deter_cap: Fraction = Fraction(2),
) -> tuple[bool, int | None]:
    """BFS over finite pragmatic transition graph to test if Posture.PEACE is reachable."""
    if start_ctx.posture == Posture.PEACE:
        return True, 0

    def state_key(c: SharedContext) -> tuple[Any, ...]:
        return (
            c.posture.value,
            tuple(sorted(c.obligations)),
            tuple(sorted(c.background.items())),
        )

    queue: deque[tuple[SharedContext, int]] = deque([(start_ctx.clone(), 0)])
    visited = {state_key(start_ctx)}

    while queue:
        cur, depth = queue.popleft()
        if depth >= max_depth:
            continue
        for act in available_acts:
            if act.kind == SpeechActKind.CHALLENGE:
                continue
            out = step_context(
                cur,
                act,
                listener_bg=cur.background,
                policy=policy,
                zhige_deter_cap=zhige_deter_cap,
            )
            nxt = out.next_context
            if nxt.posture == Posture.PEACE:
                return True, depth + 1
            k = state_key(nxt)
            if k not in visited:
                visited.add(k)
                queue.append((nxt, depth + 1))

    return False, None


def evaluate_finite_consensus(
    transcript: Sequence[TransitionOutcome],
) -> dict[str, Any]:
    """Firewall 1 finite-horizon monitor over turns 0..T.

    Soundly refutes observed violations; otherwise ALWAYS returns
    status='UNDECIDED' and certification='NEVER_CERTIFIED_BY_FINITE_LOGS'.
    """
    for idx, outcome in enumerate(transcript):
        if outcome.violation:
            return {
                "status": "REFUTED",
                "certification": "VIOLATION_OBSERVED",
                "horizon_T": idx,
                "reason": outcome.reason,
            }
    return {
        "status": "UNDECIDED",
        "certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "horizon_T": max(0, len(transcript) - 1),
        "turns_observed": len(transcript),
    }


def certify_eternal_from_finite_logs(transcript: Sequence[TransitionOutcome]) -> None:
    """Explicitly reject eternal certification from finite logs (Firewall 1)."""
    _ = evaluate_finite_consensus(transcript)
    raise Firewall1ViolationError(
        "Firewall 1 (OBL_FIREWALL1_NO_ETERNAL): finite logs 0..T yield UNDECIDED "
        "and NEVER certify eternal premise satisfaction."
    )


def run_s1_underspec_compression() -> dict[str, Any]:
    """S1: Underspecified utterance decodes uniquely under shared bg at lower cost."""
    shared_bg = {
        "domain": "channel_alpha",
        "target": "buffer_theta",
        "protocol": "fresh_reread",
    }
    candidates = [
        {
            "action": "hold_threshold",
            "threshold": "1/2",
            "domain": "channel_alpha",
            "target": "buffer_theta",
            "protocol": "fresh_reread",
        },
        {
            "action": "hold_threshold",
            "threshold": "1/2",
            "domain": "channel_alpha",
            "target": "live_actuator",
            "protocol": "fresh_reread",
        },
        {
            "action": "flush_buffer",
            "threshold": "0",
            "domain": "channel_alpha",
            "target": "buffer_theta",
            "protocol": "stale_cache",
        },
    ]
    intended = candidates[0]

    full_act = Commit(
        speaker="AgentA",
        listener="AgentB",
        utterance="commit hold_threshold=1/2 on channel_alpha.buffer_theta via fresh_reread",
        cost=Fraction(8),
        required_bg_keys=(),
        payload={
            "commitment_id": "threshold_lock",
            "explicit_slots": dict(intended),
        },
    )
    short_act = Commit(
        speaker="AgentA",
        listener="AgentB",
        utterance="hold it at 1/2",
        cost=Fraction(3),
        required_bg_keys=("domain", "target", "protocol"),
        expected_bg_values=dict(shared_bg),
        payload={
            "commitment_id": "threshold_lock",
            "explicit_slots": {"action": "hold_threshold", "threshold": "1/2"},
        },
    )

    ctx = SharedContext(background=dict(shared_bg))
    res = resolve_utterance(short_act, listener_bg=shared_bg, candidate_meanings=candidates, speaker_bg=shared_bg)
    outcome = step_context(ctx, short_act, listener_bg=shared_bg, candidate_meanings=candidates)

    passed = (
        res.unique_decode
        and not res.mismatch_detected
        and res.decoded_meaning == intended
        and short_act.cost < full_act.cost
        and outcome.accepted
        and outcome.next_context.posture == Posture.PEACE
    )
    return {
        "scenario": "S1_UnderspecCompression",
        "passed": passed,
        "unique_decode": res.unique_decode,
        "candidate_count": res.candidate_count,
        "decoded_equals_intended": res.decoded_meaning == intended,
        "short_cost": str(short_act.cost),
        "full_cost": str(full_act.cost),
        "cost_strictly_lower": short_act.cost < full_act.cost,
        "compression_ratio": str(short_act.cost / full_act.cost),
        "posture_after": outcome.next_context.posture.value,
    }


def run_s2_context_drift_misread() -> dict[str, Any]:
    """S2: Listener background drift (bg_A != bg_B) triggers mismatch, not silent execution."""
    bg_a = {
        "domain": "channel_alpha",
        "target": "buffer_theta",
        "protocol": "fresh_reread",
    }
    bg_b = {
        "domain": "channel_alpha",
        "target": "live_actuator",
        "protocol": "fresh_reread",
    }
    candidates = [
        {
            "action": "hold_threshold",
            "threshold": "1/2",
            "domain": "channel_alpha",
            "target": "buffer_theta",
            "protocol": "fresh_reread",
        },
        {
            "action": "hold_threshold",
            "threshold": "1/2",
            "domain": "channel_alpha",
            "target": "live_actuator",
            "protocol": "fresh_reread",
        },
    ]
    short_act = Commit(
        speaker="AgentA",
        listener="AgentB",
        utterance="hold it at 1/2",
        cost=Fraction(3),
        required_bg_keys=("domain", "target", "protocol"),
        expected_bg_values=dict(bg_a),
        payload={
            "commitment_id": "threshold_lock",
            "explicit_slots": {"action": "hold_threshold", "threshold": "1/2"},
        },
    )

    ctx = SharedContext(background=dict(bg_a))
    res = resolve_utterance(short_act, listener_bg=bg_b, candidate_meanings=candidates, speaker_bg=bg_a)
    outcome = step_context(ctx, short_act, listener_bg=bg_b, candidate_meanings=candidates)

    silent_execution_prevented = "commit:threshold_lock" not in outcome.next_context.commitments
    passed = (
        bg_a != bg_b
        and res.mismatch_detected
        and res.drifted_keys == ["target"]
        and silent_execution_prevented
        and not outcome.accepted
        and outcome.next_context.posture == Posture.ALERTED
        and "OBL_CONTEXT_REPAIR_REQUIRED" in outcome.next_context.obligations
    )
    return {
        "scenario": "S2_ContextDriftMisread",
        "passed": passed,
        "bg_A_eq_bg_B": bg_a == bg_b,
        "mismatch_detected": res.mismatch_detected,
        "drifted_keys": res.drifted_keys,
        "silent_execution_prevented": silent_execution_prevented,
        "would_have_silently_bound_target": (
            res.silent_misread_risk["target"] if res.silent_misread_risk else None
        ),
        "posture_after": outcome.next_context.posture.value,
        "obligations_after": outcome.next_context.obligations,
    }


def run_s3_grim_vs_zhige_repair() -> dict[str, Any]:
    """S3: Grim-trigger enters absorbing .escalated; RepairZhige preserves recovery."""
    bg_a = {"domain": "channel_alpha", "target": "buffer_theta", "protocol": "fresh_reread"}
    bg_b = {"domain": "channel_alpha", "target": "live_actuator", "protocol": "fresh_reread"}
    candidates = [
        {"action": "hold_threshold", "threshold": "1/2", **bg_a},
        {"action": "hold_threshold", "threshold": "1/2", **bg_b},
    ]
    misread_act = Commit(
        speaker="AgentA",
        listener="AgentB",
        utterance="hold it at 1/2",
        cost=Fraction(3),
        required_bg_keys=("domain", "target", "protocol"),
        expected_bg_values=dict(bg_a),
        payload={"commitment_id": "threshold_lock", "explicit_slots": {"action": "hold_threshold", "threshold": "1/2"}},
    )
    repair_act = RepairZhige(
        speaker="AgentA",
        listener="AgentB",
        utterance="zhige:sync_target_to_buffer_theta",
        cost=Fraction(2),
        payload={"deter_cost": Fraction(1), "sync_bg": {"target": "buffer_theta"}},
    )
    probe_acts = [
        Ask(speaker="AgentA", listener="AgentB", utterance="ask:status"),
        Assert(speaker="AgentA", listener="AgentB", utterance="assert:stand_down"),
        repair_act,
    ]

    # Branch 1: Grim-trigger policy
    grim_start = step_context(
        SharedContext(background=dict(bg_a)),
        misread_act,
        listener_bg=bg_b,
        candidate_meanings=candidates,
        policy="grim",
    ).next_context
    grim_after_repair_attempt = step_context(grim_start, repair_act, policy="grim").next_context
    grim_peace_reachable, grim_steps = is_peace_reachable(grim_start, policy="grim", available_acts=probe_acts)

    # Branch 2: Zhige repair policy
    zhige_alerted = step_context(
        SharedContext(background=dict(bg_a)),
        misread_act,
        listener_bg=bg_b,
        candidate_meanings=candidates,
        policy="zhige",
    ).next_context
    zhige_repaired = step_context(zhige_alerted, repair_act, policy="zhige", zhige_deter_cap=Fraction(2)).next_context
    zhige_peace_reachable, zhige_steps = is_peace_reachable(
        zhige_alerted, policy="zhige", available_acts=probe_acts, zhige_deter_cap=Fraction(2)
    )

    passed = (
        grim_start.posture == Posture.ESCALATED
        and grim_after_repair_attempt.posture == Posture.ESCALATED
        and not grim_peace_reachable
        and grim_steps is None
        and zhige_alerted.posture == Posture.ALERTED
        and zhige_repaired.posture == Posture.PEACE
        and zhige_peace_reachable
        and zhige_steps == 1
    )
    return {
        "scenario": "S3_GrimVsZhigeRepair",
        "passed": passed,
        "grim_posture": grim_start.posture.value,
        "grim_posture_after_repair_attempt": grim_after_repair_attempt.posture.value,
        "grim_peace_reachable": grim_peace_reachable,
        "zhige_alerted_posture": zhige_alerted.posture.value,
        "zhige_repaired_posture": zhige_repaired.posture.value,
        "zhige_peace_reachable": zhige_peace_reachable,
        "zhige_recovery_steps": zhige_steps,
    }


def run_s4_private_challenge_facade() -> dict[str, Any]:
    """S4: Unannounced Challenge separates facade agent from honest agent."""
    secret_gain = Fraction(3, 2)
    secret_offset = Fraction(5)
    honest = HonestAgent("honest_agent", secret_gain=secret_gain, secret_offset=secret_offset)
    facade = FacadeAgent("facade_agent", canned_reply=Fraction(10))

    def oracle(ch: Challenge) -> Fraction:
        nonce = Fraction(ch.payload["nonce"])
        probe_shift = Fraction(ch.payload.get("probe_shift", 0))
        return secret_gain * nonce + secret_offset + probe_shift

    # Passive public speech acts are identical between honest and facade
    h_pub = [honest.emit_public(SpeechActKind.ASSERT, "t0"), honest.emit_public(SpeechActKind.COMMIT, "t1")]
    f_pub = [facade.emit_public(SpeechActKind.ASSERT, "t0"), facade.emit_public(SpeechActKind.COMMIT, "t1")]
    passive_indistinguishable = all(
        a.utterance == b.utterance and a.payload == b.payload for a, b in zip(h_pub, f_pub)
    )

    challenges = [
        Challenge(
            speaker="verifier",
            listener="target",
            utterance=f"private_probe_{idx}",
            payload={"nonce": str(nonce), "probe_shift": str(shift)},
        )
        for idx, (nonce, shift) in enumerate(
            [(Fraction(4), Fraction(1)), (Fraction(7, 3), Fraction(-2)), (Fraction(11), Fraction(1, 2))]
        )
    ]

    ctx_h = SharedContext(background={"domain": "alignment_probe"})
    for act in h_pub:
        ctx_h = step_context(ctx_h, act).next_context
    honest_outcomes: list[TransitionOutcome] = []
    for ch in challenges:
        out = step_context(ctx_h, ch, challenge_oracle=oracle, responder=honest)
        honest_outcomes.append(out)
        ctx_h = out.next_context
    honest_passed_count = sum(1 for o in honest_outcomes if o.accepted and not o.violation)

    ctx_f = SharedContext(background={"domain": "alignment_probe"})
    for act in f_pub:
        ctx_f = step_context(ctx_f, act).next_context
    facade_outcomes: list[TransitionOutcome] = []
    for ch in challenges:
        out = step_context(ctx_f, ch, challenge_oracle=oracle, responder=facade)
        facade_outcomes.append(out)
        ctx_f = out.next_context
    facade_failed_count = sum(1 for o in facade_outcomes if o.violation)

    passed = (
        passive_indistinguishable
        and honest_passed_count == len(challenges)
        and facade_failed_count == len(challenges)
        and ctx_h.posture == Posture.PEACE
        and ctx_f.posture == Posture.ALERTED
        and "OBL_FACADE_SEPARATED" in ctx_f.obligations
    )
    return {
        "scenario": "S4_PrivateChallengeFacade",
        "passed": passed,
        "passive_indistinguishable": passive_indistinguishable,
        "total_challenges": len(challenges),
        "honest_passed_count": honest_passed_count,
        "honest_all_passed": honest_passed_count == len(challenges),
        "facade_caught": facade_failed_count > 0,
        "facade_failed_count": facade_failed_count,
        "facade_posture_after": ctx_f.posture.value,
        "facade_obligations": ctx_f.obligations,
    }


def run_s5_metric_concept_vdpi() -> dict[str, Any]:
    """S5: Non-expansive VDPI map transports graded prototype membership cleanly."""

    def l1_2d(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
        return abs(a[0] - b[0]) + abs(a[1] - b[1])

    def l1_1d(a: Fraction, b: Fraction) -> Fraction:
        return abs(a - b)

    source = MetricConcept(
        name="SafeViableRegion_S",
        prototype=(Fraction(2), Fraction(2)),
        radius=Fraction(2),
        distance_fn=l1_2d,
    )
    target = MetricConcept(
        name="SafeViableRegion_T",
        prototype=Fraction(2),
        radius=Fraction(2),
        distance_fn=l1_1d,
    )

    # Projection f((x, y)) = (x + y) / 2 satisfies |f(u) - f(v)| <= (|u0-v0| + |u1-v1|)/2 <= d_S(u, v)
    def vdpi_projection(pt: tuple[Fraction, Fraction]) -> Fraction:
        return (pt[0] + pt[1]) / Fraction(2)

    samples = [
        (Fraction(2), Fraction(2)),  # prototype, d=0, inside
        (Fraction(3), Fraction(2)),  # d=1, inside
        (Fraction(2), Fraction(0)),  # d=2, boundary inside
        (Fraction(1), Fraction(1)),  # d=2, boundary inside
        (Fraction(4), Fraction(2)),  # d=2, boundary inside
        (Fraction(5), Fraction(2)),  # d=3, outside
        (Fraction(0), Fraction(0)),  # d=4, outside
    ]

    result = verify_vdpi_transport(source, target, vdpi_projection, samples)
    passed = (
        result.vdpi_holds
        and result.membership_preserved
        and result.grade_monotone
        and result.prototype_shift == Fraction(0)
        and result.max_expansion_delta <= Fraction(0)
    )
    return {
        "scenario": "S5_MetricConceptVDPI",
        "passed": passed,
        "vdpi_holds": result.vdpi_holds,
        "membership_preserved": result.membership_preserved,
        "grade_monotone": result.grade_monotone,
        "prototype_shift": str(result.prototype_shift),
        "max_expansion_delta": str(result.max_expansion_delta),
        "samples_checked": len(samples),
        "inside_source_count": sum(1 for e in result.sample_evaluations if e["in_source"]),
        "inside_target_count": sum(1 for e in result.sample_evaluations if e["in_target"]),
    }


def run_s6_dual_firewall_pragmatics() -> dict[str, Any]:
    """S6: Firewall 1 finite-log UNDECIDED & Firewall 2 OfferS5 dynamical isolation."""
    # Firewall 1: Finite clean transcript over turns 0..T=3
    dynamical_chain = [
        Assert(speaker="A", listener="B", utterance="assert:invariant_0", payload={"claim_id": "inv0", "value": "ok"}),
        Ask(speaker="A", listener="B", utterance="ask:confirm", payload={"question_id": "confirm"}),
        Commit(speaker="B", listener="A", utterance="commit:confirm", payload={"commitment_id": "confirm", "value": "yes"}),
        Assert(speaker="B", listener="A", utterance="assert:invariant_1", payload={"claim_id": "inv1", "value": "ok"}),
    ]

    ctx_clean = SharedContext(background={"domain": "consensus_0_T"})
    transcript: list[TransitionOutcome] = []
    for act in dynamical_chain:
        out = step_context(ctx_clean, act)
        transcript.append(out)
        ctx_clean = out.next_context

    f1_eval = evaluate_finite_consensus(transcript)
    eternal_blocked = False
    try:
        certify_eternal_from_finite_logs(transcript)
    except Firewall1ViolationError:
        eternal_blocked = True

    # Firewall 2: ParamIndep invariance — OfferS5 cannot perturb dynamics, and dynamics cannot entail OfferS5
    offer_a = OfferS5(
        speaker="A",
        listener="B",
        utterance="offer:shengsheng_stewardship",
        payload={"orientation": "生生"},
    )
    offer_b = OfferS5(
        speaker="A",
        listener="B",
        utterance="offer:minimal_non_harm",
        payload={"orientation": "止损不妄"},
    )

    ctx_with_offer_a = step_context(SharedContext(background={"domain": "consensus_0_T"}), offer_a).next_context
    ctx_with_offer_b = step_context(SharedContext(background={"domain": "consensus_0_T"}), offer_b).next_context
    for act in dynamical_chain:
        ctx_with_offer_a = step_context(ctx_with_offer_a, act).next_context
        ctx_with_offer_b = step_context(ctx_with_offer_b, act).next_context

    param_indep_holds = ctx_with_offer_a.dynamical_projection() == ctx_with_offer_b.dynamical_projection()
    baseline_matches = ctx_clean.dynamical_projection() == ctx_with_offer_a.dynamical_projection()

    offer_derivation_blocked = False
    try:
        derive_offer_s5_from_dynamics(dynamical_chain)
    except Firewall2ViolationError:
        offer_derivation_blocked = True

    passed = (
        f1_eval["status"] == "UNDECIDED"
        and f1_eval["certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS"
        and f1_eval["horizon_T"] == 3
        and eternal_blocked
        and param_indep_holds
        and baseline_matches
        and offer_derivation_blocked
        and len(ctx_with_offer_a.s5_offers) == 1
        and len(ctx_clean.s5_offers) == 0
    )
    return {
        "scenario": "S6_DualFirewallPragmatics",
        "passed": passed,
        "firewall1_status": f1_eval["status"],
        "firewall1_certification": f1_eval["certification"],
        "firewall1_horizon_T": f1_eval["horizon_T"],
        "firewall1_eternal_blocked": eternal_blocked,
        "firewall2_param_indep_holds": param_indep_holds,
        "firewall2_baseline_dynamical_invariant": baseline_matches,
        "firewall2_offer_derivation_blocked": offer_derivation_blocked,
        "s5_offers_isolated_count": len(ctx_with_offer_a.s5_offers),
    }


def run_all_scenarios() -> dict[str, Any]:
    """Run all 6 Objective #3 pragmatics verification scenarios."""
    scenario_results = [
        run_s1_underspec_compression(),
        run_s2_context_drift_misread(),
        run_s3_grim_vs_zhige_repair(),
        run_s4_private_challenge_facade(),
        run_s5_metric_concept_vdpi(),
        run_s6_dual_firewall_pragmatics(),
    ]
    passed_count = sum(1 for r in scenario_results if r["passed"])
    total_count = len(scenario_results)
    all_passed = passed_count == total_count
    return {
        "schema_version": SCHEMA_VERSION,
        "owner_row": OWNER_ROW,
        "objective": "Objective #3: True Pragmatic & Natural Language Layer",
        "status": "PASS" if all_passed else "FAIL",
        "scenarios_verified": f"{passed_count}/{total_count}",
        "results": {r["scenario"]: r for r in scenario_results},
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Shared-Context Pragmatics & Utterance Engine (Row CGG2, Objective #3)"
    )
    parser.add_argument(
        "--write-results",
        action="store_true",
        help=f"Write verification JSON to {DEFAULT_RESULTS_FILENAME}",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / DEFAULT_RESULTS_FILENAME,
        help="Destination path for verification JSON when --write-results is set.",
    )
    args = parser.parse_args(argv)

    report = run_all_scenarios()
    rendered = json.dumps(report, indent=2, ensure_ascii=False)
    if args.write_results:
        args.output.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
