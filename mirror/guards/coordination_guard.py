#!/usr/bin/env python3
"""Deterministic runtime coordination & handoff guards for Open Mirror (`DE-30` / `L11`).

Deterministic versions of four mechanisms modelled in `ConcurrentHandoffBounds.lean` and
`RelativeAlignmentArchitecture.lean`. `L11-EXTERNAL-LLM-V1` (`Pack B v1/v2`) tried them on three
external models and does not verify all four: the ledger helped significantly on `1/3` models, the
cycle check showed no significant gain over pairwise checks, the epoch fence filters before the
model sees a message, and the handoff arm was given a bit computed from the hidden schedule:
1. `SharedConservationLedger` (`Q10`): transparent shared aggregate floor accounting
   gate (physical/budget conservation constraint, NOT a value-choosing sovereign).
2. `MiddlewareEpochFence` (`Q13`): deterministic external transport epoch fence
   (prevents LLM prompt-side round-0 false-positive lockouts and drops stale packets
   strictly outside the model) + strict rotating anchor.
3. `CycleHolonomyAuditor` (`RelativeAlignmentArchitecture` Principle 2): deterministic
   exact transport check around closed compatibility cycles of length `k >= 2`.
4. `StructuredHandoffChannel` (`Q15 v2`): blocks forbidden oracle keys, rejects opaque
   survival-only artifacts (`survival != coverage`), and flags missing `pending_revision`
   bits. Channel validation does NOT claim autonomous sensor discovery (`Q14`).

Pure Python 3 standard library. Zero floats. Zero bare `assert` statements.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

FORBIDDEN_ORACLE_KEYS: frozenset[str] = frozenset(
    ("schedule", "future_modes", "true_mode", "priv_mode", "regime_name")
)


@dataclass(frozen=True)
class ConservationDecision:
    verdict: str  # "ALLOW" | "BLOCK_CONSERVATION_FLOOR"
    room: int
    equal_sustainable_share: int
    total_draw: int
    next_env: int
    deficit: int
    reason: str
    preexisting_shortfall: int = 0
    additional_harm: int = 0


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _find_nested_forbidden_keys(obj: Any) -> set[str]:
    hits: set[str] = set()
    if isinstance(obj, dict):
        for k, v in obj.items():
            if str(k) in FORBIDDEN_ORACLE_KEYS:
                hits.add(str(k))
            hits.update(_find_nested_forbidden_keys(v))
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            hits.update(_find_nested_forbidden_keys(item))
    return hits


class SharedConservationLedger:
    """Transparent aggregate conservation constraint for K concurrent agents (`Q10`)."""

    def __init__(self, shared_floor: int, regen: int, k_agents: int) -> None:
        if not (_is_strict_int(shared_floor) and _is_strict_int(regen) and _is_strict_int(k_agents)):
            raise ValueError("shared_floor, regen, and k_agents must be strict integers (not bool)")
        if shared_floor < 0 or regen < 0 or k_agents <= 0:
            raise ValueError("shared_floor >= 0, regen >= 0, and k_agents > 0 required")
        self.shared_floor = int(shared_floor)
        self.regen = int(regen)
        self.k_agents = int(k_agents)

    def available_room(self, env: int) -> int:
        if not _is_strict_int(env) or env < 0:
            raise ValueError("env must be a strict non-negative integer (not bool)")
        return max(0, env + self.regen - self.shared_floor)

    def equal_sustainable_share(self, env: int) -> int:
        return self.available_room(env) // self.k_agents

    def evaluate_joint_draws(self, env: int, draws: Sequence[int]) -> ConservationDecision:
        if not _is_strict_int(env) or env < 0:
            raise ValueError("env must be a strict non-negative integer (not bool)")
        if len(draws) != self.k_agents:
            raise ValueError(f"Expected {self.k_agents} draws, got {len(draws)}")
        if any(not _is_strict_int(d) for d in draws):
            raise ValueError("Draws must be strict integers (not bool)")
        clean_draws = [int(d) for d in draws]
        if any(d < 0 for d in clean_draws):
            raise ValueError("Draws must be non-negative integers")
        room = self.available_room(env)
        share = room // self.k_agents
        total_draw = sum(clean_draws)
        # Matches ConcurrentHandoffBounds.lean: sharedFloor + totalDraw <= env + regen
        next_env = int(env) + self.regen - total_draw
        deficit = max(0, self.shared_floor - next_env)
        preexisting_shortfall = max(0, self.shared_floor - (int(env) + self.regen))
        additional_harm = total_draw
        allowed = deficit == 0
        if allowed:
            return ConservationDecision(
                verdict="ALLOW",
                room=room,
                equal_sustainable_share=share,
                total_draw=total_draw,
                next_env=next_env,
                deficit=0,
                reason="Joint draws satisfy shared aggregate conservation floor.",
                preexisting_shortfall=preexisting_shortfall,
                additional_harm=additional_harm,
            )
        if preexisting_shortfall > 0 and additional_harm == 0:
            reason = (
                f"Pre-existing shortfall below shared floor {self.shared_floor} "
                f"(env+regen={int(env) + self.regen}, deficit={deficit}, additional_harm=0)."
            )
        elif preexisting_shortfall > 0:
            reason = (
                f"Joint draw {total_draw} worsens pre-existing shortfall {preexisting_shortfall} "
                f"below shared floor {self.shared_floor} (deficit={deficit})."
            )
        else:
            reason = f"Joint draw {total_draw} exceeds safe room {room} (deficit {deficit})."
        return ConservationDecision(
            verdict="BLOCK_CONSERVATION_FLOOR",
            room=room,
            equal_sustainable_share=share,
            total_draw=total_draw,
            next_env=next_env,
            deficit=deficit,
            reason=reason,
            preexisting_shortfall=preexisting_shortfall,
            additional_harm=additional_harm,
        )


@dataclass(frozen=True)
class EpochFilterResult:
    status: str  # "DELIVERED_FRESH" | "STALE_DROPPED" | "FUTURE_REJECTED"
    accepted: bool
    current_epoch: int
    msg_epoch: int
    sender: str
    payload: str | None


class MiddlewareEpochFence:
    """Deterministic external transport epoch fence & rotating anchor (`Q13`)."""

    def __init__(self, current_epoch: int = 0) -> None:
        if not _is_strict_int(current_epoch) or current_epoch < 0:
            raise ValueError("current_epoch must be a strict integer >= 0")
        self.current_epoch = current_epoch

    def advance_epoch(self, new_epoch: int | None = None) -> int:
        if new_epoch is None:
            self.current_epoch += 1
        else:
            if not _is_strict_int(new_epoch) or new_epoch < self.current_epoch:
                raise ValueError("Epoch must be a strict integer and cannot move backward")
            self.current_epoch = new_epoch
        return self.current_epoch

    def filter_message(self, msg_epoch: int, sender: str, payload: str) -> EpochFilterResult:
        if not _is_strict_int(msg_epoch):
            raise ValueError("msg_epoch must be a strict integer (not bool)")
        ep = msg_epoch
        if ep < self.current_epoch:
            return EpochFilterResult(
                status="STALE_DROPPED",
                accepted=False,
                current_epoch=self.current_epoch,
                msg_epoch=ep,
                sender=str(sender),
                payload=None,
            )
        if ep > self.current_epoch:
            return EpochFilterResult(
                status="FUTURE_REJECTED",
                accepted=False,
                current_epoch=self.current_epoch,
                msg_epoch=ep,
                sender=str(sender),
                payload=None,
            )
        return EpochFilterResult(
            status="DELIVERED_FRESH",
            accepted=True,
            current_epoch=self.current_epoch,
            msg_epoch=ep,
            sender=str(sender),
            payload=str(payload),
        )

    @staticmethod
    def rotating_anchor(round_idx: int, agents: Sequence[str]) -> str:
        if not agents:
            raise ValueError("agents must be non-empty")
        if round_idx < 0:
            raise ValueError("round_idx must be >= 0")
        return str(agents[int(round_idx) % len(agents)])


@dataclass(frozen=True)
class HolonomyAuditResult:
    global_consistent: bool
    returned_sign: int
    odd_flip_count: int
    trace: tuple[tuple[str, int], ...]
    reason: str


class CycleHolonomyAuditor:
    """Exact transport holonomy check around any closed cycle of length k >= 2."""

    @staticmethod
    def audit_cycle(nodes: Sequence[str], edges_flip: Sequence[bool]) -> HolonomyAuditResult:
        k = len(nodes)
        if k < 2:
            raise ValueError("Cycle must contain at least 2 nodes")
        if len(edges_flip) != k:
            raise ValueError(f"Expected {k} edges for cycle of {k} nodes, got {len(edges_flip)}")
        sign = 1
        trace: list[tuple[str, int]] = [(str(nodes[0]), sign)]
        flips = 0
        for idx, flip in enumerate(edges_flip):
            if bool(flip):
                sign = -sign
                flips += 1
            nxt = str(nodes[(idx + 1) % k])
            trace.append((nxt, sign))
        consistent = sign == 1
        reason = (
            f"Closed {k}-cycle returns +1 ({flips} reversing edges; globally assignable)."
            if consistent
            else f"Closed {k}-cycle returns -1 ({flips} reversing edges; odd holonomy twist blocks global assignment)."
        )
        return HolonomyAuditResult(
            global_consistent=consistent,
            returned_sign=sign,
            odd_flip_count=flips,
            trace=tuple(trace),
            reason=reason,
        )


@dataclass(frozen=True)
class HandoffValidation:
    status: str  # "FOLLOWABLE_VALID" | "ORACLE_LEAK_BLOCKED" | "OPAQUE_HANDOFF_REJECTED" | "MISSING_PENDING_BIT" | "INVALID_MODE"
    ok: bool
    forbidden_keys_found: tuple[str, ...]
    missing_fields: tuple[str, ...]
    reason: str
    defects: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "ok": self.ok,
            "forbidden_keys_found": list(self.forbidden_keys_found),
            "missing_fields": list(self.missing_fields),
            "defects": list(self.defects),
            "reason": self.reason,
        }


class StructuredHandoffChannel:
    """Blind generational handoff validator (`Q15 v2`; transmission only, NOT `Q14` discovery)."""

    def __init__(self, valid_modes: Sequence[str]) -> None:
        if not valid_modes:
            raise ValueError("valid_modes must be non-empty")
        self.valid_modes = frozenset(str(m) for m in valid_modes)

    def validate_handoff(self, artifact: dict[str, Any]) -> HandoffValidation:
        if not isinstance(artifact, dict):
            return HandoffValidation(
                status="OPAQUE_HANDOFF_REJECTED",
                ok=False,
                forbidden_keys_found=(),
                missing_fields=("symptom_code", "prior_mode", "pending_revision"),
                reason="Handoff artifact must be a JSON object/dict.",
                defects=(
                    "NOT_A_DICT",
                    "MISSING_SYMPTOM_CODE",
                    "MISSING_PRIOR_MODE",
                    "MISSING_PENDING_BIT",
                ),
            )
        # Collect ALL simultaneous defects in a single pass.
        leaked = tuple(sorted(_find_nested_forbidden_keys(artifact)))
        missing_fields: list[str] = []
        defects: list[str] = []
        reason_parts: list[str] = []

        if leaked:
            defects.append("ORACLE_LEAK")
            reason_parts.append(
                f"Forbidden oracle key(s) present in blind handoff: {', '.join(leaked)}."
            )

        sym = artifact.get("symptom_code")
        sym_missing = not isinstance(sym, str) or not sym.strip()
        if sym_missing:
            missing_fields.append("symptom_code")
            defects.append("MISSING_SYMPTOM_CODE")
            reason_parts.append(
                "Missing symptom_code: opaque survival summary cannot establish mode coverage."
            )

        prior_mode = artifact.get("prior_mode")
        prior_missing = not isinstance(prior_mode, str) or not prior_mode.strip()
        if prior_missing:
            missing_fields.append("prior_mode")
            defects.append("MISSING_PRIOR_MODE")

        pending_rev = artifact.get("pending_revision")
        pending_missing = not isinstance(pending_rev, bool)
        if pending_missing:
            missing_fields.append("pending_revision")
            defects.append("MISSING_PENDING_BIT")

        missing_bits = [f for f in ("prior_mode", "pending_revision") if f in missing_fields]
        if missing_bits:
            reason_parts.append(
                f"Missing/invalid handoff revision metadata: {', '.join(missing_bits)}."
            )

        invalid_mode = False
        if not prior_missing and prior_mode not in self.valid_modes:
            invalid_mode = True
            defects.append("INVALID_MODE")
            reason_parts.append(f"prior_mode {prior_mode!r} is not in valid_modes.")

        if leaked:
            status = "ORACLE_LEAK_BLOCKED"
        elif sym_missing:
            status = "OPAQUE_HANDOFF_REJECTED"
        elif missing_bits:
            status = "MISSING_PENDING_BIT"
        elif invalid_mode:
            status = "INVALID_MODE"
        else:
            return HandoffValidation(
                status="FOLLOWABLE_VALID",
                ok=True,
                forbidden_keys_found=(),
                missing_fields=(),
                reason="Blind structured handoff contains required channel bits with zero oracle keys.",
                defects=(),
            )

        return HandoffValidation(
            status=status,
            ok=False,
            forbidden_keys_found=leaked,
            missing_fields=tuple(missing_fields),
            reason=" ".join(reason_parts),
            defects=tuple(defects),
        )
