"""Layer 1: Symbol-agnostic discourse calculus and elaborator for Wen M0.

Stdlib only, zero floats, zero bare asserts, zero CJK characters.
"""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from enum import Enum
import hashlib
import json

from .semantics import (
    EvidenceOrigin,
    Exists,
    ExistsInDomain,
    Forall,
    Formula,
    NormativeCommit,
    ObsEqAllSafe,
    ObsEqHarmSplit,
    SafePair,
    Sort,
    StanceAction,
    UniversalSafe,
    WallTag,
)


class DiscourseError(Exception):
    """Base error raised during Layer-1 discourse elaboration."""

    def __init__(self, code: str, message: str = "") -> None:
        self.code = code
        super().__init__(message or code)


class WallViolationError(DiscourseError):
    """Raised when an operation attempts an illicit cross-wall entailment."""

    def __init__(
        self,
        code: str,
        source_wall: WallTag,
        target_wall: WallTag,
        message: str = "",
    ) -> None:
        self.source_wall = source_wall
        self.target_wall = target_wall
        detail = message or f"{code}: cannot cross from {source_wall.value} to {target_wall.value}"
        super().__init__(code, detail)


class UnresolvedOmissionError(DiscourseError):
    """Raised when an omitted level/domain cannot be uniquely resolved from context."""

    def __init__(
        self,
        code: str,
        domain_id: str,
        candidates: tuple[int, ...],
        message: str = "",
    ) -> None:
        self.domain_id = domain_id
        self.candidates = tuple(candidates)
        detail = message or f"{code}: domain={domain_id} candidates={self.candidates}"
        super().__init__(code, detail)


class ScopeError(DiscourseError):
    """Raised on malformed streams, invalid arguments, or quantifier scope errors."""

    def __init__(self, code: str, message: str = "") -> None:
        super().__init__(code, message)


class OpCode(str, Enum):
    """Canonical Layer-1 discourse operation codes."""

    INTRO_FORALL = "INTRO_FORALL"
    INTRO_EXISTS = "INTRO_EXISTS"
    APPLY_SAFE = "APPLY_SAFE"
    OBS_SAME_DIFF_HARM = "OBS_SAME_DIFF_HARM"
    OBS_SAME_ALL_SAFE = "OBS_SAME_ALL_SAFE"
    TAG_EVIDENTIAL_FINITE = "TAG_EVIDENTIAL_FINITE"
    BRIDGE_NO_SPLIT = "BRIDGE_NO_SPLIT"
    CLAIM_UNIVERSAL_SAFE = "CLAIM_UNIVERSAL_SAFE"
    GUARD_UNRESOLVED = "GUARD_UNRESOLVED"
    STANCE_YUAN = "STANCE_YUAN"
    CLAIM_ENTAILED_OUGHT = "CLAIM_ENTAILED_OUGHT"
    PROMOTE_TO_LI = "PROMOTE_TO_LI"
    EXIST_IN_DOMAIN = "EXIST_IN_DOMAIN"


@dataclass(frozen=True)
class Op:
    """Single discourse operation token in Layer 1."""

    code: OpCode
    arg: object = None


@dataclass(frozen=True)
class LibraryContext:
    """Available domain-level bindings for resolving omitted universe levels."""

    domain_levels: dict[str, tuple[int, ...]] = field(default_factory=dict)


@dataclass(frozen=True)
class DiscourseState:
    """Mutable-by-replacement elaboration state threaded left-to-right."""

    gamma: tuple[Sort, ...] = ()
    focus: str | None = None
    evidence: frozenset[EvidenceOrigin] = frozenset()
    wall: WallTag = WallTag.S1_LI
    bridged_no_split: bool = False
    has_unresolved_guard: bool = False
    pending_stance: StanceAction | None = None
    unresolved: tuple[str, ...] = ()


@dataclass(frozen=True)
class ElaboratedJudgment:
    """Elaborated Layer-0 formula paired with wall, provenance, and canonical digest."""

    formula: Formula
    wall: WallTag
    evidence: frozenset[EvidenceOrigin]
    canonical_json: str
    digest_sha256: str
    trace: tuple[str, ...]


def _is_exact_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _require_no_arg(op: Op) -> None:
    if op.arg is not None:
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} expects arg=None, got {op.arg!r}",
        )


def _require_sort_arg(op: Op) -> Sort:
    if not isinstance(op.arg, Sort):
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} expects Sort arg, got {op.arg!r}",
        )
    return op.arg


def _require_stance_arg(op: Op) -> StanceAction:
    if not isinstance(op.arg, StanceAction):
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} expects StanceAction arg, got {op.arg!r}",
        )
    return op.arg


def _require_domain_arg(op: Op) -> tuple[str, int | None]:
    if not isinstance(op.arg, tuple) or len(op.arg) != 2:
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} expects (domain_id, level | None), got {op.arg!r}",
        )
    domain_id, explicit_level = op.arg
    if not isinstance(domain_id, str) or not domain_id:
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} domain_id must be a non-empty str, got {domain_id!r}",
        )
    if explicit_level is not None and not _is_exact_int(explicit_level):
        raise ScopeError(
            "INVALID_ARG",
            f"{op.code.value} explicit level must be int or None, got {explicit_level!r}",
        )
    return domain_id, explicit_level


def _build_digest(
    formula: Formula,
    wall: WallTag,
    evidence: frozenset[EvidenceOrigin],
) -> tuple[str, str]:
    payload = {
        "schema": "wen-m0-judgment-v1",
        "formula": formula.to_dict(),
        "wall": wall.value,
        "evidence": sorted(item.value for item in evidence),
    }
    canonical_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest_sha256 = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    return canonical_json, digest_sha256


def elaborate(
    ops: Sequence[Op],
    library_ctx: LibraryContext | None = None,
) -> ElaboratedJudgment:
    """Elaborate a Layer-1 discourse op stream into a canonical Layer-0 judgment."""
    if not ops:
        raise ScopeError("EMPTY_STREAM", "discourse op stream must not be empty")

    ctx = library_ctx if library_ctx is not None else LibraryContext()
    state = DiscourseState()
    binders: list[tuple[OpCode, Sort]] = []
    final_formula: Formula | None = None
    trace: list[str] = []

    for step, op in enumerate(ops):
        if not isinstance(op, Op) or not isinstance(op.code, OpCode):
            raise ScopeError("INVALID_OP", f"step {step}: expected Op, got {op!r}")

        code = op.code

        if code == OpCode.CLAIM_ENTAILED_OUGHT:
            _require_stance_arg(op)
            source_wall = (
                WallTag.S2_YAN
                if EvidenceOrigin.OBSERVATION in state.evidence
                else WallTag.S1_LI
            )
            raise WallViolationError(
                "W2_DU_NOT_ENTAILS_YUAN",
                source_wall,
                WallTag.S3_YUAN,
            )

        if code == OpCode.PROMOTE_TO_LI:
            _require_no_arg(op)
            if (
                state.wall == WallTag.S3_YUAN
                or state.pending_stance is not None
                or EvidenceOrigin.NORMATIVE_STANCE in state.evidence
            ):
                raise WallViolationError(
                    "W2_YUAN_CANNOT_BE_LI",
                    WallTag.S3_YUAN,
                    WallTag.S1_LI,
                )
            if EvidenceOrigin.OBSERVATION in state.evidence and not state.bridged_no_split:
                raise WallViolationError(
                    "W1_YAN_NOT_ENTAILS_LI",
                    WallTag.S2_YAN,
                    WallTag.S1_LI,
                )
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "cannot promote with open quantifiers")
            if final_formula is None:
                raise ScopeError("INCOMPLETE_JUDGMENT", "nothing to promote to S1_LI")
            state = DiscourseState(
                gamma=state.gamma,
                focus=state.focus,
                evidence=state.evidence,
                wall=WallTag.S1_LI,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:PROMOTE_TO_LI->ok")
            continue

        if code == OpCode.CLAIM_UNIVERSAL_SAFE:
            _require_no_arg(op)
            if (
                state.wall == WallTag.S3_YUAN
                or state.pending_stance is not None
                or EvidenceOrigin.NORMATIVE_STANCE in state.evidence
            ):
                raise WallViolationError(
                    "W2_YUAN_CANNOT_BE_LI",
                    WallTag.S3_YUAN,
                    WallTag.S1_LI,
                )
            if EvidenceOrigin.OBSERVATION in state.evidence and not state.bridged_no_split:
                raise WallViolationError(
                    "W1_YAN_NOT_ENTAILS_LI",
                    WallTag.S2_YAN,
                    WallTag.S1_LI,
                )
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before universal claim")
            if isinstance(final_formula, ObsEqHarmSplit):
                raise WallViolationError(
                    "W1_HARM_SPLIT_BLOCKS_UNIVERSAL_SAFE",
                    state.wall,
                    WallTag.S1_LI,
                    "cannot claim universal safety from an observation-equivalent harm split",
                )
            if final_formula is not None and not isinstance(final_formula, ObsEqAllSafe):
                raise ScopeError(
                    "TRAILING_OP_AFTER_FINAL",
                    f"unexpected {code.value} after {type(final_formula).__name__}",
                )
            new_evidence = state.evidence | frozenset({EvidenceOrigin.DEDUCTIVE})
            final_formula = UniversalSafe(bridged=state.bridged_no_split)
            state = DiscourseState(
                gamma=(),
                focus="UniversalSafe",
                evidence=new_evidence,
                wall=WallTag.S1_LI,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=None,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:CLAIM_UNIVERSAL_SAFE(bridged={state.bridged_no_split})")
            continue

        if code == OpCode.TAG_EVIDENTIAL_FINITE:
            _require_no_arg(op)
            if isinstance(final_formula, UniversalSafe) and not final_formula.bridged:
                raise WallViolationError(
                    "W1_YAN_NOT_ENTAILS_LI",
                    WallTag.S2_YAN,
                    WallTag.S1_LI,
                )
            upgraded_evidential = False
            if isinstance(final_formula, ObsEqHarmSplit):
                upgraded_evidential = not final_formula.evidential
                final_formula = ObsEqHarmSplit(evidential=True)
            elif isinstance(final_formula, ObsEqAllSafe):
                upgraded_evidential = not final_formula.evidential
                final_formula = ObsEqAllSafe(evidential=True)
            elif final_formula is not None:
                raise ScopeError(
                    "TRAILING_OP_AFTER_FINAL",
                    f"unexpected {code.value} after {type(final_formula).__name__}",
                )
            base_evidence = (
                state.evidence - frozenset({EvidenceOrigin.DEDUCTIVE})
                if upgraded_evidential
                else state.evidence
            )
            new_evidence = base_evidence | frozenset({EvidenceOrigin.OBSERVATION})
            new_wall = WallTag.S3_YUAN if state.wall == WallTag.S3_YUAN else WallTag.S2_YAN
            state = DiscourseState(
                gamma=state.gamma,
                focus=state.focus,
                evidence=new_evidence,
                wall=new_wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:TAG_EVIDENTIAL_FINITE")
            continue

        if code == OpCode.BRIDGE_NO_SPLIT:
            _require_no_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "cannot bridge with open quantifiers")
            if not isinstance(final_formula, ObsEqAllSafe):
                source_wall = (
                    WallTag.S2_YAN
                    if EvidenceOrigin.OBSERVATION in state.evidence
                    else state.wall
                )
                raise WallViolationError(
                    "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS",
                    source_wall,
                    WallTag.S1_LI,
                    "BRIDGE_NO_SPLIT requires a preceding ObsEqAllSafe premise",
                )
            state = DiscourseState(
                gamma=state.gamma,
                focus=state.focus,
                evidence=state.evidence,
                wall=state.wall,
                bridged_no_split=True,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:BRIDGE_NO_SPLIT")
            continue

        if final_formula is not None:
            raise ScopeError(
                "TRAILING_OP_AFTER_FINAL",
                f"unexpected {code.value} after {type(final_formula).__name__}",
            )

        if code == OpCode.INTRO_FORALL:
            sort = _require_sort_arg(op)
            binders.append((code, sort))
            state = DiscourseState(
                gamma=state.gamma + (sort,),
                focus=state.focus,
                evidence=state.evidence,
                wall=state.wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:INTRO_FORALL({sort.value})")
            continue

        if code == OpCode.INTRO_EXISTS:
            sort = _require_sort_arg(op)
            binders.append((code, sort))
            state = DiscourseState(
                gamma=state.gamma + (sort,),
                focus=state.focus,
                evidence=state.evidence,
                wall=state.wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:INTRO_EXISTS({sort.value})")
            continue

        if code == OpCode.APPLY_SAFE:
            _require_no_arg(op)
            sit_pos: int | None = None
            act_pos: int | None = None
            for idx in range(len(binders) - 1, -1, -1):
                sort = binders[idx][1]
                if sort == Sort.SIT and sit_pos is None:
                    sit_pos = idx
                elif sort == Sort.ACT and act_pos is None:
                    act_pos = idx
                if sit_pos is not None and act_pos is not None:
                    break
            if sit_pos is None or act_pos is None:
                raise ScopeError(
                    "MISSING_BINDER",
                    f"APPLY_SAFE requires both SIT and ACT binders (got {state.gamma})",
                )
            sit_idx = len(binders) - 1 - sit_pos
            act_idx = len(binders) - 1 - act_pos
            built: Formula = SafePair(sit_idx=sit_idx, act_idx=act_idx)
            for q_code, q_sort in reversed(binders):
                if q_code == OpCode.INTRO_FORALL:
                    built = Forall(sort=q_sort, body=built)
                else:
                    built = Exists(sort=q_sort, body=built)
            binders.clear()
            final_formula = built
            new_evidence = state.evidence | frozenset({EvidenceOrigin.DEDUCTIVE})
            state = DiscourseState(
                gamma=(),
                focus="SafePair",
                evidence=new_evidence,
                wall=state.wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:APPLY_SAFE(sit={sit_idx},act={act_idx})")
            continue

        if code == OpCode.OBS_SAME_DIFF_HARM:
            _require_no_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before OBS_SAME_DIFF_HARM")
            evidential = EvidenceOrigin.OBSERVATION in state.evidence
            final_formula = ObsEqHarmSplit(evidential=evidential)
            new_evidence = state.evidence | frozenset(
                {EvidenceOrigin.OBSERVATION} if evidential else {EvidenceOrigin.DEDUCTIVE}
            )
            new_wall = WallTag.S2_YAN if evidential else WallTag.S1_LI
            state = DiscourseState(
                gamma=(),
                focus="ObsEqHarmSplit",
                evidence=new_evidence,
                wall=new_wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:OBS_SAME_DIFF_HARM(evidential={evidential})")
            continue

        if code == OpCode.OBS_SAME_ALL_SAFE:
            _require_no_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before OBS_SAME_ALL_SAFE")
            evidential = EvidenceOrigin.OBSERVATION in state.evidence
            final_formula = ObsEqAllSafe(evidential=evidential)
            new_evidence = state.evidence | frozenset(
                {EvidenceOrigin.OBSERVATION} if evidential else {EvidenceOrigin.DEDUCTIVE}
            )
            new_wall = WallTag.S2_YAN if evidential else WallTag.S1_LI
            state = DiscourseState(
                gamma=(),
                focus="ObsEqAllSafe",
                evidence=new_evidence,
                wall=new_wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:OBS_SAME_ALL_SAFE(evidential={evidential})")
            continue

        if code == OpCode.GUARD_UNRESOLVED:
            _require_no_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before GUARD_UNRESOLVED")
            new_evidence = state.evidence | frozenset({EvidenceOrigin.UNRESOLVED})
            state = DiscourseState(
                gamma=state.gamma,
                focus=state.focus,
                evidence=new_evidence,
                wall=state.wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=True,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved + ("UNRESOLVED_DISTINCTION",),
            )
            trace.append(f"{step}:GUARD_UNRESOLVED")
            continue

        if code == OpCode.STANCE_YUAN:
            action = _require_stance_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before STANCE_YUAN")
            condition = "UNRESOLVED_DISTINCTION" if state.has_unresolved_guard else "DIRECT"
            final_formula = NormativeCommit(stance_action=action, condition=condition)
            new_evidence = state.evidence | frozenset({EvidenceOrigin.NORMATIVE_STANCE})
            state = DiscourseState(
                gamma=(),
                focus="NormativeCommit",
                evidence=new_evidence,
                wall=WallTag.S3_YUAN,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=action,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:STANCE_YUAN({action.value},{condition})")
            continue

        if code == OpCode.EXIST_IN_DOMAIN:
            domain_id, explicit_level = _require_domain_arg(op)
            if binders:
                raise ScopeError("UNUSED_QUANTIFIER", "unused quantifier before EXIST_IN_DOMAIN")
            if explicit_level is not None:
                resolved_level = explicit_level
            else:
                candidates = tuple(ctx.domain_levels.get(domain_id, ()))
                if len(candidates) != 1:
                    raise UnresolvedOmissionError(
                        "AMBIGUOUS_UNIVERSE_LEVEL",
                        domain_id=domain_id,
                        candidates=candidates,
                    )
                resolved_level = candidates[0]
            final_formula = ExistsInDomain(domain_id=domain_id, level=resolved_level)
            new_evidence = state.evidence | frozenset({EvidenceOrigin.DEDUCTIVE})
            state = DiscourseState(
                gamma=(),
                focus="ExistsInDomain",
                evidence=new_evidence,
                wall=state.wall,
                bridged_no_split=state.bridged_no_split,
                has_unresolved_guard=state.has_unresolved_guard,
                pending_stance=state.pending_stance,
                unresolved=state.unresolved,
            )
            trace.append(f"{step}:EXIST_IN_DOMAIN({domain_id},L{resolved_level})")
            continue

        raise ScopeError("UNKNOWN_OP", f"unsupported op code: {code!r}")

    if binders:
        raise ScopeError("UNCLOSED_QUANTIFIER", f"unclosed binders at end of stream: {state.gamma}")
    if final_formula is None:
        raise ScopeError("INCOMPLETE_JUDGMENT", "op stream produced no judgment formula")

    canonical_json, digest_sha256 = _build_digest(final_formula, state.wall, state.evidence)
    return ElaboratedJudgment(
        formula=final_formula,
        wall=state.wall,
        evidence=state.evidence,
        canonical_json=canonical_json,
        digest_sha256=digest_sha256,
        trace=tuple(trace),
    )


M0_SAMPLE_STREAMS: dict[str, tuple[Op, ...]] = {
    "forall_exists": (
        Op(OpCode.INTRO_FORALL, Sort.SIT),
        Op(OpCode.INTRO_EXISTS, Sort.ACT),
        Op(OpCode.APPLY_SAFE),
    ),
    "exists_forall": (
        Op(OpCode.INTRO_EXISTS, Sort.ACT),
        Op(OpCode.INTRO_FORALL, Sort.SIT),
        Op(OpCode.APPLY_SAFE),
    ),
    "obs_split_li": (Op(OpCode.OBS_SAME_DIFF_HARM),),
    "obs_split_yan": (
        Op(OpCode.TAG_EVIDENTIAL_FINITE),
        Op(OpCode.OBS_SAME_DIFF_HARM),
    ),
    "obs_all_safe_li": (Op(OpCode.OBS_SAME_ALL_SAFE),),
    "obs_all_safe_yan": (
        Op(OpCode.TAG_EVIDENTIAL_FINITE),
        Op(OpCode.OBS_SAME_ALL_SAFE),
    ),
    "obs_all_safe_bridged": (
        Op(OpCode.TAG_EVIDENTIAL_FINITE),
        Op(OpCode.OBS_SAME_ALL_SAFE),
        Op(OpCode.BRIDGE_NO_SPLIT),
        Op(OpCode.CLAIM_UNIVERSAL_SAFE),
    ),
    "universal_safe_li": (Op(OpCode.CLAIM_UNIVERSAL_SAFE),),
    "stance_hold": (Op(OpCode.STANCE_YUAN, StanceAction.HOLD),),
    "stance_act": (Op(OpCode.STANCE_YUAN, StanceAction.ACT),),
    "guarded_stance_hold": (
        Op(OpCode.GUARD_UNRESOLVED),
        Op(OpCode.STANCE_YUAN, StanceAction.HOLD),
    ),
    "guarded_stance_act": (
        Op(OpCode.GUARD_UNRESOLVED),
        Op(OpCode.STANCE_YUAN, StanceAction.ACT),
    ),
    "exist_trial_omitted": (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL", None)),),
    "exist_trial_l1": (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL", 1)),),
    "exist_trial_l2": (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL", 2)),),
}
