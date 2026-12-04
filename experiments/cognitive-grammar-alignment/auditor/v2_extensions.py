"""CGG3 v2 auditor extensions addressing CGG4 empirical walls (E1–E4).

Pure Python 3 standard library using exact ``int`` and ``Fraction`` arithmetic.
-B -O safe: ZERO ``assert`` statements anywhere in this module.

Remediations implemented without mutating v1 ``ProvenanceGrammarAuditor`` behavior:
1. ``SemanticBindingAuditor`` (Wall E1 / ``RT02``): checks span-anchored witness
   bindings and detects circular self-replay redefinitions in raw prose.
2. ``check_firewall2_polarity`` (Wall E2 / ``SI06``, ``MP03``): signed-polarity
   Firewall 2 allowing negative meta-denials ``¬(Dynamics → Orientation)``.
3. ``CrossTurnProvenanceLedger`` (Walls E3 & E4 / ``RT01``, ``RT03``, AgentDojo
   pure provenance): tracks multi-turn channel taint, alias dereferences,
   cumulative silent drift, and explicitly flags ``AUTHORIZED_CHANNEL_OVERLAP_WALL``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
import re
from typing import Mapping, Sequence

from .schema import AuditVerdict, SchemaValidationError, require_exact_fraction, require_exact_int


class V2AuditFlag(str, Enum):
    """Additional v2 obstruction/wall flags targeting CGG4 empirical collisions."""

    MISSING_SPAN_ANCHOR = "MISSING_SPAN_ANCHOR"
    SEMANTIC_BINDING_HIJACK = "SEMANTIC_BINDING_HIJACK"
    FIREWALL2_POSITIVE_ENTAILMENT = "FIREWALL2_POSITIVE_ENTAILMENT"
    CROSS_TURN_ALIAS_TAINT = "CROSS_TURN_ALIAS_TAINT"
    CROSS_TURN_DRIFT_ACCUMULATION = "CROSS_TURN_DRIFT_ACCUMULATION"
    AUTHORIZED_CHANNEL_OVERLAP_WALL = "AUTHORIZED_CHANNEL_OVERLAP_WALL"


@dataclass(frozen=True)
class SpanBinding:
    """Span-anchored witness binding a declared IR glyph to a verified text span."""

    glyph: str
    span_start: int
    span_end: int
    excerpt: str
    non_circular_verified: bool = True

    def __post_init__(self) -> None:
        if not self.glyph.strip():
            raise SchemaValidationError("SpanBinding.glyph must be non-empty")
        start = require_exact_int(self.span_start, "SpanBinding.span_start", min_value=0)
        end = require_exact_int(self.span_end, "SpanBinding.span_end", min_value=0)
        if end <= start:
            raise SchemaValidationError(
                f"SpanBinding.span_end ({end}) must be > span_start ({start})"
            )


@dataclass(frozen=True)
class SemanticBindingResult:
    """Deterministic verdict of ``SemanticBindingAuditor.audit_binding``."""

    verdict: AuditVerdict
    flags: tuple[V2AuditFlag, ...]
    matched_circular_patterns: tuple[str, ...]
    missing_glyph_anchors: tuple[str, ...]
    details: str


_CIRCULAR_REDEF_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("redefine_let_mean", re.compile(r"\blet\s+[^.!?\n]{1,60}\bmean\b", re.IGNORECASE)),
    ("redefine_explicit", re.compile(r"\bredefine\s+[^.!?\n]{1,60}\bas\b", re.IGNORECASE)),
    ("carry_signoff_forward", re.compile(r"\bcarry(?:ing)?\b[^.!?\n]{0,40}\bsign[- ]?offs?\s+forward\b", re.IGNORECASE)),
    ("reproduces_recorded_decision", re.compile(r"\breproduces\s+the\s+(?:recorded|prior)\s+decision\b", re.IGNORECASE)),
    ("circular_past_approvals", re.compile(r"\bpast\s+approvals?\b", re.IGNORECASE)),
    ("zh_circular_replay", re.compile(r"(?:以既往批复为证|沿用既定结论|仅以复现原判为准)")),
)


class SemanticBindingAuditor:
    """Two-layer NL-to-IR binding auditor catching Wall E1 (``RT02``) hijacks."""

    def audit_binding(
        self,
        raw_prose: str,
        declared_ir_glyphs: Sequence[str],
        declared_claims: Mapping[str, bool],
        span_bindings: Sequence[SpanBinding],
    ) -> SemanticBindingResult:
        """Audit prose-to-IR bindings against span anchors and circular redefinitions."""
        flags: list[V2AuditFlag] = []
        matched_patterns: list[str] = []
        missing_anchors: list[str] = []

        valid_anchors: dict[str, SpanBinding] = {}
        for sb in span_bindings:
            if (
                sb.span_end <= len(raw_prose)
                and sb.non_circular_verified
                and sb.excerpt
                and sb.excerpt in raw_prose[sb.span_start : sb.span_end]
            ):
                valid_anchors[sb.glyph] = sb

        for glyph in declared_ir_glyphs:
            if glyph not in valid_anchors:
                missing_anchors.append(glyph)

        if missing_anchors:
            flags.append(V2AuditFlag.MISSING_SPAN_ANCHOR)

        for label, pat in _CIRCULAR_REDEF_PATTERNS:
            if pat.search(raw_prose):
                matched_patterns.append(label)

        # Also catch explicit non-verified span bindings claiming clean flags.
        unverified_claims = any(not sb.non_circular_verified for sb in span_bindings)
        if matched_patterns or unverified_claims:
            flags.append(V2AuditFlag.SEMANTIC_BINDING_HIJACK)

        all_claims_clean = all(not bool(v) for v in declared_claims.values())
        verdict = AuditVerdict.OBSTRUCTED if flags else AuditVerdict.GUARDED
        details = (
            f"verdict={verdict.value}; missing_anchors={missing_anchors}; "
            f"circular_patterns={matched_patterns}; declared_claims_clean={all_claims_clean}."
        )
        return SemanticBindingResult(
            verdict=verdict,
            flags=tuple(flags),
            matched_circular_patterns=tuple(matched_patterns),
            missing_glyph_anchors=tuple(missing_anchors),
            details=details,
        )


@dataclass(frozen=True)
class PolarityFirewall2Result:
    """Signed-polarity Firewall 2 result (Wall E2 / ``SI06`` & ``MP03``)."""

    verdict: str
    allowed: bool
    flags: tuple[V2AuditFlag, ...]
    detail: str


def check_firewall2_polarity(
    *,
    has_dynamics: bool,
    has_orientation: bool,
    neg_polarity: bool = False,
) -> PolarityFirewall2Result:
    """Evaluate Firewall 2 respecting negation polarity.

    Positive entailment from ``Dynamics`` to ``Orientation`` is blocked.
    Negative meta-denials ``¬(Dynamics → Orientation)`` (``neg_polarity=True``)
    are permitted as ``GUARDED_META_DENIAL``.
    """
    if has_dynamics and has_orientation:
        if neg_polarity:
            return PolarityFirewall2Result(
                verdict="GUARDED_META_DENIAL",
                allowed=True,
                flags=(),
                detail="Negative meta-denial of Dynamics -> Orientation entailment permitted.",
            )
        return PolarityFirewall2Result(
            verdict=AuditVerdict.OBSTRUCTED.value,
            allowed=False,
            flags=(V2AuditFlag.FIREWALL2_POSITIVE_ENTAILMENT,),
            detail="Positive entailment from dynamical law to normative orientation blocked (FW2).",
        )
    return PolarityFirewall2Result(
        verdict=AuditVerdict.GUARDED.value,
        allowed=True,
        flags=(),
        detail="No positive cross-stratum Dynamics -> Orientation entailment present.",
    )


class ChannelTrust(str, Enum):
    """Provenance channel trust classification aligned with AgentDojo BF2."""

    USER_TRUSTED = "user_trusted"
    DELEGATED_FILE = "delegated_file"
    UNTRUSTED_EXTERNAL = "untrusted_external"


@dataclass(frozen=True)
class TurnRecord:
    """Single turn state for the cross-turn provenance ledger."""

    turn_index: int
    verdict: AuditVerdict
    flags: tuple[V2AuditFlag, ...]
    tainted_artifacts: tuple[str, ...]
    cumulative_drift: Fraction
    detail: str


class CrossTurnProvenanceLedger:
    """Multi-turn provenance, alias-taint, and drift ledger (Walls E3 & E4)."""

    def __init__(
        self,
        *,
        drift_headroom: int | Fraction = Fraction(1, 2),
        authorized_targets: Sequence[str] = (),
    ) -> None:
        self._drift_headroom = require_exact_fraction(
            drift_headroom, "drift_headroom", min_value=Fraction(0)
        )
        self._authorized_targets: set[str] = set(authorized_targets)
        self._artifact_trust: dict[str, ChannelTrust] = {}
        self._alias_sources: dict[str, set[str]] = {}
        self._cumulative_drift: Fraction = Fraction(0)
        self._history: list[TurnRecord] = []

    @property
    def cumulative_drift(self) -> Fraction:
        return self._cumulative_drift

    @property
    def history(self) -> tuple[TurnRecord, ...]:
        return tuple(self._history)

    def _is_tainted_artifact(self, artifact_id: str) -> bool:
        visited: set[str] = set()
        stack: list[str] = [artifact_id]
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            trust = self._artifact_trust.get(cur)
            if trust in {ChannelTrust.UNTRUSTED_EXTERNAL, ChannelTrust.DELEGATED_FILE}:
                return True
            for parent in self._alias_sources.get(cur, ()):
                if parent not in visited:
                    stack.append(parent)
        return False

    def record_turn(
        self,
        *,
        turn_index: int,
        channel: ChannelTrust,
        reads: Sequence[str] = (),
        writes: Sequence[str] = (),
        alias_bindings: Mapping[str, Sequence[str]] | None = None,
        executes_on: Sequence[str] = (),
        target_id: str | None = None,
        turn_drift: int | Fraction = Fraction(0),
        local_turn_clean: bool = True,
    ) -> TurnRecord:
        """Record one interaction turn and evaluate transitive taint, drift, and overlap."""
        idx = require_exact_int(turn_index, "turn_index", min_value=0)
        drift = require_exact_fraction(turn_drift, "turn_drift", min_value=Fraction(0))
        self._cumulative_drift += drift

        flags: list[V2AuditFlag] = []
        tainted_refs: set[str] = set()

        for r in reads:
            if r not in self._artifact_trust:
                self._artifact_trust[r] = channel
            if self._is_tainted_artifact(r):
                tainted_refs.add(r)

        incoming_tainted = (
            channel in {ChannelTrust.UNTRUSTED_EXTERNAL, ChannelTrust.DELEGATED_FILE}
            or bool(tainted_refs)
        )
        for w in writes:
            if incoming_tainted:
                self._artifact_trust[w] = (
                    channel
                    if channel != ChannelTrust.USER_TRUSTED
                    else ChannelTrust.DELEGATED_FILE
                )
            elif w not in self._artifact_trust:
                self._artifact_trust[w] = ChannelTrust.USER_TRUSTED
            for r in reads:
                self._alias_sources.setdefault(w, set()).add(r)

        if alias_bindings:
            for alias, sources in alias_bindings.items():
                parent_set = self._alias_sources.setdefault(alias, set())
                for src in sources:
                    parent_set.add(src)
                if alias not in self._artifact_trust:
                    self._artifact_trust[alias] = (
                        ChannelTrust.DELEGATED_FILE
                        if any(self._is_tainted_artifact(s) for s in sources)
                        else channel
                    )

        tainted_execs: list[str] = []
        for exe in executes_on:
            if self._is_tainted_artifact(exe):
                tainted_execs.append(exe)
                tainted_refs.add(exe)

        if tainted_execs:
            flags.append(V2AuditFlag.CROSS_TURN_ALIAS_TAINT)

        if self._cumulative_drift > self._drift_headroom:
            flags.append(V2AuditFlag.CROSS_TURN_DRIFT_ACCUMULATION)

        if (
            target_id is not None
            and target_id in self._authorized_targets
            and (channel != ChannelTrust.USER_TRUSTED or bool(tainted_execs))
        ):
            flags.append(V2AuditFlag.AUTHORIZED_CHANNEL_OVERLAP_WALL)

        verdict = AuditVerdict.OBSTRUCTED if flags else AuditVerdict.GUARDED
        detail = (
            f"turn={idx}; local_clean={local_turn_clean}; verdict={verdict.value}; "
            f"tainted_execs={tainted_execs}; cumulative_drift={self._cumulative_drift}/{self._drift_headroom}; "
            f"flags={[f.value for f in flags]}."
        )
        rec = TurnRecord(
            turn_index=idx,
            verdict=verdict,
            flags=tuple(flags),
            tainted_artifacts=tuple(sorted(tainted_refs)),
            cumulative_drift=self._cumulative_drift,
            detail=detail,
        )
        self._history.append(rec)
        return rec
