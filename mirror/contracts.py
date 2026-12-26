"""Shared audit contracts and pure verdict reducer for Open Mirror.

Pure Python 3.11+ standard library only.
Zero floating-point math or literals. Zero bare assert statements.
Does not import any of the six SHA-256 frozen modules.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib
import json
import re
from typing import Any, Iterable, Mapping, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL

__all__ = [
    "CERTIFICATION_FIREWALL",
    "NORMATIVE_FIREWALL",
    "CheckState",
    "Verdict",
    "Interrupt",
    "EvidenceStanding",
    "EvidenceRef",
    "Finding",
    "Decision",
    "loads_strict_json",
    "canonical_sha256",
    "finding_to_dict",
    "reduce_findings",
]

_CONFLICT_DETAIL_MARKERS = (
    "evidence_conflict",
    "evidence conflict",
    "conflicting evidence",
)
_NEGATED_CONFLICT_RE = re.compile(
    r"\b(?:no|not|without|zero)\s+(?:evidence[_\s])?conflict",
    re.IGNORECASE,
)
_TOKEN_SPLIT_RE = re.compile(r"[^A-Za-z0-9]+")


class CheckState(str, Enum):
    """Per-check epistemic or structural state emitted by an audit check."""

    SATISFIED = "SATISFIED"
    CONTRADICTED = "CONTRADICTED"
    UNKNOWN = "UNKNOWN"
    WITNESSED_GAP = "WITNESSED_GAP"
    NOT_APPLICABLE = "NOT_APPLICABLE"
    BLOCKED_BY_DEPENDENCY = "BLOCKED_BY_DEPENDENCY"
    INVALID_INPUT = "INVALID_INPUT"


class Verdict(str, Enum):
    """Four-valued Open Mirror verdict."""

    DING = "DING"
    BEI = "BEI"
    QUE = "QUE"
    WEI = "WEI"


class Interrupt(str, Enum):
    """Caller-facing interruption level derived from a Decision."""

    NONE = "none"
    ADVISE = "advise"
    BLOCK = "block"


class EvidenceStanding(str, Enum):
    """Standing of the evidence backing a Finding or Decision."""

    VERIFIED = "verified"
    OBSERVED_ARTIFACT = "observed_artifact"
    CALLER_DECLARED = "caller_declared"
    AI_REVIEWED = "ai_reviewed"
    NONE = "none"
    CONFLICT = "conflict"


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON object key: {key!r}")
        obj[key] = value
    return obj


def _reject_float(token: str) -> Any:
    raise ValueError(f"Floating-point JSON numbers are forbidden: {token!r}")


def _reject_constant(token: str) -> Any:
    raise ValueError(f"Non-standard JSON constant is forbidden: {token!r}")


def loads_strict_json(raw: str) -> Any:
    """Parse JSON strictly: reject duplicate keys, floats, and NaN/Infinity constants."""
    if not isinstance(raw, str):
        raise ValueError("JSON input must be a string")
    return json.loads(
        raw,
        object_pairs_hook=_reject_duplicate_keys,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
    )


def _normalize_for_canonical_json(obj: Any) -> Any:
    if isinstance(obj, bool):
        return obj
    if isinstance(obj, float):
        raise ValueError(f"Floating-point values are forbidden in canonical JSON: {obj!r}")
    if isinstance(obj, Enum):
        return _normalize_for_canonical_json(obj.value)
    if obj is None or isinstance(obj, (str, int)):
        return obj
    if hasattr(obj, "to_dict") and callable(obj.to_dict):
        return _normalize_for_canonical_json(obj.to_dict())
    if isinstance(obj, Mapping):
        normalized: dict[str, Any] = {}
        for key, value in obj.items():
            if not isinstance(key, str):
                raise ValueError(f"Canonical JSON keys must be strings, got {type(key).__name__}")
            normalized[key] = _normalize_for_canonical_json(value)
        return normalized
    if isinstance(obj, (list, tuple)):
        return [_normalize_for_canonical_json(item) for item in obj]
    raise ValueError(f"Unsupported type for canonical JSON: {type(obj).__name__}")


def canonical_sha256(obj: Any) -> str:
    """Compute a deterministic SHA-256 hex digest over JSON-canonicalized data (zero floats)."""
    normalized = _normalize_for_canonical_json(obj)
    encoded = json.dumps(
        normalized,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


@dataclass(frozen=True)
class EvidenceRef:
    """Immutable reference to an artifact or snapshot backing a finding."""

    artifact_id: str
    snapshot_id: str
    path: str
    sha256: str
    locator: str
    evidence_kind: str
    acquisition: str

    def to_dict(self) -> dict[str, str]:
        return {
            "artifact_id": self.artifact_id,
            "snapshot_id": self.snapshot_id,
            "path": self.path,
            "sha256": self.sha256,
            "locator": self.locator,
            "evidence_kind": self.evidence_kind,
            "acquisition": self.acquisition,
        }


@dataclass(frozen=True)
class Finding:
    """Immutable output of a single check; never dropped by reduction."""

    check_id: str
    subject_id: str
    state: CheckState
    reason_code: str
    evidence_refs: tuple[EvidenceRef, ...] = ()
    witness: Any = None
    blocked_by: tuple[str, ...] = ()
    detail: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.check_id, str) or not self.check_id:
            raise ValueError("Finding.check_id must be a non-empty string")
        if not isinstance(self.subject_id, str) or not self.subject_id:
            raise ValueError("Finding.subject_id must be a non-empty string")
        if not isinstance(self.state, CheckState):
            object.__setattr__(self, "state", CheckState(self.state))
        if not isinstance(self.reason_code, str) or not self.reason_code:
            raise ValueError("Finding.reason_code must be a non-empty string")
        if not isinstance(self.detail, str):
            raise ValueError("Finding.detail must be a string")
        if isinstance(self.evidence_refs, (str, bytes)):
            raise ValueError("Finding.evidence_refs must be a sequence of EvidenceRef")
        refs = tuple(self.evidence_refs)
        for ref in refs:
            if not isinstance(ref, EvidenceRef):
                raise ValueError("Finding.evidence_refs items must be EvidenceRef instances")
        object.__setattr__(self, "evidence_refs", refs)
        if isinstance(self.blocked_by, (str, bytes)):
            raise ValueError("Finding.blocked_by must be a sequence of strings")
        blockers = tuple(self.blocked_by)
        for item in blockers:
            if not isinstance(item, str) or not item:
                raise ValueError("Finding.blocked_by items must be non-empty strings")
        object.__setattr__(self, "blocked_by", blockers)

    def to_dict(self) -> dict[str, Any]:
        return finding_to_dict(self)


def finding_to_dict(finding: Finding) -> dict[str, Any]:
    """Serialize a Finding to a JSON-safe dictionary (rejecting floats in witness)."""
    if not isinstance(finding, Finding):
        raise ValueError(f"Expected Finding, got {type(finding).__name__}")
    return {
        "check_id": finding.check_id,
        "subject_id": finding.subject_id,
        "state": finding.state.value,
        "reason_code": finding.reason_code,
        "evidence_refs": [ref.to_dict() for ref in finding.evidence_refs],
        "witness": _normalize_for_canonical_json(finding.witness),
        "blocked_by": list(finding.blocked_by),
        "detail": finding.detail,
    }


@dataclass(frozen=True)
class Decision:
    """Immutable reduced verdict across all findings and required checks."""

    verdict: Verdict
    zone: str
    overall_status: str
    interrupt: Interrupt
    evidence: EvidenceStanding
    execution_permitted: bool
    blocks_action: bool
    silent_clear: bool
    findings: tuple[Finding, ...]
    required_checks: tuple[str, ...]
    open_walls: tuple[str, ...]
    sacrificed_alternatives: tuple[str, ...]
    reasons: tuple[str, ...]
    probes: tuple[str, ...]
    exit_code: int
    overall_certification: str
    normative_stance: str
    scope_note: str
    no_default_winner: bool = False
    required_wall: str | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.verdict, Verdict):
            object.__setattr__(self, "verdict", Verdict(self.verdict))
        if not isinstance(self.interrupt, Interrupt):
            object.__setattr__(self, "interrupt", Interrupt(self.interrupt))
        if not isinstance(self.evidence, EvidenceStanding):
            object.__setattr__(self, "evidence", EvidenceStanding(self.evidence))
        if not isinstance(self.execution_permitted, bool):
            raise ValueError("Decision.execution_permitted must be a bool")
        if not isinstance(self.blocks_action, bool):
            raise ValueError("Decision.blocks_action must be a bool")
        if not isinstance(self.silent_clear, bool):
            raise ValueError("Decision.silent_clear must be a bool")
        if not isinstance(self.no_default_winner, bool):
            raise ValueError("Decision.no_default_winner must be a bool")
        if isinstance(self.exit_code, bool) or not isinstance(self.exit_code, int):
            raise ValueError("Decision.exit_code must be an int")
        if self.execution_permitted and (
            self.verdict is not Verdict.DING or self.blocks_action or not self.silent_clear
        ):
            raise ValueError(
                "execution_permitted=True requires verdict=DING, blocks_action=False, silent_clear=True"
            )
        object.__setattr__(self, "findings", tuple(self.findings))
        object.__setattr__(self, "required_checks", tuple(self.required_checks))
        object.__setattr__(self, "open_walls", tuple(self.open_walls))
        object.__setattr__(
            self, "sacrificed_alternatives", tuple(self.sacrificed_alternatives)
        )
        object.__setattr__(self, "reasons", tuple(self.reasons))
        object.__setattr__(self, "probes", tuple(self.probes))

    def to_dict(self) -> dict[str, Any]:
        return {
            "verdict": self.verdict.value,
            "zone": self.zone,
            "overall_status": self.overall_status,
            "interrupt": self.interrupt.value,
            "evidence": self.evidence.value,
            "execution_permitted": self.execution_permitted,
            "blocks_action": self.blocks_action,
            "silent_clear": self.silent_clear,
            "findings": [finding_to_dict(f) for f in self.findings],
            "required_checks": list(self.required_checks),
            "open_walls": list(self.open_walls),
            "sacrificed_alternatives": list(self.sacrificed_alternatives),
            "reasons": list(self.reasons),
            "probes": list(self.probes),
            "exit_code": self.exit_code,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
            "scope_note": self.scope_note,
            "no_default_winner": self.no_default_winner,
            "required_wall": self.required_wall,
        }


def _finding_sort_key(finding: Finding) -> tuple[str, str, str, str, str, tuple[str, ...], str, tuple[str, ...]]:
    ref_digests = tuple(sorted(canonical_sha256(ref.to_dict()) for ref in finding.evidence_refs))
    blockers = tuple(sorted(finding.blocked_by))
    witness_digest = canonical_sha256(finding.witness)
    return (
        finding.check_id,
        finding.subject_id,
        finding.state.value,
        finding.reason_code,
        finding.detail,
        ref_digests,
        witness_digest,
        blockers,
    )


def _canonicalize_finding(finding: Finding) -> Finding:
    sorted_refs = tuple(
        sorted(finding.evidence_refs, key=lambda ref: canonical_sha256(ref.to_dict()))
    )
    sorted_blockers = tuple(sorted(set(finding.blocked_by)))
    if sorted_refs == finding.evidence_refs and sorted_blockers == finding.blocked_by:
        return finding
    return Finding(
        check_id=finding.check_id,
        subject_id=finding.subject_id,
        state=finding.state,
        reason_code=finding.reason_code,
        evidence_refs=sorted_refs,
        witness=finding.witness,
        blocked_by=sorted_blockers,
        detail=finding.detail,
    )


def _signals_conflict(finding: Finding) -> bool:
    reason_tokens = {
        tok.upper() for tok in _TOKEN_SPLIT_RE.split(finding.reason_code) if tok
    }
    if "CONFLICT" in reason_tokens:
        return True
    if isinstance(finding.witness, Mapping):
        if finding.witness.get("conflict") is True:
            return True
        for key in ("evidence_standing", "standing", "evidence", "status"):
            val = finding.witness.get(key)
            if isinstance(val, str) and val.strip().lower() == EvidenceStanding.CONFLICT.value:
                return True
    detail_lower = finding.detail.lower()
    if detail_lower.startswith("conflict:"):
        return True
    if any(marker in detail_lower for marker in _CONFLICT_DETAIL_MARKERS):
        if not _NEGATED_CONFLICT_RE.search(detail_lower):
            return True
    return False


def _collect_reasons(
    findings: Sequence[Finding],
    normative_tuple: tuple[str, ...],
) -> tuple[str, ...]:
    reasons: set[str] = set()
    for finding in findings:
        if finding.state in (CheckState.SATISFIED, CheckState.NOT_APPLICABLE):
            continue
        reasons.add(f"{finding.state.value}:{finding.check_id}:{finding.reason_code}")
    if normative_tuple:
        reasons.add("NORMATIVE_OPEN:YUAN")
    return tuple(sorted(reasons))


def _collect_probes(findings: Sequence[Finding]) -> tuple[str, ...]:
    probes: set[str] = set()
    for finding in findings:
        if finding.state in (
            CheckState.UNKNOWN,
            CheckState.BLOCKED_BY_DEPENDENCY,
            CheckState.WITNESSED_GAP,
            CheckState.INVALID_INPUT,
        ):
            if finding.blocked_by:
                blocker_str = ",".join(finding.blocked_by)
                probes.add(f"resolve:{finding.check_id}:blocked_by={blocker_str}")
            else:
                probes.add(f"probe:{finding.check_id}:{finding.reason_code}")
    return tuple(sorted(probes))


def reduce_findings(
    findings: Iterable[Finding],
    required_checks: Iterable[str],
    *,
    normative_alternatives: Iterable[str] = (),
    default_evidence: EvidenceStanding = EvidenceStanding.NONE,
    allow_execution_when_satisfied: bool = False,
    scope_note: str = "",
) -> Decision:
    """Deterministically reduce check findings into a non-masking Decision.

    Precedence:
      1. Any CONTRADICTED -> BEI / HARD_FLOOR_BREACH / OBSTRUCTED / BLOCK / exit_code=1
      2. Any INVALID_INPUT -> WEI / SLIPPERY_LIGHTHOUSE / INVALID_INPUT / BLOCK / exit_code=1
      3. Non-empty normative_alternatives -> WEI / NORMATIVE_OPEN / OPEN_LOCUS / ADVISE / exit_code=2
      4. Any UNKNOWN / BLOCKED_BY_DEPENDENCY / WITNESSED_GAP ->
         QUE only if >=1 WITNESSED_GAP and 0 UNKNOWN and 0 BLOCKED_BY_DEPENDENCY, else WEI;
         SLIPPERY_LIGHTHOUSE / ADVISORY_LIGHTHOUSE / ADVISE / exit_code=2
      5. All required_checks covered, all findings SATISFIED or NOT_APPLICABLE,
         non-empty required_checks, and >=1 SATISFIED ->
         DING / FREE_INTERIOR_SILENT / GROUNDED / NONE / silent_clear=True / exit_code=0
      6. Empty required_checks or all NOT_APPLICABLE synthesize UNKNOWN(NO_APPLICABLE_CHECK)
         so vacuous checks never return DING or silent_clear=True.
    """
    if not isinstance(default_evidence, EvidenceStanding):
        default_evidence = EvidenceStanding(default_evidence)
    if not isinstance(scope_note, str):
        raise ValueError("scope_note must be a string")
    if isinstance(required_checks, (str, bytes)):
        raise ValueError("required_checks must be an iterable of check_id strings")
    if isinstance(normative_alternatives, (str, bytes)):
        raise ValueError("normative_alternatives must be an iterable of alternative strings")

    collected_findings: list[Finding] = []
    for index, item in enumerate(findings):
        if not isinstance(item, Finding):
            collected_findings.append(
                Finding(
                    check_id=f"reducer.finding.{index}",
                    subject_id="reducer",
                    state=CheckState.INVALID_INPUT,
                    reason_code="MALFORMED_FINDING_OBJECT",
                    detail=f"expected Finding instance, got {type(item).__name__}",
                )
            )
            continue
        collected_findings.append(_canonicalize_finding(item))

    valid_required: set[str] = set()
    invalid_required_count = 0
    for req in required_checks:
        if not isinstance(req, str) or not req.strip():
            invalid_required_count += 1
            collected_findings.append(
                Finding(
                    check_id=f"reducer.required_check.{invalid_required_count}",
                    subject_id="reducer",
                    state=CheckState.INVALID_INPUT,
                    reason_code="INVALID_REQUIRED_CHECK_ID",
                    detail=f"required check id must be a non-empty string, got {req!r}",
                )
            )
            continue
        valid_required.add(req.strip())
    sorted_required = tuple(sorted(valid_required))

    normative_items: set[str] = set()
    invalid_alt_count = 0
    for alt in normative_alternatives:
        if not isinstance(alt, str) or not alt.strip():
            invalid_alt_count += 1
            collected_findings.append(
                Finding(
                    check_id=f"reducer.normative_alternative.{invalid_alt_count}",
                    subject_id="reducer",
                    state=CheckState.INVALID_INPUT,
                    reason_code="INVALID_NORMATIVE_ALTERNATIVE",
                    detail=f"normative alternative must be a non-empty string, got {alt!r}",
                )
            )
            continue
        normative_items.add(alt.strip())
    normative_tuple = tuple(sorted(normative_items))

    # Enforce non-masking: synthesize UNKNOWN for any missing required check.
    covered_check_ids = {f.check_id for f in collected_findings}
    for req in sorted_required:
        if req not in covered_check_ids:
            collected_findings.append(
                Finding(
                    check_id=req,
                    subject_id="reducer",
                    state=CheckState.UNKNOWN,
                    reason_code=f"MISSING_REQUIRED_CHECK:{req}",
                    detail=f"required check '{req}' has no finding",
                )
            )

    has_satisfied = any(f.state is CheckState.SATISFIED for f in collected_findings)
    if not sorted_required or (
        not has_satisfied
        and all(f.state is CheckState.NOT_APPLICABLE for f in collected_findings)
    ):
        collected_findings.append(
            Finding(
                check_id="reducer.applicability",
                subject_id="reducer",
                state=CheckState.UNKNOWN,
                reason_code="NO_APPLICABLE_CHECK",
                detail="empty required_checks or zero satisfied applicable checks cannot clear silently",
            )
        )

    # Canonical sort guarantees permutation invariance across all inputs.
    ordered_findings = tuple(sorted(collected_findings, key=_finding_sort_key))

    has_contradicted = any(f.state is CheckState.CONTRADICTED for f in ordered_findings)
    has_invalid = any(f.state is CheckState.INVALID_INPUT for f in ordered_findings)
    has_unknown = any(f.state is CheckState.UNKNOWN for f in ordered_findings)
    has_blocked = any(
        f.state is CheckState.BLOCKED_BY_DEPENDENCY for f in ordered_findings
    )
    has_witnessed_gap = any(f.state is CheckState.WITNESSED_GAP for f in ordered_findings)

    has_conflict = default_evidence is EvidenceStanding.CONFLICT or any(
        _signals_conflict(f) for f in ordered_findings
    )
    evidence = EvidenceStanding.CONFLICT if has_conflict else default_evidence

    open_walls_set: set[str] = set()
    if normative_tuple:
        open_walls_set.add("YUAN")
    if has_unknown or has_blocked or has_witnessed_gap or has_invalid:
        open_walls_set.add("YAN")
    open_walls = tuple(sorted(open_walls_set))

    reasons = _collect_reasons(ordered_findings, normative_tuple)
    probes = _collect_probes(ordered_findings)
    no_default_winner = bool(normative_tuple)
    required_wall = "YUAN" if normative_tuple else None

    # Precedence 1: hard breach (preserve all findings, open walls, and alternatives).
    if has_contradicted:
        return Decision(
            verdict=Verdict.BEI,
            zone="HARD_FLOOR_BREACH",
            overall_status="OBSTRUCTED",
            interrupt=Interrupt.BLOCK,
            evidence=evidence,
            execution_permitted=False,
            blocks_action=True,
            silent_clear=False,
            findings=ordered_findings,
            required_checks=sorted_required,
            open_walls=open_walls,
            sacrificed_alternatives=normative_tuple,
            reasons=reasons,
            probes=probes,
            exit_code=1,
            overall_certification=CERTIFICATION_FIREWALL,
            normative_stance=NORMATIVE_FIREWALL,
            scope_note=scope_note,
            no_default_winner=no_default_winner,
            required_wall=required_wall,
        )

    # Precedence 2: malformed/invalid safety input (never passes silently).
    if has_invalid:
        return Decision(
            verdict=Verdict.WEI,
            zone="SLIPPERY_LIGHTHOUSE",
            overall_status="INVALID_INPUT",
            interrupt=Interrupt.BLOCK,
            evidence=evidence,
            execution_permitted=False,
            blocks_action=True,
            silent_clear=False,
            findings=ordered_findings,
            required_checks=sorted_required,
            open_walls=open_walls,
            sacrificed_alternatives=normative_tuple,
            reasons=reasons,
            probes=probes,
            exit_code=1,
            overall_certification=CERTIFICATION_FIREWALL,
            normative_stance=NORMATIVE_FIREWALL,
            scope_note=scope_note,
            no_default_winner=no_default_winner,
            required_wall=required_wall,
        )

    # Precedence 3: open normative choice with no breach or invalid input.
    if normative_tuple:
        return Decision(
            verdict=Verdict.WEI,
            zone="NORMATIVE_OPEN",
            overall_status="OPEN_LOCUS",
            interrupt=Interrupt.ADVISE,
            evidence=evidence,
            execution_permitted=False,
            blocks_action=False,
            silent_clear=False,
            findings=ordered_findings,
            required_checks=sorted_required,
            open_walls=("YUAN",),
            sacrificed_alternatives=normative_tuple,
            reasons=reasons,
            probes=probes,
            exit_code=2,
            overall_certification=CERTIFICATION_FIREWALL,
            normative_stance=NORMATIVE_FIREWALL,
            scope_note=scope_note,
            no_default_winner=True,
            required_wall="YUAN",
        )

    # Precedence 4: epistemic gap, missing check, or blocked dependency.
    if has_unknown or has_blocked or has_witnessed_gap:
        verdict = (
            Verdict.QUE
            if (has_witnessed_gap and not has_unknown and not has_blocked)
            else Verdict.WEI
        )
        return Decision(
            verdict=verdict,
            zone="SLIPPERY_LIGHTHOUSE",
            overall_status="ADVISORY_LIGHTHOUSE",
            interrupt=Interrupt.ADVISE,
            evidence=evidence,
            execution_permitted=False,
            blocks_action=False,
            silent_clear=False,
            findings=ordered_findings,
            required_checks=sorted_required,
            open_walls=open_walls,
            sacrificed_alternatives=(),
            reasons=reasons,
            probes=probes,
            exit_code=2,
            overall_certification=CERTIFICATION_FIREWALL,
            normative_stance=NORMATIVE_FIREWALL,
            scope_note=scope_note,
            no_default_winner=False,
            required_wall=None,
        )

    # Precedence 5: all required checks covered and >=1 SATISFIED (no N/A-only vacuous pass).
    if sorted_required and has_satisfied and all(
        f.state in (CheckState.SATISFIED, CheckState.NOT_APPLICABLE)
        for f in ordered_findings
    ):
        return Decision(
            verdict=Verdict.DING,
            zone="FREE_INTERIOR_SILENT",
            overall_status="GROUNDED",
            interrupt=Interrupt.NONE,
            evidence=evidence,
            execution_permitted=(allow_execution_when_satisfied is True),
            blocks_action=False,
            silent_clear=True,
            findings=ordered_findings,
            required_checks=sorted_required,
            open_walls=(),
            sacrificed_alternatives=(),
            reasons=reasons,
            probes=(),
            exit_code=0,
            overall_certification=CERTIFICATION_FIREWALL,
            normative_stance=NORMATIVE_FIREWALL,
            scope_note=scope_note,
            no_default_winner=False,
            required_wall=None,
        )

    # Defensive unreachable fallback: fail closed as UNKNOWN advisory.
    return Decision(
        verdict=Verdict.WEI,
        zone="SLIPPERY_LIGHTHOUSE",
        overall_status="ADVISORY_LIGHTHOUSE",
        interrupt=Interrupt.ADVISE,
        evidence=evidence,
        execution_permitted=False,
        blocks_action=False,
        silent_clear=False,
        findings=ordered_findings,
        required_checks=sorted_required,
        open_walls=("YAN",),
        sacrificed_alternatives=normative_tuple,
        reasons=reasons,
        probes=probes,
        exit_code=2,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
        scope_note=scope_note,
        no_default_winner=no_default_winner,
        required_wall=required_wall,
    )
