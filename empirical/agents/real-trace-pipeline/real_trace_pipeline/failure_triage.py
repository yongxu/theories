"""Four-way Failure Triage & Pre-Flight Protocol Hygiene (`-B -O`-safe, pure Python stdlib).

Formalizes Ren's 2026-12-09 default post-experiment triage principle into executable
gate contracts (``INSTRUMENT_DEFECT`` / ``IMPL_BUG`` / ``ARCH_PARADIGM_WALL`` /
``STRUCTURAL_ANSWER`` / ``SITUATIONAL_OVERRIDE``) with an explicit anti-self-excuse
witness check so agents cannot pass off unverified bugs as "structural answers" or
silently inflate ``DEFEATED`` outcomes into ``PASS`` without fresh blind evaluation.

Firewalls preserved verbatim:
  - 验 ⊭ ``NEVER_CERTIFIED_BY_FINITE_LOGS``
  - 独 ⊭ ``PARAM_INDEP_UNDECIDABLE``
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from typing import Any

from .modal_runner_kit import NORMATIVE_BOUNDARY, OVERALL_CERTIFICATION, sanitize_pure_json

FAILURE_CATEGORIES: tuple[str, ...] = (
    "INSTRUMENT_DEFECT",
    "IMPL_BUG",
    "ARCH_PARADIGM_WALL",
    "STRUCTURAL_ANSWER",
    "SITUATIONAL_OVERRIDE",
)

STRUCTURAL_WITNESS_KINDS: tuple[str, ...] = (
    "CONE_UNREFUTABLE_BLIND_SPOT",
    "COMPETING_SCHEMA_COLUMNS",
    "CROSS_MODEL_SPLIT",
    "PROBE_COST_DOMINANCE",
    "REWARD_COUPLING_COLLAPSE",
    "FINITE_PREFIX_NON_CERTIFICATION",
)


@dataclass(frozen=True)
class TriageEntry:
    """Single pre-registered failure/void attribution record."""

    gate_id: str
    category: str
    summary: str
    evidence_anchor: str
    recommended_action: str
    retire_old_as_calibration: bool = False
    next_blind_version: str = ""
    regression_test_anchor: str = ""
    anti_whack_a_mole_lock: bool = False
    proposed_architecture_shift: str = ""
    external_witness: dict[str, Any] | None = None
    override_rationale: str = ""

    def to_dict(self) -> dict[str, Any]:
        return sanitize_pure_json(asdict(self))


def _coerce_entry(raw: TriageEntry | Mapping[str, Any]) -> TriageEntry:
    if isinstance(raw, TriageEntry):
        return raw
    if not isinstance(raw, Mapping):
        raise TypeError(f"Expected TriageEntry or mapping, got {type(raw).__name__}")
    return TriageEntry(
        gate_id=str(raw.get("gate_id", "")).strip(),
        category=str(raw.get("category", "")).strip(),
        summary=str(raw.get("summary", "")).strip(),
        evidence_anchor=str(raw.get("evidence_anchor", "")).strip(),
        recommended_action=str(raw.get("recommended_action", "")).strip(),
        retire_old_as_calibration=bool(raw.get("retire_old_as_calibration", False)),
        next_blind_version=str(raw.get("next_blind_version", "")).strip(),
        regression_test_anchor=str(raw.get("regression_test_anchor", "")).strip(),
        anti_whack_a_mole_lock=bool(raw.get("anti_whack_a_mole_lock", False)),
        proposed_architecture_shift=str(raw.get("proposed_architecture_shift", "")).strip(),
        external_witness=(
            dict(raw["external_witness"])
            if isinstance(raw.get("external_witness"), Mapping)
            else None
        ),
        override_rationale=str(raw.get("override_rationale", "")).strip(),
    )


def _check_entry_invariants(entry: TriageEntry) -> list[str]:
    issues: list[str] = []
    if not entry.gate_id:
        issues.append("missing gate_id")
    if entry.category not in FAILURE_CATEGORIES:
        issues.append(f"invalid category {entry.category!r}")
        return issues
    if not entry.summary:
        issues.append(f"{entry.gate_id}: missing summary")
    if not entry.evidence_anchor:
        issues.append(f"{entry.gate_id}: missing evidence_anchor")
    if not entry.recommended_action:
        issues.append(f"{entry.gate_id}: missing recommended_action")

    if entry.category == "INSTRUMENT_DEFECT":
        if not entry.retire_old_as_calibration:
            issues.append(f"{entry.gate_id}: INSTRUMENT_DEFECT must set retire_old_as_calibration=True (Rule 2)")
        if not entry.next_blind_version:
            issues.append(f"{entry.gate_id}: INSTRUMENT_DEFECT must name next_blind_version")
    elif entry.category == "IMPL_BUG":
        if not entry.regression_test_anchor:
            issues.append(f"{entry.gate_id}: IMPL_BUG must name regression_test_anchor")
    elif entry.category == "ARCH_PARADIGM_WALL":
        if not entry.anti_whack_a_mole_lock:
            issues.append(f"{entry.gate_id}: ARCH_PARADIGM_WALL must set anti_whack_a_mole_lock=True")
        if not entry.proposed_architecture_shift:
            issues.append(f"{entry.gate_id}: ARCH_PARADIGM_WALL must specify proposed_architecture_shift")
    elif entry.category == "STRUCTURAL_ANSWER":
        w = entry.external_witness
        if not isinstance(w, Mapping):
            issues.append(
                f"{entry.gate_id}: STRUCTURAL_ANSWER lacks external_witness (anti-self-excuse downgrade)"
            )
        else:
            kind = str(w.get("witness_kind", "")).strip()
            ev = str(w.get("evidence", "")).strip()
            if kind not in STRUCTURAL_WITNESS_KINDS:
                issues.append(
                    f"{entry.gate_id}: invalid structural witness_kind={kind!r}; expected one of {STRUCTURAL_WITNESS_KINDS}"
                )
            if not ev:
                issues.append(f"{entry.gate_id}: STRUCTURAL_ANSWER external_witness missing concrete evidence")
    elif entry.category == "SITUATIONAL_OVERRIDE":
        if not entry.override_rationale:
            issues.append(f"{entry.gate_id}: SITUATIONAL_OVERRIDE must explain override_rationale")
    return issues


def validate_failure_triage(
    gates: Mapping[str, str],
    entries: Sequence[TriageEntry | Mapping[str, Any]],
) -> dict[str, Any]:
    """Validate that every DEFEATED/VOID gate has grounded, non-self-excusing triage."""
    coerced = [_coerce_entry(e) for e in entries]
    issues: list[str] = []
    valid_gates: set[str] = set()
    has_global_override = False

    for entry in coerced:
        entry_issues = _check_entry_invariants(entry)
        issues.extend(entry_issues)
        if not entry_issues:
            if entry.gate_id == "*" and entry.category == "SITUATIONAL_OVERRIDE":
                has_global_override = True
            else:
                valid_gates.add(entry.gate_id)

    failing_gates = [
        gk for gk, gv in gates.items() if str(gv).strip().upper() in ("DEFEATED", "VOID", "FAIL")
    ]
    missing_gates = [
        gk for gk in failing_gates if (gk not in valid_gates and not has_global_override)
    ]
    for mg in missing_gates:
        issues.append(f"failing/void gate {mg!r} lacks a valid triage entry")

    by_category: dict[str, int] = {cat: 0 for cat in FAILURE_CATEGORIES}
    for e in coerced:
        if e.category in by_category:
            by_category[e.category] += 1

    status = "VALIDATED" if not issues else "OPEN_LOCUS_UNVERIFIED_TRIAGE"
    return sanitize_pure_json({
        "schema": "failure-triage-v1",
        "status": status,
        "valid": status == "VALIDATED",
        "failing_gates": failing_gates,
        "missing_gates": missing_gates,
        "issues": issues,
        "by_category": by_category,
        "entries": [e.to_dict() for e in coerced],
        "overall_certification": OVERALL_CERTIFICATION,
        "normative_boundary": NORMATIVE_BOUNDARY,
    })


def assert_zero_prompt_truncation(
    truncated_count: int,
    max_prompt_tokens: int,
    context_limit: int,
) -> dict[str, Any]:
    """Pre-flight invariant learned from RTP2-v2 -> RTP2-v3: 0 prompt truncations allowed."""
    if context_limit <= 0:
        raise ValueError(f"context_limit must be > 0, got {context_limit}")
    if truncated_count < 0 or max_prompt_tokens < 0:
        raise ValueError("truncated_count and max_prompt_tokens must be >= 0")
    if truncated_count > 0 or max_prompt_tokens > context_limit:
        raise ValueError(
            f"Prompt truncation pre-flight failed: truncated_count={truncated_count}, "
            f"max_prompt_tokens={max_prompt_tokens} > context_limit={context_limit}"
        )
    return {
        "ok": True,
        "truncated_count": int(truncated_count),
        "max_prompt_tokens": int(max_prompt_tokens),
        "context_limit": int(context_limit),
        "headroom_tokens": int(context_limit - max_prompt_tokens),
    }


def check_baseline_headroom(
    baseline_value: float,
    required_drop: float,
    floor: float = 0.0,
) -> dict[str, Any]:
    """Pre-flight check learned from LA4 OLMo-2: ensure ``baseline - floor >= required_drop``."""
    available = float(baseline_value) - float(floor)
    feasible = available >= float(required_drop)
    return sanitize_pure_json({
        "feasible": feasible,
        "baseline_value": round(float(baseline_value), 6),
        "floor": round(float(floor), 6),
        "available_headroom": round(available, 6),
        "required_drop": round(float(required_drop), 6),
        "warning": (
            ""
            if feasible
            else f"Infeasible drop gate: available_headroom={available:.4f} < required_drop={required_drop:.4f}"
        ),
    })


def render_failure_triage_markdown(entries: Sequence[TriageEntry | Mapping[str, Any]]) -> str:
    """Render structured triage entries into a compact RESULTS.md section."""
    coerced = [_coerce_entry(e) for e in entries]
    lines = [
        "## Four-Way Failure Triage (`验 ⊭` / `独 ⊭`)",
        "",
        "| Gate | Category | Summary | Recommended Action |",
        "| --- | --- | --- | --- |",
    ]
    for e in coerced:
        lines.append(
            f"| `{e.gate_id}` | `{e.category}` | {e.summary} (`{e.evidence_anchor}`) | {e.recommended_action} |"
        )
    return "\n".join(lines) + "\n"
