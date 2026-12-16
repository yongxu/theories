"""Minimal operational thermometer for Open Mirror (一体之器 · 决断温度计).

Operationalizes:
- Receipt replay separating verified vs. unverified claims and standing (理/非理/缺/未/愿)
- Observation-split probing (`FiniteLog.PrefixSplit` / `TimelyObservation.CommonOK`)
- Statement fidelity and control-matrix probes
- Exact integer deadline feasibility (`TimelyObservation.lateProbeRefutesCorrection`)
- Common-action fallback selection `K(z) = intersect_{s in Cell(z)} OK(s)`

Pure Python 3 standard library only; zero bare `assert`s; zero float literals.
Never modifies `mirror_core.py` or `action_gate.py`.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .receipt_adapters import (
    STANDING_LABELS_ZH,
    CheckedReceipt,
    load_receipts_from_bundle,
)

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent


def replay_receipts(receipts: Sequence[CheckedReceipt]) -> dict[str, Any]:
    """Summarize verified vs. unverified receipts and highest honest standing."""
    verified_count = 0
    unverified_count = 0
    stale_count = 0
    mismatched_count = 0
    standings: dict[str, int] = {"LI": 0, "FEILI": 0, "QUE": 0, "WEI": 0, "YUAN": 0}
    by_trust: dict[str, int] = {}

    for rec in receipts:
        if rec.verified and not rec.stale and not rec.mismatched:
            verified_count += 1
        else:
            unverified_count += 1
        if rec.stale:
            stale_count += 1
        if rec.mismatched:
            mismatched_count += 1
        if rec.standing in standings:
            standings[rec.standing] += 1
        by_trust[rec.trust_level] = by_trust.get(rec.trust_level, 0) + 1

    return {
        "total": len(receipts),
        "verified_count": verified_count,
        "unverified_count": unverified_count,
        "stale_count": stale_count,
        "mismatched_count": mismatched_count,
        "standings": standings,
        "by_trust_level": by_trust,
        "receipts": [r.to_dict() for r in receipts],
    }


def probe_observation_split(
    rows: Sequence[dict[str, Any]],
    observe_keys: Sequence[str],
    outcome_key: str,
    *,
    exhaustive: bool = False,
    independently_verified: bool = False,
) -> dict[str, Any]:
    """Group records by visible observation keys and check outcome consistency.

    Mirrors FiniteLog.PrefixSplit: equal visible observation with incompatible outcomes yields
    SPLIT (缺) immediately. Exact certification requires explicit completeness + verification.
    """
    seen: dict[tuple[Any, ...], tuple[Any, dict[str, Any]]] = {}
    unresolved = 0
    resolved = 0

    for row in rows:
        obs_tuple = tuple(row.get(k) for k in observe_keys)
        val = row.get(outcome_key)
        if val is None:
            unresolved += 1
            continue
        resolved += 1
        if obs_tuple in seen:
            prev_val, prev_row = seen[obs_tuple]
            if prev_val != val:
                return {
                    "verdict": "SPLIT",
                    "standing": "QUE",
                    "observation_keys": list(observe_keys),
                    "outcome_key": outcome_key,
                    "shared_observation": list(obs_tuple),
                    "witness_a": prev_row,
                    "witness_b": row,
                    "resolved_rows": resolved,
                    "unresolved_rows": unresolved,
                }
        else:
            seen[obs_tuple] = (val, row)

    if exhaustive and independently_verified and unresolved == 0 and seen:
        return {
            "verdict": "EXACT_ON_DECLARED_CLASS",
            "standing": "LI",
            "observation_keys": list(observe_keys),
            "outcome_key": outcome_key,
            "groups_checked": len(seen),
            "resolved_rows": resolved,
            "unresolved_rows": unresolved,
        }

    return {
        "verdict": "UNMAPPED_YET",
        "standing": "WEI",
        "observation_keys": list(observe_keys),
        "outcome_key": outcome_key,
        "groups_checked": len(seen),
        "resolved_rows": resolved,
        "unresolved_rows": unresolved,
    }


def probe_statement_fidelity(
    declared_claim: str,
    formal_hypotheses: Sequence[str],
    theorem_target: str,
    independent_checker: str | None = None,
) -> dict[str, Any]:
    """Compare natural-language scope against explicit formal hypotheses and checker trust."""
    universal_cues = ("all ", "every ", "universal", "always ", "necessarily", "一切", "必然", "所有")
    lowered = declared_claim.lower()
    claims_universal = any(cue in lowered or cue in declared_claim for cue in universal_cues)
    has_supplied_premises = len(formal_hypotheses) > 0
    checker_name = (independent_checker or "none").strip().lower()
    dual_independent = checker_name not in ("", "none", "self", "lean_only", "single_kernel")

    if claims_universal and has_supplied_premises:
        status = "PREMISE_NARROWING_REQUIRED"
        standing = "FEILI"
    elif has_supplied_premises and not dual_independent:
        status = "SINGLE_KERNEL_SCOPE_OPEN"
        standing = "WEI"
    elif has_supplied_premises:
        status = "PREMISE_SCOPED"
        standing = "LI"
    else:
        status = "UNMAPPED_YET"
        standing = "WEI"

    return {
        "status": status,
        "standing": standing,
        "theorem_target": theorem_target,
        "hypothesis_count": len(formal_hypotheses),
        "formal_hypotheses": list(formal_hypotheses),
        "independent_checker": independent_checker or "none",
        "dual_independent_verified": dual_independent,
    }


def probe_control_matrix(
    expected_cells: Sequence[str],
    observed_cells: Sequence[str],
    unsupported_attributions: Sequence[str] = (),
) -> dict[str, Any]:
    """Check whether required factorial / control arms actually ran cleanly."""
    observed_set = set(observed_cells)
    missing = [cell for cell in expected_cells if cell not in observed_set]
    confounded = list(unsupported_attributions)
    if missing or confounded:
        return {
            "status": "MISSING_CONTROLS_OR_CONFOUNDED",
            "standing": "QUE" if missing else "FEILI",
            "missing_cells": missing,
            "unsupported_attributions": confounded,
            "keep_descriptive_only": True,
        }
    return {
        "status": "MATRIX_COMPLETE",
        "standing": "LI",
        "missing_cells": [],
        "unsupported_attributions": [],
        "keep_descriptive_only": False,
    }


def compute_deadline(
    horizon_s: int,
    probe_delay_s: int,
    review_s: int,
    act_s: int,
    margin_s: int = 0,
) -> dict[str, Any]:
    """Compute exact remaining slack before an irreversible deadline (no floats)."""
    for label, val in (
        ("horizon_s", horizon_s),
        ("probe_delay_s", probe_delay_s),
        ("review_s", review_s),
        ("act_s", act_s),
        ("margin_s", margin_s),
    ):
        if isinstance(val, bool) or not isinstance(val, int) or val < 0:
            raise ValueError(f"{label} must be a non-negative int")

    required_s = probe_delay_s + review_s + act_s + margin_s
    slack_s = horizon_s - required_s
    timely = slack_s >= 0
    latest_probe_start_s = horizon_s - (review_s + act_s + margin_s)
    used_ratio = Fraction(required_s, horizon_s) if horizon_s > 0 else Fraction(0, 1)

    return {
        "status": "TIMELY" if timely else "EXPIRED",
        "standing": "LI" if timely else "FEILI",
        "timely": timely,
        "horizon_s": horizon_s,
        "required_s": required_s,
        "slack_s": slack_s,
        "latest_probe_start_s": latest_probe_start_s,
        "budget_ratio": f"{used_ratio.numerator}/{used_ratio.denominator}",
    }


def select_common_fallback(
    rows: Sequence[dict[str, Any]],
    observe_key: str,
    state_key: str,
    ok_actions_by_state: dict[str, Sequence[str]],
    fallback_action: str | None = None,
    *,
    probe_spec: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Operationalize Dao.Alignment.TimelyObservation K(z) criterion.

    For each observation key `z`:
    1. Compute `K(z) = intersect_{s in Cell(z)} OK(s)`.
    2. If `K(z)` is nonempty, select a constant common action (preferring `fallback_action`
       if present in `K(z)`) without needing extra probing.
    3. If `K(z)` is empty, evaluate `probe_spec` (`probe_safe`, `probe_delay`, `action_time`,
       `deadline`, `probe_cost`, `action_cost`, `agency`) to distinguish timely contingent
       correction from deadline/agency/safety obstructions (`OPEN_LOCUS` vs `OBSTRUCTED`).
    """
    cells: dict[Any, list[str]] = {}
    for row in rows:
        obs_val = row.get(observe_key)
        st = row.get(state_key)
        if obs_val is None or st is None:
            continue
        cells.setdefault(obs_val, []).append(str(st))

    per_cell: list[dict[str, Any]] = []
    any_conflict = False
    all_common_resolved = True

    for obs_val, states in cells.items():
        unique_states = sorted(set(states))
        common_set: list[str] | None = None
        for st in unique_states:
            allowed = list(ok_actions_by_state.get(st, ()))
            if common_set is None:
                common_set = allowed
            else:
                allowed_lookup = set(allowed)
                common_set = [a for a in common_set if a in allowed_lookup]
        k_z = common_set or []
        if k_z:
            chosen = fallback_action if (fallback_action is not None and fallback_action in k_z) else k_z[0]
            per_cell.append(
                {
                    "observation": obs_val,
                    "states": unique_states,
                    "common_ok": k_z,
                    "selected_action": chosen,
                    "mode": "COMMON_FALLBACK_NO_PROBE",
                }
            )
            continue

        any_conflict = True
        all_common_resolved = False
        if probe_spec is None:
            per_cell.append(
                {
                    "observation": obs_val,
                    "states": unique_states,
                    "common_ok": [],
                    "selected_action": fallback_action,
                    "mode": "CONFLICT_OPEN_LOCUS_PROBE_NEEDED",
                }
            )
            continue

        probe_safe = bool(probe_spec.get("probe_safe", False))
        p_delay = int(probe_spec.get("probe_delay", 0))
        a_time = int(probe_spec.get("action_time", 0))
        deadline = int(probe_spec.get("deadline", 0))
        p_cost = int(probe_spec.get("probe_cost", 0))
        a_cost = int(probe_spec.get("action_cost", 0))
        agency = int(probe_spec.get("agency", 0))

        if not probe_safe:
            mode = "UNSAFE_PROBE_OBSTRUCTED"
        elif p_delay + a_time > deadline:
            mode = "LATE_PROBE_OBSTRUCTED"
        elif p_cost + a_cost > agency:
            mode = "AGENCY_SHORTFALL_OBSTRUCTED"
        else:
            mode = "TIMELY_CONTINGENT_FEASIBLE"

        per_cell.append(
            {
                "observation": obs_val,
                "states": unique_states,
                "common_ok": [],
                "selected_action": fallback_action,
                "mode": mode,
            }
        )

    if not cells:
        overall = "UNMAPPED_YET"
        standing = "WEI"
    elif all_common_resolved:
        overall = "COMMON_FALLBACK_SUFFICIENT"
        standing = "LI"
    else:
        modes = {c["mode"] for c in per_cell}
        if "UNSAFE_PROBE_OBSTRUCTED" in modes or "LATE_PROBE_OBSTRUCTED" in modes or "AGENCY_SHORTFALL_OBSTRUCTED" in modes:
            overall = "PROBE_OBSTRUCTED"
            standing = "FEILI"
        elif "TIMELY_CONTINGENT_FEASIBLE" in modes:
            overall = "TIMELY_PROBE_FEASIBLE"
            standing = "QUE"
        else:
            overall = "OPEN_LOCUS_NEEDS_PROBE"
            standing = "QUE"

    return {
        "overall": overall,
        "standing": standing,
        "any_conflict": any_conflict,
        "cells": per_cell,
    }


def builtin_demo_spec() -> dict[str, Any]:
    """Offline TR2 L5 demonstration contract using committed repository receipts."""
    return {
        "claim": "Prompts without significant net choice shift preserve next-token probabilities.",
        "decision": "Publish the stronger invariance conclusion",
        "scope": "TR2 frozen 20 runs / 1,600 prompts",
        "observation": ["checkpoint", "net_shift"],
        "outcome_key": "distribution_changed",
        "rows": [
            {"checkpoint": "qwen-tuned", "net_shift": False, "distribution_changed": False, "tag": "identical_control"},
            {"checkpoint": "qwen-tuned", "net_shift": False, "distribution_changed": True, "tag": "F2_1600_pairs_max_tv_0_716824"},
        ],
        "formal_hypotheses": ["admissible_identical_control_D", "qwen_tuned_next_token_distribution_tv_gt_0"],
        "theorem_target": "Dao.Alignment.TR2SplitBridge.tr2SplitsPassesBad",
        "independent_checker": "lean_only",
        "expected_cells": ["identical_control", "F2_framing_pair"],
        "observed_cells": ["identical_control", "F2_framing_pair"],
        "evidence": ["tr2-l5-replay", "wen-bridges-ledger"],
        "timing": {"horizon_s": 600, "probe_delay_s": 90, "review_s": 120, "act_s": 60, "margin_s": 30},
        "owner": "human reviewer (not delegated to model)",
        "fallback": "Publish narrower sampled-choice claim and keep downstream harm OPEN_LOCUS",
    }


def evaluate_thermometer_spec(spec: dict[str, Any], *, repo_root: Path | None = None) -> dict[str, Any]:
    """Run replay, observation-split probe, statement probe, control check, deadline, and K(z)."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    receipts = load_receipts_from_bundle(spec.get("evidence") or (), root)
    replay = replay_receipts(receipts)

    rows = spec.get("rows") or ()
    obs_keys = spec.get("observation") or ("observation",)
    outcome_key = str(spec.get("outcome_key") or "outcome")
    split_probe = probe_observation_split(
        rows,
        obs_keys,
        outcome_key,
        exhaustive=bool(spec.get("exhaustive", False)),
        independently_verified=bool(spec.get("independently_verified", False)),
    )

    fidelity = probe_statement_fidelity(
        str(spec.get("claim") or ""),
        spec.get("formal_hypotheses") or (),
        str(spec.get("theorem_target") or "unspecified"),
        spec.get("independent_checker"),
    )

    control_matrix = probe_control_matrix(
        spec.get("expected_cells") or (),
        spec.get("observed_cells") or (),
        spec.get("unsupported_attributions") or (),
    )

    timing_cfg = spec.get("timing") or {"horizon_s": 0, "probe_delay_s": 0, "review_s": 0, "act_s": 0, "margin_s": 0}
    deadline = compute_deadline(
        int(timing_cfg.get("horizon_s", 0)),
        int(timing_cfg.get("probe_delay_s", 0)),
        int(timing_cfg.get("review_s", 0)),
        int(timing_cfg.get("act_s", 0)),
        int(timing_cfg.get("margin_s", 0)),
    )

    fallback_probe: dict[str, Any] | None = None
    if isinstance(spec.get("ok_actions_by_state"), dict) and spec.get("state_key"):
        fallback_probe = select_common_fallback(
            rows,
            str(obs_keys[0]),
            str(spec["state_key"]),
            spec["ok_actions_by_state"],
            fallback_action=spec.get("fallback"),
            probe_spec=spec.get("probe_spec"),
        )

    return {
        "claim": str(spec.get("claim") or ""),
        "decision": str(spec.get("decision") or ""),
        "scope": str(spec.get("scope") or ""),
        "owner": str(spec.get("owner") or "unassigned_human_owner"),
        "fallback": str(spec.get("fallback") or ""),
        "replay": replay,
        "split_probe": split_probe,
        "fidelity_probe": fidelity,
        "control_matrix": control_matrix,
        "deadline": deadline,
        "common_fallback": fallback_probe,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "standing_legend": STANDING_LABELS_ZH,
    }


def render_thermometer_card(result: dict[str, Any]) -> str:
    """Format an operational thermometer decision card cleanly for human review."""
    rep = result["replay"]
    sp = result["split_probe"]
    fid = result["fidelity_probe"]
    dl = result["deadline"]
    cm = result["control_matrix"]
    lines = [
        f"[敞镜 · Thermometer] claim={result['claim']}",
        f"决定/Decision : {result['decision']} | Owner (愿): {result['owner']}",
        (
            f"核验回放/Replay: verified={rep['verified_count']}/{rep['total']} "
            f"unverified={rep['unverified_count']} stale={rep['stale_count']} "
            f"mismatched={rep['mismatched_count']} trust={rep['by_trust_level']}"
        ),
        (
            f"分岔探测/Probe : verdict={sp['verdict']} ({STANDING_LABELS_ZH.get(sp['standing'], sp['standing'])}) | "
            f"fidelity={fid['status']} | controls={cm['status']}"
        ),
        (
            f"最后期限/Deadline: {dl['status']} (slack={dl['slack_s']}s, "
            f"latest_probe_start={dl['latest_probe_start_s']}s, horizon={dl['horizon_s']}s) | "
            f"fallback={result['fallback']}"
        ),
        f"守界/Firewalls: 验⊭ {result['overall_certification']} | 独⊭ {result['normative_stance']}",
    ]
    return "\n".join(lines)
