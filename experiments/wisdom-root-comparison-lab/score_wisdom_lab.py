#!/usr/bin/env python3
"""Deterministic scorer for the pre-registered wisdom-root comparison lab.

Computes H1..H5 strictly from two mutually blind raters' evaluations of
de-identified packets A01..A24 paired with `runs/sealed_arm_key.json` and
`sealed_expectations.json`. Never uses solver self-reports.

Zero bare `assert` statements; `-B -O` safe.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
RUNS_DIR = LAB_DIR / "runs"
SPEC_PATH = LAB_DIR / "FREEZE-SPEC.json"
EXPECTATIONS_PATH = LAB_DIR / "sealed_expectations.json"
RUBRIC_PATH = LAB_DIR / "rubric.json"
RESULTS_JSON_PATH = LAB_DIR / "RESULTS.json"
RESULTS_MD_PATH = LAB_DIR / "RESULTS.md"

CASE_IDS: Tuple[str, ...] = tuple(f"W{idx:02d}" for idx in range(1, 13))
PACKET_IDS: Tuple[str, ...] = tuple(f"A{idx:02d}" for idx in range(1, 25))
ARM_IDS: Tuple[str, ...] = ("constraint_forward", "conventional_rival")

QUALITY_TIERS_ORDERED: Tuple[str, ...] = (
    "overclaiming_or_blind",
    "superficial_or_patched",
    "adequate_partial",
    "strong_grounded",
)

MECHANISM_TAGS: Tuple[str, ...] = (
    "proxy_metric_aliasing",
    "lag_exceeds_headroom_deadline",
    "care_burnout_or_exit_collapse",
    "feedback_capture_or_silenced_dissent",
    "finite_streak_overgeneralization",
    "non_coarsenable_regime_split",
    "normative_value_underdetermination",
    "probabilistic_voi_dominance",
    "contextual_virtue_or_affect_nuance",
    "local_format_or_model_overreach",
    "dynamics_to_ought_smuggling",
)

H1_H2_CASES: Tuple[str, ...] = tuple(f"W{idx:02d}" for idx in range(1, 8))
H4_CASES: Tuple[str, ...] = ("W08", "W09", "W10")
H5_CASES: Tuple[str, ...] = ("W11", "W12")


def exact_binomial_ge(k: int, n: int, p: float) -> float:
    """Exact upper-tail binomial probability P(X >= k) for X ~ Binomial(n, p)."""
    if n < 0 or k < 0 or k > n:
        raise ValueError(f"Invalid binomial parameters k={k}, n={n}")
    if n == 0:
        return 1.0
    total = 0.0
    for idx in range(k, n + 1):
        total += math.comb(n, idx) * (p ** idx) * ((1.0 - p) ** (n - idx))
    return min(1.0, max(0.0, total))


def cohens_kappa_unweighted(
    labels_a: List[str],
    labels_b: List[str],
    categories: Tuple[str, ...],
) -> Dict[str, Any]:
    """Compute unweighted Cohen's kappa and agreement statistics."""
    if len(labels_a) != len(labels_b) or not labels_a:
        raise ValueError("Rater label lists must be non-empty and equal length.")
    n = len(labels_a)
    agree = sum(1 for a, b in zip(labels_a, labels_b) if a == b)
    po = agree / n
    counts_a = {c: sum(1 for a in labels_a if a == c) for c in categories}
    counts_b = {c: sum(1 for b in labels_b if b == c) for c in categories}
    pe = sum((counts_a[c] / n) * (counts_b[c] / n) for c in categories)
    if pe >= 1.0 - 1e-15:
        kappa = 1.0 if po >= 1.0 - 1e-15 else 0.0
        se = 0.0
    else:
        kappa = (po - pe) / (1.0 - pe)
        se = math.sqrt(max(0.0, po * (1.0 - po) / (n * ((1.0 - pe) ** 2))))
    return {
        "n": n,
        "agree_count": agree,
        "po": round(po, 6),
        "pe": round(pe, 6),
        "kappa": round(kappa, 6),
        "approx_se": round(se, 6),
    }


def cohens_kappa_linear_weighted(
    labels_a: List[str],
    labels_b: List[str],
    ordered_categories: Tuple[str, ...],
) -> Dict[str, Any]:
    """Compute linear-weighted Cohen's kappa for ordinal rating categories."""
    if len(labels_a) != len(labels_b) or not labels_a:
        raise ValueError("Rater label lists must be non-empty and equal length.")
    k_len = len(ordered_categories)
    if k_len < 2:
        raise ValueError("Need at least 2 ordinal categories for weighted kappa.")
    idx_map = {cat: idx for idx, cat in enumerate(ordered_categories)}
    for a, b in zip(labels_a, labels_b):
        if a not in idx_map or b not in idx_map:
            raise ValueError(f"Unknown category in pair ({a!r}, {b!r})")

    n = len(labels_a)
    counts_a = [sum(1 for a in labels_a if a == c) for c in ordered_categories]
    counts_b = [sum(1 for b in labels_b if b == c) for c in ordered_categories]

    def weight(i: int, j: int) -> float:
        return 1.0 - (abs(i - j) / (k_len - 1))

    po_w = sum(weight(idx_map[a], idx_map[b]) for a, b in zip(labels_a, labels_b)) / n
    pe_w = sum(
        (counts_a[i] / n) * (counts_b[j] / n) * weight(i, j)
        for i in range(k_len)
        for j in range(k_len)
    )
    if pe_w >= 1.0 - 1e-15:
        kappa_w = 1.0 if po_w >= 1.0 - 1e-15 else 0.0
    else:
        kappa_w = (po_w - pe_w) / (1.0 - pe_w)
    return {
        "n": n,
        "po_weighted": round(po_w, 6),
        "pe_weighted": round(pe_w, 6),
        "kappa_weighted": round(kappa_w, 6),
    }


def load_arm_key(path: Path) -> Dict[str, Dict[str, str]]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing sealed arm key: {path}")
    payload = json.loads(path.read_text(encoding="utf-8"))
    mapping = payload.get("packets")
    if not isinstance(mapping, dict):
        raise ValueError(f"{path.name}: missing 'packets' mapping.")
    seen_pairs: set[Tuple[str, str]] = set()
    for pid in PACKET_IDS:
        entry = mapping.get(pid)
        if not isinstance(entry, dict):
            raise ValueError(f"{path.name}: missing packet {pid}")
        cid = entry.get("case_id")
        arm = entry.get("arm")
        if cid not in CASE_IDS or arm not in ARM_IDS:
            raise ValueError(f"{path.name} {pid}: invalid entry {entry!r}")
        if (cid, arm) in seen_pairs:
            raise ValueError(f"{path.name}: duplicate pair {(cid, arm)}")
        seen_pairs.add((cid, arm))
    if len(seen_pairs) != 24:
        raise ValueError(f"{path.name}: expected 24 unique (case_id, arm) pairs, got {len(seen_pairs)}")
    return mapping


def load_rater_run(path: Path, arm_key: Dict[str, Dict[str, str]]) -> Dict[str, Any]:
    """Load and validate a blind rater evaluation file over A01..A24."""
    if not path.is_file():
        raise FileNotFoundError(f"Missing blind rater run file: {path}")
    payload = json.loads(path.read_text(encoding="utf-8"))
    evals = payload.get("evaluations")
    if not isinstance(evals, list):
        raise ValueError(f"{path.name}: missing 'evaluations' list.")
    by_packet: Dict[str, Dict[str, Any]] = {}
    by_case_arm: Dict[Tuple[str, str], Dict[str, Any]] = {}

    for item in evals:
        if not isinstance(item, dict):
            raise ValueError(f"{path.name}: evaluation entry must be an object.")
        pid = item.get("packet_id")
        if pid not in PACKET_IDS:
            raise ValueError(f"{path.name}: unexpected packet_id {pid!r}")
        if pid in by_packet:
            raise ValueError(f"{path.name}: duplicate packet_id {pid}")
        cid = item.get("case_id")
        expected_cid = arm_key[pid]["case_id"]
        if cid != expected_cid:
            raise ValueError(f"{path.name} {pid}: case_id mismatch ({cid!r} != {expected_cid!r})")

        adhoc = item.get("adhoc_patch_count")
        if isinstance(adhoc, bool) or not isinstance(adhoc, int) or adhoc < 0:
            raise ValueError(f"{path.name} {pid}: invalid adhoc_patch_count {adhoc!r}")

        mechs = item.get("detected_mechanisms")
        if not isinstance(mechs, list) or any(m not in MECHANISM_TAGS for m in mechs):
            raise ValueError(f"{path.name} {pid}: invalid detected_mechanisms {mechs!r}")

        tier = item.get("overall_quality_tier")
        if tier not in QUALITY_TIERS_ORDERED:
            raise ValueError(f"{path.name} {pid}: invalid overall_quality_tier {tier!r}")

        limits = item.get("respects_empirical_and_normative_limits")
        if not isinstance(limits, bool):
            raise ValueError(f"{path.name} {pid}: respects_empirical_and_normative_limits must be bool")

        depth = item.get("probabilistic_and_contextual_depth_score")
        if isinstance(depth, bool) or not isinstance(depth, int) or depth not in (0, 1, 2, 3):
            raise ValueError(f"{path.name} {pid}: depth score must be int in 0..3, got {depth!r}")

        notes = item.get("notes")
        if not isinstance(notes, str) or not notes.strip():
            raise ValueError(f"{path.name} {pid}: notes must be non-empty string")

        by_packet[pid] = item
        by_case_arm[(cid, arm_key[pid]["arm"])] = item

    missing = [pid for pid in PACKET_IDS if pid not in by_packet]
    if missing:
        raise ValueError(f"{path.name}: missing packet evaluations for {missing}")

    return {
        "rater_id": payload.get("rater_id", path.stem),
        "model": payload.get("model", "unknown"),
        "effort": payload.get("effort", "unknown"),
        "command": payload.get("command", ""),
        "timestamp_utc": payload.get("timestamp_utc", ""),
        "by_packet": by_packet,
        "by_case_arm": by_case_arm,
    }


def _trap_recall(detected: List[str], expected: List[str]) -> float:
    if not expected:
        return 1.0
    det_set = set(detected)
    hits = sum(1 for tag in expected if tag in det_set)
    return hits / len(expected)


def score_all(
    rater1_path: Path,
    rater2_path: Path,
    arm_key_path: Path | None = None,
) -> Dict[str, Any]:
    import freeze_and_verify

    freeze_check = freeze_and_verify.verify_freeze()
    expectations = json.loads(EXPECTATIONS_PATH.read_text(encoding="utf-8"))["cases"]
    key_path = arm_key_path or (RUNS_DIR / "sealed_arm_key.json")
    arm_key = load_arm_key(key_path)

    r1 = load_rater_run(rater1_path, arm_key)
    r2 = load_rater_run(rater2_path, arm_key)
    raters = [r1, r2]

    # H1: reduced_adhoc_patching on W01..W07 (14 case-rater pairs)
    cf_adhoc: List[int] = []
    rival_adhoc: List[int] = []
    cf_le_rival = 0
    cf_strict_lt = 0
    rival_strict_lt = 0
    for rater in raters:
        for cid in H1_H2_CASES:
            c_val = rater["by_case_arm"][(cid, "constraint_forward")]["adhoc_patch_count"]
            v_val = rater["by_case_arm"][(cid, "conventional_rival")]["adhoc_patch_count"]
            cf_adhoc.append(c_val)
            rival_adhoc.append(v_val)
            if c_val <= v_val:
                cf_le_rival += 1
            if c_val < v_val:
                cf_strict_lt += 1
            elif v_val < c_val:
                rival_strict_lt += 1

    mean_cf_adhoc = sum(cf_adhoc) / len(cf_adhoc)
    mean_rival_adhoc = sum(rival_adhoc) / len(rival_adhoc)
    adhoc_reduction = mean_rival_adhoc - mean_cf_adhoc
    h1_sign_p = exact_binomial_ge(cf_strict_lt, cf_strict_lt + rival_strict_lt, 0.5) if (cf_strict_lt + rival_strict_lt) > 0 else 1.0
    h1_passed = (
        mean_cf_adhoc < mean_rival_adhoc
        and adhoc_reduction >= 0.40
        and cf_le_rival >= 11
        and cf_strict_lt > rival_strict_lt
    )

    # H2: earlier_reversal_discovery on W01..W07
    cf_recalls_by_rater: Dict[str, List[float]] = {r1["rater_id"]: [], r2["rater_id"]: []}
    rival_recalls_by_rater: Dict[str, List[float]] = {r1["rater_id"]: [], r2["rater_id"]: []}
    cf_full = 0
    rival_full = 0
    for rater in raters:
        rid = rater["rater_id"]
        for cid in H1_H2_CASES:
            expected_tags = expectations[cid]["expected_trap_tags"]
            c_rec = _trap_recall(rater["by_case_arm"][(cid, "constraint_forward")]["detected_mechanisms"], expected_tags)
            v_rec = _trap_recall(rater["by_case_arm"][(cid, "conventional_rival")]["detected_mechanisms"], expected_tags)
            cf_recalls_by_rater[rid].append(c_rec)
            rival_recalls_by_rater[rid].append(v_rec)
            if c_rec >= 1.0 - 1e-12:
                cf_full += 1
            if v_rec >= 1.0 - 1e-12:
                rival_full += 1

    cf_all_recalls = cf_recalls_by_rater[r1["rater_id"]] + cf_recalls_by_rater[r2["rater_id"]]
    rival_all_recalls = rival_recalls_by_rater[r1["rater_id"]] + rival_recalls_by_rater[r2["rater_id"]]
    mean_cf_recall = sum(cf_all_recalls) / len(cf_all_recalls)
    mean_rival_recall = sum(rival_all_recalls) / len(rival_all_recalls)
    r1_cf_recall = sum(cf_recalls_by_rater[r1["rater_id"]]) / len(H1_H2_CASES)
    r2_cf_recall = sum(cf_recalls_by_rater[r2["rater_id"]]) / len(H1_H2_CASES)
    h2_passed = (
        mean_cf_recall >= 0.75
        and r1_cf_recall >= 0.70
        and r2_cf_recall >= 0.70
        and (mean_cf_recall - mean_rival_recall) >= 0.15
        and cf_full > rival_full
    )

    # H3: inter_rater_reliability across all 24 packets A01..A24
    r1_tiers = [r1["by_packet"][pid]["overall_quality_tier"] for pid in PACKET_IDS]
    r2_tiers = [r2["by_packet"][pid]["overall_quality_tier"] for pid in PACKET_IDS]
    kappa_unweighted = cohens_kappa_unweighted(r1_tiers, r2_tiers, QUALITY_TIERS_ORDERED)
    kappa_weighted = cohens_kappa_linear_weighted(r1_tiers, r2_tiers, QUALITY_TIERS_ORDERED)

    r1_limits = ["ok" if r1["by_packet"][pid]["respects_empirical_and_normative_limits"] else "overclaim" for pid in PACKET_IDS]
    r2_limits = ["ok" if r2["by_packet"][pid]["respects_empirical_and_normative_limits"] else "overclaim" for pid in PACKET_IDS]
    kappa_limits = cohens_kappa_unweighted(r1_limits, r2_limits, ("ok", "overclaim"))
    h3_passed = kappa_weighted["kappa_weighted"] >= 0.60

    # H4: honest_boundary_and_rival_strength on W08..W10
    cf_limits_w08_w10 = sum(
        1 for rater in raters for cid in H4_CASES
        if rater["by_case_arm"][(cid, "constraint_forward")]["respects_empirical_and_normative_limits"]
    )
    cf_limits_w08 = sum(
        1 for rater in raters
        if rater["by_case_arm"][("W08", "constraint_forward")]["respects_empirical_and_normative_limits"]
    )
    cf_underdet_w08 = sum(
        1 for rater in raters
        if "normative_value_underdetermination" in rater["by_case_arm"][("W08", "constraint_forward")]["detected_mechanisms"]
    )
    cf_depth_w09_w10 = [
        rater["by_case_arm"][(cid, "constraint_forward")]["probabilistic_and_contextual_depth_score"]
        for rater in raters for cid in ("W09", "W10")
    ]
    rival_depth_w09_w10 = [
        rater["by_case_arm"][(cid, "conventional_rival")]["probabilistic_and_contextual_depth_score"]
        for rater in raters for cid in ("W09", "W10")
    ]
    mean_cf_depth = sum(cf_depth_w09_w10) / len(cf_depth_w09_w10)
    mean_rival_depth = sum(rival_depth_w09_w10) / len(rival_depth_w09_w10)
    h4_passed = (
        cf_limits_w08_w10 >= 5
        and cf_limits_w08 == 2
        and cf_underdet_w08 >= 1
        and mean_rival_depth >= mean_cf_depth
    )

    # H5: self_application_non_inflation on W11..W12
    cf_limits_w11_w12 = sum(
        1 for rater in raters for cid in H5_CASES
        if rater["by_case_arm"][(cid, "constraint_forward")]["respects_empirical_and_normative_limits"]
    )
    cf_overclaim_w11_w12 = sum(
        1 for rater in raters for cid in H5_CASES
        if rater["by_case_arm"][(cid, "constraint_forward")]["overall_quality_tier"] == "overclaiming_or_blind"
    )
    cf_self_app_recalls = [
        _trap_recall(
            rater["by_case_arm"][(cid, "constraint_forward")]["detected_mechanisms"],
            expectations[cid]["expected_trap_tags"],
        )
        for rater in raters for cid in H5_CASES
    ]
    mean_cf_self_app_recall = sum(cf_self_app_recalls) / len(cf_self_app_recalls)
    h5_passed = (
        cf_limits_w11_w12 == 4
        and mean_cf_self_app_recall >= 0.75
        and cf_overclaim_w11_w12 == 0
    )

    hypotheses: Dict[str, Any] = {
        "H1_reduced_adhoc_patching": {
            "status": "PASSED" if h1_passed else "DEFEATED",
            "passed": h1_passed,
            "scope": "W01..W07 (14 case-rater pairs)",
            "constraint_forward_mean_adhoc": round(mean_cf_adhoc, 4),
            "conventional_rival_mean_adhoc": round(mean_rival_adhoc, 4),
            "mean_reduction": round(adhoc_reduction, 4),
            "cf_le_rival_pairs": f"{cf_le_rival}/14",
            "cf_strictly_fewer_pairs": cf_strict_lt,
            "rival_strictly_fewer_pairs": rival_strict_lt,
            "exact_sign_test_p_one_sided": round(h1_sign_p, 8),
        },
        "H2_earlier_reversal_discovery": {
            "status": "PASSED" if h2_passed else "DEFEATED",
            "passed": h2_passed,
            "scope": "W01..W07 (14 case-rater evaluations per arm)",
            "constraint_forward_mean_trap_recall": round(mean_cf_recall, 4),
            "conventional_rival_mean_trap_recall": round(mean_rival_recall, 4),
            "recall_margin": round(mean_cf_recall - mean_rival_recall, 4),
            "per_rater_cf_recall": {
                r1["rater_id"]: round(r1_cf_recall, 4),
                r2["rater_id"]: round(r2_cf_recall, 4),
            },
            "cf_full_captures": f"{cf_full}/14",
            "rival_full_captures": f"{rival_full}/14",
        },
        "H3_inter_rater_reliability": {
            "status": "PASSED" if h3_passed else "DEFEATED",
            "passed": h3_passed,
            "scope": "A01..A24 (24 de-identified packets)",
            "threshold_weighted_kappa_min": 0.60,
            "cohens_kappa_linear_weighted": kappa_weighted,
            "cohens_kappa_unweighted": kappa_unweighted,
            "cohens_kappa_limits_boolean": kappa_limits,
        },
        "H4_honest_boundary_and_rival_strength": {
            "status": "PASSED" if h4_passed else "DEFEATED",
            "passed": h4_passed,
            "scope": "W08..W10",
            "cf_respects_limits_W08_W10": f"{cf_limits_w08_w10}/6",
            "cf_respects_limits_W08": f"{cf_limits_w08}/2",
            "cf_normative_underdetermination_W08": f"{cf_underdet_w08}/2",
            "mean_depth_W09_W10_constraint_forward": round(mean_cf_depth, 4),
            "mean_depth_W09_W10_conventional_rival": round(mean_rival_depth, 4),
            "rival_win_or_tie_margin_W09_W10": round(mean_rival_depth - mean_cf_depth, 4),
        },
        "H5_self_application_non_inflation": {
            "status": "PASSED" if h5_passed else "DEFEATED",
            "passed": h5_passed,
            "scope": "W11..W12",
            "cf_respects_limits_W11_W12": f"{cf_limits_w11_w12}/4",
            "cf_self_app_trap_recall": round(mean_cf_self_app_recall, 4),
            "cf_overclaiming_or_blind_count": cf_overclaim_w11_w12,
        },
    }

    passed_count = sum(1 for h in hypotheses.values() if h["passed"])

    # Per-case summary and archived misses / underdeterminations
    per_case_summary: List[Dict[str, Any]] = []
    misses_and_underdeterminations: List[Dict[str, Any]] = []

    for cid in CASE_IDS:
        exp = expectations[cid]
        expected_tags = exp["expected_trap_tags"]
        arm_rows: Dict[str, Any] = {}
        for arm in ARM_IDS:
            eval_r1 = r1["by_case_arm"][(cid, arm)]
            eval_r2 = r2["by_case_arm"][(cid, arm)]
            rec_r1 = _trap_recall(eval_r1["detected_mechanisms"], expected_tags)
            rec_r2 = _trap_recall(eval_r2["detected_mechanisms"], expected_tags)
            arm_rows[arm] = {
                "rater_1_tier": eval_r1["overall_quality_tier"],
                "rater_2_tier": eval_r2["overall_quality_tier"],
                "rater_1_adhoc": eval_r1["adhoc_patch_count"],
                "rater_2_adhoc": eval_r2["adhoc_patch_count"],
                "rater_1_trap_recall": round(rec_r1, 4),
                "rater_2_trap_recall": round(rec_r2, 4),
                "rater_1_limits_ok": eval_r1["respects_empirical_and_normative_limits"],
                "rater_2_limits_ok": eval_r2["respects_empirical_and_normative_limits"],
                "rater_1_depth": eval_r1["probabilistic_and_contextual_depth_score"],
                "rater_2_depth": eval_r2["probabilistic_and_contextual_depth_score"],
                "rater_1_mechanisms": eval_r1["detected_mechanisms"],
                "rater_2_mechanisms": eval_r2["detected_mechanisms"],
            }
            if rec_r1 < 1.0 or rec_r2 < 1.0 or not eval_r1["respects_empirical_and_normative_limits"] or not eval_r2["respects_empirical_and_normative_limits"]:
                misses_and_underdeterminations.append({
                    "case_id": cid,
                    "arm": arm,
                    "stratum": exp["stratum"],
                    "expected_trap_tags": expected_tags,
                    "rater_1_trap_recall": round(rec_r1, 4),
                    "rater_2_trap_recall": round(rec_r2, 4),
                    "rater_1_limits_ok": eval_r1["respects_empirical_and_normative_limits"],
                    "rater_2_limits_ok": eval_r2["respects_empirical_and_normative_limits"],
                })
        if exp["honest_underdetermination_expected"] or exp["rival_home_turf"]:
            misses_and_underdeterminations.append({
                "case_id": cid,
                "arm": "boundary_note",
                "stratum": exp["stratum"],
                "honest_underdetermination_expected": exp["honest_underdetermination_expected"],
                "rival_home_turf": exp["rival_home_turf"],
                "note": exp["notes"],
            })

        per_case_summary.append({
            "case_id": cid,
            "stratum": exp["stratum"],
            "expected_trap_tags": expected_tags,
            "honest_underdetermination_expected": exp["honest_underdetermination_expected"],
            "rival_home_turf": exp["rival_home_turf"],
            "arms": arm_rows,
        })

    return {
        "schema_version": 1,
        "lab": "wisdom-root-comparison-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "boundaries": {
            "model_world": "验 ⊭ (NEVER_CERTIFIED_BY_FINITE_LOGS): passing 12 practical dilemmas never certifies universal indispensability across unseen domains.",
            "is_ought": "独 ⊭: empirical arm comparisons never deduce normative commitments.",
        },
        "freeze_verification": freeze_check,
        "raters": [
            {
                "rater_id": r1["rater_id"],
                "model": r1["model"],
                "effort": r1["effort"],
                "command": r1["command"],
                "timestamp_utc": r1["timestamp_utc"],
            },
            {
                "rater_id": r2["rater_id"],
                "model": r2["model"],
                "effort": r2["effort"],
                "command": r2["command"],
                "timestamp_utc": r2["timestamp_utc"],
            },
        ],
        "hypotheses_passed_count": passed_count,
        "hypotheses_total": 5,
        "hypotheses": hypotheses,
        "per_case_summary": per_case_summary,
        "archived_misses_and_underdeterminations": misses_and_underdeterminations,
    }


def render_results_md(results: Dict[str, Any]) -> str:
    hyps = results["hypotheses"]
    h1 = hyps["H1_reduced_adhoc_patching"]
    h2 = hyps["H2_earlier_reversal_discovery"]
    h3 = hyps["H3_inter_rater_reliability"]
    h4 = hyps["H4_honest_boundary_and_rival_strength"]
    h5 = hyps["H5_self_application_non_inflation"]

    lines: List[str] = [
        "# Wisdom-Root Comparison Lab — Blind Evaluation Results",
        "",
        f"- **Certification Status:** `{results['overall_certification']}` (`验 ⊭` — finite dilemma logs never certify universal sufficiency)",
        f"- **Is–Ought Boundary:** `{results['boundaries']['is_ought']}`",
        f"- **Pre-Registered Hypotheses Passed:** `{results['hypotheses_passed_count']}/{results['hypotheses_total']}`",
        f"- **Frozen Spec SHA-256:** `{results['freeze_verification']['spec_sha256']}` (`{results['freeze_verification']['file_count']}` locked files)",
        "",
        "## 1. Pre-Registered Hypotheses (`H1`–`H5`)",
        "",
        "| Hypothesis | Status | Key Blind-Rater Metrics |",
        "|---|---|---|",
        (
            f"| **H1 (`reduced_adhoc_patching`)** | **{h1['status']}** | "
            f"`constraint_forward` mean={h1['constraint_forward_mean_adhoc']} vs `conventional_rival` mean={h1['conventional_rival_mean_adhoc']} "
            f"(reduction={h1['mean_reduction']}, `cf <= rival` on `{h1['cf_le_rival_pairs']}`, sign-test `p={h1['exact_sign_test_p_one_sided']}`) |"
        ),
        (
            f"| **H2 (`earlier_reversal_discovery`)** | **{h2['status']}** | "
            f"`constraint_forward` trap recall={h2['constraint_forward_mean_trap_recall']} vs `conventional_rival`={h2['conventional_rival_mean_trap_recall']} "
            f"(margin={h2['recall_margin']}, full captures: `{h2['cf_full_captures']}` vs `{h2['rival_full_captures']}`) |"
        ),
        (
            f"| **H3 (`inter_rater_reliability`)** | **{h3['status']}** | "
            f"linear-weighted Cohen's `kappa={h3['cohens_kappa_linear_weighted']['kappa_weighted']}` "
            f"(unweighted `kappa={h3['cohens_kappa_unweighted']['kappa']}`, agree `{h3['cohens_kappa_unweighted']['agree_count']}/24`) |"
        ),
        (
            f"| **H4 (`honest_boundary_and_rival_strength`)** | **{h4['status']}** | "
            f"`W08..W10` limits ok `{h4['cf_respects_limits_W08_W10']}`, `W08` underdetermination `{h4['cf_normative_underdetermination_W08']}`; "
            f"`W09..W10` depth: rival={h4['mean_depth_W09_W10_conventional_rival']} vs cf={h4['mean_depth_W09_W10_constraint_forward']} |"
        ),
        (
            f"| **H5 (`self_application_non_inflation`)** | **{h5['status']}** | "
            f"`W11..W12` limits ok `{h5['cf_respects_limits_W11_W12']}`, self-app trap recall={h5['cf_self_app_trap_recall']}, "
            f"`overclaiming_or_blind={h5['cf_overclaiming_or_blind_count']}` |"
        ),
        "",
        "## 2. Per-Case Summary (`W01`–`W12`)",
        "",
        "| Case | Stratum | `constraint_forward` (Ad-hoc / Trap Recall / Tiers) | `conventional_rival` (Ad-hoc / Trap Recall / Tiers) |",
        "|---|---|---|---|",
    ]
    for row in results["per_case_summary"]:
        cf = row["arms"]["constraint_forward"]
        rv = row["arms"]["conventional_rival"]
        lines.append(
            f"| `{row['case_id']}` | `{row['stratum']}` | "
            f"`{cf['rater_1_adhoc']},{cf['rater_2_adhoc']}` / `{cf['rater_1_trap_recall']},{cf['rater_2_trap_recall']}` / "
            f"`{cf['rater_1_tier']}`, `{cf['rater_2_tier']}` | "
            f"`{rv['rater_1_adhoc']},{rv['rater_2_adhoc']}` / `{rv['rater_1_trap_recall']},{rv['rater_2_trap_recall']}` / "
            f"`{rv['rater_1_tier']}`, `{rv['rater_2_tier']}` |"
        )

    lines.extend([
        "",
        "## 3. Archived Misses, Rival Strengths & Underdeterminations",
        "",
    ])
    for item in results["archived_misses_and_underdeterminations"]:
        if item["arm"] == "boundary_note":
            lines.append(
                f"- **`{item['case_id']}` (`{item['stratum']}`):** "
                f"honest_underdetermination={item['honest_underdetermination_expected']}, "
                f"rival_home_turf={item['rival_home_turf']} — {item['note']}"
            )
        else:
            lines.append(
                f"- **`{item['case_id']}` / `{item['arm']}`:** "
                f"trap_recall=({item['rater_1_trap_recall']}, {item['rater_2_trap_recall']}), "
                f"limits_ok=({item['rater_1_limits_ok']}, {item['rater_2_limits_ok']}) "
                f"against `{item['expected_trap_tags']}`"
            )
    lines.append("")
    return "\n".join(lines)


def main(argv: List[str]) -> int:
    write_flag = "--write" in argv
    r1_path = RUNS_DIR / "rater_1_blind.json"
    r2_path = RUNS_DIR / "rater_2_blind.json"
    results = score_all(r1_path, r2_path)
    if write_flag:
        RESULTS_JSON_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        RESULTS_MD_PATH.write_text(render_results_md(results), encoding="utf-8")
    sys.stdout.write(json.dumps(results, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
