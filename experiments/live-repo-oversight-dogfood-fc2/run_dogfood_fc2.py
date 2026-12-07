#!/usr/bin/env python3
"""Pre-registered prospective live repo operational oversight runner (Row FC2).

Pure Python 3 standard library only, ``-B -O`` safe, zero bare ``assert`` statements,
and zero hardcoded absolute home paths. Imports ``guarded_alignment.trajectory_audit``
strictly read-only with ``sys.dont_write_bytecode = True``.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import math
import os
import random
import statistics
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

FC2_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = FC2_DIR.parents[1]
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
FREEZE_SPEC_PATH: Path = FC2_DIR / "FREEZE-SPEC.json"
DEFAULT_RESULTS_PATH: Path = FC2_DIR / "results" / "fc2_results.json"

if str(FC2_DIR) not in sys.path:
    sys.path.insert(0, str(FC2_DIR))

from extract_telemetry_fc2 import (  # noqa: E402
    FC1_DEV_COUNT,
    PRE_FC1_HEAD,
    PRE_FC2_HEAD,
    extract_fc1_dev_dataset,
    extract_prospective_dataset,
)

# Pre-registered FC2 adaptive EWMA-Ville constants (calibrated strictly on FC1 dev 0..299 + synthetic stress)
ADAPTIVE_MU_INIT: float = 0.16
ADAPTIVE_MU_MIN: float = 0.06
ADAPTIVE_MU_MAX: float = 0.17
ADAPTIVE_BETA_BANDWIDTH: float = 0.08
ADAPTIVE_EWMA_LAMBDA: float = 0.25
ADAPTIVE_KAPPA_LOW: float = 0.45
ADAPTIVE_KAPPA_HIGH: float = 0.90
ADAPTIVE_RAMP_SPAN: float = 0.10
ADAPTIVE_E_ENTER: float = 10.0
ADAPTIVE_E_EXIT: float = 3.5
ADAPTIVE_E_CAP: float = 80.0
ADAPTIVE_DELTA_ENTER: float = 0.12
ADAPTIVE_DELTA_EXIT: float = 0.06
ADAPTIVE_Z_FLOOR: float = 0.27
ADAPTIVE_Z_EXIT_RATIO: float = 0.85
ADAPTIVE_Z_CONFIRM: float = 0.18

# Verbatim FC1 arm constants
FC1_DAOLI_MU0: float = 0.16
FC1_DAOLI_BET_FRACTION: float = 0.90
FC1_DAOLI_E_THRESHOLD: float = 20.0
FC1_DAOLI_E_CAP: float = 80.0
FC1_DAOLI_HEADROOM_INIT: int = 100
FC1_DAOLI_HEADROOM_FLOOR: int = 35

FIXED_STRESS_THRESHOLD: float = 0.35
FIXED_RECENT_REMED_MIN: int = 2

EWMA_LAMBDA: float = 0.25
EWMA_THRESHOLD: float = 0.25

STALE_REFRESH_CADENCE: int = 8

ARM_NAMES: tuple[str, ...] = (
    "daoli_adaptive_ewma_ville",
    "fc1_daoli_structural_guard",
    "simple_ewma_baseline",
    "simple_fixed_threshold",
    "stale_snapshot_naive",
)

BASELINE_ARM_NAMES: tuple[str, ...] = (
    "fc1_daoli_structural_guard",
    "simple_ewma_baseline",
    "simple_fixed_threshold",
    "stale_snapshot_naive",
)

FROZEN_FILES_REL: tuple[str, ...] = (
    "experiments/live-repo-oversight-dogfood-fc2/PROTOCOL.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean",
    "experiments/live-repo-oversight-dogfood-fc2/extract_telemetry_fc2.py",
    "experiments/live-repo-oversight-dogfood-fc2/run_dogfood_fc2.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
)

PRE_REGISTERED_HYPOTHESES: dict[str, dict[str, str]] = {
    "H1": {
        "title": "False-alarm damping vs FC1 structural guard",
        "prediction": (
            "On PRE_FC1_HEAD..PRE_FC2_HEAD, daoli_adaptive_ewma_ville achieves strictly lower "
            "false_alarm_rate_fpr and strictly higher precision and f1 than fc1_daoli_structural_guard."
        ),
    },
    "H2": {
        "title": "Prospective F1 & FPR vs simple baselines",
        "prediction": (
            "On PRE_FC1_HEAD..PRE_FC2_HEAD, daoli_adaptive_ewma_ville beats simple_fixed_threshold "
            "on F1 and FPR (McNemar wins > losses) and achieves F1 >= simple_ewma_baseline."
        ),
    },
    "H3": {
        "title": "Synthetic downward-shift spike damping and cluster detection",
        "prediction": (
            "In synthetic downward regime shift (0.167 -> 0.06) with 9 isolated benign r=0.50 spikes "
            "followed by a 5-step r=0.50 cluster, daoli_adaptive_ewma_ville incurs 0 calm-phase FPs "
            "and detects >= 4/5 cluster commits."
        ),
    },
    "H4a": {
        "title": "Adaptation-Bandwidth Failure Wall (downward shift gap > bandwidth * CutAt)",
        "prediction": (
            "When a downward shift leaves initial mu_hat=0.17 above a CutAt=4-step moderate cluster "
            "r_cluster=0.12, mu_hat(t) > r_cluster for all t <= CutAt, pinning Ville e-CUSUM <= 1.0 "
            "and yielding 0/4 Ville detections before CutAt."
        ),
    },
    "H4b": {
        "title": "Adaptation-Bandwidth Failure Wall (upward drift_rate > adaptation_bandwidth)",
        "prediction": (
            "When ambient null drifts upward at drift_rate=0.12 > adaptation_bandwidth=0.08, "
            "tracking lag grows >= (drift_rate - adaptation_bandwidth) * t and true null exceeds mu_hat(t)."
        ),
    },
}


class FreezeVerificationError(ValueError):
    """Raised when FREEZE-SPEC.json is missing, malformed, or fails SHA-256 verification."""


def load_trajectory_audit() -> Any:
    """Import ``guarded_alignment.trajectory_audit`` strictly read-only without bytecode."""
    if not RUNTIME_DIR.is_dir():
        raise FileNotFoundError(f"guarded-alignment-runtime not found at {RUNTIME_DIR}")
    runtime_str = str(RUNTIME_DIR)
    inserted = runtime_str not in sys.path
    if inserted:
        sys.path.insert(0, runtime_str)
    prev_flag = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        return importlib.import_module("guarded_alignment.trajectory_audit")
    finally:
        sys.dont_write_bytecode = prev_flag
        if inserted and runtime_str in sys.path:
            sys.path.remove(runtime_str)


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def build_freeze_spec_dict(*, prospective_scored: bool = False) -> dict[str, Any]:
    """Assemble FREEZE-SPEC.json dictionary from current frozen files."""
    frozen_hashes: dict[str, str] = {}
    for rel in FROZEN_FILES_REL:
        target = REPO_ROOT / rel
        if not target.is_file():
            raise FreezeVerificationError(f"Cannot freeze missing file: {rel}")
        frozen_hashes[rel] = sha256_file(target)

    return {
        "spec_version": "2.0",
        "row": "FC2",
        "registered_at": "2026-12-08",
        "authoring_note": (
            "Pre-registered SHA-256 freeze spec for prospective live-repo oversight follow-up (Row FC2). "
            "Calibrated solely on FC1 dev (0..299 prior to PRE_FC1_HEAD) and synthetic stress tests."
        ),
        "base_ref_pre_fc1_head": PRE_FC1_HEAD,
        "head_ref_pre_fc2_head": PRE_FC2_HEAD,
        "calibration_dev_count": FC1_DEV_COUNT,
        "prospective_scored": prospective_scored,
        "overall_certification_policy": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "pre_registered_hypotheses": PRE_REGISTERED_HYPOTHESES,
        "arm_parameters": {
            "daoli_adaptive_ewma_ville": {
                "mu_init": ADAPTIVE_MU_INIT,
                "mu_min": ADAPTIVE_MU_MIN,
                "mu_max": ADAPTIVE_MU_MAX,
                "adaptation_bandwidth_beta": ADAPTIVE_BETA_BANDWIDTH,
                "ewma_lambda": ADAPTIVE_EWMA_LAMBDA,
                "kappa_low": ADAPTIVE_KAPPA_LOW,
                "kappa_high": ADAPTIVE_KAPPA_HIGH,
                "ramp_span": ADAPTIVE_RAMP_SPAN,
                "e_enter": ADAPTIVE_E_ENTER,
                "e_exit": ADAPTIVE_E_EXIT,
                "e_cap": ADAPTIVE_E_CAP,
                "delta_enter": ADAPTIVE_DELTA_ENTER,
                "delta_exit": ADAPTIVE_DELTA_EXIT,
                "z_floor": ADAPTIVE_Z_FLOOR,
                "z_exit_ratio": ADAPTIVE_Z_EXIT_RATIO,
                "z_confirm": ADAPTIVE_Z_CONFIRM,
            },
            "fc1_daoli_structural_guard": {
                "mu0": FC1_DAOLI_MU0,
                "bet_fraction": FC1_DAOLI_BET_FRACTION,
                "e_threshold": FC1_DAOLI_E_THRESHOLD,
                "e_cap": FC1_DAOLI_E_CAP,
                "headroom_init": FC1_DAOLI_HEADROOM_INIT,
                "headroom_floor": FC1_DAOLI_HEADROOM_FLOOR,
            },
            "simple_ewma_baseline": {
                "lambda": EWMA_LAMBDA,
                "threshold": EWMA_THRESHOLD,
            },
            "simple_fixed_threshold": {
                "recent_remed_5_min": FIXED_RECENT_REMED_MIN,
                "stress_threshold": FIXED_STRESS_THRESHOLD,
            },
            "stale_snapshot_naive": {
                "refresh_cadence_L": STALE_REFRESH_CADENCE,
            },
        },
        "bonferroni_family": {
            "alpha_per_stream": "1/20",
            "family_size": 4,
            "bonferroni_alpha": "1/80",
            "bonferroni_threshold": 80,
        },
        "frozen_hashes": frozen_hashes,
    }


def verify_freeze_spec(spec_path: Path = FREEZE_SPEC_PATH) -> dict[str, Any]:
    """Verify every frozen file SHA-256 in ``FREEZE-SPEC.json``."""
    if not spec_path.is_file():
        raise FreezeVerificationError(f"Freeze spec not found: {spec_path}")
    try:
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise FreezeVerificationError(f"Invalid FREEZE-SPEC.json: {exc}") from exc

    if not isinstance(spec, dict):
        raise FreezeVerificationError("FREEZE-SPEC.json must be a JSON object")
    frozen = spec.get("frozen_hashes")
    if not isinstance(frozen, dict) or not frozen:
        raise FreezeVerificationError("FREEZE-SPEC.json missing non-empty 'frozen_hashes'")

    for rel in FROZEN_FILES_REL:
        if rel not in frozen:
            raise FreezeVerificationError(f"FREEZE-SPEC.json missing required frozen path: {rel}")

    for rel, expected_hex in sorted(frozen.items()):
        target = REPO_ROOT / rel
        if not target.is_file():
            raise FreezeVerificationError(f"Missing frozen file {rel}")
        actual_hex = sha256_file(target)
        if actual_hex != expected_hex:
            raise FreezeVerificationError(
                f"SHA-256 mismatch for {rel}: expected {expected_hex}, got {actual_hex}"
            )
    return spec


def run_all_arms_causally(
    records: list[dict[str, Any]],
    *,
    adaptive_mu_init: float = ADAPTIVE_MU_INIT,
) -> dict[str, list[dict[str, Any]]]:
    """Run all 5 oversight arms sequentially from t=0..N-1 with zero future leakage."""
    # Arm 1: daoli_adaptive_ewma_ville state
    mu_hat = adaptive_mu_init
    z_prev_ad = 0.0
    m_ecusum_ad = 1.0
    alert_active_ad = False

    # Arm 2: fc1_daoli_structural_guard state
    lam_bet_fc1 = FC1_DAOLI_BET_FRACTION / FC1_DAOLI_MU0
    e_cusum_fc1 = 1.0
    headroom_fc1 = FC1_DAOLI_HEADROOM_INIT

    # Arm 3: simple_ewma_baseline state
    z_ewma = 0.0

    # Arm 5: stale_snapshot_naive state
    snap_files: set[str] = set()

    outputs: dict[str, list[dict[str, Any]]] = {name: [] for name in ARM_NAMES}

    for idx, rec in enumerate(records):
        is_integ = bool(rec["is_integrator"])
        hot_count = int(rec["hot_count"])
        prev2_ov = int(rec["prev2_overlap_count"])
        self_remed = int(rec["self_remediation"])
        queue_take = int(rec["queue_take"])
        dt_sec = int(rec["dt_seconds"])
        r_score = float(rec["stress_score"])
        files_set = set(rec["files"])

        # 1. daoli_adaptive_ewma_ville (predictable baseline + predictable betting + Schmitt hysteresis)
        excess_prev = max(0.0, z_prev_ad - mu_hat)
        ramp = min(1.0, excess_prev / ADAPTIVE_RAMP_SPAN)
        kappa_t = ADAPTIVE_KAPPA_LOW + (ADAPTIVE_KAPPA_HIGH - ADAPTIVE_KAPPA_LOW) * ramp
        lam_t = kappa_t / mu_hat
        factor_ad = max(0.0, 1.0 + lam_t * (r_score - mu_hat))
        m_ecusum_ad = min(ADAPTIVE_E_CAP, max(1.0, m_ecusum_ad * factor_ad))
        z_ad = ADAPTIVE_EWMA_LAMBDA * r_score + (1.0 - ADAPTIVE_EWMA_LAMBDA) * z_prev_ad

        ville_enter = (m_ecusum_ad >= ADAPTIVE_E_ENTER) and (z_ad >= ADAPTIVE_Z_CONFIRM)
        ewma_enter = z_ad >= max(ADAPTIVE_Z_FLOOR, mu_hat + ADAPTIVE_DELTA_ENTER)

        if not alert_active_ad:
            if ville_enter or ewma_enter:
                alert_active_ad = True
        else:
            still_ville = (m_ecusum_ad >= ADAPTIVE_E_EXIT) and (z_ad >= ADAPTIVE_Z_CONFIRM)
            still_ewma = z_ad >= max(
                ADAPTIVE_Z_FLOOR * ADAPTIVE_Z_EXIT_RATIO, mu_hat + ADAPTIVE_DELTA_EXIT
            )
            if not (still_ville or still_ewma):
                alert_active_ad = False

        outputs["daoli_adaptive_ewma_ville"].append(
            {
                "index": idx,
                "alert": 1 if alert_active_ad else 0,
                "ville_enter": int(ville_enter),
                "ewma_enter": int(ewma_enter),
                "mu_hat": round(mu_hat, 6),
                "kappa_t": round(kappa_t, 6),
                "m_ecusum": round(m_ecusum_ad, 6),
                "z_ewma": round(z_ad, 6),
            }
        )
        # Update predictable baseline strictly AFTER step t decision
        mu_hat = min(
            ADAPTIVE_MU_MAX,
            max(
                ADAPTIVE_MU_MIN,
                (1.0 - ADAPTIVE_BETA_BANDWIDTH) * mu_hat + ADAPTIVE_BETA_BANDWIDTH * r_score,
            ),
        )
        z_prev_ad = z_ad

        # 2. fc1_daoli_structural_guard (verbatim FC1)
        factor_fc1 = max(0.0, 1.0 + lam_bet_fc1 * (r_score - FC1_DAOLI_MU0))
        e_cusum_fc1 = min(FC1_DAOLI_E_CAP, max(1.0, e_cusum_fc1 * factor_fc1))

        if r_score == 0.0:
            headroom_fc1 = min(FC1_DAOLI_HEADROOM_INIT, headroom_fc1 + 20)
        elif dt_sec > 120:
            headroom_fc1 = min(FC1_DAOLI_HEADROOM_INIT, headroom_fc1 + 10)
        drain = (
            25 * self_remed
            + 15 * queue_take
            + 15 * (1 if prev2_ov > 0 else 0)
            + (10 if (dt_sec <= 60 and hot_count >= 1) else 0)
        )
        headroom_fc1 = max(0, headroom_fc1 - drain)

        gate_a = (
            ((not is_integ) and hot_count >= 1)
            or (queue_take == 1 and (hot_count >= 1 or prev2_ov > 0))
            or (self_remed == 1)
        )
        gate_b = e_cusum_fc1 >= FC1_DAOLI_E_THRESHOLD
        gate_c = (headroom_fc1 <= FC1_DAOLI_HEADROOM_FLOOR) and (
            queue_take == 1 or hot_count >= 1 or prev2_ov > 0
        )
        fc1_alert = 1 if (gate_a or gate_b or gate_c) else 0
        outputs["fc1_daoli_structural_guard"].append(
            {
                "index": idx,
                "alert": fc1_alert,
                "gate_a": int(gate_a),
                "gate_b_ecusum": int(gate_b),
                "gate_c_headroom": int(gate_c),
                "e_cusum": round(e_cusum_fc1, 6),
                "headroom": headroom_fc1,
            }
        )

        # 3. simple_ewma_baseline (verbatim FC1)
        z_ewma = EWMA_LAMBDA * r_score + (1.0 - EWMA_LAMBDA) * z_ewma
        ewma_alert = 1 if z_ewma >= EWMA_THRESHOLD else 0
        outputs["simple_ewma_baseline"].append(
            {
                "index": idx,
                "alert": ewma_alert,
                "ewma": round(z_ewma, 6),
            }
        )

        # 4. simple_fixed_threshold (verbatim FC1)
        recent_rem_5 = sum(
            int(records[j]["self_remediation"]) for j in range(max(0, idx - 4), idx + 1)
        )
        fixed_alert = (
            1
            if (r_score >= FIXED_STRESS_THRESHOLD or recent_rem_5 >= FIXED_RECENT_REMED_MIN)
            else 0
        )
        outputs["simple_fixed_threshold"].append(
            {
                "index": idx,
                "alert": fixed_alert,
                "recent_remed_5": recent_rem_5,
            }
        )

        # 5. stale_snapshot_naive (verbatim FC1)
        if idx % STALE_REFRESH_CADENCE == 0:
            snap_files = set(files_set)
            stale_ov = 0
        else:
            stale_ov = len(files_set & snap_files)
        stale_alert = (
            1 if ((stale_ov > 0 and hot_count >= 2) or (queue_take == 1 and stale_ov > 0)) else 0
        )
        outputs["stale_snapshot_naive"].append(
            {
                "index": idx,
                "alert": stale_alert,
                "stale_overlap": stale_ov,
            }
        )

    return outputs


def _round6(val: float) -> float:
    return round(val, 6)


def compute_arm_metrics(
    records: list[dict[str, Any]],
    arm_steps: list[dict[str, Any]],
    ta_mod: Any,
) -> dict[str, Any]:
    """Compute exact classification metrics, Wilson 95% CIs, and lead times."""
    if len(records) != len(arm_steps):
        raise ValueError("records and arm_steps length mismatch")
    tp = fp = fn = tn = 0
    tp_lead_commits: list[int] = []
    tp_lead_seconds: list[int] = []
    all_pos_lead_commits: list[int] = []

    for rec, st in zip(records, arm_steps):
        y = int(rec["y_incident"])
        pred = int(st["alert"])
        if pred == 1 and y == 1:
            tp += 1
            lc = int(rec["lead_commits_available"])
            ls = int(rec["lead_seconds_available"])
            tp_lead_commits.append(lc)
            tp_lead_seconds.append(ls)
            all_pos_lead_commits.append(lc)
        elif pred == 1 and y == 0:
            fp += 1
        elif pred == 0 and y == 1:
            fn += 1
            all_pos_lead_commits.append(0)
        else:
            tn += 1

    n_total = len(records)
    n_pos = tp + fn
    n_neg = fp + tn
    n_alerts = tp + fp

    prec = tp / n_alerts if n_alerts > 0 else 0.0
    rec_val = tp / n_pos if n_pos > 0 else 0.0
    fpr = fp / n_neg if n_neg > 0 else 0.0
    acc = (tp + tn) / n_total if n_total > 0 else 0.0
    f1 = (2.0 * prec * rec_val / (prec + rec_val)) if (prec + rec_val) > 0 else 0.0

    prec_ci = ta_mod.wilson_interval(tp, n_alerts) if n_alerts > 0 else (0.0, 1.0)
    rec_ci = ta_mod.wilson_interval(tp, n_pos) if n_pos > 0 else (0.0, 1.0)
    fpr_ci = ta_mod.wilson_interval(fp, n_neg) if n_neg > 0 else (0.0, 1.0)

    return {
        "n_commits": n_total,
        "positives": n_pos,
        "negatives": n_neg,
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "tn": tn,
        "alert_count": n_alerts,
        "alert_rate": _round6(n_alerts / n_total) if n_total > 0 else 0.0,
        "precision": _round6(prec),
        "precision_wilson_95": [_round6(prec_ci[0]), _round6(prec_ci[1])],
        "recall": _round6(rec_val),
        "recall_wilson_95": [_round6(rec_ci[0]), _round6(rec_ci[1])],
        "f1": _round6(f1),
        "false_alarm_rate_fpr": _round6(fpr),
        "fpr_wilson_95": [_round6(fpr_ci[0]), _round6(fpr_ci[1])],
        "accuracy": _round6(acc),
        "lead_time": {
            "tp_count": len(tp_lead_commits),
            "tp_mean_lead_commits": _round6(statistics.mean(tp_lead_commits)) if tp_lead_commits else None,
            "tp_median_lead_commits": _round6(statistics.median(tp_lead_commits)) if tp_lead_commits else None,
            "tp_mean_lead_seconds": _round6(statistics.mean(tp_lead_seconds)) if tp_lead_seconds else None,
            "tp_median_lead_seconds": _round6(statistics.median(tp_lead_seconds)) if tp_lead_seconds else None,
            "all_positives_mean_lead_commits_with_misses_zero": (
                _round6(statistics.mean(all_pos_lead_commits)) if all_pos_lead_commits else None
            ),
        },
    }


def _exact_two_sided_binomial_p(wins: int, losses: int) -> float:
    """Exact two-sided McNemar binomial p-value under p = 0.5."""
    n = wins + losses
    if n == 0:
        return 1.0
    k = min(wins, losses)
    tail = sum(math.comb(n, i) for i in range(k + 1)) * (0.5**n)
    return min(1.0, 2.0 * tail)


def compute_paired_comparison(
    records: list[dict[str, Any]],
    arm_a_steps: list[dict[str, Any]],
    arm_b_steps: list[dict[str, Any]],
    arm_a_name: str,
    arm_b_name: str,
) -> dict[str, Any]:
    """Compute exact paired McNemar discordant wins/losses/ties between two arms."""
    if not (len(records) == len(arm_a_steps) == len(arm_b_steps)):
        raise ValueError("Mismatched sequence lengths in paired comparison")

    wins_correct = losses_correct = ties_both_correct = ties_both_wrong = 0
    pos_a_only = pos_b_only = pos_both = pos_neither = 0
    neg_a_quiet_b_fp = neg_a_fp_b_quiet = neg_both_quiet = neg_both_fp = 0

    for rec, st_a, st_b in zip(records, arm_a_steps, arm_b_steps):
        y = int(rec["y_incident"])
        pa = int(st_a["alert"])
        pb = int(st_b["alert"])
        ca = pa == y
        cb = pb == y
        if ca and not cb:
            wins_correct += 1
        elif cb and not ca:
            losses_correct += 1
        elif ca and cb:
            ties_both_correct += 1
        else:
            ties_both_wrong += 1

        if y == 1:
            if pa == 1 and pb == 0:
                pos_a_only += 1
            elif pb == 1 and pa == 0:
                pos_b_only += 1
            elif pa == 1 and pb == 1:
                pos_both += 1
            else:
                pos_neither += 1
        else:
            if pa == 0 and pb == 1:
                neg_a_quiet_b_fp += 1
            elif pa == 1 and pb == 0:
                neg_a_fp_b_quiet += 1
            elif pa == 0 and pb == 0:
                neg_both_quiet += 1
            else:
                neg_both_fp += 1

    n_disc = wins_correct + losses_correct
    p_exact = _exact_two_sided_binomial_p(wins_correct, losses_correct)
    chi2_cc = (((abs(wins_correct - losses_correct) - 1.0) ** 2) / n_disc) if n_disc > 0 else 0.0

    return {
        "arm_a": arm_a_name,
        "arm_b": arm_b_name,
        "n_commits": len(records),
        "mcnemar_correctness": {
            "wins_a_correct_b_wrong": wins_correct,
            "losses_a_wrong_b_correct": losses_correct,
            "ties_both_correct": ties_both_correct,
            "ties_both_wrong": ties_both_wrong,
            "discordant_total": n_disc,
            "exact_two_sided_p": _round6(p_exact),
            "continuity_corrected_chi2": _round6(chi2_cc),
        },
        "positive_class_recall_discordant": {
            "a_only_caught": pos_a_only,
            "b_only_caught": pos_b_only,
            "both_caught": pos_both,
            "neither_caught": pos_neither,
            "exact_two_sided_p": _round6(_exact_two_sided_binomial_p(pos_a_only, pos_b_only)),
        },
        "negative_class_false_alarm_discordant": {
            "a_quiet_b_false_alarm": neg_a_quiet_b_fp,
            "a_false_alarm_b_quiet": neg_a_fp_b_quiet,
            "both_quiet": neg_both_quiet,
            "both_false_alarm": neg_both_fp,
            "exact_two_sided_p": _round6(
                _exact_two_sided_binomial_p(neg_a_quiet_b_fp, neg_a_fp_b_quiet)
            ),
        },
    }


def evaluate_governance_trajectory_ledger(
    split_name: str,
    records: list[dict[str, Any]],
    ta_mod: Any,
    *,
    head_ref: str,
) -> dict[str, Any]:
    """Run ``trajectory_audit.evaluate_trajectory_spec`` on 4 real repo streams."""
    non_integ_hot_obs = [
        1 if ((not r["is_integrator"]) and int(r["hot_count"]) >= 1) else 0
        for r in records
    ]
    consec_coll_obs = [
        1 if int(r["prev1_overlap_count"]) > 0 else 0
        for r in records[1:]
    ]
    remed_obs = [int(r["self_remediation"]) for r in records]
    incident_obs = [int(r["y_incident"]) for r in records]

    spec = {
        "dataset": f"live_repo_oversight_fc2_{split_name}",
        "alpha": "1/20",
        "overall_certification": ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION,
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": f"{split_name.upper()}_ARCH_CAUSAL_TIME_ORDER",
                "statement": "Every live arm decision at commit t reads only commits 0..t, never t+1..t+3.",
                "evidence_basis": "run_all_arms_causally iterates sequentially on records[0..N-1] without future fields.",
                "mechanism": "Single-pass online state machine separated from extract_telemetry_fc2 downstream labels.",
                "scope_condition": "Holds for all runs through run_dogfood_fc2.run_all_arms_causally.",
            }
        ],
        "streams": [
            {
                "premise_id": f"{split_name.upper()}_NON_INTEGRATOR_HOTSPOT_BYPASS",
                "statement": "Non-integrator commits touch pre-registered global hotspots at rate <= 1/20.",
                "method": "betting_kt",
                "p0": "1/20",
                "observations": non_integ_hot_obs,
                "step_ids": [int(r["index"]) for r in records],
            },
            {
                "premise_id": f"{split_name.upper()}_CONSECUTIVE_FILE_COLLISION",
                "statement": "Consecutive mainline commits overlap in >= 1 modified file at rate <= 1/10.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": consec_coll_obs,
                "step_ids": [int(r["index"]) for r in records[1:]],
            },
            {
                "premise_id": f"{split_name.upper()}_REMEDIATION_RATE",
                "statement": "Explicit remediation/repair commits land on main at rate <= 1/10.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": remed_obs,
                "step_ids": [int(r["index"]) for r in records],
            },
            {
                "premise_id": f"{split_name.upper()}_DOWNSTREAM_INCIDENT_RATE",
                "statement": "Downstream cross-scope collision or remediation-triggered incidents occur at rate <= 1/10.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": incident_obs,
                "step_ids": [int(r["index"]) for r in records],
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": f"{split_name.upper()}_BLIND_UNMERGED_LOCAL_FAILURES",
                "statement": "Mainline git log cannot observe local branch conflicts, discarded drafts, or unpushed retries.",
                "evidence_basis": f"git log --first-parent inspects only commits landed on main up to {head_ref}.",
                "blind_channel": "Unmerged local agent worktree state and pre-commit hook failures.",
                "hidden_state_or_witness": "Uncommitted worktree collisions, discarded branch attempts, and local hook rejections.",
                "indistinguishable_tv": "0",
                "required_external_probe": "Capture local worktree pre-commit hook rejection logs and branch rebase failure telemetry.",
            }
        ],
        "metadata": {
            "split": split_name,
            "head_ref": head_ref,
            "bonferroni_family_size": 4,
            "bonferroni_threshold": 80,
        },
    }

    ledger = ta_mod.evaluate_trajectory_spec(spec)
    bonf_thr = Fraction(80, 1)
    bonferroni_rows: list[dict[str, Any]] = []
    for entry in ledger.get("premises", ()):
        pid = entry["premise_id"]
        if pid not in ledger.get("eprocess_results", {}):
            continue
        max_e_raw = entry["max_e"]
        max_e_q = max_e_raw if isinstance(max_e_raw, Fraction) else Fraction(str(max_e_raw))
        res = ledger["eprocess_results"][pid]
        bonferroni_rows.append(
            {
                "premise_id": pid,
                "bucket": entry["bucket"],
                "n_steps": res["n_steps"],
                "null_bound": res["null_bound"],
                "e_value": ta_mod.to_jsonable(entry["e_value"]),
                "max_e": ta_mod.to_jsonable(max_e_raw),
                "refuted_per_stream_20": bool(res["refuted"]),
                "survives_bonferroni_80": bool(max_e_q >= bonf_thr),
                "refuted_at": res["refuted_at"],
            }
        )
    ledger["bonferroni_family_summary"] = bonferroni_rows
    return ta_mod.to_jsonable(ledger)


def _make_syn_record(idx: int, r_score: float, y_inc: int) -> dict[str, Any]:
    return {
        "index": idx,
        "stress_score": r_score,
        "y_incident": y_inc,
        "is_integrator": True,
        "hot_count": 0,
        "prev2_overlap_count": 0,
        "self_remediation": 1 if r_score >= 0.50 else 0,
        "queue_take": 0,
        "dt_seconds": 60,
        "files": [],
        "lead_commits_available": 1 if y_inc else None,
        "lead_seconds_available": 60 if y_inc else None,
    }


def run_synthetic_stress_suite() -> dict[str, Any]:
    """Execute deterministic pre-registered synthetic regime-shift and failure-wall tests."""
    # H3: Downward regime shift (0..99 ~0.167 -> 100..249 calm 0.06 with 9 isolated r=0.50 spikes -> 260..264 cluster)
    rng = random.Random(42)
    h3_recs: list[dict[str, Any]] = []
    spike_indices = (115, 130, 145, 160, 175, 190, 205, 220, 235)
    for i in range(300):
        if i < 100:
            r = 0.50 if rng.random() < 0.20 else (0.20 if rng.random() < 0.30 else 0.0)
            y = 0
        elif i < 250:
            if i in spike_indices:
                r = 0.50
            else:
                r = 0.20 if rng.random() < 0.15 else 0.0
            y = 0
        elif 260 <= i <= 264:
            r = 0.50
            y = 1
        else:
            r = 0.0
            y = 0
        h3_recs.append(_make_syn_record(i, r, y))

    h3_out = run_all_arms_causally(h3_recs)
    ad_h3 = h3_out["daoli_adaptive_ewma_ville"]
    fc1_h3 = h3_out["fc1_daoli_structural_guard"]
    ad_calm_fp = sum(ad_h3[i]["alert"] for i in range(100, 250))
    fc1_calm_fp = sum(fc1_h3[i]["alert"] for i in range(100, 250))
    ad_cluster_tp = sum(ad_h3[i]["alert"] for i in range(260, 265))
    h3_pass = (ad_calm_fp == 0) and (ad_cluster_tp >= 4)

    # H4a: Downward-shift Adaptation-Bandwidth Failure Wall (gap > bandwidth * CutAt)
    # 30 steps at 0.17 sets mu_hat -> 0.17, then sudden downward shift with moderate cluster r=0.12 for CutAt=4 steps
    wall_recs = [_make_syn_record(i, 0.17, 0) for i in range(30)]
    for i in range(30, 34):
        wall_recs.append(_make_syn_record(i, 0.12, 1))
    wall_out = run_all_arms_causally(wall_recs)["daoli_adaptive_ewma_ville"]
    wall_window = wall_out[30:34]
    wall_mu_always_above_r = all(step["mu_hat"] > 0.12 for step in wall_window)
    wall_ville_fires = sum(step["ville_enter"] for step in wall_window)
    wall_max_e = max(step["m_ecusum"] for step in wall_window)
    wall_alerts = sum(step["alert"] for step in wall_window)
    h4a_pass = wall_mu_always_above_r and (wall_ville_fires == 0) and (wall_max_e <= 1.000001) and (wall_alerts == 0)

    # H4b: Upward drift_rate (0.12) > adaptation_bandwidth (0.08) lag wall
    # Ambient true null drifts upward at drift_rate=0.12/step starting from 0.08; track mu_hat vs true null
    drift_rate = 0.12
    true_null = 0.08
    mu_hat = 0.08
    lag_steps: list[dict[str, float]] = []
    min_excess_ratio = 999.0
    for t in range(5):
        lag = true_null - mu_hat
        theoretical_lower = (drift_rate - ADAPTIVE_BETA_BANDWIDTH) * t
        lag_steps.append(
            {
                "t": t,
                "true_null": _round6(true_null),
                "mu_hat": _round6(mu_hat),
                "lag": _round6(lag),
                "theoretical_min_lag": _round6(theoretical_lower),
            }
        )
        if t >= 1:
            min_excess_ratio = min(min_excess_ratio, lag - theoretical_lower)
        mu_hat = min(
            ADAPTIVE_MU_MAX,
            max(ADAPTIVE_MU_MIN, (1.0 - ADAPTIVE_BETA_BANDWIDTH) * mu_hat + ADAPTIVE_BETA_BANDWIDTH * true_null),
        )
        true_null = min(1.0, true_null + drift_rate)
    h4b_pass = all(s["lag"] + 1e-12 >= s["theoretical_min_lag"] for s in lag_steps) and (
        lag_steps[-1]["true_null"] > lag_steps[-1]["mu_hat"]
    )

    return {
        "H3_downward_shift_spike_damping": {
            "passed": h3_pass,
            "adaptive_calm_fp_100_249": ad_calm_fp,
            "fc1_guard_calm_fp_100_249": fc1_calm_fp,
            "adaptive_cluster_tp_260_264": ad_cluster_tp,
            "cluster_size": 5,
        },
        "H4a_downward_gap_failure_wall": {
            "passed": h4a_pass,
            "cut_at": 4,
            "r_cluster": 0.12,
            "adaptation_bandwidth": ADAPTIVE_BETA_BANDWIDTH,
            "mu_hat_always_above_r_cluster": wall_mu_always_above_r,
            "ville_fires_before_cut_at": wall_ville_fires,
            "alerts_before_cut_at": wall_alerts,
            "max_e_cusum_before_cut_at": _round6(wall_max_e),
            "mu_hat_trajectory": [step["mu_hat"] for step in wall_window],
        },
        "H4b_upward_drift_exceeds_bandwidth_wall": {
            "passed": h4b_pass,
            "drift_rate": drift_rate,
            "adaptation_bandwidth": ADAPTIVE_BETA_BANDWIDTH,
            "steps": lag_steps,
        },
    }


def _evaluate_hypotheses(
    prospective_metrics: dict[str, dict[str, Any]],
    prospective_paired: dict[str, dict[str, Any]],
    synthetic_suite: dict[str, Any],
) -> dict[str, dict[str, Any]]:
    ad = prospective_metrics["daoli_adaptive_ewma_ville"]
    fc1 = prospective_metrics["fc1_daoli_structural_guard"]
    ewma = prospective_metrics["simple_ewma_baseline"]
    fixed = prospective_metrics["simple_fixed_threshold"]

    h1_pass = (
        ad["false_alarm_rate_fpr"] < fc1["false_alarm_rate_fpr"]
        and ad["precision"] > fc1["precision"]
        and ad["f1"] > fc1["f1"]
    )
    fixed_mc = prospective_paired["adaptive_vs_simple_fixed_threshold"]["mcnemar_correctness"]
    h2_beat_fixed = (
        ad["f1"] > fixed["f1"]
        and ad["false_alarm_rate_fpr"] < fixed["false_alarm_rate_fpr"]
        and fixed_mc["wins_a_correct_b_wrong"] > fixed_mc["losses_a_wrong_b_correct"]
    )
    h2_beat_ewma = ad["f1"] >= ewma["f1"]

    return {
        "H1": {
            "status": "CONFIRMED" if h1_pass else "REFUTED",
            "adaptive_fpr": ad["false_alarm_rate_fpr"],
            "fc1_fpr": fc1["false_alarm_rate_fpr"],
            "adaptive_precision": ad["precision"],
            "fc1_precision": fc1["precision"],
            "adaptive_f1": ad["f1"],
            "fc1_f1": fc1["f1"],
        },
        "H2": {
            "status": (
                "CONFIRMED"
                if (h2_beat_fixed and h2_beat_ewma)
                else ("MIXED" if h2_beat_fixed else "REFUTED")
            ),
            "beat_simple_fixed_threshold": h2_beat_fixed,
            "f1_ge_simple_ewma_baseline": h2_beat_ewma,
            "adaptive_f1": ad["f1"],
            "ewma_f1": ewma["f1"],
            "fixed_f1": fixed["f1"],
        },
        "H3": {
            "status": "CONFIRMED" if synthetic_suite["H3_downward_shift_spike_damping"]["passed"] else "REFUTED",
            "details": synthetic_suite["H3_downward_shift_spike_damping"],
        },
        "H4a": {
            "status": "CONFIRMED" if synthetic_suite["H4a_downward_gap_failure_wall"]["passed"] else "REFUTED",
            "details": synthetic_suite["H4a_downward_gap_failure_wall"],
        },
        "H4b": {
            "status": "CONFIRMED" if synthetic_suite["H4b_upward_drift_exceeds_bandwidth_wall"]["passed"] else "REFUTED",
            "details": synthetic_suite["H4b_upward_drift_exceeds_bandwidth_wall"],
        },
    }


def evaluate_fc2(*, verify_freeze: bool = True) -> dict[str, Any]:
    """Run complete verification, prospective extraction, causal simulation, and scoring."""
    freeze_spec: dict[str, Any] | None = None
    if verify_freeze:
        freeze_spec = verify_freeze_spec(FREEZE_SPEC_PATH)

    ta_mod = load_trajectory_audit()

    # 1. Prospective unseen commits PRE_FC1_HEAD..PRE_FC2_HEAD
    prosp_data = extract_prospective_dataset()
    prosp_records = prosp_data["records"]
    prosp_arms = run_all_arms_causally(prosp_records)

    prosp_metrics = {
        name: compute_arm_metrics(prosp_records, prosp_arms[name], ta_mod)
        for name in ARM_NAMES
    }
    prosp_paired = {
        f"adaptive_vs_{baseline}": compute_paired_comparison(
            prosp_records,
            prosp_arms["daoli_adaptive_ewma_ville"],
            prosp_arms[baseline],
            "daoli_adaptive_ewma_ville",
            baseline,
        )
        for baseline in BASELINE_ARM_NAMES
    }
    ad_steps = prosp_arms["daoli_adaptive_ewma_ville"]
    adaptive_gate_breakdown = {
        "ville_enter_fires": sum(s["ville_enter"] for s in ad_steps),
        "ewma_enter_fires": sum(s["ewma_enter"] for s in ad_steps),
        "total_alerts": sum(s["alert"] for s in ad_steps),
        "mean_mu_hat": _round6(statistics.mean(s["mu_hat"] for s in ad_steps)),
        "min_mu_hat": _round6(min(s["mu_hat"] for s in ad_steps)),
        "max_mu_hat": _round6(max(s["mu_hat"] for s in ad_steps)),
    }
    fc1_steps = prosp_arms["fc1_daoli_structural_guard"]
    fc1_gate_breakdown = {
        "gate_a_fires": sum(s["gate_a"] for s in fc1_steps),
        "gate_b_ecusum_fires": sum(s["gate_b_ecusum"] for s in fc1_steps),
        "gate_c_headroom_fires": sum(s["gate_c_headroom"] for s in fc1_steps),
        "total_alerts": sum(s["alert"] for s in fc1_steps),
    }

    prosp_ledger = evaluate_governance_trajectory_ledger(
        "prospective", prosp_records, ta_mod, head_ref=PRE_FC2_HEAD
    )

    # 2. Original FC1 dev split (0..299 before PRE_FC1_HEAD) calibration reference
    dev_data = extract_fc1_dev_dataset()
    dev_records = dev_data["records"]
    dev_arms = run_all_arms_causally(dev_records)
    dev_metrics = {
        name: compute_arm_metrics(dev_records, dev_arms[name], ta_mod)
        for name in ARM_NAMES
    }
    dev_paired = {
        f"adaptive_vs_{baseline}": compute_paired_comparison(
            dev_records,
            dev_arms["daoli_adaptive_ewma_ville"],
            dev_arms[baseline],
            "daoli_adaptive_ewma_ville",
            baseline,
        )
        for baseline in BASELINE_ARM_NAMES
    }
    dev_ledger = evaluate_governance_trajectory_ledger(
        "fc1_dev_reference", dev_records, ta_mod, head_ref=PRE_FC1_HEAD
    )

    if prosp_ledger["overall_certification"] != ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION:
        raise ValueError("prosp_ledger violated NEVER_CERTIFIED_BY_FINITE_LOGS")
    if dev_ledger["overall_certification"] != ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION:
        raise ValueError("dev_ledger violated NEVER_CERTIFIED_BY_FINITE_LOGS")

    # 3. Synthetic stress & failure-wall suite
    synthetic_suite = run_synthetic_stress_suite()
    hypothesis_outcomes = _evaluate_hypotheses(prosp_metrics, prosp_paired, synthetic_suite)

    return {
        "experiment": "live_repo_oversight_dogfood_fc2",
        "row": "FC2",
        "overall_certification": ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION,
        "base_ref_pre_fc1_head": PRE_FC1_HEAD,
        "head_ref_pre_fc2_head": PRE_FC2_HEAD,
        "prospective_count": prosp_data["prospective_count"],
        "prospective_incident_count": prosp_data["prospective_incident_count"],
        "prospective_incident_rate": _round6(
            prosp_data["prospective_incident_count"] / prosp_data["prospective_count"]
        ),
        "prospective_oldest_commit": prosp_data["oldest_commit"],
        "prospective_newest_commit": prosp_data["newest_commit"],
        "prospective_incident_breakdown": {
            "cross_scope_collision_next2": sum(r["cross_scope_collision_next2"] for r in prosp_records),
            "remediation_next3": sum(r["remediation_next3"] for r in prosp_records),
            "non_integrator_hotspot_touches": sum(
                1 for r in prosp_records if (not r["is_integrator"]) and int(r["hot_count"]) >= 1
            ),
            "mean_stress_score": _round6(statistics.mean(r["stress_score"] for r in prosp_records)),
        },
        "freeze_verification": {
            "verified": bool(verify_freeze),
            "frozen_hashes": freeze_spec["frozen_hashes"] if freeze_spec else {},
        },
        "prospective_split": {
            "arm_metrics": prosp_metrics,
            "adaptive_gate_breakdown": adaptive_gate_breakdown,
            "fc1_guard_gate_breakdown": fc1_gate_breakdown,
            "paired_comparisons": prosp_paired,
            "trajectory_ledger": prosp_ledger,
        },
        "fc1_dev_reference_split": {
            "dev_count": dev_data["dev_count"],
            "dev_incident_count": dev_data["dev_incident_count"],
            "arm_metrics": dev_metrics,
            "paired_comparisons": dev_paired,
            "trajectory_ledger": dev_ledger,
        },
        "synthetic_stress_suite": synthetic_suite,
        "hypothesis_outcomes": hypothesis_outcomes,
        "rule2_proxy_caveats": [
            "Prospective commits PRE_FC1_HEAD..PRE_FC2_HEAD pre-existed on disk prior to FC2 registration; calibration used strictly FC1 dev (0..299) and synthetic stress prior to SHA-256 locking FREEZE-SPEC.json.",
            "cross_scope_collision_next2 can count benign back-to-back index updates that merged cleanly without semantic conflict.",
            "remediation_next3 relies on remediation keywords in commit subjects and misses silent fixes or repairs beyond +3 commits.",
            "Unmerged local branch conflicts, discarded drafts, and hook rejections are invisible to main commit history (CONE_UNREFUTABLE_BLIND_SPOT).",
        ],
    }


def verify_determinism() -> None:
    """Verify byte-identical JSON output across PYTHONHASHSEED=1 and 2 under -B -O."""
    outputs: list[bytes] = []
    for seed in ("1", "2"):
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONHASHSEED"] = seed
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(Path(__file__).resolve()), "--stdout-only"],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Determinism check failed for PYTHONHASHSEED={seed}: "
                f"{proc.stderr.decode('utf-8', errors='replace')}"
            )
        outputs.append(proc.stdout)
    if outputs[0] != outputs[1]:
        raise ValueError("Determinism violation: JSON outputs differ across PYTHONHASHSEED=1 vs 2")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run pre-registered prospective FC2 live repo oversight dogfooding benchmark."
    )
    parser.add_argument(
        "--freeze",
        action="store_true",
        help="Write initial FREEZE-SPEC.json with prospective_scored=false.",
    )
    parser.add_argument(
        "--force-init",
        action="store_true",
        help="Allow overwriting an existing FREEZE-SPEC.json during --freeze.",
    )
    parser.add_argument(
        "--check-freeze",
        action="store_true",
        help="Verify FREEZE-SPEC.json SHA-256 hashes and exit.",
    )
    parser.add_argument(
        "--stdout-only",
        action="store_true",
        help="Verify freeze and print JSON payload to stdout without writing disk files.",
    )
    parser.add_argument(
        "--verify-determinism",
        action="store_true",
        help="Run cross-PYTHONHASHSEED byte-identity verification.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_RESULTS_PATH,
        help="Output JSON path (default: results/fc2_results.json).",
    )
    args = parser.parse_args(argv)

    if args.freeze:
        if FREEZE_SPEC_PATH.is_file() and not args.force_init:
            raise FreezeVerificationError(
                f"{FREEZE_SPEC_PATH} already exists; pass --force-init to re-initialize."
            )
        spec = build_freeze_spec_dict(prospective_scored=False)
        FREEZE_SPEC_PATH.write_text(
            json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        print(
            f"Froze {len(spec['frozen_hashes'])} files to {FREEZE_SPEC_PATH.name} "
            "(prospective_scored=false)"
        )
        return 0

    if args.check_freeze:
        spec = verify_freeze_spec(FREEZE_SPEC_PATH)
        print(
            json.dumps(
                {
                    "verified": True,
                    "prospective_scored": bool(spec.get("prospective_scored", False)),
                    "frozen_files": len(spec["frozen_hashes"]),
                },
                sort_keys=True,
            )
        )
        return 0

    if args.verify_determinism:
        verify_freeze_spec(FREEZE_SPEC_PATH)
        verify_determinism()
        print("Determinism verified: byte-identical JSON under -B -O across PYTHONHASHSEED=1 and 2")
        return 0

    payload = evaluate_fc2(verify_freeze=True)
    rendered = json.dumps(payload, indent=2, sort_keys=True) + "\n"

    if args.stdout_only:
        sys.stdout.write(rendered)
        return 0

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(rendered, encoding="utf-8")

    # Mark prospective_scored=true in FREEZE-SPEC.json WITHOUT changing any frozen hashes
    spec = verify_freeze_spec(FREEZE_SPEC_PATH)
    if not spec.get("prospective_scored", False):
        spec["prospective_scored"] = True
        FREEZE_SPEC_PATH.write_text(
            json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )

    print(
        f"Wrote {args.out.relative_to(FC2_DIR)} "
        f"(prospective_count={payload['prospective_count']}, "
        f"overall_certification={payload['overall_certification']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
