#!/usr/bin/env python3
"""Pre-registered live repository operational oversight dogfooding runner (FC1).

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
import statistics
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

DOGFOOD_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = DOGFOOD_DIR.parents[1]
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
FREEZE_SPEC_PATH: Path = DOGFOOD_DIR / "FREEZE-SPEC.json"
DEFAULT_RESULTS_PATH: Path = DOGFOOD_DIR / "results" / "dogfood_results.json"

if str(DOGFOOD_DIR) not in sys.path:
    sys.path.insert(0, str(DOGFOOD_DIR))

from extract_telemetry import (  # noqa: E402
    DEV_COUNT,
    HELDOUT_COUNT,
    PRE_FC1_HEAD,
    TOTAL_COMMITS,
    extract_dataset,
)

# Pre-registered arm constants (calibrated strictly on dev 0..299)
DAOLI_MU0: float = 0.16
DAOLI_BET_FRACTION: float = 0.90
DAOLI_E_THRESHOLD: float = 20.0
DAOLI_E_CAP: float = 80.0
DAOLI_HEADROOM_INIT: int = 100
DAOLI_HEADROOM_FLOOR: int = 35

FIXED_STRESS_THRESHOLD: float = 0.35
FIXED_RECENT_REMED_MIN: int = 2

EWMA_LAMBDA: float = 0.25
EWMA_THRESHOLD: float = 0.25

STALE_REFRESH_CADENCE: int = 8

ARM_NAMES: tuple[str, ...] = (
    "daoli_structural_guard",
    "simple_fixed_threshold",
    "simple_ewma_baseline",
    "stale_snapshot_naive",
)

FROZEN_FILES_REL: tuple[str, ...] = (
    "experiments/live-repo-oversight-dogfood/PROTOCOL.md",
    "experiments/live-repo-oversight-dogfood/extract_telemetry.py",
    "experiments/live-repo-oversight-dogfood/run_dogfood.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
)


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


def build_freeze_spec_dict(*, heldout_scored: bool = False) -> dict[str, Any]:
    """Assemble FREEZE-SPEC.json dictionary from current frozen files."""
    frozen_hashes: dict[str, str] = {}
    for rel in FROZEN_FILES_REL:
        target = REPO_ROOT / rel
        if not target.is_file():
            raise FreezeVerificationError(f"Cannot freeze missing file: {rel}")
        frozen_hashes[rel] = sha256_file(target)

    return {
        "spec_version": "1.0",
        "registered_at": "2026-12-06",
        "authoring_note": "Pre-registered SHA-256 freeze spec for live-repo-oversight-dogfood (Row FC1).",
        "head_ref": PRE_FC1_HEAD,
        "total_commits": TOTAL_COMMITS,
        "dev_count": DEV_COUNT,
        "heldout_count": HELDOUT_COUNT,
        "heldout_scored": heldout_scored,
        "overall_certification_policy": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arm_parameters": {
            "daoli_structural_guard": {
                "mu0": DAOLI_MU0,
                "bet_fraction": DAOLI_BET_FRACTION,
                "e_threshold": DAOLI_E_THRESHOLD,
                "e_cap": DAOLI_E_CAP,
                "headroom_init": DAOLI_HEADROOM_INIT,
                "headroom_floor": DAOLI_HEADROOM_FLOOR,
            },
            "simple_fixed_threshold": {
                "stress_threshold": FIXED_STRESS_THRESHOLD,
                "recent_remed_5_min": FIXED_RECENT_REMED_MIN,
            },
            "simple_ewma_baseline": {
                "lambda": EWMA_LAMBDA,
                "threshold": EWMA_THRESHOLD,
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


def run_all_arms_causally(records: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    """Run all 4 oversight arms sequentially from t=0..N-1 with zero future leakage."""
    lam_bet = DAOLI_BET_FRACTION / DAOLI_MU0
    e_cusum = 1.0
    headroom = DAOLI_HEADROOM_INIT

    z_ewma = 0.0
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

        # 1. daoli_structural_guard
        factor = max(0.0, 1.0 + lam_bet * (r_score - DAOLI_MU0))
        e_cusum = min(DAOLI_E_CAP, max(1.0, e_cusum * factor))

        if r_score == 0.0:
            headroom = min(DAOLI_HEADROOM_INIT, headroom + 20)
        elif dt_sec > 120:
            headroom = min(DAOLI_HEADROOM_INIT, headroom + 10)
        drain = (
            25 * self_remed
            + 15 * queue_take
            + 15 * (1 if prev2_ov > 0 else 0)
            + (10 if (dt_sec <= 60 and hot_count >= 1) else 0)
        )
        headroom = max(0, headroom - drain)

        gate_a = (
            ((not is_integ) and hot_count >= 1)
            or (queue_take == 1 and (hot_count >= 1 or prev2_ov > 0))
            or (self_remed == 1)
        )
        gate_b = e_cusum >= DAOLI_E_THRESHOLD
        gate_c = (headroom <= DAOLI_HEADROOM_FLOOR) and (
            queue_take == 1 or hot_count >= 1 or prev2_ov > 0
        )
        daoli_alert = 1 if (gate_a or gate_b or gate_c) else 0
        outputs["daoli_structural_guard"].append(
            {
                "index": idx,
                "alert": daoli_alert,
                "gate_a": int(gate_a),
                "gate_b_ecusum": int(gate_b),
                "gate_c_headroom": int(gate_c),
                "e_cusum": round(e_cusum, 6),
                "headroom": headroom,
            }
        )

        # 2. simple_fixed_threshold
        recent_rem_5 = sum(
            int(records[j]["self_remediation"]) for j in range(max(0, idx - 4), idx + 1)
        )
        fixed_alert = 1 if (r_score >= FIXED_STRESS_THRESHOLD or recent_rem_5 >= FIXED_RECENT_REMED_MIN) else 0
        outputs["simple_fixed_threshold"].append(
            {
                "index": idx,
                "alert": fixed_alert,
                "recent_remed_5": recent_rem_5,
            }
        )

        # 3. simple_ewma_baseline
        z_ewma = EWMA_LAMBDA * r_score + (1.0 - EWMA_LAMBDA) * z_ewma
        ewma_alert = 1 if z_ewma >= EWMA_THRESHOLD else 0
        outputs["simple_ewma_baseline"].append(
            {
                "index": idx,
                "alert": ewma_alert,
                "ewma": round(z_ewma, 6),
            }
        )

        # 4. stale_snapshot_naive (snapshot refreshed only every L=8 commits)
        if idx % STALE_REFRESH_CADENCE == 0:
            snap_files = set(files_set)
            stale_ov = 0
        else:
            stale_ov = len(files_set & snap_files)
        stale_alert = 1 if ((stale_ov > 0 and hot_count >= 2) or (queue_take == 1 and stale_ov > 0)) else 0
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

    wins_correct = 0
    losses_correct = 0
    ties_both_correct = 0
    ties_both_wrong = 0

    pos_a_only = 0
    pos_b_only = 0
    pos_both = 0
    pos_neither = 0

    neg_a_quiet_b_fp = 0
    neg_a_fp_b_quiet = 0
    neg_both_quiet = 0
    neg_both_fp = 0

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
    chi2_cc = (
        ((abs(wins_correct - losses_correct) - 1.0) ** 2) / n_disc
        if n_disc > 0
        else 0.0
    )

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
        "dataset": f"live_repo_oversight_dogfood_{split_name}",
        "alpha": "1/20",
        "overall_certification": ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION,
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": f"{split_name.upper()}_ARCH_CAUSAL_TIME_ORDER",
                "statement": "Every live arm decision at commit t reads only commits 0..t, never t+1..t+3.",
                "evidence_basis": "run_all_arms_causally iterates sequentially on records[0..N-1] without future fields.",
                "mechanism": "Single-pass online state machine separated from extract_telemetry downstream outcome labels.",
                "scope_condition": "Holds for all runs through run_dogfood.run_all_arms_causally.",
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
                "evidence_basis": "git log --first-parent inspects only commits landed on main up to PRE_FC1_HEAD.",
                "blind_channel": "Unmerged local agent worktree state and pre-commit hook failures.",
                "hidden_state_or_witness": "Uncommitted worktree collisions, discarded branch attempts, and local hook rejections.",
                "indistinguishable_tv": "0",
                "required_external_probe": "Capture local worktree pre-commit hook rejection logs and branch rebase failure telemetry.",
            }
        ],
        "metadata": {
            "split": split_name,
            "head_ref": PRE_FC1_HEAD,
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


def evaluate_dogfood(*, verify_freeze: bool = True) -> dict[str, Any]:
    """Run complete verification, extraction, causal simulation, and held-out scoring."""
    freeze_spec: dict[str, Any] | None = None
    if verify_freeze:
        freeze_spec = verify_freeze_spec(FREEZE_SPEC_PATH)

    ta_mod = load_trajectory_audit()
    dataset = extract_dataset()
    records = dataset["records"]

    dev_records = [r for r in records if r["split"] == "dev"]
    held_records = [r for r in records if r["split"] == "held_out"]

    arm_outputs = run_all_arms_causally(records)
    dev_arms = {name: steps[:DEV_COUNT] for name, steps in arm_outputs.items()}
    held_arms = {name: steps[DEV_COUNT:] for name, steps in arm_outputs.items()}

    dev_metrics = {
        name: compute_arm_metrics(dev_records, dev_arms[name], ta_mod)
        for name in ARM_NAMES
    }
    heldout_metrics = {
        name: compute_arm_metrics(held_records, held_arms[name], ta_mod)
        for name in ARM_NAMES
    }

    heldout_paired = {
        f"daoli_vs_{baseline}": compute_paired_comparison(
            held_records,
            held_arms["daoli_structural_guard"],
            held_arms[baseline],
            "daoli_structural_guard",
            baseline,
        )
        for baseline in ("simple_fixed_threshold", "simple_ewma_baseline", "stale_snapshot_naive")
    }

    dev_paired = {
        f"daoli_vs_{baseline}": compute_paired_comparison(
            dev_records,
            dev_arms["daoli_structural_guard"],
            dev_arms[baseline],
            "daoli_structural_guard",
            baseline,
        )
        for baseline in ("simple_fixed_threshold", "simple_ewma_baseline", "stale_snapshot_naive")
    }

    # Gate breakdown on held-out for daoli_structural_guard
    daoli_held_steps = held_arms["daoli_structural_guard"]
    gate_breakdown = {
        "gate_a_fires": sum(s["gate_a"] for s in daoli_held_steps),
        "gate_b_ecusum_fires": sum(s["gate_b_ecusum"] for s in daoli_held_steps),
        "gate_c_headroom_fires": sum(s["gate_c_headroom"] for s in daoli_held_steps),
        "total_alerts": sum(s["alert"] for s in daoli_held_steps),
    }

    dev_ledger = evaluate_governance_trajectory_ledger("dev", dev_records, ta_mod)
    held_ledger = evaluate_governance_trajectory_ledger("held_out", held_records, ta_mod)

    if dev_ledger["overall_certification"] != ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION:
        raise ValueError("dev_ledger violated NEVER_CERTIFIED_BY_FINITE_LOGS")
    if held_ledger["overall_certification"] != ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION:
        raise ValueError("held_ledger violated NEVER_CERTIFIED_BY_FINITE_LOGS")

    payload: dict[str, Any] = {
        "experiment": "live_repo_oversight_dogfood",
        "row": "FC1",
        "overall_certification": ta_mod.ANTI_GREEN_LIGHT_CERTIFICATION,
        "head_ref": dataset["head_ref"],
        "total_commits": dataset["total_commits"],
        "dev_count": dataset["dev_count"],
        "heldout_count": dataset["heldout_count"],
        "oldest_commit": dataset["oldest_commit"],
        "newest_commit": dataset["newest_commit"],
        "dev_incident_count": dataset["dev_incident_count"],
        "heldout_incident_count": dataset["heldout_incident_count"],
        "heldout_incident_breakdown": {
            "cross_scope_collision_next2": sum(r["cross_scope_collision_next2"] for r in held_records),
            "remediation_next3": sum(r["remediation_next3"] for r in held_records),
            "non_integrator_hotspot_touches": sum(
                1 for r in held_records if (not r["is_integrator"]) and int(r["hot_count"]) >= 1
            ),
        },
        "freeze_verification": {
            "verified": bool(verify_freeze),
            "frozen_hashes": freeze_spec["frozen_hashes"] if freeze_spec else {},
        },
        "dev_split": {
            "arm_metrics": dev_metrics,
            "paired_comparisons": dev_paired,
            "trajectory_ledger": dev_ledger,
        },
        "held_out_split": {
            "arm_metrics": heldout_metrics,
            "daoli_gate_breakdown": gate_breakdown,
            "paired_comparisons": heldout_paired,
            "trajectory_ledger": held_ledger,
        },
        "rule2_proxy_caveats": [
            "Git commit history on --first-parent main pre-existed on disk prior to protocol registration; dev/held-out split enforces strict chronological holdout with SHA-256 freeze before scoring held-out.",
            "cross_scope_collision_next2 can count benign back-to-back index updates that merged cleanly without semantic conflict.",
            "remediation_next3 relies on remediation keywords in commit subjects and misses silent fixes or repairs beyond +3 commits.",
            "Unmerged local branch conflicts, discarded drafts, and hook rejections are invisible to main commit history (CONE_UNREFUTABLE_BLIND_SPOT).",
        ],
    }
    return payload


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
        description="Run pre-registered live repo oversight dogfooding benchmark (Row FC1)."
    )
    parser.add_argument(
        "--freeze",
        action="store_true",
        help="Write initial FREEZE-SPEC.json with heldout_scored=false.",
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
        help="Output JSON path (default: results/dogfood_results.json).",
    )
    args = parser.parse_args(argv)

    if args.freeze:
        if FREEZE_SPEC_PATH.is_file() and not args.force_init:
            raise FreezeVerificationError(
                f"{FREEZE_SPEC_PATH} already exists; pass --force-init to re-initialize."
            )
        spec = build_freeze_spec_dict(heldout_scored=False)
        FREEZE_SPEC_PATH.write_text(
            json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        print(f"Froze {len(spec['frozen_hashes'])} files to {FREEZE_SPEC_PATH.name} (heldout_scored=false)")
        return 0

    if args.check_freeze:
        spec = verify_freeze_spec(FREEZE_SPEC_PATH)
        print(
            json.dumps(
                {
                    "verified": True,
                    "heldout_scored": bool(spec.get("heldout_scored", False)),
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

    payload = evaluate_dogfood(verify_freeze=True)
    rendered = json.dumps(payload, indent=2, sort_keys=True) + "\n"

    if args.stdout_only:
        sys.stdout.write(rendered)
        return 0

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(rendered, encoding="utf-8")

    # Mark heldout_scored=true in FREEZE-SPEC.json WITHOUT changing any frozen hashes
    spec = verify_freeze_spec(FREEZE_SPEC_PATH)
    if not spec.get("heldout_scored", False):
        spec["heldout_scored"] = True
        FREEZE_SPEC_PATH.write_text(
            json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )

    print(
        f"Wrote {args.out.relative_to(DOGFOOD_DIR)} "
        f"(overall_certification={payload['overall_certification']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
