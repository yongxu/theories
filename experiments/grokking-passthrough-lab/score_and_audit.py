#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe scorer and `tools/daoli.py` auditor for Stage 1 Grokking lab.

Zero `torch` imports, zero bare `assert`s, zero absolute home-path literals.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Sequence

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
RESULTS_DIR = HERE / "results"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"GROKKING SCORER ERROR: {msg}")


def sign_test_one_sided(wins: int, losses: int) -> float:
    n = wins + losses
    if n <= 0 or wins <= 0:
        return 1.0
    return sum(math.comb(n, k) for k in range(wins, n + 1)) / (2 ** n)


def paired_sign_comparison(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    *,
    higher_is_better: bool = True,
    tol: float = 1e-9,
) -> Dict[str, Any]:
    require(len(a_vals) == len(b_vals), ("Length mismatch", len(a_vals), len(b_vals)))
    wins = 0
    losses = 0
    ties = 0
    for av, bv in zip(a_vals, b_vals):
        diff = (av - bv) if higher_is_better else (bv - av)
        if diff > tol:
            wins += 1
        elif diff < -tol:
            losses += 1
        else:
            ties += 1
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_sign_p": sign_test_one_sided(wins, losses),
    }


def summarize_results(episodes: Sequence[Dict[str, Any]], seeds: Sequence[int]) -> Dict[str, Any]:
    arms = (
        "Arm0_PlainMLP_HighWD",
        "Arm1_PlainMLP_LowWD",
        "Arm2_ResNet_Standard",
        "Arm3_SplitResidual_GatedRecruit",
    )
    regimes = ("R_GROK_SHIFT", "W_SUBCADENCE_SHIFT")
    n = len(seeds)
    by_reg_arm: Dict[str, Dict[str, Dict[int, Dict[str, Any]]]] = {
        reg: {arm: {} for arm in arms} for reg in regimes
    }
    for ep in episodes:
        by_reg_arm[ep["regime"]][ep["arm"]][int(ep["seed"])] = ep

    per_regime: Dict[str, Dict[str, Any]] = {}
    for reg in regimes:
        per_regime[reg] = {}
        for arm in arms:
            rows = [by_reg_arm[reg][arm][s] for s in seeds]
            grok_t1 = [float(r["T1_grok_step"]) for r in rows if int(r["T1_grok_step"]) >= 0]
            grok_t2 = [float(r["T2_grok_step"]) for r in rows if int(r["T2_grok_step"]) >= 0]
            per_regime[reg][arm] = {
                "mean_T1_grok_val_acc": sum(float(r["T1_grok_val_acc"]) for r in rows) / float(n),
                "mean_w_c_rel_norm_pre_shift": sum(float(r["w_c_rel_norm_pre_shift"]) for r in rows) / float(n),
                "mean_hidden_eff_rank_pre_shift": sum(float(r["hidden_eff_rank_pre_shift"]) for r in rows) / float(n),
                "mean_T1_retention_val_acc": sum(float(r["T1_retention_val_acc"]) for r in rows) / float(n),
                "mean_T1_min_retention_during_p2": sum(float(r["T1_min_retention_during_p2"]) for r in rows) / float(n),
                "mean_T2_post_shift_val_acc": sum(float(r["T2_post_shift_val_acc"]) for r in rows) / float(n),
                "mean_joint_val_acc": sum(float(r["joint_val_acc"]) for r in rows) / float(n),
                "joint_pass_rate": sum(1 for r in rows if r["joint_passed"]) / float(n),
                "mean_T1_grok_step": (sum(grok_t1) / float(len(grok_t1))) if grok_t1 else -1.0,
                "mean_T2_grok_step": (sum(grok_t2) / float(len(grok_t2))) if grok_t2 else -1.0,
                "t2_grok_rate": len(grok_t2) / float(n),
            }

    rg = per_regime["R_GROK_SHIFT"]
    t1_arm0_gt_arm1 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm0_PlainMLP_HighWD"][s]["T1_grok_val_acc"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm1_PlainMLP_LowWD"][s]["T1_grok_val_acc"]) for s in seeds],
    )
    t1_arm3_gt_arm1 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm3_SplitResidual_GatedRecruit"][s]["T1_grok_val_acc"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm1_PlainMLP_LowWD"][s]["T1_grok_val_acc"]) for s in seeds],
    )
    h1_pass = (
        rg["Arm0_PlainMLP_HighWD"]["mean_T1_grok_val_acc"] >= 0.95
        and rg["Arm3_SplitResidual_GatedRecruit"]["mean_T1_grok_val_acc"] >= 0.95
        and t1_arm0_gt_arm1["one_sided_sign_p"] < 0.01
        and t1_arm3_gt_arm1["one_sided_sign_p"] < 0.01
        and rg["Arm0_PlainMLP_HighWD"]["mean_w_c_rel_norm_pre_shift"] < 0.15
    )

    j_arm3_gt_arm0 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm3_SplitResidual_GatedRecruit"][s]["joint_val_acc"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm0_PlainMLP_HighWD"][s]["joint_val_acc"]) for s in seeds],
    )
    j_arm3_gt_arm1 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm3_SplitResidual_GatedRecruit"][s]["joint_val_acc"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm1_PlainMLP_LowWD"][s]["joint_val_acc"]) for s in seeds],
    )
    j_arm3_vs_arm2 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm3_SplitResidual_GatedRecruit"][s]["joint_val_acc"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm2_ResNet_Standard"][s]["joint_val_acc"]) for s in seeds],
    )
    min_ret_arm3_vs_arm2 = paired_sign_comparison(
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm3_SplitResidual_GatedRecruit"][s]["T1_min_retention_during_p2"]) for s in seeds],
        [float(by_reg_arm["R_GROK_SHIFT"]["Arm2_ResNet_Standard"][s]["T1_min_retention_during_p2"]) for s in seeds],
    )
    h2_pass = (
        rg["Arm3_SplitResidual_GatedRecruit"]["mean_joint_val_acc"] >= 0.90
        and j_arm3_gt_arm0["one_sided_sign_p"] < 0.01
        and j_arm3_gt_arm1["one_sided_sign_p"] < 0.01
    )

    ws = per_regime["W_SUBCADENCE_SHIFT"]
    w_sub_pass = all(
        ws[arm]["mean_T2_post_shift_val_acc"] <= 0.35 and ws[arm]["joint_pass_rate"] <= 0.10
        for arm in arms
    )

    return {
        "n_seeds": n,
        "per_regime": per_regime,
        "verdicts": {
            "H1_phase1_grokking_and_passthrough_severing": {
                "verdict": "PASS" if h1_pass else "DEFEATED",
                "Arm0_T1_grok_val_acc": rg["Arm0_PlainMLP_HighWD"]["mean_T1_grok_val_acc"],
                "Arm1_T1_grok_val_acc": rg["Arm1_PlainMLP_LowWD"]["mean_T1_grok_val_acc"],
                "Arm3_T1_grok_val_acc": rg["Arm3_SplitResidual_GatedRecruit"]["mean_T1_grok_val_acc"],
                "Arm0_w_c_rel_norm_pre_shift": rg["Arm0_PlainMLP_HighWD"]["mean_w_c_rel_norm_pre_shift"],
                "Arm0_gt_Arm1": t1_arm0_gt_arm1,
                "Arm3_gt_Arm1": t1_arm3_gt_arm1,
            },
            "H2_post_shift_retention_and_emergence": {
                "verdict": "PASS" if h2_pass else "DEFEATED",
                "Arm3_mean_joint_val_acc": rg["Arm3_SplitResidual_GatedRecruit"]["mean_joint_val_acc"],
                "Arm2_mean_joint_val_acc": rg["Arm2_ResNet_Standard"]["mean_joint_val_acc"],
                "Arm0_mean_joint_val_acc": rg["Arm0_PlainMLP_HighWD"]["mean_joint_val_acc"],
                "Arm1_mean_joint_val_acc": rg["Arm1_PlainMLP_LowWD"]["mean_joint_val_acc"],
                "Arm3_T1_min_retention": rg["Arm3_SplitResidual_GatedRecruit"]["mean_T1_min_retention_during_p2"],
                "Arm2_T1_min_retention": rg["Arm2_ResNet_Standard"]["mean_T1_min_retention_during_p2"],
                "Arm3_gt_Arm0": j_arm3_gt_arm0,
                "Arm3_gt_Arm1": j_arm3_gt_arm1,
                "Arm3_vs_Arm2": j_arm3_vs_arm2,
                "Arm3_vs_Arm2_min_retention": min_ret_arm3_vs_arm2,
            },
            "W_SUBCADENCE_SHIFT": {
                "verdict": "PASS" if w_sub_pass else "DEFEATED",
                "per_arm_T2_val_acc": {arm: ws[arm]["mean_T2_post_shift_val_acc"] for arm in arms},
                "per_arm_joint_pass_rate": {arm: ws[arm]["joint_pass_rate"] for arm in arms},
            },
        },
    }


def score_and_audit(results_path: Path | None = None) -> Dict[str, Any]:
    rpath = results_path or (RESULTS_DIR / "heldout_results.json")
    require(rpath.is_file(), f"Missing heldout results: {rpath}")
    data = json.loads(rpath.read_text(encoding="utf-8"))
    summary = summarize_results(data["episodes"], data["freeze_spec"]["heldout_seeds"])

    audit_path = RESULTS_DIR / "trace_ville_audit.json"
    require(audit_path.is_file(), f"Missing trace audit json: {audit_path}")
    daoli_cli = REPO_ROOT / "tools" / "daoli.py"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(daoli_cli), "audit-trajectory", str(audit_path), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    audit_out = json.loads(proc.stdout)
    require(
        audit_out.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        f"Unexpected certification: {audit_out.get('overall_certification')}",
    )
    require(audit_out.get("ville_bound_holds") is True, f"Ville bound failed: {audit_out}")
    return {
        "status": "PASS",
        "protocol_version": data["protocol_version"],
        "verdicts": {k: v["verdict"] for k, v in summary["verdicts"].items()},
        "daoli_overall_certification": audit_out.get("overall_certification"),
        "ville_bound_holds": audit_out.get("ville_bound_holds"),
    }
