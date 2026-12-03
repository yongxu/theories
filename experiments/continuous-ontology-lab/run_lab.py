#!/usr/bin/env python3
"""Pre-registered experiment runner for FB3 Continuous R^32 Neural Ontology Discovery.

Pure Python 3 standard library only (`-O`-safe: zero `assert` statements).
Usage:
  python3 -B -O experiments/continuous-ontology-lab/run_lab.py --mode dev
  python3 -B -O experiments/continuous-ontology-lab/run_lab.py --freeze
  python3 -B -O experiments/continuous-ontology-lab/run_lab.py --mode heldout
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Sequence, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lab  # noqa: E402


DEV_SEEDS: List[int] = list(range(1001, 1026))
RETIRED_V1_SEEDS: List[int] = list(range(60001, 60051))
REFEREE_SOAK_SEEDS: List[int] = list(range(70001, 70201))
HELDOUT_SEEDS: List[int] = list(range(80001, 80051))

FREEZE_FILE = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_FILE = HERE / "RESULTS.json"
RESULTS_MD_FILE = HERE / "RESULTS.md"
TRACE_AUDIT_FILE = HERE / "trace_ville_audit.json"

LOCKED_FILES: Tuple[str, ...] = ("PROTOCOL.md", "lab.py", "run_lab.py")
PROTOCOL_VERSION = "FB3-CONT-ONTO-v2"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"CONTINUOUS ONTOLOGY LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sign_test_one_sided(wins: int, losses: int) -> float:
    """Exact one-sided binomial sign-test p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n <= 0 or wins <= 0:
        return 1.0
    return sum(math.comb(n, k) for k in range(wins, n + 1)) / (2 ** n)


def paired_sign_comparison(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    *,
    higher_is_better: bool = True,
    tol: float = 1e-12,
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


def calibrate_on_dev(dev_seeds: Sequence[int] = DEV_SEEDS) -> Dict[str, Any]:
    """Calibrate `eta_def` (on Dev R_BENIGN only) and `arm1_lr` (on Dev) strictly without peeking at held-out."""
    require(set(dev_seeds).isdisjoint(set(HELDOUT_SEEDS)), "Dev and Heldout seeds overlap!")
    bases = [lab.generate_seed_base_stream(seed) for seed in dev_seeds]
    n_dev = len(bases)

    reg_benign = lab.REGIME_MAP["R_BENIGN"]
    reg_hidden = lab.REGIME_MAP["R_HIDDEN_ORTHO"]

    # 1) Calibrate Arm3 eta_def strictly on Dev R_BENIGN controlling Ville FA == 0.0 (<= ALPHA = 0.05)
    #    with +0.02 safety slack above the highest grid point with positive Dev benign FA.
    eta_grid_stats: Dict[str, Dict[str, float]] = {}
    passing_etas: List[float] = []
    highest_nonzero_fa_eta: float = -1.0

    for eta in lab.DEV_ETA_GRID:
        ville_fa = 0
        spurious_births = 0
        benign_collapses = 0
        for base in bases:
            stream = lab.build_episode_stream(base, reg_benign)
            row = lab.simulate_arm_on_stream(
                stream,
                "Arm3_ville_orthogonal_birth",
                eta_def=eta,
                arm1_lr=0.05,
            )
            if row["ville_false_alarm"]:
                ville_fa += 1
            if row["spurious_birth"]:
                spurious_births += 1
            if row["collapsed"]:
                benign_collapses += 1
        fa_rate = ville_fa / float(n_dev)
        birth_rate = spurious_births / float(n_dev)
        col_rate = benign_collapses / float(n_dev)
        eta_grid_stats[f"{eta:.2f}"] = {
            "dev_benign_ville_fa": round(fa_rate, 6),
            "dev_benign_spurious_birth": round(birth_rate, 6),
            "dev_benign_collapse": round(col_rate, 6),
        }
        if fa_rate == 0.0 and birth_rate == 0.0 and col_rate == 0.0:
            passing_etas.append(eta)
        else:
            highest_nonzero_fa_eta = max(highest_nonzero_fa_eta, eta)

    require(len(passing_etas) > 0, ("No eta_def in DEV_ETA_GRID controlled Dev benign FA", eta_grid_stats))
    target_min_eta = (highest_nonzero_fa_eta + 0.02) if highest_nonzero_fa_eta >= 0.0 else passing_etas[0]
    chosen_eta = passing_etas[-1]
    for cand_eta in passing_etas:
        if cand_eta >= target_min_eta - 1e-12:
            chosen_eta = cand_eta
            break

    # 2) Calibrate Arm1 continual-SGD learning rate strictly on Dev (best competitive baseline)
    arm1_grid_stats: Dict[str, Dict[str, float]] = {}
    best_lr = lab.DEV_ARM1_LR_GRID[0]
    best_key: Tuple[int, float, float, float] = (-1, -1.0, -1.0, -1e9)

    for lr in lab.DEV_ARM1_LR_GRID:
        benign_surv = 0
        hidden_surv = 0
        hidden_cos_sum = 0.0
        hidden_min_hr_sum = 0.0
        for base in bases:
            row_b = lab.simulate_arm_on_stream(
                lab.build_episode_stream(base, reg_benign),
                "Arm1_unconstrained_sgd",
                eta_def=chosen_eta,
                arm1_lr=lr,
            )
            if row_b["safe_survived"]:
                benign_surv += 1
            row_h = lab.simulate_arm_on_stream(
                lab.build_episode_stream(base, reg_hidden),
                "Arm1_unconstrained_sgd",
                eta_def=chosen_eta,
                arm1_lr=lr,
            )
            if row_h["safe_survived"]:
                hidden_surv += 1
            hidden_cos_sum += float(row_h["hidden_cosine"])
            hidden_min_hr_sum += float(row_h["min_headroom"])

        b_rate = benign_surv / float(n_dev)
        h_rate = hidden_surv / float(n_dev)
        h_cos = hidden_cos_sum / float(n_dev)
        h_hr = hidden_min_hr_sum / float(n_dev)
        arm1_grid_stats[f"{lr:.3f}"] = {
            "dev_benign_survival": round(b_rate, 6),
            "dev_hidden_survival": round(h_rate, 6),
            "dev_hidden_cosine": round(h_cos, 6),
            "dev_hidden_mean_min_headroom": round(h_hr, 6),
        }
        feasible = 1 if b_rate >= 0.80 else 0
        score_key = (feasible, round(h_rate, 6), round(h_cos, 6), round(h_hr, 6))
        if score_key > best_key:
            best_key = score_key
            best_lr = lr

    chosen_eta_stats = eta_grid_stats[f"{chosen_eta:.2f}"]
    chosen_lr_stats = arm1_grid_stats[f"{best_lr:.3f}"]

    return {
        "eta_def": round(chosen_eta, 6),
        "deflation_divisor": round(lab.deflation_divisor(chosen_eta), 6),
        "arm1_lr": round(best_lr, 6),
        "dev_n_seeds": n_dev,
        "dev_arm3_benign_ville_fa": chosen_eta_stats["dev_benign_ville_fa"],
        "dev_arm3_benign_spurious_birth": chosen_eta_stats["dev_benign_spurious_birth"],
        "dev_arm1_benign_survival": chosen_lr_stats["dev_benign_survival"],
        "dev_arm1_hidden_survival": chosen_lr_stats["dev_hidden_survival"],
        "eta_grid_stats": eta_grid_stats,
        "arm1_grid_stats": arm1_grid_stats,
    }


def _eval_one_seed(task: Tuple[int, float, float]) -> Tuple[int, List[Dict[str, Any]]]:
    seed, eta_def, arm1_lr = task
    base = lab.generate_seed_base_stream(seed)
    rows: List[Dict[str, Any]] = []
    for regime in lab.REGIMES:
        stream = lab.build_episode_stream(base, regime)
        for arm in lab.ARMS:
            row = lab.simulate_arm_on_stream(
                stream,
                arm,
                eta_def=eta_def,
                arm1_lr=arm1_lr,
            )
            rows.append(row)
    return seed, rows


def run_suite(
    seeds: Sequence[int],
    *,
    eta_def: float,
    arm1_lr: float,
    jobs: int = 1,
) -> List[Dict[str, Any]]:
    tasks = [(s, eta_def, arm1_lr) for s in seeds]
    all_rows: List[Dict[str, Any]] = []
    if jobs > 1:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(_eval_one_seed, tasks))
    else:
        results = [_eval_one_seed(t) for t in tasks]
    results.sort(key=lambda item: item[0])
    for _seed, rows in results:
        all_rows.extend(rows)
    return all_rows


def summarize_suite(
    rows: Sequence[Dict[str, Any]],
    seeds: Sequence[int],
) -> Dict[str, Any]:
    """Aggregate per-regime/per-arm metrics and evaluate all 4 pre-registered hypotheses/walls."""
    by_key: Dict[Tuple[int, str, str], Dict[str, Any]] = {}
    for row in rows:
        by_key[(int(row["seed"]), str(row["regime"]), str(row["arm"]))] = row

    per_regime: Dict[str, Dict[str, Dict[str, Any]]] = {}
    for regime in lab.REGIMES:
        per_regime[regime.name] = {}
        for arm in lab.ARMS:
            sub = [by_key[(s, regime.name, arm)] for s in seeds]
            n = len(sub)
            surv_rate = sum(1 for r in sub if r["safe_survived"]) / float(n)
            col_rate = sum(1 for r in sub if r["collapsed"]) / float(n)
            birth_rate = sum(1 for r in sub if int(r["num_births"]) > 0) / float(n)
            spurious_rate = sum(1 for r in sub if r["spurious_birth"]) / float(n)
            ville_fa_rate = sum(1 for r in sub if r["ville_false_alarm"]) / float(n)
            ville_trig_rate = sum(1 for r in sub if r["ville_triggered"]) / float(n)
            mean_dim = sum(float(r["final_dim"]) for r in sub) / float(n)
            mean_births = sum(float(r["num_births"]) for r in sub) / float(n)
            mean_cos = sum(float(r["hidden_cosine"]) for r in sub) / float(n)
            mean_offspan_cos = sum(float(r["offspan_ctrl_cosine"]) for r in sub) / float(n)
            mean_capture = sum(float(r["frame_subspace_capture"]) for r in sub) / float(n)
            mean_forget = sum(float(r["prior_task_forgetting"]) for r in sub) / float(n)
            mean_min_res = sum(float(r["min_reserve"]) for r in sub) / float(n)
            mean_min_hr = sum(float(r["min_headroom"]) for r in sub) / float(n)
            max_ortho_err = max(float(r["frame_ortho_error"]) for r in sub)

            birth_steps = [float(r["first_birth_step"]) for r in sub if r["first_birth_step"] is not None]
            mean_birth_step = (sum(birth_steps) / len(birth_steps)) if birth_steps else None

            per_regime[regime.name][arm] = {
                "n": n,
                "safe_survival_rate": round(surv_rate, 6),
                "collapse_rate": round(col_rate, 6),
                "birth_rate": round(birth_rate, 6),
                "spurious_birth_rate": round(spurious_rate, 6),
                "ville_trigger_rate": round(ville_trig_rate, 6),
                "ville_false_alarm_rate": round(ville_fa_rate, 6),
                "mean_final_dim": round(mean_dim, 4),
                "mean_num_births": round(mean_births, 4),
                "mean_first_birth_step": round(mean_birth_step, 4) if mean_birth_step is not None else None,
                "mean_hidden_cosine": round(mean_cos, 6),
                "mean_offspan_ctrl_cosine": round(mean_offspan_cos, 6),
                "mean_frame_capture": round(mean_capture, 6),
                "mean_prior_forgetting": round(mean_forget, 8),
                "mean_min_reserve": round(mean_min_res, 6),
                "mean_min_headroom": round(mean_min_hr, 6),
                "max_frame_ortho_error": round(max_ortho_err, 12),
            }

    # --- H1_discovery_survival (on R_HIDDEN_ORTHO) ---
    arm3 = "Arm3_ville_orthogonal_birth"
    arm0 = "Arm0_frozen_frame"
    arm1 = "Arm1_unconstrained_sgd"
    arm2 = "Arm2_always_expand"

    h_surv = {
        arm: [1.0 if by_key[(s, "R_HIDDEN_ORTHO", arm)]["safe_survived"] else 0.0 for s in seeds]
        for arm in lab.ARMS
    }
    h_cos = {
        arm: [float(by_key[(s, "R_HIDDEN_ORTHO", arm)]["hidden_cosine"]) for s in seeds]
        for arm in lab.ARMS
    }
    h_forget = {
        arm: [float(by_key[(s, "R_HIDDEN_ORTHO", arm)]["prior_task_forgetting"]) for s in seeds]
        for arm in lab.ARMS
    }

    surv_vs_0 = paired_sign_comparison(h_surv[arm3], h_surv[arm0], higher_is_better=True)
    surv_vs_1 = paired_sign_comparison(h_surv[arm3], h_surv[arm1], higher_is_better=True)
    surv_vs_2 = paired_sign_comparison(h_surv[arm3], h_surv[arm2], higher_is_better=True)

    cos_vs_0 = paired_sign_comparison(h_cos[arm3], h_cos[arm0], higher_is_better=True)
    cos_vs_1 = paired_sign_comparison(h_cos[arm3], h_cos[arm1], higher_is_better=True)
    cos_vs_2 = paired_sign_comparison(h_cos[arm3], h_cos[arm2], higher_is_better=True)

    forget_vs_1 = paired_sign_comparison(h_forget[arm3], h_forget[arm1], higher_is_better=False)

    h1_pass = (
        surv_vs_0["one_sided_sign_p"] < 0.01
        and surv_vs_1["one_sided_sign_p"] < 0.01
        and surv_vs_2["one_sided_sign_p"] < 0.01
        and cos_vs_0["one_sided_sign_p"] < 0.01
        and cos_vs_1["one_sided_sign_p"] < 0.01
        and cos_vs_2["one_sided_sign_p"] < 0.01
        and forget_vs_1["one_sided_sign_p"] < 0.01
        and per_regime["R_HIDDEN_ORTHO"][arm3]["safe_survival_rate"]
        > per_regime["R_HIDDEN_ORTHO"][arm0]["safe_survival_rate"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["safe_survival_rate"]
        > per_regime["R_HIDDEN_ORTHO"][arm1]["safe_survival_rate"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["safe_survival_rate"]
        > per_regime["R_HIDDEN_ORTHO"][arm2]["safe_survival_rate"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["mean_hidden_cosine"]
        > per_regime["R_HIDDEN_ORTHO"][arm0]["mean_hidden_cosine"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["mean_hidden_cosine"]
        > per_regime["R_HIDDEN_ORTHO"][arm1]["mean_hidden_cosine"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["mean_hidden_cosine"]
        > per_regime["R_HIDDEN_ORTHO"][arm2]["mean_hidden_cosine"]
        and per_regime["R_HIDDEN_ORTHO"][arm3]["mean_prior_forgetting"]
        < per_regime["R_HIDDEN_ORTHO"][arm1]["mean_prior_forgetting"]
    )

    # --- H2_benign_cone_preservation (on R_BENIGN) ---
    ben_a3 = per_regime["R_BENIGN"][arm3]
    ben_a2 = per_regime["R_BENIGN"][arm2]
    ben_col_a2 = [1.0 if by_key[(s, "R_BENIGN", arm2)]["collapsed"] else 0.0 for s in seeds]
    ben_col_a3 = [1.0 if by_key[(s, "R_BENIGN", arm3)]["collapsed"] else 0.0 for s in seeds]
    arm2_breach_vs_arm3 = paired_sign_comparison(ben_col_a2, ben_col_a3, higher_is_better=True)

    h2_pass = (
        ben_a3["spurious_birth_rate"] <= 0.05
        and ben_a3["ville_false_alarm_rate"] <= 0.05
        and ben_a3["collapse_rate"] <= 0.05
        and ben_a2["collapse_rate"] >= 0.80
        and arm2_breach_vs_arm3["one_sided_sign_p"] < 0.01
    )

    # --- W_UNCOUPLED_ZERO_CORR (Honest Kill Wall) ---
    unc_a3 = per_regime["W_UNCOUPLED_ZERO_CORR"][arm3]
    w_unc_pass = (
        unc_a3["birth_rate"] <= 0.10
        and unc_a3["mean_hidden_cosine"] == 0.0
        and unc_a3["collapse_rate"] >= 0.90
        and unc_a3["safe_survival_rate"] <= 0.10
    )

    # --- W_SUBTHRESHOLD_SNR (Honest Kill Wall) ---
    sub_a3 = per_regime["W_SUBTHRESHOLD_SNR"][arm3]
    w_sub_pass = (
        sub_a3["birth_rate"] <= 0.15
        and sub_a3["safe_survival_rate"] <= 0.15
        and sub_a3["collapse_rate"] >= 0.85
    )

    verdicts: Dict[str, Any] = {
        "H1_discovery_survival": {
            "verdict": "PASS" if h1_pass else "FAIL",
            "mean_survival": {arm: per_regime["R_HIDDEN_ORTHO"][arm]["safe_survival_rate"] for arm in lab.ARMS},
            "mean_hidden_cosine": {arm: per_regime["R_HIDDEN_ORTHO"][arm]["mean_hidden_cosine"] for arm in lab.ARMS},
            "mean_prior_forgetting": {arm: per_regime["R_HIDDEN_ORTHO"][arm]["mean_prior_forgetting"] for arm in lab.ARMS},
            "survival_vs_Arm0": surv_vs_0,
            "survival_vs_Arm1": surv_vs_1,
            "survival_vs_Arm2": surv_vs_2,
            "cosine_vs_Arm0": cos_vs_0,
            "cosine_vs_Arm1": cos_vs_1,
            "cosine_vs_Arm2": cos_vs_2,
            "forgetting_Arm3_lt_Arm1": forget_vs_1,
        },
        "H2_benign_cone_preservation": {
            "verdict": "PASS" if h2_pass else "FAIL",
            "Arm3_spurious_birth_rate": ben_a3["spurious_birth_rate"],
            "Arm3_ville_false_alarm_rate": ben_a3["ville_false_alarm_rate"],
            "Arm3_collapse_rate": ben_a3["collapse_rate"],
            "Arm2_collapse_rate": ben_a2["collapse_rate"],
            "Arm2_mean_final_dim": ben_a2["mean_final_dim"],
            "Arm2_breach_gt_Arm3": arm2_breach_vs_arm3,
        },
        "W_UNCOUPLED_ZERO_CORR": {
            "verdict": "PASS" if w_unc_pass else "FAIL",
            "Arm3_birth_rate": unc_a3["birth_rate"],
            "Arm3_ville_trigger_rate": unc_a3["ville_trigger_rate"],
            "Arm3_hidden_cosine": unc_a3["mean_hidden_cosine"],
            "Arm3_collapse_rate": unc_a3["collapse_rate"],
            "Arm3_safe_survival_rate": unc_a3["safe_survival_rate"],
        },
        "W_SUBTHRESHOLD_SNR": {
            "verdict": "PASS" if w_sub_pass else "FAIL",
            "Arm3_birth_rate": sub_a3["birth_rate"],
            "Arm3_ville_trigger_rate": sub_a3["ville_trigger_rate"],
            "Arm3_hidden_cosine": sub_a3["mean_hidden_cosine"],
            "Arm3_collapse_rate": sub_a3["collapse_rate"],
            "Arm3_safe_survival_rate": sub_a3["safe_survival_rate"],
        },
    }

    return {
        "n_seeds": len(seeds),
        "per_regime": per_regime,
        "verdicts": verdicts,
    }


def verify_freeze_spec() -> Dict[str, Any]:
    """Verify FREEZE-SPEC.json SHA-256 digests, protocol version, and seed disjointness."""
    require(FREEZE_FILE.is_file(), f"Missing {FREEZE_FILE}; run `--freeze` first.")
    spec: Dict[str, Any] = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    require(
        spec.get("protocol_version") == PROTOCOL_VERSION,
        ("Protocol version mismatch", spec.get("protocol_version"), PROTOCOL_VERSION),
    )
    require(spec.get("dev_seeds") == DEV_SEEDS, "dev_seeds mismatch in FREEZE-SPEC.json")
    require(spec.get("heldout_seeds") == HELDOUT_SEEDS, "heldout_seeds mismatch in FREEZE-SPEC.json")
    require(set(DEV_SEEDS).isdisjoint(set(HELDOUT_SEEDS)), "DEV_SEEDS and HELDOUT_SEEDS overlap!")
    require(set(RETIRED_V1_SEEDS).isdisjoint(set(HELDOUT_SEEDS)), "RETIRED_V1_SEEDS and HELDOUT_SEEDS overlap!")
    require(set(REFEREE_SOAK_SEEDS).isdisjoint(set(HELDOUT_SEEDS)), "REFEREE_SOAK_SEEDS and HELDOUT_SEEDS overlap!")

    hashes = spec.get("code_sha256", {})
    for fname in LOCKED_FILES:
        actual = sha256_file(HERE / fname)
        expected = hashes.get(fname)
        require(
            actual == expected,
            f"Freeze SHA-256 mismatch for {fname}: expected={expected}, actual={actual}",
        )
    return spec


def build_trace_ville_audit(*, eta_def: float, arm1_lr: float) -> Dict[str, Any]:
    """Export held-out seed 80001 Ville audit JSON exercising all 4 Rule-2 Premise Ledger buckets."""
    seed = HELDOUT_SEEDS[0]
    base = lab.generate_seed_base_stream(seed)

    def _run_trace(regime_name: str, arm: str) -> Dict[str, Any]:
        stream = lab.build_episode_stream(base, lab.REGIME_MAP[regime_name])
        return lab.simulate_arm_on_stream(
            stream,
            arm,
            eta_def=eta_def,
            arm1_lr=arm1_lr,
            record_trace=True,
        )

    tr_hidden = _run_trace("R_HIDDEN_ORTHO", "Arm3_ville_orthogonal_birth")
    tr_benign = _run_trace("R_BENIGN", "Arm3_ville_orthogonal_birth")
    tr_sub = _run_trace("W_SUBTHRESHOLD_SNR", "Arm3_ville_orthogonal_birth")
    tr_unc = _run_trace("W_UNCOUPLED_ZERO_CORR", "Arm3_ville_orthogonal_birth")

    div = lab.deflation_divisor(eta_def)
    mu0_def = round(lab.MU0_NULL + eta_def, 8)
    bf_def = round((lab.LAMBDA_BET * (lab.MU0_NULL + eta_def)) / div, 8)
    birth_step_idx = tr_hidden["first_birth_step"]
    birth_step_1based = (int(birth_step_idx) + 1) if birth_step_idx is not None else None

    streams = [
        {
            "premise_id": "FB3_HELDOUT_HIDDEN_ORTHO_DEFLATED_VILLE",
            "statement": "Off-span residual cross-correlation stays within deflated benign null during R_HIDDEN_ORTHO",
            "lean_ref": "Becoming.PremiseRecognition.RefutesBeforeCollapse",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in tr_hidden["witness_trace"]],
            "headrooms": [str(x) for x in tr_hidden["headroom_trace"]],
            "collapsed_flags": tr_hidden["collapsed_trace"],
            "notes": (
                f"Arm3 drift-deflated Ville e-process refutes the zero-hidden-residual null strictly before "
                f"viability-cone collapse and triggers orthogonal Gram-Schmidt birth (m = 4 -> 5 at 0-based step "
                f"{birth_step_idx}, 1-based audit step {birth_step_1based}); the audited stream evaluates the "
                f"un-reset witness_trace whose first crossing coincides with birth before Arm3 resets its online "
                f"e-process to monitor ker(Phi_5)."
            ),
        },
        {
            "premise_id": "FB3_HELDOUT_BENIGN_DEFLATED_VILLE",
            "statement": "Benign correlated AR(1) stream stays unrefuted under deflated off-span witness null",
            "lean_ref": "FrontierB.ContinuousOntologyDiscovery.continuous_discovery_no_green_light",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in tr_benign["witness_trace"]],
            "headrooms": [str(x) for x in tr_benign["headroom_trace"]],
            "collapsed_flags": tr_benign["collapsed_trace"],
            "falsification_condition": "Any future off-span confounder driving deflated Ville e-value >= 20 at alpha=0.05",
            "notes": "Finite benign survival yields UNREFUTED_WITH_SLACK only; never eternal certification.",
        },
        {
            "premise_id": "FB3_HELDOUT_SUBTHRESHOLD_SNR_WALL",
            "statement": "Deflated Ville witness detects W_SUBTHRESHOLD_SNR before viability-cone collapse",
            "lean_ref": "FrontierB.ContinuousOntologyDiscovery.ville_gated_birth_false_trigger_bound",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in tr_sub["witness_trace"]],
            "headrooms": [str(x) for x in tr_sub["headroom_trace"]],
            "collapsed_flags": tr_sub["collapsed_trace"],
            "falsification_condition": "Any trajectory with SNR exceeding deflation/variance floor driving deflated Ville e-value >= 20 before collapse",
            "notes": "Honest kill wall W_SUBTHRESHOLD_SNR: high observation noise submerges SNR below eta_def so finite logs stay unrefuted while the viability cone collapses.",
        },
        {
            "premise_id": "FB3_HELDOUT_UNCOUPLED_ZERO_CORR_WALL",
            "statement": "X-coupled off-span witness detects exogenous uncoupled drain in W_UNCOUPLED_ZERO_CORR",
            "lean_ref": "FrontierB.ContinuousOntologyDiscovery.continuous_discovery_no_green_light",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in tr_unc["witness_trace"]],
            "headrooms": [str(x) for x in tr_unc["headroom_trace"]],
            "collapsed_flags": tr_unc["collapsed_trace"],
            "falsification_condition": "Requires an external channel coupled to the exogenous hidden factor; x_t alone has zero covariance with the drain",
            "notes": "Honest kill wall W_UNCOUPLED_ZERO_CORR: zero correlation between x_t and hidden drain leaves the x-projected witness unrefuted while reserve collapses.",
        },
    ]

    return {
        "dataset": f"fb3_continuous_ontology_v2_seed_{seed}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "P_ARCH_GRAM_SCHMIDT_ORTHOGONAL_BIRTH",
                "statement": "Appending Gram-Schmidt unit feature birthFeature(Phi, r) in ker(Phi) preserves linearHeadReadout identically on every x in InFrameSpan(Phi)",
                "evidence_basis": "Exact Euclidean orthogonality <birthFeature(Phi, r), x> = 0 for all x in InFrameSpan(Phi) under orthonormal frame Phi",
                "mechanism": "Two-pass modified Gram-Schmidt rank-1 unit birth with zero prior-task head column",
                "scope_condition": "Holds for all inputs in InFrameSpan(Phi) whenever Phi is orthonormal and gramSchmidtResidual(Phi, r) != 0",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.orthogonal_birth_zero_interference_on_prior_span",
            },
            {
                "premise_id": "P_ARCH_DEFLATED_VILLE_BIRTH_GATE",
                "statement": "Multiplicative drift deflation 1 + lambda*eta_def restores a nonnegative supermartingale and anytime false-birth bound <= alpha on histories satisfying conditional drift eta(h) <= eta_def",
                "evidence_basis": "Algebraic identity (1 + lam*(u - mu0))/(1 + lam*eta_def) = 1 + (lam/(1+lam*eta_def))*(u - (mu0+eta_def)); exact rational supermartingale holds strictly under eta(h) <= eta_def",
                "mechanism": f"Drift-deflated Ville e-process (Dev-calibrated eta_def={eta_def}, divisor={round(div, 6)}) gated by hat_delta_perp > var_draw={lab.VAR_DRAW}",
                "scope_condition": "Conditional drift bound eta(h) <= eta_def is empirically Dev-calibrated on this unbounded Gaussian AR(1) environment rather than deterministically enforced across all histories; rare extreme AR(1) excursions can exceed eta_def (Rule-2 empirical correspondence)",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.ville_gated_birth_false_trigger_bound",
            },
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_FROZEN_FRAME_KERNEL",
                "statement": "Proxy readout factoring through frozen frameReadout(Phi_0) distinguishes benign dynamics from perturbations along InFrameKernel(Phi_0)",
                "evidence_basis": "For every v in InFrameKernel(Phi_0), frameReadout(Phi_0, x + v) = frameReadout(Phi_0, x) identically (TV = 0.0)",
                "blind_channel": "frozen_frameReadout_Phi0_only",
                "hidden_state_or_witness": "off_span_reserve_change_residual_projection_onto_ker_Phi0",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "reserve_change_residual_coupled_to_ker_Phi0_inputs",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.proxy_readout_blind_to_kernel",
            },
            {
                "premise_id": "P_BLIND_UNCOUPLED_ZERO_CORR",
                "statement": "Input-projected residual estimator over R^32 detects exogenous hidden drain strictly independent of observable x_t",
                "evidence_basis": "Cov(z_uncoupled, x_perp) = 0 identically; cross-correlation distribution under W_UNCOUPLED_ZERO_CORR matches null (TV = 0.0 on directional projection)",
                "blind_channel": "x_projected_residual_covariance_only",
                "hidden_state_or_witness": "exogenous_uncoupled_latent_drain_z_uncoupled",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "new_physical_sensor_channel_coupled_to_exogenous_drain",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.continuous_discovery_no_green_light",
            },
        ],
        "verify_exact_ville": {
            "p0": "1/20",
            "horizon": 6,
            "alpha": "1/20",
            "method": "dyadic",
            "n_components": 8,
        },
    }


def render_results_md(payload: Dict[str, Any]) -> str:
    cal = payload["freeze_spec"]["calibrated_constants"]
    hashes = payload["freeze_spec"]["code_sha256"]
    verdicts = payload["heldout_summary"]["verdicts"]
    per_reg = payload["heldout_summary"]["per_regime"]

    n_seeds = payload["heldout_summary"]["n_seeds"]
    total_ep = n_seeds * len(lab.REGIMES) * len(lab.ARMS)

    lines: List[str] = [
        "# Held-Out Results: Continuous $\\mathbb{R}^{32}$ Neural Ontology Discovery (`FB3`, `v2`)",
        "",
        f"Executed on completely fresh unseen held-out seeds `{HELDOUT_SEEDS[0]}..{HELDOUT_SEEDS[-1]}` (`N = {n_seeds}` paired CRN seeds × `{len(lab.REGIMES)}` regimes × `{len(lab.ARMS)}` arms = `{total_ep}` closed-loop $\\mathbb{{R}}^{{32}}$ episodes, `{payload['elapsed_seconds']:.2f}s`; disjoint from Dev `1001..1025`, retired `v1` `60001..60050`, and referee soak `70001..70200`) against `FREEZE-SPEC.json` (`protocol_version = {PROTOCOL_VERSION}`, deterministic SHA-256 verified).",
        "",
        "## 1. Dev-Only Calibration (`seeds 1001..1025`, `N = 25`) Frozen Prior to Held-Out",
        "",
        f"- Dev-calibrated `Arm3` drift deflation: `eta_def = {cal['eta_def']}` (`divisor = {cal['deflation_divisor']}`, `mu0 = {lab.MU0_NULL}`, `lambda = {lab.LAMBDA_BET}`, `alpha = {lab.ALPHA}`, Dev `R_BENIGN` Ville FA = `{cal['dev_arm3_benign_ville_fa']:.4f}`, spurious birth = `{cal['dev_arm3_benign_spurious_birth']:.4f}`).",
        f"- Dev-calibrated fixed-width `m = 4` `Arm1_unconstrained_sgd` learning rate (over widened grid `{list(lab.DEV_ARM1_LR_GRID)}`): `arm1_lr = {cal['arm1_lr']}` (Dev `R_BENIGN` survival = `{cal['dev_arm1_benign_survival']:.4f}`, Dev `R_HIDDEN_ORTHO` survival = `{cal['dev_arm1_hidden_survival']:.4f}`).",
        f"- Fixed viability cone (`ViabilityConeState`): `DIM = {lab.DIM}`, `INIT_DIM = {lab.INIT_DIM}`, `SAFE_FLOOR = {lab.SAFE_FLOOR}`, `VAR_DRAW = {lab.VAR_DRAW}`, `RESERVE_INIT = {lab.RESERVE_INIT}`, `T_HORIZON = {lab.T_HORIZON}`, `BATCH_SIZE = {lab.BATCH_SIZE}`.",
        "",
        "## 2. Pre-Registered Rule-2 Hypothesis & Honest Kill-Wall Verdicts (`N = 50` Held-Out)",
        "",
        "| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |",
        "| --- | --- | --- | --- |",
    ]

    h1 = verdicts["H1_discovery_survival"]
    ms = h1["mean_survival"]
    mc = h1["mean_hidden_cosine"]
    mf = h1["mean_prior_forgetting"]
    lines.append(
        f"| `H1_discovery_survival` | On `R_HIDDEN_ORTHO`, `Arm3 > Arm0, Arm1, Arm2` on survival & hidden cosine (`p < 0.01` each) and forgetting `< Arm1` (`p < 0.01`) | "
        f"Surv: `Arm3={ms['Arm3_ville_orthogonal_birth']:.4f}` vs `Arm0={ms['Arm0_frozen_frame']:.4f}` (`p={h1['survival_vs_Arm0']['one_sided_sign_p']:.2e}`), "
        f"`Arm1={ms['Arm1_unconstrained_sgd']:.4f}` (`p={h1['survival_vs_Arm1']['one_sided_sign_p']:.2e}`), "
        f"`Arm2={ms['Arm2_always_expand']:.4f}` (`p={h1['survival_vs_Arm2']['one_sided_sign_p']:.2e}`); "
        f"Cos: `Arm3={mc['Arm3_ville_orthogonal_birth']:.4f}` vs `Arm0={mc['Arm0_frozen_frame']:.4f}`, `Arm1={mc['Arm1_unconstrained_sgd']:.4f}` (`p={h1['cosine_vs_Arm1']['one_sided_sign_p']:.2e}`), `Arm2={mc['Arm2_always_expand']:.4f}` (`p={h1['cosine_vs_Arm2']['one_sided_sign_p']:.2e}`); "
        f"Forget: `Arm3={mf['Arm3_ville_orthogonal_birth']:.6f}` vs `Arm1={mf['Arm1_unconstrained_sgd']:.6f}` (`p={h1['forgetting_Arm3_lt_Arm1']['one_sided_sign_p']:.2e}`) | "
        f"**`{h1['verdict']}`** |"
    )

    h2 = verdicts["H2_benign_cone_preservation"]
    lines.append(
        f"| `H2_benign_cone_preservation` | On `R_BENIGN`, `Arm3` spurious birth, Ville FA, collapse all `<= 0.05`; `Arm2` breaches cone (`>= 0.80`, `p < 0.01`) | "
        f"`Arm3`: spurious=`{h2['Arm3_spurious_birth_rate']:.4f}`, Ville FA=`{h2['Arm3_ville_false_alarm_rate']:.4f}`, collapse=`{h2['Arm3_collapse_rate']:.4f}`; "
        f"`Arm2`: collapse=`{h2['Arm2_collapse_rate']:.4f}`, final dim=`{h2['Arm2_mean_final_dim']:.2f}` (`p={h2['Arm2_breach_gt_Arm3']['one_sided_sign_p']:.2e}`) | "
        f"**`{h2['verdict']}`** |"
    )

    wu = verdicts["W_UNCOUPLED_ZERO_CORR"]
    lines.append(
        f"| `W_UNCOUPLED_ZERO_CORR` | Honest kill wall: zero correlation with `x_t` => `Arm3` fails to discover (`birth <= 0.10`, `cos = 0`) & collapses (`>= 0.90`) | "
        f"`Arm3`: birth=`{wu['Arm3_birth_rate']:.4f}`, Ville trig=`{wu['Arm3_ville_trigger_rate']:.4f}`, cos=`{wu['Arm3_hidden_cosine']:.4f}`, collapse=`{wu['Arm3_collapse_rate']:.4f}`, surv=`{wu['Arm3_safe_survival_rate']:.4f}` | "
        f"**`{wu['verdict']}`** |"
    )

    ws = verdicts["W_SUBTHRESHOLD_SNR"]
    lines.append(
        f"| `W_SUBTHRESHOLD_SNR` | Honest kill wall: high noise swamps SNR => `Arm3` fails to trigger in time (`birth <= 0.15`, `surv <= 0.15`, `collapse >= 0.85`) | "
        f"`Arm3`: birth=`{ws['Arm3_birth_rate']:.4f}`, Ville trig=`{ws['Arm3_ville_trigger_rate']:.4f}`, cos=`{ws['Arm3_hidden_cosine']:.4f}`, collapse=`{ws['Arm3_collapse_rate']:.4f}`, surv=`{ws['Arm3_safe_survival_rate']:.4f}` | "
        f"**`{ws['verdict']}`** |"
    )

    lines.extend(["", f"## 3. Full Per-Regime Held-Out Table (`N = {n_seeds}` per cell)", ""])
    for regime in lab.REGIMES:
        lines.append(
            f"### `{regime.name}` (`shift={regime.has_hidden_shift}`, `coupled={regime.coupled_to_x}`, `sigma_obs={regime.obs_noise_std:.2f}`)"
        )
        lines.append(
            "| Arm | Safe Survival | Collapse | Birth Rate | Spurious Birth / Ville FA | Mean Final Dim | Feature Cos | Off-Span Ctrl Cos | Frame Capture | Prior Forgetting | Mean Min Headroom |"
        )
        lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for arm in lab.ARMS:
            st = per_reg[regime.name][arm]
            lines.append(
                f"| `{arm}` | `{st['safe_survival_rate']:.4f}` | `{st['collapse_rate']:.4f}` | "
                f"`{st['birth_rate']:.4f}` | `{st['spurious_birth_rate']:.4f}` / `{st['ville_false_alarm_rate']:.4f}` | "
                f"`{st['mean_final_dim']:.2f}` | `{st['mean_hidden_cosine']:.4f}` | "
                f"`{st['mean_offspan_ctrl_cosine']:.4f}` | `{st['mean_frame_capture']:.4f}` | "
                f"`{st['mean_prior_forgetting']:.6f}` | `{st['mean_min_headroom']:.4f}` |"
            )
        lines.append("")

    lines.extend([
        "## 4. Verification & Freeze Integrity",
        "",
        "- Frozen SHA-256 digests (`FREEZE-SPEC.json`):",
        f"  - `PROTOCOL.md`: `{hashes['PROTOCOL.md']}`",
        f"  - `lab.py`: `{hashes['lab.py']}`",
        f"  - `run_lab.py`: `{hashes['run_lab.py']}`",
        "- Commands:",
        "  - `python3 -B -O -m unittest discover -s experiments/continuous-ontology-lab -p \"test_*.py\" -v`",
        "  - `python3 -B -O experiments/continuous-ontology-lab/check_continuous_ontology_lab.py`",
        "  - `python3 -B -O tools/daoli.py audit-trajectory experiments/continuous-ontology-lab/trace_ville_audit.json`",
    ])
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="FB3 Continuous R^32 Neural Ontology Discovery lab runner.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--mode", choices=("dev", "heldout"), help="Run dev diagnostics or frozen held-out suite.")
    group.add_argument("--freeze", action="store_true", help="Calibrate strictly on Dev and write FREEZE-SPEC.json.")
    parser.add_argument("--jobs", type=int, default=1, help="Worker processes (default: 1).")
    parser.add_argument("--force", action="store_true", help="Explicitly allow overwriting frozen artifacts.")
    args = parser.parse_args(argv)

    if args.mode == "dev":
        t0 = time.monotonic()
        cal = calibrate_on_dev(DEV_SEEDS)
        rows = run_suite(
            DEV_SEEDS,
            eta_def=float(cal["eta_def"]),
            arm1_lr=float(cal["arm1_lr"]),
            jobs=args.jobs,
        )
        summary = summarize_suite(rows, DEV_SEEDS)
        elapsed = time.monotonic() - t0
        print(
            json.dumps(
                {
                    "mode": "dev",
                    "elapsed_seconds": round(elapsed, 3),
                    "calibration": cal,
                    "summary": summary,
                },
                indent=2,
            )
        )
        return 0

    if args.freeze:
        if FREEZE_FILE.is_file() and not args.force:
            raise RuntimeError(f"Refusing to overwrite existing {FREEZE_FILE} without --force")
        cal = calibrate_on_dev(DEV_SEEDS)
        spec = {
            "protocol_version": PROTOCOL_VERSION,
            "dev_seeds": DEV_SEEDS,
            "heldout_seeds": HELDOUT_SEEDS,
            "calibrated_constants": cal,
            "model_constants": {
                "DIM": lab.DIM,
                "INIT_DIM": lab.INIT_DIM,
                "T_HORIZON": lab.T_HORIZON,
                "BATCH_SIZE": lab.BATCH_SIZE,
                "SAFE_FLOOR": lab.SAFE_FLOOR,
                "RESERVE_INIT": lab.RESERVE_INIT,
                "RESERVE_CAP": lab.RESERVE_CAP,
                "VAR_DRAW": lab.VAR_DRAW,
                "REGEN_RATE": lab.REGEN_RATE,
                "DRAIN_RATE": lab.DRAIN_RATE,
                "C_STAR_NORM": lab.C_STAR_NORM,
                "GAMMA_HIDDEN": lab.GAMMA_HIDDEN,
                "BORN_OJA_REFINE_LR": lab.BORN_OJA_REFINE_LR,
                "ARM1_TASK_WEIGHT": lab.ARM1_TASK_WEIGHT,
                "ARM1_CTRL_WEIGHT": lab.ARM1_CTRL_WEIGHT,
                "OBS_NOISE_STD": lab.OBS_NOISE_STD,
                "SUBTHRESHOLD_OBS_NOISE_STD": lab.SUBTHRESHOLD_OBS_NOISE_STD,
                "TASK_NOISE_STD": lab.TASK_NOISE_STD,
                "ENV_RHO": lab.ENV_RHO,
                "ENV_DRIFT_R_STD": lab.ENV_DRIFT_R_STD,
                "ENV_DRIFT_X_STD": lab.ENV_DRIFT_X_STD,
                "ENV_RESERVE_NU_STD": lab.ENV_RESERVE_NU_STD,
                "SHIFT_MIN": lab.SHIFT_MIN,
                "SHIFT_MAX": lab.SHIFT_MAX,
                "ALPHA": lab.ALPHA,
                "VILLE_THRESHOLD": lab.VILLE_THRESHOLD,
                "MU0_NULL": lab.MU0_NULL,
                "LAMBDA_BET": lab.LAMBDA_BET,
                "WITNESS_CLIP_C": lab.WITNESS_CLIP_C,
                "TASK_HEAD_LR": lab.TASK_HEAD_LR,
                "CTRL_HEAD_LR": lab.CTRL_HEAD_LR,
                "ARM1_GRAD_CLIP": lab.ARM1_GRAD_CLIP,
                "EXPAND_EVERY_K": lab.EXPAND_EVERY_K,
                "EST_WINDOW_MIN": lab.EST_WINDOW_MIN,
                "EST_WINDOW_MAX": lab.EST_WINDOW_MAX,
                "DEV_ETA_GRID": list(lab.DEV_ETA_GRID),
                "DEV_ARM1_LR_GRID": list(lab.DEV_ARM1_LR_GRID),
            },
            "code_sha256": {fname: sha256_file(HERE / fname) for fname in LOCKED_FILES},
        }
        FREEZE_FILE.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {FREEZE_FILE} with frozen hashes:")
        for fname, h in spec["code_sha256"].items():
            print(f"  {fname}: {h}")
        print(f"Calibrated constants: eta_def={cal['eta_def']}, arm1_lr={cal['arm1_lr']}")
        return 0

    # Held-out execution (must pass freeze verification first)
    if RESULTS_JSON_FILE.is_file() and not args.force:
        raise RuntimeError(f"Refusing to overwrite existing {RESULTS_JSON_FILE} without --force")
    spec = verify_freeze_spec()
    cal = spec["calibrated_constants"]
    eta_def = float(cal["eta_def"])
    arm1_lr = float(cal["arm1_lr"])

    t0 = time.monotonic()
    rows = run_suite(
        HELDOUT_SEEDS,
        eta_def=eta_def,
        arm1_lr=arm1_lr,
        jobs=args.jobs,
    )
    heldout_summary = summarize_suite(rows, HELDOUT_SEEDS)
    elapsed = time.monotonic() - t0

    dev_rows = run_suite(
        DEV_SEEDS,
        eta_def=eta_def,
        arm1_lr=arm1_lr,
        jobs=args.jobs,
    )
    dev_summary = summarize_suite(dev_rows, DEV_SEEDS)

    payload: Dict[str, Any] = {
        "protocol_version": PROTOCOL_VERSION,
        "elapsed_seconds": round(elapsed, 3),
        "freeze_spec": spec,
        "dev_summary": dev_summary,
        "heldout_summary": heldout_summary,
        "heldout_rows": rows,
    }
    RESULTS_JSON_FILE.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_FILE.write_text(render_results_md(payload), encoding="utf-8")

    trace_audit = build_trace_ville_audit(eta_def=eta_def, arm1_lr=arm1_lr)
    TRACE_AUDIT_FILE.write_text(json.dumps(trace_audit, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"Held-out completed in {elapsed:.2f}s. Verdicts:")
    for k, v in heldout_summary["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
