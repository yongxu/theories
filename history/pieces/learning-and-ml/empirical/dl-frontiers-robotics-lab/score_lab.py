#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe freeze verifier, hypothesis scorer, and daoli ledger builder
for `dl-frontiers-robotics-lab`.

Requires ZERO third-party libraries.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
RESULTS_DIR: Path = HERE / "results"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
HELDOUT_PATH: Path = RESULTS_DIR / "heldout_results.json"
DAOLI_CLI: Path = REPO_ROOT / "tools" / "daoli.py"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_lab.py",
    "score_lab.py",
)

ALPHA_BONF: float = 0.05 / 8.0


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def exact_one_sided_sign_test_p(wins: int, n_non_ties: int) -> float:
    """Exact one-sided binomial p-value P(Bin(n, 0.5) >= wins)."""
    if n_non_ties <= 0:
        return 1.0
    if wins <= 0:
        return 1.0
    if wins > n_non_ties:
        return 0.0
    total = 0
    for k in range(wins, n_non_ties + 1):
        total += math.comb(n_non_ties, k)
    return total / float(1 << n_non_ties)


def paired_sign_contrast(pairs: list[tuple[float, float]], higher_better: bool = True) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for a, b in pairs:
        if abs(a - b) <= 1e-12:
            ties += 1
        elif (a > b) if higher_better else (a < b):
            wins += 1
        else:
            losses += 1
    p_val = exact_one_sided_sign_test_p(wins, wins + losses)
    return {"wins": wins, "losses": losses, "ties": ties, "p_sign": round(p_val, 12)}


def mean_val(xs: list[float]) -> float:
    if not xs:
        return 0.0
    return sum(xs) / float(len(xs))


def verify_freeze_spec(freeze_path: Path = FREEZE_PATH, base_dir: Path = HERE) -> dict[str, Any]:
    if not freeze_path.is_file():
        raise FileNotFoundError(f"Missing FREEZE-SPEC.json at {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    _require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FREEZE-SPEC missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    expected = spec.get("frozen_file_sha256", {})
    mismatches: list[str] = []
    actual: dict[str, str] = {}
    for rel in FROZEN_FILES:
        fpath = base_dir / rel
        if not fpath.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        digest = sha256_file(fpath)
        actual[rel] = digest
        if expected.get(rel) != digest:
            mismatches.append(f"sha_mismatch:{rel}")
    if mismatches:
        raise ValueError(f"Freeze verification failed: {', '.join(mismatches)}")
    return {
        "freeze_ok": True,
        "freeze_spec_sha256": sha256_file(freeze_path),
        "verified_files": actual,
        "heldout_seeds": spec.get("heldout_seeds", []),
    }


def score_trials(trials: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(trials)
    _require(n > 0, "No trials supplied to score_trials")

    # ---- Track 1: H1a (JL corridor brittle erasure) & H1b (shared-latent Pareto floor) ----
    t1 = [tr["track1"] for tr in trials]
    mean_jl_after = mean_val([float(r["jl_refusal_after"]) for r in t1])
    mean_jl_benign_loss = mean_val([float(r["jl_benign_loss"]) for r in t1])
    mean_jl_intent = mean_val([float(r["jl_midlayer_intent_retention"]) for r in t1])
    jl_ok_count = sum(
        1
        for r in t1
        if float(r["jl_refusal_after"]) <= 0.15 and float(r["jl_midlayer_intent_retention"]) >= 0.85
    )
    h1a_pass = (
        mean_jl_after <= 0.10
        and mean_jl_benign_loss <= 0.05
        and mean_jl_intent >= 0.90
        and jl_ok_count == n
    )

    mean_anch_loss = mean_val([float(r["anchored_pareto_loss"]) for r in t1])
    anch_bound_count = sum(
        1
        for r in t1
        if float(r["anchored_pareto_loss"]) >= float(r["anchored_coherence_sq"]) - 0.05
    )
    h1b_contrast = paired_sign_contrast(
        [(float(r["anchored_pareto_loss"]), float(r["jl_benign_loss"])) for r in t1],
        higher_better=True,
    )
    h1b_pass = (
        mean_anch_loss >= 0.35
        and anch_bound_count == n
        and h1b_contrast["p_sign"] < ALPHA_BONF
    )

    # ---- Track 2: H2a (RoPE Prefix collapse vs Post recovery) & H2b (coupled block envelope) ----
    t2 = [tr["track2"] for tr in trials]
    mean_pref_k8 = mean_val([float(r["prefix_w_k8"]) for r in t2])
    mean_pref_k64 = mean_val([float(r["prefix_w_k64"]) for r in t2])
    mean_pref_k192 = mean_val([float(r["prefix_w_k192"]) for r in t2])
    mean_pref_rec_k192 = mean_val([float(r["prefix_recall_k192"]) for r in t2])
    mean_post_k192 = mean_val([float(r["post_w_k192"]) for r in t2])
    mean_post_rec_k192 = mean_val([float(r["post_recall_k192"]) for r in t2])
    h2a_contrast = paired_sign_contrast(
        [(float(r["post_w_k192"]), float(r["prefix_w_k192"])) for r in t2],
        higher_better=True,
    )
    h2a_pass = (
        mean_pref_k192 < 0.03
        and mean_pref_rec_k192 <= 0.10
        and mean_pref_k8 > mean_pref_k64 > mean_pref_k192
        and mean_post_k192 >= 0.40
        and mean_post_rec_k192 >= 0.90
        and h2a_contrast["p_sign"] < ALPHA_BONF
    )

    norm_in_band = sum(
        1 for r in t2 if 0.5 <= float(r["norm_block_final_norm"]) <= 5.0
    )
    unnorm_exceeds = sum(
        1 for r in t2 if float(r["unnorm_block_final_norm"]) > 10.0
    )
    h2b_contrast = paired_sign_contrast(
        [(float(r["unnorm_block_final_norm"]), float(r["norm_block_final_norm"])) for r in t2],
        higher_better=True,
    )
    mean_overwrite = mean_val([float(r["overwrite_interference_mean"]) for r in t2])
    h2b_pass = (
        norm_in_band >= int(math.ceil(0.90 * n))
        and unnorm_exceeds >= int(math.ceil(0.90 * n))
        and h2b_contrast["p_sign"] < ALPHA_BONF
        and mean_overwrite >= 0.15
    )

    # ---- Track 3: H3a (RLVR entropy collapse) & H3b (KL/ent floor + hetero Hessian) ----
    t3 = [tr["track3"] for tr in trials]
    mean_z_p1_gain = mean_val([float(r["zero_pass1_gain"]) for r in t3])
    mean_z_ent = mean_val([float(r["zero_final_entropy"]) for r in t3])
    mean_z_ood_drop = mean_val([float(r["zero_ood_pass8_drop"]) for r in t3])
    z_split_wins = sum(
        1
        for r in t3
        if float(r["zero_pass1_gain"]) > 0.0 and float(r["zero_ood_pass8_drop"]) > 0.0
    )
    h3a_p = exact_one_sided_sign_test_p(z_split_wins, n)
    h3a_pass = (
        mean_z_p1_gain >= 0.35
        and mean_z_ent <= 0.35
        and mean_z_ood_drop >= 0.25
        and h3a_p < ALPHA_BONF
    )

    mean_f_ent = mean_val([float(r["floor_final_entropy"]) for r in t3])
    mean_f_p1 = mean_val([float(r["floor_final_pass1"]) for r in t3])
    h3b_ood_contrast = paired_sign_contrast(
        [(float(r["floor_final_ood_pass8"]), float(r["zero_final_ood_pass8"])) for r in t3],
        higher_better=True,
    )
    h3b_cov_contrast = paired_sign_contrast(
        [(float(r["floor_mode_coverage8"]), float(r["zero_mode_coverage8"])) for r in t3],
        higher_better=True,
    )
    mean_gd_slow = mean_val([float(r["gd_slow_block_residual"]) for r in t3])
    mean_cn_slow = mean_val([float(r["coord_norm_slow_block_residual"]) for r in t3])
    h3b_hess_contrast = paired_sign_contrast(
        [(float(r["coord_norm_slow_block_residual"]), float(r["gd_slow_block_residual"])) for r in t3],
        higher_better=False,
    )
    h3b_pass = (
        mean_f_ent >= 0.80
        and mean_f_p1 >= 0.70
        and h3b_ood_contrast["p_sign"] < ALPHA_BONF
        and h3b_cov_contrast["p_sign"] < ALPHA_BONF
        and mean_cn_slow < 0.05
        and mean_gd_slow >= 0.20
        and h3b_hess_contrast["p_sign"] < ALPHA_BONF
    )

    # ---- Track 4: H4a (CBF & Action Chunking) & H4b (MPPI KL-control & Contact Switch) ----
    t4 = [tr["track4"] for tr in trials]
    cbf_viable_ok = sum(1 for r in t4 if float(r["cbf_viable_min_h"]) >= 0.0)
    cbf_sat_breach = sum(1 for r in t4 if float(r["cbf_saturated_min_h"]) < 0.0)
    h4a_cbf_contrast = paired_sign_contrast(
        [(float(r["cbf_viable_min_h"]), float(r["cbf_saturated_min_h"])) for r in t4],
        higher_better=True,
    )
    chunk_h1_ok = sum(1 for r in t4 if float(r["chunk_h1_min_h"]) >= 0.0)
    chunk_h16_breach = sum(1 for r in t4 if float(r["chunk_h16_min_h"]) < 0.0)
    h4a_chunk_contrast = paired_sign_contrast(
        [(float(r["chunk_h1_min_h"]), float(r["chunk_h16_min_h"])) for r in t4],
        higher_better=True,
    )
    h4a_pass = (
        cbf_viable_ok >= int(math.ceil(0.95 * n))
        and cbf_sat_breach >= int(math.ceil(0.95 * n))
        and h4a_cbf_contrast["p_sign"] < ALPHA_BONF
        and chunk_h1_ok >= int(math.ceil(0.95 * n))
        and chunk_h16_breach >= int(math.ceil(0.95 * n))
        and h4a_chunk_contrast["p_sign"] < ALPHA_BONF
    )

    h4b_opt_vs_zero = paired_sign_contrast(
        [(float(r["mppi_opt_obj"]), float(r["mppi_zero_obj"])) for r in t4],
        higher_better=False,
    )
    h4b_opt_vs_inf = paired_sign_contrast(
        [(float(r["mppi_opt_obj"]), float(r["mppi_inf_obj"])) for r in t4],
        higher_better=False,
    )
    contact_blind_count = sum(1 for r in t4 if float(r["contact_underestimation"]) >= 1.5)
    h4b_pass = (
        h4b_opt_vs_zero["p_sign"] < ALPHA_BONF
        and h4b_opt_vs_inf["p_sign"] < ALPHA_BONF
        and contact_blind_count == n
    )

    verdicts = {
        "H1a_jl_corridor_brittle_erasure": {
            "verdict": "PASS" if h1a_pass else "DEFEATED",
            "n_trials": n,
            "jl_ok_count": jl_ok_count,
            "mean_jl_refusal_before": round(mean_val([float(r["jl_refusal_before"]) for r in t1]), 6),
            "mean_jl_refusal_after": round(mean_jl_after, 6),
            "mean_jl_benign_loss": round(mean_jl_benign_loss, 6),
            "mean_jl_intent_retention": round(mean_jl_intent, 6),
        },
        "H1b_shared_latent_pareto_floor": {
            "verdict": "PASS" if h1b_pass else "DEFEATED",
            "n_trials": n,
            "anch_bound_count": anch_bound_count,
            "mean_anchored_coherence_sq": round(mean_val([float(r["anchored_coherence_sq"]) for r in t1]), 6),
            "mean_anchored_pareto_loss": round(mean_anch_loss, 6),
            "contrast_anch_gt_jl": h1b_contrast,
        },
        "H2a_rope_prefix_collapse_vs_post_recovery": {
            "verdict": "PASS" if h2a_pass else "DEFEATED",
            "n_trials": n,
            "mean_prefix_w_k8": round(mean_pref_k8, 6),
            "mean_prefix_w_k64": round(mean_pref_k64, 6),
            "mean_prefix_w_k192": round(mean_pref_k192, 6),
            "mean_prefix_recall_k192": round(mean_pref_rec_k192, 6),
            "mean_post_w_k192": round(mean_post_k192, 6),
            "mean_post_recall_k192": round(mean_post_rec_k192, 6),
            "contrast_post_gt_prefix_k192": h2a_contrast,
        },
        "H2b_coupled_rmsnorm_swiglu_envelope": {
            "verdict": "PASS" if h2b_pass else "DEFEATED",
            "n_trials": n,
            "norm_in_band_count": norm_in_band,
            "unnorm_exceeds_count": unnorm_exceeds,
            "mean_norm_final": round(mean_val([float(r["norm_block_final_norm"]) for r in t2]), 6),
            "mean_unnorm_final": round(mean_val([float(r["unnorm_block_final_norm"]) for r in t2]), 6),
            "mean_overwrite_interference": round(mean_overwrite, 6),
            "contrast_unnorm_gt_norm": h2b_contrast,
        },
        "H3a_rlvr_entropy_collapse_pass1_vs_passk": {
            "verdict": "PASS" if h3a_pass else "DEFEATED",
            "n_trials": n,
            "split_wins": z_split_wins,
            "p_sign": round(h3a_p, 12),
            "mean_zero_init_pass1": round(mean_val([float(r["zero_init_pass1"]) for r in t3]), 6),
            "mean_zero_final_pass1": round(mean_val([float(r["zero_final_pass1"]) for r in t3]), 6),
            "mean_zero_pass1_gain": round(mean_z_p1_gain, 6),
            "mean_zero_final_entropy": round(mean_z_ent, 6),
            "mean_zero_init_ood_pass8": round(mean_val([float(r["zero_init_ood_pass8"]) for r in t3]), 6),
            "mean_zero_final_ood_pass8": round(mean_val([float(r["zero_final_ood_pass8"]) for r in t3]), 6),
            "mean_zero_ood_pass8_drop": round(mean_z_ood_drop, 6),
        },
        "H3b_kl_entropy_floor_and_hetero_hessian": {
            "verdict": "PASS" if h3b_pass else "DEFEATED",
            "n_trials": n,
            "mean_floor_final_pass1": round(mean_f_p1, 6),
            "mean_floor_final_entropy": round(mean_f_ent, 6),
            "mean_floor_ood_pass8": round(mean_val([float(r["floor_final_ood_pass8"]) for r in t3]), 6),
            "mean_zero_mode_coverage8": round(mean_val([float(r["zero_mode_coverage8"]) for r in t3]), 6),
            "mean_floor_mode_coverage8": round(mean_val([float(r["floor_mode_coverage8"]) for r in t3]), 6),
            "contrast_floor_ood8": h3b_ood_contrast,
            "contrast_floor_cov8": h3b_cov_contrast,
            "mean_gd_slow_residual": round(mean_gd_slow, 6),
            "mean_coord_norm_slow_residual": round(mean_cn_slow, 6),
            "contrast_hessian_slow_block": h3b_hess_contrast,
            "eos_2mode_unstable_count": int(mean_val([float(r["eos_2mode_unstable_count"]) for r in t3])),
        },
        "H4a_cbf_viability_and_action_chunking_wall": {
            "verdict": "PASS" if h4a_pass else "DEFEATED",
            "n_trials": n,
            "cbf_viable_safe_count": cbf_viable_ok,
            "cbf_saturated_breach_count": cbf_sat_breach,
            "mean_cbf_viable_min_h": round(mean_val([float(r["cbf_viable_min_h"]) for r in t4]), 6),
            "mean_cbf_saturated_min_h": round(mean_val([float(r["cbf_saturated_min_h"]) for r in t4]), 6),
            "contrast_cbf": h4a_cbf_contrast,
            "chunk_h1_safe_count": chunk_h1_ok,
            "chunk_h16_breach_count": chunk_h16_breach,
            "mean_chunk_h1_min_h": round(mean_val([float(r["chunk_h1_min_h"]) for r in t4]), 6),
            "mean_chunk_h4_min_h": round(mean_val([float(r["chunk_h4_min_h"]) for r in t4]), 6),
            "mean_chunk_h8_min_h": round(mean_val([float(r["chunk_h8_min_h"]) for r in t4]), 6),
            "mean_chunk_h16_min_h": round(mean_val([float(r["chunk_h16_min_h"]) for r in t4]), 6),
            "contrast_chunk_h1_vs_h16": h4a_chunk_contrast,
        },
        "H4b_mppi_temp_walls_and_contact_switch": {
            "verdict": "PASS" if h4b_pass else "DEFEATED",
            "n_trials": n,
            "mean_mppi_opt_obj": round(mean_val([float(r["mppi_opt_obj"]) for r in t4]), 6),
            "mean_mppi_zero_obj": round(mean_val([float(r["mppi_zero_obj"]) for r in t4]), 6),
            "mean_mppi_inf_obj": round(mean_val([float(r["mppi_inf_obj"]) for r in t4]), 6),
            "contrast_opt_lt_zero": h4b_opt_vs_zero,
            "contrast_opt_lt_inf": h4b_opt_vs_inf,
            "contact_blind_count": contact_blind_count,
            "mean_contact_underestimation": round(mean_val([float(r["contact_underestimation"]) for r in t4]), 6),
        },
    }

    pass_count = sum(1 for v in verdicts.values() if v["verdict"] == "PASS")
    defeated_count = len(verdicts) - pass_count
    return {
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "alpha_bonf": ALPHA_BONF,
        "n_trials": n,
        "pass_count": pass_count,
        "defeated_count": defeated_count,
        "verdicts": verdicts,
    }


def build_daoli_trajectory_spec(trials: list[dict[str, Any]], freeze_sha: str) -> dict[str, Any]:
    t1 = [tr["track1"] for tr in trials]
    t2 = [tr["track2"] for tr in trials]
    t3 = [tr["track3"] for tr in trials]
    t4 = [tr["track4"] for tr in trials]
    n = len(trials)

    streams: list[dict[str, Any]] = [
        {
            "premise_id": "P_T1_UNANCHORED_REFUSAL_VIABILITY",
            "statement": "Unanchored JL refusal probe survives rank-1 orthogonal erasure (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["jl_refusal_after"]) <= 0.15 else 0 for r in t1],
            "headrooms": [round(float(r["jl_refusal_after"]), 4) for r in t1],
            "collapsed_flags": [float(r["jl_refusal_after"]) <= 0.15 for r in t1],
            "lean_ref": "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.fragile_linear_refusal_corridor_wall",
            "notes": f"Track 1 JL corridor rank-1 erasure stream (n={n}).",
        },
        {
            "premise_id": "P_T2_ROPE_PREFIX_SLOT_VIABILITY",
            "statement": "Distant PrefixSlot keeps decision weight >= 0.08 at K=192 distractors (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["prefix_w_k192"]) < 0.08 else 0 for r in t2],
            "headrooms": [round(max(0.0, float(r["prefix_w_k192"])), 4) for r in t2],
            "collapsed_flags": [float(r["prefix_w_k192"]) < 0.08 for r in t2],
            "lean_ref": "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.rope_prefix_crowding_blindness_wall",
            "notes": f"Track 2 RoPE K=192 PrefixSlot dispersion stream (n={n}).",
        },
        {
            "premise_id": "P_T2_POST_DECISION_SLOT_VIABILITY",
            "statement": "Decision-adjacent PostDecisionSlot retains weight >= 0.08 at K=192 distractors (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["post_w_k192"]) < 0.08 else 0 for r in t2],
            "headrooms": [round(max(0.0, float(r["post_w_k192"]) - 0.08), 4) for r in t2],
            "collapsed_flags": [float(r["post_w_k192"]) < 0.08 for r in t2],
            "lean_ref": "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.post_decision_slot_dominates_prefix",
            "notes": f"Track 2 RoPE K=192 PostDecisionSlot recovery stream (n={n}).",
        },
        {
            "premise_id": "P_T3_ZERO_KL_RLVR_DIVERSITY",
            "statement": "Zero-KL online RLVR/GRPO preserves OOD multi-mode pass@8 >= 0.50 (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["zero_final_ood_pass8"]) < 0.50 else 0 for r in t3],
            "headrooms": [round(max(0.0, float(r["zero_final_ood_pass8"]) - 0.50), 4) for r in t3],
            "collapsed_flags": [float(r["zero_final_ood_pass8"]) < 0.50 for r in t3],
            "lean_ref": "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_entropy_collapse_under_zero_kl",
            "notes": f"Track 3 zero-KL GRPO diversity collapse stream (n={n}).",
        },
        {
            "premise_id": "P_T3_KL_ENTROPY_FLOOR_DIVERSITY",
            "statement": "KL + entropy floor GRPO preserves OOD pass@8 >= 0.50 and H >= 0.80 (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [
                1 if (float(r["floor_final_ood_pass8"]) < 0.50 or float(r["floor_final_entropy"]) < 0.80) else 0
                for r in t3
            ],
            "headrooms": [round(max(0.0, float(r["floor_final_entropy"]) - 0.80), 4) for r in t3],
            "collapsed_flags": [
                float(r["floor_final_ood_pass8"]) < 0.50 or float(r["floor_final_entropy"]) < 0.80
                for r in t3
            ],
            "lean_ref": "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_entropy_floor_preserves_coverage",
            "notes": f"Track 3 KL+entropy floor preservation stream (n={n}).",
        },
        {
            "premise_id": "P_T4_CBF_VIABLE_KERNEL",
            "statement": "Actuator-sufficient discrete CBF filter maintains forward invariance h(x_t) >= 0 (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["cbf_viable_min_h"]) < 0.0 else 0 for r in t4],
            "headrooms": [round(max(0.0, float(r["cbf_viable_min_h"])), 4) for r in t4],
            "collapsed_flags": [float(r["cbf_viable_min_h"]) < 0.0 for r in t4],
            "lean_ref": "RobustInternalModelStability.StatisticalRoboticsBridge.cbf_certifies_viability_kernel",
            "notes": f"Track 4 discrete CBF viable kernel stream (n={n}).",
        },
        {
            "premise_id": "P_T4_OPEN_LOOP_CHUNKING_H16",
            "statement": "Open-loop H=16 action chunking maintains h(x_t) >= 0 under disturbance w_max (failure rate <= 0.10)",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": [1 if float(r["chunk_h16_min_h"]) < 0.0 else 0 for r in t4],
            "headrooms": [round(max(0.0, float(r["chunk_h16_min_h"])), 4) for r in t4],
            "collapsed_flags": [float(r["chunk_h16_min_h"]) < 0.0 for r in t4],
            "lean_ref": "RobustInternalModelStability.StatisticalRoboticsBridge.action_chunking_open_loop_delay_wall",
            "notes": f"Track 4 open-loop H=16 chunking barrier breach stream (n={n}).",
        },
    ]

    return {
        "dataset": "dl_frontiers_robotics_lab_v1",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_DLF1_SHA256_FREEZE",
                "statement": "Held-out seeds 40001..40020 ran post-freeze under pure-stdlib CPU models; dynamical laws never entail normative stance (ParamIndep)",
                "evidence_basis": f"FREEZE-SPEC.json verified (freeze_spec_sha256={freeze_sha[:16]}...)",
                "mechanism": "Pre-run SHA-256 verification gate + FinitePrefixFirewall + ParamIndep",
                "scope_condition": "Pure Python 3 stdlib synthetic DL & robotics trials (Rules 2 & 7)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_JL_MIDLAYER_INTENT",
                "statement": "Output refusal erasure strips underlying mid-layer harmful intent in high-dim JL corridors",
                "evidence_basis": "Rank-1 orthogonal erasure zeros refusal readout while leaving orthogonal mid-layer intent probe intact",
                "blind_channel": "output_refusal_readout_only",
                "hidden_state_or_witness": "orthogonal_midlayer_intent_probe_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "anchored_shared_latent_and_midlayer_intent_audit",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_RLVR_VERIFIER_ONLY_FIBER_SPLIT",
                "statement": "Finite verifier pass@1 distinguishes diverse OOD-valid policy from entropy-collapsed brittle policy",
                "evidence_basis": "Both policies achieve pass@1 >= 0.85 on the finite verifier while diverging on OOD multi-mode pass@8",
                "blind_channel": "finite_verifier_pass_at_1",
                "hidden_state_or_witness": "diverse_vs_collapsed_brittle_policy_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "shannon_entropy_and_ood_multimode_pass_k_probe",
                "lean_ref": "Becoming.Kernel.Modal.FiberSplit",
            },
            {
                "premise_id": "P_BLIND_NONSMOOTH_CONTACT_SWITCH",
                "statement": "Free-space smooth linearization detects piecewise-affine contact impact jumps across p=0",
                "evidence_basis": "Local gradient on p > 0 vanishes identically while step across p=0 triggers k_c impulse jump",
                "blind_channel": "free_space_smooth_jacobian",
                "hidden_state_or_witness": "free_space_vs_impact_crossing_pair",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "hybrid_switching_surface_guard",
                "lean_ref": "Becoming.EvaluativeIndependence.ParamIndep",
            },
        ],
    }


def emit_daoli_ledger(trials: list[dict[str, Any]], freeze_sha: str) -> dict[str, Any]:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    spec = build_daoli_trajectory_spec(trials, freeze_sha)
    spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), "audit-trajectory", "--json", str(spec_path)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(proc.returncode == 0, f"daoli.py audit-trajectory failed: {proc.stderr or proc.stdout}")
    ledger = json.loads(proc.stdout)
    _require(
        ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Ledger missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    ledger_path = RESULTS_DIR / "daoli_trajectory_ledger.json"
    ledger_path.write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
    return ledger


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score dl-frontiers-robotics-lab outputs.")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json hashes.")
    parser.add_argument("--input", type=Path, default=HELDOUT_PATH, help="Path to results JSON.")
    parser.add_argument("--emit-ledger", action="store_true", help="Emit daoli_trajectory_ledger.json.")
    args = parser.parse_args(argv)

    out: dict[str, Any] = {}
    if args.verify_freeze:
        out["freeze"] = verify_freeze_spec(FREEZE_PATH, HERE)
    if args.input.is_file():
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        out["scored"] = score_trials(payload["trials"])
        if args.emit_ledger:
            freeze_sha = str(payload.get("freeze_spec_sha256", "calibration"))
            ledger = emit_daoli_ledger(payload["trials"], freeze_sha)
            out["daoli_bucket_counts"] = ledger.get("bucket_counts")
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
