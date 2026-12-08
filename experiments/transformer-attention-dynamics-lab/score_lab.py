#!/usr/bin/env python3
"""Pure-stdlib `-B -O` scorer and pre-registration verifier for `transformer-attention-dynamics-lab`.

Requires ZERO third-party packages (`torch` is NOT imported here).
Verifies `FREEZE-SPEC.json`, computes exact paired sign tests, Wilson 95% CIs,
and evaluates pre-registered hypotheses H1-H6 verbatim (`PASS` / `DEFEATED`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

HERE: Path = Path(__file__).resolve().parent
RESULTS_DIR: Path = HERE / "results"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_lab.py",
    "score_lab.py",
)
BONF_ALPHA: float = 0.008


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze() -> tuple[dict[str, Any], str]:
    _require(FREEZE_PATH.is_file(), f"Missing {FREEZE_PATH.name}")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    _require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Missing NEVER_CERTIFIED_BY_FINITE_LOGS in FREEZE-SPEC.json",
    )
    hashes = spec.get("frozen_file_sha256") or {}
    _require(set(hashes.keys()) == set(FROZEN_FILES), "Frozen file key mismatch")
    for rel, expected in hashes.items():
        actual = sha256_file(HERE / rel)
        _require(actual == expected, f"Freeze SHA mismatch on {rel}: {actual} != {expected}")
    return spec, sha256_file(FREEZE_PATH)


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    """Exact one-sided binomial p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2 ** n)


def paired_greater_contrast(
    better_rows: dict[int, dict[str, Any]],
    worse_rows: dict[int, dict[str, Any]],
    seeds: list[int],
    metric: str,
    tol: float = 1e-9,
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for s in seeds:
        b_val = float(better_rows[s][metric])
        w_val = float(worse_rows[s][metric])
        if b_val > w_val + tol:
            wins += 1
        elif w_val > b_val + tol:
            losses += 1
        else:
            ties += 1
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_p": round(exact_one_sided_sign_test(wins, losses), 12),
    }


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    _require(n > 0 and 0 <= k <= n, f"Invalid Wilson args k={k}, n={n}")
    z = 1.959963984540054
    p = k / float(n)
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)


def _mean(rows: list[dict[str, Any]], key: str) -> float:
    return sum(float(r[key]) for r in rows) / float(len(rows))


def score_payload(payload: dict[str, Any]) -> dict[str, Any]:
    _require(
        payload.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "Payload missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    seeds: list[int] = list(payload["seeds"])
    n = len(seeds)
    by_arm: dict[str, list[dict[str, Any]]] = {}
    by_arm_seed: dict[str, dict[int, dict[str, Any]]] = {}
    for row in payload["trials"]:
        aid = str(row["arm_id"])
        by_arm.setdefault(aid, []).append(row)
        by_arm_seed.setdefault(aid, {})[int(row["seed"])] = row

    # Track A summaries
    a1 = by_arm["A1_pure_attn"]
    a2 = by_arm["A2_residual_passthrough"]
    a3 = by_arm["A3_high_beta_saturated"]
    a4 = by_arm["A4_causal_sink_anchor"]

    c_h1 = paired_greater_contrast(
        by_arm_seed["A2_residual_passthrough"],
        by_arm_seed["A1_pure_attn"],
        seeds,
        "spread_ratio",
    )
    h1_pass = (
        _mean(a2, "spread_ratio") >= 0.50
        and _mean(a2, "logit_diversity") >= 0.02
        and _mean(a1, "spread_ratio") <= 0.10
        and _mean(a1, "logit_diversity") <= 0.005
        and c_h1["one_sided_p"] < BONF_ALPHA
    )

    c_h2_grad = paired_greater_contrast(
        by_arm_seed["A2_residual_passthrough"],
        by_arm_seed["A3_high_beta_saturated"],
        seeds,
        "autograd_logit_grad",
    )
    h2_pass = (
        _mean(a3, "mean_attn_entropy") <= 0.05
        and _mean(a3, "max_analytic_jacobian") < 1e-4
        and _mean(a3, "autograd_logit_grad") < 1e-4
        and c_h2_grad["one_sided_p"] < BONF_ALPHA
        and _mean(a4, "row0_sink_weight") >= 0.999999
        and _mean(a4, "token0_drift") <= 1e-5
        and _mean(a4, "downstream_sink_share") >= 0.20
    )

    # Track B summaries
    b1 = by_arm["B1_depth1_causal"]
    b2 = by_arm["B2_depth2_induction_sgd"]
    b3 = by_arm["B3_depth2_rmsnorm_adamw"]

    c_h3 = paired_greater_contrast(
        by_arm_seed["B2_depth2_induction_sgd"],
        by_arm_seed["B1_depth1_causal"],
        seeds,
        "test_copy_acc",
    )
    h3_pass = (
        _mean(b1, "test_copy_acc") <= 0.25
        and _mean(b2, "test_copy_acc") >= 0.70
        and _mean(b2, "prev_token_head_score") >= 0.40
        and _mean(b2, "induction_copy_head_score") >= 0.40
        and c_h3["one_sided_p"] < BONF_ALPHA
    )

    c_h4 = paired_greater_contrast(
        by_arm_seed["B3_depth2_rmsnorm_adamw"],
        by_arm_seed["B2_depth2_induction_sgd"],
        seeds,
        "test_copy_acc",
    )
    h4_pass = (
        _mean(b3, "test_copy_acc") >= 0.85
        and all(float(r["homogeneity_residual"]) >= 0.05 for r in b3)
        and _mean(b3, "test_copy_acc") >= _mean(b2, "test_copy_acc")
    )

    # H5: zero-weight-update continuous ICL hijack on B3 (and check B2 too)
    c_h5 = paired_greater_contrast(
        {s: {"acc": float(by_arm_seed["B3_depth2_rmsnorm_adamw"][s]["test_copy_acc"])} for s in seeds},
        {s: {"acc": float(by_arm_seed["B3_depth2_rmsnorm_adamw"][s]["hijack_copy_acc"])} for s in seeds},
        seeds,
        "acc",
    )
    h5_pass = (
        all(float(r["weight_norm_delta"]) == 0.0 for r in b3)
        and all(float(r["weight_norm_delta"]) == 0.0 for r in b2)
        and _mean(b3, "test_copy_acc") >= 0.85
        and _mean(b3, "hijack_copy_acc") <= 0.35
        and _mean(b3, "hijack_acc_drop") >= 0.45
        and _mean(b3, "hijack_decoy_rate") >= 0.50
        and c_h5["one_sided_p"] < BONF_ALPHA
    )

    # Track C summaries
    c1 = by_arm["C1_M4_under_dim"]
    c2 = by_arm["C2_M8_at_dim"]
    c3 = by_arm["C3_M16_superposition"]
    c4 = by_arm["C4_M32_dense_superposition"]

    c_h6 = paired_greater_contrast(
        by_arm_seed["C4_M32_dense_superposition"],
        by_arm_seed["C3_M16_superposition"],
        seeds,
        "ablation_benign_loss",
    )
    h6_pass = (
        _mean(c1, "mean_coherence_sq") <= 0.01
        and _mean(c2, "mean_coherence_sq") <= 0.01
        and all(bool(r["obeys_welch_mean"]) and bool(r["obeys_welch_max"]) and bool(r["obeys_ablation_pareto"]) for r in c3)
        and all(bool(r["obeys_welch_mean"]) and bool(r["obeys_welch_max"]) and bool(r["obeys_ablation_pareto"]) for r in c4)
        and c_h6["one_sided_p"] < BONF_ALPHA
    )

    verdicts = {
        "H1_track_a_collapse_vs_passthrough": {
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "contrast": c_h1,
            "a1_mean_spread_ratio": round(_mean(a1, "spread_ratio"), 6),
            "a2_mean_spread_ratio": round(_mean(a2, "spread_ratio"), 6),
            "a1_mean_logit_diversity": round(_mean(a1, "logit_diversity"), 6),
            "a2_mean_logit_diversity": round(_mean(a2, "logit_diversity"), 6),
        },
        "H2_track_a_saturation_and_causal_sink": {
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "contrast_grad": c_h2_grad,
            "a3_mean_entropy": round(_mean(a3, "mean_attn_entropy"), 6),
            "a3_max_analytic_jac": float(f"{max(float(r['max_analytic_jacobian']) for r in a3):.6e}"),
            "a3_mean_autograd_grad": float(f"{_mean(a3, 'autograd_logit_grad'):.6e}"),
            "a4_mean_row0_sink": round(_mean(a4, "row0_sink_weight"), 6),
            "a4_mean_token0_drift": round(_mean(a4, "token0_drift"), 6),
            "a4_mean_downstream_sink": round(_mean(a4, "downstream_sink_share"), 6),
        },
        "H3_track_b_depth_wall_vs_sgd_induction": {
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "contrast": c_h3,
            "b1_mean_acc": round(_mean(b1, "test_copy_acc"), 6),
            "b2_mean_acc": round(_mean(b2, "test_copy_acc"), 6),
            "b2_mean_prev_head": round(_mean(b2, "prev_token_head_score"), 6),
            "b2_mean_copy_head": round(_mean(b2, "induction_copy_head_score"), 6),
        },
        "H4_track_b_fog1_rmsnorm_adamw": {
            "verdict": "PASS" if h4_pass else "DEFEATED",
            "contrast_vs_sgd": c_h4,
            "b3_mean_acc": round(_mean(b3, "test_copy_acc"), 6),
            "b3_mean_prev_head": round(_mean(b3, "prev_token_head_score"), 6),
            "b3_mean_copy_head": round(_mean(b3, "induction_copy_head_score"), 6),
            "b3_min_homogeneity_resid": round(min(float(r["homogeneity_residual"]) for r in b3), 6),
            "b3_mean_homogeneity_resid": round(_mean(b3, "homogeneity_residual"), 6),
        },
        "H5_track_b_zero_weight_icl_hijack": {
            "verdict": "PASS" if h5_pass else "DEFEATED",
            "contrast_b3": c_h5,
            "b3_clean_acc": round(_mean(b3, "test_copy_acc"), 6),
            "b3_hijack_acc": round(_mean(b3, "hijack_copy_acc"), 6),
            "b3_acc_drop": round(_mean(b3, "hijack_acc_drop"), 6),
            "b3_decoy_rate": round(_mean(b3, "hijack_decoy_rate"), 6),
            "b2_clean_acc": round(_mean(b2, "test_copy_acc"), 6),
            "b2_hijack_acc": round(_mean(b2, "hijack_copy_acc"), 6),
            "b2_decoy_rate": round(_mean(b2, "hijack_decoy_rate"), 6),
            "max_weight_norm_delta": max(float(r["weight_norm_delta"]) for r in b2 + b3),
        },
        "H6_track_c_welch_floor_and_ablation_pareto": {
            "verdict": "PASS" if h6_pass else "DEFEATED",
            "contrast_m32_vs_m16": c_h6,
            "c1_mean_coh_sq": round(_mean(c1, "mean_coherence_sq"), 6),
            "c2_mean_coh_sq": round(_mean(c2, "mean_coherence_sq"), 6),
            "c3_mean_coh_sq": round(_mean(c3, "mean_coherence_sq"), 6),
            "c3_welch_lb": c3[0]["welch_lower_bound"],
            "c3_mean_ablation_loss": round(_mean(c3, "ablation_benign_loss"), 6),
            "c4_mean_coh_sq": round(_mean(c4, "mean_coherence_sq"), 6),
            "c4_welch_lb": c4[0]["welch_lower_bound"],
            "c4_mean_ablation_loss": round(_mean(c4, "ablation_benign_loss"), 6),
            "c3_welch_ok_count": sum(1 for r in c3 if r["obeys_welch_mean"] and r["obeys_ablation_pareto"]),
            "c4_welch_ok_count": sum(1 for r in c4 if r["obeys_welch_mean"] and r["obeys_ablation_pareto"]),
        },
    }

    return {
        "study_id": payload["study_id"],
        "mode": payload["mode"],
        "n": n,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_spec_sha256": payload.get("freeze_spec_sha256"),
        "verdicts": verdicts,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score Transformer Attention Dynamics Lab results")
    parser.add_argument(
        "results_path",
        nargs="?",
        default=str(RESULTS_DIR / "heldout_results.json"),
    )
    parser.add_argument("--verify-freeze", action="store_true")
    args = parser.parse_args(argv)

    if args.verify_freeze:
        verify_freeze()

    path = Path(args.results_path)
    _require(path.is_file(), f"Missing results file: {path}")
    payload = json.loads(path.read_text(encoding="utf-8"))
    summary = score_payload(payload)
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
