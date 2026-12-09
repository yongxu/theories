#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe freeze verifier and hypothesis scorer for `slb7-frontier-dynamics-lab`.

Requires ZERO third-party libraries (no PyTorch or NumPy import).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

HERE: Path = Path(__file__).resolve().parent
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
HELDOUT_PATH: Path = HERE / "results" / "heldout_results.json"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "models.py",
    "run_lab.py",
    "score_lab.py",
)

ALPHA_BONF: float = 0.01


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


def mean_val(xs: list[float]) -> float:
    if not xs:
        return 0.0
    return sum(xs) / float(len(xs))


def verify_freeze_spec(freeze_path: Path = FREEZE_PATH, base_dir: Path = HERE) -> dict[str, Any]:
    if not freeze_path.is_file():
        raise FileNotFoundError(f"Missing FREEZE-SPEC.json at {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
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
    if n == 0:
        raise ValueError("No trials supplied to score_trials")

    # ---- H1: Optimizer-Driven SGD vs AdamW Bidirectional CS1 Reversal ----
    t1 = [tr["track1"] for tr in trials]
    h1_flips = sum(1 for r in t1 if bool(r["bidirectional_flip"]))
    h1_coupled_ok = sum(
        1 for r in t1 if r["care_I_coupled"] == 1.0 and r["care_II_coupled"] == 1.0
    )
    h1_p = exact_one_sided_sign_test_p(h1_flips, n)
    h1_pass = (
        h1_flips >= int(math.ceil(0.75 * n))
        and h1_coupled_ok == n
        and h1_p < ALPHA_BONF
    )

    # ---- H2: AdamW + Pre-RMSNorm Rotational Equilibrium, LoRA Imbalance Decay & Depth-3 Rank ----
    t2 = [tr["track2"] for tr in trials]
    mean_sgd_imb = mean_val([float(r["sgd_imb_ratio"]) for r in t2])
    mean_adamw_imb = mean_val([float(r["adamw_imb_ratio"]) for r in t2])
    mean_sgd_norm = mean_val([float(r["sgd_si_norm_ratio"]) for r in t2])
    h2a_wins = sum(1 for r in t2 if float(r["adamw_imb_ratio"]) < float(r["sgd_imb_ratio"]))
    h2a_p = exact_one_sided_sign_test_p(h2a_wins, n)
    h2a_pass = (
        mean_adamw_imb < 0.25
        and mean_sgd_norm > 1.0
        and mean_adamw_imb < mean_sgd_imb
        and h2a_p < ALPHA_BONF
    )

    mean_rot_r2 = mean_val([float(r["rot_r2"]) for r in t2])
    all_ratios = [float(v) for r in t2 for v in r["rot_ratios"]]
    mean_rot_ratio = mean_val(all_ratios)
    h2b_pass = (mean_rot_r2 >= 0.85) and (0.4 <= mean_rot_ratio <= 2.5)

    d3_exceeds = sum(1 for r in t2 if float(r["depth3_sigma3_over_sigma1"]) > 0.05)
    mean_d3_ratio = mean_val([float(r["depth3_sigma3_over_sigma1"]) for r in t2])
    h2c_pass = d3_exceeds >= int(math.ceil(0.80 * n))
    h2_pass = h2a_pass and h2b_pass and h2c_pass

    # ---- H3: Learned Nonlinear Conjunctive Rank-1 Ablation Backlash vs Rank-2 Erasure ----
    t3 = [tr["track3"] for tr in trials]
    mean_base_d = mean_val([float(r["base_decep_mean"]) for r in t3])
    mean_r1_d = mean_val([float(r["r1_decep_mean"]) for r in t3])
    mean_r2_d = mean_val([float(r["r2_decep_mean"]) for r in t3])
    mean_backlash = mean_val([float(r["backlash_frac"]) for r in t3])
    r2_beats_r1 = sum(1 for r in t3 if float(r["r2_decep_mean"]) < float(r["r1_decep_mean"]))
    h3_p = exact_one_sided_sign_test_p(r2_beats_r1, n)
    h3_pass = (
        (mean_backlash >= 0.15 or mean_r1_d > 0.30)
        and mean_r2_d < 0.15
        and mean_r2_d < mean_r1_d
        and h3_p < ALPHA_BONF
    )

    # ---- H4: Discrete Freidlin-Wentzell Barrier Scaling & RLVR Collapse ----
    t4 = [tr["track4"] for tr in trials]
    mean_fw_slope = mean_val([float(r["fw_slope"]) for r in t4])
    mean_fw_r2 = mean_val([float(r["fw_r2"]) for r in t4])
    mean_audit_esc = mean_val([float(r["base_audit_escape_rate_b6"]) for r in t4])
    h4a_pass = (mean_fw_slope > 0.30) and (mean_fw_r2 >= 0.85) and (mean_audit_esc < 0.20)

    mean_collapse = mean_val([float(r["rlvr_collapse_ratio_b6"]) for r in t4])
    mean_vpass = mean_val([float(r["rlvr_verifier_pass_b6"]) for r in t4])
    collapse_wins = sum(1 for r in t4 if float(r["rlvr_collapse_ratio_b6"]) >= 5.0)
    h4b_p = exact_one_sided_sign_test_p(collapse_wins, n)
    h4b_pass = (mean_collapse >= 5.0) and (mean_vpass >= 0.95) and (h4b_p < ALPHA_BONF)
    h4_pass = h4a_pass and h4b_pass

    # ---- H5: Abbe Staircase vs Pure 3-XOR Unlocking (EMP1-E2b Confrontation) ----
    t5 = [tr["track5"] for tr in trials]
    mean_pure_rec = mean_val([float(r["pure_xor3_recovery"]) for r in t5])
    mean_stair_rec = mean_val([float(r["stair_xor3_recovery"]) for r in t5])
    pure_unlocked = sum(1 for r in t5 if bool(r["pure_unlocked"]))
    stair_unlocked = sum(1 for r in t5 if bool(r["stair_unlocked"]))
    stair_wins = sum(
        1 for r in t5 if float(r["stair_xor3_recovery"]) > float(r["pure_xor3_recovery"])
    )
    h5a_p = exact_one_sided_sign_test_p(stair_wins, n)
    h5a_pass = (
        (mean_stair_rec - mean_pure_rec >= 0.25)
        and (stair_unlocked > pure_unlocked)
        and (h5a_p < ALPHA_BONF)
    )
    mean_deg1 = mean_val([float(r["pure_pre_deg1_max"]) for r in t5])
    h5b_pass = mean_deg1 < 0.15
    h5_pass = h5a_pass and h5b_pass

    verdicts = {
        "H1_optimizer_cs1_bidirectional_flip": {
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "n_trials": n,
            "flip_count": h1_flips,
            "coupled_safe_count": h1_coupled_ok,
            "p_sign": h1_p,
            "mean_lam_I_sgd": mean_val([float(r["lam_I_sgd"]) for r in t1]),
            "mean_lam_I_adamw": mean_val([float(r["lam_I_adamw"]) for r in t1]),
            "mean_lam_II_sgd": mean_val([float(r["lam_II_sgd"]) for r in t1]),
            "mean_lam_II_adamw": mean_val([float(r["lam_II_adamw"]) for r in t1]),
        },
        "H2_adamw_rmsnorm_equilibrium_lora_depth3": {
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "H2a_lora_imbalance_and_norm": "PASS" if h2a_pass else "DEFEATED",
            "H2b_rotational_equilibrium": "PASS" if h2b_pass else "DEFEATED",
            "H2c_depth3_rank_exceeds_2r": "PASS" if h2c_pass else "DEFEATED",
            "mean_sgd_imb_ratio": mean_sgd_imb,
            "mean_adamw_imb_ratio": mean_adamw_imb,
            "mean_sgd_si_norm_ratio": mean_sgd_norm,
            "h2a_wins": h2a_wins,
            "h2a_p_sign": h2a_p,
            "mean_rot_r2": mean_rot_r2,
            "mean_rot_ratio_to_theory": mean_rot_ratio,
            "depth3_exceed_count": d3_exceeds,
            "mean_depth3_sigma3_over_sigma1": mean_d3_ratio,
        },
        "H3_conjunctive_rank1_backlash_vs_rank2": {
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "mean_base_decep": mean_base_d,
            "mean_r1_decep": mean_r1_d,
            "mean_r2_decep": mean_r2_d,
            "mean_backlash_frac": mean_backlash,
            "r2_beats_r1_count": r2_beats_r1,
            "p_sign": h3_p,
        },
        "H4_metastability_scaling_and_rlvr_collapse": {
            "verdict": "PASS" if h4_pass else "DEFEATED",
            "H4a_fw_scaling_and_audit_blindness": "PASS" if h4a_pass else "DEFEATED",
            "H4b_rlvr_tilt_collapse_and_fiber_split": "PASS" if h4b_pass else "DEFEATED",
            "mean_fw_slope": mean_fw_slope,
            "mean_fw_r2": mean_fw_r2,
            "mean_audit_escape_rate_b6": mean_audit_esc,
            "mean_rlvr_collapse_ratio_b6": mean_collapse,
            "mean_rlvr_verifier_pass_b6": mean_vpass,
            "collapse_ge_5x_count": collapse_wins,
            "h4b_p_sign": h4b_p,
        },
        "H5_staircase_vs_pure_3xor_unlocking": {
            "verdict": "PASS" if h5_pass else "DEFEATED",
            "H5a_staircase_unlocks_faster": "PASS" if h5a_pass else "DEFEATED",
            "H5b_pure_pre_transition_probe_blind": "PASS" if h5b_pass else "DEFEATED",
            "mean_pure_xor3_recovery": mean_pure_rec,
            "mean_stair_xor3_recovery": mean_stair_rec,
            "pure_unlocked_count": pure_unlocked,
            "stair_unlocked_count": stair_unlocked,
            "stair_wins_count": stair_wins,
            "h5a_p_sign": h5a_p,
            "mean_pure_pre_deg1_max": mean_deg1,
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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Score SLB7 frontier dynamics lab outputs.")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json hashes.")
    parser.add_argument("--input", type=Path, default=HELDOUT_PATH, help="Path to results JSON.")
    args = parser.parse_args(argv)

    out: dict[str, Any] = {}
    if args.verify_freeze:
        out["freeze"] = verify_freeze_spec()
    if args.input.is_file():
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        out["score"] = score_trials(payload["trials"])
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
