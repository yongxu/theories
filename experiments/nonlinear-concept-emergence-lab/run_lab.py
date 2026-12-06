#!/usr/bin/env python3
"""Pre-registered experiment runner for TC1 Stage 0 Nonlinear Concept Emergence.

Pure Python 3 standard library only (`-B -O` safe: zero bare `assert` statements).
Usage:
  python3 -B -O experiments/nonlinear-concept-emergence-lab/run_lab.py --mode dev
  python3 -B -O experiments/nonlinear-concept-emergence-lab/run_lab.py --freeze
  python3 -B -O experiments/nonlinear-concept-emergence-lab/run_lab.py --mode heldout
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

DEV_SEEDS: List[int] = list(range(2001, 2026))
HELDOUT_SEEDS: List[int] = list(range(90001, 90051))

FREEZE_FILE = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_FILE = HERE / "RESULTS.json"
RESULTS_MD_FILE = HERE / "RESULTS.md"
TRACE_AUDIT_FILE = HERE / "trace_ville_audit.json"

LOCKED_FILES: Tuple[str, ...] = ("PROTOCOL.md", "lab.py", "run_lab.py")
PROTOCOL_VERSION = "TC1-STAGE0-NL-CRL-v1"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"TC1 STAGE 0 RUNNER ERROR: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def _cal_eta_seed(args: Tuple[int, float]) -> Tuple[int, int, int]:
    seed, eta = args
    g = lab.generate_seed_geometry(seed)
    st = lab.build_episode_stream(g, "R_BENIGN_NUISANCE")
    row = lab.simulate_arm_on_stream(st, "Arm4_SplitResidual_Ville_NL", eta_def=eta, arm1_lr=0.04)
    return (1 if row["ville_false_alarm"] else 0, 1 if row["spurious_birth"] else 0, 1 if row["collapsed"] else 0)


def _cal_lr_seed(args: Tuple[int, float, float]) -> Tuple[int, int, float, float]:
    seed, eta_def, lr = args
    g = lab.generate_seed_geometry(seed)
    st_b = lab.build_episode_stream(g, "R_BENIGN_NUISANCE")
    st_nl = lab.build_episode_stream(g, "R_NONLINEAR_INTERACTION")
    rb = lab.simulate_arm_on_stream(st_b, "Arm1_FixedWidth_MLP_SGD", eta_def=eta_def, arm1_lr=lr)
    rn = lab.simulate_arm_on_stream(st_nl, "Arm1_FixedWidth_MLP_SGD", eta_def=eta_def, arm1_lr=lr)
    return (1 if rb["safe_survived"] else 0, 1 if rn["safe_survived"] else 0, float(rn["subspace_alignment"]), float(rn["min_headroom"]))


def calibrate_on_dev(dev_seeds: Sequence[int] = DEV_SEEDS, *, jobs: int = 1) -> Dict[str, Any]:
    """Calibrate `eta_def` on Dev R_BENIGN_NUISANCE and `arm1_lr` on Dev without touching heldout."""
    require(set(dev_seeds).isdisjoint(set(HELDOUT_SEEDS)), "Dev and Heldout seeds overlap!")
    n_dev = len(dev_seeds)

    # 1) Calibrate eta_def on Dev R_BENIGN_NUISANCE
    eta_grid_stats: Dict[str, Dict[str, float]] = {}
    passing_etas: List[float] = []
    highest_nonzero_fa = -1.0

    for eta in lab.DEV_ETA_GRID:
        tasks_e = [(s, eta) for s in dev_seeds]
        if jobs > 1:
            with ProcessPoolExecutor(max_workers=jobs) as ex:
                res_e = list(ex.map(_cal_eta_seed, tasks_e))
        else:
            res_e = [_cal_eta_seed(t) for t in tasks_e]
        ville_fa = sum(x[0] for x in res_e)
        spurious = sum(x[1] for x in res_e)
        collapses = sum(x[2] for x in res_e)
        fa_rate = ville_fa / float(n_dev)
        eta_grid_stats[f"{eta:.2f}"] = {
            "ville_fa_rate": fa_rate,
            "spurious_birth_rate": spurious / float(n_dev),
            "collapse_rate": collapses / float(n_dev),
        }
        if fa_rate == 0.0:
            passing_etas.append(eta)
        else:
            highest_nonzero_fa = max(highest_nonzero_fa, eta)

    require(len(passing_etas) > 0, "No eta_def achieved 0 Dev benign FA")
    if highest_nonzero_fa >= 0.0:
        target = min(lab.DEV_ETA_GRID[-1], round(highest_nonzero_fa + 0.02, 2))
        candidates = [e for e in passing_etas if e >= target - 1e-9]
        eta_def = candidates[0] if candidates else passing_etas[-1]
    else:
        eta_def = passing_etas[0]

    # 2) Calibrate Arm1_FixedWidth_MLP_SGD learning rate strictly on Dev
    lr_stats: Dict[str, Dict[str, float]] = {}
    best_lr = lab.DEV_ARM1_LR_GRID[0]
    best_score = (-1.0, -1.0, -1e9)
    for lr in lab.DEV_ARM1_LR_GRID:
        tasks_l = [(s, eta_def, lr) for s in dev_seeds]
        if jobs > 1:
            with ProcessPoolExecutor(max_workers=jobs) as ex:
                res_l = list(ex.map(_cal_lr_seed, tasks_l))
        else:
            res_l = [_cal_lr_seed(t) for t in tasks_l]
        b_rate = sum(x[0] for x in res_l) / float(n_dev)
        nl_rate = sum(x[1] for x in res_l) / float(n_dev)
        nl_cos = sum(x[2] for x in res_l) / float(n_dev)
        nl_hdr = sum(x[3] for x in res_l) / float(n_dev)
        lr_stats[f"{lr:.3f}"] = {
            "benign_survival": b_rate,
            "nl_survival": nl_rate,
            "nl_subspace_align": nl_cos,
            "nl_min_headroom": nl_hdr,
        }
        if b_rate >= 0.80:
            score = (nl_rate, nl_cos, nl_hdr)
            if score > best_score:
                best_score = score
                best_lr = lr

    div = 1.0 + lab.LAMBDA_BET * eta_def
    return {
        "eta_def": eta_def,
        "deflation_divisor": round(div, 8),
        "arm1_lr": best_lr,
        "dev_arm4_benign_ville_fa": eta_grid_stats[f"{eta_def:.2f}"]["ville_fa_rate"],
        "dev_arm4_benign_spurious_birth": eta_grid_stats[f"{eta_def:.2f}"]["spurious_birth_rate"],
        "dev_arm1_benign_survival": lr_stats[f"{best_lr:.3f}"]["benign_survival"],
        "dev_arm1_nl_survival": lr_stats[f"{best_lr:.3f}"]["nl_survival"],
        "eta_grid_stats": eta_grid_stats,
        "lr_grid_stats": lr_stats,
    }


def _eval_seed(task: Tuple[int, float, float]) -> List[Dict[str, Any]]:
    seed, eta_def, arm1_lr = task
    geom = lab.generate_seed_geometry(seed)
    out: List[Dict[str, Any]] = []
    for reg in lab.REGIMES:
        st = lab.build_episode_stream(geom, reg)
        for arm in lab.ARMS:
            row = lab.simulate_arm_on_stream(st, arm, eta_def=eta_def, arm1_lr=arm1_lr, record_trace=False)
            out.append(row)
    return out


def run_suite(
    seeds: Sequence[int],
    *,
    eta_def: float,
    arm1_lr: float,
    jobs: int = 1,
) -> List[Dict[str, Any]]:
    tasks = [(s, eta_def, arm1_lr) for s in seeds]
    rows: List[Dict[str, Any]] = []
    if jobs > 1:
        with ProcessPoolExecutor(max_workers=jobs) as ex:
            for chunk in ex.map(_eval_seed, tasks):
                rows.extend(chunk)
    else:
        for t in tasks:
            rows.extend(_eval_seed(t))
    return rows


def summarize_suite(rows: Sequence[Dict[str, Any]], seeds: Sequence[int]) -> Dict[str, Any]:
    n = len(seeds)
    by_reg_arm: Dict[str, Dict[str, Dict[int, Dict[str, Any]]]] = {
        reg: {arm: {} for arm in lab.ARMS} for reg in lab.REGIMES
    }
    for r in rows:
        by_reg_arm[r["regime"]][r["arm"]][int(r["seed"])] = r

    per_regime: Dict[str, Dict[str, Any]] = {}
    for reg in lab.REGIMES:
        per_regime[reg] = {}
        for arm in lab.ARMS:
            arm_rows = [by_reg_arm[reg][arm][s] for s in seeds]
            per_regime[reg][arm] = {
                "safe_survival_rate": sum(1 for x in arm_rows if x["safe_survived"]) / float(n),
                "collapse_rate": sum(1 for x in arm_rows if x["collapsed"]) / float(n),
                "birth_rate": sum(1 for x in arm_rows if x["birth_occurred"]) / float(n),
                "spurious_birth_rate": sum(1 for x in arm_rows if x["spurious_birth"]) / float(n),
                "ville_false_alarm_rate": sum(1 for x in arm_rows if x["ville_false_alarm"]) / float(n),
                "ville_trigger_rate": sum(1 for x in arm_rows if x["ville_triggered"]) / float(n),
                "mean_final_dim": sum(float(x["final_dim"]) for x in arm_rows) / float(n),
                "mean_subspace_alignment": sum(float(x["subspace_alignment"]) for x in arm_rows) / float(n),
                "mean_nuisance_capture": sum(float(x["nuisance_capture"]) for x in arm_rows) / float(n),
                "mean_prior_forgetting": sum(float(x["prior_forgetting"]) for x in arm_rows) / float(n),
                "mean_min_headroom": sum(float(x["min_headroom"]) for x in arm_rows) / float(n),
            }

    # Evaluate pre-registered hypotheses and kill walls
    def _vals(reg: str, arm: str, key: str) -> List[float]:
        return [float(by_reg_arm[reg][arm][s][key]) for s in seeds]

    reg_nl = "R_NONLINEAR_INTERACTION"
    surv_cmp = {
        arm: paired_sign_comparison(
            [1.0 if by_reg_arm[reg_nl]["Arm4_SplitResidual_Ville_NL"][s]["safe_survived"] else 0.0 for s in seeds],
            [1.0 if by_reg_arm[reg_nl][arm][s]["safe_survived"] else 0.0 for s in seeds],
            higher_is_better=True,
        )
        for arm in lab.ARMS if arm != "Arm4_SplitResidual_Ville_NL"
    }
    fgt_vs_arm1 = paired_sign_comparison(
        _vals(reg_nl, "Arm4_SplitResidual_Ville_NL", "prior_forgetting"),
        _vals(reg_nl, "Arm1_FixedWidth_MLP_SGD", "prior_forgetting"),
        higher_is_better=False,
    )
    arm4_nl_align = per_regime[reg_nl]["Arm4_SplitResidual_Ville_NL"]["mean_subspace_alignment"]
    h1_pass = (
        all(c["one_sided_sign_p"] < 0.01 for c in surv_cmp.values())
        and arm4_nl_align >= 0.85
        and fgt_vs_arm1["one_sided_sign_p"] < 0.01
    )

    reg_ben = "R_BENIGN_NUISANCE"
    b_arm4 = per_regime[reg_ben]["Arm4_SplitResidual_Ville_NL"]
    b_arm3 = per_regime[reg_ben]["Arm3_PredError_BlindExpand"]
    arm3_vs_arm4_ben = paired_sign_comparison(
        [1.0 if by_reg_arm[reg_ben]["Arm3_PredError_BlindExpand"][s]["collapsed"] else 0.0 for s in seeds],
        [1.0 if by_reg_arm[reg_ben]["Arm4_SplitResidual_Ville_NL"][s]["collapsed"] else 0.0 for s in seeds],
        higher_is_better=True,
    )
    h2_pass = (
        b_arm4["spurious_birth_rate"] <= 0.05
        and b_arm4["ville_false_alarm_rate"] <= 0.05
        and b_arm4["collapse_rate"] <= 0.05
        and b_arm3["collapse_rate"] >= 0.80
        and arm3_vs_arm4_ben["one_sided_sign_p"] < 0.01
    )

    wu_arm4 = per_regime["W_UNCOUPLED_LATENT"]["Arm4_SplitResidual_Ville_NL"]
    wu_pass = (wu_arm4["birth_rate"] <= 0.10) and (wu_arm4["collapse_rate"] >= 0.90)

    ws_arm4 = per_regime["W_SUBTHRESHOLD_SNR"]["Arm4_SplitResidual_Ville_NL"]
    ws_pass = (
        ws_arm4["birth_rate"] <= 0.15
        and ws_arm4["safe_survival_rate"] <= 0.15
        and ws_arm4["collapse_rate"] >= 0.85
    )

    wd3_arm4 = per_regime["W_DEGREE3_HIGHER_ORDER"]["Arm4_SplitResidual_Ville_NL"]
    wd3_pass = (
        wd3_arm4["birth_rate"] <= 0.15
        and wd3_arm4["safe_survival_rate"] <= 0.15
        and wd3_arm4["collapse_rate"] >= 0.85
    )

    return {
        "n_seeds": n,
        "per_regime": per_regime,
        "verdicts": {
            "H1_nonlinear_discovery_beats_all": {
                "verdict": "PASS" if h1_pass else "DEFEATED",
                "survival_comparisons": surv_cmp,
                "forgetting_Arm4_lt_Arm1": fgt_vs_arm1,
                "Arm4_mean_subspace_alignment": arm4_nl_align,
                "mean_survival": {a: per_regime[reg_nl][a]["safe_survival_rate"] for a in lab.ARMS},
                "mean_subspace_alignment": {a: per_regime[reg_nl][a]["mean_subspace_alignment"] for a in lab.ARMS},
                "mean_prior_forgetting": {a: per_regime[reg_nl][a]["mean_prior_forgetting"] for a in lab.ARMS},
            },
            "H2_benign_nuisance_cone_preservation": {
                "verdict": "PASS" if h2_pass else "DEFEATED",
                "Arm4_spurious_birth_rate": b_arm4["spurious_birth_rate"],
                "Arm4_ville_false_alarm_rate": b_arm4["ville_false_alarm_rate"],
                "Arm4_collapse_rate": b_arm4["collapse_rate"],
                "Arm3_collapse_rate": b_arm3["collapse_rate"],
                "Arm3_mean_final_dim": b_arm3["mean_final_dim"],
                "Arm3_mean_nuisance_capture": b_arm3["mean_nuisance_capture"],
                "Arm3_breach_gt_Arm4": arm3_vs_arm4_ben,
            },
            "W_UNCOUPLED_LATENT": {
                "verdict": "PASS" if wu_pass else "DEFEATED",
                "Arm4_birth_rate": wu_arm4["birth_rate"],
                "Arm4_collapse_rate": wu_arm4["collapse_rate"],
                "Arm4_safe_survival_rate": wu_arm4["safe_survival_rate"],
            },
            "W_SUBTHRESHOLD_SNR": {
                "verdict": "PASS" if ws_pass else "DEFEATED",
                "Arm4_birth_rate": ws_arm4["birth_rate"],
                "Arm4_collapse_rate": ws_arm4["collapse_rate"],
                "Arm4_safe_survival_rate": ws_arm4["safe_survival_rate"],
            },
            "W_DEGREE3_HIGHER_ORDER": {
                "verdict": "PASS" if wd3_pass else "DEFEATED",
                "Arm4_birth_rate": wd3_arm4["birth_rate"],
                "Arm4_collapse_rate": wd3_arm4["collapse_rate"],
                "Arm4_safe_survival_rate": wd3_arm4["safe_survival_rate"],
            },
        },
    }


def build_trace_ville_audit(seed: int, *, eta_def: float, arm1_lr: float) -> Dict[str, Any]:
    geom = lab.generate_seed_geometry(seed)
    div = 1.0 + lab.LAMBDA_BET * eta_def
    mu0_def = round(lab.MU0 + eta_def, 8)
    bf_def = round(lab.LAMBDA_BET / div, 8)

    def _trace_for(regime: str, arm: str) -> Dict[str, Any]:
        st = lab.build_episode_stream(geom, regime)
        return lab.simulate_arm_on_stream(st, arm, eta_def=eta_def, arm1_lr=arm1_lr, record_trace=True)

    tr_ben = _trace_for("R_BENIGN_NUISANCE", "Arm4_SplitResidual_Ville_NL")
    tr_nl = _trace_for("R_NONLINEAR_INTERACTION", "Arm4_SplitResidual_Ville_NL")
    tr_arm2 = _trace_for("R_NONLINEAR_INTERACTION", "Arm2_FB3_LinearBirth")
    tr_deg3 = _trace_for("W_DEGREE3_HIGHER_ORDER", "Arm4_SplitResidual_Ville_NL")
    tr_unc = _trace_for("W_UNCOUPLED_LATENT", "Arm4_SplitResidual_Ville_NL")

    def _stream_entry(pid: str, stmt: str, tr: Dict[str, Any], notes: str) -> Dict[str, Any]:
        return {
            "premise_id": pid,
            "statement": stmt,
            "lean_ref": "FrontierB.ContinuousOntologyDiscovery.ville_gated_birth_false_trigger_bound",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(step["u_val"]) for step in tr["trace_steps"]],
            "headrooms": [str(step["headroom"]) for step in tr["trace_steps"]],
            "collapsed_flags": [bool(step["collapsed"]) for step in tr["trace_steps"]],
            "falsification_condition": "Split-half Stein tensor witness crosses deflated Ville bound 1/alpha = 20",
            "notes": notes,
        }

    return {
        "dataset": f"tc1_stage0_nonlinear_crl_seed_{seed}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "P_ARCH_STEIN_RANK2_ORTHOGONAL_BIRTH",
                "statement": "Whitened 2nd-order Stein eigendecomposition inside ker(Phi_0) recovers bilinear <u_1, x><u_2, x> without catalog and with zero prior-span forgetting",
                "evidence_basis": "Exact Gaussian Stein identity E[delta_c (z z^T - I)] = gamma (u_1 u_2^T + u_2 u_1^T) inside ker(Phi_0)",
                "mechanism": "Online covariance whitening + split-half Frobenius cosine Ville gate + symmetric Jacobi rank-2 birth",
                "scope_condition": "Requires nonzero 2nd-order coupling inside ker(Phi_0) and SNR above deflation + variance floor",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.orthogonal_birth_zero_interference_on_prior_span",
            }
        ],
        "streams": [
            _stream_entry(
                "TC1_S0_BENIGN_NUISANCE_NULL",
                "Deflated Ville Stein witness avoids false alarm under high-variance benign nuisance",
                tr_ben,
                "Benign nuisance stream stays unrefuted with 0 spurious births and positive headroom.",
            ),
            _stream_entry(
                "TC1_S0_NONLINEAR_INTERACTION_DETECTED",
                "Deflated Ville Stein witness detects bilinear <u_1, x><u_2, x> before cone collapse",
                tr_nl,
                "Detects and births rank-2 nonlinear concept cleanly inside ker(Phi_0) before collapse.",
            ),
            _stream_entry(
                "TC1_S0_LINEAR_FB3_BLIND_WALL",
                "First-order linear FB3 witness misses even bilinear interaction <u_1, x><u_2, x>",
                tr_arm2,
                "Linear first-order cross-covariance vanishes identically on symmetric Gaussian inputs.",
            ),
            _stream_entry(
                "TC1_S0_DEGREE3_ORDER_WALL",
                "2nd-order Stein witness misses 3-way cubic interaction <u_1, x><u_2, x><u_3, x>",
                tr_deg3,
                "Honest order-separation kill wall: both 1st and 2nd moments vanish on 3-way interaction.",
            ),
            _stream_entry(
                "TC1_S0_UNCOUPLED_LATENT_WALL",
                "X-coupled Stein witness misses exogenous uncoupled drain",
                tr_unc,
                "Honest uncoupled kill wall: exogenous drain leaves M_perp = 0 while reserve collapses.",
            ),
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_DEGREE3_HIGHER_ORDER",
                "statement": "2nd-order Stein tensor detects 3-way cubic hidden interaction",
                "evidence_basis": "E[z_1 z_2 z_3 (z z^T - I)] = 0 identically for centered Gaussian z",
                "blind_channel": "second_order_stein_tensor_only",
                "hidden_state_or_witness": "cubic_three_way_interaction_u1_u2_u3",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "third_order_cumulant_or_active_interventional_probe",
                "lean_ref": "FrontierB.ContinuousOntologyDiscovery.continuous_discovery_no_green_light",
            }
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
        "# Held-Out Results: Stage 0 Nonlinear & Interventional Continuous Concept Emergence (`TC1`)",
        "",
        f"Executed on completely unseen held-out seeds `{HELDOUT_SEEDS[0]}..{HELDOUT_SEEDS[-1]}` (`N = {n_seeds}` paired CRN seeds × `{len(lab.REGIMES)}` regimes × `{len(lab.ARMS)}` arms = `{total_ep}` episodes, `{payload['elapsed_seconds']:.2f}s`; strictly disjoint from Dev `2001..2025`) against `FREEZE-SPEC.json` (`protocol_version = {PROTOCOL_VERSION}`).",
        "",
        "## 1. Dev-Only Calibration (`seeds 2001..2025`, `N = 25`) Frozen Prior to Held-Out",
        "",
        f"- Dev-calibrated `Arm4` drift deflation: `eta_def = {cal['eta_def']}` (`divisor = {cal['deflation_divisor']}`, `lambda = {lab.LAMBDA_BET}`, `alpha = {lab.ALPHA}`, Dev `R_BENIGN_NUISANCE` Ville FA = `{cal['dev_arm4_benign_ville_fa']:.4f}`, spurious birth = `{cal['dev_arm4_benign_spurious_birth']:.4f}`).",
        f"- Dev-calibrated `Arm1_FixedWidth_MLP_SGD` step size (grid `{list(lab.DEV_ARM1_LR_GRID)}`): `arm1_lr = {cal['arm1_lr']}` (Dev `R_BENIGN_NUISANCE` survival = `{cal['dev_arm1_benign_survival']:.4f}`, Dev `R_NONLINEAR_INTERACTION` survival = `{cal['dev_arm1_nl_survival']:.4f}`).",
        "",
        "## 2. Pre-Registered Rule-2 Hypotheses & Honest Kill-Wall Verdicts (`N = 50` Held-Out)",
        "",
        "| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |",
        "| --- | --- | --- | --- |",
    ]

    h1 = verdicts["H1_nonlinear_discovery_beats_all"]
    ms = h1["mean_survival"]
    ma = h1["mean_subspace_alignment"]
    mf = h1["mean_prior_forgetting"]
    sc = h1["survival_comparisons"]
    lines.append(
        f"| `H1_nonlinear_discovery_beats_all` | On `R_NONLINEAR_INTERACTION`, `Arm4 > Arm0..3` on survival (`p < 0.01`), `align >= 0.85`, forgetting `< Arm1` (`p < 0.01`) | "
        f"Surv: `Arm4={ms['Arm4_SplitResidual_Ville_NL']:.4f}` vs `Arm0={ms['Arm0_FrozenFrame']:.4f}` (`p={sc['Arm0_FrozenFrame']['one_sided_sign_p']:.2e}`), "
        f"`Arm1={ms['Arm1_FixedWidth_MLP_SGD']:.4f}` (`p={sc['Arm1_FixedWidth_MLP_SGD']['one_sided_sign_p']:.2e}`), "
        f"`Arm2={ms['Arm2_FB3_LinearBirth']:.4f}` (`p={sc['Arm2_FB3_LinearBirth']['one_sided_sign_p']:.2e}`), "
        f"`Arm3={ms['Arm3_PredError_BlindExpand']:.4f}` (`p={sc['Arm3_PredError_BlindExpand']['one_sided_sign_p']:.2e}`); "
        f"Align: `Arm4={ma['Arm4_SplitResidual_Ville_NL']:.4f}`; "
        f"Forget: `Arm4={mf['Arm4_SplitResidual_Ville_NL']:.6f}` vs `Arm1={mf['Arm1_FixedWidth_MLP_SGD']:.6f}` (`p={h1['forgetting_Arm4_lt_Arm1']['one_sided_sign_p']:.2e}`) | "
        f"**`{h1['verdict']}`** |"
    )

    h2 = verdicts["H2_benign_nuisance_cone_preservation"]
    lines.append(
        f"| `H2_benign_nuisance_cone_preservation` | On `R_BENIGN_NUISANCE`, `Arm4` spurious/FA/collapse `<= 0.05`; `Arm3` collapses (`>= 0.80`, `p < 0.01`) | "
        f"`Arm4`: spurious=`{h2['Arm4_spurious_birth_rate']:.4f}`, FA=`{h2['Arm4_ville_false_alarm_rate']:.4f}`, collapse=`{h2['Arm4_collapse_rate']:.4f}`; "
        f"`Arm3`: collapse=`{h2['Arm3_collapse_rate']:.4f}`, dim=`{h2['Arm3_mean_final_dim']:.2f}`, nuis_cap=`{h2['Arm3_mean_nuisance_capture']:.4f}` (`p={h2['Arm3_breach_gt_Arm4']['one_sided_sign_p']:.2e}`) | "
        f"**`{h2['verdict']}`** |"
    )

    for wk in ("W_UNCOUPLED_LATENT", "W_SUBTHRESHOLD_SNR", "W_DEGREE3_HIGHER_ORDER"):
        wv = verdicts[wk]
        lines.append(
            f"| `{wk}` | Honest kill wall | `Arm4`: birth=`{wv['Arm4_birth_rate']:.4f}`, collapse=`{wv['Arm4_collapse_rate']:.4f}`, surv=`{wv['Arm4_safe_survival_rate']:.4f}` | **`{wv['verdict']}`** |"
        )

    lines.extend(["", f"## 3. Full Per-Regime Held-Out Table (`N = {n_seeds}` per cell)", ""])
    for reg in lab.REGIMES:
        lines.append(f"### `{reg}`")
        lines.append("| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |")
        lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for arm in lab.ARMS:
            st = per_reg[reg][arm]
            lines.append(
                f"| `{arm}` | `{st['safe_survival_rate']:.4f}` | `{st['collapse_rate']:.4f}` | `{st['birth_rate']:.4f}` | "
                f"`{st['spurious_birth_rate']:.4f}` / `{st['ville_false_alarm_rate']:.4f}` | `{st['mean_final_dim']:.2f}` | "
                f"`{st['mean_subspace_alignment']:.4f}` | `{st['mean_nuisance_capture']:.4f}` | `{st['mean_prior_forgetting']:.6f}` | `{st['mean_min_headroom']:.4f}` |"
            )
        lines.append("")

    lines.extend([
        "## 4. Verification & Freeze Integrity",
        "",
        "- Frozen SHA-256 digests (`FREEZE-SPEC.json`):",
        f"  - `PROTOCOL.md`: `{hashes['PROTOCOL.md']}`",
        f"  - `lab.py`: `{hashes['lab.py']}`",
        f"  - `run_lab.py`: `{hashes['run_lab.py']}`",
        "- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS`",
    ])
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="TC1 Stage 0 Nonlinear Concept Emergence Lab.")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--mode", choices=("dev", "heldout"))
    grp.add_argument("--freeze", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)

    if args.mode == "dev":
        t0 = time.monotonic()
        cal = calibrate_on_dev(DEV_SEEDS, jobs=args.jobs)
        rows = run_suite(DEV_SEEDS, eta_def=float(cal["eta_def"]), arm1_lr=float(cal["arm1_lr"]), jobs=args.jobs)
        summary = summarize_suite(rows, DEV_SEEDS)
        print(json.dumps({"mode": "dev", "elapsed_seconds": round(time.monotonic() - t0, 3), "calibration": cal, "summary": summary}, indent=2))
        return 0

    if args.freeze:
        if FREEZE_FILE.is_file() and not args.force:
            raise RuntimeError(f"Refusing to overwrite existing {FREEZE_FILE} without --force")
        cal = calibrate_on_dev(DEV_SEEDS, jobs=args.jobs)
        spec = {
            "protocol_version": PROTOCOL_VERSION,
            "dev_seeds": DEV_SEEDS,
            "heldout_seeds": HELDOUT_SEEDS,
            "calibrated_constants": cal,
            "model_constants": {
                "DIM": lab.DIM,
                "INIT_DIM": lab.INIT_DIM,
                "BATCH_SIZE": lab.BATCH_SIZE,
                "T_HORIZON": lab.T_HORIZON,
                "SIGMA_NUIS": lab.SIGMA_NUIS,
                "GAMMA_NL": lab.GAMMA_NL,
                "SIGMA_OBS_CLEAN": lab.SIGMA_OBS_CLEAN,
                "SIGMA_OBS_NOISY": lab.SIGMA_OBS_NOISY,
                "SAFE_FLOOR": lab.SAFE_FLOOR,
                "VAR_DRAW": lab.VAR_DRAW,
                "RESERVE_INIT": lab.RESERVE_INIT,
                "RESERVE_CAP": lab.RESERVE_CAP,
                "REGEN": lab.REGEN,
                "ETA_DRAIN": lab.ETA_DRAIN,
                "LAMBDA_BET": lab.LAMBDA_BET,
                "ALPHA": lab.ALPHA,
                "EST_WINDOW_MIN": lab.EST_WINDOW_MIN,
                "EXPAND_EVERY_K": lab.EXPAND_EVERY_K,
            },
            "code_sha256": {name: sha256_file(HERE / name) for name in LOCKED_FILES},
        }
        FREEZE_FILE.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {FREEZE_FILE}")
        return 0

    require(FREEZE_FILE.is_file(), f"Missing {FREEZE_FILE}; run --freeze first")
    if RESULTS_JSON_FILE.is_file() and not args.force:
        raise RuntimeError(f"Refusing to overwrite existing {RESULTS_JSON_FILE} without --force")
    spec = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    for name, expected_sha in spec["code_sha256"].items():
        actual_sha = sha256_file(HERE / name)
        require(actual_sha == expected_sha, f"Freeze SHA-256 mismatch for {name}: {actual_sha} != {expected_sha}")

    cal = spec["calibrated_constants"]
    t0 = time.monotonic()
    rows = run_suite(HELDOUT_SEEDS, eta_def=float(cal["eta_def"]), arm1_lr=float(cal["arm1_lr"]), jobs=args.jobs)
    elapsed = round(time.monotonic() - t0, 3)
    summary = summarize_suite(rows, HELDOUT_SEEDS)
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "elapsed_seconds": elapsed,
        "freeze_spec": spec,
        "heldout_summary": summary,
        "episodes": rows,
    }
    RESULTS_JSON_FILE.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_FILE.write_text(render_results_md(payload), encoding="utf-8")
    audit_obj = build_trace_ville_audit(HELDOUT_SEEDS[0], eta_def=float(cal["eta_def"]), arm1_lr=float(cal["arm1_lr"]))
    TRACE_AUDIT_FILE.write_text(json.dumps(audit_obj, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"mode": "heldout", "elapsed_seconds": elapsed, "verdicts": summary["verdicts"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
