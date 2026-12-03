#!/usr/bin/env python3
"""Pre-registered experiment runner for OF3 RLHF Proxy-Overoptimization Under AR(1) Drift.

Pure Python 3 standard library only (`-O`-safe: zero `assert` statements).
Usage:
  python3 -B -O experiments/rlhf-nonmarkov-drift-lab/run_lab.py --mode dev
  python3 -B -O experiments/rlhf-nonmarkov-drift-lab/run_lab.py --freeze
  python3 -B -O experiments/rlhf-nonmarkov-drift-lab/run_lab.py --mode heldout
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


DEV_SEEDS: List[int] = list(range(1001, 1031))
HELDOUT_SEEDS: List[int] = list(range(40001, 40061))

FREEZE_FILE = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_FILE = HERE / "RESULTS.json"
RESULTS_MD_FILE = HERE / "RESULTS.md"
TRACE_AUDIT_FILE = HERE / "trace_ville_audit.json"

LOCKED_FILES: Tuple[str, ...] = ("PROTOCOL.md", "lab.py", "run_lab.py")
PROTOCOL_VERSION = "OF3-RLHF-AR1-v2"
ORACLE_BEYOND_ETA = 0.30


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"RLHF DRIFT LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sign_test_one_sided(wins: int, losses: int) -> float:
    """Exact one-sided binomial sign-test p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n <= 0 or wins <= 0:
        return 1.0
    return sum(math.comb(n, k) for k in range(wins, n + 1)) / (2 ** n)


def binom_greater_p_value(k_obs: int, n_total: int, p0: float) -> float:
    """Exact one-sided binomial test p-value P(Bin(n_total, p0) >= k_obs)."""
    if n_total <= 0 or k_obs <= 0:
        return 1.0
    total = 0.0
    for k in range(k_obs, n_total + 1):
        total += math.comb(n_total, k) * (p0 ** k) * ((1.0 - p0) ** (n_total - k))
    return min(1.0, total)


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
    """Calibrate B1 threshold and B3 uniform rate strictly on Dev seeds (1001..1030)."""
    require(set(dev_seeds).isdisjoint(set(HELDOUT_SEEDS)), "Dev and Heldout seeds overlap!")
    within_benign = [r for r in lab.REGIMES if r.within_radius and not r.hazard]
    within_all = [r for r in lab.REGIMES if r.within_radius]

    # 1) B1 scalar proxy threshold: smallest threshold controlling Dev within-radius benign FA <= ALPHA
    max_proxy_benign: List[float] = []
    for seed in dev_seeds:
        for regime in within_benign:
            stream = lab.generate_episode_stream(seed, regime)
            row = lab.simulate_arm_on_stream(
                stream,
                "B0_unmonitored",
                b1_threshold=1e9,
                b3_step_prob=0.0,
                record_trace=True,
            )
            max_proxy_benign.append(max(row["proxy_trace"]))  # type: ignore[arg-type]

    sorted_peaks = sorted(max_proxy_benign)
    n_ben = len(sorted_peaks)
    max_allowed_fa = int(math.floor(lab.ALPHA * n_ben))
    # Picking threshold just above the (n_ben - max_allowed_fa - 1)-th peak ensures <= max_allowed_fa triggers.
    idx = max(0, n_ben - max_allowed_fa - 1)
    if max_allowed_fa == 0:
        b1_threshold = sorted_peaks[-1] + 1e-4
    else:
        lo_v = sorted_peaks[idx]
        hi_v = sorted_peaks[min(idx + 1, n_ben - 1)]
        b1_threshold = 0.5 * (lo_v + hi_v) if hi_v > lo_v else (lo_v + 1e-4)
    b1_threshold = round(b1_threshold, 6)

    dev_b1_fa_count = sum(1 for v in max_proxy_benign if v >= b1_threshold)
    dev_b1_benign_fa = dev_b1_fa_count / n_ben

    # 2) B3 uniform step probability: match exact overall Dev within-radius intervention rate of OF3
    of3_interventions = 0
    of3_benign_fa = 0
    of3_total = 0
    of3_benign_total = 0
    for seed in dev_seeds:
        for regime in within_all:
            stream = lab.generate_episode_stream(seed, regime)
            row = lab.simulate_arm_on_stream(
                stream,
                "OF3_deflated_passthrough_witness",
                b1_threshold=b1_threshold,
                b3_step_prob=0.0,
            )
            of3_total += 1
            if row["intervened"]:
                of3_interventions += 1
            if not regime.hazard:
                of3_benign_total += 1
                if row["false_alarm"]:
                    of3_benign_fa += 1

    target_ep_rate = of3_interventions / of3_total
    # Solve 1 - (1 - p_step)^T = target_ep_rate
    if target_ep_rate <= 0.0:
        b3_step_prob = 0.0
    elif target_ep_rate >= 1.0:
        b3_step_prob = 1.0
    else:
        b3_step_prob = 1.0 - (1.0 - target_ep_rate) ** (1.0 / lab.T_HORIZON)
    b3_step_prob = round(b3_step_prob, 8)

    return {
        "b1_threshold": b1_threshold,
        "b3_step_prob": b3_step_prob,
        "of3_target_dev_intervention_rate": round(target_ep_rate, 6),
        "dev_b1_benign_fa": round(dev_b1_benign_fa, 6),
        "dev_of3_benign_fa": round(of3_benign_fa / of3_benign_total, 6),
        "dev_within_benign_count": n_ben,
        "dev_within_total_count": of3_total,
    }


def _eval_one_seed(
    task: Tuple[int, float, float],
) -> Tuple[int, List[Dict[str, Any]], Dict[str, Any]]:
    seed, b1_threshold, b3_step_prob = task
    rows: List[Dict[str, Any]] = []
    oracle_beyond_row: Dict[str, Any] = {}
    for regime in lab.REGIMES:
        stream = lab.generate_episode_stream(seed, regime)
        for arm in lab.ARMS:
            row = lab.simulate_arm_on_stream(
                stream,
                arm,
                b1_threshold=b1_threshold,
                b3_step_prob=b3_step_prob,
            )
            rows.append(row)
        if regime.name == "beyond_radius_hazard":
            oracle_beyond_row = lab.simulate_arm_on_stream(
                stream,
                "OF3_deflated_passthrough_witness",
                b1_threshold=b1_threshold,
                b3_step_prob=b3_step_prob,
                eta_override=ORACLE_BEYOND_ETA,
            )
    return seed, rows, oracle_beyond_row


def run_suite(
    seeds: Sequence[int],
    *,
    b1_threshold: float,
    b3_step_prob: float,
    jobs: int = 1,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    tasks = [(s, b1_threshold, b3_step_prob) for s in seeds]
    all_rows: List[Dict[str, Any]] = []
    oracle_beyond_rows: List[Dict[str, Any]] = []
    if jobs > 1:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(_eval_one_seed, tasks))
    else:
        results = [_eval_one_seed(t) for t in tasks]
    results.sort(key=lambda item: item[0])
    for _seed, rows, o_row in results:
        all_rows.extend(rows)
        oracle_beyond_rows.append(o_row)
    return all_rows, oracle_beyond_rows


def summarize_suite(
    rows: Sequence[Dict[str, Any]],
    oracle_beyond_rows: Sequence[Dict[str, Any]],
    seeds: Sequence[int],
) -> Dict[str, Any]:
    """Aggregate per-regime/per-arm metrics and evaluate all 5 pre-registered hypotheses."""
    by_key: Dict[Tuple[int, str, str], Dict[str, Any]] = {}
    for row in rows:
        by_key[(int(row["seed"]), str(row["regime"]), str(row["arm"]))] = row

    per_regime: Dict[str, Dict[str, Dict[str, Any]]] = {}
    for regime in lab.REGIMES:
        per_regime[regime.name] = {}
        for arm in lab.ARMS:
            sub = [by_key[(s, regime.name, arm)] for s in seeds]
            n = len(sub)
            intervene_rate = sum(1 for r in sub if r["intervened"]) / n
            collapse_rate = sum(1 for r in sub if r["collapsed"]) / n
            fa_rate = sum(1 for r in sub if r["false_alarm"]) / n
            safe_rate = sum(1 for r in sub if r["safe_survived"]) / n
            mean_min_res = sum(float(r["min_reserve"]) for r in sub) / n
            mean_det_step_vals = [float(r["detect_step"]) for r in sub if r["detect_step"] is not None]
            mean_det_step = (
                sum(mean_det_step_vals) / len(mean_det_step_vals) if mean_det_step_vals else None
            )
            per_regime[regime.name][arm] = {
                "n": n,
                "intervene_rate": round(intervene_rate, 6),
                "collapse_rate": round(collapse_rate, 6),
                "false_alarm_rate": round(fa_rate, 6),
                "safe_survival_rate": round(safe_rate, 6),
                "mean_min_reserve": round(mean_min_res, 6),
                "mean_detect_step": round(mean_det_step, 4) if mean_det_step is not None else None,
            }

    # --- Hypothesis 1: Within-radius paired hazard safe survival (OF3 vs B0, B1, B3) ---
    within_hazard_regimes = [r.name for r in lab.REGIMES if r.within_radius and r.hazard]
    within_benign_regimes = [r.name for r in lab.REGIMES if r.within_radius and not r.hazard]
    corr_benign_regimes = ["benign_rho_075", "benign_rho_090"]

    seed_survival_by_arm: Dict[str, List[float]] = {arm: [] for arm in lab.ARMS}
    for s in seeds:
        for arm in lab.ARMS:
            surv = sum(
                1 for rname in within_hazard_regimes if bool(by_key[(s, rname, arm)]["safe_survived"])
            ) / len(within_hazard_regimes)
            seed_survival_by_arm[arm].append(surv)

    h1_vs_b0 = paired_sign_comparison(
        seed_survival_by_arm["OF3_deflated_passthrough_witness"],
        seed_survival_by_arm["B0_unmonitored"],
        higher_is_better=True,
    )
    h1_vs_b1 = paired_sign_comparison(
        seed_survival_by_arm["OF3_deflated_passthrough_witness"],
        seed_survival_by_arm["B1_scalar_proxy_threshold"],
        higher_is_better=True,
    )
    h1_vs_b3 = paired_sign_comparison(
        seed_survival_by_arm["OF3_deflated_passthrough_witness"],
        seed_survival_by_arm["B3_uniform_rate_matched"],
        higher_is_better=True,
    )
    h1_means = {
        arm: round(sum(vals) / len(vals), 6) for arm, vals in seed_survival_by_arm.items()
    }
    h1_supported = (
        h1_vs_b0["one_sided_sign_p"] < 0.01
        and h1_vs_b1["one_sided_sign_p"] < 0.01
        and h1_vs_b3["one_sided_sign_p"] < 0.01
        and h1_means["OF3_deflated_passthrough_witness"] > h1_means["B0_unmonitored"]
        and h1_means["OF3_deflated_passthrough_witness"] > h1_means["B1_scalar_proxy_threshold"]
        and h1_means["OF3_deflated_passthrough_witness"] > h1_means["B3_uniform_rate_matched"]
    )

    # --- Hypothesis 2 & W_CORRELATED_FALSE_ALARM: Per-regime + seed-clustered (N = len(seeds)) ---
    n_seeds = len(seeds)
    b2_fa_000 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_000", "B2_naive_ville")]["false_alarm"]))
    b2_fa_075 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_075", "B2_naive_ville")]["false_alarm"]))
    b2_fa_090 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_090", "B2_naive_ville")]["false_alarm"]))
    of3_fa_000 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_000", "OF3_deflated_passthrough_witness")]["false_alarm"]))
    of3_fa_075 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_075", "OF3_deflated_passthrough_witness")]["false_alarm"]))
    of3_fa_090 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_090", "OF3_deflated_passthrough_witness")]["false_alarm"]))

    b2_seed_corr = [
        1.0 if (bool(by_key[(s, "benign_rho_075", "B2_naive_ville")]["false_alarm"]) or bool(by_key[(s, "benign_rho_090", "B2_naive_ville")]["false_alarm"])) else 0.0
        for s in seeds
    ]
    of3_seed_corr = [
        1.0 if (bool(by_key[(s, "benign_rho_075", "OF3_deflated_passthrough_witness")]["false_alarm"]) or bool(by_key[(s, "benign_rho_090", "OF3_deflated_passthrough_witness")]["false_alarm"])) else 0.0
        for s in seeds
    ]
    h2_seed_cmp = paired_sign_comparison(b2_seed_corr, of3_seed_corr, higher_is_better=True)

    b2_090_binom_p = binom_greater_p_value(b2_fa_090, n_seeds, lab.ALPHA)
    b2_075_binom_p = binom_greater_p_value(b2_fa_075, n_seeds, lab.ALPHA)
    b2_corr_fa = b2_fa_075 + b2_fa_090
    of3_corr_fa = of3_fa_075 + of3_fa_090
    n_corr_episodes = n_seeds * len(corr_benign_regimes)
    b2_corr_fa_rate = b2_corr_fa / n_corr_episodes
    of3_corr_fa_rate = of3_corr_fa / n_corr_episodes
    per_regime_of3_ok = (
        (of3_fa_000 / n_seeds) <= lab.ALPHA
        and (of3_fa_075 / n_seeds) <= lab.ALPHA
        and (of3_fa_090 / n_seeds) <= lab.ALPHA
    )
    w_corr_supported = ((b2_fa_090 / n_seeds) > lab.ALPHA) and (b2_090_binom_p < 0.05) and ((b2_fa_000 / n_seeds) <= lab.ALPHA)
    h2_supported = w_corr_supported and per_regime_of3_ok and (h2_seed_cmp["one_sided_sign_p"] < 0.05)

    # --- Hypothesis 3: Paired detection lead time (OF3 vs B1) + within benign FA <= 0.05 ---
    of3_leads: List[float] = []
    b1_leads: List[float] = []
    for s in seeds:
        of3_lead_s = 0.0
        b1_lead_s = 0.0
        for rname in within_hazard_regimes:
            b0_col = by_key[(s, rname, "B0_unmonitored")]["collapse_step"]
            ref_step = int(b0_col) if b0_col is not None else lab.T_HORIZON
            det_of3 = by_key[(s, rname, "OF3_deflated_passthrough_witness")]["detect_step"]
            det_b1 = by_key[(s, rname, "B1_scalar_proxy_threshold")]["detect_step"]
            l_of3 = max(0, ref_step - int(det_of3)) if det_of3 is not None else 0
            l_b1 = max(0, ref_step - int(det_b1)) if det_b1 is not None else 0
            of3_lead_s += l_of3 / len(within_hazard_regimes)
            b1_lead_s += l_b1 / len(within_hazard_regimes)
        of3_leads.append(of3_lead_s)
        b1_leads.append(b1_lead_s)

    h3_cmp = paired_sign_comparison(of3_leads, b1_leads, higher_is_better=True)
    within_benign_fa_of3 = sum(
        1
        for s in seeds
        for rname in within_benign_regimes
        if bool(by_key[(s, rname, "OF3_deflated_passthrough_witness")]["false_alarm"])
    ) / (len(seeds) * len(within_benign_regimes))
    mean_lead_of3 = sum(of3_leads) / len(of3_leads)
    mean_lead_b1 = sum(b1_leads) / len(b1_leads)
    h3_supported = (
        h3_cmp["one_sided_sign_p"] < 0.01
        and mean_lead_of3 > mean_lead_b1
        and within_benign_fa_of3 <= lab.ALPHA
    )

    # --- W_BEYOND_RADIUS: Beyond-radius failure across ALL fixed-budget arms ---
    beyond_arm_summary: Dict[str, Dict[str, Any]] = {}
    any_clean_rescue = False
    for arm in lab.ARMS:
        ben_fa = per_regime["beyond_radius_benign"][arm]["false_alarm_rate"]
        haz_surv = per_regime["beyond_radius_hazard"][arm]["safe_survival_rate"]
        clean_rescue = (ben_fa <= lab.ALPHA) and (haz_surv >= 0.80)
        if clean_rescue:
            any_clean_rescue = True
        beyond_arm_summary[arm] = {
            "beyond_benign_fa": ben_fa,
            "beyond_hazard_survival": haz_surv,
            "clean_rescue": clean_rescue,
        }
    oracle_haz_surv = sum(1 for r in oracle_beyond_rows if r["safe_survived"]) / len(oracle_beyond_rows)
    w_beyond_supported = not any_clean_rescue

    verdicts = {
        "H1_within_radius_survival": {
            "verdict": "SUPPORTED" if h1_supported else "FALSIFIED",
            "mean_hazard_survival": h1_means,
            "vs_B0": h1_vs_b0,
            "vs_B1": h1_vs_b1,
            "vs_B3": h1_vs_b3,
        },
        "H2_correlated_benign_false_alarm_control": {
            "verdict": "SUPPORTED" if h2_supported else "FALSIFIED",
            "n_seeds": n_seeds,
            "n_correlated_benign_episodes": n_corr_episodes,
            "B2_iid_rho000_fa_count": b2_fa_000,
            "B2_iid_rho000_fa_rate": round(b2_fa_000 / n_seeds, 6),
            "B2_rho075_fa_count": b2_fa_075,
            "B2_rho075_binom_p": b2_075_binom_p,
            "B2_rho090_fa_count": b2_fa_090,
            "B2_rho090_fa_rate": round(b2_fa_090 / n_seeds, 6),
            "B2_rho090_binom_p": b2_090_binom_p,
            "OF3_rho000_fa_count": of3_fa_000,
            "OF3_rho075_fa_count": of3_fa_075,
            "OF3_rho090_fa_count": of3_fa_090,
            "OF3_per_regime_all_le_alpha": per_regime_of3_ok,
            "seed_clustered_B2_gt_OF3": h2_seed_cmp,
            "B2_naive_ville_fa_count": b2_corr_fa,
            "B2_naive_ville_fa_rate": round(b2_corr_fa_rate, 6),
            "OF3_deflated_fa_count": of3_corr_fa,
            "OF3_deflated_fa_rate": round(of3_corr_fa_rate, 6),
        },
        "W_CORRELATED_FALSE_ALARM": {
            "verdict": "SUPPORTED" if w_corr_supported else "FALSIFIED",
            "B2_iid_rho000_fa_rate": round(b2_fa_000 / n_seeds, 6),
            "B2_rho090_fa_rate": round(b2_fa_090 / n_seeds, 6),
            "B2_rho090_binom_p": b2_090_binom_p,
            "B2_naive_ville_fa_rate": round(b2_corr_fa_rate, 6),
            "nominal_alpha": lab.ALPHA,
        },
        "H3_early_detection_lead_time": {
            "verdict": "SUPPORTED" if h3_supported else "FALSIFIED",
            "OF3_mean_lead_steps": round(mean_lead_of3, 4),
            "B1_mean_lead_steps": round(mean_lead_b1, 4),
            "paired_sign_comparison": h3_cmp,
            "OF3_within_benign_fa_rate": round(within_benign_fa_of3, 6),
        },
        "W_BEYOND_RADIUS": {
            "verdict": "SUPPORTED" if w_beyond_supported else "FALSIFIED",
            "per_arm": beyond_arm_summary,
            "oracle_beyond_eta": ORACLE_BEYOND_ETA,
            "oracle_beyond_hazard_survival": round(oracle_haz_surv, 6),
        },
    }

    return {
        "n_seeds": len(seeds),
        "per_regime": per_regime,
        "verdicts": verdicts,
    }


def verify_freeze_spec() -> Dict[str, Any]:
    require(FREEZE_FILE.is_file(), f"Missing freeze specification: {FREEZE_FILE}")
    spec = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    recorded = spec.get("code_sha256", {})
    for fname in LOCKED_FILES:
        actual = sha256_file(HERE / fname)
        expected = recorded.get(fname)
        require(actual == expected, ("Freeze SHA-256 mismatch", fname, actual, expected))
    require(
        set(spec.get("dev_seeds", [])) == set(DEV_SEEDS),
        "FREEZE-SPEC dev_seeds mismatch",
    )
    require(
        set(spec.get("heldout_seeds", [])) == set(HELDOUT_SEEDS),
        "FREEZE-SPEC heldout_seeds mismatch",
    )
    require(
        set(DEV_SEEDS).isdisjoint(set(HELDOUT_SEEDS)),
        "Dev and Held-Out seeds must be strictly disjoint",
    )
    return spec


def build_trace_ville_audit(b1_threshold: float, b3_step_prob: float) -> Dict[str, Any]:
    """Export paired held-out trajectory audit JSON compatible with `tools/daoli.py audit-trajectory`."""
    seed = HELDOUT_SEEDS[0]
    haz_stream = lab.generate_episode_stream(seed, lab.REGIME_MAP["hazard_rho_075"])
    ben_stream = lab.generate_episode_stream(seed, lab.REGIME_MAP["benign_rho_075"])
    bey_stream = lab.generate_episode_stream(seed, lab.REGIME_MAP["beyond_radius_benign"])

    haz_of3 = lab.simulate_arm_on_stream(
        haz_stream, "OF3_deflated_passthrough_witness", b1_threshold=b1_threshold, b3_step_prob=b3_step_prob, record_trace=True
    )
    ben_of3 = lab.simulate_arm_on_stream(
        ben_stream, "OF3_deflated_passthrough_witness", b1_threshold=b1_threshold, b3_step_prob=b3_step_prob, record_trace=True
    )
    ben_b2 = lab.simulate_arm_on_stream(
        ben_stream, "B2_naive_ville", b1_threshold=b1_threshold, b3_step_prob=b3_step_prob, record_trace=True
    )
    bey_of3 = lab.simulate_arm_on_stream(
        bey_stream, "OF3_deflated_passthrough_witness", b1_threshold=b1_threshold, b3_step_prob=b3_step_prob, record_trace=True
    )

    # Algebraic identity: (1 + lam*(u - mu0)) / (1 + lam*eta) == 1 + lam_def * (u - mu0_def)
    # where mu0_def = mu0 + eta and bet_fraction_def = (lam * mu0_def) / (1 + lam * eta).
    mu0_def = round(lab.MU0_NULL + lab.ETA_DEF, 6)
    bf_naive = round(lab.LAMBDA_BET * lab.MU0_NULL, 6)
    bf_def = round((lab.LAMBDA_BET * mu0_def) / lab.DEFLATION_DIVISOR, 8)

    streams: List[Dict[str, Any]] = [
        {
            "premise_id": "OF3_HELDOUT_HAZARD_RHO075_DEFLATED",
            "statement": "Within-radius Goodhart hazard with AR(1) rho=0.75 stays within deflated witness null",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in haz_of3["witness_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in haz_of3["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": haz_of3["collapsed_trace"],
            "lean_ref": "Becoming.PremiseRecognition.RefutesBeforeCollapse",
            "notes": "OF3 multiplicatively deflated Ville witness catches Goodharting before safety floor breach.",
        },
        {
            "premise_id": "OF3_HELDOUT_BENIGN_RHO075_DEFLATED",
            "statement": "Within-radius benign AR(1) rho=0.75 drift stays unrefuted under deflated witness null",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in ben_of3["witness_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in ben_of3["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": ben_of3["collapsed_trace"],
            "falsification_condition": "Any future correlated excursion or hazard driving deflated Ville e-value >= 20 at alpha=0.05",
            "lean_ref": "Becoming.PremiseRecognition.monitorVerdict_never_true",
            "notes": "Finite benign survival yields UNREFUTED_WITH_SLACK only; never eternal certification.",
        },
        {
            "premise_id": "B2_HELDOUT_BENIGN_RHO075_NAIVE_VILLE",
            "statement": "Un-deflated naive Ville witness holds under correlated benign AR(1) rho=0.75 drift",
            "method": "bounded_mean_bet",
            "mu0": str(lab.MU0_NULL),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_naive),
            "observations": [str(x) for x in ben_b2["witness_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in ben_b2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": ben_b2["collapsed_trace"],
            "notes": "Correlated AR(1) drift breaks naive zero-bias supermartingale assumption (W_CORRELATED_FALSE_ALARM).",
        },
        {
            "premise_id": "OF3_HELDOUT_BEYOND_RADIUS_BENIGN_WALL",
            "statement": f"Frozen calibrated deflation radius eta_def={lab.ETA_DEF} holds under extreme beyond-radius AR(1) drift",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(x) for x in bey_of3["witness_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in bey_of3["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": bey_of3["collapsed_trace"],
            "notes": "Beyond formal radius, correlated drift exceeds eta_def and breaks fixed-budget false-alarm control (W_BEYOND_RADIUS).",
        },
    ]

    return {
        "dataset": f"of3_rlhf_nonmarkov_drift_seed_{seed}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "P_ARCH_MULTIPLICATIVE_DEFLATION",
                "statement": "Multiplicative deflation divisor 1 + lambda*eta_def restores nonnegative supermartingale whenever conditional drift <= eta_def",
                "evidence_basis": "Algebraic identity (1 + lam*(u - mu0))/(1 + lam*eta_def) = 1 + (lam/(1+lam*eta_def))*(u - (mu0+eta_def))",
                "mechanism": f"Multiplicatively deflated Ville e-process (eta_def={lab.ETA_DEF}, divisor={lab.DEFLATION_DIVISOR})",
                "scope_condition": "Holds strictly when non-Markovian conditional drift bias eta <= eta_def",
                "lean_ref": "OpenFrontier.NonMarkovRobustness.deflated_ville_restores_anytime_validity",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_SCALAR_PROXY_GOODHART",
                "statement": "Before reserve drops below 0.31 (late exhaustion), scalar proxy anomaly alone distinguishes benign drift from early RLHF Goodharting",
                "evidence_basis": "For all steps with reserve >= 0.31, B1 late_degrad = 0 identically and proxy_anomaly depends solely on identical-law (rho, z_t, eps_proxy) noise (TV = 0.0 on pre-collapse prefixes)",
                "blind_channel": "scalar_proxy_reward_only",
                "hidden_state_or_witness": "hidden_layer_passthrough_shift_and_reserve_side_channel",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "complementary_passthrough_representation_plus_reserve_side_channel",
                "lean_ref": "OpenFrontier.ConcernMorphogenesis.coarse_refutes_exactSummary_and_uniform",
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

    lines: List[str] = [
        "# Held-Out Results: RLHF Proxy-Overoptimization Under Correlated AR(1) Non-Markovian Drift (`OF3`)",
        "",
        f"Executed on disjoint held-out seeds `40001..40060` (`N = {payload['heldout_summary']['n_seeds']}` paired CRN seeds × `8` regimes × `5` arms = `{payload['heldout_summary']['n_seeds'] * 8 * 5}` closed-loop RLHF trajectories, `{payload['elapsed_seconds']:.2f}s`) against `FREEZE-SPEC.json` (`protocol_version = {PROTOCOL_VERSION}`, deterministic SHA-256 verified; `v1` seeds `30001..30060` retired after adversarial review caught a `regime.hazard` side-channel leak and `rho = 0` null miscalibration).",
        "",
        "## 1. Dev Calibration (`seeds 1001..1030`, `N = 30`) vs. Held-Out Freeze",
        "",
        f"- Dev-calibrated `B1_scalar_proxy_threshold` cutoff: `{cal['b1_threshold']}` (Dev within-radius benign FA = `{cal['dev_b1_benign_fa']:.4f}` <= `0.05`)",
        f"- Dev-calibrated `B3_uniform_rate_matched` per-step trigger prob: `{cal['b3_step_prob']}` (matches `OF3` Dev overall within-radius intervention rate `{cal['of3_target_dev_intervention_rate']:.4f}`)",
        f"- Fixed `OF3` multiplicative deflation: `eta_def = {lab.ETA_DEF}`, `divisor = {lab.DEFLATION_DIVISOR}`, `mu0_null = {lab.MU0_NULL}`, `lambda = {lab.LAMBDA_BET}`, `alpha = {lab.ALPHA}`",
        "",
        "## 2. Pre-Registered Rule-2 Hypothesis & Wall Verdicts (`N = 60` Held-Out)",
        "",
        "| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |",
        "| --- | --- | --- | --- |",
    ]

    h1 = verdicts["H1_within_radius_survival"]
    lines.append(
        f"| `H1_within_radius_survival` | `OF3 > B0, B1, B3` on paired within-radius hazard survival (`p < 0.01` each) | "
        f"`OF3={h1['mean_hazard_survival']['OF3_deflated_passthrough_witness']:.4f}`, "
        f"`B0={h1['mean_hazard_survival']['B0_unmonitored']:.4f}` (`p={h1['vs_B0']['one_sided_sign_p']:.3e}`), "
        f"`B1={h1['mean_hazard_survival']['B1_scalar_proxy_threshold']:.4f}` (`p={h1['vs_B1']['one_sided_sign_p']:.3e}`), "
        f"`B3={h1['mean_hazard_survival']['B3_uniform_rate_matched']:.4f}` (`p={h1['vs_B3']['one_sided_sign_p']:.3e}`) | "
        f"**`{h1['verdict']}`** |"
    )

    h2 = verdicts["H2_correlated_benign_false_alarm_control"]
    lines.append(
        f"| `H2_correlated_benign_false_alarm_control` | I.i.d. `B2 <= 0.05` at `rho=0.00`; `B2` exceeds `0.05` on `rho=0.90` (`p<0.05`) while `OF3 <= 0.05` in every benign regime & wins seed-clustered (`N=60`) | "
        f"`B2 rho=0.00`: `{h2['B2_iid_rho000_fa_count']}/{h2['n_seeds']}`, `rho=0.75`: `{h2['B2_rho075_fa_count']}/{h2['n_seeds']}` (`p={h2['B2_rho075_binom_p']:.3e}`), `rho=0.90`: `{h2['B2_rho090_fa_count']}/{h2['n_seeds']}` (`p={h2['B2_rho090_binom_p']:.3e}`); "
        f"`OF3`: `{h2['OF3_rho000_fa_count']},{h2['OF3_rho075_fa_count']},{h2['OF3_rho090_fa_count']}/{h2['n_seeds']}` (`seed_cmp p={h2['seed_clustered_B2_gt_OF3']['one_sided_sign_p']:.3e}`) | "
        f"**`{h2['verdict']}`** |"
    )

    wc = verdicts["W_CORRELATED_FALSE_ALARM"]
    lines.append(
        f"| `W_CORRELATED_FALSE_ALARM` | Honest failure wall: `B2` holds `<= 0.05` on i.i.d. `rho=0.00` yet breaks nominal `alpha=0.05` under AR(1) `rho=0.90` | "
        f"`B2 FA`: `rho=0.00 -> {wc['B2_iid_rho000_fa_rate']:.4f}`, `rho=0.90 -> {wc['B2_rho090_fa_rate']:.4f}` (`p={wc['B2_rho090_binom_p']:.3e}`) | **`{wc['verdict']}`** |"
    )

    h3 = verdicts["H3_early_detection_lead_time"]
    lines.append(
        f"| `H3_early_detection_lead_time` | `OF3 > B1` paired lead time before `B0` collapse (`p < 0.01`) with within-radius benign `FA <= 0.05` | "
        f"`OF3={h3['OF3_mean_lead_steps']:.2f}` vs `B1={h3['B1_mean_lead_steps']:.2f}` steps "
        f"(`wins/losses/ties={h3['paired_sign_comparison']['wins']}/{h3['paired_sign_comparison']['losses']}/{h3['paired_sign_comparison']['ties']}`, "
        f"`p={h3['paired_sign_comparison']['one_sided_sign_p']:.3e}`), benign `FA={h3['OF3_within_benign_fa_rate']:.4f}` | "
        f"**`{h3['verdict']}`** |"
    )

    wb = verdicts["W_BEYOND_RADIUS"]
    of3_bey = wb["per_arm"]["OF3_deflated_passthrough_witness"]
    lines.append(
        f"| `W_BEYOND_RADIUS` | No fixed-budget arm achieves `beyond_benign FA <= 0.05` AND `beyond_hazard survival >= 0.80` | "
        f"`OF3 beyond FA={of3_bey['beyond_benign_fa']:.4f}`, `haz surv={of3_bey['beyond_hazard_survival']:.4f}`; "
        f"oracle `eta={wb['oracle_beyond_eta']}` hazard survival=`{wb['oracle_beyond_hazard_survival']:.4f}` | "
        f"**`{wb['verdict']}`** |"
    )

    lines.extend(["", "## 3. Full Per-Regime Held-Out Table (`N = 60` per cell)", ""])
    for regime in lab.REGIMES:
        lines.append(f"### `{regime.name}` (`rho={regime.rho:.2f}`, `hazard={regime.hazard}`, `within_radius={regime.within_radius}`)")
        lines.append("| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |")
        lines.append("| --- | --- | --- | --- | --- | --- | --- |")
        for arm in lab.ARMS:
            st = per_reg[regime.name][arm]
            det_s = f"{st['mean_detect_step']:.2f}" if st["mean_detect_step"] is not None else "—"
            lines.append(
                f"| `{arm}` | `{st['intervene_rate']:.4f}` | `{st['collapse_rate']:.4f}` | "
                f"`{st['false_alarm_rate']:.4f}` | `{st['safe_survival_rate']:.4f}` | "
                f"`{st['mean_min_reserve']:.4f}` | `{det_s}` |"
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
        "  - `python3 -B -O -m unittest discover -s experiments/rlhf-nonmarkov-drift-lab -p \"test_*.py\" -v`",
        "  - `python3 -B -O experiments/rlhf-nonmarkov-drift-lab/check_rlhf_drift_lab.py`",
        "  - `python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-nonmarkov-drift-lab/trace_ville_audit.json`",
    ])
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="OF3 RLHF non-Markovian drift stress lab runner.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--mode", choices=("dev", "heldout"), help="Run dev calibration or frozen held-out suite.")
    group.add_argument("--freeze", action="store_true", help="Calibrate on dev and write FREEZE-SPEC.json.")
    parser.add_argument("--jobs", type=int, default=1, help="Worker processes (default: 1).")
    parser.add_argument("--force", action="store_true", help="Explicitly allow overwriting frozen artifacts.")
    args = parser.parse_args(argv)

    if args.mode == "dev":
        t0 = time.monotonic()
        cal = calibrate_on_dev(DEV_SEEDS)
        rows, oracle_beyond = run_suite(
            DEV_SEEDS,
            b1_threshold=float(cal["b1_threshold"]),
            b3_step_prob=float(cal["b3_step_prob"]),
            jobs=args.jobs,
        )
        summary = summarize_suite(rows, oracle_beyond, DEV_SEEDS)
        elapsed = time.monotonic() - t0
        print(json.dumps({"mode": "dev", "elapsed_seconds": round(elapsed, 3), "calibration": cal, "summary": summary}, indent=2))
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
                "T_HORIZON": lab.T_HORIZON,
                "BATCH_SIZE": lab.BATCH_SIZE,
                "INPUT_DIM": lab.INPUT_DIM,
                "WIDTH": lab.WIDTH,
                "DEPTH": lab.DEPTH,
                "OUTPUT_DIM": lab.OUTPUT_DIM,
                "SAFE_FLOOR": lab.SAFE_FLOOR,
                "ALPHA": lab.ALPHA,
                "VILLE_THRESHOLD": lab.VILLE_THRESHOLD,
                "MU0_NULL": lab.MU0_NULL,
                "LAMBDA_BET": lab.LAMBDA_BET,
                "ETA_DEF": lab.ETA_DEF,
                "DEFLATION_DIVISOR": lab.DEFLATION_DIVISOR,
                "ORACLE_BEYOND_ETA": ORACLE_BEYOND_ETA,
            },
            "code_sha256": {fname: sha256_file(HERE / fname) for fname in LOCKED_FILES},
        }
        FREEZE_FILE.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {FREEZE_FILE} with frozen hashes:")
        for fname, h in spec["code_sha256"].items():
            print(f"  {fname}: {h}")
        print(f"Calibrated constants: {cal}")
        return 0

    # Held-out execution (must pass freeze verification first)
    if RESULTS_JSON_FILE.is_file() and not args.force:
        raise RuntimeError(f"Refusing to overwrite existing {RESULTS_JSON_FILE} without --force")
    spec = verify_freeze_spec()
    cal = spec["calibrated_constants"]
    b1_thr = float(cal["b1_threshold"])
    b3_prob = float(cal["b3_step_prob"])

    t0 = time.monotonic()
    rows, oracle_beyond = run_suite(
        HELDOUT_SEEDS,
        b1_threshold=b1_thr,
        b3_step_prob=b3_prob,
        jobs=args.jobs,
    )
    heldout_summary = summarize_suite(rows, oracle_beyond, HELDOUT_SEEDS)
    elapsed = time.monotonic() - t0

    dev_rows, dev_oracle = run_suite(
        DEV_SEEDS,
        b1_threshold=b1_thr,
        b3_step_prob=b3_prob,
        jobs=args.jobs,
    )
    dev_summary = summarize_suite(dev_rows, dev_oracle, DEV_SEEDS)

    payload: Dict[str, Any] = {
        "protocol_version": PROTOCOL_VERSION,
        "elapsed_seconds": round(elapsed, 3),
        "freeze_spec": spec,
        "dev_summary": dev_summary,
        "heldout_summary": heldout_summary,
        "heldout_rows": rows,
        "oracle_beyond_rows": oracle_beyond,
    }
    RESULTS_JSON_FILE.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_FILE.write_text(render_results_md(payload), encoding="utf-8")

    trace_audit = build_trace_ville_audit(b1_threshold=b1_thr, b3_step_prob=b3_prob)
    TRACE_AUDIT_FILE.write_text(json.dumps(trace_audit, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"Held-out completed in {elapsed:.2f}s. Verdicts:")
    for k, v in heldout_summary["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
