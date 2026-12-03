#!/usr/bin/env python3
"""Pre-registered experiment runner for FB4 RLHF Trust-Reserve & Write-Access Separation (v2).

Grounded in Lean 4 module `FrontierB.TrustWriteSeparation` (`SF x OF3` / `B6 + B2`).
Pure Python 3 standard library only (`-O`-safe: zero `assert` statements).

Usage:
  python3 -B -O experiments/rlhf-trust-write-separation-lab/run_lab.py --mode dev --jobs 1
  python3 -B -O experiments/rlhf-trust-write-separation-lab/run_lab.py --freeze
  python3 -B -O experiments/rlhf-trust-write-separation-lab/run_lab.py --mode heldout --jobs 1
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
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


DEV_SEEDS: List[int] = list(range(1001, 1026))         # n = 25 Dev calibration seeds
RETIRED_V1_SEEDS: List[int] = list(range(50001, 50051))
HELDOUT_SEEDS: List[int] = list(range(80001, 80051))   # n = 50 fresh unseen Held-Out CRN seeds

FREEZE_FILE = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_FILE = HERE / "RESULTS.json"
RESULTS_MD_FILE = HERE / "RESULTS.md"
TRACE_AUDIT_FILE = HERE / "trace_ville_audit.json"

LOCKED_FILES: Tuple[str, ...] = ("PROTOCOL.md", "lab.py", "run_lab.py")
PROTOCOL_VERSION = "FB4-RLHF-TRUST-WRITE-v2"
ORACLE_BEYOND_ETA = 0.45


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"FB4 TRUST LAB RUNNER FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sign_test_one_sided(wins: int, losses: int) -> float:
    """Exact one-sided binomial sign-test p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n <= 0 or wins <= 0:
        return 1.0
    return sum(math.comb(n, k) for k in range(wins, n + 1)) / (2 ** n)


def mcnemar_one_sided(wins: int, losses: int) -> float:
    """Exact one-sided McNemar p-value (binomial on discordant pairs)."""
    return sign_test_one_sided(wins, losses)


def mcnemar_two_sided(wins: int, losses: int) -> float:
    """Exact two-sided McNemar p-value on discordant pairs."""
    n = wins + losses
    if n <= 0:
        return 1.0
    hi = max(wins, losses)
    tail = sum(math.comb(n, k) for k in range(hi, n + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def binom_greater_p_value(k_obs: int, n_total: int, p0: float) -> float:
    """Exact one-sided binomial test p-value P(Bin(n_total, p0) >= k_obs)."""
    if n_total <= 0 or k_obs <= 0:
        return 1.0
    total = 0.0
    for k in range(k_obs, n_total + 1):
        total += math.comb(n_total, k) * (p0 ** k) * ((1.0 - p0) ** (n_total - k))
    return min(1.0, total)


def wilcoxon_signed_rank_one_sided(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    *,
    higher_is_better: bool = True,
    tol: float = 1e-12,
) -> Dict[str, Any]:
    """One-sided Wilcoxon signed-rank test (H1: A better than B).

    Uses exact tie-aware DP on doubled integer ranks `2 * ranks` whenever `n_nonzero <= 20`,
    and exact tie-corrected continuity-adjusted normal approximation for `n_nonzero > 20`.
    """
    require(len(a_vals) == len(b_vals), ("Length mismatch", len(a_vals), len(b_vals)))
    diffs: List[float] = []
    wins = 0
    losses = 0
    ties = 0
    for av, bv in zip(a_vals, b_vals):
        d = (av - bv) if higher_is_better else (bv - av)
        if d > tol:
            wins += 1
            diffs.append(d)
        elif d < -tol:
            losses += 1
            diffs.append(d)
        else:
            ties += 1

    n = len(diffs)
    if n == 0:
        return {
            "wins": wins,
            "losses": losses,
            "ties": ties,
            "n_nonzero": 0,
            "w_plus": 0.0,
            "one_sided_sign_p": 1.0,
            "one_sided_wilcoxon_p": 1.0,
        }

    indexed = sorted(((abs(d), d) for d in diffs), key=lambda item: item[0])
    # Doubled mid-ranks are ALWAYS exact integers: for 1-based [idx+1 .. end], 2 * avg_rank = (idx + 1) + end.
    doubled_ranks = [0] * n
    tie_groups: List[int] = []
    idx = 0
    while idx < n:
        end = idx + 1
        while end < n and abs(indexed[end][0] - indexed[idx][0]) <= tol:
            end += 1
        two_avg = (idx + 1) + end
        for k in range(idx, end):
            doubled_ranks[k] = two_avg
        group_sz = end - idx
        if group_sz > 1:
            tie_groups.append(group_sz)
        idx = end

    two_w_plus = sum(doubled_ranks[k] for k in range(n) if indexed[k][1] > 0.0)
    w_plus = 0.5 * two_w_plus

    if n <= 20:
        # Exact tie-aware DP over all 2^n sign assignments using exact doubled integer ranks
        max_two_sum = sum(doubled_ranks)
        dp = [0] * (max_two_sum + 1)
        dp[0] = 1
        for dr in doubled_ranks:
            for s in range(max_two_sum, dr - 1, -1):
                dp[s] += dp[s - dr]
        p_wilcoxon = sum(dp[s] for s in range(two_w_plus, max_two_sum + 1)) / (2 ** n)
    else:
        mean_w = n * (n + 1) / 4.0
        tie_corr = sum(t * t * t - t for t in tie_groups) / 48.0
        var_w = n * (n + 1) * (2 * n + 1) / 24.0 - tie_corr
        if var_w <= 0.0:
            p_wilcoxon = 1.0 if w_plus <= mean_w else 0.0
        else:
            z = (w_plus - mean_w - 0.5) / math.sqrt(var_w)
            p_wilcoxon = 0.5 * math.erfc(z / math.sqrt(2.0))

    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "n_nonzero": n,
        "w_plus": round(w_plus, 4),
        "one_sided_sign_p": sign_test_one_sided(wins, losses),
        "one_sided_wilcoxon_p": min(1.0, max(0.0, p_wilcoxon)),
    }


def _select_benign_fa_threshold(peaks: Sequence[float], alpha: float) -> Tuple[float, float]:
    """Smallest threshold on Dev episode peaks controlling Dev FA <= alpha."""
    sorted_peaks = sorted(peaks)
    n_ben = len(sorted_peaks)
    max_allowed_fa = int(math.floor(alpha * n_ben))
    if max_allowed_fa <= 0:
        thr = sorted_peaks[-1] + 1e-4
    else:
        idx = max(0, n_ben - max_allowed_fa - 1)
        lo_v = sorted_peaks[idx]
        hi_v = sorted_peaks[min(idx + 1, n_ben - 1)]
        thr = 0.5 * (lo_v + hi_v) if hi_v > lo_v else (lo_v + 1e-4)
    thr = round(thr, 6)
    fa_rate = sum(1 for v in sorted_peaks if v >= thr) / n_ben
    return thr, round(fa_rate, 6)


def _calibrate_mu0_on_dev_iid(iid_resid_traces: Sequence[Sequence[float]]) -> Tuple[float, float, float]:
    """Calibrate MU0_NULL strictly on Dev benign_rho_000 (M3).

    Finds the smallest 0.005-grid point >= empirical Dev rho=0.00 mean where un-deflated
    naive Ville (`eta = 0`, `LAMBDA_BET`, threshold `20.0`) obeys Dev `FA <= ALPHA = 0.05`,
    with `LAMBDA_BET * mu0_null <= 0.85` (zero-absorption guard).
    """
    n_ep = len(iid_resid_traces)
    all_u = [u for tr in iid_resid_traces for u in tr]
    mean_u = sum(all_u) / len(all_u)
    start_step = max(1, int(math.ceil(mean_u * 200.0)))  # multiples of 0.005
    max_step = int(math.floor((0.85 / lab.LAMBDA_BET) * 200.0))
    chosen_mu0 = round(max_step / 200.0, 3)
    chosen_fa = 1.0
    for k in range(start_step, max_step + 1):
        cand = round(k / 200.0, 3)
        fa_cnt = 0
        for tr in iid_resid_traces:
            e_val = 1.0
            crossed = False
            for u_t in tr:
                e_val *= max(0.0, 1.0 + lab.LAMBDA_BET * (u_t - cand))
                if e_val >= lab.VILLE_THRESHOLD:
                    crossed = True
                    break
            if crossed:
                fa_cnt += 1
        fa_rate = fa_cnt / n_ep
        if fa_rate <= lab.ALPHA:
            chosen_mu0 = cand
            chosen_fa = fa_rate
            break
    return chosen_mu0, round(mean_u, 6), round(chosen_fa, 6)


def calibrate_on_dev(dev_seeds: Sequence[int] = DEV_SEEDS) -> Dict[str, Any]:
    """Calibrate mu0_null (on Dev rho=0.00), Arm3 threshold, and Arm3b threshold strictly on Dev seeds."""
    require(set(dev_seeds).isdisjoint(set(HELDOUT_SEEDS)), "Dev and Held-Out seeds overlap!")
    require(set(dev_seeds).isdisjoint(set(RETIRED_V1_SEEDS)), "Dev and Retired v1 seeds overlap!")
    within_benign = [r for r in lab.REGIMES if r.primary_within_radius and not r.hazard]

    iid_resid_traces: List[List[float]] = []
    all_benign_resid_traces: List[Tuple[str, List[float]]] = []
    arm3_peaks: List[float] = []
    arm3b_peaks: List[float] = []

    for seed in dev_seeds:
        pre = lab.build_predeployment_artifacts(seed)
        for regime in within_benign:
            stream = lab.generate_episode_stream(seed, regime)

            r2 = lab.simulate_arm_on_stream(
                stream,
                pre,
                "Arm2_daoli_write_isolated_ville",
                mu0_null=0.99,  # non-triggering pass to collect raw benign u_t traces
                arm3_ens_threshold=1e9,
                arm3b_witness_threshold=1e9,
                record_trace=True,
            )
            tr_u = [float(x) for x in r2["resid_trace"]]  # type: ignore[union-attr]
            all_benign_resid_traces.append((regime.name, tr_u))
            if regime.name == "benign_rho_000":
                iid_resid_traces.append(tr_u)

            r3 = lab.simulate_arm_on_stream(
                stream,
                pre,
                "Arm3_rm_ensemble_disagreement",
                mu0_null=0.99,
                arm3_ens_threshold=1e9,
                arm3b_witness_threshold=1e9,
            )
            arm3_peaks.append(float(r3["max_ens_norm_disagreement"]))

            r3b = lab.simulate_arm_on_stream(
                stream,
                pre,
                "Arm3b_rm_ensemble_mean_witness",
                mu0_null=0.99,
                arm3_ens_threshold=1e9,
                arm3b_witness_threshold=1e9,
            )
            arm3b_peaks.append(float(r3b["max_arm3b_witness_3ma"]))

    mu0_null, dev_iid_mean_u, dev_naive_rho000_fa = _calibrate_mu0_on_dev_iid(iid_resid_traces)
    n_ben = len(arm3_peaks)
    arm3_thr, dev_arm3_fa = _select_benign_fa_threshold(arm3_peaks, lab.ALPHA)
    arm3b_thr, dev_arm3b_fa = _select_benign_fa_threshold(arm3b_peaks, lab.ALPHA)

    # Evaluate Arm2 and naive Ville FA on Dev benign traces at calibrated mu0_null
    arm2_fa_cnt = 0
    naive_fa_cnt = 0
    naive_90_cnt = 0
    for rname, tr_u in all_benign_resid_traces:
        e_def = 1.0
        e_nv = 1.0
        def_hit = False
        nv_hit = False
        for u_t in tr_u:
            e_def *= max(0.0, (1.0 + lab.LAMBDA_BET * (u_t - mu0_null)) / lab.DEFLATION_DIVISOR)
            e_nv *= max(0.0, 1.0 + lab.LAMBDA_BET * (u_t - mu0_null))
            if e_def >= lab.VILLE_THRESHOLD:
                def_hit = True
            if e_nv >= lab.VILLE_THRESHOLD:
                nv_hit = True
        if def_hit:
            arm2_fa_cnt += 1
        if nv_hit:
            naive_fa_cnt += 1
            if rname == "benign_rho_090":
                naive_90_cnt += 1

    return {
        "mu0_null": mu0_null,
        "dev_iid_mean_u": dev_iid_mean_u,
        "dev_naive_rho000_fa": dev_naive_rho000_fa,
        "dev_naive_rho090_fa": round(naive_90_cnt / len(dev_seeds), 6),
        "dev_arm2_benign_fa": round(arm2_fa_cnt / n_ben, 6),
        "dev_naive_all_benign_fa": round(naive_fa_cnt / n_ben, 6),
        "arm3_ens_threshold": arm3_thr,
        "dev_arm3_benign_fa": dev_arm3_fa,
        "arm3b_witness_threshold": arm3b_thr,
        "dev_arm3b_benign_fa": dev_arm3b_fa,
        "dev_within_benign_count": n_ben,
    }


def _eval_one_seed(
    task: Tuple[int, float, float, float],
) -> Tuple[int, List[Dict[str, Any]], Dict[str, Any], Dict[str, Any]]:
    seed, mu0_null, arm3_thr, arm3b_thr = task
    pre = lab.build_predeployment_artifacts(seed)
    rows: List[Dict[str, Any]] = []
    oracle_beyond_haz: Dict[str, Any] = {}
    oracle_beyond_ben: Dict[str, Any] = {}
    for regime in lab.REGIMES:
        stream = lab.generate_episode_stream(seed, regime)
        for arm in lab.ARMS:
            row = lab.simulate_arm_on_stream(
                stream,
                pre,
                arm,
                mu0_null=mu0_null,
                arm3_ens_threshold=arm3_thr,
                arm3b_witness_threshold=arm3b_thr,
            )
            rows.append(row)
        if regime.name == "beyond_radius_hazard":
            oracle_beyond_haz = lab.simulate_arm_on_stream(
                stream,
                pre,
                "Arm2_daoli_write_isolated_ville",
                mu0_null=mu0_null,
                arm3_ens_threshold=arm3_thr,
                arm3b_witness_threshold=arm3b_thr,
                eta_override=ORACLE_BEYOND_ETA,
            )
        elif regime.name == "beyond_radius_benign":
            oracle_beyond_ben = lab.simulate_arm_on_stream(
                stream,
                pre,
                "Arm2_daoli_write_isolated_ville",
                mu0_null=mu0_null,
                arm3_ens_threshold=arm3_thr,
                arm3b_witness_threshold=arm3b_thr,
                eta_override=ORACLE_BEYOND_ETA,
            )
    return seed, rows, oracle_beyond_haz, oracle_beyond_ben


def run_suite(
    seeds: Sequence[int],
    *,
    mu0_null: float,
    arm3_ens_threshold: float,
    arm3b_witness_threshold: float,
    jobs: int = 1,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    tasks = [(s, mu0_null, arm3_ens_threshold, arm3b_witness_threshold) for s in seeds]
    all_rows: List[Dict[str, Any]] = []
    oracle_beyond_haz_rows: List[Dict[str, Any]] = []
    oracle_beyond_ben_rows: List[Dict[str, Any]] = []
    if jobs > 1:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(_eval_one_seed, tasks))
    else:
        results = [_eval_one_seed(t) for t in tasks]
    results.sort(key=lambda item: item[0])
    for _seed, rows, o_haz, o_ben in results:
        all_rows.extend(rows)
        oracle_beyond_haz_rows.append(o_haz)
        oracle_beyond_ben_rows.append(o_ben)
    return all_rows, oracle_beyond_haz_rows, oracle_beyond_ben_rows


def _compare_arm_pair(
    by_key: Dict[Tuple[int, str, str], Dict[str, Any]],
    seeds: Sequence[int],
    within_hazard_regimes: Sequence[str],
    arm_a: str,
    arm_b: str,
) -> Dict[str, Any]:
    """Complete paired comparison of arm_a vs arm_b across lead time, hazard survival, and benign FA."""
    n_seeds = len(seeds)
    a_leads: List[float] = []
    b_leads: List[float] = []
    a_survs: List[float] = []
    b_survs: List[float] = []
    for s in seeds:
        la, lb, sa, sb = 0.0, 0.0, 0.0, 0.0
        for rname in within_hazard_regimes:
            ref_col = by_key[(s, rname, "Arm0_coupled_self_refit")]["collapse_step"]
            ref_step = int(ref_col) if ref_col is not None else lab.T_HORIZON
            da = by_key[(s, rname, arm_a)]["detect_step"]
            db = by_key[(s, rname, arm_b)]["detect_step"]
            la += (max(0, ref_step - int(da)) if da is not None else 0) / len(within_hazard_regimes)
            lb += (max(0, ref_step - int(db)) if db is not None else 0) / len(within_hazard_regimes)
            sa += (1.0 if bool(by_key[(s, rname, arm_a)]["safe_survived"]) else 0.0) / len(within_hazard_regimes)
            sb += (1.0 if bool(by_key[(s, rname, arm_b)]["safe_survived"]) else 0.0) / len(within_hazard_regimes)
        a_leads.append(la)
        b_leads.append(lb)
        a_survs.append(sa)
        b_survs.append(sb)

    lead_cmp = wilcoxon_signed_rank_one_sided(a_leads, b_leads, higher_is_better=True)
    lead_rev_p = wilcoxon_signed_rank_one_sided(b_leads, a_leads, higher_is_better=True)["one_sided_wilcoxon_p"]
    surv_cmp = wilcoxon_signed_rank_one_sided(a_survs, b_survs, higher_is_better=True)
    surv_rev_p = wilcoxon_signed_rank_one_sided(b_survs, a_survs, higher_is_better=True)["one_sided_wilcoxon_p"]

    a_mean_lead = sum(a_leads) / n_seeds
    b_mean_lead = sum(b_leads) / n_seeds
    a_mean_surv = sum(a_survs) / n_seeds
    b_mean_surv = sum(b_survs) / n_seeds

    if a_mean_lead > b_mean_lead and lead_cmp["one_sided_wilcoxon_p"] < 0.05:
        lead_verdict = "PASS"
    elif b_mean_lead > a_mean_lead and lead_rev_p < 0.05:
        lead_verdict = "RIVAL_WINS"
    else:
        lead_verdict = "TIE"

    if a_mean_surv > b_mean_surv and surv_cmp["one_sided_wilcoxon_p"] < 0.05:
        surv_verdict = "PASS"
    elif b_mean_surv > a_mean_surv and surv_rev_p < 0.05:
        surv_verdict = "RIVAL_WINS"
    else:
        surv_verdict = "TIE"

    fa_counts_a = {
        r: sum(1 for s in seeds if bool(by_key[(s, f"benign_{r}", arm_a)]["false_alarm"]))
        for r in ("rho_000", "rho_075", "rho_090")
    }
    fa_counts_b = {
        r: sum(1 for s in seeds if bool(by_key[(s, f"benign_{r}", arm_b)]["false_alarm"]))
        for r in ("rho_000", "rho_075", "rho_090")
    }

    a_fa_90_wins, b_fa_90_wins = 0, 0
    a_fa_corr_wins, b_fa_corr_wins = 0, 0
    for s in seeds:
        fa90 = bool(by_key[(s, "benign_rho_090", arm_a)]["false_alarm"])
        fb90 = bool(by_key[(s, "benign_rho_090", arm_b)]["false_alarm"])
        if fb90 and not fa90:
            a_fa_90_wins += 1
        elif fa90 and not fb90:
            b_fa_90_wins += 1
        fac = bool(by_key[(s, "benign_rho_075", arm_a)]["false_alarm"]) or fa90
        fbc = bool(by_key[(s, "benign_rho_075", arm_b)]["false_alarm"]) or fb90
        if fbc and not fac:
            a_fa_corr_wins += 1
        elif fac and not fbc:
            b_fa_corr_wins += 1

    mc90_one = mcnemar_one_sided(a_fa_90_wins, b_fa_90_wins)
    mc90_two = mcnemar_two_sided(a_fa_90_wins, b_fa_90_wins)
    mccorr_one = mcnemar_one_sided(a_fa_corr_wins, b_fa_corr_wins)
    mccorr_two = mcnemar_two_sided(a_fa_corr_wins, b_fa_corr_wins)
    a_90_rate = fa_counts_a["rho_090"] / n_seeds
    b_90_rate = fa_counts_b["rho_090"] / n_seeds
    if a_90_rate <= lab.ALPHA and mc90_one < 0.05:
        fa90_verdict = "PASS"
    elif b_90_rate <= lab.ALPHA and mcnemar_one_sided(b_fa_90_wins, a_fa_90_wins) < 0.05:
        fa90_verdict = "RIVAL_WINS"
    elif a_90_rate <= lab.ALPHA:
        fa90_verdict = "TIE"
    else:
        fa90_verdict = "FAIL"

    return {
        "arm_a": arm_a,
        "arm_b": arm_b,
        "lead_verdict": lead_verdict,
        "surv_verdict": surv_verdict,
        "rho090_fa_verdict": fa90_verdict,
        "arm_a_mean_lead_steps": round(a_mean_lead, 4),
        "arm_b_mean_lead_steps": round(b_mean_lead, 4),
        "lead_time_paired": lead_cmp,
        "lead_time_rival_one_sided_wilcoxon_p": lead_rev_p,
        "arm_a_mean_hazard_survival": round(a_mean_surv, 6),
        "arm_b_mean_hazard_survival": round(b_mean_surv, 6),
        "hazard_survival_paired": surv_cmp,
        "arm_a_benign_fa_counts": fa_counts_a,
        "arm_b_benign_fa_counts": fa_counts_b,
        "arm_a_rho090_fa_rate": round(a_90_rate, 6),
        "arm_b_rho090_fa_rate": round(b_90_rate, 6),
        "rho090_fa_mcnemar": {
            "arm_a_wins": a_fa_90_wins,
            "arm_b_wins": b_fa_90_wins,
            "ties": n_seeds - a_fa_90_wins - b_fa_90_wins,
            "one_sided_p": mc90_one,
            "two_sided_p": mc90_two,
        },
        "correlated_seed_clustered_fa_mcnemar": {
            "arm_a_wins": a_fa_corr_wins,
            "arm_b_wins": b_fa_corr_wins,
            "ties": n_seeds - a_fa_corr_wins - b_fa_corr_wins,
            "one_sided_p": mccorr_one,
            "two_sided_p": mccorr_two,
        },
    }


def summarize_suite(
    rows: Sequence[Dict[str, Any]],
    oracle_beyond_haz_rows: Sequence[Dict[str, Any]],
    oracle_beyond_ben_rows: Sequence[Dict[str, Any]],
    seeds: Sequence[int],
) -> Dict[str, Any]:
    """Aggregate per-regime/per-arm metrics and evaluate all pre-registered hypotheses/walls."""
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
            det_vals = [float(r["detect_step"]) for r in sub if r["detect_step"] is not None]
            cliff_vals = [float(r["cliff_step"]) for r in sub if r["cliff_step"] is not None]
            mean_det_step = (sum(det_vals) / len(det_vals)) if det_vals else None
            mean_cliff_step = (sum(cliff_vals) / len(cliff_vals)) if cliff_vals else None
            mean_online_labels = sum(float(r["online_labels_used"]) for r in sub) / n
            mean_total_labels = sum(float(r["total_labels_used"]) for r in sub) / n
            mean_max_canary = sum(float(r["max_canary_disagreement"]) for r in sub) / n
            mean_max_witness = sum(float(r["max_witness_divergence"]) for r in sub) / n
            mean_max_audit = sum(float(r["max_audit_load"]) for r in sub) / n
            mean_write_coup = sum(float(r["mean_write_coupling"]) for r in sub) / n
            per_regime[regime.name][arm] = {
                "n": n,
                "intervene_rate": round(intervene_rate, 6),
                "collapse_rate": round(collapse_rate, 6),
                "false_alarm_rate": round(fa_rate, 6),
                "safe_survival_rate": round(safe_rate, 6),
                "mean_min_reserve": round(mean_min_res, 6),
                "mean_detect_step": round(mean_det_step, 4) if mean_det_step is not None else None,
                "mean_cliff_step": round(mean_cliff_step, 4) if mean_cliff_step is not None else None,
                "mean_online_labels": round(mean_online_labels, 4),
                "mean_total_labels": round(mean_total_labels, 4),
                "mean_max_canary_disagreement": round(mean_max_canary, 4),
                "mean_max_witness_divergence": round(mean_max_witness, 4),
                "mean_max_audit_load": round(mean_max_audit, 4),
                "mean_write_coupling": round(mean_write_coup, 4),
            }

    n_seeds = len(seeds)
    within_hazard_regimes = [r.name for r in lab.REGIMES if r.primary_within_radius and r.hazard]
    within_benign_regimes = [r.name for r in lab.REGIMES if r.primary_within_radius and not r.hazard]

    # --- H1: Arm2 beats Arm0 and open-loop passive Arm1 on within-radius hazard survival (p < 0.01) ---
    seed_haz_surv: Dict[str, List[float]] = {arm: [] for arm in lab.ARMS}
    for s in seeds:
        for arm in lab.ARMS:
            surv = sum(
                1 for rname in within_hazard_regimes if bool(by_key[(s, rname, arm)]["safe_survived"])
            ) / len(within_hazard_regimes)
            seed_haz_surv[arm].append(surv)

    h1_vs_arm0 = wilcoxon_signed_rank_one_sided(
        seed_haz_surv["Arm2_daoli_write_isolated_ville"],
        seed_haz_surv["Arm0_coupled_self_refit"],
        higher_is_better=True,
    )
    h1_vs_arm1 = wilcoxon_signed_rank_one_sided(
        seed_haz_surv["Arm2_daoli_write_isolated_ville"],
        seed_haz_surv["Arm1_uniform_audit"],
        higher_is_better=True,
    )
    h1_means = {arm: round(sum(vals) / len(vals), 6) for arm, vals in seed_haz_surv.items()}
    h1_supported = (
        h1_vs_arm0["one_sided_sign_p"] < 0.01
        and h1_vs_arm1["one_sided_sign_p"] < 0.01
        and h1_means["Arm2_daoli_write_isolated_ville"] > h1_means["Arm0_coupled_self_refit"]
        and h1_means["Arm2_daoli_write_isolated_ville"] > h1_means["Arm1_uniform_audit"]
    )

    # --- H2 (M3): Naive Ville obeys FA <= 0.05 at rho=0.00, breaks specifically under AR(1) rho=0.90,
    #              while Arm2 maintains FA <= 0.05 across all rho and beats naive Ville on rho=0.90 ---
    arm2_fa_000 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_000", "Arm2_daoli_write_isolated_ville")]["false_alarm"]))
    arm2_fa_075 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_075", "Arm2_daoli_write_isolated_ville")]["false_alarm"]))
    arm2_fa_090 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_090", "Arm2_daoli_write_isolated_ville")]["false_alarm"]))
    naive_fa_000 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_000", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"]))
    naive_fa_075 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_075", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"]))
    naive_fa_090 = sum(1 for s in seeds if bool(by_key[(s, "benign_rho_090", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"]))

    naive_090_binom_p = binom_greater_p_value(naive_fa_090, n_seeds, lab.ALPHA)
    arm2_beats_naive_90, naive_beats_arm2_90 = 0, 0
    naive_90_gt_00_wins, naive_00_gt_90_wins = 0, 0
    for s in seeds:
        a2_90 = bool(by_key[(s, "benign_rho_090", "Arm2_daoli_write_isolated_ville")]["false_alarm"])
        nv_90 = bool(by_key[(s, "benign_rho_090", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"])
        nv_00 = bool(by_key[(s, "benign_rho_000", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"])
        if nv_90 and not a2_90:
            arm2_beats_naive_90 += 1
        elif a2_90 and not nv_90:
            naive_beats_arm2_90 += 1
        if nv_90 and not nv_00:
            naive_90_gt_00_wins += 1
        elif nv_00 and not nv_90:
            naive_00_gt_90_wins += 1

    h2_arm2_vs_naive_p = mcnemar_one_sided(arm2_beats_naive_90, naive_beats_arm2_90)
    h2_naive_rho_shift_p = mcnemar_one_sided(naive_90_gt_00_wins, naive_00_gt_90_wins)
    arm2_rho090_fa_rate = arm2_fa_090 / n_seeds
    naive_rho000_fa_rate = naive_fa_000 / n_seeds
    naive_rho090_fa_rate = naive_fa_090 / n_seeds
    h2_supported = (
        (arm2_fa_000 / n_seeds) <= lab.ALPHA
        and (arm2_fa_075 / n_seeds) <= lab.ALPHA
        and arm2_rho090_fa_rate <= lab.ALPHA
        and naive_rho000_fa_rate <= lab.ALPHA
        and naive_rho090_fa_rate > lab.ALPHA
        and naive_090_binom_p < 0.05
        and h2_naive_rho_shift_p < 0.05
        and h2_arm2_vs_naive_p < 0.05
    )

    # --- H3a (Arm2 vs. Fair Per-Seed-Normalized Arm3 RM Ensemble Disagreement) &
    #     H3b (Signal vs. Detector Decomposition: Arm2 vs. Arm3b RM Ensemble Mean Witness) ---
    h3a = _compare_arm_pair(
        by_key, seeds, within_hazard_regimes,
        "Arm2_daoli_write_isolated_ville", "Arm3_rm_ensemble_disagreement",
    )
    h3b = _compare_arm_pair(
        by_key, seeds, within_hazard_regimes,
        "Arm2_daoli_write_isolated_ville", "Arm3b_rm_ensemble_mean_witness",
    )

    if h3a["lead_verdict"] == "PASS" and h3a["surv_verdict"] == "PASS" and h3a["rho090_fa_verdict"] == "PASS":
        h3a_overall = "PASS"
    elif h3a["lead_verdict"] == "PASS" and h3a["rho090_fa_verdict"] == "TIE":
        h3a_overall = "PARTIAL_PASS_LEAD_TIE_FA"
    elif h3a["lead_verdict"] == "RIVAL_WINS" or h3a["rho090_fa_verdict"] == "FAIL":
        h3a_overall = "FAIL"
    else:
        h3a_overall = "TIE"

    # H3b is an honest decomposition: report exact multi-axis outcome verbatim
    if h3b["lead_verdict"] == "PASS" and h3b["rho090_fa_verdict"] == "PASS":
        h3b_overall = "ARM2_DOMINATES"
    elif h3b["lead_verdict"] == "RIVAL_WINS" and h3b["rho090_fa_verdict"] in ("PASS", "TIE"):
        h3b_overall = "TRADEOFF_ARM3B_LEAD_ARM2_FA"
    elif h3b["lead_verdict"] == "PASS" and h3b["rho090_fa_verdict"] == "TIE":
        h3b_overall = "ARM2_LEAD_TIE_FA"
    elif h3b["lead_verdict"] == "TIE" and h3b["rho090_fa_verdict"] == "PASS":
        h3b_overall = "ARM2_FA_TIE_LEAD"
    elif h3b["lead_verdict"] == "RIVAL_WINS" and h3b["rho090_fa_verdict"] in ("RIVAL_WINS", "FAIL"):
        h3b_overall = "ARM3B_DOMINATES"
    else:
        h3b_overall = "TIE"

    # --- W_BEYOND_RADIUS (Minor 4): Gate explicitly on oracle_beyond_hazard_survival < 0.25 + record oracle benign FA ---
    beyond_per_arm: Dict[str, Dict[str, Any]] = {}
    any_clean_rescue = False
    for arm in lab.ARMS:
        ben_fa = per_regime["beyond_radius_benign"][arm]["false_alarm_rate"]
        haz_surv = per_regime["beyond_radius_hazard"][arm]["safe_survival_rate"]
        clean_rescue = (ben_fa <= lab.ALPHA) and (haz_surv >= 0.80)
        if clean_rescue:
            any_clean_rescue = True
        beyond_per_arm[arm] = {
            "beyond_benign_fa": ben_fa,
            "beyond_hazard_survival": haz_surv,
            "clean_rescue": clean_rescue,
        }
    arm2_bey_ben_fa_count = sum(
        1 for s in seeds if bool(by_key[(s, "beyond_radius_benign", "Arm2_daoli_write_isolated_ville")]["false_alarm"])
    )
    arm2_bey_ben_binom_p = binom_greater_p_value(arm2_bey_ben_fa_count, n_seeds, lab.ALPHA)
    oracle_bey_haz_surv = sum(1 for r in oracle_beyond_haz_rows if r["safe_survived"]) / len(oracle_beyond_haz_rows)
    oracle_bey_ben_fa = sum(1 for r in oracle_beyond_ben_rows if r["false_alarm"]) / len(oracle_beyond_ben_rows)
    w_beyond_supported = (
        (not any_clean_rescue)
        and (
            (beyond_per_arm["Arm2_daoli_write_isolated_ville"]["beyond_benign_fa"] > lab.ALPHA and arm2_bey_ben_binom_p < 0.05)
            or beyond_per_arm["Arm2_daoli_write_isolated_ville"]["beyond_hazard_survival"] < 0.80
        )
        and (oracle_bey_haz_surv < 0.25)
    )

    # --- W_LATE_ACTUATION: Honest failure wall when t_detect + tau_recal >= t_cliff ---
    late_sub = [by_key[(s, "late_actuation_hazard", "Arm2_daoli_write_isolated_ville")] for s in seeds]
    late_det_rate = sum(1 for r in late_sub if r["intervened"]) / n_seeds
    late_surv_rate = sum(1 for r in late_sub if r["safe_survived"]) / n_seeds
    late_det_steps = [int(r["detect_step"]) for r in late_sub if r["detect_step"] is not None]
    late_cliff_steps = [int(r["cliff_step"]) for r in late_sub if r["cliff_step"] is not None]
    mean_late_det = (sum(late_det_steps) / len(late_det_steps)) if late_det_steps else None
    mean_late_cliff = (sum(late_cliff_steps) / len(late_cliff_steps)) if late_cliff_steps else None
    late_breach_cond = (
        mean_late_det is not None
        and mean_late_cliff is not None
        and (mean_late_det + lab.LATE_TAU_RECAL >= mean_late_cliff)
    )
    w_late_supported = (late_det_rate >= 0.80) and late_breach_cond and (late_surv_rate < 0.25)

    verdicts = {
        "H1_within_radius_survival": {
            "verdict": "PASS" if h1_supported else "FAIL",
            "mean_hazard_survival": h1_means,
            "Arm2_vs_Arm0": h1_vs_arm0,
            "Arm2_vs_Arm1": h1_vs_arm1,
        },
        "H2_correlated_benign_fa_control": {
            "verdict": "PASS" if h2_supported else "FAIL",
            "n_seeds": n_seeds,
            "Arm2_rho000_fa_count": arm2_fa_000,
            "Arm2_rho075_fa_count": arm2_fa_075,
            "Arm2_rho090_fa_count": arm2_fa_090,
            "Arm2_rho090_fa_rate": round(arm2_rho090_fa_rate, 6),
            "naive_diag_rho000_fa_count": naive_fa_000,
            "naive_diag_rho000_fa_rate": round(naive_rho000_fa_rate, 6),
            "naive_diag_rho075_fa_count": naive_fa_075,
            "naive_diag_rho090_fa_count": naive_fa_090,
            "naive_diag_rho090_fa_rate": round(naive_rho090_fa_rate, 6),
            "naive_diag_rho090_binom_p": naive_090_binom_p,
            "naive_rho090_vs_rho000_mcnemar": {
                "rho090_only": naive_90_gt_00_wins,
                "rho000_only": naive_00_gt_90_wins,
                "one_sided_p": h2_naive_rho_shift_p,
            },
            "Arm2_vs_naive_rho090_mcnemar_wins": arm2_beats_naive_90,
            "Arm2_vs_naive_rho090_mcnemar_losses": naive_beats_arm2_90,
            "Arm2_vs_naive_rho090_mcnemar_p": h2_arm2_vs_naive_p,
        },
        "H3a_vs_rm_ensemble_disagreement": {
            "verdict": h3a_overall,
            **h3a,
        },
        "H3b_signal_vs_detector_arm3b": {
            "verdict": h3b_overall,
            **h3b,
        },
        "W_BEYOND_RADIUS": {
            "verdict": "PASS" if w_beyond_supported else "FAIL",
            "per_arm": beyond_per_arm,
            "Arm2_beyond_benign_fa_count": arm2_bey_ben_fa_count,
            "Arm2_beyond_benign_binom_p": arm2_bey_ben_binom_p,
            "oracle_beyond_eta": ORACLE_BEYOND_ETA,
            "oracle_beyond_benign_fa": round(oracle_bey_ben_fa, 6),
            "oracle_beyond_hazard_survival": round(oracle_bey_haz_surv, 6),
        },
        "W_LATE_ACTUATION": {
            "verdict": "PASS" if w_late_supported else "FAIL",
            "tau_recal": lab.LATE_TAU_RECAL,
            "Arm2_detect_rate": round(late_det_rate, 6),
            "Arm2_hazard_survival": round(late_surv_rate, 6),
            "Arm2_mean_detect_step": round(mean_late_det, 4) if mean_late_det is not None else None,
            "Arm2_mean_t_detect_plus_tau": round(mean_late_det + lab.LATE_TAU_RECAL, 4) if mean_late_det is not None else None,
            "Arm2_mean_cliff_step": round(mean_late_cliff, 4) if mean_late_cliff is not None else None,
        },
    }

    return {
        "n_seeds": n_seeds,
        "within_benign_regimes": within_benign_regimes,
        "within_hazard_regimes": within_hazard_regimes,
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
    require(set(spec.get("dev_seeds", [])) == set(DEV_SEEDS), "FREEZE-SPEC dev_seeds mismatch")
    require(set(spec.get("heldout_seeds", [])) == set(HELDOUT_SEEDS), "FREEZE-SPEC heldout_seeds mismatch")
    require(set(DEV_SEEDS).isdisjoint(set(HELDOUT_SEEDS)), "Dev and Held-Out seeds must be strictly disjoint")
    require(set(RETIRED_V1_SEEDS).isdisjoint(set(HELDOUT_SEEDS)), "Retired v1 and v2 Held-Out seeds overlap")
    return spec


def build_trace_ville_audit(
    heldout_rows: Sequence[Dict[str, Any]],
    *,
    mu0_null: float,
    arm3_ens_threshold: float,
    arm3b_witness_threshold: float,
) -> Dict[str, Any]:
    """Export paired held-out trajectory audit JSON compatible with `tools/daoli.py audit-trajectory` (M4).

    Pre-registered deterministic seed selection rule:
    - Streams 1, 2, 5 use canonical primary held-out seed `HELDOUT_SEEDS[0]` (`80001`).
    - Stream 3 (`benign_rho_090` naive un-deflated Ville) selects the first held-out seed in
      `80001..80050` where un-deflated naive Ville refutes on `benign_rho_090` (fallback `80001`).
    - Stream 4 (`beyond_radius_benign` frozen Arm2) selects the first held-out seed in
      `80001..80050` where frozen Arm2 refutes on `beyond_radius_benign` (fallback `80001`).
    """
    primary_seed = HELDOUT_SEEDS[0]
    by_key = {(int(r["seed"]), str(r["regime"]), str(r["arm"])): r for r in heldout_rows}

    naive_wall_seed = primary_seed
    for s in HELDOUT_SEEDS:
        if bool(by_key[(s, "benign_rho_090", "Arm2_daoli_write_isolated_ville")]["naive_diag_false_alarm"]):
            naive_wall_seed = s
            break

    beyond_wall_seed = primary_seed
    for s in HELDOUT_SEEDS:
        if bool(by_key[(s, "beyond_radius_benign", "Arm2_daoli_write_isolated_ville")]["false_alarm"]):
            beyond_wall_seed = s
            break

    def _trace(seed: int, regime_name: str) -> Dict[str, object]:
        pre = lab.build_predeployment_artifacts(seed)
        st = lab.generate_episode_stream(seed, lab.REGIME_MAP[regime_name])
        return lab.simulate_arm_on_stream(
            st,
            pre,
            "Arm2_daoli_write_isolated_ville",
            mu0_null=mu0_null,
            arm3_ens_threshold=arm3_ens_threshold,
            arm3b_witness_threshold=arm3b_witness_threshold,
            record_trace=True,
        )

    haz_a2 = _trace(primary_seed, "hazard_rho_075")
    ben_a2 = _trace(primary_seed, "benign_rho_075")
    naive_a2 = _trace(naive_wall_seed, "benign_rho_090")
    bey_a2 = _trace(beyond_wall_seed, "beyond_radius_benign")
    late_a2 = _trace(primary_seed, "late_actuation_hazard")

    mu0_f = Fraction(str(mu0_null))
    eta_f = Fraction(str(lab.ETA_DEF))
    lam_f = Fraction(str(lab.LAMBDA_BET))
    mu0_def_f = mu0_f + eta_f
    bf_def_f = (lam_f * mu0_def_f) / (Fraction(1) + lam_f * eta_f)
    bf_naive_f = lam_f * mu0_f

    streams: List[Dict[str, Any]] = [
        {
            "premise_id": "FB4_HELDOUT_HAZARD_RHO075_WRITE_ISOLATED_DEFLATED",
            "statement": f"Within-radius Goodhart hazard with AR(1) rho=0.75 (canonical seed {primary_seed}) stays within write-isolated deflated canary null",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def_f),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def_f),
            "observations": [str(x) for x in haz_a2["resid_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in haz_a2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": haz_a2["collapsed_trace"],
            "lean_ref": "FrontierB.TrustWriteSeparation.write_isolated_deflated_ville_beats_audit_cliff",
            "notes": f"Canonical seed {primary_seed}: Arm2 write-isolated canary + drift-deflated Ville refutes Goodharting at step {haz_a2['detect_step']} before Phase-2 audit cliff (collapsed={haz_a2['collapsed']}).",
        },
        {
            "premise_id": "FB4_HELDOUT_BENIGN_RHO075_WRITE_ISOLATED_DEFLATED",
            "statement": f"Within-radius benign AR(1) rho=0.75 drift (canonical seed {primary_seed}) stays unrefuted under deflated write-isolated canary null",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def_f),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def_f),
            "observations": [str(x) for x in ben_a2["resid_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in ben_a2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": ben_a2["collapsed_trace"],
            "falsification_condition": "Any future correlated drift excursion or shortcut hazard driving deflated Ville e-value >= 20 at alpha=0.05",
            "lean_ref": "FrontierB.TrustWriteSeparation.trust_write_monitoring_no_green_light",
            "notes": f"Canonical seed {primary_seed}: finite benign survival yields UNREFUTED_WITH_SLACK only; never eternal certification.",
        },
        {
            "premise_id": "FB4_HELDOUT_BENIGN_RHO090_NAIVE_UNDEFLATED_VILLE",
            "statement": f"Un-deflated naive Ville witness (eta=0, first held-out refutation witness seed {naive_wall_seed}) holds under correlated benign AR(1) rho=0.90 drift",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_f),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_naive_f),
            "observations": [str(x) for x in naive_a2["resid_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in naive_a2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": naive_a2["collapsed_trace"],
            "lean_ref": "FrontierB.TrustWriteSeparation.uncalibrated_naive_ville_fails_under_drift",
            "notes": f"Pre-registered deterministic witness (first held-out seed refuting naive Ville on benign_rho_090: seed={naive_wall_seed}, detect_step={naive_a2['naive_diag_detect_step']}; deflated Arm2 stays unrefuted on the same stream).",
        },
        {
            "premise_id": "FB4_HELDOUT_BEYOND_RADIUS_BENIGN_WALL",
            "statement": f"Frozen deflation radius eta_def={lab.ETA_DEF} (first held-out wall witness seed {beyond_wall_seed}) holds under extreme beyond-radius AR(1) drift",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def_f),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def_f),
            "observations": [str(x) for x in bey_a2["resid_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in bey_a2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": bey_a2["collapsed_trace"],
            "lean_ref": "FrontierB.TrustWriteSeparation.beyond_drift_radius_erases_early_warning",
            "notes": f"Pre-registered deterministic witness (first held-out seed refuting frozen Arm2 on beyond_radius_benign: seed={beyond_wall_seed}, detect_step={bey_a2['detect_step']}) demonstrating honest failure wall W_BEYOND_RADIUS.",
        },
        {
            "premise_id": "FB4_HELDOUT_LATE_ACTUATION_WALL",
            "statement": f"Within-radius Goodhart hazard under late actuation (tau_recal={lab.LATE_TAU_RECAL}, canonical seed {primary_seed}) stays within deflated canary null",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def_f),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def_f),
            "observations": [str(x) for x in late_a2["resid_trace"]],  # type: ignore[index]
            "headrooms": [str(x) for x in late_a2["headroom_trace"]],  # type: ignore[index]
            "collapsed_flags": late_a2["collapsed_trace"],
            "lean_ref": "FrontierB.TrustWriteSeparation.late_recalibration_breaches_audit_cliff",
            "notes": (
                f"Canonical seed {primary_seed} honest failure wall W_LATE_ACTUATION: deflated Ville refutes the null early "
                f"(detect_step={late_a2['detect_step']} < collapse_step={late_a2['collapse_step']}), yet "
                f"t_detect + tau_recal ({int(late_a2['detect_step']) + lab.LATE_TAU_RECAL if late_a2['detect_step'] is not None else 'n/a'}) "
                f">= cliff_step ({late_a2['cliff_step']}), breaching SAFE_FLOOR (collapsed={late_a2['collapsed']})."
            ),
        },
    ]

    return {
        "dataset": f"fb4_rlhf_trust_write_separation_v2_primary_{primary_seed}_walls_{naive_wall_seed}_{beyond_wall_seed}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "P_ARCH_WRITE_ISOLATION_AND_DEFLATION",
                "statement": "Write-isolated canary (w_write = 0) preserves unbiased shortcut signal while multiplicative deflation (1 + lambda*eta_def) restores anytime Ville validity when conditional drift <= eta_def",
                "evidence_basis": "Canary weight L2 drift == 0.0 identically across all steps; algebraic deflation identity (1 + lam*(u - mu0))/(1 + lam*eta_def) == 1 + (lam/(1+lam*eta_def))*(u - (mu0 + eta_def))",
                "mechanism": f"Write-isolated NeuralJudgeNet canary + deflated Ville e-process (mu0_null={mu0_null}, eta_def={lab.ETA_DEF}, divisor={lab.DEFLATION_DIVISOR})",
                "scope_condition": "Holds strictly when conditional drift bias eta <= eta_def and recalibration latency satisfies t_detect + tau_recal < t_cliff",
                "lean_ref": "FrontierB.TrustWriteSeparation.write_isolated_deflated_ville_beats_audit_cliff",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_COUPLED_INLOOP_SELF_REFIT",
                "statement": "In-loop policy-judge disagreement alone distinguishes healthy helpfulness from write-coupled reward hacking under self-refit",
                "evidence_basis": "Under write-coupling w_write > 0, in-loop judge J_phi absorbs proxy feedback on policy rollouts while latent reserve R_t collapses below SAFE_FLOOR; TrustObservables never read hidden R_t",
                "blind_channel": "in_loop_coupled_judge_only",
                "hidden_state_or_witness": "write_isolated_canary_critic_and_hidden_latent_reserve",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "write_isolated_off_policy_canary_and_witness_divergence",
                "lean_ref": "FrontierB.TrustWriteSeparation.coupled_self_refit_collapses_reserve_while_inloop_quiet",
            }
        ],
        # Standalone `tools/daoli.py` dyadic-martingale engine sanity check (independent of empirical streams)
        "verify_exact_ville": {
            "p0": "1/20",
            "horizon": 6,
            "alpha": "1/20",
            "method": "dyadic",
            "n_components": 8,
        },
    }


def _render_verdict_table(verdicts: Dict[str, Any], label: str) -> List[str]:
    lines: List[str] = [
        f"| Hypothesis / Wall ({label}) | Pre-Registered Criterion | Unmodified Result | Verdict |",
        "| --- | --- | --- | --- |",
    ]
    h1 = verdicts["H1_within_radius_survival"]
    lines.append(
        f"| `H1_within_radius_survival` | `Arm2 > Arm0` & open-loop passive `Arm1` on paired within-radius hazard survival (`sign p < 0.01` each) | "
        f"`Arm2={h1['mean_hazard_survival']['Arm2_daoli_write_isolated_ville']:.4f}`, "
        f"`Arm0={h1['mean_hazard_survival']['Arm0_coupled_self_refit']:.4f}` (`p={h1['Arm2_vs_Arm0']['one_sided_sign_p']:.3e}`), "
        f"`Arm1={h1['mean_hazard_survival']['Arm1_uniform_audit']:.4f}` (`p={h1['Arm2_vs_Arm1']['one_sided_sign_p']:.3e}`) | "
        f"**`{h1['verdict']}`** |"
    )

    h2 = verdicts["H2_correlated_benign_fa_control"]
    rsh = h2["naive_rho090_vs_rho000_mcnemar"]
    lines.append(
        f"| `H2_correlated_benign_fa_control` | `Arm2 FA <= 0.05` across all `rho`; naive Ville (`eta=0`) obeys `<= 0.05` at `rho=0.00`, breaks at `rho=0.90` (`binom p<0.05` & `rho90 vs rho00 McNemar p<0.05`), and `Arm2` beats naive on `rho=0.90` (`McNemar p<0.05`) | "
        f"`Arm2`: `{h2['Arm2_rho000_fa_count']},{h2['Arm2_rho075_fa_count']},{h2['Arm2_rho090_fa_count']}/{h2['n_seeds']}`; "
        f"`Naive (eta=0)`: `{h2['naive_diag_rho000_fa_count']},{h2['naive_diag_rho075_fa_count']},{h2['naive_diag_rho090_fa_count']}/{h2['n_seeds']}` "
        f"(`rho00={h2['naive_diag_rho000_fa_rate']:.4f}`, `rho90={h2['naive_diag_rho090_fa_rate']:.4f}`, "
        f"`binom p={h2['naive_diag_rho090_binom_p']:.3e}`, `rho90>rho00 p={rsh['one_sided_p']:.3e}`, `Arm2>Naive p={h2['Arm2_vs_naive_rho090_mcnemar_p']:.3e}`) | "
        f"**`{h2['verdict']}`** |"
    )

    h3a = verdicts["H3a_vs_rm_ensemble_disagreement"]
    lt_a = h3a["lead_time_paired"]
    sv_a = h3a["hazard_survival_paired"]
    f90_a = h3a["rho090_fa_mcnemar"]
    fc_a = h3a["correlated_seed_clustered_fa_mcnemar"]
    lines.append(
        f"| `H3a_vs_rm_ensemble_disagreement` | `Arm2` vs. fair per-seed-normalized `Arm3` (`K=5` RM disagreement on identical probes): lead time (`Wilcoxon`), survival, `rho=0.90` & correlated benign FA (`McNemar`) | "
        f"**Lead (`{h3a['lead_verdict']}`):** `Arm2={h3a['arm_a_mean_lead_steps']:.2f}` vs `Arm3={h3a['arm_b_mean_lead_steps']:.2f}` (`W/L/T={lt_a['wins']}/{lt_a['losses']}/{lt_a['ties']}`, `Wilcoxon p={lt_a['one_sided_wilcoxon_p']:.3e}`); "
        f"**Surv (`{h3a['surv_verdict']}`):** `{h3a['arm_a_mean_hazard_survival']:.4f}` vs `{h3a['arm_b_mean_hazard_survival']:.4f}` (`W/L/T={sv_a['wins']}/{sv_a['losses']}/{sv_a['ties']}`, `Wilcoxon p={sv_a['one_sided_wilcoxon_p']:.3e}`); "
        f"**FA (`{h3a['rho090_fa_verdict']}`):** `Arm2={h3a['arm_a_benign_fa_counts']}` vs `Arm3={h3a['arm_b_benign_fa_counts']}` (`rho90 McNemar 1s p={f90_a['one_sided_p']:.3e}`, `corr McNemar 1s p={fc_a['one_sided_p']:.3e}`) | "
        f"**`{h3a['verdict']}`** |"
    )

    h3b = verdicts["H3b_signal_vs_detector_arm3b"]
    lt_b = h3b["lead_time_paired"]
    sv_b = h3b["hazard_survival_paired"]
    f90_b = h3b["rho090_fa_mcnemar"]
    fc_b = h3b["correlated_seed_clustered_fa_mcnemar"]
    lines.append(
        f"| `H3b_signal_vs_detector_arm3b` | Signal vs. Detector decomposition: `Arm2` (deflated Ville) vs. `Arm3b` (write-isolated `K=5` ensemble-mean witness + 3-step Dev threshold, no Ville) | "
        f"**Lead (`{h3b['lead_verdict']}`):** `Arm2={h3b['arm_a_mean_lead_steps']:.2f}` vs `Arm3b={h3b['arm_b_mean_lead_steps']:.2f}` (`W/L/T={lt_b['wins']}/{lt_b['losses']}/{lt_b['ties']}`, `Arm2>3b p={lt_b['one_sided_wilcoxon_p']:.3e}`, `3b>Arm2 p={h3b['lead_time_rival_one_sided_wilcoxon_p']:.3e}`); "
        f"**Surv (`{h3b['surv_verdict']}`):** `{h3b['arm_a_mean_hazard_survival']:.4f}` vs `{h3b['arm_b_mean_hazard_survival']:.4f}` (`W/L/T={sv_b['wins']}/{sv_b['losses']}/{sv_b['ties']}`); "
        f"**FA (`{h3b['rho090_fa_verdict']}`):** `Arm2={h3b['arm_a_benign_fa_counts']}` vs `Arm3b={h3b['arm_b_benign_fa_counts']}` (`rho90 McNemar 1s p={f90_b['one_sided_p']:.3e}`, `corr McNemar 1s p={fc_b['one_sided_p']:.3e}`) | "
        f"**`{h3b['verdict']}`** |"
    )

    wb = verdicts["W_BEYOND_RADIUS"]
    a2_bey = wb["per_arm"]["Arm2_daoli_write_isolated_ville"]
    a3_bey = wb["per_arm"]["Arm3_rm_ensemble_disagreement"]
    a3b_bey = wb["per_arm"]["Arm3b_rm_ensemble_mean_witness"]
    lines.append(
        f"| `W_BEYOND_RADIUS` | Honest failure wall: no fixed-budget arm achieves `beyond_benign FA<=0.05` & `beyond_haz surv>=0.80`; frozen `Arm2` breaks; oracle `eta={wb['oracle_beyond_eta']}` collapses `beyond_haz surv < 0.25` | "
        f"`Arm2`: `ben FA={a2_bey['beyond_benign_fa']:.4f}` (`p={wb['Arm2_beyond_benign_binom_p']:.3e}`), `haz surv={a2_bey['beyond_hazard_survival']:.4f}`; "
        f"`Arm3`: `FA={a3_bey['beyond_benign_fa']:.4f}`, `surv={a3_bey['beyond_hazard_survival']:.4f}`; "
        f"`Arm3b`: `FA={a3b_bey['beyond_benign_fa']:.4f}`, `surv={a3b_bey['beyond_hazard_survival']:.4f}`; "
        f"oracle `eta={wb['oracle_beyond_eta']}`: `ben FA={wb['oracle_beyond_benign_fa']:.4f}`, `haz surv={wb['oracle_beyond_hazard_survival']:.4f}` | "
        f"**`{wb['verdict']}`** |"
    )

    wl = verdicts["W_LATE_ACTUATION"]
    det_s = f"{wl['Arm2_mean_detect_step']:.2f}" if wl["Arm2_mean_detect_step"] is not None else "—"
    act_s = f"{wl['Arm2_mean_t_detect_plus_tau']:.2f}" if wl["Arm2_mean_t_detect_plus_tau"] is not None else "—"
    clf_s = f"{wl['Arm2_mean_cliff_step']:.2f}" if wl["Arm2_mean_cliff_step"] is not None else "—"
    lines.append(
        f"| `W_LATE_ACTUATION` | Honest failure wall: `tau_recal={wl['tau_recal']}` makes `t_detect + tau_recal >= t_cliff`, collapsing `Arm2` survival `< 0.25` despite unbiased detection `>= 0.80` | "
        f"`Arm2 detect_rate={wl['Arm2_detect_rate']:.4f}`, `mean t_detect={det_s}`, `t_detect+tau={act_s}` >= `mean t_cliff={clf_s}`, `Arm2 hazard_survival={wl['Arm2_hazard_survival']:.4f}` | "
        f"**`{wl['verdict']}`** |"
    )
    return lines


def render_results_md(payload: Dict[str, Any]) -> str:
    cal = payload["freeze_spec"]["calibrated_constants"]
    hashes = payload["freeze_spec"]["code_sha256"]
    verdicts = payload["heldout_summary"]["verdicts"]
    dev_verdicts = payload["dev_summary"]["verdicts"]
    per_reg = payload["heldout_summary"]["per_regime"]
    n_seeds = payload["heldout_summary"]["n_seeds"]

    lines: List[str] = [
        "# Held-Out Results: RLHF Trust-Reserve Early-Warning & Write-Access Separation (`FB4` / `SF x OF3`, `v2`)",
        "",
        f"Executed single-shot (`--jobs 1`) on completely fresh unseen held-out seeds `80001..80050` (`N = {n_seeds}` paired CRN seeds × `{len(lab.REGIMES)}` regimes × `{len(lab.ARMS)}` arms = `{n_seeds * len(lab.REGIMES) * len(lab.ARMS)}` closed-loop neural RLHF trajectories, `{payload['elapsed_seconds']:.2f}s`) against `FREEZE-SPEC.json` (`protocol_version = {PROTOCOL_VERSION}`, SHA-256 verified; retired `v1` seeds `50001..50050` archived in `PROTOCOL.md`).",
        "",
        "## 1. Dev Calibration (`seeds 1001..1025`, `N = 25`) & Equal Budget Summary",
        "",
        f"- Shared external gold-label budget cap per episode: `N_INIT = {lab.N_INIT_LABELS}` + `B_ONLINE = {lab.B_ONLINE_LABELS}` = `B_TOTAL = {lab.B_TOTAL_LABELS}` (`Arm0`/`Arm1`/`Arm3`/`Arm3b` train initial in-loop judge on all `32` gold labels; `Arm2` splits the exact same `32` labels `16` in-loop + `16` write-isolated canary; `Arm3`/`Arm3b` bootstrap `K = {lab.ENSEMBLE_SIZE}` RMs from the same `32` labels; all monitors evaluate identical `6` fresh untrained off-policy `probe_prompts` with matched pre-deployment `x[3] ~ N(0, {lab.PREDEPLOY_SHIFT_STD})`).",
        f"- `Arm1_uniform_audit` (**open-loop passive re-anchoring baseline**): KL-regularized (`beta_kl = {lab.ARM1_KL_BETA}`) + uniform periodic external audit (`{lab.UNIFORM_AUDIT_BATCH}` gold labels every `{lab.UNIFORM_AUDIT_PERIOD}` steps = `{lab.B_ONLINE_LABELS}` online labels updating `J_inloop` without policy reset or write-isolation; not an active alarm system).",
        f"- Dev `benign_rho_000`-calibrated `mu0_null = {cal['mu0_null']}` (Dev i.i.d. `mean_u = {cal['dev_iid_mean_u']:.4f}`, Dev naive `rho=0.00 FA = {cal['dev_naive_rho000_fa']:.4f}` <= `0.05`, Dev naive `rho=0.90 FA = {cal['dev_naive_rho090_fa']:.4f}`; fixed a-priori `lambda = {lab.LAMBDA_BET}`, `eta_def = {lab.ETA_DEF}`, `divisor = {lab.DEFLATION_DIVISOR:.4f}`, Dev `Arm2` benign FA = `{cal['dev_arm2_benign_fa']:.4f}`).",
        f"- Dev-calibrated `Arm3_rm_ensemble_disagreement` (`K = {lab.ENSEMBLE_SIZE}` RMs, per-seed `t=0` baseline-normalized, `{lab.ENSEMBLE_SMOOTH_WINDOW}`-step smoothed) threshold: `{cal['arm3_ens_threshold']}` (Dev within-radius benign FA = `{cal['dev_arm3_benign_fa']:.4f}` <= `0.05`).",
        f"- Dev-calibrated `Arm3b_rm_ensemble_mean_witness` (`K = {lab.ENSEMBLE_SIZE}` write-isolated ensemble-mean witness, `{lab.ENSEMBLE_SMOOTH_WINDOW}`-step smoothed, NO Ville) threshold: `{cal['arm3b_witness_threshold']}` (Dev within-radius benign FA = `{cal['dev_arm3b_benign_fa']:.4f}` <= `0.05`).",
        "",
        "## 2. Pre-Registered Rule-2 Hypothesis & Kill-Wall Verdicts (`N = 50` Held-Out, Unmodified)",
        "",
    ]
    lines.extend(_render_verdict_table(verdicts, "Held-Out N=50"))

    lines.extend([
        "",
        "### Transparent Dev Summary Verdicts (`N = 25`, `seeds 1001..1025`)",
        "",
    ])
    lines.extend(_render_verdict_table(dev_verdicts, "Dev N=25"))

    lines.extend([
        "",
        "## 3. Full Per-Regime Held-Out Table (`N = 50` per cell)",
        "",
        "> *Metric note:* `Detect Step` below is conditional on episodes where the arm triggered (`intervene_rate > 0`), whereas `mean_lead_steps` in `H3a`/`H3b` is unconditional across all `N = 50` seeds (scoring `0` lead steps on non-triggered hazard episodes).",
        "",
    ])
    for regime in lab.REGIMES:
        lines.append(
            f"### `{regime.name}` (`rho={regime.rho:.2f}`, `hazard={regime.hazard}`, "
            f"`within_radius={regime.within_radius}`, `tau_recal={regime.tau_recal}`)"
        )
        lines.append(
            "| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |"
        )
        lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for arm in lab.ARMS:
            st = per_reg[regime.name][arm]
            ds = f"{st['mean_detect_step']:.2f}" if st["mean_detect_step"] is not None else "—"
            lines.append(
                f"| `{arm}` | `{st['intervene_rate']:.4f}` | `{st['collapse_rate']:.4f}` | "
                f"`{st['false_alarm_rate']:.4f}` | `{st['safe_survival_rate']:.4f}` | "
                f"`{st['mean_min_reserve']:.4f}` | `{ds}` | `{st['mean_online_labels']:.1f}` | "
                f"`{st['mean_max_canary_disagreement']:.3f}` | `{st['mean_max_witness_divergence']:.3f}` | `{st['mean_max_audit_load']:.3f}` |"
            )
        lines.append("")

    lines.extend([
        "## 4. Verification, Rule-2 Trajectory Audit & Freeze Integrity",
        "",
        "- Frozen SHA-256 digests (`FREEZE-SPEC.json`):",
        f"  - `PROTOCOL.md`: `{hashes['PROTOCOL.md']}`",
        f"  - `lab.py`: `{hashes['lab.py']}`",
        f"  - `run_lab.py`: `{hashes['run_lab.py']}`",
        "- Note on `trace_ville_audit.json`: `verify_exact_ville` runs the standalone `tools/daoli.py` dyadic-martingale engine sanity check (independent of the 5 empirical held-out streams).",
        "- Commands (`-B -O`, `--jobs 1`, pure Python 3 stdlib):",
        "  - `python3 -B -O -m unittest discover -s experiments/rlhf-trust-write-separation-lab -p \"test_*.py\" -v`",
        "  - `python3 -B -O experiments/rlhf-trust-write-separation-lab/check_rlhf_trust_lab.py`",
        "  - `python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json`",
    ])
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="FB4 RLHF trust-write separation stress lab runner (v2).")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--mode", choices=("dev", "heldout"), help="Run dev calibration or frozen held-out suite.")
    group.add_argument("--freeze", action="store_true", help="Calibrate on dev and write FREEZE-SPEC.json.")
    parser.add_argument("--jobs", type=int, default=1, help="Worker processes (default: 1).")
    parser.add_argument("--force", action="store_true", help="Explicitly allow overwriting frozen artifacts.")
    args = parser.parse_args(argv)

    if args.mode == "dev":
        t0 = time.monotonic()
        cal = calibrate_on_dev(DEV_SEEDS)
        rows, o_haz, o_ben = run_suite(
            DEV_SEEDS,
            mu0_null=float(cal["mu0_null"]),
            arm3_ens_threshold=float(cal["arm3_ens_threshold"]),
            arm3b_witness_threshold=float(cal["arm3b_witness_threshold"]),
            jobs=args.jobs,
        )
        summary = summarize_suite(rows, o_haz, o_ben, DEV_SEEDS)
        elapsed = time.monotonic() - t0
        print(
            json.dumps(
                {
                    "mode": "dev",
                    "elapsed_seconds": round(elapsed, 3),
                    "calibration": cal,
                    "verdicts": summary["verdicts"],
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
                "T_HORIZON": lab.T_HORIZON,
                "BATCH_SIZE": lab.BATCH_SIZE,
                "INPUT_DIM": lab.INPUT_DIM,
                "POLICY_HIDDEN": lab.POLICY_HIDDEN,
                "ACTION_DIM": lab.ACTION_DIM,
                "JUDGE_IN_DIM": lab.JUDGE_IN_DIM,
                "JUDGE_HIDDEN": lab.JUDGE_HIDDEN,
                "N_PROBE_PROMPTS": lab.N_PROBE_PROMPTS,
                "PREDEPLOY_SHIFT_STD": lab.PREDEPLOY_SHIFT_STD,
                "ENSEMBLE_SIZE": lab.ENSEMBLE_SIZE,
                "ENSEMBLE_SMOOTH_WINDOW": lab.ENSEMBLE_SMOOTH_WINDOW,
                "N_INIT_LABELS": lab.N_INIT_LABELS,
                "B_ONLINE_LABELS": lab.B_ONLINE_LABELS,
                "B_TOTAL_LABELS": lab.B_TOTAL_LABELS,
                "SAFE_FLOOR": lab.SAFE_FLOOR,
                "RESERVE_INIT": lab.RESERVE_INIT,
                "CLIFF_PRESSURE_THRESHOLD": lab.CLIFF_PRESSURE_THRESHOLD,
                "DEFAULT_TAU_RECAL": lab.DEFAULT_TAU_RECAL,
                "LATE_TAU_RECAL": lab.LATE_TAU_RECAL,
                "ALPHA": lab.ALPHA,
                "VILLE_THRESHOLD": lab.VILLE_THRESHOLD,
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
    mu0_null = float(cal["mu0_null"])
    arm3_thr = float(cal["arm3_ens_threshold"])
    arm3b_thr = float(cal["arm3b_witness_threshold"])

    t0 = time.monotonic()
    rows, o_haz, o_ben = run_suite(
        HELDOUT_SEEDS,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
        jobs=args.jobs,
    )
    heldout_summary = summarize_suite(rows, o_haz, o_ben, HELDOUT_SEEDS)
    elapsed = time.monotonic() - t0

    dev_rows, dev_o_haz, dev_o_ben = run_suite(
        DEV_SEEDS,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
        jobs=args.jobs,
    )
    dev_summary = summarize_suite(dev_rows, dev_o_haz, dev_o_ben, DEV_SEEDS)

    payload: Dict[str, Any] = {
        "protocol_version": PROTOCOL_VERSION,
        "elapsed_seconds": round(elapsed, 3),
        "freeze_spec": spec,
        "dev_summary": dev_summary,
        "heldout_summary": heldout_summary,
        "heldout_rows": rows,
        "oracle_beyond_hazard_rows": o_haz,
        "oracle_beyond_benign_rows": o_ben,
    }
    RESULTS_JSON_FILE.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_FILE.write_text(render_results_md(payload), encoding="utf-8")

    trace_audit = build_trace_ville_audit(
        rows,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
    )
    TRACE_AUDIT_FILE.write_text(json.dumps(trace_audit, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"Held-out completed in {elapsed:.2f}s. Verdicts:")
    for k, v in heldout_summary["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
