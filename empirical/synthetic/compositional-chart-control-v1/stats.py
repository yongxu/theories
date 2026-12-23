"""Statistical analysis and automatic 4-way verdict suite (zero SciPy required).

Implements:
- Exact one-sided paired Wilcoxon signed-rank test (exact DP for n <= 25).
- Exact one-sided binomial McNemar test + DE-17 2x2 table.
- Holm-Bonferroni step-down correction across active non-stationary strata.
- Exchangeable plant-realization block-bootstrap (N_clusters >= 20; NEVER N=3!).
- Automatic 4-way verdict: PASS / MIXED / INCONCLUSIVE / KILLED.
"""

from __future__ import annotations

import math
from typing import Any, Sequence

import numpy as np


def _normal_sf(z: float) -> float:
    return 0.5 * math.erfc(z / math.sqrt(2.0))


def _exact_wilcoxon_upper_tail(w_plus: float, n: int) -> float:
    target = int(math.ceil(w_plus - 1e-12))
    max_sum = n * (n + 1) // 2
    if target <= 0:
        return 1.0
    if target > max_sum:
        return 0.0
    dp = [0] * (max_sum + 1)
    dp[0] = 1
    for r in range(1, n + 1):
        for s in range(max_sum, r - 1, -1):
            dp[s] += dp[s - r]
    tail = sum(dp[target:])
    return float(tail) / float(1 << n)


def _rank_abs_with_ties(abs_d: np.ndarray) -> tuple[np.ndarray, list[int]]:
    order = np.argsort(abs_d, kind="mergesort")
    sorted_v = abs_d[order]
    n = len(sorted_v)
    ranks = np.empty(n, dtype=np.float64)
    tie_sizes: list[int] = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and sorted_v[j] == sorted_v[i]:
            j += 1
        avg_rank = 0.5 * ((i + 1) + j)
        ranks[order[i:j]] = avg_rank
        if j - i > 1:
            tie_sizes.append(j - i)
        i = j
    return ranks, tie_sizes


def paired_wilcoxon_greater(a: Sequence[float], b: Sequence[float]) -> dict[str, Any]:
    """One-sided paired Wilcoxon signed-rank test for H1: median(a - b) > 0."""
    arr_a = np.asarray(a, dtype=np.float64)
    arr_b = np.asarray(b, dtype=np.float64)
    if arr_a.shape != arr_b.shape:
        raise ValueError("Paired arrays must have identical shape")
    diff = arr_a - arr_b
    nz = diff[np.abs(diff) > 1e-12]
    n = int(nz.size)
    mean_diff = float(np.mean(diff)) if diff.size > 0 else 0.0
    if n == 0:
        return {
            "n_total": int(diff.size),
            "n_nonzero": 0,
            "w_plus": 0.0,
            "z": 0.0,
            "p_value": 1.0,
            "mean_diff": mean_diff,
            "method": "degenerate_all_zero",
        }
    ranks, tie_sizes = _rank_abs_with_ties(np.abs(nz))
    w_plus = float(np.sum(ranks[nz > 0.0]))
    if n <= 25 and not tie_sizes:
        p_val = _exact_wilcoxon_upper_tail(w_plus, n)
        mu = n * (n + 1) / 4.0
        var = n * (n + 1) * (2 * n + 1) / 24.0
        z = (w_plus - mu) / math.sqrt(var) if var > 0 else 0.0
        method = "exact"
    else:
        mu = n * (n + 1) / 4.0
        tie_corr = sum(t * (t * t - 1) for t in tie_sizes) / 48.0
        var = n * (n + 1) * (2 * n + 1) / 24.0 - tie_corr
        if var <= 0.0:
            z = 0.0
            p_val = 1.0
        else:
            z = (w_plus - mu - 0.5) / math.sqrt(var)
            p_val = _normal_sf(z)
        method = "normal_approx_tie_corrected"
    return {
        "n_total": int(diff.size),
        "n_nonzero": n,
        "w_plus": w_plus,
        "z": float(z),
        "p_value": float(min(1.0, max(0.0, p_val))),
        "mean_diff": mean_diff,
        "method": method,
    }


def _binom_sf(k: int, n: int) -> float:
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    if n <= 900:
        total = sum(math.comb(n, i) for i in range(k, n + 1))
        return float(total) / float(1 << n)
    log_half = math.log(0.5)
    log_terms = [
        math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) + n * log_half
        for i in range(k, n + 1)
    ]
    m = max(log_terms)
    return float(min(1.0, math.exp(m) * sum(math.exp(lt - m) for lt in log_terms)))


def mcnemar_exact_greater(a_surv: Sequence[bool], b_surv: Sequence[bool]) -> dict[str, Any]:
    """Exact one-sided McNemar test for H1: P(a=1,b=0) > P(a=0,b=1) + DE-17 table."""
    if len(a_surv) != len(b_surv):
        raise ValueError("Paired survival sequences must have identical length")
    both_surv = a_only = b_only = both_fail = 0
    for av, bv in zip(a_surv, b_surv):
        ab, bb = bool(av), bool(bv)
        if ab and bb:
            both_surv += 1
        elif ab and not bb:
            a_only += 1
        elif not ab and bb:
            b_only += 1
        else:
            both_fail += 1
    n_disc = a_only + b_only
    p_val = 1.0 if n_disc == 0 else _binom_sf(a_only, n_disc)
    n_tot = max(1, len(a_surv))
    return {
        "de17_2x2": {
            "both_surv": both_surv,
            "a_only": a_only,
            "b_only": b_only,
            "both_fail": both_fail,
        },
        "n_discordant": n_disc,
        "a_rate": float((both_surv + a_only) / n_tot),
        "b_rate": float((both_surv + b_only) / n_tot),
        "delta_rate": float((a_only - b_only) / n_tot),
        "p_value": float(min(1.0, max(0.0, p_val))),
    }


def holm_adjust(p_values: dict[str, float]) -> dict[str, float]:
    """Holm-Bonferroni step-down adjusted p-values preserving dict keys."""
    if not p_values:
        return {}
    items = sorted(p_values.items(), key=lambda kv: kv[1])
    m = len(items)
    adj: dict[str, float] = {}
    running_max = 0.0
    for rank, (key, pval) in enumerate(items):
        scaled = min(1.0, (m - rank) * float(pval))
        running_max = max(running_max, scaled)
        adj[key] = running_max
    return adj


def exchangeable_block_bootstrap(
    diffs: Sequence[float],
    block_ids: Sequence[int],
    n_boot: int = 2000,
    seed: int = 20261223,
) -> dict[str, Any]:
    """Cluster-robust bootstrap over exchangeable random plant-realization blocks."""
    arr = np.asarray(diffs, dtype=np.float64)
    bids = np.asarray(block_ids, dtype=np.int64)
    if arr.shape != bids.shape or arr.size == 0:
        raise ValueError("diffs and block_ids must be non-empty arrays of identical shape")
    uniq = np.unique(bids)
    n_clusters = int(uniq.size)
    groups = [arr[bids == u] for u in uniq]
    cluster_means = np.array([float(np.mean(g)) for g in groups], dtype=np.float64)
    cluster_sizes = np.array([float(g.size) for g in groups], dtype=np.float64)

    # One-way ANOVA ICC estimate (clamped to [0, 1]) when blocks contain >1 obs
    mean_all = float(np.mean(arr))
    if np.any(cluster_sizes > 1) and n_clusters > 1:
        ss_between = float(np.sum(cluster_sizes * (cluster_means - mean_all) ** 2))
        ss_within = float(sum(np.sum((g - np.mean(g)) ** 2) for g in groups))
        df_b = max(1, n_clusters - 1)
        df_w = max(1, int(arr.size - n_clusters))
        ms_b = ss_between / df_b
        ms_w = ss_within / df_w
        k0 = (float(arr.size) - float(np.sum(cluster_sizes**2)) / float(arr.size)) / df_b
        denom = ms_b + (k0 - 1.0) * ms_w
        icc = float(max(0.0, min(1.0, (ms_b - ms_w) / denom))) if denom > 1e-12 else 0.0
    else:
        icc = 0.0

    m_bar = float(np.mean(cluster_sizes))
    deff = 1.0 + max(0.0, m_bar - 1.0) * icc
    n_eff = float(arr.size / deff) if deff > 0 else float(arr.size)

    rng = np.random.default_rng(seed)
    boot_means = np.empty(n_boot, dtype=np.float64)
    for b in range(n_boot):
        idx = rng.integers(0, n_clusters, size=n_clusters)
        boot_means[b] = float(np.sum(cluster_means[idx] * cluster_sizes[idx]) / np.sum(cluster_sizes[idx]))
    ci_lo = float(np.percentile(boot_means, 2.5))
    ci_hi = float(np.percentile(boot_means, 97.5))
    return {
        "n_obs": int(arr.size),
        "n_clusters": n_clusters,
        "valid_exchangeable_clusters": bool(n_clusters >= 20),
        "mean_diff": mean_all,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
        "icc": icc,
        "n_eff": n_eff,
    }


def evaluate_verdict(
    stationary_m_surv: float,
    total_truncations: int,
    zsc_comparisons: dict[str, dict[str, Any]],
    required_rivals: Sequence[str],
) -> dict[str, Any]:
    """Automatic 4-way verdict: PASS / MIXED / INCONCLUSIVE / KILLED."""
    reasons: list[str] = []
    g5_ok = stationary_m_surv >= 0.95
    trunc_ok = total_truncations == 0
    if not g5_ok:
        reasons.append(f"G5 stationary failed: {stationary_m_surv:.3f} < 0.95")
    if not trunc_ok:
        reasons.append(f"Truncation gate failed: {total_truncations} != 0")

    all_pass_001 = True
    all_pass_005 = True
    any_inconclusive_band = False
    any_regression = False
    any_hard_fail = False

    for rival in required_rivals:
        comp = zsc_comparisons.get(rival)
        if comp is None:
            all_pass_001 = False
            all_pass_005 = False
            any_hard_fail = True
            reasons.append(f"Missing required comparison: {rival}")
            continue
        p_v = float(comp["mcnemar_v_surv"]["p_value"])
        p_m = float(comp["wilcoxon_m_viab"]["p_value"])
        d_v = float(comp["mcnemar_v_surv"]["delta_rate"])
        d_m = float(comp["wilcoxon_m_viab"]["mean_diff"])
        p_min = min(p_v, p_m)
        if d_v < -1e-12 or d_m < -1e-12:
            any_regression = True
            reasons.append(f"Regression vs {rival}: d_v={d_v:.3f}, d_m={d_m:.4f}")
        if not (p_min < 0.01 and d_v >= -1e-12 and d_m >= -1e-12):
            all_pass_001 = False
        if p_min < 0.05 and d_v >= -1e-12 and d_m >= -1e-12:
            if p_min >= 0.01:
                any_inconclusive_band = True
        else:
            all_pass_005 = False
            if d_v <= 0.0 and d_m <= 0.0:
                any_hard_fail = True
                reasons.append(f"Failed to beat {rival}: p_v={p_v:.4g}, p_m={p_m:.4g}")

    if g5_ok and trunc_ok and all_pass_001:
        verdict = "PASS"
    elif (not g5_ok) or (not trunc_ok) or any_hard_fail:
        verdict = "KILLED"
    elif all_pass_005 and any_inconclusive_band and not any_regression:
        verdict = "INCONCLUSIVE"
    else:
        verdict = "MIXED"

    return {
        "verdict": verdict,
        "g5_stationary_ok": g5_ok,
        "truncation_zero_ok": trunc_ok,
        "all_required_p001": all_pass_001,
        "all_required_p005": all_pass_005,
        "reasons": reasons,
    }
