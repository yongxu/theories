"""Pure stdlib + NumPy statistical evaluation suite (zero SciPy required).

Implements:
- One-sided paired Wilcoxon signed-rank test (exact DP for n <= 25 non-zero
  differences; tie-corrected normal approximation with continuity correction
  for n > 25).
- Exact one-sided binomial McNemar test on discordant pairs.
- DE-17 2x2 paired transition table.
- Cluster-robust block-bootstrap confidence intervals, ICC, and Kish N_eff.
- Four-way automatic verdict (`PASS` / `MIXED` / `INCONCLUSIVE` / `KILL`).
"""

from __future__ import annotations

import math
from typing import Sequence

import numpy as np


def _normal_sf(z: float) -> float:
    """Upper-tail survival function P(Z >= z) for standard normal Z."""
    return 0.5 * math.erfc(z / math.sqrt(2.0))


def _exact_wilcoxon_upper_tail(w_plus: float, n: int) -> float:
    """Exact P(W+ >= w_plus) under symmetric null with distinct ranks 1..n."""
    # Integer DP over sum of selected ranks in {1..n}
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
    """Average ranks (1-based) for positive values, plus tie group sizes."""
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


def paired_wilcoxon_greater(a: Sequence[float], b: Sequence[float]) -> dict:
    """One-sided paired Wilcoxon signed-rank test for H1: median(a - b) > 0."""
    arr_a = np.asarray(a, dtype=np.float64)
    arr_b = np.asarray(b, dtype=np.float64)
    if arr_a.shape != arr_b.shape:
        raise ValueError("Paired arrays must have identical shape")
    diff = arr_a - arr_b
    # Filter exact/numerical zeros (zero_method="wilcox")
    nz_mask = np.abs(diff) > 1e-12
    nz = diff[nz_mask]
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
            # Continuity correction matching scipy.stats.wilcoxon(correction=True)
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
    """Exact P(X >= k) for X ~ Binomial(n, 0.5) using log-sum-exp stability."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    if n <= 1000:
        total = 0
        for i in range(k, n + 1):
            total += math.comb(n, i)
        # Use float division safely via bit scaling when n is large
        if n <= 900:
            return float(total) / float(1 << n)
    log_half = math.log(0.5)
    log_terms = [
        math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) + n * log_half
        for i in range(k, n + 1)
    ]
    m = max(log_terms)
    return float(min(1.0, math.exp(m) * sum(math.exp(lt - m) for lt in log_terms)))


def mcnemar_exact_greater(a_surv: Sequence[bool], b_surv: Sequence[bool]) -> dict:
    """Exact one-sided McNemar test for H1: P(a=1,b=0) > P(a=0,b=1) + DE-17 table."""
    if len(a_surv) != len(b_surv):
        raise ValueError("Paired survival sequences must have identical length")
    both_surv = 0
    a_only = 0
    b_only = 0
    both_fail = 0
    for av, bv in zip(a_surv, b_surv):
        a_b = bool(av)
        b_b = bool(bv)
        if a_b and b_b:
            both_surv += 1
        elif a_b and not b_b:
            a_only += 1
        elif not a_b and b_b:
            b_only += 1
        else:
            both_fail += 1
    n_disc = a_only + b_only
    if n_disc == 0:
        p_val = 1.0
    else:
        p_val = _binom_sf(a_only, n_disc)
    n_tot = len(a_surv)
    return {
        "de17_2x2": {
            "both_surv": both_surv,
            "a_only": a_only,
            "b_only": b_only,
            "both_fail": both_fail,
        },
        "n_discordant": n_disc,
        "a_rate": float((both_surv + a_only) / max(1, n_tot)),
        "b_rate": float((both_surv + b_only) / max(1, n_tot)),
        "delta_rate": float((a_only - b_only) / max(1, n_tot)),
        "p_value": float(min(1.0, max(0.0, p_val))),
    }


def cluster_block_bootstrap(
    diffs: Sequence[float],
    cluster_ids: Sequence[str],
    *,
    n_boot: int = 2000,
    seed: int = 42,
    alpha: float = 0.05,
) -> dict:
    """Cluster-robust block bootstrap CI + one-way ICC effective sample size."""
    arr = np.asarray(diffs, dtype=np.float64)
    if len(arr) != len(cluster_ids):
        raise ValueError("diffs and cluster_ids must have identical length")
    groups: dict[str, list[float]] = {}
    for v, cid in zip(arr, cluster_ids):
        groups.setdefault(str(cid), []).append(float(v))
    keys = sorted(groups.keys())
    n_clusters = len(keys)
    n_total = int(arr.size)
    if n_total == 0 or n_clusters == 0:
        return {
            "n_total": n_total,
            "n_clusters": n_clusters,
            "n_eff": 0.0,
            "icc": 0.0,
            "mean": 0.0,
            "ci_low": 0.0,
            "ci_high": 0.0,
        }
    cluster_means = np.array([np.mean(groups[k]) for k in keys], dtype=np.float64)
    cluster_sizes = np.array([len(groups[k]) for k in keys], dtype=np.float64)
    overall_mean = float(np.mean(arr))

    # One-way ANOVA ICC estimate (clamped to [0, 1])
    if n_clusters >= 2 and n_total > n_clusters:
        ssb = float(np.sum(cluster_sizes * (cluster_means - overall_mean) ** 2))
        ssw = float(
            sum(
                np.sum((np.asarray(groups[k], dtype=np.float64) - cluster_means[i]) ** 2)
                for i, k in enumerate(keys)
            )
        )
        msb = ssb / float(n_clusters - 1)
        msw = ssw / float(n_total - n_clusters)
        k0 = (n_total - float(np.sum(cluster_sizes ** 2)) / n_total) / float(n_clusters - 1)
        denom = msb + (k0 - 1.0) * msw
        icc = max(0.0, min(1.0, (msb - msw) / denom)) if denom > 1e-15 else 0.0
    else:
        icc = 0.0
    m_avg = float(np.mean(cluster_sizes))
    n_eff = float(n_total / (1.0 + max(0.0, (m_avg - 1.0) * icc)))

    rng = np.random.default_rng(seed)
    boot_means = np.empty(n_boot, dtype=np.float64)
    if n_clusters == 1:
        # Fallback to element bootstrap when only 1 cluster exists
        for b in range(n_boot):
            idx = rng.integers(0, n_total, size=n_total)
            boot_means[b] = float(np.mean(arr[idx]))
    else:
        for b in range(n_boot):
            c_idx = rng.integers(0, n_clusters, size=n_clusters)
            num = float(np.sum(cluster_means[c_idx] * cluster_sizes[c_idx]))
            den = float(np.sum(cluster_sizes[c_idx]))
            boot_means[b] = num / den
    lo_q = 100.0 * (alpha / 2.0)
    hi_q = 100.0 * (1.0 - alpha / 2.0)
    ci_low, ci_high = np.percentile(boot_means, [lo_q, hi_q])
    return {
        "n_total": n_total,
        "n_clusters": n_clusters,
        "n_eff": float(n_eff),
        "icc": float(icc),
        "mean": overall_mean,
        "ci_low": float(ci_low),
        "ci_high": float(ci_high),
    }


def classify_verdict(
    pairwise: dict[str, dict],
    stationary_g5_ok: bool,
    ood_ok: bool,
    freeze_ok: bool,
    *,
    strong_rivals: Sequence[str],
    causal_controls: Sequence[str],
    alpha_pass: float = 0.01,
    alpha_kill: float = 0.05,
) -> dict:
    """Automatic 4-way verdict (`PASS` / `MIXED` / `INCONCLUSIVE` / `KILL`).

    No grey zone slips through to PASS: `0.01 <= p < 0.05` is INCONCLUSIVE.
    """
    reasons: list[str] = []
    if not freeze_ok:
        return {"verdict": "KILL", "reasons": ["freeze_spec_verification_failed"]}

    has_kill = False
    has_inconc = False
    has_mixed = False

    if not ood_ok:
        has_kill = True
        reasons.append("ood_or_reversal_collapse")
    if not stationary_g5_ok:
        has_mixed = True
        reasons.append("stationary_g5_regression")

    all_required = list(strong_rivals) + list(causal_controls)
    for name in all_required:
        entry = pairwise.get(name)
        if entry is None:
            has_kill = True
            reasons.append(f"missing_comparison:{name}")
            continue
        p_mviab = float(entry["wilcoxon_m_viab"]["p_value"])
        d_mviab = float(entry["wilcoxon_m_viab"]["mean_diff"])
        p_surv = float(entry["mcnemar_v_surv"]["p_value"])
        d_surv = float(entry["mcnemar_v_surv"]["delta_rate"])

        # Hard KILL: rival dominates or p >= 0.05 on both co-primary metrics
        if d_mviab < 0.0 or d_surv < 0.0:
            if name in strong_rivals or name in ("C1a_MetaYoked", "C2a_MetaWriteBlock", "C2c_SelfMonitorOff"):
                has_kill = True
                reasons.append(f"dominated_or_tied_negative:{name}(dm={d_mviab:.4f},ds={d_surv:.4f})")
            else:
                has_mixed = True
                reasons.append(f"partial_negative:{name}(dm={d_mviab:.4f},ds={d_surv:.4f})")
            continue

        if p_mviab >= alpha_kill and p_surv >= alpha_kill:
            if name in strong_rivals or name in ("C1a_MetaYoked", "C2a_MetaWriteBlock", "C2c_SelfMonitorOff"):
                has_kill = True
                reasons.append(f"no_advantage_ge_005:{name}(pm={p_mviab:.4f},ps={p_surv:.4f})")
            else:
                has_mixed = True
                reasons.append(f"struct_control_no_sig:{name}(pm={p_mviab:.4f},ps={p_surv:.4f})")
        elif p_mviab < alpha_pass and p_surv < alpha_pass:
            continue
        elif p_mviab < alpha_pass or p_surv < alpha_pass:
            # One co-primary metric passes at 0.01, the other does not
            other_p = max(p_mviab, p_surv)
            if other_p < alpha_kill:
                has_inconc = True
                reasons.append(f"grey_zone_split:{name}(pm={p_mviab:.4f},ps={p_surv:.4f})")
            else:
                has_mixed = True
                reasons.append(f"mixed_coprimary:{name}(pm={p_mviab:.4f},ps={p_surv:.4f})")
        else:
            has_inconc = True
            reasons.append(f"grey_zone_001_005:{name}(pm={p_mviab:.4f},ps={p_surv:.4f})")

    if has_kill:
        verdict = "KILL"
    elif has_mixed:
        verdict = "MIXED"
    elif has_inconc:
        verdict = "INCONCLUSIVE"
    else:
        verdict = "PASS"
    return {"verdict": verdict, "reasons": reasons}
