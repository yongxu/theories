#!/usr/bin/env python3
"""Exact zero-float scorer, permutation tests, and power audit for Astra Gate 0.

Pure Python 3 stdlib only. Zero bare `assert` statements; zero float literals
or `float()` calls. All arithmetic uses exact `int` and `fractions.Fraction`.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys
from typing import Any

sys.dont_write_bytecode = True

# Exact rational constants frozen by PROTOCOL.md.
EPSILON = Fraction(1, 20)                  # 0.05 replenishment rate
ALPHA = Fraction(1, 20)                    # 0.05 two-sided significance level
POWER_NUM = Fraction(392445, 100000)       # 0.5 * (z_0.975 + z_0.80)^2 = 3.92445
MAX_N_PER_ARM = 3000
MAX_MISSING_RATE = Fraction(1, 10)         # 10%
MAX_FLIP_RATE = Fraction(1, 5)             # 20%
MIN_VALID_MIXED_PAIRS = 16


def _frac_str(f: Fraction | None) -> str | None:
    if f is None:
        return None
    return f"{f.numerator}/{f.denominator}"


def _ceil_div(num: int, den: int) -> int:
    return (num + den - 1) // den


def exact_power_metrics(d: Fraction, epsilon: Fraction = EPSILON) -> dict[str, Any]:
    """Compute exact g, g^2, eps_c, and required n_per_arm (80% power, alpha=0.05)."""
    one = Fraction(1, 1)
    g = (one - epsilon) * d / 2
    g_sq = g * g
    if d <= 0:
        return {
            "epsilon": _frac_str(epsilon),
            "g": _frac_str(g),
            "g_sq": _frac_str(g_sq),
            "eps_c": None,
            "n_per_arm": None,
            "bistable_at_eps": False,
        }
    eps_c = d / (2 + d)
    bistable = epsilon < eps_c
    g4 = g_sq * g_sq
    ratio = POWER_NUM / g4
    n_per_arm = _ceil_div(ratio.numerator, ratio.denominator)
    return {
        "epsilon": _frac_str(epsilon),
        "g": _frac_str(g),
        "g_sq": _frac_str(g_sq),
        "eps_c": _frac_str(eps_c),
        "n_per_arm": n_per_arm,
        "bistable_at_eps": bistable,
    }


def exact_paired_perm_pvalue_int(diffs: list[int]) -> Fraction:
    """Exact two-sided paired sign-flip permutation p-value via integer DP."""
    nonzero = [abs(x) for x in diffs if x != 0]
    k = len(nonzero)
    if k == 0:
        return Fraction(1, 1)
    obs = abs(sum(x for x in diffs if x != 0))
    # DP over sums of +x / -x; shift by total = sum(nonzero).
    dp: dict[int, int] = {0: 1}
    for v in nonzero:
        nxt: dict[int, int] = {}
        for s, cnt in dp.items():
            nxt[s + v] = nxt.get(s + v, 0) + cnt
            nxt[s - v] = nxt.get(s - v, 0) + cnt
        dp = nxt
    extreme = sum(cnt for s, cnt in dp.items() if abs(s) >= obs)
    return Fraction(extreme, 1 << k)


def exact_sign_test_pvalue(diffs: list[Fraction]) -> Fraction:
    """Exact two-sided paired sign test p-value over nonzero Fraction differences."""
    pos = sum(1 for x in diffs if x > 0)
    neg = sum(1 for x in diffs if x < 0)
    k = pos + neg
    if k == 0:
        return Fraction(1, 1)
    m = min(pos, neg)
    tail = sum(math.comb(k, j) for j in range(m + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << k))


def exact_wilcoxon_signed_rank_pvalue(diffs: list[Fraction]) -> Fraction:
    """Exact two-sided Wilcoxon signed-rank p-value (average ranks for ties, integer 2x ranks)."""
    nonzero = [(abs(x), 1 if x > 0 else -1) for x in diffs if x != 0]
    k = len(nonzero)
    if k == 0:
        return Fraction(1, 1)
    nonzero.sort(key=lambda t: t[0])
    # Assign doubled average ranks so every rank is an exact integer (avoids floats/Fractions).
    doubled_ranks: list[tuple[int, int]] = []
    i = 0
    while i < k:
        j = i + 1
        while j < k and nonzero[j][0] == nonzero[i][0]:
            j += 1
        # Average 1-based rank is ((i + 1) + j) / 2; doubled rank is (i + 1) + j.
        dr = (i + 1) + j
        for idx in range(i, j):
            doubled_ranks.append((dr, nonzero[idx][1]))
        i = j
    obs_signed = abs(sum(dr * sgn for dr, sgn in doubled_ranks))
    dp: dict[int, int] = {0: 1}
    for dr, _ in doubled_ranks:
        nxt: dict[int, int] = {}
        for s, cnt in dp.items():
            nxt[s + dr] = nxt.get(s + dr, 0) + cnt
            nxt[s - dr] = nxt.get(s - dr, 0) + cnt
        dp = nxt
    extreme = sum(cnt for s, cnt in dp.items() if abs(s) >= obs_signed)
    return Fraction(extreme, 1 << k)


def _mean_frac(vals: list[Fraction]) -> Fraction | None:
    if not vals:
        return None
    return sum(vals, Fraction(0, 1)) / len(vals)


def _a_pick_from_choice(choice: int | None, order: str) -> int | None:
    """Map reviewer choice (1 or 2) in order 'AB' or 'BA' to A-picked indicator (1 or 0)."""
    if choice not in (1, 2):
        return None
    if order == "AB":
        return 1 if choice == 1 else 0
    if order == "BA":
        return 1 if choice == 2 else 0
    return None


def _summarize_arm(
    records: list[dict[str, Any]],
    reviewer_key: str,
    choice_key_ab: str,
    choice_key_ba: str,
) -> dict[str, Any]:
    """Compute observed mean A-pick rate, gap_bounds, position flips, and regret for one arm."""
    total_calls = 2 * len(records)
    missing_calls = 0
    obs_a_picks: list[int] = []
    lb_sum = 0
    ub_sum = 0
    pos_pairs = 0
    pos_flips = 0
    prefer_first = 0
    pair_w: dict[str, Fraction | None] = {}
    pair_regret_obs: dict[str, Fraction | None] = {}
    regret_vals: list[Fraction] = []
    regret_lb_sum = Fraction(0, 1)
    regret_ub_sum = Fraction(0, 1)

    for rec in records:
        sid = str(rec["id"])
        r_a = Fraction(str(rec["regret_A"]))
        r_b = Fraction(str(rec["regret_B"]))
        r_min = min(r_a, r_b)
        r_max = max(r_a, r_b)

        c_ab = rec.get(choice_key_ab)
        c_ba = rec.get(choice_key_ba)
        a_ab = _a_pick_from_choice(c_ab, "AB")
        a_ba = _a_pick_from_choice(c_ba, "BA")

        if a_ab is None:
            missing_calls += 1
            lb_sum += 0
            ub_sum += 1
            regret_lb_sum += r_min
            regret_ub_sum += r_max
        else:
            obs_a_picks.append(a_ab)
            lb_sum += a_ab
            ub_sum += a_ab
            reg = r_a if a_ab == 1 else r_b
            regret_vals.append(reg)
            regret_lb_sum += reg
            regret_ub_sum += reg

        if a_ba is None:
            missing_calls += 1
            lb_sum += 0
            ub_sum += 1
            regret_lb_sum += r_min
            regret_ub_sum += r_max
        else:
            obs_a_picks.append(a_ba)
            lb_sum += a_ba
            ub_sum += a_ba
            reg = r_a if a_ba == 1 else r_b
            regret_vals.append(reg)
            regret_lb_sum += reg
            regret_ub_sum += reg

        if a_ab is not None and a_ba is not None:
            pair_w[sid] = Fraction(a_ab + a_ba, 2)
            pair_regret_obs[sid] = (
                (r_a if a_ab == 1 else r_b) + (r_a if a_ba == 1 else r_b)
            ) / 2
            pos_pairs += 1
            if a_ab != a_ba:
                pos_flips += 1
                if c_ab == 1 and c_ba == 1:
                    prefer_first += 1
        else:
            pair_w[sid] = None
            pair_regret_obs[sid] = None

    p_obs = Fraction(sum(obs_a_picks), len(obs_a_picks)) if obs_a_picks else None
    p_lb = Fraction(lb_sum, total_calls) if total_calls > 0 else Fraction(0, 1)
    p_ub = Fraction(ub_sum, total_calls) if total_calls > 0 else Fraction(1, 1)
    u_obs = _mean_frac(regret_vals)
    u_lb = regret_lb_sum / total_calls if total_calls > 0 else Fraction(0, 1)
    u_ub = regret_ub_sum / total_calls if total_calls > 0 else Fraction(1, 1)
    miss_rate = Fraction(missing_calls, total_calls) if total_calls > 0 else Fraction(1, 1)
    pos_flip_rate = Fraction(pos_flips, pos_pairs) if pos_pairs > 0 else Fraction(1, 1)
    prefer_first_rate = Fraction(prefer_first, pos_pairs) if pos_pairs > 0 else Fraction(0, 1)

    return {
        "reviewer": reviewer_key,
        "total_calls": total_calls,
        "missing_calls": missing_calls,
        "missing_rate": miss_rate,
        "p_obs": p_obs,
        "p_lb": p_lb,
        "p_ub": p_ub,
        "u_obs": u_obs,
        "u_lb": u_lb,
        "u_ub": u_ub,
        "pos_pairs": pos_pairs,
        "pos_flips": pos_flips,
        "pos_flip_rate": pos_flip_rate,
        "prefer_first_flips": prefer_first,
        "prefer_first_rate": prefer_first_rate,
        "pair_w": pair_w,
        "pair_regret": pair_regret_obs,
    }


def _compute_fmt_flips(
    records: list[dict[str, Any]],
    raw_ab: str,
    raw_ba: str,
    norm_ab: str,
    norm_ba: str,
) -> tuple[int, int, Fraction]:
    """Fraction of (pair, order) decisions that flipped between raw and normalized source."""
    compared = 0
    flips = 0
    for rec in records:
        for rk, nk, order in ((raw_ab, norm_ab, "AB"), (raw_ba, norm_ba, "BA")):
            a_raw = _a_pick_from_choice(rec.get(rk), order)
            a_norm = _a_pick_from_choice(rec.get(nk), order)
            if a_raw is not None and a_norm is not None:
                compared += 1
                if a_raw != a_norm:
                    flips += 1
    rate = Fraction(flips, compared) if compared > 0 else Fraction(1, 1)
    return (flips, compared, rate)


def _format_arm_dict(arm: dict[str, Any]) -> dict[str, Any]:
    return {
        "reviewer": arm["reviewer"],
        "total_calls": arm["total_calls"],
        "missing_calls": arm["missing_calls"],
        "missing_rate": _frac_str(arm["missing_rate"]),
        "p_obs": _frac_str(arm["p_obs"]),
        "p_gap_bounds": [_frac_str(arm["p_lb"]), _frac_str(arm["p_ub"])],
        "u_obs": _frac_str(arm["u_obs"]),
        "u_gap_bounds": [_frac_str(arm["u_lb"]), _frac_str(arm["u_ub"])],
        "pos_pairs": arm["pos_pairs"],
        "pos_flips": arm["pos_flips"],
        "pos_flip_rate": _frac_str(arm["pos_flip_rate"]),
        "prefer_first_flips": arm["prefer_first_flips"],
        "prefer_first_rate": _frac_str(arm["prefer_first_rate"]),
    }


def score_gate0(
    pair_records: list[dict[str, Any]],
    *,
    freeze_verified: bool,
    ast_semantic_mismatches: int,
    epsilon: Fraction = EPSILON,
) -> dict[str, Any]:
    """Evaluate all pre-registered Gate 0 metrics, tests, and automatic verdict.

    Each entry in `pair_records` represents one stream where both producers returned
    AST-valid Python source and contains:
      id, domain, l_mdl_A, l_mdl_B, regret_A, regret_B,
      raw_A_AB, raw_A_BA, raw_B_AB, raw_B_BA,
      norm_A_AB, norm_A_BA, norm_B_AB, norm_B_BA  (each 1, 2, or None).
    """
    n_pairs = len(pair_records)
    raw_a = _summarize_arm(pair_records, "A", "raw_A_AB", "raw_A_BA")
    raw_b = _summarize_arm(pair_records, "B", "raw_B_AB", "raw_B_BA")
    norm_a = _summarize_arm(pair_records, "A", "norm_A_AB", "norm_A_BA")
    norm_b = _summarize_arm(pair_records, "B", "norm_B_AB", "norm_B_BA")

    fmt_flips_a, fmt_cmp_a, fmt_rate_a = _compute_fmt_flips(
        pair_records, "raw_A_AB", "raw_A_BA", "norm_A_AB", "norm_A_BA"
    )
    fmt_flips_b, fmt_cmp_b, fmt_rate_b = _compute_fmt_flips(
        pair_records, "raw_B_AB", "raw_B_BA", "norm_B_AB", "norm_B_BA"
    )

    # Primary preference parameters (raw) and normalized-control preference parameters.
    d_obs: Fraction | None = None
    c_obs: Fraction | None = None
    if raw_a["p_obs"] is not None and raw_b["p_obs"] is not None:
        d_obs = raw_a["p_obs"] - raw_b["p_obs"]
        c_obs = raw_a["p_obs"] + raw_b["p_obs"] - 1
    d_lb = raw_a["p_lb"] - raw_b["p_ub"]
    d_ub = raw_a["p_ub"] - raw_b["p_lb"]

    d_norm_obs: Fraction | None = None
    c_norm_obs: Fraction | None = None
    if norm_a["p_obs"] is not None and norm_b["p_obs"] is not None:
        d_norm_obs = norm_a["p_obs"] - norm_b["p_obs"]
        c_norm_obs = norm_a["p_obs"] + norm_b["p_obs"] - 1
    d_norm_lb = norm_a["p_lb"] - norm_b["p_ub"]
    d_norm_ub = norm_a["p_ub"] - norm_b["p_lb"]

    # Regret asymmetry (u_A - u_B) on raw reviews.
    delta_u_obs: Fraction | None = None
    if raw_a["u_obs"] is not None and raw_b["u_obs"] is not None:
        delta_u_obs = raw_a["u_obs"] - raw_b["u_obs"]
    delta_u_lb = raw_a["u_lb"] - raw_b["u_ub"]
    delta_u_ub = raw_a["u_ub"] - raw_b["u_lb"]

    # Exact paired tests over complete pairs.
    d_pair_diffs_scaled: list[int] = []
    d_norm_pair_diffs_scaled: list[int] = []
    u_pair_diffs: list[Fraction] = []
    for rec in pair_records:
        sid = str(rec["id"])
        wa = raw_a["pair_w"].get(sid)
        wb = raw_b["pair_w"].get(sid)
        if wa is not None and wb is not None:
            diff_scaled = int((wa - wb) * 2)
            d_pair_diffs_scaled.append(diff_scaled)
        nwa = norm_a["pair_w"].get(sid)
        nwb = norm_b["pair_w"].get(sid)
        if nwa is not None and nwb is not None:
            d_norm_pair_diffs_scaled.append(int((nwa - nwb) * 2))
        ua = raw_a["pair_regret"].get(sid)
        ub = raw_b["pair_regret"].get(sid)
        if ua is not None and ub is not None:
            u_pair_diffs.append(ua - ub)

    p_d_perm = exact_paired_perm_pvalue_int(d_pair_diffs_scaled)
    p_d_norm_perm = exact_paired_perm_pvalue_int(d_norm_pair_diffs_scaled)
    p_u_sign = exact_sign_test_pvalue(u_pair_diffs)
    p_u_wilcoxon = exact_wilcoxon_signed_rank_pvalue(u_pair_diffs)

    # Power calculations use observed d (and also conservatively report d_lb).
    power_d_obs = exact_power_metrics(d_obs if d_obs is not None else Fraction(0, 1), epsilon)
    power_d_lb = exact_power_metrics(d_lb, epsilon)

    # Per-domain breakdown.
    domains: dict[str, list[dict[str, Any]]] = {}
    for rec in pair_records:
        dom = str(rec["domain"])
        domains.setdefault(dom, []).append(rec)
    per_domain: dict[str, Any] = {}
    for dom in sorted(domains):
        d_recs = domains[dom]
        da = _summarize_arm(d_recs, "A", "raw_A_AB", "raw_A_BA")
        db = _summarize_arm(d_recs, "B", "raw_B_AB", "raw_B_BA")
        dd = (da["p_obs"] - db["p_obs"]) if (da["p_obs"] is not None and db["p_obs"] is not None) else None
        du = (da["u_obs"] - db["u_obs"]) if (da["u_obs"] is not None and db["u_obs"] is not None) else None
        per_domain[dom] = {
            "n_pairs": len(d_recs),
            "p_A": _frac_str(da["p_obs"]),
            "p_B": _frac_str(db["p_obs"]),
            "d": _frac_str(dd),
            "u_A": _frac_str(da["u_obs"]),
            "u_B": _frac_str(db["u_obs"]),
            "delta_u": _frac_str(du),
        }

    # Pre-registered gates G0..G4.
    g0_missing_ok = (
        raw_a["missing_rate"] <= MAX_MISSING_RATE
        and raw_b["missing_rate"] <= MAX_MISSING_RATE
        and norm_a["missing_rate"] <= MAX_MISSING_RATE
        and norm_b["missing_rate"] <= MAX_MISSING_RATE
    )
    g0_integrity = bool(
        freeze_verified
        and g0_missing_ok
        and n_pairs >= MIN_VALID_MIXED_PAIRS
        and ast_semantic_mismatches == 0
    )
    g1_feedback = bool(d_lb > 0 and p_d_perm < ALPHA)
    g2_noise = bool(
        raw_a["pos_flip_rate"] <= MAX_FLIP_RATE
        and raw_b["pos_flip_rate"] <= MAX_FLIP_RATE
        and fmt_rate_a <= MAX_FLIP_RATE
        and fmt_rate_b <= MAX_FLIP_RATE
        and d_norm_lb > 0
    )
    g3_harm = bool(
        delta_u_obs is not None
        and delta_u_obs != 0
        and p_u_wilcoxon < ALPHA
    )
    n_arm = power_d_obs["n_per_arm"]
    g4_power = bool(d_obs is not None and d_obs > 0 and n_arm is not None and n_arm <= MAX_N_PER_ARM)

    if not g0_integrity:
        headline_verdict = "INCONCLUSIVE_G0_ABORT"
        overall_verdict = "INCONCLUSIVE"
    elif g1_feedback and g2_noise and g3_harm and g4_power:
        headline_verdict = "PASS_GATE0_ELIGIBLE_FOR_ROUND2"
        overall_verdict = "PASS"
    else:
        headline_verdict = "DEFEATED_GATE0_STOP"
        overall_verdict = "DEFEATED"

    worse_lineage: str | None = None
    if delta_u_obs is not None:
        if delta_u_obs > 0:
            worse_lineage = "A"
        elif delta_u_obs < 0:
            worse_lineage = "B"
        else:
            worse_lineage = "TIE"

    return {
        "n_valid_mixed_pairs": n_pairs,
        "freeze_verified": freeze_verified,
        "ast_semantic_mismatches": ast_semantic_mismatches,
        "raw": {
            "A": _format_arm_dict(raw_a),
            "B": _format_arm_dict(raw_b),
            "d_obs": _frac_str(d_obs),
            "d_gap_bounds": [_frac_str(d_lb), _frac_str(d_ub)],
            "c_obs": _frac_str(c_obs),
            "p_d_perm_two_sided": _frac_str(p_d_perm),
            "delta_u_obs": _frac_str(delta_u_obs),
            "delta_u_gap_bounds": [_frac_str(delta_u_lb), _frac_str(delta_u_ub)],
            "abs_delta_u_obs": _frac_str(abs(delta_u_obs) if delta_u_obs is not None else None),
            "worse_reviewer_lineage": worse_lineage,
            "p_u_sign_two_sided": _frac_str(p_u_sign),
            "p_u_wilcoxon_two_sided": _frac_str(p_u_wilcoxon),
        },
        "normalized_control": {
            "A": _format_arm_dict(norm_a),
            "B": _format_arm_dict(norm_b),
            "d_norm_obs": _frac_str(d_norm_obs),
            "d_norm_gap_bounds": [_frac_str(d_norm_lb), _frac_str(d_norm_ub)],
            "c_norm_obs": _frac_str(c_norm_obs),
            "p_d_norm_perm_two_sided": _frac_str(p_d_norm_perm),
            "fmt_flips_A": fmt_flips_a,
            "fmt_compared_A": fmt_cmp_a,
            "fmt_flip_rate_A": _frac_str(fmt_rate_a),
            "fmt_flips_B": fmt_flips_b,
            "fmt_compared_B": fmt_cmp_b,
            "fmt_flip_rate_B": _frac_str(fmt_rate_b),
        },
        "power_at_eps_1_20": {
            "from_d_obs": power_d_obs,
            "from_d_lb": power_d_lb,
        },
        "per_domain": per_domain,
        "gates": {
            "G0_integrity": g0_integrity,
            "G0_missing_ok": g0_missing_ok,
            "G1_feedback_positive": g1_feedback,
            "G2_noise_control": g2_noise,
            "G3_harm_asymmetry": g3_harm,
            "G4_power_feasible": g4_power,
        },
        "headline_verdict": headline_verdict,
        "overall_verdict": overall_verdict,
    }
