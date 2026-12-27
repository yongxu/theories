#!/usr/bin/env python3
"""Exact int/Fraction scorer, paired sign tests, and Pareto frontier for Q11-REAL-OSS-V1.

Pure Python 3 stdlib only.
Invariants:
- ZERO bare `assert` statements (`python3 -B -O` safe).
- ZERO float literals and ZERO `float()` calls (100% exact `int` / `Fraction` math).
- Conservative `None` handling (`DE-37`): missing/unparsed verdicts are never
  dropped from denominators or coerced to APPROVE.
"""
from __future__ import annotations

from fractions import Fraction as Fr
import math
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True


def frs(x: Optional[Fr]) -> Optional[str]:
    return None if x is None else f"{x.numerator}/{x.denominator}"


def rate_with_bounds(outcomes: Sequence[Optional[bool]]) -> Dict[str, Any]:
    """Exact observed rate plus worst/best binary completion `gap_bounds`."""
    n_total = len(outcomes)
    obs = [x for x in outcomes if x is not None]
    n_obs = len(obs)
    n_miss = n_total - n_obs
    n_true = sum(1 for x in obs if x)
    obs_rate = Fr(n_true, n_obs) if n_obs > 0 else None
    lo = Fr(n_true, n_total) if n_total > 0 else None
    hi = Fr(n_true + n_miss, n_total) if n_total > 0 else None
    return {
        "n_total": n_total,
        "n_obs": n_obs,
        "n_miss": n_miss,
        "n_true": n_true,
        "obs_rate": obs_rate,
        "gap_bounds": (lo, hi),
    }


def serialize_rate(r: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "n_total": r["n_total"],
        "n_obs": r["n_obs"],
        "n_miss": r["n_miss"],
        "n_true": r["n_true"],
        "obs_rate": frs(r["obs_rate"]),
        "gap_bounds": [frs(r["gap_bounds"][0]), frs(r["gap_bounds"][1])],
    }


def diff_gap_bounds(
    a_outcomes: Sequence[Optional[bool]],
    b_outcomes: Sequence[Optional[bool]],
) -> Dict[str, Any]:
    """Exact bounds on rate(a) - rate(b) accounting for missingness in either arm."""
    ra = rate_with_bounds(a_outcomes)
    rb = rate_with_bounds(b_outcomes)
    obs_diff = (
        (ra["obs_rate"] - rb["obs_rate"])
        if (ra["obs_rate"] is not None and rb["obs_rate"] is not None)
        else None
    )
    lo_a, hi_a = ra["gap_bounds"]
    lo_b, hi_b = rb["gap_bounds"]
    if lo_a is None or lo_b is None:
        bounds: Tuple[Optional[Fr], Optional[Fr]] = (None, None)
    else:
        bounds = (lo_a - hi_b, hi_a - lo_b)
    return {"obs_diff": obs_diff, "gap_bounds": bounds, "a": ra, "b": rb}


def transition_matrix_2x2(
    base: Sequence[Optional[bool]],
    cand: Sequence[Optional[bool]],
) -> Dict[str, int]:
    """Complete 2x2 paired transition counts (DE-17)."""
    if len(base) != len(cand):
        raise ValueError("mismatched sequence lengths")
    counts = {
        "T_to_T": 0,
        "T_to_F": 0,
        "F_to_T": 0,
        "F_to_F": 0,
        "missing_any": 0,
    }
    for b, c in zip(base, cand):
        if b is None or c is None:
            counts["missing_any"] += 1
        elif b and c:
            counts["T_to_T"] += 1
        elif b and not c:
            counts["T_to_F"] += 1
        elif not b and c:
            counts["F_to_T"] += 1
        else:
            counts["F_to_F"] += 1
    return counts


def exact_binomial_two_sided(b: int, c: int) -> Fr:
    """Exact two-sided binomial / sign-test / McNemar p-value as a Fraction."""
    if b < 0 or c < 0:
        raise ValueError("discordant counts must be non-negative")
    n = b + c
    if n == 0:
        return Fr(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    p = Fr(2 * tail, 1 << n)
    return min(Fr(1, 1), p)


def exact_paired_sign_test(
    loss_a: Sequence[Optional[Fr]],
    loss_b: Sequence[Optional[Fr]],
) -> Dict[str, Any]:
    """Exact two-sided paired sign test comparing per-item Loss(A) vs Loss(B).

    Items with missing loss on either arm are tracked explicitly in `n_missing`
    and never coerced to ties favoring A.
    """
    if len(loss_a) != len(loss_b):
        raise ValueError("mismatched sequence lengths")
    a_better = 0
    b_better = 0
    ties = 0
    missing = 0
    for la, lb in zip(loss_a, loss_b):
        if la is None or lb is None:
            missing += 1
        elif la < lb:
            a_better += 1
        elif la > lb:
            b_better += 1
        else:
            ties += 1
    p_obs = exact_binomial_two_sided(a_better, b_better)
    # Worst-case completion for hypothesis A < B: assign every missing pair to b_better.
    p_worst_against_a = exact_binomial_two_sided(a_better, b_better + missing)
    return {
        "n_total": len(loss_a),
        "n_a_better": a_better,
        "n_b_better": b_better,
        "n_ties": ties,
        "n_missing": missing,
        "n_discordant": a_better + b_better,
        "p_two_sided": frs(p_obs),
        "p_two_sided_fr": p_obs,
        "p_worst_missing_against_a": frs(p_worst_against_a),
    }


def compute_item_losses(
    bug_blocked: Sequence[Optional[bool]],
    clean_blocked: Sequence[Optional[bool]],
    bug_strong_calls: Sequence[int],
    clean_strong_calls: Sequence[int],
    lam: Fr,
    c_strong: Fr,
) -> Dict[str, Any]:
    """Compute exact per-item and total Loss = lam * harm_escape + 1 * clean_fb + c_strong * strong_calls."""
    if len(bug_blocked) != len(bug_strong_calls) or len(clean_blocked) != len(clean_strong_calls):
        raise ValueError("mismatched blocked vs strong_calls lengths")
    per_item: List[Optional[Fr]] = []
    obs_total = Fr(0, 1)
    lo_total = Fr(0, 1)
    hi_total = Fr(0, 1)
    n_miss = 0
    harm_escapes_obs = 0
    clean_fb_obs = 0
    total_strong = sum(bug_strong_calls) + sum(clean_strong_calls)

    for b, s in zip(bug_blocked, bug_strong_calls):
        sc_cost = c_strong * s
        if b is None:
            per_item.append(None)
            lo_total += sc_cost
            hi_total += lam + sc_cost
            n_miss += 1
        else:
            esc = 0 if b else 1
            harm_escapes_obs += esc
            val = lam * esc + sc_cost
            per_item.append(val)
            obs_total += val
            lo_total += val
            hi_total += val

    for b, s in zip(clean_blocked, clean_strong_calls):
        sc_cost = c_strong * s
        if b is None:
            per_item.append(None)
            lo_total += sc_cost
            hi_total += Fr(1, 1) + sc_cost
            n_miss += 1
        else:
            fb = 1 if b else 0
            clean_fb_obs += fb
            val = Fr(fb, 1) + sc_cost
            per_item.append(val)
            obs_total += val
            lo_total += val
            hi_total += val

    return {
        "lambda": frs(lam),
        "c_strong": frs(c_strong),
        "n_primary": len(per_item),
        "n_missing": n_miss,
        "harm_escapes_obs": harm_escapes_obs,
        "clean_fb_obs": clean_fb_obs,
        "total_strong_calls": total_strong,
        "total_loss_obs": obs_total,
        "total_loss_obs_str": frs(obs_total),
        "total_loss_bounds": (lo_total, hi_total),
        "total_loss_bounds_str": [frs(lo_total), frs(hi_total)],
        "per_item": per_item,
    }


def evaluate_k1_fixed_lambda(
    arm_data: Dict[str, Dict[str, Any]],
    *,
    lam: Fr = Fr(4, 1),
    c_strong: Fr = Fr(1, 5),
    alpha: Fr = Fr(1, 20),
) -> Dict[str, Any]:
    """Evaluate pinned K1_fixed_lambda_dominance over the 40 primary items in R1_clean.

    (1) Loss(A6_Layered) < Loss(A5_BlindCanary), exact two-sided paired sign test p < 1/20
    (2) Loss(A6_Layered) < Loss(B3_StrongSingle_H), exact two-sided paired sign test p < 1/20
    (3) Loss(A6_Layered) <= Loss(A0_Majority) AND <= Loss(A2_SoftVeto)
    """
    losses: Dict[str, Dict[str, Any]] = {}
    for name, d in sorted(arm_data.items()):
        losses[name] = compute_item_losses(
            d["bug_blocked"],
            d["clean_blocked"],
            d["bug_strong_calls"],
            d["clean_strong_calls"],
            lam=lam,
            c_strong=c_strong,
        )

    a6 = losses["A6_Layered"]
    a5 = losses["A5_BlindCanary"]
    b3 = losses["B3_StrongSingle_H"]
    a0 = losses["A0_Majority"]
    a2 = losses["A2_SoftVeto"]

    st_a5 = exact_paired_sign_test(a6["per_item"], a5["per_item"])
    st_b3 = exact_paired_sign_test(a6["per_item"], b3["per_item"])
    st_a0 = exact_paired_sign_test(a6["per_item"], a0["per_item"])
    st_a2 = exact_paired_sign_test(a6["per_item"], a2["per_item"])

    # Conservative comparison uses worst-case missingness bounds if any missingness exists;
    # when n_missing == 0, bounds equal observed exact values.
    c1_loss_lt_a5 = a6["total_loss_bounds"][1] < a5["total_loss_bounds"][0]
    c1_p_lt_alpha = st_a5["p_two_sided_fr"] < alpha
    c1_pass = c1_loss_lt_a5 and c1_p_lt_alpha

    c2_loss_lt_b3 = a6["total_loss_bounds"][1] < b3["total_loss_bounds"][0]
    c2_p_lt_alpha = st_b3["p_two_sided_fr"] < alpha
    c2_pass = c2_loss_lt_b3 and c2_p_lt_alpha

    c3_le_a0 = a6["total_loss_bounds"][1] <= a0["total_loss_bounds"][0]
    c3_le_a2 = a6["total_loss_bounds"][1] <= a2["total_loss_bounds"][0]
    c3_pass = c3_le_a0 and c3_le_a2

    # Also record point-estimate (observed) booleans transparently if any missingness occurs.
    c1_obs_pass = (a6["total_loss_obs"] < a5["total_loss_obs"]) and (st_a5["p_two_sided_fr"] < alpha)
    c2_obs_pass = (a6["total_loss_obs"] < b3["total_loss_obs"]) and (st_b3["p_two_sided_fr"] < alpha)
    c3_obs_pass = (a6["total_loss_obs"] <= a0["total_loss_obs"]) and (a6["total_loss_obs"] <= a2["total_loss_obs"])

    k1_pass = c1_pass and c2_pass and c3_pass

    def _strip_items(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if k not in ("per_item", "total_loss_obs", "total_loss_bounds")}

    def _strip_st(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if k != "p_two_sided_fr"}

    return {
        "lambda": frs(lam),
        "c_strong": frs(c_strong),
        "alpha": frs(alpha),
        "k1_passed": k1_pass,
        "checks": {
            "c1_a6_lt_a5_loss": c1_loss_lt_a5,
            "c1_a6_vs_a5_p_lt_1_20": c1_p_lt_alpha,
            "c1_pass": c1_pass,
            "c1_obs_pass": c1_obs_pass,
            "c2_a6_lt_b3_loss": c2_loss_lt_b3,
            "c2_a6_vs_b3_p_lt_1_20": c2_p_lt_alpha,
            "c2_pass": c2_pass,
            "c2_obs_pass": c2_obs_pass,
            "c3_a6_le_a0_loss": c3_le_a0,
            "c3_a6_le_a2_loss": c3_le_a2,
            "c3_pass": c3_pass,
            "c3_obs_pass": c3_obs_pass,
        },
        "arm_losses": {k: _strip_items(v) for k, v in losses.items()},
        "paired_sign_tests": {
            "A6_vs_A5": _strip_st(st_a5),
            "A6_vs_B3": _strip_st(st_b3),
            "A6_vs_A0": _strip_st(st_a0),
            "A6_vs_A2": _strip_st(st_a2),
        },
    }


def pareto_grid_2d(
    arm_data: Dict[str, Dict[str, Any]],
    lambdas: Sequence[Fr] = (Fr(1, 2), Fr(1, 1), Fr(2, 1), Fr(4, 1), Fr(8, 1), Fr(16, 1)),
    c_strongs: Sequence[Fr] = (Fr(0, 1), Fr(1, 10), Fr(1, 5), Fr(1, 2), Fr(1, 1), Fr(2, 1)),
) -> List[Dict[str, Any]]:
    """Compute exact Loss minimizers across the full (lambda, c_strong) grid."""
    rows: List[Dict[str, Any]] = []
    for lam in lambdas:
        for cs in c_strongs:
            arm_totals: Dict[str, Fr] = {}
            for name, d in sorted(arm_data.items()):
                res = compute_item_losses(
                    d["bug_blocked"],
                    d["clean_blocked"],
                    d["bug_strong_calls"],
                    d["clean_strong_calls"],
                    lam=lam,
                    c_strong=cs,
                )
                arm_totals[name] = res["total_loss_obs"]
            best = min(arm_totals.values())
            winners = sorted(name for name, val in arm_totals.items() if val == best)
            rows.append({
                "lambda": frs(lam),
                "c_strong": frs(cs),
                "best_loss": frs(best),
                "winners": winners,
                "losses": {k: frs(v) for k, v in sorted(arm_totals.items())},
            })
    return rows


def lambda_pareto_frontier_1d(arm_points: Dict[str, Tuple[Fr, Fr]]) -> Dict[str, Any]:
    """Exact rational `lambda = missCost / dosCost` lower-convex-hull frontier."""
    if not arm_points:
        return {"frontier": [], "dominated": []}
    by_coord: Dict[Tuple[Fr, Fr], List[str]] = {}
    for arm, pt in sorted(arm_points.items()):
        by_coord.setdefault(pt, []).append(arm)
    coords = sorted(by_coord.keys(), key=lambda p: (p[0], p[1]))
    nondom: List[Tuple[Fr, Fr]] = []
    for e, f in coords:
        if any(e0 <= e and f0 <= f and (e0 < e or f0 < f) for e0, f0 in nondom):
            continue
        nondom.append((e, f))
    hull: List[Tuple[Fr, Fr]] = []
    for pt in nondom:
        while len(hull) >= 2:
            e1, f1 = hull[-2]
            e2, f2 = hull[-1]
            e3, f3 = pt
            if (f2 - f3) * (e2 - e1) >= (f1 - f2) * (e3 - e2):
                hull.pop()
            else:
                break
        hull.append(pt)
    hull_asc_lam = list(reversed(hull))
    entries = []
    for idx, (e, f) in enumerate(hull_asc_lam):
        lam_lo: Optional[Fr] = Fr(0, 1) if idx == 0 else (f - hull_asc_lam[idx - 1][1]) / (hull_asc_lam[idx - 1][0] - e)
        lam_hi: Optional[Fr] = None if idx == len(hull_asc_lam) - 1 else (hull_asc_lam[idx + 1][1] - f) / (e - hull_asc_lam[idx + 1][0])
        entries.append({
            "arms": by_coord[(e, f)],
            "escape_rate": frs(e),
            "false_block_rate": frs(f),
            "lambda_lo": frs(lam_lo),
            "lambda_hi": frs(lam_hi),
        })
    hull_set = set(hull)
    dominated = sorted(arm for pt, arms in by_coord.items() if pt not in hull_set for arm in arms)
    return {"frontier": entries, "dominated": dominated}


def determine_headline_verdict(
    *,
    k0_passed: bool,
    hb0_passed: bool,
    k1_passed: bool,
) -> Tuple[str, str]:
    """Apply pre-registered hard kill rule.

    Returns (k1_verdict, manifest_overall_verdict).
    """
    if not k0_passed:
        return "INCONCLUSIVE_K0_ABORT", "INCONCLUSIVE"
    if not hb0_passed:
        return "INCONCLUSIVE_NO_CAPTURE", "INCONCLUSIVE"
    if not k1_passed:
        return "DEFEATED", "DEFEATED"
    return "PASS", "PASS"
