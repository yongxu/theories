"""Algorithm 2: Selection-filter bias inversion & strictly monotone adversarial sign bounds.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO floating-point literals or float() conversions
- ZERO bare `assert` statements
- Fast-reversal anti-reverse-causation filter (`fast_reversal_excluded`)
- True Kampala selection shift (`r_ret - r_full`) strictly separated from the
  algebraic extreme upper bound (`r_ret - r_itt`; NOT used as a hypothesis test!)
- Clamped exit-health inversion ceiling `r_exit_star` in `[0, 1]` with 3 regimes
- Complete-case exact integer Wilcoxon signed-rank DP (`O(n^4)` bit complexity)
- UNIQUE valid adversarial worst-case missingness certificate: strictly monotone
  exact two-sided binomial sign test on pointwise lower bounds `delta_sel_min`
  (lower-bound Wilcoxon reported ONLY as non-monotone sensitivity scenario).
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Sequence

from .schemas import CouplingRecourseGraph, ExactCohortCounts, format_fraction


def exact_two_sided_sign_test(values: Sequence[Fraction]) -> dict[str, Any]:
    """Strictly monotone exact two-sided binomial sign test (zero floats)."""
    n_pos = sum(1 for v in values if v > 0)
    n_neg = sum(1 for v in values if v < 0)
    n_zero = len(values) - n_pos - n_neg
    m = n_pos + n_neg
    if m == 0:
        return {
            "n_pos": 0,
            "n_neg": 0,
            "n_zero": n_zero,
            "m_nonzero": 0,
            "p_two_sided": "1/1",
            "_p_q": Fraction(1, 1),
        }
    k_min = n_pos if n_pos <= n_neg else n_neg
    tail = sum(math.comb(m, k) for k in range(k_min + 1))
    p_q = min(Fraction(1, 1), Fraction(2 * tail, 1 << m))
    return {
        "n_pos": n_pos,
        "n_neg": n_neg,
        "n_zero": n_zero,
        "m_nonzero": m,
        "p_two_sided": format_fraction(p_q),
        "_p_q": p_q,
    }


def exact_wilcoxon_signed_rank_dp(diffs: Sequence[Fraction]) -> dict[str, Any]:
    """Exact two-sided Wilcoxon signed-rank test via integer 2x-rank subset-sum DP.

    Bit complexity: O(n^4) (O(n^3) additions of O(n)-bit exact integers);
    bit space: O(n^3). Handles arbitrary ties exactly with zero floats.
    NOTE: Wilcoxon is NOT monotone in pointwise lower bounds; NEVER use on
    pointwise lower bounds as an adversarial worst-case certificate.
    """
    nz = [d for d in diffs if d != 0]
    n = len(nz)
    if n == 0:
        return {
            "n_nonzero": 0,
            "W_plus": "0/1",
            "W_minus": "0/1",
            "p_two_sided": "1/1",
            "_p_q": Fraction(1, 1),
            "_w_plus_q": Fraction(0, 1),
            "_w_minus_q": Fraction(0, 1),
        }
    items = sorted(((abs(d), 1 if d > 0 else -1) for d in nz), key=lambda pair: pair[0])
    two_ranks: list[tuple[int, int]] = []
    i = 0
    while i < n:
        j = i
        while j + 1 < n and items[j + 1][0] == items[i][0]:
            j += 1
        # Twice the average 1-based rank is ALWAYS an exact integer: (i+1) + (j+1)
        avg_rank_x2 = (i + 1) + (j + 1)
        for k in range(i, j + 1):
            two_ranks.append((avg_rank_x2, items[k][1]))
        i = j + 1

    total_w2 = sum(r2 for r2, _ in two_ranks)
    w_plus_x2 = sum(r2 for r2, sgn in two_ranks if sgn > 0)
    w_minus_x2 = total_w2 - w_plus_x2
    target = w_plus_x2 if w_plus_x2 <= w_minus_x2 else w_minus_x2

    dp = [0] * (total_w2 + 1)
    dp[0] = 1
    for r2, _ in two_ranks:
        for s in range(total_w2, r2 - 1, -1):
            dp[s] += dp[s - r2]

    tail_ways = sum(dp[s] for s in range(target + 1))
    p_q = min(Fraction(1, 1), Fraction(2 * tail_ways, 1 << n))
    w_plus_q = Fraction(w_plus_x2, 2)
    w_minus_q = Fraction(w_minus_x2, 2)
    return {
        "n_nonzero": n,
        "W_plus": format_fraction(w_plus_q),
        "W_minus": format_fraction(w_minus_q),
        "p_two_sided": format_fraction(p_q),
        "_p_q": p_q,
        "_w_plus_q": w_plus_q,
        "_w_minus_q": w_minus_q,
    }


def analyze_single_event_selection(
    event_id: str,
    cohort: ExactCohortCounts,
    recourse_graph: CouplingRecourseGraph | None = None,
) -> dict[str, Any]:
    """Compute exact selection-bias inversion and DE-37 adversarial bounds for one event."""
    captured_silence = (
        recourse_graph.all_feedback_channels_captured()
        if recourse_graph is not None
        else None
    )

    if cohort.fast_reversal_excluded:
        return {
            "event_id": event_id,
            "status": "FAST_REVERSAL_EXCLUDED_FROM_C3B",
            "eligible_for_t3": False,
            "captured_silence_confounded": captured_silence,
        }

    n_obj = cohort.n_pre_obj
    n_non = cohort.n_pre_non
    n_pre = n_obj + n_non
    n_ret = cohort.retained_total_den
    if n_obj == 0 or n_non == 0 or n_ret == 0:
        return {
            "event_id": event_id,
            "status": "WEI_EMPTY_COHORT",
            "eligible_for_t3": False,
            "captured_silence_confounded": captured_silence,
        }

    # Known confirmed exits vs unverified unknowns (DE-37)
    e_obj_known = n_obj - cohort.n_ret_obj - cohort.n_unk_obj
    e_non_known = n_non - cohort.n_ret_non - cohort.n_unk_non

    # Complete-case observed attrition gap (over confirmed destinations only if available)
    n_obj_known = n_obj - cohort.n_unk_obj
    n_non_known = n_non - cohort.n_unk_non
    if n_obj_known == 0 or n_non_known == 0:
        return {
            "event_id": event_id,
            "status": "WEI_ALL_UNVERIFIED_SUBGROUP",
            "eligible_for_t3": False,
            "captured_silence_confounded": captured_silence,
        }

    delta_sel_obs = Fraction(e_obj_known, n_obj_known) - Fraction(e_non_known, n_non_known)
    # Sharp adversarial bounds over unknown_unverified assignments
    delta_sel_min = Fraction(e_obj_known, n_obj) - Fraction(
        e_non_known + cohort.n_unk_non, n_non
    )
    delta_sel_max = Fraction(e_obj_known + cohort.n_unk_obj, n_obj) - Fraction(
        e_non_known, n_non
    )

    # Retained vs ITT vs true Kampala shift
    s_ret = cohort.retained_healthy_num
    s_pre = cohort.pre_baseline_healthy_num
    n_out = n_pre - n_ret
    r_ret = Fraction(s_ret, n_ret)
    r_pre = Fraction(s_pre, n_pre)
    r_itt = Fraction(s_ret, n_pre)
    manski_lo = Fraction(s_ret, n_pre)
    manski_hi = Fraction(s_ret + n_out, n_pre)

    # Extreme upper bound assuming 100% exited are unhealthy (descriptive only, NOT a test)
    delta_echo_max = r_ret - r_itt

    # True Kampala shift ONLY if actual full-cohort outcome rate is observed
    delta_kampala_q: Fraction | None = None
    if cohort.full_pre_healthy_num is not None:
        r_full = Fraction(cohort.full_pre_healthy_num, n_pre)
        delta_kampala_q = r_ret - r_full

    # Clamped counterfactual exit-health ceiling r_exit* in [0, 1]
    r_exit_regime = "NO_APPARENT_INCREASE_OR_NO_EXIT"
    r_exit_raw_str: str | None = None
    r_exit_clamped_str: str | None = None
    if r_ret > r_pre and n_out > 0:
        r_raw = Fraction(s_pre - s_ret, n_out)
        r_exit_raw_str = format_fraction(r_raw)
        if r_raw < 0:
            r_exit_regime = "INFEASIBLE_BY_PURE_SELECTION"
            r_exit_clamped_str = None
        elif r_raw <= Fraction(1, 1):
            r_exit_regime = "FEASIBLE_SELECTION_CEILING"
            r_exit_clamped_str = format_fraction(r_raw)
        else:
            r_exit_regime = "TRIVIALLY_COMPATIBLE_ANY_EXIT_RATE"
            r_exit_clamped_str = "1/1"

    return {
        "event_id": event_id,
        "status": "SCORED",
        "eligible_for_t3": True,
        "delta_sel_obs": format_fraction(delta_sel_obs),
        "delta_sel_min": format_fraction(delta_sel_min),
        "delta_sel_max": format_fraction(delta_sel_max),
        "_obs_q": delta_sel_obs,
        "_min_q": delta_sel_min,
        "_max_q": delta_sel_max,
        "r_ret": format_fraction(r_ret),
        "r_pre": format_fraction(r_pre),
        "r_itt": format_fraction(r_itt),
        "manski_true_health_bounds": [format_fraction(manski_lo), format_fraction(manski_hi)],
        "delta_kampala_observed": (
            format_fraction(delta_kampala_q) if delta_kampala_q is not None else None
        ),
        "delta_echo_max_upper_bound": format_fraction(delta_echo_max),
        "r_exit_inversion_regime": r_exit_regime,
        "r_exit_raw": r_exit_raw_str,
        "r_exit_clamped_ceiling": r_exit_clamped_str,
        "captured_silence_confounded": captured_silence,
    }


def evaluate_t3_selection_cohort(
    analyses: Sequence[dict[str, Any]],
    min_nonzero_preferred: int = 10,
    min_nonzero_floor: int = 6,
) -> dict[str, Any]:
    """Run T3 (H_SC): complete-case Wilcoxon DP + strictly monotone exact sign test on min bounds."""
    eligible = [a for a in analyses if a.get("eligible_for_t3") is True]
    obs_diffs = [a["_obs_q"] for a in eligible]
    min_diffs = [a["_min_q"] for a in eligible]

    wilcox_obs = exact_wilcoxon_signed_rank_dp(obs_diffs)
    sign_adv = exact_two_sided_sign_test(min_diffs)
    # Non-monotone sensitivity scenario ONLY (never an adversarial worst-case certificate)
    wilcox_min_sens = exact_wilcoxon_signed_rank_dp(min_diffs)

    n_nz = wilcox_obs["n_nonzero"]
    alpha = Fraction(1, 20)
    if n_nz < min_nonzero_floor:
        verdict = "SUPPLY_LIMITED_TELEMETRY"
        pass_t3 = False
    else:
        obs_ok = (wilcox_obs["_w_plus_q"] > wilcox_obs["_w_minus_q"]) and (
            wilcox_obs["_p_q"] < alpha
        )
        adv_sign_ok = (sign_adv["n_pos"] > sign_adv["n_neg"]) and (sign_adv["_p_q"] < alpha)
        pass_t3 = obs_ok and adv_sign_ok
        verdict = "PASS_T3" if pass_t3 else "DEFEATED_T3"

    def _strip_internal(d: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_")}

    return {
        "verdict": verdict,
        "pass_t3": pass_t3,
        "eligible_events": len(eligible),
        "meets_preferred_n10": n_nz >= min_nonzero_preferred,
        "complete_case_wilcoxon": _strip_internal(wilcox_obs),
        "adversarial_worst_case_sign_test": _strip_internal(sign_adv),
        "sensitivity_only_lower_bound_wilcoxon": _strip_internal(wilcox_min_sens),
        "monotonicity_note": (
            "Exact two-sided binomial sign test on delta_sel_min is the sole monotone "
            "adversarial worst-case certificate; lower-bound Wilcoxon is sensitivity-only."
        ),
        "per_event": [_strip_internal(a) for a in analyses],
    }
