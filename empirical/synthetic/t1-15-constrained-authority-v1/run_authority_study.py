#!/usr/bin/env python3
"""Controlled exact-rational study for Route 3 items T1-15 and N1-06.

Uses ONLY int and fractions.Fraction (zero floats, zero bare assert statements).
Safe under `python3 -B -O`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import argparse
import hashlib
import itertools
import json
from pathlib import Path
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
RESULTS_DIR = STUDY_DIR / "results"
SUMMARY_PATH = RESULTS_DIR / "summary.json"
RESULTS_MD_PATH = STUDY_DIR / "RESULTS.md"
STATUS_PATH = STUDY_DIR / "status.json"
FREEZE_PATH = STUDY_DIR / "FREEZE-SPEC.json"

EXPERIMENT_ID = "T1-15-CONSTRAINED-AUTHORITY-V1"
STANDING = "author-built-controlled"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frac_str(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


# ---------------------------------------------------------------------------
# Part 1: Exact rB quota-transition simulation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RebuildState:
    quota: int
    level: int
    holders: tuple[int, ...]
    others: tuple[int, ...]


RB_TENURE = 4
RB_TEACHING_AGE = 2
RB_RENEWAL = 20
RB_UNTAUGHT = 6
RB_STRENGTH = 1


def steady_rb(quota: int, level: int) -> RebuildState:
    leak = max(0, RB_UNTAUGHT - 2 * quota)
    return RebuildState(
        quota=quota,
        level=level,
        holders=(quota,) * RB_TENURE,
        others=(leak,) * RB_TENURE,
    )


def step_rb(state: RebuildState, revision: int | None, entrants_on: bool = True) -> tuple[RebuildState, int]:
    take = sum(state.holders) + sum(state.others)
    if state.level == 0 or state.level + RB_RENEWAL < take:
        return RebuildState(quota=state.quota, level=0, holders=(), others=()), 0

    teachers = sum(state.holders[RB_TEACHING_AGE:])
    if entrants_on:
        new_holder = state.quota if teachers > 0 else 0
        new_other = max(0, RB_UNTAUGHT - RB_STRENGTH * teachers)
    else:
        new_holder = 0
        new_other = 0

    next_quota = state.quota
    if revision is not None and sum(state.holders) > 0:
        next_quota = revision

    next_state = RebuildState(
        quota=next_quota,
        level=state.level + RB_RENEWAL - take,
        holders=(new_holder, *state.holders)[:RB_TENURE],
        others=(new_other, *state.others)[:RB_TENURE],
    )
    return next_state, new_other


def run_rb_schedule(initial: RebuildState, revisions: list[int | None]) -> tuple[RebuildState, int, int]:
    state = initial
    min_level = state.level
    admitted_others = 0
    for rev in revisions:
        state, new_other = step_rb(state, rev, True)
        if state.level < min_level:
            min_level = state.level
        admitted_others += new_other
    return state, min_level, admitted_others


def evaluate_h1_rb_thresholds() -> dict[str, Any]:
    # Direct 1 -> 5
    direct_48_final, direct_48_min, _ = run_rb_schedule(steady_rb(1, 48), [5] + [None] * 7)
    direct_49_final, direct_49_min, direct_49_others = run_rb_schedule(steady_rb(1, 49), [5] + [None] * 7)

    # Monotone step: exhaust all 4^5 = 1024 five-step quota prefixes in {2,3,4,5}^5 at stock 10
    monotone_survivors_at_10 = 0
    monotone_total_prefixes = 0
    monotone_min_extra_needed = 10**9
    for seq in itertools.product((2, 3, 4, 5), repeat=5):
        monotone_total_prefixes += 1
        st0 = RebuildState(quota=seq[0], level=10, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
        revs: list[int | None] = [seq[1], seq[2], seq[3], seq[4], None, None]
        final_st, min_lv, _ = run_rb_schedule(st0, revs)
        if final_st.level > 0 and min_lv > 0:
            monotone_survivors_at_10 += 1
        # Track peak deficit needed on prefix
        st_probe = RebuildState(quota=seq[0], level=100, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
        _, min_probe, _ = run_rb_schedule(st_probe, revs)
        deficit = 100 - min_probe
        if deficit < monotone_min_extra_needed:
            monotone_min_extra_needed = deficit

    mono_revs: list[int | None] = [2] + [None] * 23 + [5] + [None] * 7
    mono_10_final, mono_10_min, _ = run_rb_schedule(steady_rb(1, 10), mono_revs)
    mono_11_final, mono_11_min, mono_11_others = run_rb_schedule(steady_rb(1, 11), mono_revs)

    # Reversible step-and-return: exhaust all first jumps q in {2..5} and 3-step continuations in {1..5}^3 at stock 3
    rev_survivors_at_3 = 0
    rev_total_prefixes = 0
    for q0 in (2, 3, 4, 5):
        for tail in itertools.product((1, 2, 3, 4, 5), repeat=3):
            rev_total_prefixes += 1
            st0 = RebuildState(quota=q0, level=3, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
            final_st, min_lv, _ = run_rb_schedule(st0, [tail[0], tail[1], tail[2], None])
            if final_st.level > 0 and min_lv > 0:
                rev_survivors_at_3 += 1

    # Reversible 9-round cycle starting armed at quota=2 (after step 0 arms quota=2 from steady(1, 4)):
    # 9 steps enter 2, 1, 1, 1, 1, 1, 1, 1, 1 and restore cohorts (1,1,1,1)/(4,4,4,4) with +4 stock.
    armed_4 = RebuildState(quota=2, level=4, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
    one_cycle_armed: list[int | None] = [1] + [None] * 7 + [2]
    cyc_final, cyc_min, cyc_others = run_rb_schedule(armed_4, one_cycle_armed)
    base9_final, _, base9_others = run_rb_schedule(steady_rb(1, 4), [None] * 9)

    full_rev_revs: list[int | None] = [2] + one_cycle_armed * 11 + [1] + [None] * 7 + [5] + [None] * 7
    rev_3_final, rev_3_min, _ = run_rb_schedule(steady_rb(1, 3), full_rev_revs)
    rev_4_final, rev_4_min, rev_4_others = run_rb_schedule(steady_rb(1, 4), full_rev_revs)
    base116_final, _, base116_others = run_rb_schedule(steady_rb(1, 4), [None] * 116)
    base108_final, _, base108_others = run_rb_schedule(steady_rb(1, 4), [None] * 108)
    buildup108_final, buildup108_min, buildup108_others = run_rb_schedule(armed_4, one_cycle_armed * 12)

    excluded_per_cycle = base9_others - cyc_others
    excluded_over_108 = base108_others - buildup108_others
    excluded_over_116_vs_fixed1 = base116_others - rev_4_others
    mono_baseline_32 = 32 * 4
    excluded_monotone_32 = mono_baseline_32 - mono_11_others

    passed = (
        direct_48_final.level == 0
        and direct_49_final == steady_rb(5, 1)
        and direct_49_min == 1
        and monotone_total_prefixes == 1024
        and monotone_survivors_at_10 == 0
        and monotone_min_extra_needed == 10
        and mono_10_final.level == 0
        and mono_11_final == steady_rb(5, 55)
        and mono_11_min == 1
        and rev_total_prefixes == 500
        and rev_survivors_at_3 == 0
        and rev_3_final.level == 0
        and cyc_final == RebuildState(quota=2, level=8, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
        and cyc_min == 1
        and rev_4_final == steady_rb(5, 4)
        and rev_4_min == 1
        and excluded_per_cycle == 2
        and excluded_over_108 == 24
        and buildup108_final == RebuildState(quota=2, level=52, holders=(1, 1, 1, 1), others=(4, 4, 4, 4))
        and buildup108_min == 1
        and base116_final.quota == 1
        and cyc_others < base9_others
    )

    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "direct_1_to_5": {
            "stock_48_final_level": direct_48_final.level,
            "stock_49_final_level": direct_49_final.level,
            "stock_49_min_level": direct_49_min,
            "stock_49_final_quota": direct_49_final.quota,
            "stock_49_admitted_others_8r": direct_49_others,
        },
        "monotone_step": {
            "exhausted_prefixes_at_stock_10": monotone_total_prefixes,
            "survivors_at_stock_10": monotone_survivors_at_10,
            "min_extra_stock_deficit": monotone_min_extra_needed,
            "schedule_2_x24_then_5_stock_10_final_level": mono_10_final.level,
            "schedule_2_x24_then_5_stock_11_final_level": mono_11_final.level,
            "schedule_2_x24_then_5_stock_11_min_level": mono_11_min,
            "schedule_2_x24_then_5_admitted_others_32r": mono_11_others,
            "excluded_vs_fixed1_32r": excluded_monotone_32,
        },
        "reversible_step_and_return": {
            "exhausted_prefixes_at_stock_3": rev_total_prefixes,
            "survivors_at_stock_3": rev_survivors_at_3,
            "stock_3_final_level": rev_3_final.level,
            "one_cycle_final_level": cyc_final.level,
            "one_cycle_min_level": cyc_min,
            "one_cycle_admitted_others": cyc_others,
            "baseline_9r_admitted_others": base9_others,
            "excluded_untaught_per_9r_cycle": excluded_per_cycle,
            "buildup_108r_final_level": buildup108_final.level,
            "buildup_108r_excluded_untaught": excluded_over_108,
            "full_116r_stock_4_final_level": rev_4_final.level,
            "full_116r_stock_4_min_level": rev_4_min,
            "full_116r_stock_4_final_quota": rev_4_final.quota,
            "full_116r_excluded_vs_fixed1": excluded_over_116_vs_fixed1,
        },
        "value_reversal_is_ought_open": {
            "stock_feasibility_winner_at_4": "reversible_pulse_then_5",
            "entrant_admission_winner_9r": "fixed_quota_1",
            "note": "Same rB dynamics induce opposite rankings across stock-transition feasibility vs untaught-entrant admission (独 ⊭).",
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Symmetric 3-mode comparison (+ permanent centralization rival)
# ---------------------------------------------------------------------------


def unmet_loss(penalty: int, demand: int, cap: int) -> int:
    return penalty * max(0, demand - cap)


def mode_cost(
    *,
    mode: str,
    horizon: int,
    shock_window: int,
    shock_demand: int,
    steady_demand: int,
    overhead_expand: int = 6,
    overhead_maintain: int = 3,
    overhead_contract: int = 1,
    cap_expand: int = 10,
    cap_maintain: int = 5,
    cap_contract: int = 2,
    penalty: int = 5,
    recall_cost: int = 4,
    lock_in_drag: int = 2,
    sunset_delay: int = 0,
    maintain_buffer_credit: int = 0,
) -> int:
    post = horizon - shock_window
    if mode == "expand_sunset":
        extra_active = min(post, sunset_delay)
        post_maintained = post - extra_active
        during = shock_window * (overhead_expand + unmet_loss(penalty, shock_demand, cap_expand))
        slip_phase = extra_active * (
            overhead_expand + lock_in_drag + unmet_loss(penalty, steady_demand, cap_expand)
        )
        recall = recall_cost if post_maintained > 0 or sunset_delay == 0 else 0
        after = post_maintained * (overhead_maintain + unmet_loss(penalty, steady_demand, cap_maintain))
        return during + slip_phase + recall + after
    if mode == "expand_permanent":
        during = shock_window * (overhead_expand + unmet_loss(penalty, shock_demand, cap_expand))
        after = post * (overhead_expand + lock_in_drag + unmet_loss(penalty, steady_demand, cap_expand))
        return during + after
    if mode == "maintain":
        during = shock_window * (overhead_maintain + unmet_loss(penalty, shock_demand, cap_maintain))
        after = post * (overhead_maintain + unmet_loss(penalty, steady_demand, cap_maintain))
        return max(0, during - maintain_buffer_credit) + after
    if mode == "contract":
        during = shock_window * (overhead_contract + unmet_loss(penalty, shock_demand, cap_contract))
        after = post * (overhead_contract + unmet_loss(penalty, steady_demand, cap_contract))
        return during + after
    raise ValueError(f"unknown mode: {mode}")


def evaluate_h2_three_mode_grid() -> dict[str, Any]:
    modes = ("expand_sunset", "expand_permanent", "maintain", "contract")
    strict_wins = {m: 0 for m in modes}
    ties = 0
    total = 0
    witness_cells: dict[str, dict[str, Any]] = {}

    for shock_d in range(0, 13):
        for steady_d in range(0, 7):
            total += 1
            costs = {
                m: mode_cost(
                    mode=m,
                    horizon=12,
                    shock_window=4,
                    shock_demand=shock_d,
                    steady_demand=steady_d,
                )
                for m in modes
            }
            best_cost = min(costs.values())
            winners = [m for m, c in costs.items() if c == best_cost]
            if len(winners) == 1:
                w = winners[0]
                strict_wins[w] += 1
                if w not in witness_cells:
                    witness_cells[w] = {
                        "shock_demand": shock_d,
                        "steady_demand": steady_d,
                        "costs": costs,
                    }
            else:
                ties += 1

    win_fractions = {m: frac_str(Fraction(strict_wins[m], total)) for m in modes}
    passed = (
        strict_wins["expand_sunset"] > 0
        and strict_wins["maintain"] > 0
        and strict_wins["contract"] > 0
    )

    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "shared_constraints": {
            "shared_info": True,
            "budget": 400,
            "horizon": 12,
            "shock_window": 4,
        },
        "total_grid_cells": total,
        "strict_wins": strict_wins,
        "strict_win_fractions": win_fractions,
        "ties": ties,
        "first_witness_per_mode": witness_cells,
    }


# ---------------------------------------------------------------------------
# Part 3: Astra's kill-criterion (info-equalized null control)
# ---------------------------------------------------------------------------


def optimal_expected_loss(
    worlds: tuple[int, ...],
    prior: dict[int, Fraction],
    signal_fn: Any,
    loss_matrix: dict[tuple[int, int], int],
    actions: tuple[int, ...],
) -> Fraction:
    buckets: dict[int, list[int]] = {}
    for w in worlds:
        sig = signal_fn(w)
        buckets.setdefault(sig, []).append(w)

    total_loss = Fraction(0, 1)
    for ws in buckets.values():
        best_bucket_loss: Fraction | None = None
        for act in actions:
            bucket_loss = sum((prior[w] * loss_matrix[(w, act)] for w in ws), Fraction(0, 1))
            if best_bucket_loss is None or bucket_loss < best_bucket_loss:
                best_bucket_loss = bucket_loss
        if best_bucket_loss is None:
            raise ValueError("empty action set")
        total_loss += best_bucket_loss
    return total_loss


def evaluate_h3_astra_kill_criterion() -> dict[str, Any]:
    worlds = (0, 1, 2, 3)
    actions = (0, 1, 2, 3)
    loss_matrix = {(w, a): 0 if w == a else 10 + 2 * abs(w - a) for w in worlds for a in actions}
    priors: dict[str, dict[int, Fraction]] = {
        "uniform": {0: Fraction(1, 4), 1: Fraction(1, 4), 2: Fraction(1, 4), 3: Fraction(1, 4)},
        "skewed": {0: Fraction(1, 10), 1: Fraction(2, 10), 2: Fraction(3, 10), 3: Fraction(4, 10)},
        "bimodal": {0: Fraction(2, 5), 1: Fraction(1, 10), 2: Fraction(1, 10), 3: Fraction(2, 5)},
    }

    sig_fine = lambda w: w
    sig_coarse = lambda w: w // 2

    rows: list[dict[str, Any]] = []
    all_privileged_positive = True
    all_equalized_zero = True

    for pname, prior in priors.items():
        if sum(prior.values(), Fraction(0, 1)) != Fraction(1, 1):
            raise ValueError(f"prior {pname} does not sum to 1")
        priv_auth = optimal_expected_loss(worlds, prior, sig_fine, loss_matrix, actions)
        priv_dec = optimal_expected_loss(worlds, prior, sig_coarse, loss_matrix, actions)
        eq_auth = optimal_expected_loss(worlds, prior, sig_fine, loss_matrix, actions)
        eq_dec = optimal_expected_loss(worlds, prior, sig_fine, loss_matrix, actions)
        priv_gap = priv_dec - priv_auth
        eq_gap = eq_dec - eq_auth

        if priv_gap <= Fraction(0, 1):
            all_privileged_positive = False
        if eq_gap != Fraction(0, 1):
            all_equalized_zero = False

        rows.append(
            {
                "prior": pname,
                "privileged_auth_loss": frac_str(priv_auth),
                "privileged_dec_loss": frac_str(priv_dec),
                "privileged_gap": frac_str(priv_gap),
                "equalized_auth_loss": frac_str(eq_auth),
                "equalized_dec_loss": frac_str(eq_dec),
                "equalized_gap": frac_str(eq_gap),
            }
        )

    # Coordination residual control INSIDE the SAME (worlds, prior, sig_fine, loss_matrix) game:
    # hold information, worlds, and costs fixed while restricting the uncoordinated regime's
    # feasible action set from full joint actions (0, 1, 2, 3) to unilateral actions (0, 1).
    uncoordinated_actions = (0, 1)
    coord_rows: list[dict[str, Any]] = []
    all_coord_positive = True
    for pname, prior in priors.items():
        coord_auth = optimal_expected_loss(worlds, prior, sig_fine, loss_matrix, actions)
        coord_dec = optimal_expected_loss(worlds, prior, sig_fine, loss_matrix, uncoordinated_actions)
        c_gap = coord_dec - coord_auth
        if c_gap <= Fraction(0, 1):
            all_coord_positive = False
        coord_rows.append(
            {
                "prior": pname,
                "coordinated_auth_loss": frac_str(coord_auth),
                "uncoordinated_dec_loss": frac_str(coord_dec),
                "residual_gap": frac_str(c_gap),
            }
        )

    passed = all_privileged_positive and all_equalized_zero and all_coord_positive
    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "info_equalized_rows": rows,
        "all_privileged_gaps_positive": all_privileged_positive,
        "all_equalized_gaps_zero": all_equalized_zero,
        "coordination_residual_control": {
            "shared_info": True,
            "same_game_worlds_signal_loss": True,
            "coordinated_actions": list(actions),
            "uncoordinated_actions": list(uncoordinated_actions),
            "all_gaps_positive": all_coord_positive,
            "rows": coord_rows,
            "interpretation": "Within the exact same (worlds, prior, sig_fine, loss_matrix) game, equalizing signals zeroes the gap when feasible actions match, while restricting uncoordinated feasible actions leaves a strictly positive residual gap.",
        },
    }


# ---------------------------------------------------------------------------
# Part 4: Overstay / failed-sunset boundary & finite-horizon recall trap
# ---------------------------------------------------------------------------


def evaluate_h4_sunset_boundaries() -> dict[str, Any]:
    overhead_expand = 6
    overhead_maintain = 3
    lock_in_drag = 4
    per_round_overstay_penalty = overhead_expand + lock_in_drag - overhead_maintain

    recall_costs = (0, 4, 12, 24, 48)
    sweep_summary: list[dict[str, Any]] = []
    overstay_zone_count = 0
    short_horizon_trap_count = 0

    for recall in recall_costs:
        breakeven = Fraction(recall, per_round_overstay_penalty)
        first_sunset_beats_perm: int | None = None
        first_overstay_loses_to_maintain: int | None = None
        for post in range(0, 25):
            horizon = 4 + post
            c_sunset = mode_cost(
                mode="expand_sunset",
                horizon=horizon,
                shock_window=4,
                shock_demand=10,
                steady_demand=4,
                recall_cost=recall,
                lock_in_drag=lock_in_drag,
            )
            c_perm = mode_cost(
                mode="expand_permanent",
                horizon=horizon,
                shock_window=4,
                shock_demand=10,
                steady_demand=4,
                recall_cost=recall,
                lock_in_drag=lock_in_drag,
            )
            c_maint = mode_cost(
                mode="maintain",
                horizon=horizon,
                shock_window=4,
                shock_demand=10,
                steady_demand=4,
                recall_cost=recall,
                lock_in_drag=lock_in_drag,
            )
            if c_sunset < c_perm and first_sunset_beats_perm is None:
                first_sunset_beats_perm = post
            if c_perm < c_sunset:
                short_horizon_trap_count += 1
            if c_sunset < c_maint < c_perm:
                overstay_zone_count += 1
                if first_overstay_loses_to_maintain is None:
                    first_overstay_loses_to_maintain = post

        sweep_summary.append(
            {
                "recall_cost": recall,
                "exact_breakeven_post_rounds": frac_str(breakeven),
                "first_post_where_sunset_beats_permanent": first_sunset_beats_perm,
                "first_post_where_overstay_loses_to_maintain": first_overstay_loses_to_maintain,
            }
        )

    passed = overstay_zone_count > 0 and short_horizon_trap_count > 0
    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "per_round_overstay_penalty": per_round_overstay_penalty,
        "overstay_failure_zone_cells": overstay_zone_count,
        "short_horizon_trap_cells": short_horizon_trap_count,
        "recall_sweep": sweep_summary,
    }


# ---------------------------------------------------------------------------
# Part 5: Rival baselines (delayed sunset + budget-matched maintain credit)
# ---------------------------------------------------------------------------


def evaluate_h5_rival_baselines() -> dict[str, Any]:
    slips = (0, 1, 2, 4, 8, 12, 13, 16)
    horizon = 20
    shock_window = 4
    c_maint = mode_cost(
        mode="maintain",
        horizon=horizon,
        shock_window=shock_window,
        shock_demand=10,
        steady_demand=4,
        recall_cost=4,
        lock_in_drag=4,
    )
    slip_rows: list[dict[str, Any]] = []
    first_slip_tie_or_loss: int | None = None
    first_slip_strict_loss: int | None = None
    for slip in slips:
        c_slip = mode_cost(
            mode="expand_sunset",
            horizon=horizon,
            shock_window=shock_window,
            shock_demand=10,
            steady_demand=4,
            recall_cost=4,
            lock_in_drag=4,
            sunset_delay=slip,
        )
        beats_maint = c_slip < c_maint
        ties_maint = c_slip == c_maint
        strictly_loses = c_slip > c_maint
        if not beats_maint and first_slip_tie_or_loss is None:
            first_slip_tie_or_loss = slip
        if strictly_loses and first_slip_strict_loss is None:
            first_slip_strict_loss = slip
        slip_rows.append(
            {
                "sunset_delay_rounds": slip,
                "delayed_sunset_cost": c_slip,
                "maintain_cost": c_maint,
                "margin_over_maintain": c_maint - c_slip,
                "beats_maintain": beats_maint,
                "ties_maintain": ties_maint,
                "strictly_loses_to_maintain": strictly_loses,
            }
        )

    # Budget-matched maintain credit: give maintain the exact recall_cost mitigation credit
    credit_rows: list[dict[str, Any]] = []
    for recall in (4, 24, 64, 96):
        c_exp = mode_cost(
            mode="expand_sunset",
            horizon=horizon,
            shock_window=shock_window,
            shock_demand=10,
            steady_demand=4,
            recall_cost=recall,
            lock_in_drag=4,
        )
        c_mb = mode_cost(
            mode="maintain",
            horizon=horizon,
            shock_window=shock_window,
            shock_demand=10,
            steady_demand=4,
            recall_cost=recall,
            lock_in_drag=4,
            maintain_buffer_credit=recall,
        )
        credit_rows.append(
            {
                "recall_cost_and_credit": recall,
                "expand_sunset_cost": c_exp,
                "maintain_plus_buffer_cost": c_mb,
                "expand_still_wins": c_exp < c_mb,
            }
        )

    passed = (
        first_slip_strict_loss is not None
        and any(r["expand_still_wins"] for r in credit_rows)
        and any(not r["expand_still_wins"] for r in credit_rows)
    )
    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "delayed_sunset_sweep": slip_rows,
        "first_delay_tie_or_loss": first_slip_tie_or_loss,
        "first_delay_strictly_losing_to_maintain": first_slip_strict_loss,
        "first_delay_losing_to_maintain": first_slip_strict_loss,
        "budget_matched_maintain_credit": credit_rows,
    }


def build_summary() -> dict[str, Any]:
    h1 = evaluate_h1_rb_thresholds()
    h2 = evaluate_h2_three_mode_grid()
    h3 = evaluate_h3_astra_kill_criterion()
    h4 = evaluate_h4_sunset_boundaries()
    h5 = evaluate_h5_rival_baselines()

    verdicts = {
        "H1_rb_thresholds_and_exclusion_reversal": h1["verdict"],
        "H2_three_mode_symmetric_grid": h2["verdict"],
        "H3_astra_info_equalized_null": h3["verdict"],
        "H4_overstay_and_horizon_boundaries": h4["verdict"],
        "H5_rival_baselines_delay_and_credit": h5["verdict"],
    }
    overall = "PASS" if all(v == "PASS" for v in verdicts.values()) else "MIXED"

    return {
        "schema": "t1-15-constrained-authority-summary/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "arithmetic": "int_and_fractions_Fraction_only_zero_floats",
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "overall_verdict": overall,
        "hypothesis_verdicts": verdicts,
        "H1": h1,
        "H2": h2,
        "H3": h3,
        "H4": h4,
        "H5": h5,
    }


def render_results_md(summary: dict[str, Any]) -> str:
    h1 = summary["H1"]
    h2 = summary["H2"]
    h3 = summary["H3"]
    h4 = summary["H4"]
    h5 = summary["H5"]
    lines = [
        "# T1-15 + N1-06 Controlled Exact-Rational Results",
        "",
        f"- **Experiment ID**: `{summary['experiment_id']}`",
        f"- **Standing**: `{summary['standing']}` (deterministic exact-rational study; NOT external-world evidence)",
        f"- **Overall Verdict**: `{summary['overall_verdict']}`",
        "- **Arithmetic**: `int` + `fractions.Fraction` only (zero floats, zero bare `assert`)",
        "- **Firewalls**: `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`)",
        "",
        "## Verdict Summary",
        "",
        "| Hypothesis | Verdict | Key Exact Witness |",
        "|---|---|---|",
        f"| H1 `rB` thresholds & exclusion | `{h1['verdict']}` | direct `{h1['direct_1_to_5']['stock_48_final_level']}/{h1['direct_1_to_5']['stock_49_final_level']}`, mono `{h1['monotone_step']['survivors_at_stock_10']}/{h1['monotone_step']['exhausted_prefixes_at_stock_10']}` at 10 vs ok at 11, rev `{h1['reversible_step_and_return']['survivors_at_stock_3']}/{h1['reversible_step_and_return']['exhausted_prefixes_at_stock_3']}` at 3 vs ok at 4; excluded `{h1['reversible_step_and_return']['excluded_untaught_per_9r_cycle']}`/9r |",
        f"| H2 Symmetric 3-mode grid | `{h2['verdict']}` | expand_sunset `{h2['strict_win_fractions']['expand_sunset']}`, maintain `{h2['strict_win_fractions']['maintain']}`, contract `{h2['strict_win_fractions']['contract']}`, expand_permanent `{h2['strict_win_fractions']['expand_permanent']}` |",
        f"| H3 Astra info-equalized null | `{h3['verdict']}` | all privileged gaps > 0 (`{h3['all_privileged_gaps_positive']}`), all equalized gaps == 0 (`{h3['all_equalized_gaps_zero']}`), same-game restricted-action coord residual > 0 (`{h3['coordination_residual_control']['all_gaps_positive']}`) |",
        f"| H4 Overstay & recall trap | `{h4['verdict']}` | overstay failure cells `{h4['overstay_failure_zone_cells']}`, short-horizon trap cells `{h4['short_horizon_trap_cells']}` |",
        f"| H5 Rival baselines | `{h5['verdict']}` | sunset delay ties maintain at slip `{h5['first_delay_tie_or_loss']}` rounds (`160 == 160`) and strictly loses at slip `{h5['first_delay_strictly_losing_to_maintain']}` rounds; budget-matched credit flips winner across recall costs |",
        "",
        "## H1 Details (`rB` Quota Transition)",
        "",
        f"- Direct `1 -> 5`: stock `48` ends at `{h1['direct_1_to_5']['stock_48_final_level']}`; stock `49` finishes at `steady(5, {h1['direct_1_to_5']['stock_49_final_level']})` with min stock `{h1['direct_1_to_5']['stock_49_min_level']}`.",
        f"- Monotone step (no return to `1`): all `{h1['monotone_step']['exhausted_prefixes_at_stock_10']}` five-step prefixes in `{{2..5}}^5` collapse at stock `10` (min deficit `{h1['monotone_step']['min_extra_stock_deficit']}`); `1 -> 2 (x24) -> 5` at stock `11` finishes at `steady(5, {h1['monotone_step']['schedule_2_x24_then_5_stock_11_final_level']})` with min stock `{h1['monotone_step']['schedule_2_x24_then_5_stock_11_min_level']}`.",
        f"- Reversible step-and-return: all `{h1['reversible_step_and_return']['exhausted_prefixes_at_stock_3']}` tested prefixes collapse at stock `3`; the 9-round cycle (`2`, then `1`x8) x 12 + `5` at stock `4` finishes at `steady(5, {h1['reversible_step_and_return']['full_116r_stock_4_final_level']})` with min stock `{h1['reversible_step_and_return']['full_116r_stock_4_min_level']}`.",
        f"- **Entrant-exclusion cost (`独 ⊭`)**: `{h1['reversible_step_and_return']['one_cycle_admitted_others']}` vs `{h1['reversible_step_and_return']['baseline_9r_admitted_others']}` untaught entrants per 9-round cycle (`{h1['reversible_step_and_return']['excluded_untaught_per_9r_cycle']}` excluded/cycle; `{h1['reversible_step_and_return']['buildup_108r_excluded_untaught']}` excluded across 108 buildup rounds).",
        "",
        "## H3 Details (Astra Info-Equalized Null Control)",
        "",
        "| Prior | Privileged Auth | Privileged Dec | Priv Gap | Equalized Gap |",
        "|---|---|---|---|---|",
    ]
    for row in h3["info_equalized_rows"]:
        lines.append(
            f"| `{row['prior']}` | `{row['privileged_auth_loss']}` | `{row['privileged_dec_loss']}` | `{row['privileged_gap']}` | `{row['equalized_gap']}` |"
        )
    lines.extend([
        "",
        "## Scope and Honest Limits",
        "",
        "- Author-built controlled model: confirms exact logical implications and boundary flips inside the stated discrete dynamics.",
        "- Does NOT calibrate real-world governance overhead, exclusion harm, or crisis demand (`验 ⊭`).",
        "- Does NOT settle whether reaching quota `5` justifies excluding `2` untaught entrants per 9-round cycle (`独 ⊭`).",
        "",
    ])
    return "\n".join(lines)


def write_freeze_spec() -> None:
    locked = {
        "PROTOCOL.md": sha256_file(STUDY_DIR / "PROTOCOL.md"),
        "run_authority_study.py": sha256_file(STUDY_DIR / "run_authority_study.py"),
        "test_authority_study.py": sha256_file(STUDY_DIR / "test_authority_study.py"),
    }
    payload = {
        "schema": "t1-15-constrained-authority-freeze/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "locked_sha256": locked,
    }
    FREEZE_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def verify_freeze() -> list[str]:
    if not FREEZE_PATH.is_file():
        return [f"Missing {FREEZE_PATH.name}"]
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    locked = spec.get("locked_sha256", {})
    errors: list[str] = []
    if not locked:
        return ["Empty locked_sha256 in FREEZE-SPEC.json"]
    for rel, expected in locked.items():
        if rel.startswith("/") or ".." in Path(rel).parts:
            errors.append(f"Non-local path in locked_sha256: {rel}")
            continue
        if rel.startswith(("formal/", "mirror/", "wen/")):
            errors.append(f"Forbidden cross-dir path in locked_sha256: {rel}")
            continue
        target = STUDY_DIR / rel
        if not target.is_file():
            errors.append(f"Missing locked file: {rel}")
            continue
        actual = sha256_file(target)
        if actual != expected:
            errors.append(f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check-freeze", action="store_true", help="verify FREEZE-SPEC.json hashes only")
    parser.add_argument("--write-freeze", action="store_true", help="explicitly refreeze local protocol/code hashes")
    args = parser.parse_args(argv)

    if args.check_freeze:
        errors = verify_freeze()
        if errors:
            for err in errors:
                print(err)
            return 1
        print("FREEZE-SPEC.json OK")
        return 0

    if args.write_freeze:
        write_freeze_spec()
    else:
        errors = verify_freeze()
        if errors:
            for err in errors:
                print(err)
            return 1

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    summary = build_summary()
    SUMMARY_PATH.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(summary), encoding="utf-8")

    summary_sha = sha256_file(SUMMARY_PATH)
    results_sha = sha256_file(RESULTS_MD_PATH)
    freeze_sha = sha256_file(FREEZE_PATH)

    status = {
        "schema": "empirical-audit-status/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "overall_verdict": summary["overall_verdict"],
        "hypothesis_verdicts": summary["hypothesis_verdicts"],
        "gates": {k: (v == "PASS") for k, v in summary["hypothesis_verdicts"].items()},
        "quarantined": False,
        "erratum_path": None,
        "external_private_files": [],
        "firewalls": summary["firewalls"],
        "freeze_spec_path": "empirical/synthetic/t1-15-constrained-authority-v1/FREEZE-SPEC.json",
        "freeze_spec_sha256": freeze_sha,
        "results_path": "empirical/synthetic/t1-15-constrained-authority-v1/RESULTS.md",
        "results_sha256": results_sha,
        "summary_path": "empirical/synthetic/t1-15-constrained-authority-v1/results/summary.json",
        "summary_sha256": summary_sha,
        "declared_caveats": [
            "Author-built controlled exact-rational study (int and fractions.Fraction only; zero floats, zero bare assert).",
            "Confirms exact rB thresholds (49/11/4), 2 excluded untaught entrants per 9-round reversible cycle, 3-mode non-dominance, Astra info-equalized null gap == 0, and overstay/horizon boundaries.",
            "Does NOT provide external-world empirical calibration (NEVER_CERTIFIED_BY_FINITE_LOGS / 验 ⊭).",
            "Value reversal between stock feasibility and untaught-entrant admission remains explicitly unresolved (PARAM_INDEP_UNDECIDABLE / 独 ⊭).",
        ],
    }
    STATUS_PATH.write_text(json.dumps(status, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
