#!/usr/bin/env python3
"""Controlled exact-rational comparison study for Route 3 item N1-05.

Uses fractions.Fraction and int ONLY: zero floats, zero bare assert statements.
Safe under `python3 -B -O`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"
SUMMARY_PATH = RESULTS_DIR / "comparison_summary.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_PATH = HERE / "status.json"

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)


def _frac_str(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


@dataclass(frozen=True)
class ExitCondition:
    capability_stock: Fraction
    safe_ceiling: Fraction
    capability_rate: Fraction
    cognitive_tempo: Fraction
    cognitive_lag: Fraction
    coordination_cost: Fraction
    slow_coord_cost: Fraction
    coordination_budget: Fraction
    capture_share: Fraction
    capture_threshold: Fraction
    rule_insulated: bool
    contest_embedded: bool
    stall_risk: Fraction
    stall_tolerance: Fraction
    decouple_rate: Fraction
    slow_rate: Fraction
    horizon: int


def effective_rate(cond: ExitCondition, regime: str) -> Fraction:
    if regime == "race":
        return cond.capability_rate
    if regime == "decouple":
        return cond.capability_rate if cond.contest_embedded else cond.decouple_rate
    if regime == "pauseE2":
        return ZERO
    if regime == "slowdownE3":
        return cond.slow_rate
    raise ValueError(f"Unknown regime: {regime}")


def lag_exposed_stock(cond: ExitCondition, regime: str) -> Fraction:
    return cond.capability_stock + effective_rate(cond, regime) * cond.cognitive_lag


def within_lag_ceiling(cond: ExitCondition, regime: str) -> bool:
    return lag_exposed_stock(cond, regime) <= cond.safe_ceiling


def catches_up_by_horizon(cond: ExitCondition, regime: str) -> bool:
    h = Fraction(cond.horizon, 1)
    return cond.capability_stock + effective_rate(cond, regime) * h <= cond.cognitive_tempo * h


def pause_capture_safe(cond: ExitCondition) -> bool:
    return cond.rule_insulated or (cond.capture_share <= cond.capture_threshold)


def regime_succeeds(cond: ExitCondition, regime: str) -> bool:
    if regime == "race":
        return (
            within_lag_ceiling(cond, "race")
            and catches_up_by_horizon(cond, "race")
            and cond.capability_rate <= cond.cognitive_tempo
        )
    if regime == "decouple":
        return (
            (not cond.contest_embedded)
            and within_lag_ceiling(cond, "decouple")
            and catches_up_by_horizon(cond, "decouple")
        )
    if regime == "pauseE2":
        return (
            within_lag_ceiling(cond, "pauseE2")
            and catches_up_by_horizon(cond, "pauseE2")
            and cond.coordination_cost <= cond.coordination_budget
            and cond.stall_risk <= cond.stall_tolerance
            and pause_capture_safe(cond)
        )
    if regime == "slowdownE3":
        return (
            cond.slow_rate > ZERO
            and cond.slow_rate < cond.cognitive_tempo
            and within_lag_ceiling(cond, "slowdownE3")
            and catches_up_by_horizon(cond, "slowdownE3")
            and cond.slow_coord_cost <= cond.coordination_budget
        )
    raise ValueError(f"Unknown regime: {regime}")


def build_grid(
    *,
    contest_embedded: bool,
    rule_insulated: bool,
    stall_risk: Fraction,
    slow_coord_ratio: Fraction = HALF,
) -> list[ExitCondition]:
    stocks = [Fraction(v, 1) for v in (0, 1, 2, 4, 6)]
    lags = [Fraction(v, 1) for v in (0, 1, 2, 3, 4)]
    costs = [Fraction(v, 1) for v in (0, 1, 2, 3, 4)]
    thresholds = [Fraction(n, 5) for n in (1, 2, 3, 4)]
    items: list[ExitCondition] = []
    for stock in stocks:
        for lag in lags:
            for cost in costs:
                for thresh in thresholds:
                    items.append(
                        ExitCondition(
                            capability_stock=stock,
                            safe_ceiling=Fraction(8, 1),
                            capability_rate=Fraction(4, 1),
                            cognitive_tempo=Fraction(2, 1),
                            cognitive_lag=lag,
                            coordination_cost=cost,
                            slow_coord_cost=cost * slow_coord_ratio,
                            coordination_budget=Fraction(2, 1),
                            capture_share=Fraction(3, 5),
                            capture_threshold=thresh,
                            rule_insulated=rule_insulated,
                            contest_embedded=contest_embedded,
                            stall_risk=stall_risk,
                            stall_tolerance=Fraction(2, 1),
                            decouple_rate=Fraction(1, 1),
                            slow_rate=Fraction(1, 1),
                            horizon=6,
                        )
                    )
    return items


def summarize_arm(conditions: list[ExitCondition]) -> dict[str, Any]:
    counts = {"race": 0, "decouple": 0, "pauseE2": 0, "slowdownE3": 0}
    e2_only = 0
    e3_only = 0
    e3_only_cost_reason = 0
    e3_only_capture_reason = 0
    e3_only_stall_reason = 0
    both_e2_e3 = 0
    neither_e2_e3 = 0
    merged_disagreements = 0
    optimistic_race_false_safe = 0
    naive_pause_capture_false_safe = 0

    for c in conditions:
        r_ok = regime_succeeds(c, "race")
        d_ok = regime_succeeds(c, "decouple")
        p_ok = regime_succeeds(c, "pauseE2")
        s_ok = regime_succeeds(c, "slowdownE3")
        if r_ok:
            counts["race"] += 1
        if d_ok:
            counts["decouple"] += 1
        if p_ok:
            counts["pauseE2"] += 1
        if s_ok:
            counts["slowdownE3"] += 1
        if p_ok and not s_ok:
            e2_only += 1
        elif s_ok and not p_ok:
            e3_only += 1
            if c.coordination_cost > c.coordination_budget:
                e3_only_cost_reason += 1
            if not pause_capture_safe(c):
                e3_only_capture_reason += 1
            if c.stall_risk > c.stall_tolerance:
                e3_only_stall_reason += 1
        elif p_ok and s_ok:
            both_e2_e3 += 1
        else:
            neither_e2_e3 += 1
        if p_ok != s_ok:
            merged_disagreements += 1

        # Rival baseline 2: optimistic race ignoring lag
        if (c.capability_stock <= c.safe_ceiling) and (not within_lag_ceiling(c, "race")):
            optimistic_race_false_safe += 1

        # Rival baseline 3: pause ignoring capture-on-pause guard
        pause_no_capture_guard = (
            within_lag_ceiling(c, "pauseE2")
            and catches_up_by_horizon(c, "pauseE2")
            and c.coordination_cost <= c.coordination_budget
            and c.stall_risk <= c.stall_tolerance
        )
        if pause_no_capture_guard and (not p_ok):
            naive_pause_capture_false_safe += 1

    return {
        "n_conditions": len(conditions),
        "success_counts": counts,
        "e2_vs_e3_partition": {
            "e2_only": e2_only,
            "e3_only": e3_only,
            "both_e2_e3": both_e2_e3,
            "neither_e2_e3": neither_e2_e3,
        },
        "e3_only_failure_reasons": {
            "cost_exceeds_budget": e3_only_cost_reason,
            "uninsulated_capture_above_threshold": e3_only_capture_reason,
            "stall_risk_exceeds_tolerance": e3_only_stall_reason,
        },
        "rival_baselines": {
            "naive_merged_e2_e3_disagreements": merged_disagreements,
            "optimistic_race_ignores_lag_false_safe": optimistic_race_false_safe,
            "always_pause_ignores_capture_false_safe": naive_pause_capture_false_safe,
        },
    }


def compute_flip_boundaries(conditions: list[ExitCondition]) -> dict[str, list[dict[str, Any]]]:
    axes: dict[str, Any] = {
        "capability_stock": lambda c: c.capability_stock,
        "cognitive_lag": lambda c: c.cognitive_lag,
        "coordination_cost": lambda c: c.coordination_cost,
        "capture_threshold": lambda c: c.capture_threshold,
    }
    out: dict[str, list[dict[str, Any]]] = {}
    for axis_name, getter in axes.items():
        buckets: dict[Fraction, list[ExitCondition]] = {}
        for c in conditions:
            val = getter(c)
            buckets.setdefault(val, []).append(c)
        rows: list[dict[str, Any]] = []
        for val in sorted(buckets.keys()):
            group = buckets[val]
            rows.append(
                {
                    "value": _frac_str(val),
                    "n": len(group),
                    "race": sum(1 for c in group if regime_succeeds(c, "race")),
                    "decouple": sum(1 for c in group if regime_succeeds(c, "decouple")),
                    "pauseE2": sum(1 for c in group if regime_succeeds(c, "pauseE2")),
                    "slowdownE3": sum(1 for c in group if regime_succeeds(c, "slowdownE3")),
                }
            )
        out[axis_name] = rows
    return out


def compute_deterrence_sweep() -> dict[str, Any]:
    penalty_l = Fraction(1, 1)
    gains = [Fraction(v, 1) for v in (1, 2, 5, 10, 50, 100, 1000)]
    rows = []
    for g in gains:
        q_star = g / (g + penalty_l)
        shortfall = ONE - q_star
        rows.append(
            {
                "gain_G": _frac_str(g),
                "penalty_L": _frac_str(penalty_l),
                "q_star": _frac_str(q_star),
                "one_minus_q_star": _frac_str(shortfall),
                "deterred_at_q_99_100": Fraction(99, 100) * (g + penalty_l) >= g,
            }
        )
    # Escalation of minimum penalty for fixed G = 100 under fixed imperfect q
    fixed_g = Fraction(100, 1)
    penalty_rows = []
    for q in (Fraction(1, 2), Fraction(4, 5), Fraction(9, 10), Fraction(99, 100)):
        min_l = ((ONE - q) * fixed_g) / q
        penalty_rows.append(
            {
                "q": _frac_str(q),
                "fixed_gain_G": _frac_str(fixed_g),
                "min_penalty_L": _frac_str(min_l),
            }
        )
    return {
        "threshold_escalation_by_gain": rows,
        "min_penalty_escalation_by_q": penalty_rows,
    }


def _relax_r(r: Fraction, x_p: Fraction, b_p: Fraction, d: Fraction, steps: int) -> Fraction:
    target = (b_p * x_p) / d
    cur = r
    for _ in range(steps):
        cur = (cur + target) * HALF
    return cur


def compute_capture_on_pause_map() -> dict[str, Any]:
    a = Fraction(2, 1)
    b = Fraction(5, 1)
    c = Fraction(2, 1)
    d = Fraction(2, 1)
    r_cap = (a * b) / (c * d)
    x_star = ONE / r_cap
    r_star = c / a

    shares = [Fraction(1, 5), Fraction(3, 10), Fraction(2, 5), Fraction(1, 2), Fraction(3, 5), Fraction(4, 5)]
    init_rs = [Fraction(2, 5), Fraction(4, 5), Fraction(1, 1), Fraction(23, 20), Fraction(7, 5)]

    cells = []
    zone_counts: dict[str, int] = {
        "capture_completed_by_pause": 0,
        "capture_maintained_by_pause": 0,
        "capture_unwound_by_pause": 0,
        "stays_below_capture": 0,
        "boundary_saddle": 0,
    }
    insulated_all_below_saddle_at_8 = True

    for x_p in shares:
        for r_0 in init_rs:
            r_ord_1 = _relax_r(r_0, x_p, b, d, 1)
            r_ord_4 = _relax_r(r_0, x_p, b, d, 4)
            r_ord_8 = _relax_r(r_0, x_p, b, d, 8)
            r_ins_1 = _relax_r(r_0, x_p, ZERO, d, 1)
            r_ins_8 = _relax_r(r_0, x_p, ZERO, d, 8)
            if r_ins_8 >= r_star:
                insulated_all_below_saddle_at_8 = False

            started_qh = (x_p > x_star) and (r_0 > r_star)
            ended_qh_8 = (x_p > x_star) and (r_ord_8 > r_star)

            if started_qh and ended_qh_8:
                zone = "capture_maintained_by_pause"
            elif (not started_qh) and ended_qh_8:
                zone = "capture_completed_by_pause"
            elif (r_0 > r_star) and (r_ord_8 < r_star):
                zone = "capture_unwound_by_pause"
            elif (x_p == x_star) or (r_ord_8 == r_star):
                zone = "boundary_saddle"
            else:
                zone = "stays_below_capture"

            zone_counts[zone] += 1
            cells.append(
                {
                    "x_p": _frac_str(x_p),
                    "r_0": _frac_str(r_0),
                    "ordinary_r_1": _frac_str(r_ord_1),
                    "ordinary_r_4": _frac_str(r_ord_4),
                    "ordinary_r_8": _frac_str(r_ord_8),
                    "insulated_r_1": _frac_str(r_ins_1),
                    "insulated_r_8": _frac_str(r_ins_8),
                    "zone": zone,
                }
            )

    # Exact Lean-mirroring witness rows
    lean_witness = {
        "ordinary_start": {"x": "3/5", "r": "4/5"},
        "ordinary_step1_r": _frac_str(_relax_r(Fraction(4, 5), Fraction(3, 5), b, d, 1)),
        "insulated_step1_r": _frac_str(_relax_r(Fraction(4, 5), Fraction(3, 5), ZERO, d, 1)),
        "below_threshold_start": {"x": "3/10", "r": "23/20"},
        "below_threshold_step1_r": _frac_str(_relax_r(Fraction(23, 20), Fraction(3, 10), b, d, 1)),
    }

    return {
        "params": {
            "a": _frac_str(a),
            "b": _frac_str(b),
            "c": _frac_str(c),
            "d": _frac_str(d),
            "R_cap": _frac_str(r_cap),
            "x_star": _frac_str(x_star),
            "r_star": _frac_str(r_star),
        },
        "zone_counts": zone_counts,
        "insulated_all_below_saddle_at_8_steps": insulated_all_below_saddle_at_8,
        "lean_mirror_witness": lean_witness,
        "cells": cells,
    }


def compute_negative_controls() -> dict[str, Any]:
    # 1. Zero cognitive tempo, positive stock
    nc1 = ExitCondition(
        capability_stock=Fraction(2, 1),
        safe_ceiling=Fraction(8, 1),
        capability_rate=Fraction(2, 1),
        cognitive_tempo=ZERO,
        cognitive_lag=Fraction(1, 1),
        coordination_cost=Fraction(1, 1),
        slow_coord_cost=Fraction(1, 1),
        coordination_budget=Fraction(5, 1),
        capture_share=Fraction(1, 5),
        capture_threshold=Fraction(4, 5),
        rule_insulated=True,
        contest_embedded=False,
        stall_risk=ZERO,
        stall_tolerance=Fraction(2, 1),
        decouple_rate=Fraction(1, 1),
        slow_rate=Fraction(1, 1),
        horizon=6,
    )
    # 2. Zero budget, positive coordination costs
    nc2 = ExitCondition(
        capability_stock=Fraction(2, 1),
        safe_ceiling=Fraction(8, 1),
        capability_rate=Fraction(4, 1),
        cognitive_tempo=Fraction(2, 1),
        cognitive_lag=Fraction(1, 1),
        coordination_cost=Fraction(2, 1),
        slow_coord_cost=Fraction(1, 1),
        coordination_budget=ZERO,
        capture_share=Fraction(1, 5),
        capture_threshold=Fraction(4, 5),
        rule_insulated=True,
        contest_embedded=True,
        stall_risk=ZERO,
        stall_tolerance=Fraction(2, 1),
        decouple_rate=Fraction(1, 1),
        slow_rate=Fraction(1, 1),
        horizon=6,
    )
    # 3. Already past irreversibility ceiling
    nc3 = ExitCondition(
        capability_stock=Fraction(9, 1),
        safe_ceiling=Fraction(8, 1),
        capability_rate=Fraction(1, 1),
        cognitive_tempo=Fraction(4, 1),
        cognitive_lag=Fraction(0, 1),
        coordination_cost=ZERO,
        slow_coord_cost=ZERO,
        coordination_budget=Fraction(5, 1),
        capture_share=Fraction(1, 5),
        capture_threshold=Fraction(4, 5),
        rule_insulated=True,
        contest_embedded=False,
        stall_risk=ZERO,
        stall_tolerance=Fraction(2, 1),
        decouple_rate=ZERO,
        slow_rate=Fraction(1, 1),
        horizon=6,
    )
    # 4. Deterrence failure at q = 99/100, G = 100, L = 1
    q_nc = Fraction(99, 100)
    g_nc = Fraction(100, 1)
    l_nc = Fraction(1, 1)
    deterrence_ok = q_nc * (g_nc + l_nc) >= g_nc
    # 5. Prisoner's Dilemma trust wall: R=4, T=5, P=2, S=0 across sample beliefs
    pd_any_best = any(
        p * Fraction(4, 1) + (ONE - p) * ZERO >= p * Fraction(5, 1) + (ONE - p) * Fraction(2, 1)
        for p in (ZERO, Fraction(1, 4), HALF, Fraction(3, 4), Fraction(99, 100), ONE)
    )

    return {
        "nc_zero_tempo_positive_stock": {
            "race": regime_succeeds(nc1, "race"),
            "decouple": regime_succeeds(nc1, "decouple"),
            "pauseE2": regime_succeeds(nc1, "pauseE2"),
            "slowdownE3": regime_succeeds(nc1, "slowdownE3"),
        },
        "nc_zero_budget_high_cost": {
            "pauseE2": regime_succeeds(nc2, "pauseE2"),
            "slowdownE3": regime_succeeds(nc2, "slowdownE3"),
        },
        "nc_already_past_ceiling": {
            "race": regime_succeeds(nc3, "race"),
            "decouple": regime_succeeds(nc3, "decouple"),
            "pauseE2": regime_succeeds(nc3, "pauseE2"),
            "slowdownE3": regime_succeeds(nc3, "slowdownE3"),
        },
        "nc_decisive_advantage_deterrence": {
            "q": _frac_str(q_nc),
            "G": _frac_str(g_nc),
            "L": _frac_str(l_nc),
            "q_star": _frac_str(g_nc / (g_nc + l_nc)),
            "deterrence_holds": deterrence_ok,
        },
        "nc_prisoners_dilemma_trust": {
            "R": "4",
            "T": "5",
            "P": "2",
            "S": "0",
            "any_belief_makes_coop_best": pd_any_best,
        },
    }


def compute_exact_lean_witnesses() -> dict[str, dict[str, bool]]:
    w_e2 = ExitCondition(
        capability_stock=Fraction(4, 1),
        safe_ceiling=Fraction(5, 1),
        capability_rate=Fraction(4, 1),
        cognitive_tempo=Fraction(1, 1),
        cognitive_lag=Fraction(2, 1),
        coordination_cost=Fraction(2, 1),
        slow_coord_cost=Fraction(1, 1),
        coordination_budget=Fraction(3, 1),
        capture_share=Fraction(2, 1),
        capture_threshold=Fraction(5, 1),
        rule_insulated=False,
        contest_embedded=True,
        stall_risk=Fraction(1, 1),
        stall_tolerance=Fraction(2, 1),
        decouple_rate=Fraction(3, 1),
        slow_rate=Fraction(1, 1),
        horizon=6,
    )
    w_e3_cost = ExitCondition(
        capability_stock=Fraction(2, 1),
        safe_ceiling=Fraction(10, 1),
        capability_rate=Fraction(4, 1),
        cognitive_tempo=Fraction(2, 1),
        cognitive_lag=Fraction(2, 1),
        coordination_cost=Fraction(4, 1),
        slow_coord_cost=Fraction(1, 1),
        coordination_budget=Fraction(2, 1),
        capture_share=Fraction(2, 1),
        capture_threshold=Fraction(5, 1),
        rule_insulated=False,
        contest_embedded=True,
        stall_risk=Fraction(3, 1),
        stall_tolerance=Fraction(1, 1),
        decouple_rate=Fraction(3, 1),
        slow_rate=Fraction(1, 1),
        horizon=4,
    )
    w_e3_capture = ExitCondition(
        capability_stock=Fraction(2, 1),
        safe_ceiling=Fraction(10, 1),
        capability_rate=Fraction(4, 1),
        cognitive_tempo=Fraction(2, 1),
        cognitive_lag=Fraction(2, 1),
        coordination_cost=Fraction(1, 1),
        slow_coord_cost=Fraction(1, 1),
        coordination_budget=Fraction(2, 1),
        capture_share=Fraction(7, 1),
        capture_threshold=Fraction(5, 1),
        rule_insulated=False,
        contest_embedded=True,
        stall_risk=ZERO,
        stall_tolerance=Fraction(1, 1),
        decouple_rate=Fraction(3, 1),
        slow_rate=Fraction(1, 1),
        horizon=4,
    )
    w_dec = ExitCondition(
        capability_stock=Fraction(4, 1),
        safe_ceiling=Fraction(5, 1),
        capability_rate=Fraction(4, 1),
        cognitive_tempo=Fraction(1, 1),
        cognitive_lag=Fraction(2, 1),
        coordination_cost=Fraction(5, 1),
        slow_coord_cost=Fraction(5, 1),
        coordination_budget=Fraction(1, 1),
        capture_share=Fraction(2, 1),
        capture_threshold=Fraction(5, 1),
        rule_insulated=False,
        contest_embedded=False,
        stall_risk=ZERO,
        stall_tolerance=Fraction(2, 1),
        decouple_rate=ZERO,
        slow_rate=Fraction(1, 1),
        horizon=6,
    )
    regimes = ("race", "decouple", "pauseE2", "slowdownE3")
    return {
        "witnessE2Only": {r: regime_succeeds(w_e2, r) for r in regimes},
        "witnessE3OnlyCost": {r: regime_succeeds(w_e3_cost, r) for r in regimes},
        "witnessE3OnlyCapture": {r: regime_succeeds(w_e3_capture, r) for r in regimes},
        "witnessDecoupleOnly": {r: regime_succeeds(w_dec, r) for r in regimes},
    }


def build_summary() -> dict[str, Any]:
    base_grid = build_grid(contest_embedded=True, rule_insulated=False, stall_risk=Fraction(1, 1))
    decoupled_grid = build_grid(contest_embedded=False, rule_insulated=False, stall_risk=Fraction(1, 1))
    insulated_grid = build_grid(contest_embedded=True, rule_insulated=True, stall_risk=Fraction(1, 1))
    high_stall_grid = build_grid(contest_embedded=True, rule_insulated=False, stall_risk=Fraction(3, 1))
    equal_cost_grid = build_grid(
        contest_embedded=True,
        rule_insulated=False,
        stall_risk=Fraction(1, 1),
        slow_coord_ratio=ONE,
    )

    return {
        "schema": "n1-05-race-exit-comparison/v1",
        "experiment_id": "N1-05-RACE-EXIT-V1",
        "standing": "author-built-controlled",
        "arithmetic": "exact-fractions-int-only-zero-floats",
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "arms": {
            "baseline_embedded_uninsulated": summarize_arm(base_grid),
            "decoupled_uninsulated": summarize_arm(decoupled_grid),
            "embedded_insulated_pause": summarize_arm(insulated_grid),
            "embedded_high_stall": summarize_arm(high_stall_grid),
            "embedded_equal_slow_cost": summarize_arm(equal_cost_grid),
        },
        "flip_boundaries_baseline": compute_flip_boundaries(base_grid),
        "deterrence_sweep": compute_deterrence_sweep(),
        "capture_on_pause_map": compute_capture_on_pause_map(),
        "lean_witness_mirror": compute_exact_lean_witnesses(),
        "negative_controls": compute_negative_controls(),
    }


def render_results_md(summary: dict[str, Any]) -> str:
    arms = summary["arms"]
    base = arms["baseline_embedded_uninsulated"]
    dec = arms["decoupled_uninsulated"]
    ins = arms["embedded_insulated_pause"]
    hs = arms["embedded_high_stall"]
    eqc = arms["embedded_equal_slow_cost"]
    cap = summary["capture_on_pause_map"]
    zc = cap["zone_counts"]
    lines = [
        "# N1-05 Controlled Exact-Rational Results (`n1-05-race-exit-v1`)",
        "",
        "- **Standing:** `author-built-controlled` (exact `fractions.Fraction` / `int` only, zero floats, zero bare `assert`s)",
        "- **Firewalls:** `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`), `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`)",
        "- **Scope note:** Synthetic grid comparison over author-chosen rules; NOT empirical estimates of real-world capability rates, penalties, or capture parameters.",
        "",
        "## 1. Four-Way Same-Condition Arms (500 identical conditions per arm)",
        "",
        "| Arm | `race` | `decouple` | `pauseE2` | `slowdownE3` | `e2_only` | `e3_only` | `both` | `neither` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for label, arm in (
        ("baseline (embedded, uninsulated)", base),
        ("decoupled (uninsulated)", dec),
        ("embedded (insulated pause)", ins),
        ("embedded (high stall risk 3 > 2)", hs),
        ("embedded (equal slow cost)", eqc),
    ):
        sc = arm["success_counts"]
        pt = arm["e2_vs_e3_partition"]
        lines.append(
            f"| {label} | {sc['race']} | {sc['decouple']} | {sc['pauseE2']} | {sc['slowdownE3']} "
            f"| {pt['e2_only']} | {pt['e3_only']} | {pt['both_e2_e3']} | {pt['neither_e2_e3']} |"
        )

    bl = base["rival_baselines"]
    lines.extend(
        [
            "",
            "## 2. Baseline Rival Baselines & Failure Decomposition",
            "",
            f"- `naive_merged_e2_e3` disagreements on baseline grid: **{bl['naive_merged_e2_e3_disagreements']}/500**",
            f"- `optimistic_race_ignores_lag` false-safe cells on baseline grid: **{bl['optimistic_race_ignores_lag_false_safe']}/500**",
            f"- `always_pause_ignores_capture` false-safe cells on baseline grid: **{bl['always_pause_ignores_capture_false_safe']}/500**",
            f"- Baseline `e3_only` failure reasons (overlapping): cost={base['e3_only_failure_reasons']['cost_exceeds_budget']}, "
            f"uninsulated_capture={base['e3_only_failure_reasons']['uninsulated_capture_above_threshold']}, "
            f"stall={base['e3_only_failure_reasons']['stall_risk_exceeds_tolerance']}",
            f"- Equal-cost arm (`slow_coord_cost = coordination_cost`): `e2_only = {eqc['e2_vs_e3_partition']['e2_only']}`, "
            f"`e3_only = {eqc['e2_vs_e3_partition']['e3_only']}` (non-equivalence persists via capture-on-pause alone, and via stall risk in `high_stall`).",
            "",
            "## 3. Flip Boundaries (Baseline Arm)",
            "",
        ]
    )
    for axis_name, rows in summary["flip_boundaries_baseline"].items():
        lines.append(f"### Axis: `{axis_name}`")
        lines.append("")
        lines.append("| Value | `n` | `race` | `decouple` | `pauseE2` | `slowdownE3` |")
        lines.append("|---|---:|---:|---:|---:|---:|")
        for row in rows:
            lines.append(
                f"| `{row['value']}` | {row['n']} | {row['race']} | {row['decouple']} | {row['pauseE2']} | {row['slowdownE3']} |"
            )
        lines.append("")

    lines.extend(
        [
            "## 4. Deterrence Threshold Escalation (`L = 1`)",
            "",
            "| `G` | `q* = G/(G+L)` | `1 - q*` | Deterred at `q = 99/100`? |",
            "|---:|---:|---:|---|",
        ]
    )
    for row in summary["deterrence_sweep"]["threshold_escalation_by_gain"]:
        lines.append(
            f"| `{row['gain_G']}` | `{row['q_star']}` | `{row['one_minus_q_star']}` | `{row['deterred_at_q_99_100']}` |"
        )

    lm = cap["lean_mirror_witness"]
    lines.extend(
        [
            "",
            "## 5. Capture-on-Pause Map (`a=2, b=5, c=2, d=2, R_cap=5/2, x*=2/5, r*=1`)",
            "",
            f"- `capture_completed_by_pause`: **{zc['capture_completed_by_pause']}/30**",
            f"- `capture_maintained_by_pause`: **{zc['capture_maintained_by_pause']}/30**",
            f"- `capture_unwound_by_pause`: **{zc['capture_unwound_by_pause']}/30**",
            f"- `stays_below_capture`: **{zc['stays_below_capture']}/30**",
            f"- `boundary_saddle`: **{zc['boundary_saddle']}/30**",
            f"- Insulated pause (`b_p = 0`) ends strictly below `r* = 1` at step 8 in all 30/30 cells: **`{cap['insulated_all_below_saddle_at_8_steps']}`**",
            f"- Lean witness check: `(3/5, 4/5)` -> ordinary step 1 `r = {lm['ordinary_step1_r']}` (> 1, enters `Q_H`); "
            f"insulated step 1 `r = {lm['insulated_step1_r']}` (< 1); "
            f"`(3/10, 23/20)` -> ordinary step 1 `r = {lm['below_threshold_step1_r']}` (< 1, enters `Q_L`).",
            "",
            "## 6. Negative Controls",
            "",
            f"- `nc_zero_tempo_positive_stock`: `{summary['negative_controls']['nc_zero_tempo_positive_stock']}`",
            f"- `nc_zero_budget_high_cost`: `{summary['negative_controls']['nc_zero_budget_high_cost']}`",
            f"- `nc_already_past_ceiling`: `{summary['negative_controls']['nc_already_past_ceiling']}`",
            f"- `nc_decisive_advantage_deterrence`: `{summary['negative_controls']['nc_decisive_advantage_deterrence']}`",
            f"- `nc_prisoners_dilemma_trust`: `{summary['negative_controls']['nc_prisoners_dilemma_trust']}`",
            "",
        ]
    )
    return "\n".join(lines)


def verify_freeze() -> list[str]:
    if not FREEZE_PATH.is_file():
        return [f"Missing {FREEZE_PATH.name}"]
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    locked = spec.get("locked_sha256", {})
    errors: list[str] = []
    for rel, expected in locked.items():
        if rel.startswith("/") or ".." in Path(rel).parts:
            errors.append(f"Non-local path in locked_sha256: {rel}")
            continue
        if rel.startswith(("formal/", "mirror/", "wen/")):
            errors.append(f"Forbidden cross-dir path in locked_sha256: {rel}")
            continue
        target = HERE / rel
        if not target.is_file():
            errors.append(f"Missing locked file: {rel}")
            continue
        actual = _sha256_file(target)
        if actual != expected:
            errors.append(f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check-freeze", action="store_true", help="verify FREEZE-SPEC.json hashes only")
    args = parser.parse_args(argv)

    if args.check_freeze:
        errors = verify_freeze()
        if errors:
            for err in errors:
                print(err, file=sys.stderr)
            return 1
        print("FREEZE-SPEC.json OK")
        return 0

    freeze_errors = verify_freeze()
    if freeze_errors:
        for err in freeze_errors:
            print(err, file=sys.stderr)
        return 1

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    summary = build_summary()
    SUMMARY_PATH.write_text(_canonical_json(summary), encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(summary), encoding="utf-8")

    base = summary["arms"]["baseline_embedded_uninsulated"]
    part = base["e2_vs_e3_partition"]
    wit = summary["lean_witness_mirror"]
    nc = summary["negative_controls"]
    cap_zones = summary["capture_on_pause_map"]["zone_counts"]
    verdict_checks = {
        "baseline_e2_and_e3_both_unique": part["e2_only"] > 0 and part["e3_only"] > 0,
        "witness_e2_only_separates": (
            wit["witnessE2Only"]["pauseE2"] is True
            and wit["witnessE2Only"]["slowdownE3"] is False
            and wit["witnessE2Only"]["decouple"] is False
            and wit["witnessE2Only"]["race"] is False
        ),
        "witness_e3_only_cost_separates": (
            wit["witnessE3OnlyCost"]["slowdownE3"] is True
            and wit["witnessE3OnlyCost"]["pauseE2"] is False
        ),
        "witness_e3_only_capture_separates": (
            wit["witnessE3OnlyCapture"]["slowdownE3"] is True
            and wit["witnessE3OnlyCapture"]["pauseE2"] is False
        ),
        "witness_decouple_only_separates": (
            wit["witnessDecoupleOnly"]["decouple"] is True
            and wit["witnessDecoupleOnly"]["pauseE2"] is False
            and wit["witnessDecoupleOnly"]["slowdownE3"] is False
            and wit["witnessDecoupleOnly"]["race"] is False
        ),
        "all_negative_controls_fail_as_expected": (
            all(not v for v in nc["nc_zero_tempo_positive_stock"].values())
            and all(not v for v in nc["nc_zero_budget_high_cost"].values())
            and all(not v for v in nc["nc_already_past_ceiling"].values())
            and nc["nc_decisive_advantage_deterrence"]["deterrence_holds"] is False
            and nc["nc_prisoners_dilemma_trust"]["any_belief_makes_coop_best"] is False
        ),
        "capture_completed_by_pause_nonempty": cap_zones["capture_completed_by_pause"] > 0,
        "insulated_pause_all_below_saddle": (
            summary["capture_on_pause_map"]["insulated_all_below_saddle_at_8_steps"] is True
        ),
    }
    derived_verdict = (
        "STRUCTURAL_SEPARATION_CONFIRMED_AUTHOR_BUILT"
        if all(verdict_checks.values())
        else "DEFEATED"
    )
    status = {
        "schema": "empirical-audit-status/v1",
        "experiment_id": "N1-05-RACE-EXIT-V1",
        "standing": "author-built-controlled",
        "quarantined": False,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "n_conditions_per_arm": base["n_conditions"],
        "n_arms": len(summary["arms"]),
        "baseline_counts": base["success_counts"],
        "baseline_e2_vs_e3": part,
        "capture_on_pause_zones": cap_zones,
        "verdict_checks": verdict_checks,
        "overall_verdict": derived_verdict,
        "freeze_spec_path": "empirical/synthetic/n1-05-race-exit-v1/FREEZE-SPEC.json",
        "freeze_spec_sha256": _sha256_file(FREEZE_PATH),
        "summary_path": "empirical/synthetic/n1-05-race-exit-v1/results/comparison_summary.json",
        "summary_sha256": _sha256_file(SUMMARY_PATH),
        "results_path": "empirical/synthetic/n1-05-race-exit-v1/RESULTS.md",
        "results_sha256": _sha256_file(RESULTS_MD_PATH),
    }
    STATUS_PATH.write_text(_canonical_json(status), encoding="utf-8")
    print(f"Wrote {SUMMARY_PATH.name}, {RESULTS_MD_PATH.name}, {STATUS_PATH.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
