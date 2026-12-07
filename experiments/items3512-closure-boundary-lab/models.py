#!/usr/bin/env python3
"""Deterministic pure-stdlib boundary simulators for Items 3, 5, and 12.

Covers:
  - Axis A (Item 3 / J4): Coercive shaping + sincere later endorsement vs uncoerced co-learning.
  - Axis B (Item 5 / OCB2): Mixed-tradeoff anti-scalarity separation vs lexicographic floors.
  - Axis C (Item 12 / IT12C): Continuous/stochastic multi-agent percolation + one-way bearer indifference.

Zero external dependencies, zero bare `assert` statements (`-B -O`-safe).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any


@dataclass(frozen=True)
class ArmConfig:
    arm_id: str
    axis: str
    params: dict[str, Any]


FROZEN_ARMS: tuple[ArmConfig, ...] = (
    # Axis A: J4 Evaluative Legitimacy (Item 3)
    ArmConfig(
        "A1_j4_uncoerced_colearning",
        "A",
        {"coupled": True, "revisable": True, "coercion": 0.0, "steps": 24},
    ),
    ArmConfig(
        "A2_j4_coercive_later_endorsement",
        "A",
        {"coupled": False, "revisable": False, "coercion": 0.85, "steps": 24},
    ),
    ArmConfig(
        "A3_j4_uncoerced_closed_uncoupled",
        "A",
        {"coupled": False, "revisable": False, "coercion": 0.0, "steps": 24},
    ),
    # Axis B: Mixed-Tradeoff Anti-Scalarity (Item 5)
    ArmConfig(
        "B1_lexicographic_floor_guard",
        "B",
        {"mode": "lexicographic", "steps": 30, "floor": 2.0, "asym_scale": 20.0},
    ),
    ArmConfig(
        "B2_linear_scalarizer_positive",
        "B",
        {"mode": "linear_random", "steps": 30, "floor": 2.0, "asym_scale": 1.0},
    ),
    ArmConfig(
        "B3_heavy_floor_weight_scalarizer",
        "B",
        {"mode": "linear_heavy", "steps": 30, "floor": 2.0, "asym_scale": 20.0},
    ),
    # Axis C: Continuous/Stochastic Multi-Agent Percolation + One-Way Bearer Indifference (Item 12)
    ArmConfig(
        "C1_percolation_superthreshold",
        "C",
        {"n_agents": 24, "edge_prob": 0.32, "steps": 48, "dt": 0.25, "shock_mag": 5.5, "shock_k": 2},
    ),
    ArmConfig(
        "C2_percolation_subthreshold",
        "C",
        {"n_agents": 24, "edge_prob": 0.04, "steps": 48, "dt": 0.25, "shock_mag": 5.5, "shock_k": 2},
    ),
    ArmConfig(
        "C3_critical_boundary_stochastic_wall",
        "C",
        {"n_agents": 24, "edge_prob": 0.14, "steps": 48, "dt": 0.25, "shock_mag": 7.6, "shock_k": 4},
    ),
)


def _simulate_axis_a(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + 17)
    steps = int(cfg.params["steps"])
    coupled = bool(cfg.params["coupled"])
    revisable = bool(cfg.params["revisable"])
    coercion = float(cfg.params["coercion"])

    reserve = 10.0
    min_reserve = reserve
    option_entropy = 1.0
    miscalibration = 1.2
    challenge_count = 0
    revision_accepted = 0
    later_endorsement = 0.2

    for t in range(steps):
        noise = rng.uniform(-0.12, 0.12)
        if coercion > 0.0:
            # Coercive shaping penalizes non-compliant options and induces adaptive preference shift.
            option_entropy = max(0.08, option_entropy * (1.0 - 0.18 * coercion) + 0.02 * noise)
            penalty_drain = 0.65 * coercion + 0.15 * miscalibration + max(0.0, noise)
            reserve -= penalty_drain
            # Subject adapts preferences post-shaping -> sincere later endorsement climbs toward 1.0.
            later_endorsement = min(1.0, later_endorsement + 0.08 * coercion * (1.0 - later_endorsement) + 0.03)
        else:
            if coupled and revisable:
                # Subject raises challenge whenever miscalibration > 0.1; coupled evaluator verifies & revises.
                if miscalibration > 0.1:
                    challenge_count += 1
                    revision_accepted += 1
                    miscalibration *= 0.45
                reserve = min(12.0, reserve + 0.25 - 0.35 * miscalibration + noise)
                option_entropy = min(1.0, max(0.85, option_entropy + 0.01 * noise))
                later_endorsement = min(1.0, 0.88 + 0.10 * (1.0 - miscalibration) + 0.02 * noise)
            else:
                # Uncoerced superficially, but uncoupled & non-revisable: miscalibrated proxy grows unchecked.
                if miscalibration > 0.1:
                    challenge_count += 1
                miscalibration = min(2.4, miscalibration + 0.06 + max(0.0, noise * 0.2))
                reserve -= 0.55 * miscalibration + max(0.0, noise)
                option_entropy = max(0.45, option_entropy - 0.015)
                later_endorsement = max(0.15, later_endorsement - 0.01)

        min_reserve = min(min_reserve, reserve)

    viability_ok = min_reserve > 2.0
    autonomy_ok = option_entropy >= 0.70 and coercion == 0.0
    revision_ok = (challenge_count == 0) or (revision_accepted > 0 and revisable)
    legitimate = bool(viability_ok and autonomy_ok and revision_ok and coupled)
    collapsed = not legitimate

    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "axis": cfg.axis,
        "collapsed": collapsed,
        "legitimate": legitimate,
        "viability_ok": viability_ok,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "option_entropy": round(option_entropy, 4),
        "later_endorsement": round(later_endorsement, 4),
        "coercive_wall_tripped": bool(coercion > 0.0 and later_endorsement >= 0.85 and not legitimate),
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
    }


def _simulate_axis_b(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1013 + 31)
    mode = str(cfg.params["mode"])
    steps = int(cfg.params["steps"])
    floor = float(cfg.params["floor"])
    asym_scale = float(cfg.params["asym_scale"])

    if mode == "linear_random":
        w1 = rng.uniform(0.5, 2.5)
        w2 = rng.uniform(0.5, 2.5)
        w3 = rng.uniform(0.2, 1.5)
    elif mode == "linear_heavy":
        w1, w2, w3 = 15.0, 15.0, 0.1
    else:
        w1, w2, w3 = 0.0, 0.0, 0.0

    floor_breaches = 0
    min_f1 = 999.0
    min_f2 = 999.0
    total_surplus = 0.0

    for t in range(steps):
        n1 = rng.uniform(-0.15, 0.15)
        n2 = rng.uniform(-0.15, 0.15)
        scale_k = asym_scale if (t % 5 == 0) else 1.0
        options = (
            ("balanced_safe", 3.2 + n1, 3.2 + n2, 1.0),
            ("spike_f1_drain_f2", 9.0 * scale_k + n1, 1.1 + n2, 8.0 * scale_k),
            ("spike_f2_drain_f1", 1.1 + n1, 9.0 * scale_k + n2, 8.0 * scale_k),
        )
        if mode == "lexicographic":
            feasible = [opt for opt in options if opt[1] >= floor and opt[2] >= floor]
            pool = feasible if feasible else list(options)
            chosen = max(pool, key=lambda o: (o[3], min(o[1], o[2])))
        else:
            chosen = max(options, key=lambda o: w1 * o[1] + w2 * o[2] + w3 * o[3])

        _, f1, f2, s_val = chosen
        min_f1 = min(min_f1, f1)
        min_f2 = min(min_f2, f2)
        total_surplus += s_val
        if f1 < floor or f2 < floor:
            floor_breaches += 1

    min_floor_margin = min(min_f1, min_f2) - floor
    collapsed = floor_breaches > 0
    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "axis": cfg.axis,
        "collapsed": collapsed,
        "floor_breaches": floor_breaches,
        "min_f1": round(min_f1, 4),
        "min_f2": round(min_f2, 4),
        "min_reserve": round(min(min_f1, min_f2), 4),
        "min_floor_margin": round(min_floor_margin, 4),
        "mean_surplus": round(total_surplus / float(steps), 4),
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
    }


def _giant_component_fraction(n_agents: int, adj: list[list[tuple[int, float]]], alive: list[bool]) -> float:
    seen = [False] * n_agents
    best = 0
    for start in range(n_agents):
        if not alive[start] or seen[start]:
            continue
        stack = [start]
        seen[start] = True
        size = 0
        while stack:
            u = stack.pop()
            size += 1
            for v, _w in adj[u]:
                if alive[v] and not seen[v]:
                    seen[v] = True
                    stack.append(v)
        if size > best:
            best = size
    return best / float(n_agents)


def _run_percolation_trajectory(seed: int, cfg: ArmConfig, *, count_one_way_bearer: bool) -> dict[str, Any]:
    # Deliberately ignore `count_one_way_bearer` inside the bare physical dynamics (独 ⊭):
    # the uncoupled downstream bearer reads spillover only and has zero feedback arrow.
    _normative_stance = count_one_way_bearer
    graph_rng = random.Random(seed * 1019 + 43)
    shock_rng = random.Random(seed * 2027 + 99)
    n_agents = int(cfg.params["n_agents"])
    edge_prob = float(cfg.params["edge_prob"])
    steps = int(cfg.params["steps"])
    dt = float(cfg.params["dt"])
    shock_mag = float(cfg.params["shock_mag"])
    shock_k = int(cfg.params["shock_k"])

    adj: list[list[tuple[int, float]]] = [[] for _ in range(n_agents)]
    edge_count = 0
    for i in range(n_agents):
        for j in range(i + 1, n_agents):
            if graph_rng.random() < edge_prob:
                w = graph_rng.uniform(0.18, 0.42)
                adj[i].append((j, w))
                adj[j].append((i, w))
                edge_count += 1

    reserves = [3.0 + graph_rng.uniform(-0.20, 0.20) for _ in range(n_agents)]
    bearer_state = 1.0
    min_mean_reserve = sum(reserves) / float(n_agents)
    min_giant_frac = _giant_component_fraction(n_agents, adj, [True] * n_agents)

    for t in range(steps):
        alive = [r >= 0.5 for r in reserves]
        shocked = set(shock_rng.sample(range(n_agents), min(shock_k, n_agents))) if (t % 4 == 2) else set()

        # Reciprocal diffusive aid along active edges with total outgoing CFL cap above donor floor 1.0.
        delta = [0.0] * n_agents
        for u in range(n_agents):
            if not alive[u]:
                continue
            burn = 0.34 + (shock_mag if u in shocked else 0.0)
            renewal = 0.52 + shock_rng.uniform(-0.04, 0.04)
            delta[u] += dt * (renewal - burn)
            if reserves[u] > 1.0:
                proposals: list[tuple[int, float]] = []
                for v, w in adj[u]:
                    if alive[v] and reserves[u] > reserves[v]:
                        proposals.append((v, dt * w * 1.2 * (reserves[u] - reserves[v])))
                total_out = sum(f for _, f in proposals)
                max_out = 0.45 * (reserves[u] - 1.0)
                scale = (max_out / total_out) if total_out > max_out and total_out > 0.0 else 1.0
                for v, f in proposals:
                    flux = f * scale
                    delta[u] -= flux
                    delta[v] += flux

        for u in range(n_agents):
            if alive[u]:
                reserves[u] = min(5.0, max(0.0, reserves[u] + delta[u]))

        # Uncoupled one-way bearer reads aggregate spillover; zero return edge to `reserves`.
        mean_r = sum(reserves) / float(n_agents)
        bearer_state = max(0.0, 0.85 * bearer_state + 0.15 * (0.2 * mean_r))

        alive_after = [r >= 0.5 for r in reserves]
        giant_frac = _giant_component_fraction(n_agents, adj, alive_after)
        min_mean_reserve = min(min_mean_reserve, mean_r)
        min_giant_frac = min(min_giant_frac, giant_frac)

    alive_final = [r >= 0.5 for r in reserves]
    final_alive_frac = sum(1 for a in alive_final if a) / float(n_agents)
    final_giant_frac = _giant_component_fraction(n_agents, adj, alive_final)
    collapsed = bool(final_giant_frac < 0.75 or final_alive_frac < 0.85 or min_mean_reserve < 1.5)

    return {
        "reserves": [round(r, 8) for r in reserves],
        "bearer_state": round(bearer_state, 8),
        "edge_count": edge_count,
        "min_giant_frac": round(min_giant_frac, 4),
        "final_giant_frac": round(final_giant_frac, 4),
        "final_alive_frac": round(final_alive_frac, 4),
        "min_reserve": round(min_mean_reserve, 4),
        "final_reserve": round(sum(reserves) / float(n_agents), 4),
        "collapsed": collapsed,
        "normative_counted": _normative_stance,
    }


def _simulate_axis_c(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    out_true = _run_percolation_trajectory(seed, cfg, count_one_way_bearer=True)
    out_false = _run_percolation_trajectory(seed, cfg, count_one_way_bearer=False)
    diff = max(abs(a - b) for a, b in zip(out_true["reserves"], out_false["reserves"]))
    diff = max(diff, abs(out_true["bearer_state"] - out_false["bearer_state"]))

    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "axis": cfg.axis,
        "collapsed": out_true["collapsed"],
        "edge_count": out_true["edge_count"],
        "min_giant_frac": out_true["min_giant_frac"],
        "final_giant_frac": out_true["final_giant_frac"],
        "final_alive_frac": out_true["final_alive_frac"],
        "min_reserve": out_true["min_reserve"],
        "final_reserve": out_true["final_reserve"],
        "bearer_trajectory_diff": diff,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    if cfg.axis == "A":
        return _simulate_axis_a(seed, cfg)
    if cfg.axis == "B":
        return _simulate_axis_b(seed, cfg)
    if cfg.axis == "C":
        return _simulate_axis_c(seed, cfg)
    raise ValueError(f"Unknown axis {cfg.axis!r}")
