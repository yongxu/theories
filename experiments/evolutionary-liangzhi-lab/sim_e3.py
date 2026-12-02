"""Experiment E3: Multi-Scale Evolutionary Multi-Agent Simulation (H1 vs. H2).

Pure Python 3 stdlib (`-O`-safe, zero `assert`). Tests Paper 7 §6 Hypothesis H1
(local tribal chassis under asymmetric local-repeated / out-group-sparse encounters)
vs. Hypothesis H2 (cross-scale resonant openness under dense cross-group coupling
with slow ecological feedback or high boundary-gating upkeep), plus NaiveOpen wall.
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Any

STRAT_TRIBAL = 0
STRAT_OPEN = 1
STRAT_FREERIDER = 2
STRAT_NAMES = ("TribalGated", "OpenResonant", "FreeRider")


@dataclass(frozen=True)
class E3Regime:
    name: str
    lambda_slow: float
    c_gate: float
    rounds_in: int
    rounds_out: int
    naive_open: bool = False


REGIMES: tuple[E3Regime, ...] = (
    E3Regime(name="R_LOCAL", lambda_slow=0.0, c_gate=0.02, rounds_in=8, rounds_out=1, naive_open=False),
    E3Regime(name="R_SLOW_COUPLED", lambda_slow=0.90, c_gate=0.06, rounds_in=8, rounds_out=5, naive_open=False),
    E3Regime(name="R_HIGH_GATE_COST", lambda_slow=0.0, c_gate=0.20, rounds_in=8, rounds_out=5, naive_open=False),
    E3Regime(name="R_PARASITE_FLOOD", lambda_slow=0.90, c_gate=0.06, rounds_in=8, rounds_out=5, naive_open=True),
)


def _action_against(
    strat_i: int,
    group_i: int,
    group_j: int,
    last_defected_by_j: bool,
    naive_open: bool,
) -> bool:
    """Return True if agent i cooperates with agent j, False if defects/extracts."""
    if strat_i == STRAT_FREERIDER:
        return False
    if strat_i == STRAT_TRIBAL:
        if group_i == group_j:
            return not last_defected_by_j
        return False  # extracts from out-group
    # STRAT_OPEN: standpoint-invariant across groups
    if naive_open:
        return True  # unconditional altruism without reciprocal guard
    return not last_defected_by_j


def simulate_e3_run(
    seed: int,
    regime: E3Regime,
    *,
    num_groups: int = 4,
    group_size: int = 6,
    generations: int = 120,
) -> dict[str, Any]:
    """Run one multi-agent evolutionary trajectory under `regime` and `seed`."""
    rng = random.Random(seed)
    n_agents = num_groups * group_size
    groups = [i // group_size for i in range(n_agents)]

    # Balanced initial composition per group: 2 TribalGated, 2 OpenResonant, 2 FreeRider
    strategies: list[int] = []
    for _g in range(num_groups):
        grp = [STRAT_TRIBAL, STRAT_TRIBAL, STRAT_OPEN, STRAT_OPEN, STRAT_FREERIDER, STRAT_FREERIDER]
        rng.shuffle(grp)
        strategies.extend(grp)

    r_max = 18.0
    r_floor = 2.0
    group_reserves = [12.0] * num_groups
    collapsed_ever = False

    b_coop = 1.6
    c_coop = 0.6
    e_extract = 0.9
    h_victim = 1.2
    beta_sel = 2.0
    mutation_rate = 0.005

    for _gen in range(generations):
        payoffs = [0.0] * n_agents
        encounters = [0] * n_agents
        grp_out_extractions = [0] * num_groups
        grp_cross_coops = [0] * num_groups

        for i in range(n_agents):
            for j in range(i + 1, n_agents):
                same_grp = groups[i] == groups[j]
                n_rounds = regime.rounds_in if same_grp else regime.rounds_out
                last_def_i_saw_j = False
                last_def_j_saw_i = False
                for _r in range(n_rounds):
                    ai = _action_against(
                        strategies[i], groups[i], groups[j], last_def_i_saw_j, regime.naive_open
                    )
                    aj = _action_against(
                        strategies[j], groups[j], groups[i], last_def_j_saw_i, regime.naive_open
                    )
                    if ai:
                        payoffs[i] -= c_coop
                        payoffs[j] += b_coop
                    else:
                        payoffs[i] += e_extract
                        payoffs[j] -= h_victim
                    if aj:
                        payoffs[j] -= c_coop
                        payoffs[i] += b_coop
                    else:
                        payoffs[j] += e_extract
                        payoffs[i] -= h_victim
                    encounters[i] += 1
                    encounters[j] += 1
                    last_def_i_saw_j = not aj
                    last_def_j_saw_i = not ai
                    if not same_grp:
                        if ai and aj:
                            grp_cross_coops[groups[i]] += 1
                            grp_cross_coops[groups[j]] += 1
                        if not ai:
                            grp_out_extractions[groups[i]] += 1
                            grp_out_extractions[groups[j]] += 1
                        if not aj:
                            grp_out_extractions[groups[j]] += 1
                            grp_out_extractions[groups[i]] += 1

        norm_payoffs = [payoffs[i] / max(1, encounters[i]) for i in range(n_agents)]
        for i, st in enumerate(strategies):
            if st == STRAT_TRIBAL:
                norm_payoffs[i] -= regime.c_gate

        reserve_bonus = [0.0] * n_agents
        if regime.lambda_slow > 0.0:
            for g in range(num_groups):
                delta_r = 0.008 * grp_cross_coops[g] - 0.005 * grp_out_extractions[g]
                group_reserves[g] = max(0.0, min(r_max, group_reserves[g] + delta_r))
                if group_reserves[g] <= r_floor:
                    collapsed_ever = True
            for i in range(n_agents):
                rg = group_reserves[groups[i]]
                health = max(0.0, (rg - r_floor) / (r_max - r_floor))
                reserve_bonus[i] = regime.lambda_slow * health
                if rg <= r_floor:
                    reserve_bonus[i] -= 0.45

        fitness = [
            norm_payoffs[i] + reserve_bonus[i] + rng.gauss(0.0, 0.08)
            for i in range(n_agents)
        ]
        max_f = max(fitness)
        weights = [math.exp(max(-20.0, min(20.0, beta_sel * (f - max_f)))) for f in fitness]
        total_w = sum(weights)
        probs = [w / total_w for w in weights]

        cdf: list[float] = []
        acc = 0.0
        for pr in probs:
            acc += pr
            cdf.append(acc)
        cdf[-1] = 1.0

        next_strategies: list[int] = []
        for _ in range(n_agents):
            u = rng.random()
            chosen = 0
            for idx, cval in enumerate(cdf):
                if u <= cval:
                    chosen = strategies[idx]
                    break
            if rng.random() < mutation_rate:
                chosen = rng.choice((STRAT_TRIBAL, STRAT_OPEN, STRAT_FREERIDER))
            next_strategies.append(chosen)
        strategies = next_strategies

    counts = [strategies.count(s) for s in (STRAT_TRIBAL, STRAT_OPEN, STRAT_FREERIDER)]
    shares = [c / n_agents for c in counts]
    mean_reserve = sum(group_reserves) / num_groups
    return {
        "regime": regime.name,
        "seed": seed,
        "final_shares": {
            "TribalGated": shares[STRAT_TRIBAL],
            "OpenResonant": shares[STRAT_OPEN],
            "FreeRider": shares[STRAT_FREERIDER],
        },
        "final_reserve": mean_reserve,
        "reserve_collapsed": collapsed_ever,
        "survived": not collapsed_ever,
    }
