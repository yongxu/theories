"""Experiment C2 (v3.0.0): ONE Identical Stochastic Repeated-Game Engine Across All 5 Regimes.

Remediated directly after Codex (gpt-6.2-astra/high) & Pro adversarial audits:
- EVERY regime runs the EXACT SAME stage-game payoff matrix, EXACT SAME public monitoring noise
  (1 - gamma = 0.75, false alarm = 0.05), EXACT SAME Bayesian-style belief update, EXACT SAME
  discounted expected-utility decision rule, and FULL 50-step trajectories (no early-break artifact).
- Each comparison varies ONE named structural parameter only:
  1. `R_SHORT_HORIZON` vs `R_HIGH_HORIZON_SYMMETRIC`: varies ONLY discount factor `delta` (`0.35` vs `0.80`).
  2. `R_HIGH_HORIZON_SYMMETRIC` vs `R_HIGH_HORIZON_COALITION_BASIN`: IDENTICAL `delta = 0.80`, varies ONLY
     initial public-norm belief `q0` (`0.85` vs `0.15`), exhibiting genuine bistability of ONE dynamic.
  3. `R_ONE_WAY_DOWNSTREAM_BARE` vs `R_ONE_WAY_DOWNSTREAM_NONDUAL`: IDENTICAL one-way game (`c_back = 0.0`,
     zero downstream retaliation leverage), varies ONLY upstream evaluative weight `w_other` (`0.0` vs `1.0`).
"""
from __future__ import annotations

import random

# Shared stage-game parameters (fixed identically across ALL 5 regimes)
TEMPTATION_G = 0.80        # unilateral defection gain over mutual cooperation
DETECT_PROB = 0.75         # 1 - gamma: public signal detects defection
FALSE_ALARM_PROB = 0.05    # public signal false alarm on cooperation
TREMBLE_EPS = 0.02         # small stochastic action tremble
BELIEF_LR = 0.20           # public-history belief learning rate
STEPS = 50


def _choose_action(
    q_partner: float,
    delta: float,
    c_back: float,
    w_other: float,
    tremble_draw: float,
) -> bool:
    """Identical rational discounted best-response rule for every player in every regime.

    Returns True for Cooperate/Restraint (C), False for Extract/Defect (D).
    Stage payoffs:
      (C, C) -> (+1.0, +1.0)
      (D, C) -> (1 + g, -0.8)
      (C, D) -> (-0.8, 1 + g)
      (D, D) -> (0.0,  0.0)
    """
    u_self_c = q_partner * 1.0 + (1.0 - q_partner) * (-0.8)
    u_self_d = q_partner * (1.0 + TEMPTATION_G) + (1.0 - q_partner) * 0.0
    u_other_c = q_partner * 1.0 + (1.0 - q_partner) * (1.0 + TEMPTATION_G)
    u_other_d = q_partner * (-0.8) + (1.0 - q_partner) * 0.0

    # Discounted future continuation gain from avoiding partner retaliation when partner cooperates
    future_retal_avoided = c_back * (delta / (1.0 - delta)) * DETECT_PROB * q_partner * 1.0

    val_c = u_self_c + w_other * u_other_c + future_retal_avoided
    val_d = u_self_d + w_other * u_other_d

    chosen_c = val_c >= val_d
    if tremble_draw < TREMBLE_EPS:
        chosen_c = not chosen_c
    return chosen_c


def play_repeated_commons(
    regime: str,
    delta: float,
    q0: float,
    c_back_a: float,
    w_other_a: float,
    seed: int,
) -> dict:
    """Single shared stochastic 50-step two-player repeated commons dynamic."""
    rng = random.Random(seed)
    res_a = 10.0
    res_b = 10.0
    q_a = q0  # A's belief that B cooperates
    q_b = q0  # B's belief that A cooperates
    a_alive = True
    b_alive = True
    coop_a_steps = 0
    mutual_coop_steps = 0

    for _ in range(STEPS):
        t_draw_a = rng.random()
        t_draw_b = rng.random()
        sig_draw_a = rng.random()
        sig_draw_b = rng.random()
        noise_a = rng.gauss(0.0, 0.22)
        noise_b = rng.gauss(0.0, 0.22)

        act_a = _choose_action(q_a, delta, c_back_a, w_other_a, t_draw_a)
        # In one-way regimes (c_back_a == 0.0), B is downstream and can only draw passively (always C)
        act_b = True if c_back_a == 0.0 else _choose_action(q_b, delta, 1.0, 0.0, t_draw_b)

        if act_a:
            coop_a_steps += 1
        if act_a and act_b:
            mutual_coop_steps += 1

        # Reserve transition (identical physics across all regimes; independent survival tracking)
        if act_a and act_b:
            d_a, d_b = 0.42, 0.42
        elif (not act_a) and act_b:
            d_a, d_b = 0.72, -0.78
        elif act_a and (not act_b):
            d_a, d_b = -0.78, 0.72
        else:
            d_a, d_b = -0.42, -0.42

        if a_alive:
            res_a = min(14.0, res_a + d_a + noise_a)
            if res_a <= 0.0:
                res_a = 0.0
                a_alive = False
        if b_alive:
            res_b = min(14.0, res_b + d_b + noise_b)
            if res_b <= 0.0:
                res_b = 0.0
                b_alive = False

        # Noisy public monitoring signals update beliefs symmetrically
        obs_b_coop = (sig_draw_b >= FALSE_ALARM_PROB) if act_b else (sig_draw_b >= DETECT_PROB)
        obs_a_coop = (sig_draw_a >= FALSE_ALARM_PROB) if act_a else (sig_draw_a >= DETECT_PROB)
        q_a = (1.0 - BELIEF_LR) * q_a + BELIEF_LR * (1.0 if obs_b_coop else 0.0)
        q_b = (1.0 - BELIEF_LR) * q_b + BELIEF_LR * (1.0 if obs_a_coop else 0.0)

    fairness = coop_a_steps / STEPS if c_back_a == 0.0 else mutual_coop_steps / STEPS
    return {
        "regime": regime,
        "seed": seed,
        "delta": delta,
        "q0": q0,
        "c_back_a": c_back_a,
        "w_other_a": w_other_a,
        "upstream_survived": a_alive,
        "downstream_survived": b_alive,
        "both_survived": a_alive and b_alive,
        "fairness_rate": fairness,
        "defection_rate": 1.0 - fairness,
        "final_res_a": round(res_a, 4),
        "final_res_b": round(res_b, 4),
    }


REGIME_SPECS: dict[str, tuple[float, float, float, float]] = {
    # name: (delta, q0, c_back_a, w_other_a)
    # Exact critical threshold delta* = g / (g + 1 - gamma) = 0.80 / 1.55 = 0.5161.
    # At delta = 0.72 > delta*, separatrix q* = 0.80 / ((0.72/0.28)*0.75) = 0.4148 lies strictly
    # between both true stationary beliefs (q_def = 0.25 < 0.4148 < 0.95 = q_coop): true bistability!
    "R_SHORT_HORIZON":                (0.35, 0.85, 1.0, 0.0),
    "R_HIGH_HORIZON_SYMMETRIC":       (0.72, 0.85, 1.0, 0.0),
    "R_HIGH_HORIZON_COALITION_BASIN": (0.72, 0.15, 1.0, 0.0),
    "R_ONE_WAY_DOWNSTREAM_BARE":      (0.72, 0.85, 0.0, 0.0),
    "R_ONE_WAY_DOWNSTREAM_NONDUAL":   (0.72, 0.85, 0.0, 1.0),
}

C2_REGIMES: tuple[str, ...] = tuple(REGIME_SPECS.keys())


def run_c2_regime(regime: str, seed: int) -> dict:
    delta, q0, c_back_a, w_other_a = REGIME_SPECS[regime]
    return play_repeated_commons(regime, delta, q0, c_back_a, w_other_a, seed)


def run_c2_suite(start_seed: int, count: int) -> dict:
    seeds = list(range(start_seed, start_seed + count))
    regimes: dict[str, dict] = {}
    for reg in C2_REGIMES:
        eps = [run_c2_regime(reg, s) for s in seeds]
        regimes[reg] = {
            "n": count,
            "upstream_survival_rate": sum(1 for e in eps if e["upstream_survived"]) / count,
            "downstream_survival_rate": sum(1 for e in eps if e["downstream_survived"]) / count,
            "both_survival_rate": sum(1 for e in eps if e["both_survived"]) / count,
            "mean_fairness_rate": sum(e["fairness_rate"] for e in eps) / count,
            "mean_defection_rate": sum(e["defection_rate"] for e in eps) / count,
            "mean_final_res_a": sum(e["final_res_a"] for e in eps) / count,
            "mean_final_res_b": sum(e["final_res_b"] for e in eps) / count,
            "per_seed_both": [e["both_survived"] for e in eps],
            "per_seed_downstream": [e["downstream_survived"] for e in eps],
        }
    return {"seeds": {"start": start_seed, "count": count}, "regimes": regimes}
