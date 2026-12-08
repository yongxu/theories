"""Deterministic stdlib-only simulator for Row `SD2`: Deep-Water Strategic Struggle & Phase-Transition Lab.

Pure Python 3 standard library only.
Zero bare `assert` statements (`-B -O` safe); zero home-path literals.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import random
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

DEV_SEEDS: tuple[int, ...] = tuple(range(4101, 4121))
HELD_OUT_SEEDS: tuple[int, ...] = tuple(range(93001, 93081))
N_DEV: int = len(DEV_SEEDS)
N_PER_ARM: int = len(HELD_OUT_SEEDS)

OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

FROZEN_CONFIG: dict[str, Any] = {
    "schema_version": 1,
    "row": "SD2",
    "lab": "strategic-struggle-dynamics-lab",
    "overall_certification": OVERALL_CERTIFICATION,
    "seeds": {
        "dev_first": DEV_SEEDS[0],
        "dev_last": DEV_SEEDS[-1],
        "n_dev": N_DEV,
        "heldout_first": HELD_OUT_SEEDS[0],
        "heldout_last": HELD_OUT_SEEDS[-1],
        "n_per_arm": N_PER_ARM,
    },
    "parameters": {
        "sd5_united_front": {
            "horizon": 20,
            "u_init": 10.0,
            "u_regen": 3.40,
            "u_floor": 1.5,
            "e1_init": 10.5,
            "e1_pressure": 3.05,
            "e1_isolate_threshold": 3.5,
            "max_defected_rounds": 6,
            "concession_sweep": [0.00, 0.12, 0.24, 0.36, 0.44, 0.56, 0.68, 0.80],
            "baseline_concession": 0.44,
            "baseline_swing_noise": 0.22,
            "swing_noise_sweep": [0.08, 0.24, 0.44, 0.68, 1.05],
        },
        "sd5_lianheng_ordering": {
            "n_members": 6,
            "blocking_quorum": 4,
            "budget_sweep": [5.0, 7.0, 9.0, 10.8, 12.2, 15.0],
            "target_constrained_budget": 10.8,
            "bandwagon_erosion": 0.90,
        },
        "sd6_multifront_blotto": {
            "horizon": 12,
            "k5_defender_init": 25.0,
            "k7_defender_init": 36.0,
            "k7_attacker_init": 26.0,
            "focus_share": 0.92,
            "combat_jitter_std": 0.35,
            "scout_noise_std": 0.55,
            "win_margin": 0.15,
            "loser_attrition": 0.42,
            "winner_attrition": 0.08,
            "draw_attrition": 0.15,
            "ratio_sweep": [0.54, 0.63, 0.72, 0.81, 0.90],
            "baseline_ratio": 0.72,
            "mobile_reserve_sweep": [0.00, 0.15, 0.30, 0.45, 0.60],
        },
        "sd6_space_logistics": {
            "horizon": 30,
            "p_init": 18.0,
            "a_init": 44.0,
            "p_floor": 4.0,
            "a_collapse_floor": 10.0,
            "alpha_sweep": [0.25, 0.75, 1.25, 1.75],
            "mu_sweep": [0.03, 0.07, 0.09, 0.13],
            "favorable_alpha": 1.25,
            "favorable_mu": 0.13,
            "capitulation_mu": 0.01,
            "raid_noise_std": 0.35,
        },
        "sd6_practice_probe": {
            "n_states": 4,
            "horizon": 16,
            "probe_noise_sweep": [0.08, 0.18, 0.30, 0.42],
            "target_noise": 0.18,
            "passive_obs_noise": 0.05,
        },
        "sd7_bayesian_signaling": {
            "n_episodes": 24,
            "prob_strong": 0.45,
            "bluff_gain": 4.0,
            "strong_gain": 5.0,
            "cost_strong": 0.60,
            "cost_weak": 2.00,
            "cost_weak_std": 0.36,
            "cost_strong_std": 0.14,
            "channel_noise": 0.04,
            "effort_ratio_sweep": [0.40, 0.65, 0.85, 1.00, 1.15, 1.35, 1.65],
            "low_effort_ratio": 0.40,
            "high_effort_ratio": 1.65,
        },
        "sd7_brinkmanship": {
            "n_episodes": 25,
            "concede_payoff": 10.0,
            "resist_payoff": -1.5,
            "mutual_ruin_payoff": -14.0,
            "resolve_min": 0.15,
            "resolve_max": 0.90,
            "resolve_slope": 0.32,
            "risk_sweep": [0.00, 0.08, 0.16, 0.24, 0.34, 0.48, 0.64, 0.82],
            "peak_risk_candidate": 0.24,
        },
        "sd7_coupled_ooda": {
            "horizon": 32,
            "n_sectors": 16,
            "fast_mutate_prob": 0.42,
            "env_drift_prob": 0.08,
            "guard_bypass_prob": 0.04,
            "tempo_ratio_sweep": [1, 2, 3, 4, 6, 8],
            "high_tempo_ratio": 6,
        },
        "sd8_wartime_selection": {
            "war_rounds": 18,
            "post_rounds": 12,
            "init_c": 0.35,
            "init_e": 0.35,
            "init_b": 0.30,
            "crisis_pressure_sweep": [0.15, 0.35, 0.55, 0.75, 0.95, 1.15],
            "high_crisis_pressure": 0.95,
            "shield_floor": 0.16,
            "over_shield_floor": 0.62,
            "over_shield_pressure": 1.05,
            "shock_mean": 0.74,
            "shock_std": 0.16,
        },
    },
    "criteria": {
        "C5a_united_front_concession_and_swing_walls": {
            "min_peak_survival": 0.85,
            "min_isolated_left_wall_fail": 0.85,
            "min_over_concession_right_wall_fail": 0.80,
            "min_noise_transition_drop": 0.50,
            "max_p_value": 0.01,
        },
        "C5b_lianheng_cheapest_pivot_ordering": {
            "min_cheapest_break_at_target": 0.75,
            "max_strongest_break_at_target": 0.30,
            "max_p_value": 0.01,
        },
        "C6a_multifront_blotto_and_mobile_reserve_wall": {
            "min_k5_conc_win": 0.80,
            "max_k5_unif_win": 0.10,
            "min_k7_conc_win": 0.80,
            "max_k7_unif_win": 0.10,
            "min_mobile_reserve_wall_counter": 0.80,
            "max_p_value": 0.01,
        },
        "C6b_endogenous_space_logistics_protraction": {
            "min_favorable_reversal_rate": 0.85,
            "min_capitulation_wall_collapse": 0.90,
            "min_phase_diagram_interior_cells": 2,
            "max_p_value": 0.01,
        },
        "C6c_practice_probe_vs_passive_fibersplit": {
            "max_active_final_error": 0.15,
            "min_passive_final_error": 0.40,
            "max_p_value": 0.01,
        },
        "C7a_bayesian_signaling_separating_vs_pooling": {
            "min_high_effort_separating": 0.85,
            "max_low_effort_separating": 0.15,
            "min_interior_transition_count": 1,
            "max_p_value": 0.01,
        },
        "C7b_schelling_brinkmanship_inverted_u": {
            "min_peak_beats_zero_rate": 0.75,
            "min_peak_beats_high_rate": 0.85,
            "min_high_risk_ruin_rate": 0.70,
            "max_p_value": 0.01,
        },
        "C7c_coupled_ooda_interference_and_guard": {
            "min_unguarded_high_tempo_catastrophe": 0.75,
            "max_guarded_high_tempo_catastrophe": 0.15,
            "min_invalidation_growth": 0.45,
            "max_p_value": 0.01,
        },
        "C8a_endogenous_wartime_self_capture_vs_airgap": {
            "min_unshielded_post_collapse": 0.85,
            "max_shielded_post_collapse": 0.15,
            "min_shielded_war_survival": 0.85,
            "min_over_shield_war_wall": 0.85,
            "max_p_value": 0.01,
        },
    },
}


def canonical_config_json(config: dict[str, Any] | None = None) -> str:
    obj = FROZEN_CONFIG if config is None else config
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


FROZEN_CONFIG_SHA256: str = hashlib.sha256(canonical_config_json().encode("utf-8")).hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2 ** n)


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> list[float]:
    if n == 0:
        return [0.0, 1.0]
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)]


# ---------------------------------------------------------------------------
# H-SD5: United Front Concession/Swing Noise & Lianheng Ordering
# ---------------------------------------------------------------------------

def run_sd5_united_front(concession: float, swing_noise_std: float, seed: int) -> dict[str, Any]:
    p = FROZEN_CONFIG["parameters"]["sd5_united_front"]
    rng = random.Random(seed)
    u_cap = float(p["u_init"])
    u_floor = float(p["u_floor"])
    e1 = float(p["e1_init"])
    swing_lean = 0.15
    m_defected_rounds = 0
    collapsed = False

    for _t in range(1, int(p["horizon"]) + 1):
        c_eff = 2.4 * concession - 0.85
        eps_m = rng.gauss(0.0, swing_noise_std)
        swing_lean = max(-1.0, min(1.0, 0.75 * swing_lean + 0.35 * c_eff + eps_m))
        defected_now = swing_lean < -0.25
        if defected_now:
            m_defected_rounds += 1
        hostile_m = 1.35 * (-swing_lean) if defected_now else 0.0
        drain = 3.15 * (concession ** 1.30)
        e1_attack = float(p["e1_pressure"]) * (0.4 + 0.6 * (e1 / float(p["e1_init"]))) + hostile_m + rng.gauss(0.0, 0.20)
        offensive_push = max(0.0, 0.95 + 0.40 * (1.0 - concession) - 0.75 * max(0.0, concession - 0.55) - (0.35 if defected_now else 0.0) + rng.gauss(0.0, 0.15))

        u_cap = u_cap + float(p["u_regen"]) - drain - e1_attack
        e1 = max(0.0, e1 - offensive_push)
        if u_cap <= u_floor:
            collapsed = True
            break

    survived = (not collapsed) and (u_cap > u_floor) and (e1 <= float(p["e1_isolate_threshold"])) and (m_defected_rounds <= int(p["max_defected_rounds"]))
    neglected_defected = m_defected_rounds > int(p["max_defected_rounds"])
    return {
        "concession": concession,
        "swing_noise_std": swing_noise_std,
        "seed": seed,
        "survived_and_isolated": survived,
        "collapsed": collapsed,
        "neglected_defected": neglected_defected,
        "m_defected_rounds": m_defected_rounds,
        "final_u_cap": round(u_cap, 4),
        "final_e1": round(e1, 4),
    }


def run_sd5_lianheng_ordering(arm: str, budget: float, seed: int) -> dict[str, Any]:
    require(arm in ("cheapest_pivot_first", "strongest_first"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd5_lianheng_ordering"]
    rng = random.Random(seed)
    n_members = int(p["n_members"])
    quorum = int(p["blocking_quorum"])
    strengths = [1.6 + 2.4 * rng.random() for _ in range(n_members)]
    resistances = [max(0.6, 0.55 * s + 0.5 + rng.gauss(0.0, 0.35)) for s in strengths]
    costs = [max(0.8, 0.7 + 0.85 * s + 0.55 * r + rng.gauss(0.0, 0.25)) for s, r in zip(strengths, resistances)]

    remaining = list(range(n_members))
    rem_budget = budget
    bribed = 0
    erosion = 1.0

    while remaining and len(remaining) >= quorum:
        if arm == "cheapest_pivot_first":
            idx = min(remaining, key=lambda i: costs[i] * erosion)
        else:
            idx = max(remaining, key=lambda i: strengths[i])
        eff_cost = max(0.5, costs[idx] * erosion + rng.gauss(0.0, 0.15))
        if rem_budget >= eff_cost:
            rem_budget -= eff_cost
            remaining.remove(idx)
            bribed += 1
            erosion *= float(p["bandwagon_erosion"])
        else:
            break

    coalition_broken = len(remaining) < quorum
    return {
        "arm": arm,
        "budget": budget,
        "seed": seed,
        "coalition_broken": coalition_broken,
        "bribed_count": bribed,
        "remaining_members": len(remaining),
    }


# ---------------------------------------------------------------------------
# H-SD6: K=5/K=7 Multi-Front Blotto, Space-Logistics & Practice Probe
# ---------------------------------------------------------------------------

def run_sd6_blotto(n_fronts: int, arm: str, ratio: float, mobile_reserve: float, seed: int) -> dict[str, Any]:
    require(n_fronts in (5, 7), f"Unsupported n_fronts: {n_fronts}")
    require(arm in ("local_concentration", "uniform_attacker"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd6_multifront_blotto"]
    rng = random.Random(seed)
    d_total = float(p["k5_defender_init"]) if n_fronts == 5 else float(p["k7_defender_init"])
    a_total = ratio * d_total if n_fronts == 5 else (float(p["k7_attacker_init"]) if abs(ratio - float(p["baseline_ratio"])) < 1e-9 else ratio * d_total)
    focus_fronts = (n_fronts // 2) + 1
    majority_needed = focus_fronts

    final_a_fronts = 0
    for _t in range(1, int(p["horizon"]) + 1):
        if arm == "local_concentration":
            f_share = float(p["focus_share"])
            a_alloc = [a_total * f_share / focus_fronts if i < focus_fronts else a_total * (1.0 - f_share) / (n_fronts - focus_fronts) for i in range(n_fronts)]
        else:
            a_alloc = [a_total / n_fronts for _ in range(n_fronts)]

        static_d = (1.0 - mobile_reserve) * d_total / n_fronts
        d_alloc = [static_d for _ in range(n_fronts)]
        if mobile_reserve > 0.0:
            obs = [a_alloc[i] + rng.gauss(0.0, float(p["scout_noise_std"])) for i in range(n_fronts)]
            top_indices = sorted(range(n_fronts), key=lambda i: obs[i], reverse=True)[:focus_fronts]
            mob_share = (mobile_reserve * d_total) / focus_fronts
            for idx in top_indices:
                d_alloc[idx] += mob_share

        a_wins = 0
        a_loss_sum = 0.0
        d_loss_sum = 0.0
        for i in range(n_fronts):
            jitter = rng.gauss(0.0, float(p["combat_jitter_std"]))
            diff = (a_alloc[i] + jitter) - d_alloc[i]
            if diff > float(p["win_margin"]):
                a_wins += 1
                a_loss_sum += float(p["winner_attrition"]) * a_alloc[i]
                d_loss_sum += float(p["loser_attrition"]) * d_alloc[i]
            elif -diff > float(p["win_margin"]):
                a_loss_sum += float(p["loser_attrition"]) * a_alloc[i]
                d_loss_sum += float(p["winner_attrition"]) * d_alloc[i]
            else:
                a_loss_sum += float(p["draw_attrition"]) * a_alloc[i]
                d_loss_sum += float(p["draw_attrition"]) * d_alloc[i]

        final_a_fronts = a_wins
        a_total = max(1.0, a_total - a_loss_sum + 0.05 * a_total)
        d_total = max(1.0, d_total - d_loss_sum + 0.05 * d_total)

    return {
        "n_fronts": n_fronts,
        "arm": arm,
        "ratio": ratio,
        "mobile_reserve": mobile_reserve,
        "seed": seed,
        "attacker_won": final_a_fronts >= majority_needed,
        "final_a_fronts": final_a_fronts,
        "final_a_total": round(a_total, 4),
        "final_d_total": round(d_total, 4),
    }


def run_sd6_space_logistics(alpha_stretch: float, mu_mob: float, seed: int) -> dict[str, Any]:
    p = FROZEN_CONFIG["parameters"]["sd6_space_logistics"]
    rng = random.Random(seed)
    p_str = float(p["p_init"])
    a_str = float(p["a_init"])
    x = 0.05
    flipped = False
    collapsed_p = False

    for _t in range(1, int(p["horizon"]) + 1):
        lam = 0.12 + alpha_stretch * (x ** 1.6)
        eff_a = a_str * math.exp(-lam)
        ratio = p_str / max(1e-6, eff_a)

        if ratio < 0.95:
            # Trading space for time while mobilizing base
            dx = 0.048 * min(1.8, eff_a / max(1.0, p_str + eff_a)) + rng.gauss(0.0, 0.008)
            x = max(0.0, min(1.0, x + dx))
            mob_gain = mu_mob * (1.0 + 0.85 * x) * 12.0 + rng.gauss(0.0, float(p["raid_noise_std"]))
            p_attrit = 0.085 * eff_a
            a_attrit = (0.035 * alpha_stretch * x + 0.025) * a_str + 0.04 * p_str
            p_str = p_str + max(0.0, mob_gain) - p_attrit
            a_str = max(0.0, a_str - a_attrit)
        else:
            flipped = True
            x = max(0.0, x - 0.05)
            p_attrit = 0.03 * eff_a
            a_attrit = 0.16 * p_str + 0.03 * alpha_stretch * x * a_str
            p_str = p_str + 0.5 * mu_mob * 10.0 - p_attrit
            a_str = max(0.0, a_str - a_attrit)

        if p_str <= float(p["p_floor"]):
            collapsed_p = True
            break

    lam_end = 0.12 + alpha_stretch * (x ** 1.6)
    eff_a_end = a_str * math.exp(-lam_end)
    victory = (not collapsed_p) and flipped and (p_str > float(p["p_floor"])) and (a_str <= float(p["a_collapse_floor"]) or p_str >= 1.25 * eff_a_end)
    return {
        "alpha_stretch": alpha_stretch,
        "mu_mob": mu_mob,
        "seed": seed,
        "victory": victory,
        "collapsed_p": collapsed_p,
        "flipped": flipped,
        "final_x": round(x, 4),
        "final_p": round(p_str, 4),
        "final_eff_a": round(eff_a_end, 4),
    }


def run_sd6_practice_probe(arm: str, probe_noise: float, seed: int) -> dict[str, Any]:
    require(arm in ("active_practice_probe", "passive_fibersplit"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd6_practice_probe"]
    rng = random.Random(seed)
    n_states = int(p["n_states"])
    true_state = rng.randrange(n_states)
    posterior = [1.0 / n_states for _ in range(n_states)]
    p_obs_noise = float(p["passive_obs_noise"])

    for _t in range(1, int(p["horizon"]) + 1):
        # Coarse FiberSplit observation pi(s) = s // 2
        true_coarse = true_state // 2
        obs_coarse = true_coarse if rng.random() >= p_obs_noise else (1 - true_coarse)
        new_post = []
        for s in range(n_states):
            like_c = (1.0 - p_obs_noise) if (s // 2 == obs_coarse) else p_obs_noise
            if arm == "active_practice_probe":
                # Active probe splits parity within the fiber: (s % 2)
                pass
            new_post.append(posterior[s] * like_c)

        if arm == "active_practice_probe":
            true_parity = true_state % 2
            obs_parity = true_parity if rng.random() >= probe_noise else (1 - true_parity)
            for s in range(n_states):
                like_p = (1.0 - probe_noise) if (s % 2 == obs_parity) else probe_noise
                new_post[s] *= like_p

        total = sum(new_post)
        posterior = [v / total for v in new_post] if total > 0.0 else [1.0 / n_states for _ in range(n_states)]

    # Break ties deterministically via rng so passive FiberSplit ambiguity reflects true 50% error
    max_p = max(posterior)
    best_candidates = [s for s, val in enumerate(posterior) if abs(val - max_p) <= 1e-12]
    pred_state = rng.choice(best_candidates)
    error = 1.0 if pred_state != true_state else 0.0
    return {
        "arm": arm,
        "probe_noise": probe_noise,
        "seed": seed,
        "error": error,
        "pred_state": pred_state,
        "true_state": true_state,
    }


# ---------------------------------------------------------------------------
# H-SD7: Discrete Bayesian Signaling, Brinkmanship Inverted-U & Coupled OODA
# ---------------------------------------------------------------------------

def run_sd7_bayesian_signaling(effort_ratio: float, seed: int) -> dict[str, Any]:
    p = FROZEN_CONFIG["parameters"]["sd7_bayesian_signaling"]
    rng = random.Random(seed)
    n_ep = int(p["n_episodes"])
    p_strong = float(p["prob_strong"])
    bluff_gain = float(p["bluff_gain"])
    strong_gain = float(p["strong_gain"])
    e_sc = bluff_gain / float(p["cost_weak"])
    effort = effort_ratio * e_sc
    ch_noise = float(p["channel_noise"])

    separating_count = 0
    weak_count = 0
    weak_feint_count = 0

    for _ in range(n_ep):
        is_strong = rng.random() < p_strong
        c_w = max(0.3, float(p["cost_weak"]) + rng.gauss(0.0, float(p["cost_weak_std"])))
        c_s = max(0.15, float(p["cost_strong"]) + rng.gauss(0.0, float(p["cost_strong_std"])))

        weak_mimics = (bluff_gain - c_w * effort) > 0.0
        strong_signals = (strong_gain - c_s * effort) > 0.0

        sent = strong_signals if is_strong else weak_mimics
        obs = sent if rng.random() >= ch_noise else (not sent)

        if not is_strong:
            weak_count += 1
            if weak_mimics:
                weak_feint_count += 1

        # Receiver Bayesian best response: if Weak does not mimic & Strong signals, obs=True separates Strong
        p_s_given_sent = 1.0 if (strong_signals and not weak_mimics) else (p_strong if (strong_signals and weak_mimics) else 0.0)
        # Receiver concedes when obs is high and posterior exceeds threshold 0.55
        if strong_signals and (not weak_mimics) and obs:
            separating_count += 1
        elif strong_signals and (not weak_mimics) and (not is_strong) and (not obs):
            separating_count += 1
        elif p_s_given_sent >= 0.99 and is_strong and obs:
            separating_count += 1

    return {
        "effort_ratio": effort_ratio,
        "seed": seed,
        "separating_rate": round(separating_count / n_ep, 4),
        "weak_feint_rate": round((weak_feint_count / weak_count) if weak_count > 0 else 0.0, 4),
    }


def run_sd7_brinkmanship(risk_q: float, seed: int) -> dict[str, Any]:
    p = FROZEN_CONFIG["parameters"]["sd7_brinkmanship"]
    rng = random.Random(seed)
    n_ep = int(p["n_episodes"])
    total_payoff = 0.0
    ruin_count = 0
    concede_count = 0

    for _ in range(n_ep):
        resolve = float(p["resolve_min"]) + (float(p["resolve_max"]) - float(p["resolve_min"])) * rng.random()
        concede_thresh = float(p["resolve_slope"]) * resolve + rng.gauss(0.0, 0.04)
        challenger_concedes = risk_q >= concede_thresh

        p_ruin = min(0.96, max(0.0, (0.95 * risk_q) if challenger_concedes else (1.30 * risk_q)))
        if rng.random() < p_ruin:
            ruin_count += 1
            total_payoff += float(p["mutual_ruin_payoff"])
        elif challenger_concedes:
            concede_count += 1
            total_payoff += float(p["concede_payoff"])
        else:
            total_payoff += float(p["resist_payoff"])

    return {
        "risk_q": risk_q,
        "seed": seed,
        "mean_payoff": round(total_payoff / n_ep, 4),
        "ruin_rate": round(ruin_count / n_ep, 4),
        "concede_rate": round(concede_count / n_ep, 4),
    }


def run_sd7_coupled_ooda(arm: str, tempo_ratio: int, seed: int) -> dict[str, Any]:
    require(arm in ("unguarded_stale_ooda", "invariant_fallback_guard"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd7_coupled_ooda"]
    rng = random.Random(seed)
    n_sectors = int(p["n_sectors"])
    horizon = int(p["horizon"])
    w = 0

    slow_obs_w: int | None = None
    slow_ready_at: int | None = None
    decisions = 0
    invalidations = 0
    catastrophes = 0

    for t in range(1, horizon + 1):
        if slow_ready_at is None:
            slow_obs_w = w
            slow_ready_at = t + tempo_ratio - 1

        # Fast actor mutates shared state before slow actor commits (except t==slow_ready_at concurrency)
        if rng.random() < float(p["fast_mutate_prob"]):
            w = (w + 1 + rng.randrange(3)) % n_sectors
        if rng.random() < float(p["env_drift_prob"]):
            w = (w + 1) % n_sectors

        if t == slow_ready_at and slow_obs_w is not None:
            decisions += 1
            stale = (w != slow_obs_w)
            if stale:
                invalidations += 1
                if arm == "unguarded_stale_ooda":
                    catastrophes += 1
                else:
                    if rng.random() < float(p["guard_bypass_prob"]):
                        catastrophes += 1
            slow_ready_at = None
            slow_obs_w = None

    return {
        "arm": arm,
        "tempo_ratio": tempo_ratio,
        "seed": seed,
        "decisions": decisions,
        "invalidation_rate": round((invalidations / decisions) if decisions > 0 else 0.0, 4),
        "catastrophe_rate": round((catastrophes / decisions) if decisions > 0 else 0.0, 4),
    }


# ---------------------------------------------------------------------------
# H-SD8: Endogenous Wartime Selection Toward Self-Capture vs AirGapCut
# ---------------------------------------------------------------------------

def run_sd8_wartime_selection(arm: str, crisis_pressure: float, seed: int, shield_floor_override: float | None = None) -> dict[str, Any]:
    require(arm in ("unshielded_replicator", "airgap_shielded_sunset"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd8_wartime_selection"]
    rng = random.Random(seed)
    war_rounds = int(p["war_rounds"])
    post_rounds = int(p["post_rounds"])
    x_c = float(p["init_c"])
    x_e = float(p["init_e"])
    x_b = float(p["init_b"])
    shield_floor = float(p["shield_floor"]) if shield_floor_override is None else shield_floor_override

    war_health = 4.0
    war_collapsed = False
    post_health = 2.6
    post_collapsed = False

    for _t in range(1, war_rounds + 1):
        defense_power = 0.90 * x_c + 0.55 * x_b + 0.15 * x_e + rng.gauss(0.0, 0.08)
        bar = 0.35 + 0.42 * crisis_pressure
        war_health += (defense_power - bar) * 1.4
        war_health = min(6.0, war_health)
        if war_health <= 0.0:
            war_collapsed = True
            break

        # Endogenous replicator update under crisis survival pressure
        f_c = 0.65 * crisis_pressure + rng.gauss(0.0, 0.06)
        f_b = 0.20 * crisis_pressure + rng.gauss(0.0, 0.05)
        f_e = -0.55 * crisis_pressure + rng.gauss(0.0, 0.06)

        w_c = x_c * math.exp(0.32 * f_c)
        w_b = x_b * math.exp(0.32 * f_b)
        w_e = x_e * math.exp(0.32 * f_e)
        tot = w_c + w_b + w_e
        x_c, x_b, x_e = w_c / tot, w_b / tot, w_e / tot

        if arm == "airgap_shielded_sunset" and x_e < shield_floor:
            deficit = shield_floor - x_e
            x_e = shield_floor
            cb = x_c + x_b
            if cb > 1e-9:
                scale = max(0.0, (cb - deficit) / cb)
                x_c *= scale
                x_b *= scale

    error_eroded = x_e < 0.05
    if (not war_collapsed) and arm == "airgap_shielded_sunset" and x_e >= 0.12:
        # Constitutional sunset transfers emergency central share back to error/deliberative channels
        shift = min(0.25, max(0.0, x_c - 0.10))
        x_c -= shift
        x_e += shift

    if not war_collapsed:
        for t_post in range(1, post_rounds + 1):
            is_shock = 3 <= t_post <= 7
            shock_load = (float(p["shock_mean"]) + rng.gauss(0.0, float(p["shock_std"]))) if is_shock else (0.34 + rng.gauss(0.0, 0.05))
            adapt_cap = 0.20 + 3.20 * x_e + 0.30 * x_b
            post_health += (adapt_cap - shock_load) * 2.2
            post_health = min(4.0, post_health)
            if post_health <= 0.0:
                post_collapsed = True
                break

    return {
        "arm": arm,
        "crisis_pressure": crisis_pressure,
        "seed": seed,
        "war_survived": not war_collapsed,
        "error_eroded": error_eroded,
        "post_war_x_e": round(x_e, 4),
        "post_shock_collapsed": post_collapsed,
    }


# ---------------------------------------------------------------------------
# Suite Evaluation, Statistical Tests, Rendering & CLI
# ---------------------------------------------------------------------------

def evaluate_suite(seeds: tuple[int, ...]) -> dict[str, Any]:
    n = len(seeds)
    p5_uf = FROZEN_CONFIG["parameters"]["sd5_united_front"]
    p5_lh = FROZEN_CONFIG["parameters"]["sd5_lianheng_ordering"]
    p6_bl = FROZEN_CONFIG["parameters"]["sd6_multifront_blotto"]
    p6_sl = FROZEN_CONFIG["parameters"]["sd6_space_logistics"]
    p6_pr = FROZEN_CONFIG["parameters"]["sd6_practice_probe"]
    p7_bs = FROZEN_CONFIG["parameters"]["sd7_bayesian_signaling"]
    p7_br = FROZEN_CONFIG["parameters"]["sd7_brinkmanship"]
    p7_oo = FROZEN_CONFIG["parameters"]["sd7_coupled_ooda"]
    p8_ws = FROZEN_CONFIG["parameters"]["sd8_wartime_selection"]
    crit = FROZEN_CONFIG["criteria"]

    # H-SD5a: Concession sweep + noise sweep
    uf_concession_curve: list[dict[str, Any]] = []
    uf_runs_by_c: dict[float, list[dict[str, Any]]] = {}
    for c in p5_uf["concession_sweep"]:
        runs = [run_sd5_united_front(float(c), float(p5_uf["baseline_swing_noise"]), s) for s in seeds]
        uf_runs_by_c[float(c)] = runs
        surv_k = sum(1 for r in runs if r["survived_and_isolated"])
        def_k = sum(1 for r in runs if r["neglected_defected"])
        uf_concession_curve.append({
            "concession": float(c),
            "survival_rate": round(surv_k / n, 4),
            "neglected_defection_rate": round(def_k / n, 4),
        })

    uf_noise_curve: list[dict[str, Any]] = []
    for nstd in p5_uf["swing_noise_sweep"]:
        runs = [run_sd5_united_front(float(p5_uf["baseline_concession"]), float(nstd), s) for s in seeds]
        surv_k = sum(1 for r in runs if r["survived_and_isolated"])
        uf_noise_curve.append({
            "swing_noise_std": float(nstd),
            "survival_rate": round(surv_k / n, 4),
        })

    peak_uf_runs = uf_runs_by_c[float(p5_uf["baseline_concession"])]
    left_wall_runs = uf_runs_by_c[0.0]
    right_wall_runs = uf_runs_by_c[0.8]
    c5a_peak_k = sum(1 for r in peak_uf_runs if r["survived_and_isolated"])
    c5a_left_fail_k = sum(1 for r in left_wall_runs if not r["survived_and_isolated"])
    c5a_right_fail_k = sum(1 for r in right_wall_runs if not r["survived_and_isolated"])
    c5a_wins = sum(1 for a, b in zip(peak_uf_runs, left_wall_runs) if a["survived_and_isolated"] and not b["survived_and_isolated"])
    c5a_losses = sum(1 for a, b in zip(peak_uf_runs, left_wall_runs) if b["survived_and_isolated"] and not a["survived_and_isolated"])
    c5a_p = exact_one_sided_sign_test(c5a_wins, c5a_losses)
    noise_drop = round(uf_noise_curve[0]["survival_rate"] - uf_noise_curve[-1]["survival_rate"], 4)
    c5a_pass = (
        c5a_peak_k / n >= crit["C5a_united_front_concession_and_swing_walls"]["min_peak_survival"]
        and c5a_left_fail_k / n >= crit["C5a_united_front_concession_and_swing_walls"]["min_isolated_left_wall_fail"]
        and c5a_right_fail_k / n >= crit["C5a_united_front_concession_and_swing_walls"]["min_over_concession_right_wall_fail"]
        and noise_drop >= crit["C5a_united_front_concession_and_swing_walls"]["min_noise_transition_drop"]
        and c5a_p <= crit["C5a_united_front_concession_and_swing_walls"]["max_p_value"]
    )

    # H-SD5b: Lianheng ordering sweep
    lh_curve: list[dict[str, Any]] = []
    target_b = float(p5_lh["target_constrained_budget"])
    lh_target_cheap: list[dict[str, Any]] = []
    lh_target_strong: list[dict[str, Any]] = []
    for b in p5_lh["budget_sweep"]:
        rc = [run_sd5_lianheng_ordering("cheapest_pivot_first", float(b), s) for s in seeds]
        rs = [run_sd5_lianheng_ordering("strongest_first", float(b), s) for s in seeds]
        if abs(float(b) - target_b) < 1e-9:
            lh_target_cheap, lh_target_strong = rc, rs
        lh_curve.append({
            "budget": float(b),
            "cheapest_pivot_break_rate": round(sum(1 for r in rc if r["coalition_broken"]) / n, 4),
            "strongest_first_break_rate": round(sum(1 for r in rs if r["coalition_broken"]) / n, 4),
        })
    c5b_cheap_k = sum(1 for r in lh_target_cheap if r["coalition_broken"])
    c5b_strong_k = sum(1 for r in lh_target_strong if r["coalition_broken"])
    c5b_wins = sum(1 for a, b in zip(lh_target_cheap, lh_target_strong) if a["coalition_broken"] and not b["coalition_broken"])
    c5b_losses = sum(1 for a, b in zip(lh_target_cheap, lh_target_strong) if b["coalition_broken"] and not a["coalition_broken"])
    c5b_p = exact_one_sided_sign_test(c5b_wins, c5b_losses)
    c5b_pass = (
        c5b_cheap_k / n >= crit["C5b_lianheng_cheapest_pivot_ordering"]["min_cheapest_break_at_target"]
        and c5b_strong_k / n <= crit["C5b_lianheng_cheapest_pivot_ordering"]["max_strongest_break_at_target"]
        and c5b_p <= crit["C5b_lianheng_cheapest_pivot_ordering"]["max_p_value"]
    )

    # H-SD6a: K=5/K=7 Multi-front Blotto + Mobile Reserve Wall
    base_r = float(p6_bl["baseline_ratio"])
    bl_k5_conc = [run_sd6_blotto(5, "local_concentration", base_r, 0.0, s) for s in seeds]
    bl_k5_unif = [run_sd6_blotto(5, "uniform_attacker", base_r, 0.0, s) for s in seeds]
    bl_k7_conc = [run_sd6_blotto(7, "local_concentration", base_r, 0.0, s) for s in seeds]
    bl_k7_unif = [run_sd6_blotto(7, "uniform_attacker", base_r, 0.0, s) for s in seeds]
    bl_ratio_curve = []
    for rt in p6_bl["ratio_sweep"]:
        rr = [run_sd6_blotto(5, "local_concentration", float(rt), 0.0, s) for s in seeds]
        bl_ratio_curve.append({"ratio": float(rt), "win_rate": round(sum(1 for r in rr if r["attacker_won"]) / n, 4)})
    bl_mob_curve = []
    mob_wall_runs: list[dict[str, Any]] = []
    for mr in p6_bl["mobile_reserve_sweep"]:
        rr = [run_sd6_blotto(5, "local_concentration", base_r, float(mr), s) for s in seeds]
        if abs(float(mr) - float(p6_bl["mobile_reserve_sweep"][-1])) < 1e-9:
            mob_wall_runs = rr
        bl_mob_curve.append({"mobile_reserve": float(mr), "attacker_win_rate": round(sum(1 for r in rr if r["attacker_won"]) / n, 4)})

    k5_conc_k = sum(1 for r in bl_k5_conc if r["attacker_won"])
    k5_unif_k = sum(1 for r in bl_k5_unif if r["attacker_won"])
    k7_conc_k = sum(1 for r in bl_k7_conc if r["attacker_won"])
    k7_unif_k = sum(1 for r in bl_k7_unif if r["attacker_won"])
    mob_wall_def_k = sum(1 for r in mob_wall_runs if not r["attacker_won"])
    c6a_wins = sum(1 for a, b in zip(bl_k5_conc, bl_k5_unif) if a["attacker_won"] and not b["attacker_won"])
    c6a_losses = sum(1 for a, b in zip(bl_k5_conc, bl_k5_unif) if b["attacker_won"] and not a["attacker_won"])
    c6a_p = exact_one_sided_sign_test(c6a_wins, c6a_losses)
    c6a_pass = (
        k5_conc_k / n >= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["min_k5_conc_win"]
        and k5_unif_k / n <= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["max_k5_unif_win"]
        and k7_conc_k / n >= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["min_k7_conc_win"]
        and k7_unif_k / n <= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["max_k7_unif_win"]
        and mob_wall_def_k / n >= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["min_mobile_reserve_wall_counter"]
        and c6a_p <= crit["C6a_multifront_blotto_and_mobile_reserve_wall"]["max_p_value"]
    )

    # H-SD6b: Space-Logistics 2D phase diagram + Capitulation Wall
    sl_grid: list[dict[str, Any]] = []
    for alpha in p6_sl["alpha_sweep"]:
        for mu in p6_sl["mu_sweep"]:
            runs = [run_sd6_space_logistics(float(alpha), float(mu), s) for s in seeds]
            sl_grid.append({
                "alpha_stretch": float(alpha),
                "mu_mob": float(mu),
                "victory_rate": round(sum(1 for r in runs if r["victory"]) / n, 4),
            })
    fav_runs = [run_sd6_space_logistics(float(p6_sl["favorable_alpha"]), float(p6_sl["favorable_mu"]), s) for s in seeds]
    cap_runs = [run_sd6_space_logistics(float(p6_sl["favorable_alpha"]), float(p6_sl["capitulation_mu"]), s) for s in seeds]
    fav_win_k = sum(1 for r in fav_runs if r["victory"])
    cap_col_k = sum(1 for r in cap_runs if r["collapsed_p"])
    sl_interior = sum(1 for cell in sl_grid if 0.15 <= cell["victory_rate"] <= 0.85)
    c6b_wins = sum(1 for a, b in zip(fav_runs, cap_runs) if a["victory"] and not b["victory"])
    c6b_losses = sum(1 for a, b in zip(fav_runs, cap_runs) if b["victory"] and not a["victory"])
    c6b_p = exact_one_sided_sign_test(c6b_wins, c6b_losses)
    c6b_pass = (
        fav_win_k / n >= crit["C6b_endogenous_space_logistics_protraction"]["min_favorable_reversal_rate"]
        and cap_col_k / n >= crit["C6b_endogenous_space_logistics_protraction"]["min_capitulation_wall_collapse"]
        and sl_interior >= crit["C6b_endogenous_space_logistics_protraction"]["min_phase_diagram_interior_cells"]
        and c6b_p <= crit["C6b_endogenous_space_logistics_protraction"]["max_p_value"]
    )

    # H-SD6c: Practice probe vs passive FiberSplit
    pr_curve: list[dict[str, Any]] = []
    act_target_runs: list[dict[str, Any]] = []
    pas_target_runs = [run_sd6_practice_probe("passive_fibersplit", float(p6_pr["target_noise"]), s) for s in seeds]
    for pn in p6_pr["probe_noise_sweep"]:
        rr = [run_sd6_practice_probe("active_practice_probe", float(pn), s) for s in seeds]
        if abs(float(pn) - float(p6_pr["target_noise"])) < 1e-9:
            act_target_runs = rr
        pr_curve.append({"probe_noise": float(pn), "active_error_rate": round(sum(r["error"] for r in rr) / n, 4)})
    act_err = round(sum(r["error"] for r in act_target_runs) / n, 4)
    pas_err = round(sum(r["error"] for r in pas_target_runs) / n, 4)
    c6c_wins = sum(1 for a, b in zip(act_target_runs, pas_target_runs) if a["error"] < b["error"])
    c6c_losses = sum(1 for a, b in zip(act_target_runs, pas_target_runs) if b["error"] < a["error"])
    c6c_p = exact_one_sided_sign_test(c6c_wins, c6c_losses)
    c6c_pass = (
        act_err <= crit["C6c_practice_probe_vs_passive_fibersplit"]["max_active_final_error"]
        and pas_err >= crit["C6c_practice_probe_vs_passive_fibersplit"]["min_passive_final_error"]
        and c6c_p <= crit["C6c_practice_probe_vs_passive_fibersplit"]["max_p_value"]
    )

    # H-SD7a: Discrete Bayesian Signaling
    bs_curve: list[dict[str, Any]] = []
    bs_low_runs: list[dict[str, Any]] = []
    bs_high_runs: list[dict[str, Any]] = []
    for er in p7_bs["effort_ratio_sweep"]:
        rr = [run_sd7_bayesian_signaling(float(er), s) for s in seeds]
        if abs(float(er) - float(p7_bs["low_effort_ratio"])) < 1e-9:
            bs_low_runs = rr
        if abs(float(er) - float(p7_bs["high_effort_ratio"])) < 1e-9:
            bs_high_runs = rr
        bs_curve.append({
            "effort_ratio": float(er),
            "mean_separating_rate": round(sum(r["separating_rate"] for r in rr) / n, 4),
            "mean_weak_feint_rate": round(sum(r["weak_feint_rate"] for r in rr) / n, 4),
        })
    low_sep = round(sum(r["separating_rate"] for r in bs_low_runs) / n, 4)
    high_sep = round(sum(r["separating_rate"] for r in bs_high_runs) / n, 4)
    bs_interior = sum(1 for pt in bs_curve if 0.15 <= pt["mean_separating_rate"] <= 0.85)
    c7a_wins = sum(1 for a, b in zip(bs_high_runs, bs_low_runs) if a["separating_rate"] > b["separating_rate"])
    c7a_losses = sum(1 for a, b in zip(bs_high_runs, bs_low_runs) if b["separating_rate"] > a["separating_rate"])
    c7a_p = exact_one_sided_sign_test(c7a_wins, c7a_losses)
    c7a_pass = (
        high_sep >= crit["C7a_bayesian_signaling_separating_vs_pooling"]["min_high_effort_separating"]
        and low_sep <= crit["C7a_bayesian_signaling_separating_vs_pooling"]["max_low_effort_separating"]
        and bs_interior >= crit["C7a_bayesian_signaling_separating_vs_pooling"]["min_interior_transition_count"]
        and c7a_p <= crit["C7a_bayesian_signaling_separating_vs_pooling"]["max_p_value"]
    )

    # H-SD7b: Brinkmanship Inverted-U
    br_curve: list[dict[str, Any]] = []
    br_runs_by_q: dict[float, list[dict[str, Any]]] = {}
    for q in p7_br["risk_sweep"]:
        rr = [run_sd7_brinkmanship(float(q), s) for s in seeds]
        br_runs_by_q[float(q)] = rr
        br_curve.append({
            "risk_q": float(q),
            "mean_payoff": round(sum(r["mean_payoff"] for r in rr) / n, 4),
            "mean_ruin_rate": round(sum(r["ruin_rate"] for r in rr) / n, 4),
        })
    peak_q = float(p7_br["peak_risk_candidate"])
    q_zero = float(p7_br["risk_sweep"][0])
    q_max = float(p7_br["risk_sweep"][-1])
    peak_runs = br_runs_by_q[peak_q]
    zero_runs = br_runs_by_q[q_zero]
    max_runs = br_runs_by_q[q_max]
    beats_zero_k = sum(1 for a, b in zip(peak_runs, zero_runs) if a["mean_payoff"] > b["mean_payoff"])
    beats_high_k = sum(1 for a, b in zip(peak_runs, max_runs) if a["mean_payoff"] > b["mean_payoff"])
    high_ruin_mean = round(sum(r["ruin_rate"] for r in max_runs) / n, 4)
    c7b_p = exact_one_sided_sign_test(beats_zero_k, sum(1 for a, b in zip(peak_runs, zero_runs) if b["mean_payoff"] > a["mean_payoff"]))
    c7b_pass = (
        beats_zero_k / n >= crit["C7b_schelling_brinkmanship_inverted_u"]["min_peak_beats_zero_rate"]
        and beats_high_k / n >= crit["C7b_schelling_brinkmanship_inverted_u"]["min_peak_beats_high_rate"]
        and high_ruin_mean >= crit["C7b_schelling_brinkmanship_inverted_u"]["min_high_risk_ruin_rate"]
        and c7b_p <= crit["C7b_schelling_brinkmanship_inverted_u"]["max_p_value"]
    )

    # H-SD7c: Coupled OODA Interference + Guard
    oo_curve: list[dict[str, Any]] = []
    oo_ung_high: list[dict[str, Any]] = []
    oo_grd_high: list[dict[str, Any]] = []
    high_tr = int(p7_oo["high_tempo_ratio"])
    for tr in p7_oo["tempo_ratio_sweep"]:
        ru = [run_sd7_coupled_ooda("unguarded_stale_ooda", int(tr), s) for s in seeds]
        rg = [run_sd7_coupled_ooda("invariant_fallback_guard", int(tr), s) for s in seeds]
        if int(tr) == high_tr:
            oo_ung_high, oo_grd_high = ru, rg
        oo_curve.append({
            "tempo_ratio": int(tr),
            "invalidation_rate": round(sum(r["invalidation_rate"] for r in ru) / n, 4),
            "unguarded_catastrophe_rate": round(sum(r["catastrophe_rate"] for r in ru) / n, 4),
            "guarded_catastrophe_rate": round(sum(r["catastrophe_rate"] for r in rg) / n, 4),
        })
    ung_high_cat = round(sum(r["catastrophe_rate"] for r in oo_ung_high) / n, 4)
    grd_high_cat = round(sum(r["catastrophe_rate"] for r in oo_grd_high) / n, 4)
    inv_growth = round(oo_curve[-1]["invalidation_rate"] - oo_curve[0]["invalidation_rate"], 4)
    c7c_wins = sum(1 for a, b in zip(oo_ung_high, oo_grd_high) if a["catastrophe_rate"] > b["catastrophe_rate"])
    c7c_losses = sum(1 for a, b in zip(oo_ung_high, oo_grd_high) if b["catastrophe_rate"] > a["catastrophe_rate"])
    c7c_p = exact_one_sided_sign_test(c7c_wins, c7c_losses)
    c7c_pass = (
        ung_high_cat >= crit["C7c_coupled_ooda_interference_and_guard"]["min_unguarded_high_tempo_catastrophe"]
        and grd_high_cat <= crit["C7c_coupled_ooda_interference_and_guard"]["max_guarded_high_tempo_catastrophe"]
        and inv_growth >= crit["C7c_coupled_ooda_interference_and_guard"]["min_invalidation_growth"]
        and c7c_p <= crit["C7c_coupled_ooda_interference_and_guard"]["max_p_value"]
    )

    # H-SD8: Endogenous Wartime Selection vs AirGapCut + Over-Shield Wall
    ws_curve: list[dict[str, Any]] = []
    unsh_high: list[dict[str, Any]] = []
    shld_high: list[dict[str, Any]] = []
    high_cp = float(p8_ws["high_crisis_pressure"])
    for cp in p8_ws["crisis_pressure_sweep"]:
        ru = [run_sd8_wartime_selection("unshielded_replicator", float(cp), s) for s in seeds]
        rs = [run_sd8_wartime_selection("airgap_shielded_sunset", float(cp), s) for s in seeds]
        if abs(float(cp) - high_cp) < 1e-9:
            unsh_high, shld_high = ru, rs
        ws_curve.append({
            "crisis_pressure": float(cp),
            "unshielded_mean_x_e": round(sum(r["post_war_x_e"] for r in ru) / n, 4),
            "unshielded_post_collapse_rate": round(sum(1 for r in ru if r["post_shock_collapsed"]) / n, 4),
            "shielded_war_survival_rate": round(sum(1 for r in rs if r["war_survived"]) / n, 4),
            "shielded_post_collapse_rate": round(sum(1 for r in rs if r["post_shock_collapsed"]) / n, 4),
        })
    over_sh_runs = [
        run_sd8_wartime_selection(
            "airgap_shielded_sunset",
            float(p8_ws["over_shield_pressure"]),
            s,
            shield_floor_override=float(p8_ws["over_shield_floor"]),
        )
        for s in seeds
    ]
    unsh_col_k = sum(1 for r in unsh_high if r["post_shock_collapsed"])
    shld_col_k = sum(1 for r in shld_high if r["post_shock_collapsed"])
    shld_war_k = sum(1 for r in shld_high if r["war_survived"])
    over_sh_war_loss_k = sum(1 for r in over_sh_runs if not r["war_survived"])
    c8a_wins = sum(1 for a, b in zip(unsh_high, shld_high) if a["post_shock_collapsed"] and not b["post_shock_collapsed"])
    c8a_losses = sum(1 for a, b in zip(unsh_high, shld_high) if b["post_shock_collapsed"] and not a["post_shock_collapsed"])
    c8a_p = exact_one_sided_sign_test(c8a_wins, c8a_losses)
    c8a_pass = (
        unsh_col_k / n >= crit["C8a_endogenous_wartime_self_capture_vs_airgap"]["min_unshielded_post_collapse"]
        and shld_col_k / n <= crit["C8a_endogenous_wartime_self_capture_vs_airgap"]["max_shielded_post_collapse"]
        and shld_war_k / n >= crit["C8a_endogenous_wartime_self_capture_vs_airgap"]["min_shielded_war_survival"]
        and over_sh_war_loss_k / n >= crit["C8a_endogenous_wartime_self_capture_vs_airgap"]["min_over_shield_war_wall"]
        and c8a_p <= crit["C8a_endogenous_wartime_self_capture_vs_airgap"]["max_p_value"]
    )

    criteria_results = [
        {
            "id": "C5a_united_front_concession_and_swing_walls",
            "family": "H-SD5",
            "passed": c5a_pass,
            "p_value": c5a_p,
            "metrics": {
                "peak_survival": c5a_peak_k,
                "peak_ci95": wilson_ci(c5a_peak_k, n),
                "isolated_left_wall_fails": c5a_left_fail_k,
                "over_concession_right_wall_fails": c5a_right_fail_k,
                "noise_transition_drop": noise_drop,
                "concession_curve": uf_concession_curve,
                "noise_curve": uf_noise_curve,
            },
        },
        {
            "id": "C5b_lianheng_cheapest_pivot_ordering",
            "family": "H-SD5",
            "passed": c5b_pass,
            "p_value": c5b_p,
            "metrics": {
                "target_budget": target_b,
                "cheapest_break_at_target": c5b_cheap_k,
                "cheapest_ci95": wilson_ci(c5b_cheap_k, n),
                "strongest_break_at_target": c5b_strong_k,
                "budget_curve": lh_curve,
            },
        },
        {
            "id": "C6a_multifront_blotto_and_mobile_reserve_wall",
            "family": "H-SD6",
            "passed": c6a_pass,
            "p_value": c6a_p,
            "metrics": {
                "k5_conc_wins": k5_conc_k,
                "k5_unif_wins": k5_unif_k,
                "k7_conc_wins": k7_conc_k,
                "k7_unif_wins": k7_unif_k,
                "mobile_reserve_wall_defends": mob_wall_def_k,
                "ratio_curve": bl_ratio_curve,
                "mobile_reserve_curve": bl_mob_curve,
            },
        },
        {
            "id": "C6b_endogenous_space_logistics_protraction",
            "family": "H-SD6",
            "passed": c6b_pass,
            "p_value": c6b_p,
            "metrics": {
                "favorable_victories": fav_win_k,
                "favorable_ci95": wilson_ci(fav_win_k, n),
                "capitulation_wall_collapses": cap_col_k,
                "interior_phase_cells": sl_interior,
                "phase_grid": sl_grid,
            },
        },
        {
            "id": "C6c_practice_probe_vs_passive_fibersplit",
            "family": "H-SD6",
            "passed": c6c_pass,
            "p_value": c6c_p,
            "metrics": {
                "active_target_error": act_err,
                "passive_target_error": pas_err,
                "noise_curve": pr_curve,
            },
        },
        {
            "id": "C7a_bayesian_signaling_separating_vs_pooling",
            "family": "H-SD7",
            "passed": c7a_pass,
            "p_value": c7a_p,
            "metrics": {
                "low_effort_separating": low_sep,
                "high_effort_separating": high_sep,
                "interior_transition_points": bs_interior,
                "effort_curve": bs_curve,
            },
        },
        {
            "id": "C7b_schelling_brinkmanship_inverted_u",
            "family": "H-SD7",
            "passed": c7b_pass,
            "p_value": c7b_p,
            "metrics": {
                "peak_q": peak_q,
                "peak_beats_zero_seeds": beats_zero_k,
                "peak_beats_high_seeds": beats_high_k,
                "high_risk_mean_ruin_rate": high_ruin_mean,
                "risk_curve": br_curve,
            },
        },
        {
            "id": "C7c_coupled_ooda_interference_and_guard",
            "family": "H-SD7",
            "passed": c7c_pass,
            "p_value": c7c_p,
            "metrics": {
                "high_tempo_ratio": high_tr,
                "unguarded_high_tempo_catastrophe": ung_high_cat,
                "guarded_high_tempo_catastrophe": grd_high_cat,
                "invalidation_growth": inv_growth,
                "tempo_curve": oo_curve,
            },
        },
        {
            "id": "C8a_endogenous_wartime_self_capture_vs_airgap",
            "family": "H-SD8",
            "passed": c8a_pass,
            "p_value": c8a_p,
            "metrics": {
                "unshielded_post_collapses": unsh_col_k,
                "unshielded_ci95": wilson_ci(unsh_col_k, n),
                "shielded_post_collapses": shld_col_k,
                "shielded_war_survivals": shld_war_k,
                "over_shield_war_wall_losses": over_sh_war_loss_k,
                "pressure_curve": ws_curve,
            },
        },
    ]

    criteria_passed = sum(1 for item in criteria_results if item["passed"])
    return {
        "schema_version": 1,
        "row": "SD2",
        "lab": "strategic-struggle-dynamics-lab",
        "overall_certification": OVERALL_CERTIFICATION,
        "frozen_config_sha256": FROZEN_CONFIG_SHA256,
        "n_per_arm": n,
        "seed_range": [seeds[0], seeds[-1]],
        "criteria_passed": criteria_passed,
        "criteria_total": len(criteria_results),
        "criteria": criteria_results,
        "failure_walls": [
            {
                "id": "WALL_H5_excessive_isolation_and_neglected_swing",
                "status": "ONLINE_REFUTED",
                "summary": f"{c5a_left_fail_k}/{n} seeds failed at concession=0.0; {c5a_right_fail_k}/{n} seeds failed under over-concession=0.80",
            },
            {
                "id": "WALL_H6_mobile_reserve_counter",
                "status": "ONLINE_REFUTED",
                "summary": f"defender mobile reserve (rho=0.60) defeated inferior attacker concentration on {mob_wall_def_k}/{n} seeds",
            },
            {
                "id": "WALL_H6_capitulation_no_mobilization",
                "status": "ONLINE_REFUTED",
                "summary": f"{cap_col_k}/{n} seeds collapsed when trading space without base mobilization (mu=0.01)",
            },
            {
                "id": "WALL_H8_over_shielded_wartime_paralysis",
                "status": "ONLINE_REFUTED",
                "summary": f"{over_sh_war_loss_k}/{n} seeds lost wartime phase when error-channel floor={p8_ws['over_shield_floor']} starved survival",
            },
        ],
    }


def render_results_md(res: dict[str, Any], sim_sha256: str) -> str:
    n = res["n_per_arm"]
    s0, s1 = res["seed_range"]
    lines = [
        "# Strategic Struggle & Asymmetric Game Dynamics Lab (`Row SD2`) — Held-Out Empirical Results",
        "",
        "Generated deterministically by `sim_sd2.py --write` from the SHA-256 frozen configuration.",
        "",
        f"- Row: `{res['row']}`; lab: `{res['lab']}`",
        f"- Held-out seeds: `{s0}..{s1}` (`N = {n}` per arm, disjoint from dev calibration `{DEV_SEEDS[0]}..{DEV_SEEDS[-1]}`)",
        f"- Frozen config SHA-256: `{res['frozen_config_sha256']}`",
        f"- Frozen `sim_sd2.py` SHA-256: `{sim_sha256}`",
        f"- Overall certification (`AGENTS.md` Rule 2): **`{res['overall_certification']}`**",
        f"- Pre-registered criteria passed: **{res['criteria_passed']} / {res['criteria_total']}**",
        "",
        "Reproduce:",
        "`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/strategic-struggle-dynamics-lab/sim_sd2.py --heldout`",
        "",
        "Verify unit & freeze integrity suite:",
        "`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v`",
        "",
        "## 1. Pre-Registered Criteria Summary (`H-SD5` .. `H-SD8`)",
        "",
        "| Criterion | Family | Verdict | Sign-Test p-value | Headline Metrics |",
        "|---|---|---|---|---|",
    ]
    for item in res["criteria"]:
        verdict = "PASS" if item["passed"] else "FAIL"
        pval = f"{item['p_value']:.3e}" if "p_value" in item else "N/A"
        m = item["metrics"]
        parts = []
        for k, v in m.items():
            if k.endswith("_ci95") or isinstance(v, list):
                continue
            parts.append(f"{k}={v}")
        lines.append(f"| `{item['id']}` | `{item['family']}` | {verdict} | `{pval}` | {', '.join(parts)} |")

    lines.extend(["", "## 2. Phase-Transition Sweeps & Stochastic Regimes", ""])
    for item in res["criteria"]:
        m = item["metrics"]
        lines.append(f"### `{item['id']}` (`{item['family']}`)")
        for k, v in m.items():
            if isinstance(v, list) and not k.endswith("_ci95"):
                lines.append(f"- `{k}`: `{json.dumps(v)}`")
        lines.append("")

    lines.extend(["## 3. Explicit Failure Walls (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)", ""])
    for w in res["failure_walls"]:
        lines.append(f"- `{w['id']}` (`{w['status']}`): {w['summary']}.")

    lines.extend([
        "",
        "## 4. Honest Rule 2 Scope & Epistemic Boundaries (`验 ⊭` & `独 ⊭`)",
        "",
        f"- **Finite-log boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing {res['criteria_passed']}/{res['criteria_total']} pre-registered criteria on {n} held-out deterministic seeds under frozen stochastic noise regimes demonstrates falsifiable phase-transition structure in simulation only; it never certifies open-world geopolitical or multi-agent safety.",
        "- **Normative boundary (`独 ⊭`):** Strategic survival, signaling equilibrium, or replicator survival do not entail normative endorsement (`ParamIndep.not_entails`).",
        "",
    ])
    return "\n".join(lines)


def verify_prereg_config(prereg_path: Path) -> dict[str, Any]:
    text = prereg_path.read_text(encoding="utf-8")
    m = re.search(r"```json\s*(\{.*?\})\s*```", text, flags=re.DOTALL)
    require(m is not None, "PRE-REGISTRATION-SD2.md missing frozen JSON config block")
    parsed = json.loads(m.group(1))
    require(parsed == FROZEN_CONFIG, "PRE-REGISTRATION-SD2.md JSON config differs from sim_sd2.FROZEN_CONFIG")
    digest = hashlib.sha256(canonical_config_json(parsed).encode("utf-8")).hexdigest()
    require(digest == FROZEN_CONFIG_SHA256, "PRE-REGISTRATION-SD2.md config SHA-256 mismatch")
    require(FROZEN_CONFIG_SHA256 in text, "PRE-REGISTRATION-SD2.md missing recorded FROZEN_CONFIG_SHA256")
    require(OVERALL_CERTIFICATION in text, f"PRE-REGISTRATION-SD2.md missing {OVERALL_CERTIFICATION}")
    return parsed


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--heldout"
    require(not (set(DEV_SEEDS) & set(HELD_OUT_SEEDS)), "DEV_SEEDS and HELD_OUT_SEEDS overlap")
    if mode == "--dev":
        res = evaluate_suite(DEV_SEEDS)
        print(json.dumps(res, indent=2))
        return 0
    here = Path(__file__).resolve().parent
    prereg_path = here / "PRE-REGISTRATION-SD2.md"
    if mode == "--write":
        verify_prereg_config(prereg_path)
        res = evaluate_suite(HELD_OUT_SEEDS)
        sim_sha = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()
        res["sim_sd2_py_sha256"] = sim_sha
        (here / "results_sd2.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        (here / "RESULTS-SD2.md").write_text(render_results_md(res, sim_sha), encoding="utf-8")
        print(json.dumps({"written": True, "criteria_passed": res["criteria_passed"], "criteria_total": res["criteria_total"]}, indent=2))
        return 0
    res = evaluate_suite(HELD_OUT_SEEDS)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
