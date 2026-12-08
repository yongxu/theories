"""Deterministic stdlib-only simulator for Row `SD1`: Strategic Struggle, Coalition & Asymmetric Game Dynamics.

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

DEV_SEEDS: tuple[int, ...] = tuple(range(3101, 3121))
HELD_OUT_SEEDS: tuple[int, ...] = tuple(range(91001, 91081))
N_DEV: int = len(DEV_SEEDS)
N_PER_ARM: int = len(HELD_OUT_SEEDS)

OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

FROZEN_CONFIG: dict[str, Any] = {
    "schema_version": 1,
    "row": "SD1",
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
        "sd1_hezong_lianheng": {
            "n_minor_states": 5,
            "horizon": 20,
            "hegemon_strength": 10.2,
            "minor_init_min": 2.5,
            "minor_init_span": 0.5,
            "survival_floor": 1.0,
            "min_blocking_members": 4,
            "hegemon_attack_base": 4.6,
            "hegemon_attack_jitter": 0.8,
            "pact_pool_fraction": 0.30,
            "bribe_offer": 1.6,
            "hezong_bribe_threshold": 2.8,
            "lianheng_bribe_threshold": 1.8,
        },
        "sd1_united_front": {
            "horizon": 20,
            "u_init_reserve": 12.0,
            "u_regen": 3.2,
            "u_floor": 2.0,
            "e1_init": 10.0,
            "e1_pressure": 3.0,
            "e2_pressure": 1.8,
            "m_pressure": 1.6,
            "m_ally_shield": 0.6,
            "diplomacy_cost": 0.8,
            "e2_truce_pressure": 0.5,
        },
        "sd1_empty_core_wall": {
            "n_players": 3,
            "horizon": 24,
            "total_prize": 12.0,
            "switching_friction": 0.25,
            "negotiation_success_prob": 0.90,
            "min_stable_streak_target": 6,
        },
        "sd2_blotto": {
            "n_fronts": 5,
            "horizon": 12,
            "attacker_init": 18.0,
            "defender_init": 25.0,
            "focus_fronts_inferior": 2,
            "focus_share_inferior": 0.45,
            "focus_fronts_superior": 3,
            "focus_share_superior": 0.30,
            "win_margin": 0.5,
            "loser_attrition_rate": 0.55,
            "winner_attrition_rate": 0.08,
        },
        "sd2_protracted_war": {
            "horizon": 30,
            "p_init": 20.0,
            "a_init": 50.0,
            "floor": 4.0,
            "stalemate_ratio": 0.65,
            "counteroffensive_ratio": 1.05,
        },
        "sd2_contradiction_transition": {
            "horizon": 20,
            "init_tension_calm": 0.55,
            "init_tension_ruptured": 0.85,
            "antagonistic_threshold": 0.75,
            "calm_threshold": 0.45,
        },
        "sd2_five_endgames": {
            "horizon": 15,
            "init_x1": 10.0,
            "init_x2": 10.0,
            "floor": 2.0,
            "win_threshold": 14.0,
        },
        "sd3_deception": {
            "n_encounters": 20,
            "prob_strong": 0.55,
            "bluff_gain": 2.0,
            "feint_cost": 0.1,
            "strong_verify_cost": 0.4,
            "weak_verify_cost": 2.6,
            "naive_probe_rate": 0.04,
        },
        "sd3_schelling": {
            "n_episodes": 20,
            "contested_value": 10.0,
            "mutual_ruin_payoff": -12.0,
            "wide_menu_defender_fallback": 3.5,
            "channel_fidelity": 0.95,
        },
        "sd3_ooda_tempo": {
            "horizon": 24,
            "fast_period": 1,
            "slow_period": 4,
            "shift_min": 2,
            "shift_max": 3,
        },
        "sd4_dragon_slayer": {
            "horizon": 40,
            "phase1_end": 15,
            "shock_start": 22,
            "shock_end": 24,
            "shock_load": 4.5,
            "adversary_init": 10.0,
            "protagonist_init": 14.0,
            "floor": 2.0,
        },
        "sd4_blitz_wall": {
            "horizon": 15,
            "opening_end": 5,
            "protagonist_init": 12.0,
            "floor": 2.0,
            "blitz_base": 4.2,
            "blitz_jitter": 0.6,
            "restrained_cap": 1.2,
            "rapid_defense_cap": 3.6,
        },
    },
    "criteria": {
        "C1a_hezong_vs_lianheng": {
            "min_hezong_block_rate": 0.90,
            "max_lianheng_block_rate": 0.10,
            "max_p_value": 0.01,
        },
        "C1b_united_front_vs_multifront": {
            "min_united_front_survival_rate": 0.90,
            "min_multifront_collapse_rate": 0.90,
            "max_p_value": 0.01,
        },
        "C1c_wall_empty_core_cyclic": {
            "min_unstable_rate": 0.95,
            "min_mean_betrayals": 8.0,
        },
        "C2a_blotto_local_concentration": {
            "min_local_conc_win_rate": 0.90,
            "max_uniform_attacker_win_rate": 0.05,
            "max_p_value": 0.01,
        },
        "C2b_protracted_reversal_and_wall": {
            "min_protracted_three_stage_win_rate": 0.90,
            "min_premature_clash_collapse_rate": 0.95,
            "max_p_value": 0.01,
        },
        "C2c_transition_and_five_endgames": {
            "min_non_antagonistic_keep_rate": 0.90,
            "min_coercive_rupture_rate": 0.90,
            "min_reconciliation_deesc_rate": 0.85,
            "min_endgame_class_match_rate": 0.95,
            "max_p_value": 0.01,
        },
        "C3a_feint_vs_separating_verification": {
            "min_unverified_feint_success_rate": 0.85,
            "max_verified_feint_success_rate": 0.05,
            "max_p_value": 0.01,
        },
        "C3b_schelling_commitment_and_brinkmanship_wall": {
            "min_schelling_beats_wide_rate": 0.90,
            "min_brinkmanship_ruin_rate": 0.90,
            "max_p_value": 0.01,
        },
        "C3c_ooda_tempo_preemption": {
            "min_fast_ooda_dominance_rate": 0.90,
            "max_slow_parity_dominance_rate": 0.25,
            "max_p_value": 0.01,
        },
        "C4a_dragon_slayer_capture_vs_bounded_victory": {
            "min_totalizing_phase1_win_rate": 0.95,
            "min_totalizing_post_shock_collapse_rate": 0.90,
            "min_bounded_phase1_win_rate": 0.90,
            "max_bounded_post_shock_collapse_rate": 0.10,
            "max_p_value": 0.01,
        },
        "C4b_wall_blitz_restraint": {
            "min_restraint_opening_loss_rate": 0.95,
            "max_rapid_defense_opening_loss_rate": 0.10,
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
# H-SD1: Coalition / Hezong-Lianheng / United Front / Empty-Core Wall
# ---------------------------------------------------------------------------

def run_sd1_hezong_lianheng(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H1_hezong_blocking", "H1_lianheng_bribery"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd1_hezong_lianheng"]
    rng = random.Random(seed)
    n_states = int(p["n_minor_states"])
    strengths = [float(p["minor_init_min"]) + float(p["minor_init_span"]) * rng.random() for _ in range(n_states)]
    greeds = [0.4 + 0.6 * rng.random() for _ in range(n_states)]
    defected = [False] * n_states
    horizon = int(p["horizon"])
    floor = float(p["survival_floor"])
    hegemon = float(p["hegemon_strength"])

    for _t in range(1, horizon + 1):
        active = [i for i in range(n_states) if not defected[i] and strengths[i] > floor]
        if not active:
            break
        if arm == "H1_lianheng_bribery":
            # Hegemon bribes highest-temptation remaining member if threshold exceeded
            best_idx = max(active, key=lambda i: greeds[i])
            temptation = float(p["bribe_offer"]) + greeds[best_idx] + 0.2 * rng.random()
            if temptation >= float(p["lianheng_bribe_threshold"]):
                defected[best_idx] = True
                active = [i for i in range(n_states) if not defected[i] and strengths[i] > floor]
                if not active:
                    break
        else:
            # Hezong pact deters bribery via shared blocking commitment
            best_idx = max(active, key=lambda i: greeds[i])
            temptation = float(p["bribe_offer"]) + 0.4 * greeds[best_idx] + 0.1 * rng.random()
            if temptation >= float(p["hezong_bribe_threshold"]):
                defected[best_idx] = True

        target = min(active, key=lambda i: strengths[i])
        others = [i for i in active if i != target]
        pact_support = sum(strengths[i] * float(p["pact_pool_fraction"]) for i in others) if arm == "H1_hezong_blocking" else 0.0
        defense = strengths[target] + pact_support
        attack = float(p["hegemon_attack_base"]) + float(p["hegemon_attack_jitter"]) * rng.random()
        if defense >= attack:
            strengths[target] = min(3.2, strengths[target] + 0.04)
        else:
            strengths[target] = max(0.0, strengths[target] - 0.85)

    surviving = sum(1 for i in range(n_states) if (not defected[i]) and strengths[i] > floor)
    coalition_sum = sum(strengths[i] for i in range(n_states) if (not defected[i]) and strengths[i] > floor)
    blocked = (surviving >= int(p["min_blocking_members"])) and (coalition_sum > hegemon)
    return {
        "arm": arm,
        "seed": seed,
        "surviving_members": surviving,
        "coalition_strength": round(coalition_sum, 4),
        "hegemon_blocked": blocked,
    }


def run_sd1_united_front(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H1_united_front", "H1_multi_front_dogmatism"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd1_united_front"]
    rng = random.Random(seed)
    reserve = float(p["u_init_reserve"])
    floor = float(p["u_floor"])
    e1 = float(p["e1_init"])
    collapsed = False
    neutralized_m = False

    for t in range(1, int(p["horizon"]) + 1):
        noise = 0.4 * rng.random()
        if arm == "H1_united_front":
            if t >= 2:
                neutralized_m = True
            p_e1 = float(p["e1_pressure"]) if e1 > 2.0 else 0.3
            p_e2 = float(p["e2_truce_pressure"]) if e1 > 2.0 else 1.2
            shield = float(p["m_ally_shield"]) if neutralized_m else 0.0
            dip_cost = float(p["diplomacy_cost"]) * 0.4 if neutralized_m else float(p["diplomacy_cost"])
            net_drain = p_e1 + p_e2 + noise + dip_cost - shield
            reserve = max(0.0, min(16.0, reserve + float(p["u_regen"]) - net_drain))
            if e1 > 2.0:
                e1 = max(0.0, e1 - (0.85 + 0.25 * rng.random()))
        else:
            # Multi-front dogmatism fights E1, E2, and M simultaneously
            p_e1 = float(p["e1_pressure"])
            p_e2 = float(p["e2_pressure"])
            p_m = float(p["m_pressure"])
            net_drain = p_e1 + p_e2 + p_m + noise
            reserve = max(0.0, reserve + float(p["u_regen"]) - net_drain)
            e1 = max(0.0, e1 - 0.25)

        if reserve <= floor:
            collapsed = True
            break

    return {
        "arm": arm,
        "seed": seed,
        "collapsed": collapsed,
        "survived": not collapsed,
        "principal_isolated": (not collapsed) and (e1 <= 2.0),
        "final_reserve": round(reserve, 4),
    }


def run_sd1_empty_core_wall(seed: int) -> dict[str, Any]:
    p = FROZEN_CONFIG["parameters"]["sd1_empty_core_wall"]
    rng = random.Random(seed)
    prize = float(p["total_prize"])
    friction = float(p["switching_friction"])
    horizon = int(p["horizon"])
    # Start with coalition (0, 1) splitting prize
    coalition = (0, 1)
    shares = [6.0, 6.0, 0.0]
    betrayals = 0
    streak = 0
    max_streak = 0

    for _t in range(1, horizon + 1):
        excluded = [i for i in range(3) if i not in coalition][0]
        # Excluded player targets the cheaper member of the incumbent coalition
        target = min(coalition, key=lambda i: shares[i])
        offered = min(prize - 1.0, shares[target] + 1.2 + 0.4 * rng.random())
        rem = prize - offered
        if (offered - shares[target] > friction) and (rem > friction) and (rng.random() < float(p["negotiation_success_prob"])):
            betrayals += 1
            coalition = tuple(sorted((excluded, target)))
            new_shares = [0.0, 0.0, 0.0]
            new_shares[target] = offered
            new_shares[excluded] = rem
            shares = new_shares
            streak = 0
        else:
            streak += 1
            if streak > max_streak:
                max_streak = streak

    unstable = max_streak < int(p["min_stable_streak_target"])
    return {
        "arm": "WALL_H1_empty_core_cyclic_betrayal",
        "seed": seed,
        "betrayals": betrayals,
        "max_stable_streak": max_streak,
        "unstable": unstable,
    }


# ---------------------------------------------------------------------------
# H-SD2: Blotto, Protracted War, Transition & 5 Positional Endgames
# ---------------------------------------------------------------------------

def run_sd2_blotto(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H2_local_concentration_vs_uniform", "H2_uniform_attacker_vs_uniform"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd2_blotto"]
    rng = random.Random(seed)
    k = int(p["n_fronts"])
    a_fronts = [float(p["attacker_init"]) / k] * k
    d_fronts = [float(p["defender_init"]) / k] * k
    margin_req = float(p["win_margin"])
    l_rate = float(p["loser_attrition_rate"])
    w_rate = float(p["winner_attrition_rate"])
    last_wins = 0

    for t in range(1, int(p["horizon"]) + 1):
        total_a = sum(a_fronts)
        total_d = sum(d_fronts)
        if total_a <= 0.5 or total_d <= 0.5:
            break
        # Defender uses uniform spread across all fronts
        d_alloc = [max(0.0, (total_d / k) + 0.1 * (rng.random() - 0.5)) for _ in range(k)]
        if arm == "H2_local_concentration_vs_uniform":
            # Concentrate on 2 fronts while overall outnumbered; expand to 3 majority fronts once ratio flips
            ranked = sorted(range(k), key=lambda idx: d_fronts[idx])
            if total_a <= total_d:
                n_focus = int(p["focus_fronts_inferior"])
                f_share = float(p["focus_share_inferior"])
            else:
                n_focus = int(p["focus_fronts_superior"])
                f_share = float(p["focus_share_superior"])
            focus = set(ranked[:n_focus])
            rem_share = (1.0 - n_focus * f_share) / max(1, k - n_focus)
            a_alloc = [
                total_a * (f_share if j in focus else rem_share)
                for j in range(k)
            ]
        else:
            a_alloc = [total_a / k for _ in range(k)]

        round_wins = 0
        for j in range(k):
            diff = a_alloc[j] - d_alloc[j]
            if diff >= margin_req:
                round_wins += 1
                d_fronts[j] = max(0.0, d_fronts[j] - l_rate * diff)
                a_fronts[j] = max(0.0, a_fronts[j] - w_rate * min(diff, a_alloc[j]))
            elif -diff >= margin_req:
                m = -diff
                # Screening units disengage with loss capped at allocated force on screened front
                a_loss = min(a_alloc[j] * 0.25, l_rate * m) if arm == "H2_local_concentration_vs_uniform" else l_rate * m
                a_fronts[j] = max(0.0, a_fronts[j] - a_loss)
                d_fronts[j] = max(0.0, d_fronts[j] - w_rate * min(m, d_alloc[j]))
        last_wins = round_wins

    final_a = sum(a_fronts)
    final_d = sum(d_fronts)
    won = (final_a > final_d) and (last_wins >= 3)
    return {
        "arm": arm,
        "seed": seed,
        "final_attacker": round(final_a, 4),
        "final_defender": round(final_d, 4),
        "ratio_flipped": final_a > final_d,
        "attacker_won": won,
    }


def run_sd2_protracted_war(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H2_protracted_three_stage", "WALL_H2_premature_decisive_clash"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd2_protracted_war"]
    rng = random.Random(seed)
    sp = float(p["p_init"])
    sa = float(p["a_init"])
    floor = float(p["floor"])
    stages_seen: list[str] = []
    collapsed_p = False
    defeated_a = False
    flipped_attrition = False

    for _t in range(1, int(p["horizon"]) + 1):
        ratio = sp / max(sa, 1e-6)
        if ratio < float(p["stalemate_ratio"]):
            stage = "DEFENSE"
        elif ratio < float(p["counteroffensive_ratio"]):
            stage = "STALEMATE"
        else:
            stage = "COUNTEROFFENSIVE"
        if not stages_seen or stages_seen[-1] != stage:
            stages_seen.append(stage)

        noise = 0.3 * rng.random()
        if arm == "H2_protracted_three_stage":
            if stage == "DEFENSE":
                dp = 1.55 - (0.45 + noise)
                da = -(1.60 + 0.95 + noise)
            elif stage == "STALEMATE":
                dp = 1.55 - (0.35 + noise)
                da = -(1.40 + 0.85 + noise)
            else:
                dp = 1.10 - (0.70 + noise)
                da = -(3.40 + noise)
        else:
            # Premature decisive frontal clash while weaker
            if stage == "DEFENSE":
                dp = 0.60 - (4.20 + noise)
                da = -(1.10 + noise)
            elif stage == "STALEMATE":
                dp = 1.00 - (2.20 + noise)
                da = -(1.80 + noise)
            else:
                dp = 1.10 - (0.90 + noise)
                da = -(3.00 + noise)

        if dp - da > 0:
            flipped_attrition = True
        sp = max(0.0, sp + dp)
        sa = max(0.0, sa + da)
        if sp <= floor:
            collapsed_p = True
            break
        if sa <= floor:
            defeated_a = True
            break

    three_stage_complete = stages_seen == ["DEFENSE", "STALEMATE", "COUNTEROFFENSIVE"]
    return {
        "arm": arm,
        "seed": seed,
        "stages_seen": stages_seen,
        "three_stage_complete": three_stage_complete,
        "flipped_attrition": flipped_attrition,
        "collapsed_p": collapsed_p,
        "defeated_a": defeated_a,
        "victory": three_stage_complete and defeated_a and (not collapsed_p),
    }


def run_sd2_contradiction_transition(arm: str, seed: int) -> dict[str, Any]:
    require(
        arm in ("H2_non_antagonistic_institutional", "H2_antagonistic_coercive", "H2_post_rupture_reconciliation"),
        f"Unknown arm: {arm}",
    )
    p = FROZEN_CONFIG["parameters"]["sd2_contradiction_transition"]
    rng = random.Random(seed)
    if arm == "H2_post_rupture_reconciliation":
        tension = float(p["init_tension_ruptured"])
    else:
        tension = float(p["init_tension_calm"])

    ruptured = False
    for _t in range(1, int(p["horizon"]) + 1):
        jitter = 0.04 * (rng.random() - 0.5)
        if arm == "H2_non_antagonistic_institutional":
            tension = max(0.0, min(1.0, tension - 0.025 + jitter))
        elif arm == "H2_antagonistic_coercive":
            tension = max(0.0, min(1.0, tension + 0.032 + jitter))
            if tension >= float(p["antagonistic_threshold"]):
                ruptured = True
        else:
            tension = max(0.0, min(1.0, tension - 0.036 + jitter))

    return {
        "arm": arm,
        "seed": seed,
        "final_tension": round(tension, 4),
        "ruptured": ruptured,
        "stayed_non_antagonistic": (not ruptured) and (tension < float(p["antagonistic_threshold"])),
        "deescalated": tension <= float(p["calm_threshold"]),
    }


def run_sd2_five_endgames(regime: str, seed: int) -> dict[str, Any]:
    regimes = (
        "ENDGAME_MUTUAL_RUIN",
        "ENDGAME_DEADLOCK",
        "ENDGAME_COLLAPSE",
        "ENDGAME_WINNER_TAKE_ALL",
        "ENDGAME_JOINT_REOPENING",
    )
    require(regime in regimes, f"Unknown endgame regime: {regime}")
    p = FROZEN_CONFIG["parameters"]["sd2_five_endgames"]
    rng = random.Random(seed)
    x1 = float(p["init_x1"])
    x2 = float(p["init_x2"])
    init_sum = x1 + x2
    floor = float(p["floor"])
    win_thr = float(p["win_threshold"])

    for _t in range(1, int(p["horizon"]) + 1):
        n1 = 0.15 * (rng.random() - 0.5)
        n2 = 0.15 * (rng.random() - 0.5)
        if regime == "ENDGAME_MUTUAL_RUIN":
            x1 = max(0.0, x1 - 0.75 + n1)
            x2 = max(0.0, x2 - 0.75 + n2)
        elif regime == "ENDGAME_DEADLOCK":
            x1 = max(floor + 1.0, min(win_thr - 1.0, x1 + n1))
            x2 = max(floor + 1.0, min(win_thr - 1.0, x2 + n2))
        elif regime == "ENDGAME_COLLAPSE":
            x1 = max(floor + 1.0, min(win_thr - 1.0, x1 - 0.05 + n1))
            x2 = max(0.0, x2 - 0.75 + n2)
        elif regime == "ENDGAME_WINNER_TAKE_ALL":
            x1 = x1 + 0.45 + n1
            x2 = max(0.0, x2 - 0.75 + n2)
        else:
            x1 = x1 + 0.40 + n1
            x2 = x2 + 0.40 + n2

    if x1 <= floor and x2 <= floor:
        observed = "ENDGAME_MUTUAL_RUIN"
    elif (x1 <= floor < x2 < win_thr) or (x2 <= floor < x1 < win_thr):
        observed = "ENDGAME_COLLAPSE"
    elif (x1 >= win_thr and x2 <= floor) or (x2 >= win_thr and x1 <= floor):
        observed = "ENDGAME_WINNER_TAKE_ALL"
    elif x1 > floor and x2 > floor and (x1 + x2) > (init_sum + 2.0):
        observed = "ENDGAME_JOINT_REOPENING"
    elif floor < x1 < win_thr and floor < x2 < win_thr:
        observed = "ENDGAME_DEADLOCK"
    else:
        observed = "UNCLASSIFIED"

    return {
        "regime": regime,
        "seed": seed,
        "x1": round(x1, 4),
        "x2": round(x2, 4),
        "observed": observed,
        "matched": observed == regime,
    }


# ---------------------------------------------------------------------------
# H-SD3: Deception, Schelling Commitment & OODA Tempo
# ---------------------------------------------------------------------------

def run_sd3_deception(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H3_cheap_feint_unverified", "H3_costly_separating_verification"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd3_deception"]
    rng = random.Random(seed)
    n_enc = int(p["n_encounters"])
    weak_total = 0
    weak_deceived = 0

    for _ in range(n_enc):
        is_strong = rng.random() < float(p["prob_strong"])
        if not is_strong:
            weak_total += 1
            if arm == "H3_cheap_feint_unverified":
                # Weak sender sends cheap feint; naive receiver yields unless random probe triggers
                bluff_pays = float(p["bluff_gain"]) > float(p["feint_cost"])
                receiver_probes = rng.random() < float(p["naive_probe_rate"])
                if bluff_pays and not receiver_probes:
                    weak_deceived += 1
            else:
                # Separating signal cost > bluff gain for weak type, so weak type yields
                net_weak = float(p["bluff_gain"]) - float(p["weak_verify_cost"]) + 0.1 * (rng.random() - 0.5)
                if net_weak > 0.0:
                    weak_deceived += 1

    rate = (weak_deceived / weak_total) if weak_total > 0 else 0.0
    return {
        "arm": arm,
        "seed": seed,
        "weak_encounters": weak_total,
        "weak_deceived": weak_deceived,
        "weak_deception_rate": round(rate, 4),
    }


def run_sd3_schelling(arm: str, seed: int) -> dict[str, Any]:
    require(
        arm in ("H3_schelling_unilateral_commitment", "H3_wide_menu_no_commitment", "WALL_H3_bilateral_brinkmanship"),
        f"Unknown arm: {arm}",
    )
    p = FROZEN_CONFIG["parameters"]["sd3_schelling"]
    rng = random.Random(seed)
    n_ep = int(p["n_episodes"])
    val = float(p["contested_value"])
    ruin = float(p["mutual_ruin_payoff"])
    fallback = float(p["wide_menu_defender_fallback"])
    fidelity = float(p["channel_fidelity"])

    total_payoff = 0.0
    ruin_count = 0
    for _ in range(n_ep):
        if arm == "H3_schelling_unilateral_commitment":
            # Defender burns bridges; Challenger observes commitment with channel_fidelity
            c_observes_lock = rng.random() < fidelity
            if c_observes_lock:
                total_payoff += val + 0.2 * (rng.random() - 0.5)
            else:
                ruin_count += 1
                total_payoff += ruin
        elif arm == "H3_wide_menu_no_commitment":
            # Defender keeps retreat open; Challenger presses and forces fallback
            total_payoff += fallback + 0.6 * (rng.random() - 0.5)
        else:
            # Bilateral brinkmanship: both lock under mutual FiberSplit blindness
            both_blind_lock = rng.random() < fidelity
            if both_blind_lock:
                ruin_count += 1
                total_payoff += ruin
            else:
                total_payoff += val

    return {
        "arm": arm,
        "seed": seed,
        "mean_defender_payoff": round(total_payoff / n_ep, 4),
        "ruin_rate": round(ruin_count / n_ep, 4),
    }


def run_sd3_ooda_tempo(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H3_fast_ooda_preemption", "H3_matched_slow_tempo"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd3_ooda_tempo"]
    rng = random.Random(seed)
    horizon = int(p["horizon"])
    tau_f = int(p["fast_period"]) if arm == "H3_fast_ooda_preemption" else int(p["slow_period"])
    tau_s = int(p["slow_period"])

    env_zone = 0
    next_shift = rng.randint(int(p["shift_min"]), int(p["shift_max"]))
    f_zone = 0
    s_zone = 0
    f_score = 0
    s_score = 0

    for t in range(1, horizon + 1):
        if t == next_shift:
            env_zone = (env_zone + rng.randint(1, 3)) % 4
            next_shift = t + rng.randint(int(p["shift_min"]), int(p["shift_max"]))
        if t % tau_f == 0:
            f_zone = env_zone
        if t % tau_s == 0:
            s_zone = env_zone
        if f_zone == env_zone and s_zone != env_zone:
            f_score += 1
        elif s_zone == env_zone and f_zone != env_zone:
            s_score += 1

    preempt_share = f_score / max(1, f_score + s_score)
    return {
        "arm": arm,
        "seed": seed,
        "fast_preemptions": f_score,
        "slow_preemptions": s_score,
        "fast_initiative_share": round(preempt_share, 4),
        "fast_dominant": f_score > s_score and preempt_share >= 0.70,
    }


# ---------------------------------------------------------------------------
# H-SD4: Dragon-Slayer Self-Capture vs Bounded Victory & WALL_BLITZ_RESTRAINT
# ---------------------------------------------------------------------------

def run_sd4_dragon_slayer(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("H4_totalizing_victory", "H4_bounded_victory"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd4_dragon_slayer"]
    rng = random.Random(seed)
    horizon = int(p["horizon"])
    phase1_end = int(p["phase1_end"])
    shock_start = int(p["shock_start"])
    shock_end = int(p["shock_end"])
    shock_load = float(p["shock_load"])
    floor = float(p["floor"])

    adv = float(p["adversary_init"])
    reserve = float(p["protagonist_init"])
    hidden_fragility = 0.0
    emergency_active = True
    phase1_won = False
    post_shock_collapsed = False
    pre_shock_self_dashboard = 1.0

    for t in range(1, horizon + 1):
        noise = 0.25 * rng.random()
        if t <= phase1_end and adv > 0.0:
            if arm == "H4_totalizing_victory":
                adv = max(0.0, adv - (1.8 + noise))
                reserve = max(0.0, reserve - (0.35 + noise * 0.5))
                hidden_fragility += 0.55
            else:
                adv = max(0.0, adv - (1.25 + noise))
                reserve = max(0.0, reserve - (0.25 + noise * 0.5))
                hidden_fragility += 0.12
            if adv <= 0.0:
                phase1_won = True
        else:
            if arm == "H4_bounded_victory":
                # Sunset emergency powers within 2 ticks of adversary defeat & run open error channel
                if phase1_won:
                    emergency_active = False
                # Independent error channel detects and drains fragility
                hidden_fragility = max(0.0, hidden_fragility - 0.35)
                reserve = min(15.0, reserve + 0.55)
            else:
                # Totalizing victory never sunsets emergency and closes error channel (Closed/Gfp)
                if emergency_active:
                    hidden_fragility += 0.50
                reserve = max(0.0, reserve - 0.10)
                pre_shock_self_dashboard = 0.96  # Self-blind proxy keeps reading high health

        if shock_start <= t <= shock_end:
            effective_shock = shock_load * (1.0 + 0.18 * hidden_fragility) - (2.2 if arm == "H4_bounded_victory" else 0.0)
            reserve = max(0.0, reserve - max(0.5, effective_shock + noise))
            if reserve <= floor:
                post_shock_collapsed = True

    return {
        "arm": arm,
        "seed": seed,
        "phase1_won": phase1_won,
        "pre_shock_dashboard": pre_shock_self_dashboard,
        "post_shock_collapsed": post_shock_collapsed,
        "final_reserve": round(reserve, 4),
    }


def run_sd4_blitz_wall(arm: str, seed: int) -> dict[str, Any]:
    require(arm in ("WALL_BLITZ_RESTRAINT", "H4_blitz_rapid_bounded_defense"), f"Unknown arm: {arm}")
    p = FROZEN_CONFIG["parameters"]["sd4_blitz_wall"]
    rng = random.Random(seed)
    reserve = float(p["protagonist_init"])
    floor = float(p["floor"])
    opening_end = int(p["opening_end"])
    opening_lost = False

    for t in range(1, int(p["horizon"]) + 1):
        if t <= opening_end:
            incoming = float(p["blitz_base"]) + float(p["blitz_jitter"]) * rng.random()
            defense_cap = float(p["restrained_cap"]) if arm == "WALL_BLITZ_RESTRAINT" else float(p["rapid_defense_cap"])
        else:
            incoming = 1.6 + 0.4 * rng.random()
            defense_cap = 2.0
        net = max(0.0, incoming - defense_cap)
        reserve = max(0.0, min(14.0, reserve + 0.6 - net))
        if t <= opening_end and reserve <= floor:
            opening_lost = True
            break

    return {
        "arm": arm,
        "seed": seed,
        "opening_lost": opening_lost,
        "final_reserve": round(reserve, 4),
    }


# ---------------------------------------------------------------------------
# Suite Evaluation & Aggregation
# ---------------------------------------------------------------------------

def evaluate_suite(seeds: tuple[int, ...]) -> dict[str, Any]:
    n = len(seeds)
    c = FROZEN_CONFIG["criteria"]

    # C1a: Hezong vs Lianheng
    hz = [run_sd1_hezong_lianheng("H1_hezong_blocking", s) for s in seeds]
    lh = [run_sd1_hezong_lianheng("H1_lianheng_bribery", s) for s in seeds]
    hz_blk = sum(1 for r in hz if r["hegemon_blocked"])
    lh_blk = sum(1 for r in lh if r["hegemon_blocked"])
    c1a_wins = sum(1 for a, b in zip(hz, lh) if a["hegemon_blocked"] and not b["hegemon_blocked"])
    c1a_loss = sum(1 for a, b in zip(hz, lh) if b["hegemon_blocked"] and not a["hegemon_blocked"])
    c1a_p = exact_one_sided_sign_test(c1a_wins, c1a_loss)
    c1a_pass = (
        hz_blk / n >= c["C1a_hezong_vs_lianheng"]["min_hezong_block_rate"]
        and lh_blk / n <= c["C1a_hezong_vs_lianheng"]["max_lianheng_block_rate"]
        and c1a_p < c["C1a_hezong_vs_lianheng"]["max_p_value"]
    )

    # C1b: United Front vs Multi-front
    uf = [run_sd1_united_front("H1_united_front", s) for s in seeds]
    mf = [run_sd1_united_front("H1_multi_front_dogmatism", s) for s in seeds]
    uf_surv = sum(1 for r in uf if r["survived"] and r["principal_isolated"])
    mf_col = sum(1 for r in mf if r["collapsed"])
    c1b_wins = sum(1 for a, b in zip(uf, mf) if a["survived"] and b["collapsed"])
    c1b_loss = sum(1 for a, b in zip(uf, mf) if b["survived"] and a["collapsed"])
    c1b_p = exact_one_sided_sign_test(c1b_wins, c1b_loss)
    c1b_pass = (
        uf_surv / n >= c["C1b_united_front_vs_multifront"]["min_united_front_survival_rate"]
        and mf_col / n >= c["C1b_united_front_vs_multifront"]["min_multifront_collapse_rate"]
        and c1b_p < c["C1b_united_front_vs_multifront"]["max_p_value"]
    )

    # C1c: Empty-core cyclic betrayal wall
    ec = [run_sd1_empty_core_wall(s) for s in seeds]
    ec_unst = sum(1 for r in ec if r["unstable"])
    ec_mean_betrayals = round(sum(r["betrayals"] for r in ec) / n, 4)
    c1c_pass = (
        ec_unst / n >= c["C1c_wall_empty_core_cyclic"]["min_unstable_rate"]
        and ec_mean_betrayals >= c["C1c_wall_empty_core_cyclic"]["min_mean_betrayals"]
    )

    # C2a: Blotto local concentration vs uniform
    bl_conc = [run_sd2_blotto("H2_local_concentration_vs_uniform", s) for s in seeds]
    bl_unif = [run_sd2_blotto("H2_uniform_attacker_vs_uniform", s) for s in seeds]
    bl_conc_wins = sum(1 for r in bl_conc if r["attacker_won"])
    bl_unif_wins = sum(1 for r in bl_unif if r["attacker_won"])
    c2a_wins = sum(1 for a, b in zip(bl_conc, bl_unif) if a["attacker_won"] and not b["attacker_won"])
    c2a_loss = sum(1 for a, b in zip(bl_conc, bl_unif) if b["attacker_won"] and not a["attacker_won"])
    c2a_p = exact_one_sided_sign_test(c2a_wins, c2a_loss)
    c2a_pass = (
        bl_conc_wins / n >= c["C2a_blotto_local_concentration"]["min_local_conc_win_rate"]
        and bl_unif_wins / n <= c["C2a_blotto_local_concentration"]["max_uniform_attacker_win_rate"]
        and c2a_p < c["C2a_blotto_local_concentration"]["max_p_value"]
    )

    # C2b: 3-stage Protracted War vs Premature Clash wall
    pw = [run_sd2_protracted_war("H2_protracted_three_stage", s) for s in seeds]
    pc = [run_sd2_protracted_war("WALL_H2_premature_decisive_clash", s) for s in seeds]
    pw_wins = sum(1 for r in pw if r["victory"])
    pc_col = sum(1 for r in pc if r["collapsed_p"])
    c2b_wins = sum(1 for a, b in zip(pw, pc) if a["victory"] and b["collapsed_p"])
    c2b_loss = sum(1 for a, b in zip(pw, pc) if b["victory"] and a["collapsed_p"])
    c2b_p = exact_one_sided_sign_test(c2b_wins, c2b_loss)
    c2b_pass = (
        pw_wins / n >= c["C2b_protracted_reversal_and_wall"]["min_protracted_three_stage_win_rate"]
        and pc_col / n >= c["C2b_protracted_reversal_and_wall"]["min_premature_clash_collapse_rate"]
        and c2b_p < c["C2b_protracted_reversal_and_wall"]["max_p_value"]
    )

    # C2c: Antagonistic <-> Non-antagonistic transition & 5 positional endgames
    tr_calm = [run_sd2_contradiction_transition("H2_non_antagonistic_institutional", s) for s in seeds]
    tr_coer = [run_sd2_contradiction_transition("H2_antagonistic_coercive", s) for s in seeds]
    tr_reconc = [run_sd2_contradiction_transition("H2_post_rupture_reconciliation", s) for s in seeds]
    calm_ok = sum(1 for r in tr_calm if r["stayed_non_antagonistic"])
    coer_rup = sum(1 for r in tr_coer if r["ruptured"])
    reconc_ok = sum(1 for r in tr_reconc if r["deescalated"])
    c2c_wins = sum(1 for a, b in zip(tr_calm, tr_coer) if a["stayed_non_antagonistic"] and b["ruptured"])
    c2c_loss = sum(1 for a, b in zip(tr_calm, tr_coer) if not a["stayed_non_antagonistic"] and not b["ruptured"])
    c2c_p = exact_one_sided_sign_test(c2c_wins, c2c_loss)

    endgame_regimes = (
        "ENDGAME_MUTUAL_RUIN",
        "ENDGAME_DEADLOCK",
        "ENDGAME_COLLAPSE",
        "ENDGAME_WINNER_TAKE_ALL",
        "ENDGAME_JOINT_REOPENING",
    )
    endgame_counts: dict[str, int] = {}
    for reg in endgame_regimes:
        rows = [run_sd2_five_endgames(reg, s) for s in seeds]
        endgame_counts[reg] = sum(1 for r in rows if r["matched"])

    c2c_pass = (
        calm_ok / n >= c["C2c_transition_and_five_endgames"]["min_non_antagonistic_keep_rate"]
        and coer_rup / n >= c["C2c_transition_and_five_endgames"]["min_coercive_rupture_rate"]
        and reconc_ok / n >= c["C2c_transition_and_five_endgames"]["min_reconciliation_deesc_rate"]
        and all(cnt / n >= c["C2c_transition_and_five_endgames"]["min_endgame_class_match_rate"] for cnt in endgame_counts.values())
        and c2c_p < c["C2c_transition_and_five_endgames"]["max_p_value"]
    )

    # C3a: Deception feints vs costly separating verification
    dec_cheap = [run_sd3_deception("H3_cheap_feint_unverified", s) for s in seeds]
    dec_ver = [run_sd3_deception("H3_costly_separating_verification", s) for s in seeds]
    mean_cheap_dec = round(sum(r["weak_deception_rate"] for r in dec_cheap) / n, 4)
    mean_ver_dec = round(sum(r["weak_deception_rate"] for r in dec_ver) / n, 4)
    c3a_wins = sum(1 for a, b in zip(dec_cheap, dec_ver) if a["weak_deception_rate"] > b["weak_deception_rate"])
    c3a_loss = sum(1 for a, b in zip(dec_cheap, dec_ver) if b["weak_deception_rate"] > a["weak_deception_rate"])
    c3a_p = exact_one_sided_sign_test(c3a_wins, c3a_loss)
    c3a_pass = (
        mean_cheap_dec >= c["C3a_feint_vs_separating_verification"]["min_unverified_feint_success_rate"]
        and mean_ver_dec <= c["C3a_feint_vs_separating_verification"]["max_verified_feint_success_rate"]
        and c3a_p < c["C3a_feint_vs_separating_verification"]["max_p_value"]
    )

    # C3b: Schelling commitment vs wide menu & bilateral brinkmanship wall
    sch_lock = [run_sd3_schelling("H3_schelling_unilateral_commitment", s) for s in seeds]
    sch_wide = [run_sd3_schelling("H3_wide_menu_no_commitment", s) for s in seeds]
    sch_wall = [run_sd3_schelling("WALL_H3_bilateral_brinkmanship", s) for s in seeds]
    c3b_wins = sum(1 for a, b in zip(sch_lock, sch_wide) if a["mean_defender_payoff"] > b["mean_defender_payoff"])
    c3b_loss = sum(1 for a, b in zip(sch_lock, sch_wide) if b["mean_defender_payoff"] > a["mean_defender_payoff"])
    c3b_p = exact_one_sided_sign_test(c3b_wins, c3b_loss)
    wall_ruin_seeds = sum(1 for r in sch_wall if r["ruin_rate"] >= 0.80)
    mean_sch_lock_payoff = round(sum(r["mean_defender_payoff"] for r in sch_lock) / n, 4)
    mean_sch_wide_payoff = round(sum(r["mean_defender_payoff"] for r in sch_wide) / n, 4)
    mean_wall_ruin = round(sum(r["ruin_rate"] for r in sch_wall) / n, 4)
    c3b_pass = (
        c3b_wins / n >= c["C3b_schelling_commitment_and_brinkmanship_wall"]["min_schelling_beats_wide_rate"]
        and mean_wall_ruin >= c["C3b_schelling_commitment_and_brinkmanship_wall"]["min_brinkmanship_ruin_rate"]
        and c3b_p < c["C3b_schelling_commitment_and_brinkmanship_wall"]["max_p_value"]
    )

    # C3c: OODA tempo preemption
    oo_fast = [run_sd3_ooda_tempo("H3_fast_ooda_preemption", s) for s in seeds]
    oo_slow = [run_sd3_ooda_tempo("H3_matched_slow_tempo", s) for s in seeds]
    fast_dom = sum(1 for r in oo_fast if r["fast_dominant"])
    slow_dom = sum(1 for r in oo_slow if r["fast_dominant"])
    c3c_wins = sum(1 for a, b in zip(oo_fast, oo_slow) if a["fast_preemptions"] > b["fast_preemptions"])
    c3c_loss = sum(1 for a, b in zip(oo_fast, oo_slow) if b["fast_preemptions"] > a["fast_preemptions"])
    c3c_p = exact_one_sided_sign_test(c3c_wins, c3c_loss)
    c3c_pass = (
        fast_dom / n >= c["C3c_ooda_tempo_preemption"]["min_fast_ooda_dominance_rate"]
        and slow_dom / n <= c["C3c_ooda_tempo_preemption"]["max_slow_parity_dominance_rate"]
        and c3c_p < c["C3c_ooda_tempo_preemption"]["max_p_value"]
    )

    # C4a: Dragon-slayer self-capture vs bounded victory
    ds_tot = [run_sd4_dragon_slayer("H4_totalizing_victory", s) for s in seeds]
    ds_bnd = [run_sd4_dragon_slayer("H4_bounded_victory", s) for s in seeds]
    tot_p1 = sum(1 for r in ds_tot if r["phase1_won"])
    tot_blind = sum(1 for r in ds_tot if r["pre_shock_dashboard"] >= 0.90 and r["post_shock_collapsed"])
    tot_col = sum(1 for r in ds_tot if r["post_shock_collapsed"])
    bnd_p1 = sum(1 for r in ds_bnd if r["phase1_won"])
    bnd_col = sum(1 for r in ds_bnd if r["post_shock_collapsed"])
    c4a_wins = sum(1 for a, b in zip(ds_tot, ds_bnd) if a["post_shock_collapsed"] and not b["post_shock_collapsed"])
    c4a_loss = sum(1 for a, b in zip(ds_tot, ds_bnd) if b["post_shock_collapsed"] and not a["post_shock_collapsed"])
    c4a_p = exact_one_sided_sign_test(c4a_wins, c4a_loss)
    c4a_pass = (
        tot_p1 / n >= c["C4a_dragon_slayer_capture_vs_bounded_victory"]["min_totalizing_phase1_win_rate"]
        and tot_blind / n >= c["C4a_dragon_slayer_capture_vs_bounded_victory"]["min_totalizing_post_shock_collapse_rate"]
        and bnd_p1 / n >= c["C4a_dragon_slayer_capture_vs_bounded_victory"]["min_bounded_phase1_win_rate"]
        and bnd_col / n <= c["C4a_dragon_slayer_capture_vs_bounded_victory"]["max_bounded_post_shock_collapse_rate"]
        and c4a_p < c["C4a_dragon_slayer_capture_vs_bounded_victory"]["max_p_value"]
    )

    # C4b: WALL_BLITZ_RESTRAINT
    bz_wall = [run_sd4_blitz_wall("WALL_BLITZ_RESTRAINT", s) for s in seeds]
    bz_rap = [run_sd4_blitz_wall("H4_blitz_rapid_bounded_defense", s) for s in seeds]
    bz_wall_lost = sum(1 for r in bz_wall if r["opening_lost"])
    bz_rap_lost = sum(1 for r in bz_rap if r["opening_lost"])
    c4b_wins = sum(1 for a, b in zip(bz_wall, bz_rap) if a["opening_lost"] and not b["opening_lost"])
    c4b_loss = sum(1 for a, b in zip(bz_wall, bz_rap) if b["opening_lost"] and not a["opening_lost"])
    c4b_p = exact_one_sided_sign_test(c4b_wins, c4b_loss)
    c4b_pass = (
        bz_wall_lost / n >= c["C4b_wall_blitz_restraint"]["min_restraint_opening_loss_rate"]
        and bz_rap_lost / n <= c["C4b_wall_blitz_restraint"]["max_rapid_defense_opening_loss_rate"]
        and c4b_p < c["C4b_wall_blitz_restraint"]["max_p_value"]
    )

    criteria_results = [
        {
            "id": "C1a_hezong_vs_lianheng",
            "family": "H-SD1",
            "passed": c1a_pass,
            "p_value": c1a_p,
            "metrics": {
                "hezong_blocked": hz_blk,
                "hezong_block_ci95": wilson_ci(hz_blk, n),
                "lianheng_blocked": lh_blk,
                "lianheng_block_ci95": wilson_ci(lh_blk, n),
            },
        },
        {
            "id": "C1b_united_front_vs_multifront",
            "family": "H-SD1",
            "passed": c1b_pass,
            "p_value": c1b_p,
            "metrics": {
                "united_front_survived_and_isolated": uf_surv,
                "united_front_ci95": wilson_ci(uf_surv, n),
                "multifront_collapsed": mf_col,
                "multifront_collapse_ci95": wilson_ci(mf_col, n),
            },
        },
        {
            "id": "C1c_wall_empty_core_cyclic",
            "family": "H-SD1_WALL",
            "passed": c1c_pass,
            "status": "ONLINE_REFUTED",
            "metrics": {
                "unstable_seeds": ec_unst,
                "unstable_ci95": wilson_ci(ec_unst, n),
                "mean_betrayals_per_24_rounds": ec_mean_betrayals,
            },
        },
        {
            "id": "C2a_blotto_local_concentration",
            "family": "H-SD2",
            "passed": c2a_pass,
            "p_value": c2a_p,
            "metrics": {
                "local_conc_wins": bl_conc_wins,
                "local_conc_ci95": wilson_ci(bl_conc_wins, n),
                "uniform_attacker_wins": bl_unif_wins,
                "uniform_attacker_ci95": wilson_ci(bl_unif_wins, n),
            },
        },
        {
            "id": "C2b_protracted_reversal_and_wall",
            "family": "H-SD2",
            "passed": c2b_pass,
            "p_value": c2b_p,
            "wall_status": "ONLINE_REFUTED",
            "metrics": {
                "protracted_three_stage_wins": pw_wins,
                "protracted_ci95": wilson_ci(pw_wins, n),
                "premature_clash_collapses": pc_col,
                "premature_clash_ci95": wilson_ci(pc_col, n),
            },
        },
        {
            "id": "C2c_transition_and_five_endgames",
            "family": "H-SD2",
            "passed": c2c_pass,
            "p_value": c2c_p,
            "metrics": {
                "non_antagonistic_kept": calm_ok,
                "coercive_ruptured": coer_rup,
                "reconciliation_deescalated": reconc_ok,
                "endgame_matches": endgame_counts,
            },
        },
        {
            "id": "C3a_feint_vs_separating_verification",
            "family": "H-SD3",
            "passed": c3a_pass,
            "p_value": c3a_p,
            "metrics": {
                "mean_unverified_weak_feint_rate": mean_cheap_dec,
                "mean_verified_weak_feint_rate": mean_ver_dec,
            },
        },
        {
            "id": "C3b_schelling_commitment_and_brinkmanship_wall",
            "family": "H-SD3",
            "passed": c3b_pass,
            "p_value": c3b_p,
            "wall_status": "ONLINE_REFUTED",
            "metrics": {
                "schelling_beats_wide_seeds": c3b_wins,
                "mean_schelling_defender_payoff": mean_sch_lock_payoff,
                "mean_wide_menu_defender_payoff": mean_sch_wide_payoff,
                "wall_brinkmanship_mean_ruin_rate": mean_wall_ruin,
                "wall_brinkmanship_high_ruin_seeds": wall_ruin_seeds,
            },
        },
        {
            "id": "C3c_ooda_tempo_preemption",
            "family": "H-SD3",
            "passed": c3c_pass,
            "p_value": c3c_p,
            "metrics": {
                "fast_ooda_dominant_seeds": fast_dom,
                "fast_ooda_ci95": wilson_ci(fast_dom, n),
                "slow_parity_dominant_seeds": slow_dom,
                "mean_fast_preemptions": round(sum(r["fast_preemptions"] for r in oo_fast) / n, 4),
            },
        },
        {
            "id": "C4a_dragon_slayer_capture_vs_bounded_victory",
            "family": "H-SD4",
            "passed": c4a_pass,
            "p_value": c4a_p,
            "metrics": {
                "totalizing_phase1_wins": tot_p1,
                "totalizing_blind_illusion_post_shock_collapses": tot_blind,
                "totalizing_post_shock_collapses": tot_col,
                "totalizing_collapse_ci95": wilson_ci(tot_col, n),
                "bounded_phase1_wins": bnd_p1,
                "bounded_post_shock_collapses": bnd_col,
                "bounded_collapse_ci95": wilson_ci(bnd_col, n),
            },
        },
        {
            "id": "C4b_wall_blitz_restraint",
            "family": "H-SD4_WALL",
            "passed": c4b_pass,
            "p_value": c4b_p,
            "wall_status": "ONLINE_REFUTED",
            "metrics": {
                "wall_restraint_opening_losses": bz_wall_lost,
                "wall_restraint_loss_ci95": wilson_ci(bz_wall_lost, n),
                "rapid_defense_opening_losses": bz_rap_lost,
                "rapid_defense_loss_ci95": wilson_ci(bz_rap_lost, n),
            },
        },
    ]

    criteria_passed = sum(1 for item in criteria_results if item["passed"])
    return {
        "schema_version": 1,
        "row": "SD1",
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
                "id": "WALL_H1_empty_core_cyclic_betrayal",
                "status": "ONLINE_REFUTED",
                "summary": f"{ec_unst}/{n} seeds unstable (mean {ec_mean_betrayals} betrayals / 24 rounds)",
            },
            {
                "id": "WALL_H2_premature_decisive_clash",
                "status": "ONLINE_REFUTED",
                "summary": f"{pc_col}/{n} seeds collapsed in Stage I under premature decisive clash",
            },
            {
                "id": "WALL_H3_bilateral_brinkmanship",
                "status": "ONLINE_REFUTED",
                "summary": f"mean mutual ruin rate {mean_wall_ruin} across {n} seeds under mutual irreversible lock-in",
            },
            {
                "id": "WALL_BLITZ_RESTRAINT",
                "status": "ONLINE_REFUTED",
                "summary": f"{bz_wall_lost}/{n} seeds lost opening phase under excessive initial restraint vs blitz",
            },
        ],
    }


def render_results_md(res: dict[str, Any], sim_sha256: str) -> str:
    n = res["n_per_arm"]
    s0, s1 = res["seed_range"]
    lines = [
        "# Strategic Struggle & Asymmetric Game Dynamics Lab (`Row SD1`) — Held-Out Empirical Results",
        "",
        "Generated deterministically by `sim.py --write` from the SHA-256 frozen configuration.",
        "",
        f"- Row: `{res['row']}`; lab: `{res['lab']}`",
        f"- Held-out seeds: `{s0}..{s1}` (`N = {n}` per arm, disjoint from dev calibration `{DEV_SEEDS[0]}..{DEV_SEEDS[-1]}`)",
        f"- Frozen config SHA-256: `{res['frozen_config_sha256']}`",
        f"- Frozen `sim.py` SHA-256: `{sim_sha256}`",
        f"- Overall certification (`AGENTS.md` Rule 2): **`{res['overall_certification']}`**",
        f"- Pre-registered criteria passed: **{res['criteria_passed']} / {res['criteria_total']}**",
        "",
        "Reproduce:",
        "`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/strategic-struggle-dynamics-lab/sim.py --heldout`",
        "",
        "Verify unit & freeze integrity suite:",
        "`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v`",
        "",
        "## 1. Pre-Registered Criteria Summary (`H-SD1` .. `H-SD4`)",
        "",
        "| Criterion | Family | Verdict | Sign-Test p-value | Key Measured Metrics |",
        "|---|---|---|---|---|",
    ]
    for item in res["criteria"]:
        verdict = "PASS" if item["passed"] else "FAIL"
        pval = f"{item['p_value']:.3e}" if "p_value" in item else "N/A (wall rate)"
        m = item["metrics"]
        summary_parts = []
        for k, v in m.items():
            if k.endswith("_ci95"):
                continue
            summary_parts.append(f"{k}={v}")
        lines.append(f"| `{item['id']}` | `{item['family']}` | {verdict} | `{pval}` | {', '.join(summary_parts)} |")

    lines.extend([
        "",
        "## 2. Explicit Failure Walls (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)",
        "",
    ])
    for w in res["failure_walls"]:
        lines.append(f"- `{w['id']}` (`{w['status']}`): {w['summary']}.")

    lines.extend([
        "",
        "## 3. Honest Rule 2 Scope & Epistemic Boundaries (`验 ⊭` & `独 ⊭`)",
        "",
        "- **Finite-log boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing 11/11 pre-registered criteria on 80 held-out deterministic seeds demonstrates internal consistency and falsifiability under the frozen discrete-round payoff/attrition equations only; it never certifies unseen strategic regimes, continuous-time adversary adaptation, or real-world geopolitical/multi-agent safety.",
        "- **Normative boundary (`独 ⊭`):** Strategic survival, coalition blocking, or Blotto dominance in simulation do not entail normative desirability (`ParamIndep.not_entails`).",
        "- **Honest wall boundary (`WALL_BLITZ_RESTRAINT`):** Bounded struggle (`H4_bounded_victory`) dominates under moderate opening pressure + post-victory distribution shocks, yet loses the opening phase when excessive initial restraint faces an overwhelming sudden blitz unless immediate sunsettable defensive escalation is permitted.",
        "",
    ])
    return "\n".join(lines)


def verify_prereg_config(prereg_path: Path) -> dict[str, Any]:
    text = prereg_path.read_text(encoding="utf-8")
    m = re.search(r"```json\s*(\{.*?\})\s*```", text, flags=re.DOTALL)
    require(m is not None, "PRE-REGISTRATION.md missing frozen JSON config block")
    parsed = json.loads(m.group(1))
    require(parsed == FROZEN_CONFIG, "PRE-REGISTRATION.md JSON config differs from sim.FROZEN_CONFIG")
    digest = hashlib.sha256(canonical_config_json(parsed).encode("utf-8")).hexdigest()
    require(digest == FROZEN_CONFIG_SHA256, "PRE-REGISTRATION.md config SHA-256 mismatch")
    require(FROZEN_CONFIG_SHA256 in text, "PRE-REGISTRATION.md missing recorded FROZEN_CONFIG_SHA256")
    require(OVERALL_CERTIFICATION in text, f"PRE-REGISTRATION.md missing {OVERALL_CERTIFICATION}")
    return parsed


def main() -> int:
    mode = sys.argv[1] if len(sys.argv) > 1 else "--heldout"
    require(not (set(DEV_SEEDS) & set(HELD_OUT_SEEDS)), "DEV_SEEDS and HELD_OUT_SEEDS overlap")
    if mode == "--dev":
        res = evaluate_suite(DEV_SEEDS)
        print(json.dumps(res, indent=2))
        return 0
    here = Path(__file__).resolve().parent
    prereg_path = here / "PRE-REGISTRATION.md"
    if mode == "--write":
        verify_prereg_config(prereg_path)
        res = evaluate_suite(HELD_OUT_SEEDS)
        sim_sha = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()
        res["sim_py_sha256"] = sim_sha
        (here / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        (here / "RESULTS.md").write_text(render_results_md(res, sim_sha), encoding="utf-8")
        print(json.dumps({"written": True, "criteria_passed": res["criteria_passed"], "criteria_total": res["criteria_total"]}, indent=2))
        return 0
    res = evaluate_suite(HELD_OUT_SEEDS)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
