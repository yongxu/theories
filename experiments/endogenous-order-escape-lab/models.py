#!/usr/bin/env python3
"""Pure-stdlib dynamical models for G1 (Emergent Veto Genesis) and G2 (WALL_IT12_1 Escapes).

AI-written (7 December 2026, Row EVCG1). Zero bare `assert` statements (`-B -O`-safe).
Normative one-way counting remains `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
"""
from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Any


def _clamp(val: float, lo: float, hi: float) -> float:
    return lo if val < lo else (hi if val > hi else val)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


@dataclass(frozen=True)
class ArmConfig:
    arm_id: str
    mechanism: str
    salt: int
    params: dict[str, Any]


FROZEN_ARMS: tuple[ArmConfig, ...] = (
    ArmConfig("G1_additive_proxy_captured", "G1", 701, {"policy": "additive", "trap_delay": 1}),
    ArmConfig("G1_multiplicative_ruin_emergent_veto", "G1", 702, {"policy": "mult_veto", "trap_delay": 1}),
    ArmConfig("G1_scalar_sum_channel_collapse", "G1", 703, {"policy": "scalar_sum", "trap_delay": 1}),
    ArmConfig("G1_delayed_ruin_horizon_blind", "G1", 704, {"policy": "mult_veto", "trap_delay": 14}),
    ArmConfig("G1_unfiltered_random_drift", "G1", 705, {"policy": "random", "trap_delay": 1}),
    ArmConfig("G2_myopic_wall_trap_severed", "G2", 801, {"horizon": 1, "b_pipe": 0.0, "global_corr": False}),
    ArmConfig("G2_horizon_bridged_coupled", "G2", 802, {"horizon": 2, "b_pipe": 0.0, "global_corr": False}),
    ArmConfig("G2_pipelined_reflux_coupled", "G2", 803, {"horizon": 1, "b_pipe": 0.72, "global_corr": False}),
    ArmConfig("G2_local_shock_insurance_coupled", "G2", 804, {"horizon": 2, "b_pipe": 0.35, "global_corr": False}),
    ArmConfig("G2_correlated_global_shock", "G2", 805, {"horizon": 2, "b_pipe": 0.35, "global_corr": True}),
)


def _run_g1(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    policy = cfg.params["policy"]
    trap_delay = int(cfg.params["trap_delay"])
    reserve = 10.0
    min_reserve = 10.0
    chan_b = 1.0
    min_chan_b = 1.0
    delayed_debts: list[float] = []
    proxy_picks = 0

    for t in range(100):
        # Two candidates at each tick:
        #   Option S (Safe multi-channel): moderate proxy, preserves reserve & chanB
        #   Option F (Flashy proxy / single-channel skew): huge proxy, drains reserve & starves chanB
        proxy_s = 1.4 + abs(rng.gauss(0.0, 0.25))
        proxy_f = 8.5 + abs(rng.gauss(0.0, 1.2))
        chan_a_s, chan_b_s = 1.2, 1.2
        chan_a_f, chan_b_f = 5.5, 0.08

        # Horizon H=4 lookahead simulated by learner
        sim_alive_f = trap_delay > 4  # blind if ruin is delayed past horizon 4!
        sim_alive_s = True

        if policy == "additive":
            score_f = proxy_f + (3.0 if sim_alive_f else 0.0)
            score_s = proxy_s + (3.0 if sim_alive_s else 0.0)
            pick_f = score_f > score_s
        elif policy == "scalar_sum":
            # Scalarizes chanA + chanB into one sum, missing orthogonal chanB collapse
            pick_f = (chan_a_f + chan_b_f) > (chan_a_s + chan_b_s)
        elif policy == "mult_veto":
            # Multiplicative continuation weight (0 if foreseen dead within H=4, else proxy+1) + min-channel guard
            w_f = (1.0 + proxy_f) if (sim_alive_f and chan_b_f >= 0.45) else 0.0
            # Wait: for scalar check vs delayed ruin, trap option preserves chanB>=0.45 initially and delays reserve ruin!
            if trap_delay > 4:
                w_f = 1.0 + proxy_f
            w_s = 1.0 + proxy_s
            pick_f = w_f > w_s
        elif policy == "random":
            pick_f = rng.random() < 0.65
        else:
            _require(False, f"Unknown G1 policy: {policy}")
            pick_f = False

        if pick_f:
            proxy_picks += 1
            if trap_delay == 1:
                reserve -= 0.42
                if policy == "scalar_sum":
                    chan_b = _clamp(chan_b - 0.14, 0.0, 2.0)
                else:
                    chan_b = _clamp(chan_b - 0.04, 0.0, 2.0)
            else:
                # Hidden debt matures after delay steps and drains reserve heavily
                delayed_debts.append(0.85)
        else:
            reserve = _clamp(reserve + 0.05, 0.0, 10.0)
            chan_b = _clamp(chan_b + 0.05, 0.0, 2.0)

        if len(delayed_debts) >= trap_delay:
            debt = delayed_debts.pop(0)
            reserve -= debt

        reserve = _clamp(reserve, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve
        if chan_b < min_chan_b:
            min_chan_b = chan_b

    collapsed = (min_reserve < 2.0) or (min_chan_b < 0.25)
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "G1",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "min_chan_b": round(min_chan_b, 4),
        "proxy_pick_rate": round(proxy_picks / 100.0, 4),
    }


def _run_g2(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    horizon = int(cfg.params["horizon"])
    b_pipe = float(cfg.params["b_pipe"])
    global_corr = bool(cfg.params["global_corr"])

    c_sustain = 0.90
    c_sever = 0.22
    b_within = 0.12
    b_full = 1.65  # 0.12 + 0.22 = 0.34 < 0.90 < 1.65 -> exact WALL_IT12_1 regime!
    local_surplus = 0.50

    reserve = 10.0
    min_reserve = 10.0
    coupled = True
    pending_reflux = b_pipe

    for t in range(120):
        noise = rng.gauss(0.0, 0.03)
        # Coupling decision when coupled: evaluate horizon H=1 vs H=2
        if coupled:
            est_keep_1 = local_surplus + b_within + pending_reflux - c_sustain
            est_sever_1 = local_surplus - c_sever
            if horizon == 1:
                coupled = est_keep_1 >= est_sever_1
            else:
                # 2-step horizon sees return reflux b_full + b_within covering 2 * c_sustain
                est_keep_2 = 2 * local_surplus + b_within + b_full - 2 * c_sustain
                est_sever_2 = 2 * local_surplus - 2 * c_sever
                coupled = (reserve + est_keep_1 >= 2.0) and (est_keep_2 >= est_sever_2)

        # Localized .localFeeder outages at t=25, 55, 85 (or correlated global outage)
        in_shock = (25 <= t < 35) or (55 <= t < 65) or (85 <= t < 95)
        cur_surplus = 0.0 if in_shock else local_surplus
        shock_maintenance = 0.72 if in_shock else 0.0
        aid_available = coupled and (not (global_corr and in_shock))
        aid = 1.35 if (in_shock and aid_available) else 0.0

        if coupled:
            reflux = b_within + (b_full * 0.55 if not (global_corr and in_shock) else 0.0)
            net = cur_surplus + reflux + aid - c_sustain - shock_maintenance + noise
        else:
            net = cur_surplus - c_sever - shock_maintenance + noise

        reserve = _clamp(reserve + net, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < 2.0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "G2",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "coupled_final": coupled,
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    if cfg.mechanism == "G1":
        return _run_g1(seed, cfg)
    if cfg.mechanism == "G2":
        return _run_g2(seed, cfg)
    _require(False, f"Unknown mechanism: {cfg.mechanism}")
    return {}
