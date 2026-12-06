#!/usr/bin/env python3
"""Pure-stdlib dynamical models for N8 (NS-06), N9 (NS-05), and N10 (NS-07).

AI-written (7 December 2026, Row NCD3).
Zero third-party packages, zero bare `assert` statements (`-B -O`-safe).
Normative value & phenomenal `qualia` are excluded as `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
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
    # N8 (NS-06): CLS, replay & SHY
    ArmConfig("N8_single_net_sequential_overwrite", "N8", 401, {"regime": "overwrite"}),
    ArmConfig("N8_cls_interleaved_anchored_replay", "N8", 402, {"regime": "cls_anchored"}),
    ArmConfig("N8_stale_unanchored_self_replay", "N8", 403, {"regime": "stale_self"}),
    ArmConfig("N8_single_net_external_interleaved", "N8", 404, {"regime": "external_interleaved"}),
    ArmConfig("N8_shy_pure_downscaling_no_rehearsal", "N8", 405, {"regime": "shy_downscale"}),
    # N9 (NS-05): PBWM & EVC
    ArmConfig("N9_pbwm_always_open_gate", "N9", 501, {"gate": "open", "effort": 0.35, "interference": 0.15}),
    ArmConfig("N9_pbwm_always_latched_gate", "N9", 502, {"gate": "latched", "effort": 0.35, "interference": 0.15}),
    ArmConfig("N9_pbwm_calibrated_evc_viable", "N9", 503, {"gate": "selective", "effort": 0.35, "interference": 0.15}),
    ArmConfig("N9_evc_max_effort_overcontrol", "N9", 504, {"gate": "selective", "effort": 1.00, "interference": 0.15}),
    ArmConfig("N9_continuous_interference_overload", "N9", 505, {"gate": "selective", "effort": 0.35, "interference": 0.85}),
    # N10 (NS-07): Interoceptive predictive allostasis & chronic wear
    ArmConfig("N10_reactive_homeostasis_lag", "N10", 601, {"mode": "reactive", "cue_thr": 0.45, "rest_rate": 0.32}),
    ArmConfig("N10_predictive_allostasis_duty_cycled", "N10", 602, {"mode": "predictive", "cue_thr": 0.45, "rest_rate": 0.32}),
    ArmConfig("N10_chronic_allostatic_overload", "N10", 603, {"mode": "overload", "cue_thr": 0.45, "rest_rate": 0.02}),
    ArmConfig("N10_hyper_anticipatory_false_alarms", "N10", 604, {"mode": "predictive", "cue_thr": 0.04, "rest_rate": 0.32}),
    ArmConfig("N10_unpredictable_white_noise_spike", "N10", 605, {"mode": "unpredictable", "cue_thr": 0.45, "rest_rate": 0.32}),
)


def _run_n8(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    regime = cfg.params["regime"]
    old_acc = 0.88
    new_acc = 0.12
    buf_drift = 0.05
    reserve = 10.0
    min_reserve = 10.0

    for t in range(140):
        noise = rng.gauss(0.0, 0.025)
        if t < 40:
            old_acc = _clamp(old_acc + 0.08 * (0.90 - old_acc) + noise, 0.0, 1.0)
        elif regime == "overwrite":
            old_acc = _clamp(old_acc * 0.90 - 0.015 + noise, 0.0, 1.0)
            new_acc = _clamp(new_acc + 0.12 * (0.88 - new_acc) + noise, 0.0, 1.0)
        elif regime in ("cls_anchored", "external_interleaved"):
            old_acc = _clamp(old_acc + 0.04 * (0.86 - old_acc) + noise, 0.0, 1.0)
            new_acc = _clamp(new_acc + 0.09 * (0.86 - new_acc) + noise, 0.0, 1.0)
        elif regime == "stale_self":
            buf_drift = _clamp(buf_drift * 1.035 + 0.012 + abs(noise), 0.0, 2.5)
            old_acc = _clamp(old_acc - 0.018 * buf_drift + noise, 0.0, 1.0)
            new_acc = _clamp(new_acc + 0.06 * (0.82 - new_acc) - 0.02 * buf_drift, 0.0, 1.0)
        elif regime == "shy_downscale":
            old_acc = _clamp(old_acc * 0.962 + noise, 0.0, 1.0)
            new_acc = _clamp(new_acc + 0.08 * (0.76 - new_acc) * 0.60 + noise, 0.0, 1.0)

        joint_err = max(0.0, 0.72 - old_acc) + (0.65 * max(0.0, 0.68 - new_acc) if t >= 55 else 0.0)
        draw = 0.48 * joint_err + (0.14 * buf_drift if regime == "stale_self" and t >= 40 else 0.0)
        reserve = _clamp(reserve + 0.08 - draw, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < 2.0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N8",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "final_old_acc": round(old_acc, 4),
        "final_new_acc": round(new_acc, 4),
    }


def _run_n9(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    gate = cfg.params["gate"]
    effort = cfg.params["effort"]
    interference = cfg.params["interference"]
    target = 0.80
    wm = 0.80
    reserve = 10.0
    min_reserve = 10.0
    err_sum = 0.0

    for t in range(140):
        if t in (40, 85):
            target = -target
        is_shift = t in (40, 85)
        distractor = -0.85 * target + rng.gauss(0.0, 0.06)

        if gate == "open":
            # Distractors freely overwrite WM on non-shift ticks
            wm = (target if is_shift else distractor) + rng.gauss(0.0, 0.05)
        elif gate == "latched":
            # Stays locked forever after t=0, ignoring rule switches
            wm = wm + rng.gauss(0.0, 0.03)
        elif gate == "selective":
            # Opens strictly on shift transients; interference corrupts continuous trace retention
            if is_shift:
                wm = target + rng.gauss(0.0, 0.05)
            wm = _clamp((1.0 - 0.14 * interference) * wm + 0.14 * interference * distractor + rng.gauss(0.0, 0.04), -1.2, 1.2)
            # Small EVC error-correction when effort suffices and interference is bounded
            if interference < 0.40:
                wm = _clamp(wm + 0.25 * (target - wm), -1.2, 1.2)

        track_err = abs(target - wm)
        err_sum += track_err
        effort_cost = 0.22 * (effort * effort)
        draw = 0.28 * track_err + effort_cost
        reserve = _clamp(reserve + 0.115 - draw, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < 2.0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N9",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "mean_track_err": round(err_sum / 140.0, 4),
    }


def _run_n10(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    mode = cfg.params["mode"]
    cue_thr = cfg.params["cue_thr"]
    rest_rate = cfg.params["rest_rate"]
    reserve = 10.0
    min_reserve = 10.0
    wear = 0.5
    max_wear = 0.5
    wear_cap = 5.0
    false_alarms = 0
    prep_timer = 0
    lag_debt = 0.0

    for t in range(150):
        noise = abs(rng.gauss(0.0, 0.085))
        phase = t % 20
        if mode == "unpredictable":
            # Random severe unanticipated shocks with no predictive advance cue
            cue = noise
            spike = 2.15 if (t >= 20 and rng.random() < 0.22) else 0.0
        else:
            cue = (0.75 if phase == 17 else 0.0) + noise
            spike = 2.15 if (t >= 18 and phase in (19, 0)) else 0.0

        mob_cost = 0.0
        if mode == "reactive":
            deficit = max(0.0, spike - 0.15) + 0.65 * lag_debt
            lag_debt = max(0.0, 0.70 * spike - 0.15)
            wear = _clamp(wear + 0.14 * deficit - 0.04, 0.0, 15.0)
            draw = 0.72 * deficit
        elif mode in ("predictive", "unpredictable"):
            if cue > cue_thr:
                prep_timer = 4
                mob_cost = 0.25
                if phase != 17:
                    false_alarms += 1
            prepared = 2.00 if prep_timer > 0 else 0.0
            if prep_timer > 0:
                prep_timer -= 1
            unmet = max(0.0, spike - prepared)
            wear = _clamp(
                wear + 0.18 * unmet + 0.03 * (1.0 if mob_cost > 0 else 0.0)
                - (rest_rate if spike == 0.0 and mob_cost == 0.0 else 0.0),
                0.0,
                15.0,
            )
            draw = 0.75 * unmet + mob_cost
        elif mode == "overload":
            # Chronic sympathetic activation without recovery clearance
            prepared = 1.20
            unmet = max(0.0, spike - prepared)
            wear = _clamp(wear + 0.085 - rest_rate + 0.08 * unmet, 0.0, 15.0)
            draw = 0.24 * unmet + 0.095 + 0.035 * max(0.0, wear - 3.0)
        else:
            _require(False, f"Unknown N10 mode: {mode}")
            draw = 0.0

        if wear > max_wear:
            max_wear = wear
        reserve = _clamp(reserve + 0.092 - draw, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = (min_reserve < 2.0) or (max_wear > wear_cap and reserve < 4.5)
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N10",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "max_wear": round(max_wear, 4),
        "final_wear": round(wear, 4),
        "false_alarms": false_alarms,
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    if cfg.mechanism == "N8":
        return _run_n8(seed, cfg)
    if cfg.mechanism == "N9":
        return _run_n9(seed, cfg)
    if cfg.mechanism == "N10":
        return _run_n10(seed, cfg)
    _require(False, f"Unknown mechanism: {cfg.mechanism}")
    return {}
