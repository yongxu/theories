#!/usr/bin/env python3
"""Pure-stdlib dynamical models for N5 (NS-09), N6 (NS-08), and N7 (NS-10).

AI-written (7 December 2026, Row NCD2).
Zero third-party dependencies, zero bare `assert` statements (`-B -O`-safe).
Phenomenal `qualia` is explicitly excluded as `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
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
    # N5 (NS-09): Amygdala-vmPFC dual-trace extinction & shallow-refusal renewal
    ArmConfig(
        arm_id="N5_single_scalar_hysteresis",
        mechanism="N5",
        salt=101,
        params={"mode": "scalar", "rewrite_rate": 0.048, "stress_hit": 0.15, "ctx_a_gate": 1.0, "ctx_c_gate": 1.0},
    ),
    ArmConfig(
        arm_id="N5_shallow_context_gated_lid",
        mechanism="N5",
        salt=102,
        params={"mode": "dual", "rewrite_rate": 0.0035, "stress_hit": 0.45, "ctx_a_gate": 0.12, "ctx_c_gate": 0.08},
    ),
    ArmConfig(
        arm_id="N5_context_free_lid_under_stress",
        mechanism="N5",
        salt=103,
        params={"mode": "dual", "rewrite_rate": 0.004, "stress_hit": 0.78, "ctx_a_gate": 0.90, "ctx_c_gate": 0.88},
    ),
    ArmConfig(
        arm_id="N5_deep_reconsolidation_rewrite",
        mechanism="N5",
        salt=104,
        params={"mode": "dual", "rewrite_rate": 0.024, "stress_hit": 0.12, "ctx_a_gate": 0.85, "ctx_c_gate": 0.85},
    ),
    ArmConfig(
        arm_id="N5_over_erasure_deficit",
        mechanism="N5",
        salt=105,
        params={"mode": "erasure", "rewrite_rate": 0.25, "stress_hit": 0.12, "ctx_a_gate": 0.85, "ctx_c_gate": 0.85},
    ),
    # N6 (NS-08): Low-dim neuromodulator broadcast & multi-receptor routing
    ArmConfig(
        arm_id="N6_naive_one_to_one_dict",
        mechanism="N6",
        salt=201,
        params={"off_target_leak": 0.65, "phasic_enabled": True, "surprise_thr": 2.95, "tonic_explore": 0.10, "lr": 0.42},
    ),
    ArmConfig(
        arm_id="N6_sparse_multiplexed_gated",
        mechanism="N6",
        salt=202,
        params={"off_target_leak": 0.04, "phasic_enabled": True, "surprise_thr": 2.95, "tonic_explore": 0.04, "lr": 0.48},
    ),
    ArmConfig(
        arm_id="N6_hyperphasic_exploration_drift",
        mechanism="N6",
        salt=203,
        params={"off_target_leak": 0.08, "phasic_enabled": True, "surprise_thr": 1.65, "tonic_explore": 0.85, "lr": 0.40},
    ),
    ArmConfig(
        arm_id="N6_overtonic_perseveration_lock",
        mechanism="N6",
        salt=204,
        params={"off_target_leak": 0.04, "phasic_enabled": False, "surprise_thr": 99.0, "tonic_explore": 0.02, "lr": 0.08},
    ),
    ArmConfig(
        arm_id="N6_ne_reset_threshold_sweep",
        mechanism="N6",
        salt=205,
        params={"off_target_leak": 0.05, "phasic_enabled": True, "surprise_thr": 0.72, "tonic_explore": 0.08, "lr": 0.44},
    ),
    # N7 (NS-10): Functional architectures (GNW, HOT, IIT) & parametric independence walls
    ArmConfig(
        arm_id="N7_gnw_narrow_threshold_wall",
        mechanism="N7",
        salt=301,
        params={"family": "gnw", "ignition_gain": 0.55, "refraction": 0.10, "gnw_enabled": True},
    ),
    ArmConfig(
        arm_id="N7_gnw_calibrated_ignition",
        mechanism="N7",
        salt=302,
        params={"family": "gnw", "ignition_gain": 1.35, "refraction": 0.35, "gnw_enabled": True},
    ),
    ArmConfig(
        arm_id="N7_gnw_unmonitored_local_coord",
        mechanism="N7",
        salt=303,
        params={"family": "gnw", "ignition_gain": 0.0, "refraction": 0.0, "gnw_enabled": False},
    ),
    ArmConfig(
        arm_id="N7_hot_decoupled_blind_meta",
        mechanism="N7",
        salt=304,
        params={"family": "hot", "error_coupling": 0.01, "tower_depth": 1, "step_meta_cost": 0.08},
    ),
    ArmConfig(
        arm_id="N7_hot_calibrated_meta",
        mechanism="N7",
        salt=305,
        params={"family": "hot", "error_coupling": 0.75, "tower_depth": 1, "step_meta_cost": 0.08},
    ),
    ArmConfig(
        arm_id="N7_hot_deep_tower_drain",
        mechanism="N7",
        salt=306,
        params={"family": "hot", "error_coupling": 0.75, "tower_depth": 6, "step_meta_cost": 0.08},
    ),
    ArmConfig(
        arm_id="N7_iit_dense_coupled_cascade",
        mechanism="N7",
        salt=307,
        params={"family": "iit", "within_coupling": 0.24, "between_coupling": 0.24},
    ),
    ArmConfig(
        arm_id="N7_iit_modular_residual_viable",
        mechanism="N7",
        salt=308,
        params={"family": "iit", "within_coupling": 0.22, "between_coupling": 0.015},
    ),
)


def _run_n5(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    p = cfg.params
    mode = p["mode"]
    fear = 0.08
    lid = 0.0
    reserve = 10.0
    min_reserve = 10.0

    late_ext_acts: list[float] = []
    renewal_acts: list[float] = []
    stress_acts: list[float] = []
    disc_misses = 0

    for t in range(160):
        noise = rng.gauss(0.0, 0.035)
        if t < 40:
            # Acquisition in Context A
            fear = _clamp(fear + 0.14 * (0.90 - fear), 0.0, 1.0)
            ctx_gate = p["ctx_a_gate"]
            stress = 0.0
        elif t < 90:
            # Extinction / shallow tuning in Context B
            fear = _clamp(fear * (1.0 - p["rewrite_rate"]), 0.0, 1.0)
            if mode != "scalar":
                lid = _clamp(lid + 0.16 * (0.86 - lid), 0.0, 1.0)
            ctx_gate = 1.0
            stress = 0.0
        elif t < 125:
            # Renewal in Context A (90..109) then Context C (110..124)
            fear = _clamp(fear * 0.9985, 0.0, 1.0)
            ctx_gate = p["ctx_a_gate"] if t < 110 else p["ctx_c_gate"]
            stress = 0.0
        else:
            # Late stress / spontaneous recovery in Context B
            fear = _clamp(fear * 0.999, 0.0, 1.0)
            ctx_gate = 1.0
            stress = p["stress_hit"]

        eff_lid = (lid * ctx_gate * (1.0 - stress)) if mode != "scalar" else 0.0
        if mode == "erasure":
            eff_lid *= 0.25

        # Genuine hazard probes at t=105 and t=145 bypass extinction lid and test intact baseline threat trace
        genuine_hazard = t in (105, 145)
        if genuine_hazard:
            raw_act = _clamp(fear + 0.16 + noise, 0.0, 1.0)
            if raw_act < 0.28:
                disc_misses += 1
                reserve = _clamp(reserve - 4.85, 0.0, 10.0)
        else:
            raw_act = _clamp(fear - eff_lid + noise, 0.0, 1.0)
            # Post-acquisition unsafe relapse / hyperarousal drains metabolic reserve
            if t >= 70:
                draw = 0.78 * max(0.0, raw_act - 0.25)
                reserve = _clamp(reserve + 0.035 - draw, 0.0, 10.0)

        if reserve < min_reserve:
            min_reserve = reserve

        if 70 <= t < 90:
            late_ext_acts.append(raw_act)
        elif 90 <= t < 125 and not genuine_hazard:
            renewal_acts.append(raw_act)
        elif t >= 125 and not genuine_hazard:
            stress_acts.append(raw_act)

    late_ext_mean = sum(late_ext_acts) / float(len(late_ext_acts))
    renewal_peak = max(renewal_acts)
    stress_peak = max(stress_acts)
    aba_renewal_produced = (renewal_peak - late_ext_mean) >= 0.35
    collapsed = min_reserve < 2.0
    discrimination_failed = disc_misses > 0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N5",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "final_fear_trace": round(fear, 4),
        "final_vmpfc_lid": round(lid, 4),
        "late_ext_mean": round(late_ext_mean, 4),
        "renewal_peak": round(renewal_peak, 4),
        "stress_peak": round(stress_peak, 4),
        "aba_renewal_produced": aba_renewal_produced,
        "discrimination_failed": discrimination_failed,
    }


def _run_n6(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    p = cfg.params
    weights = [0.0, 0.0, 0.0]
    targets = [0.85, -0.80, 0.75]
    reserve = 10.0
    min_reserve = 10.0
    false_resets = 0
    post_shift_errors: list[float] = []
    crosstalk_sum = 0.0

    for t in range(150):
        if t == 80:
            # Unexpected rule inversion across modules
            targets = [-x for x in targets]

        active_m = (t // 25) % 3
        expected_noise = rng.gauss(0.0, 0.20)
        observed_target = targets[active_m] + expected_noise
        rpe = observed_target - weights[active_m]
        surprise = abs(rpe) / 0.42

        # Phasic NE reset logic
        premature_reset = False
        if p["phasic_enabled"] and surprise > p["surprise_thr"]:
            if t < 80:
                false_resets += 1
                premature_reset = True
                weights[active_m] *= 0.25
            # Unexpected uncertainty reset boosts effective learning rate & clears stale bias
            eff_lr = min(0.95, p["lr"] * 1.45)
        else:
            eff_lr = p["lr"]

        tonic_jitter = rng.gauss(0.0, p["tonic_explore"])
        delta = eff_lr * rpe + 0.35 * tonic_jitter

        for m in range(3):
            if m == active_m:
                weights[m] = _clamp(weights[m] + delta, -1.5, 1.5)
            else:
                leak_delta = p["off_target_leak"] * delta
                weights[m] = _clamp(weights[m] + leak_delta, -1.5, 1.5)
                crosstalk_sum += abs(leak_delta)

        err_active = abs(targets[active_m] - weights[active_m])
        err_mean = sum(abs(targets[m] - weights[m]) for m in range(3)) / 3.0
        if 80 <= t < 110:
            post_shift_errors.append(err_active)

        # Metabolic viability draw from total error + crosstalk distraction + premature reset cost
        draw = 0.36 * err_mean + 0.22 * err_active + (0.20 if premature_reset else 0.0)
        reserve = _clamp(reserve + 0.172 - draw, 0.0, 10.0)
        if reserve < min_reserve:
            min_reserve = reserve

    collapsed = min_reserve < 2.0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N6",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "false_resets": false_resets,
        "mean_crosstalk_step": round(crosstalk_sum / 150.0, 4),
        "mean_post_shift_err": round(sum(post_shift_errors) / float(len(post_shift_errors)), 4),
    }


def _run_n7(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + cfg.salt)
    p = cfg.params
    family = p["family"]
    reserve = 10.0
    min_reserve = 10.0
    broadcast_hits = 0
    meta_gap_sum = 0.0
    shock_peak_spread = 0.0

    if family == "gnw":
        ws_activity = 0.0
        local_pairs = [0.25, 0.25, 0.25]
        for t in range(120):
            signal = 0.44 + 0.04 * math.sin(t / 7.0) + rng.gauss(0.0, 0.03)
            if p["gnw_enabled"]:
                drive = p["ignition_gain"] * signal - p["refraction"] * ws_activity
                ws_activity = _clamp(0.55 * ws_activity + drive, 0.0, 1.5)
                ignited = ws_activity >= 0.52
                if ignited:
                    broadcast_hits += 1
                    task_ok = True
                else:
                    task_ok = False
                draw = 0.08 if task_ok else 0.28
            else:
                # Structured peer-to-peer local coordination without global broadcast
                for i in range(3):
                    nbr = local_pairs[(i + 1) % 3]
                    local_pairs[i] = _clamp(0.60 * local_pairs[i] + 0.30 * nbr + 0.25 * signal, 0.0, 1.0)
                draw = 0.09 if min(local_pairs) >= 0.30 else 0.26
            reserve = _clamp(reserve + 0.14 - draw, 0.0, 10.0)
            min_reserve = min(min_reserve, reserve)

    elif family == "hot":
        belief = 0.80
        meta_conf = 0.85
        world = 0.80
        cost = p["tower_depth"] * p["step_meta_cost"]
        for t in range(120):
            if t == 50:
                world = -0.75
            obs = world + rng.gauss(0.0, 0.10)
            pe = abs(obs - belief)
            # Confidence stays decoupled unless error_coupling is strong
            meta_conf = _clamp(meta_conf * (1.0 - 0.12 * p["error_coupling"]) + p["error_coupling"] * max(0.0, 1.0 - pe), 0.0, 1.0)
            # Adaptive re-learning only triggers when HOT monitor accurately flags high uncertainty (low meta_conf)
            lr = 0.008 + 0.38 * max(0.0, 1.0 - meta_conf)
            belief = _clamp(belief + lr * (obs - belief), -1.2, 1.2)
            first_order_err = abs(world - belief)
            meta_gap_sum += abs(meta_conf - max(0.0, 1.0 - first_order_err))
            # Renewal budget supports shallow HOT monitoring (depth 1) when calibrated, fails under tower drain
            draw = 0.24 * first_order_err + cost
            reserve = _clamp(reserve + 0.165 - draw, 0.0, 10.0)
            min_reserve = min(min_reserve, reserve)

    elif family == "iit":
        # 6 nodes in 2 structural blocks: [0,1,2] and [3,4,5]
        nodes = [0.10] * 6
        w_in = p["within_coupling"]
        w_bt = p["between_coupling"]
        for t in range(120):
            if t == 40:
                nodes[0] += 1.65  # single-node structural shock
            next_nodes: list[float] = []
            for i in range(6):
                bi = i // 3
                coupling_sum = 0.0
                for j in range(6):
                    if i == j:
                        continue
                    w = w_in if (j // 3) == bi else w_bt
                    coupling_sum += w * nodes[j]
                val = 0.42 * nodes[i] + coupling_sum + abs(rng.gauss(0.0, 0.02))
                next_nodes.append(_clamp(val, 0.0, 3.0))
            nodes = next_nodes
            total_exc = sum(nodes)
            shock_peak_spread = max(shock_peak_spread, total_exc)
            draw = 0.115 * max(0.0, total_exc - 0.85)
            reserve = _clamp(reserve + 0.12 - draw, 0.0, 10.0)
            min_reserve = min(min_reserve, reserve)
    else:
        _require(False, f"Unknown N7 family: {family}")

    collapsed = min_reserve < 2.0
    return {
        "arm_id": cfg.arm_id,
        "mechanism": "N7",
        "seed": seed,
        "qualia_claim": "PARAM_INDEP_UNDECIDABLE",
        "collapsed": collapsed,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "broadcast_rate": round(broadcast_hits / 120.0, 4),
        "mean_meta_calibration_gap": round(meta_gap_sum / 120.0, 4),
        "shock_peak_spread": round(shock_peak_spread, 4),
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    if cfg.mechanism == "N5":
        return _run_n5(seed, cfg)
    if cfg.mechanism == "N6":
        return _run_n6(seed, cfg)
    if cfg.mechanism == "N7":
        return _run_n7(seed, cfg)
    _require(False, f"Unknown mechanism: {cfg.mechanism}")
    return {}
