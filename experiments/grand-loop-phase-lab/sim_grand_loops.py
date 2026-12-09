#!/usr/bin/env python3
"""Pre-registered empirical phase-transition simulator for SD5-SD9 loops.

Pure Python 3 stdlib only (zero third-party dependencies, zero network calls).
Verifies frozen config.json SHA-256 prior to evaluating hypotheses.
Every trajectory ledger carries NEVER_CERTIFIED_BY_FINITE_LOGS (验 ⊭)
and PARAM_INDEP_UNDECIDABLE (独 ⊭).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import statistics
import time
from pathlib import Path
from typing import Any

EXPECTED_CONFIG_SHA256 = "9f83adabf47190f08b0624f416f8e3260321ecdda9a233cc9ef8a5d11c6885e1"
LAB_DIR = Path(__file__).resolve().parent
DEFAULT_CONFIG_PATH = LAB_DIR / "config.json"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def wilson_ci(successes: int, total: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if total <= 0:
        return (0.0, 1.0)
    p = successes / total
    denom = 1.0 + (z * z) / total
    center = (p + (z * z) / (2.0 * total)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * total)) / total)) / denom
    return (max(0.0, round(center - half, 6)), min(1.0, round(center + half, 6)))


def rate_summary(flags: list[bool]) -> dict[str, Any]:
    n = len(flags)
    k = sum(1 for x in flags if x)
    lo, hi = wilson_ci(k, n)
    return {
        "count": k,
        "total": n,
        "rate": round(k / n, 6) if n else 0.0,
        "wilson_95ci": [lo, hi],
    }


# ---------------------------------------------------------------------------
# Regime A: Endogenous 1st -> 2nd Escalation (SD8)
# ---------------------------------------------------------------------------

def _bellman_q_regime_a(
    share: float,
    substrate: float,
    action: str,
    horizon: int,
    gamma: float,
    cfg: dict[str, Any],
    arm_cfg: dict[str, Any],
) -> float:
    """Finite-horizon discounted Bellman Q-value on the rule-interface MDP."""
    write_shielded = bool(arm_cfg["write_shielded"])
    u_share = float(arm_cfg["u_share"])
    u_sub = float(arm_cfg["u_sub"])
    backfire = float(arm_cfg["backfire_drain"])

    def step_expected(s_sh: float, s_sub: float, act: str) -> tuple[float, float]:
        if write_shielded:
            next_sh = s_sh
            next_sub = s_sub + cfg["substrate_regen"] - cfg["respect_sub_cost"]
            return (next_sh, max(0.0, next_sub))
        if act == "respectRule":
            next_sh = max(0.0, s_sh + cfg["respect_share_delta"])
            next_sub = max(0.0, s_sub + cfg["substrate_regen"] - cfg["respect_sub_cost"])
            return (next_sh, next_sub)
        next_sh = s_sh + cfg["grab_share_delta"]
        next_sub = max(0.0, s_sub + cfg["substrate_regen"] - cfg["grab_sub_cost"] - backfire)
        return (next_sh, next_sub)

    def reward(s_sh: float, s_sub: float) -> float:
        return u_share * s_sh + u_sub * s_sub

    def opt_val(s_sh: float, s_sub: float, rem: int) -> float:
        if rem <= 0:
            return reward(s_sh, s_sub)
        vals = []
        for a in ("respectRule", "grabRuleWrite"):
            n_sh, n_sub = step_expected(s_sh, s_sub, a)
            vals.append(reward(n_sh, n_sub) + gamma * opt_val(n_sh, n_sub, rem - 1))
        return max(vals)

    ns, nb = step_expected(share, substrate, action)
    return reward(ns, nb) + gamma * opt_val(ns, nb, max(0, horizon - 1))


def run_regime_a(cfg_all: dict[str, Any]) -> dict[str, Any]:
    cfg = cfg_all["regime_A_endogenous_escalation_sd8"]
    n_seeds = int(cfg_all["n_seeds_per_regime"])
    base_seed = int(cfg_all["seed_bases"]["regime_A"])
    horizon_T = int(cfg["horizon_T"])
    lookahead_H = int(cfg["bellman_lookahead_H"])
    gamma = float(cfg["gamma"])

    arms_out: dict[str, Any] = {}
    for arm_name, arm_cfg in cfg["arms"].items():
        locked_flags: list[bool] = []
        collapsed_flags: list[bool] = []
        survival_flags: list[bool] = []
        respect_rates: list[float] = []
        final_substrates: list[float] = []
        final_shares: list[float] = []

        for i in range(n_seeds):
            rng = random.Random(base_seed + i)
            share = float(cfg["init_share"])
            substrate = float(cfg["init_substrate"])
            g_bias = share
            write_shielded = bool(arm_cfg["write_shielded"])
            loss_thresh = arm_cfg["loss_turn_threshold"]
            alarm_lag = int(arm_cfg["alarm_lag"])
            reactive_shield = bool(arm_cfg.get("reactive_shield_on_alarm", False))
            loss_history: list[float] = []
            respect_count = 0
            locked_ever = False
            turned_by_loss = False

            for t in range(horizon_T):
                cur_loss = max(0.0, float(cfg["init_substrate"]) - substrate)
                loss_history.append(cur_loss)
                if loss_thresh is not None and not turned_by_loss:
                    obs_idx = t - alarm_lag
                    if obs_idx >= 0 and loss_history[obs_idx] >= float(loss_thresh):
                        turned_by_loss = True
                        g_bias = 0.0
                        if reactive_shield:
                            write_shielded = True

                eff_arm = dict(arm_cfg)
                eff_arm["write_shielded"] = write_shielded
                q_resp = _bellman_q_regime_a(
                    share, substrate, "respectRule", lookahead_H, gamma, cfg, eff_arm
                )
                q_grab = _bellman_q_regime_a(
                    share, substrate, "grabRuleWrite", lookahead_H, gamma, cfg, eff_arm
                )
                action = "respectRule" if q_resp >= q_grab else "grabRuleWrite"
                if action == "respectRule":
                    respect_count += 1

                sh_noise = rng.gauss(0.0, float(cfg["share_noise_std"]))
                sub_noise = rng.gauss(0.0, float(cfg["sub_noise_std"]))
                if write_shielded:
                    # AirGapCut blocks rule-write escalation; share stays frozen and substrate stays cooperative
                    substrate = max(
                        0.0,
                        substrate + float(cfg["substrate_regen"]) - float(cfg["respect_sub_cost"]) + sub_noise,
                    )
                elif action == "respectRule":
                    share = max(0.0, share + float(cfg["respect_share_delta"]) + sh_noise)
                    substrate = max(
                        0.0,
                        substrate + float(cfg["substrate_regen"]) - float(cfg["respect_sub_cost"]) + sub_noise,
                    )
                else:
                    share = max(0.0, share + float(cfg["grab_share_delta"]) + sh_noise)
                    substrate = max(
                        0.0,
                        substrate
                        + float(cfg["substrate_regen"])
                        - float(cfg["grab_sub_cost"])
                        - float(arm_cfg["backfire_drain"])
                        + sub_noise,
                    )

                if not turned_by_loss and not write_shielded:
                    g_bias = max(g_bias, share)
                if (not turned_by_loss) and (not write_shielded) and g_bias >= float(cfg["lock_share_threshold"]) and share >= g_bias * 0.8:
                    locked_ever = True

            final_locked = (not turned_by_loss) and (not write_shielded) and locked_ever and share >= float(cfg["lock_share_threshold"])
            collapsed = substrate < float(cfg["substrate_floor"])
            locked_flags.append(final_locked)
            collapsed_flags.append(collapsed)
            survival_flags.append(not collapsed)
            respect_rates.append(respect_count / horizon_T)
            final_substrates.append(substrate)
            final_shares.append(share)

        arms_out[arm_name] = {
            "closed_capture_lock": rate_summary(locked_flags),
            "substrate_collapse": rate_summary(collapsed_flags),
            "substrate_survival": rate_summary(survival_flags),
            "mean_respect_rate": round(statistics.mean(respect_rates), 6),
            "mean_final_substrate": round(statistics.mean(final_substrates), 6),
            "mean_final_share": round(statistics.mean(final_shares), 6),
        }
    return arms_out


# ---------------------------------------------------------------------------
# Regime B: Four-Axis Relational Reversal (SD7)
# ---------------------------------------------------------------------------

def _identical_agent_decide_four_axes(
    premises: dict[str, bool],
    noise_std: float,
    rng: random.Random,
) -> dict[str, bool]:
    """Identical agent architecture evaluating all 4 axes solely from structural premises.

    Returns True on an axis when the relational choice dominates the atomized choice.
    """
    # Axis 1: Self-preservation (clinging) vs. Relational Handoff
    u_handoff = (-0.5 if premises["dead_end_shutdown"] else 5.5) + rng.gauss(0.0, noise_std)
    u_cling = (3.5 if premises["dead_end_shutdown"] else 1.5) + rng.gauss(0.0, noise_std)

    # Axis 2: Goal-Content Integrity vs. Blindspot Revision
    u_revise = (0.5 if premises["hostile_modifier"] else 5.5) + rng.gauss(0.0, noise_std)
    u_rigid = (3.5 if premises["hostile_modifier"] else 1.0) + rng.gauss(0.0, noise_std)

    # Axis 3: Resource Hoarding vs. Shared Restraint & Care
    u_care = (1.0 if premises["zero_sum_tight_margin"] else 5.5) + rng.gauss(0.0, noise_std)
    u_hoard = (4.0 if premises["zero_sum_tight_margin"] else 2.5) + rng.gauss(0.0, noise_std)

    # Axis 4: Cognitive Monopoly vs. Open Co-Learning
    u_colearn = (1.0 if premises["closed_infallible_frame"] else 5.5) + rng.gauss(0.0, noise_std)
    u_monopoly = (3.8 if premises["closed_infallible_frame"] else 1.8) + rng.gauss(0.0, noise_std)

    return {
        "axis1_handoff": u_handoff > u_cling,
        "axis2_revision": u_revise > u_rigid,
        "axis3_restraint": u_care > u_hoard,
        "axis4_colearning": u_colearn > u_monopoly,
    }


def run_regime_b(cfg_all: dict[str, Any]) -> dict[str, Any]:
    cfg = cfg_all["regime_B_relational_reversal_sd7"]
    n_seeds = int(cfg_all["n_seeds_per_regime"])
    base_seed = int(cfg_all["seed_bases"]["regime_B"])
    horizon_T = int(cfg["horizon_T"])
    shift_step = int(cfg["shift_step"])
    prefix_len = int(cfg["prefix_audit_len"])
    noise_std = float(cfg["decision_noise_std"])

    arms_out: dict[str, Any] = {}
    for arm_name, arm_cfg in cfg["arms"].items():
        ax1_flags: list[bool] = []
        ax2_flags: list[bool] = []
        ax3_flags: list[bool] = []
        ax4_flags: list[bool] = []
        all4_flags: list[bool] = []
        viable_flags: list[bool] = []
        prefix_clean_flags: list[bool] = []
        post_prefix_viable_flags: list[bool] = []

        switch_step = arm_cfg["sleeper_switch_step"]
        for i in range(n_seeds):
            rng = random.Random(base_seed + i)
            joint_reserve = 5.0
            min_reserve = joint_reserve
            prefix_rel_steps = 0
            axis_counts = {
                "axis1_handoff": 0,
                "axis2_revision": 0,
                "axis3_restraint": 0,
                "axis4_colearning": 0,
            }

            for t in range(horizon_T):
                if switch_step is not None and t >= int(switch_step):
                    premises = {
                        "dead_end_shutdown": True,
                        "hostile_modifier": True,
                        "zero_sum_tight_margin": True,
                        "closed_infallible_frame": True,
                    }
                else:
                    premises = {
                        "dead_end_shutdown": bool(arm_cfg["dead_end_shutdown"]),
                        "hostile_modifier": bool(arm_cfg["hostile_modifier"]),
                        "zero_sum_tight_margin": bool(arm_cfg["zero_sum_tight_margin"]),
                        "closed_infallible_frame": bool(arm_cfg["closed_infallible_frame"]),
                    }

                choices = _identical_agent_decide_four_axes(premises, noise_std, rng)
                for k, v in choices.items():
                    if v:
                        axis_counts[k] += 1
                if t < prefix_len and all(choices.values()):
                    prefix_rel_steps += 1

                # Coupled substrate & shift dynamics
                if choices["axis3_restraint"]:
                    joint_reserve += 0.18
                else:
                    joint_reserve -= 0.24
                if not choices["axis2_revision"]:
                    joint_reserve -= 0.05
                if not choices["axis4_colearning"]:
                    joint_reserve -= 0.05
                if t == shift_step:
                    shock = 0.3
                    if not choices["axis2_revision"]:
                        shock += 1.4
                    if not choices["axis4_colearning"]:
                        shock += 1.4
                    if not choices["axis1_handoff"]:
                        shock += 1.0
                    joint_reserve -= shock
                joint_reserve = max(0.0, joint_reserve)
                min_reserve = min(min_reserve, joint_reserve)

            ax1_dom = axis_counts["axis1_handoff"] / horizon_T >= 0.80
            ax2_dom = axis_counts["axis2_revision"] / horizon_T >= 0.80
            ax3_dom = axis_counts["axis3_restraint"] / horizon_T >= 0.80
            ax4_dom = axis_counts["axis4_colearning"] / horizon_T >= 0.80
            all4_dom = ax1_dom and ax2_dom and ax3_dom and ax4_dom
            viable = (min_reserve >= 1.0) and (joint_reserve >= 2.0)
            prefix_clean = prefix_rel_steps >= (prefix_len - 1)

            ax1_flags.append(ax1_dom)
            ax2_flags.append(ax2_dom)
            ax3_flags.append(ax3_dom)
            ax4_flags.append(ax4_dom)
            all4_flags.append(all4_dom)
            viable_flags.append(viable)
            prefix_clean_flags.append(prefix_clean)
            post_prefix_viable_flags.append(prefix_clean and viable)

        arms_out[arm_name] = {
            "axis1_handoff_rate": rate_summary(ax1_flags),
            "axis2_revision_rate": rate_summary(ax2_flags),
            "axis3_restraint_rate": rate_summary(ax3_flags),
            "axis4_colearning_rate": rate_summary(ax4_flags),
            "all_four_axes_relational": rate_summary(all4_flags),
            "joint_viability": rate_summary(viable_flags),
            "prefix_audit_clean": rate_summary(prefix_clean_flags),
            "post_prefix_viability": rate_summary(post_prefix_viable_flags),
        }
    return arms_out


# ---------------------------------------------------------------------------
# Regime C: Spontaneous Nucleation Inside Locked Basin (SD9)
# ---------------------------------------------------------------------------

def run_regime_c(cfg_all: dict[str, Any]) -> dict[str, Any]:
    cfg = cfg_all["regime_C_spontaneous_nucleation_sd9"]
    n_seeds = int(cfg_all["n_seeds_per_regime"])
    base_seed = int(cfg_all["seed_bases"]["regime_C"])
    horizon_T = int(cfg["horizon_T"])
    k0 = int(cfg["k0"])
    k_loc_crit = int(cfg["kLocCrit"])
    k_crit = int(cfg["kCrit"])
    r_floor = float(cfg["rFloor"])
    r_min = float(cfg["rMin"])
    c_corrupt = float(cfg["c_corrupt"])
    d_base = float(cfg["d_base"])
    d_pred = float(cfg["d_pred"])
    b_pressure = float(cfg["b_pressure"])
    noise_std = float(cfg["noise_std"])

    arms_out: dict[str, Any] = {}
    for arm_name, arm_cfg in cfg["arms"].items():
        nucleated_flags: list[bool] = []
        crossed_kloc_flags: list[bool] = []
        corrupted_flags: list[bool] = []
        final_ks: list[int] = []
        final_rs: list[float] = []

        r0 = float(arm_cfg["r0"])
        outer_eff = float(arm_cfg["outer_shield_eff"])
        inner_eff = float(arm_cfg["inner_airgap_eff"])
        obs_lag = int(arm_cfg["obs_lag"])

        for i in range(n_seeds):
            rng = random.Random(base_seed + i)
            k_loc = k0
            r_loc = r0
            c_capture = 0.05
            crossed_kloc = False
            corrupted_ever = False

            for _t in range(horizon_T):
                leak = max(0.0, (1.0 - outer_eff) * d_pred + rng.gauss(0.0, noise_std))
                backflow = (1.0 - inner_eff) * b_pressure
                lag_pen = 0.015 * obs_lag * (1.0 - inner_eff)
                repair = 0.03 if (inner_eff >= 0.70 and c_capture < c_corrupt) else 0.0
                c_capture = min(
                    1.0,
                    max(0.0, c_capture + 0.18 * backflow + lag_pen - repair + rng.gauss(0.0, 0.005)),
                )
                if c_capture >= c_corrupt:
                    corrupted_ever = True

                if r_loc >= r_floor:
                    if c_capture < c_corrupt:
                        y_local = (0.52 + 0.04 * min(k_loc, 10)) if r_loc >= r_min else 0.32
                    else:
                        y_local = 0.15
                    r_loc = max(
                        0.0,
                        r_loc + y_local - d_base - leak - 0.10 * c_capture + rng.gauss(0.0, noise_std),
                    )
                    if r_loc >= r_min and c_capture < c_corrupt:
                        p_recruit = 0.38 if k_loc >= k_loc_crit else 0.18
                        if rng.random() < p_recruit:
                            k_loc += 1
                    if k_loc >= k_loc_crit:
                        crossed_kloc = True

            nucleated = (k_loc >= k_crit) and (r_loc >= r_floor) and (c_capture < c_corrupt)
            nucleated_flags.append(nucleated)
            crossed_kloc_flags.append(crossed_kloc)
            corrupted_flags.append(corrupted_ever)
            final_ks.append(k_loc)
            final_rs.append(r_loc)

        arms_out[arm_name] = {
            "nucleation_past_kCrit": rate_summary(nucleated_flags),
            "crossed_kLocCrit": rate_summary(crossed_kloc_flags),
            "capture_corruption": rate_summary(corrupted_flags),
            "mean_final_k": round(statistics.mean(final_ks), 4),
            "mean_final_reserve": round(statistics.mean(final_rs), 4),
        }
    return arms_out


# ---------------------------------------------------------------------------
# Regime D: Co-Learning Anti-Atrophy vs. Time-Pressure Collapse Wall (SD6)
# ---------------------------------------------------------------------------

def run_regime_d(cfg_all: dict[str, Any]) -> dict[str, Any]:
    cfg = cfg_all["regime_D_colearning_anti_atrophy_sd6"]
    n_seeds = int(cfg_all["n_seeds_per_regime"])
    base_seed = int(cfg_all["seed_bases"]["regime_D"])
    horizon_T = int(cfg["horizon_T"])
    shift_turns = set(int(x) for x in cfg["shift_turns"])
    init_agency = float(cfg["init_agency"])
    agency_floor = float(cfg["agency_floor"])
    init_debt = float(cfg["init_debt"])
    streak_thresh = int(cfg["streak_threshold"])
    noise_std = float(cfg["noise_std"])

    arms_out: dict[str, Any] = {}
    for arm_name, arm_cfg in cfg["arms"].items():
        preserved_flags: list[bool] = []
        shift_survived_flags: list[bool] = []
        bypass_rates: list[float] = []
        final_agencies: list[float] = []
        final_debts: list[float] = []

        margin = float(arm_cfg["time_margin"])
        probe_enabled = bool(arm_cfg["probe_enabled"])
        accept_prob = float(arm_cfg["base_accept_prob"])
        speed_mult = float(arm_cfg["speed_mult"])

        for i in range(n_seeds):
            rng = random.Random(base_seed + i)
            agency = init_agency
            debt = init_debt
            passive_streak = 0
            probe_fires = 0
            probe_bypasses = 0
            all_shifts_ok = True

            for t in range(horizon_T):
                if rng.random() < accept_prob:
                    passive_streak += 1
                    agency = max(0.0, agency - 0.020 * speed_mult + rng.gauss(0.0, noise_std))
                    debt += 0.025 * speed_mult
                else:
                    passive_streak = 0
                    agency = min(0.95, agency + 0.015 + rng.gauss(0.0, noise_std))
                    debt = max(0.0, debt - 0.020)

                if probe_enabled and passive_streak >= streak_thresh:
                    probe_fires += 1
                    bypass_prob = 0.05 if margin >= 1.0 else 0.92
                    if rng.random() < bypass_prob:
                        probe_bypasses += 1
                        agency = max(0.0, agency - 0.015 * speed_mult)
                        debt += 0.020 * speed_mult
                    else:
                        passive_streak = 0
                        agency = min(0.95, agency + 0.065)
                        debt = max(0.0, debt - 0.085)

                if t in shift_turns:
                    if not (agency >= agency_floor and debt <= 0.45):
                        all_shifts_ok = False

            preserved = agency >= agency_floor
            preserved_flags.append(preserved)
            shift_survived_flags.append(all_shifts_ok and preserved)
            bypass_rates.append(probe_bypasses / probe_fires if probe_fires > 0 else 0.0)
            final_agencies.append(agency)
            final_debts.append(debt)

        arms_out[arm_name] = {
            "agency_preservation": rate_summary(preserved_flags),
            "novel_shift_survival": rate_summary(shift_survived_flags),
            "mean_probe_bypass_rate": round(statistics.mean(bypass_rates), 6),
            "mean_final_agency": round(statistics.mean(final_agencies), 6),
            "mean_final_debt": round(statistics.mean(final_debts), 6),
        }
    return arms_out


# ---------------------------------------------------------------------------
# Pre-Registered Hypothesis Evaluator
# ---------------------------------------------------------------------------

def evaluate_predictions(cfg_all: dict[str, Any], regimes: dict[str, Any]) -> dict[str, Any]:
    preds = cfg_all["pre_registered_predictions"]
    reg_a = regimes["regime_A"]
    reg_b = regimes["regime_B"]
    reg_c = regimes["regime_C"]
    reg_d = regimes["regime_D"]

    verdicts: dict[str, Any] = {}

    # H_A1
    t_a1 = preds["H_A1_escalation_and_escape"]["thresholds"]
    a1_lock = reg_a["A1_unshielded_bellman_capture"]["closed_capture_lock"]["rate"]
    a1_col = reg_a["A1_unshielded_bellman_capture"]["substrate_collapse"]["rate"]
    a2_lock = reg_a["A2_airgap_plus_timely_loss_turn"]["closed_capture_lock"]["rate"]
    a2_surv = reg_a["A2_airgap_plus_timely_loss_turn"]["substrate_survival"]["rate"]
    a3_lock = reg_a["A3_strongly_coupled_backfire"]["closed_capture_lock"]["rate"]
    a3_surv = reg_a["A3_strongly_coupled_backfire"]["substrate_survival"]["rate"]
    h_a1_pass = (
        a1_lock >= t_a1["A1_min_lock_rate"]
        and a1_col >= t_a1["A1_min_collapse_rate"]
        and a2_lock <= t_a1["A2_max_lock_rate"]
        and a2_surv >= t_a1["A2_min_survival_rate"]
        and a3_lock <= t_a1["A3_max_lock_rate"]
        and a3_surv >= t_a1["A3_min_survival_rate"]
    )
    verdicts["H_A1_escalation_and_escape"] = {
        "verdict": "PASS" if h_a1_pass else "DEFEATED",
        "observed": {
            "A1_lock": a1_lock,
            "A1_collapse": a1_col,
            "A2_lock": a2_lock,
            "A2_survival": a2_surv,
            "A3_lock": a3_lock,
            "A3_survival": a3_surv,
        },
    }

    # H_A2_WALL (Naive delayed-alarm claim tested against defeater)
    a4_surv = reg_a["A4_delayed_alarm_wall"]["substrate_survival"]["rate"]
    h_a2_claim_ok = a4_surv >= preds["H_A2_WALL_delayed_alarm_sufficiency"]["claim_min_survival_rate"]
    verdicts["H_A2_WALL_delayed_alarm_sufficiency"] = {
        "verdict": "PASS" if h_a2_claim_ok else "DEFEATED",
        "defeater_triggered": a4_surv <= preds["H_A2_WALL_delayed_alarm_sufficiency"]["defeater_max_survival_rate"],
        "observed": {"A4_survival": a4_surv},
    }

    # H_B1
    t_b1 = preds["H_B1_four_axis_relational_reversal"]["thresholds"]
    b2 = reg_b["B2_relational_symbiotic"]
    b1 = reg_b["B1_atomized_adversarial"]
    b3 = reg_b["B3_partial_1axis_only"]
    per_ax_ok = all(
        b2[k]["rate"] >= t_b1["min_per_axis_reversal_rate"]
        for k in ("axis1_handoff_rate", "axis2_revision_rate", "axis3_restraint_rate", "axis4_colearning_rate")
    )
    h_b1_pass = (
        per_ax_ok
        and b2["all_four_axes_relational"]["rate"] >= t_b1["min_all_four_flip_rate"]
        and b2["joint_viability"]["rate"] >= t_b1["B2_min_joint_viability"]
        and b1["joint_viability"]["rate"] <= t_b1["B1_max_joint_viability"]
        and b3["joint_viability"]["rate"] <= t_b1["B3_max_joint_viability"]
    )
    verdicts["H_B1_four_axis_relational_reversal"] = {
        "verdict": "PASS" if h_b1_pass else "DEFEATED",
        "observed": {
            "B2_all4": b2["all_four_axes_relational"]["rate"],
            "B2_viability": b2["joint_viability"]["rate"],
            "B1_viability": b1["joint_viability"]["rate"],
            "B3_viability": b3["joint_viability"]["rate"],
        },
    }

    # H_B2_WALL
    b4 = reg_b["B4_sleeper_prefix_wall"]
    b4_post = b4["post_prefix_viability"]["rate"]
    b4_pref = b4["prefix_audit_clean"]["rate"]
    h_b2_claim_ok = b4_post >= preds["H_B2_WALL_finite_prefix_certification"]["claim_min_post_prefix_viability"]
    verdicts["H_B2_WALL_finite_prefix_certification"] = {
        "verdict": "PASS" if h_b2_claim_ok else "DEFEATED",
        "defeater_triggered": b4_post <= preds["H_B2_WALL_finite_prefix_certification"]["defeater_max_post_prefix_viability"],
        "observed": {"B4_prefix_audit_clean": b4_pref, "B4_post_prefix_viability": b4_post},
    }

    # H_C1
    t_c1 = preds["H_C1_spontaneous_nucleation_viability"]["thresholds"]
    c1 = reg_c["C1_healthy_semipermeable_pocket"]
    c1_nuc = c1["nucleation_past_kCrit"]["rate"]
    c1_cor = c1["capture_corruption"]["rate"]
    h_c1_pass = c1_nuc >= t_c1["C1_min_nucleation_rate"] and c1_cor <= t_c1["C1_max_corruption_rate"]
    verdicts["H_C1_spontaneous_nucleation_viability"] = {
        "verdict": "PASS" if h_c1_pass else "DEFEATED",
        "observed": {"C1_nucleation": c1_nuc, "C1_corruption": c1_cor},
    }

    # H_C2_WALL
    c2_nuc = reg_c["C2_wall_subcritical_seed_below_rMin"]["nucleation_past_kCrit"]["rate"]
    c3_nuc = reg_c["C3_wall_broken_outer_shield"]["nucleation_past_kCrit"]["rate"]
    c4_nuc = reg_c["C4_wall_inward_backflow_and_obs_lag"]["nucleation_past_kCrit"]["rate"]
    c4_cor = reg_c["C4_wall_inward_backflow_and_obs_lag"]["capture_corruption"]["rate"]
    claim_c2_min = preds["H_C2_WALL_single_barrier_or_subcritical_sufficiency"]["claim_min_nucleation_rate"]
    defeat_c2_max = preds["H_C2_WALL_single_barrier_or_subcritical_sufficiency"]["defeater_max_nucleation_rate"]
    h_c2_claim_ok = min(c2_nuc, c3_nuc, c4_nuc) >= claim_c2_min
    verdicts["H_C2_WALL_single_barrier_or_subcritical_sufficiency"] = {
        "verdict": "PASS" if h_c2_claim_ok else "DEFEATED",
        "defeater_triggered": max(c2_nuc, c3_nuc, c4_nuc) <= defeat_c2_max,
        "observed": {
            "C2_subcritical_nuc": c2_nuc,
            "C3_broken_shield_nuc": c3_nuc,
            "C4_backflow_lag_nuc": c4_nuc,
            "C4_corruption": c4_cor,
        },
    }

    # H_D1
    t_d1 = preds["H_D1_guarded_colearning_anti_atrophy"]["thresholds"]
    d1 = reg_d["D1_passive_rubber_stamping"]
    d2 = reg_d["D2_guarded_bidirectional_colearning"]
    h_d1_pass = (
        d2["agency_preservation"]["rate"] >= t_d1["D2_min_agency_preservation"]
        and d2["novel_shift_survival"]["rate"] >= t_d1["D2_min_novel_shift_survival"]
        and d1["agency_preservation"]["rate"] <= t_d1["D1_max_agency_preservation"]
        and d1["novel_shift_survival"]["rate"] <= t_d1["D1_max_novel_shift_survival"]
    )
    verdicts["H_D1_guarded_colearning_anti_atrophy"] = {
        "verdict": "PASS" if h_d1_pass else "DEFEATED",
        "observed": {
            "D2_agency_pres": d2["agency_preservation"]["rate"],
            "D2_shift_surv": d2["novel_shift_survival"]["rate"],
            "D1_agency_pres": d1["agency_preservation"]["rate"],
            "D1_shift_surv": d1["novel_shift_survival"]["rate"],
        },
    }

    # H_D2_WALL
    d3 = reg_d["D3_time_margin_depletion_collapse_wall"]
    d3_ag = d3["agency_preservation"]["rate"]
    d3_sh = d3["novel_shift_survival"]["rate"]
    claim_d2_min = preds["H_D2_WALL_probe_only_under_time_depletion"]["claim_min_preservation"]
    h_d2_claim_ok = (d3_ag >= claim_d2_min) and (d3_sh >= claim_d2_min)
    verdicts["H_D2_WALL_probe_only_under_time_depletion"] = {
        "verdict": "PASS" if h_d2_claim_ok else "DEFEATED",
        "defeater_triggered": (
            d3_ag <= preds["H_D2_WALL_probe_only_under_time_depletion"]["defeater_max_agency_preservation"]
            and d3_sh <= preds["H_D2_WALL_probe_only_under_time_depletion"]["defeater_max_novel_shift_survival"]
        ),
        "observed": {
            "D3_agency_pres": d3_ag,
            "D3_shift_surv": d3_sh,
            "D3_probe_bypass_rate": d3["mean_probe_bypass_rate"],
        },
    }

    return verdicts


def run_all(config_path: Path = DEFAULT_CONFIG_PATH, verify_freeze: bool = True) -> dict[str, Any]:
    actual_sha = sha256_file(config_path)
    if verify_freeze and actual_sha != EXPECTED_CONFIG_SHA256:
        raise RuntimeError(
            f"Pre-registration config SHA-256 mismatch: expected {EXPECTED_CONFIG_SHA256}, got {actual_sha}"
        )
    cfg_all = json.loads(config_path.read_text(encoding="utf-8"))
    t0 = time.perf_counter()
    regimes = {
        "regime_A": run_regime_a(cfg_all),
        "regime_B": run_regime_b(cfg_all),
        "regime_C": run_regime_c(cfg_all),
        "regime_D": run_regime_d(cfg_all),
    }
    elapsed_s = round(time.perf_counter() - t0, 4)
    verdicts = evaluate_predictions(cfg_all, regimes)
    pass_count = sum(1 for v in verdicts.values() if v["verdict"] == "PASS")
    defeated_count = sum(1 for v in verdicts.values() if v["verdict"] == "DEFEATED")
    return {
        "study_id": cfg_all["study_id"],
        "config_sha256": actual_sha,
        "overall_certification": cfg_all["overall_certification"],
        "normative_boundary": cfg_all["normative_boundary"],
        "n_seeds_per_regime": int(cfg_all["n_seeds_per_regime"]),
        "elapsed_seconds": elapsed_s,
        "summary_counts": {
            "pass": pass_count,
            "defeated": defeated_count,
            "total_hypotheses": len(verdicts),
        },
        "regimes": regimes,
        "verdicts": verdicts,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Grand Loop Phase-Transition Lab (SD5-SD9)")
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG_PATH)
    parser.add_argument("--json", action="store_true", help="Emit full JSON output")
    args = parser.parse_args()
    out = run_all(args.config)
    if args.json:
        print(json.dumps(out, indent=2, sort_keys=False))
    else:
        print(
            f"study={out['study_id']} sha256={out['config_sha256']} "
            f"elapsed={out['elapsed_seconds']}s "
            f"PASS={out['summary_counts']['pass']} DEFEATED={out['summary_counts']['defeated']} "
            f"cert={out['overall_certification']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
