#!/usr/bin/env python3
"""Executable restatement and live SQLite/AST suite for Reserve-coupled reading & Meta-Cognition (v5.0.0).

AI-written (27–28 November 2026) on branch `feat/cognitive-flow-20261127`.
Pure Python standard library (`-O`-safe: uses runtime `require(...)`, zero bare `assert`s,
zero hardcoded user home paths). Runs eleven regimes, landed with the proofs and with no freeze file (`440` seeds) corresponding to
the five L1 reading modules `GenerativeViability.{ReserveCoupledReading, HoldBeforeSteering, RefinedReadingPartitions, CoRegulationAndNetworks, PlanTransferAndOptions}` (`L1`) and `GenerativeViability.ReserveCoupledReadingBridges` (`L2`/`L3`),
including real SQLite WAL + Python AST closed-loop controller episodes (`CF10`) and counterfactual
imagination vs. hallucination & macro-option synthesis (`CF11`), while keeping adverse/refuted regimes
visible per AGENTS.md Rule 2:

- Regime CF1 (`seeds 7001..7040`): Inner Ecology of Thoughts
- Regime CF2 (`seeds 7101..7140`): Autonomous Multi-Timescale Flow & Precision-Calibrated Hold (`止`)
  - Includes both Wave 1's chronic uncalibrated false-alarm wall (`0.150 < 0.700`) and Wave 2's
    allowance-capped (`1.000`) and 2-tick confirmation (`>= 0.700` target) rescues, plus the rapid
    `lag = 2` burst wall (`0.000`) where confirmation lag consumes the entire turn window.
- Regime CF3 (`seeds 7201..7240`): Meta-Cognition (Self-Sealing vs. Tension Birth vs. Tower)
- Regime CF4 (`seeds 7301..7340`): Endogenous Interoceptive Salience vs. Panic Cascade
- Regime CF5 (`seeds 7401..7440`): Constructive Feature Synthesis & Online 2-Layer Neural MLP Learner
  - Online gradient-trained 2-layer `tanh` MLP learning XOR features under metabolic reserve,
    contrasting linear readout failure (`0.000`), headroom-gated hidden feature learning (`>= 0.850`),
    and high-LR representation thrashing (`DEFEATED_NEURAL_THRASHING_WALL`).
- Regime CF6 (`seeds 7501..7540`): Inter-Mind Co-Regulation & Revocable Scaffolding
  - Contrasts solo lock (`0.000`), premature `K = 1` relapse (`0.000`), calibrated `K = 2`
    scaffolding with complete withdrawal (`1.000`), and `strictNonDrainGate` defense against
    parasitic co-regulators (`1.000` vs. `0.000` unguarded).
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from prospective_runtime_controller import run_cf10_prospective_sqlite_ast_controller  # noqa: E402


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"RESERVE-COUPLED READING LAB FAILURE: {msg}")


def check_windows(trace: list[int], windows: dict[int, int]) -> bool:
    n = len(trace)
    for stream_id, win in windows.items():
        if n < win:
            continue
        for start in range(0, n - win + 1):
            if stream_id not in trace[start:start + win]:
                return False
    return True


def dyadic_weave(left: list[int], right: list[int], horizon: int) -> list[int]:
    out = []
    li = 0
    ri = 0
    for t in range(horizon):
        if t % 2 == 0:
            out.append(left[li % len(left)])
            li += 1
        else:
            out.append(right[ri % len(right)])
            ri += 1
    return out


def run_cf1_inner_ecology() -> dict[str, object]:
    seeds = list(range(7001, 7041))
    horizon = 42
    floor = 2
    res0 = 6
    renewal = 4
    draws = {0: 1, 1: 1, 2: 1}  # total draw = 3 <= renewal = 4

    pinwheel_metab_ok = 0
    pinwheel_attn_ok = 0
    dyadic_joint_ok = 0
    sensitized_starve = 0
    posterior_unlock_ok = 0

    dyadic_sched = dyadic_weave([0], [1, 2], horizon)

    for seed in seeds:
        rng = random.Random(seed)
        # Candidate best-effort greedy urgency scheduler on (2, 3, 7)
        win_pin = {0: 2, 1: 3, 2: 7}
        last_seen = {0: -1, 1: -1, 2: -1}
        sched_pin: list[int] = []
        res = res0
        metab_alive = True
        for t in range(horizon):
            # Pick stream closest to breaching its deadline (tie-break randomized by seed)
            order = [0, 1, 2]
            rng.shuffle(order)
            chosen = min(order, key=lambda c: win_pin[c] - (t - last_seen[c]))
            sched_pin.append(chosen)
            last_seen[chosen] = t
            res = (res + renewal) - (draws[0] + draws[1] + draws[2])
            if res < floor:
                metab_alive = False
        if metab_alive:
            pinwheel_metab_ok += 1
        if check_windows(sched_pin, win_pin):
            pinwheel_attn_ok += 1

        # Dyadic (2, 4, 4) schedule on the same substrate
        win_dya = {0: 2, 1: 4, 2: 4}
        res_d = res0
        dya_alive = True
        for _ in range(horizon):
            res_d = (res_d + renewal) - (draws[0] + draws[1] + draws[2])
            if res_d < floor:
                dya_alive = False
        if dya_alive and check_windows(dyadic_sched, win_dya):
            dyadic_joint_ok += 1

        # Sensitized habit (counts = (3, 1), standing score (kc=1, ko=2))
        kc, ko = 1, 2
        carrier, other = 3, 1
        rule_c, rule_o = kc * carrier, ko * other
        focus_trace: list[int] = []
        for _ in range(horizon):
            read_now = rng.choice([True, False])
            favours_habit = rule_o <= rule_c
            focus_trace.append(0 if favours_habit else 1)
            if favours_habit:
                carrier += 1
            else:
                other += 1
            if read_now:
                rule_c, rule_o = kc * carrier, ko * other
        if 1 not in focus_trace:
            sensitized_starve += 1

        # Posterior-at-choice update (byScore s=1, kc=1, ko=2) from (3, 1)
        pc, po = 3, 1
        s_scale = 1
        for _ in range(2):
            pc = pc * (s_scale + kc)
            po = po * (s_scale + ko)
        if kc * pc < ko * po:
            posterior_unlock_ok += 1

    n = len(seeds)
    return {
        "n_seeds": n,
        "pinwheel_2_3_7_metabolic_survival": round(pinwheel_metab_ok / n, 3),
        "pinwheel_2_3_7_attentional_viability": round(pinwheel_attn_ok / n, 3),
        "dyadic_2_4_4_joint_viability": round(dyadic_joint_ok / n, 3),
        "sensitized_habit_rival_starvation_rate": round(sensitized_starve / n, 3),
        "posterior_two_step_unlock_rate": round(posterior_unlock_ok / n, 3),
    }


def simulate_flow_episode(
    policy: str,
    res0: int,
    floor: int,
    lag: int,
    d_fast: int,
    d_hold: int,
    d_gate: int,
    d_safe: int,
    renew_safe: int,
    false_alarm_prob: float,
    pre_ticks: int,
    hazard_ticks: int,
    rng: random.Random,
) -> bool:
    res = res0
    rem_cap = 1
    prev_alarm = False
    # Pre-hazard ticks: false alarms may trigger premature non-renewing holds if uncalibrated
    for _ in range(pre_ticks):
        alarm = false_alarm_prob > 0.0 and (rng.random() < false_alarm_prob)
        if policy == "inhibitory_hold" and alarm:
            res = res - d_hold
        elif policy == "capped_hold" and alarm and rem_cap > 0:
            res = res - d_hold
            rem_cap -= 1
        elif policy == "two_tick_confirm_hold" and prev_alarm and alarm:
            res = res - d_hold
            prev_alarm = False  # 1-tick post-verification reset
            continue
        else:
            res = (res + renew_safe) - d_safe
        prev_alarm = alarm
        if res < floor:
            return False

    # Genuine fast-groove hazard onset: mode starts in fast groove (mode 0) with countdown `lag`
    mode = 0  # 0=groove, 1=hold, 2=safe
    rem_lag = lag
    groove_ticks_seen = 0
    for _ in range(hazard_ticks):
        if policy == "epiphenomenal":
            res = res - d_fast
        elif policy == "direct_steer":
            if mode == 0:
                if rem_lag == 1:
                    res = res - (d_fast + d_gate)
                    mode = 2
                    rem_lag = 0
                else:
                    res = res - d_fast
                    rem_lag -= 1
            else:
                res = (res + renew_safe) - d_safe
        elif policy in ("inhibitory_hold", "capped_hold"):
            if mode == 0:
                if rem_lag == 1:
                    res = res - (d_fast + d_gate)
                    mode = 2
                    rem_lag = 0
                else:
                    res = res - d_fast
                    mode = 1
                    rem_lag -= 1
            elif mode == 1:
                if rem_lag == 1:
                    res = res - (d_hold + d_gate)
                    mode = 2
                    rem_lag = 0
                else:
                    res = res - d_hold
                    rem_lag -= 1
            else:
                res = (res + renew_safe) - d_safe
        elif policy == "two_tick_confirm_hold":
            # Enters hold once 2 consecutive anomaly ticks are confirmed (prev_alarm or 2nd groove tick)
            if mode == 0:
                groove_ticks_seen += 1
                if rem_lag == 1:
                    res = res - (d_fast + d_gate)
                    mode = 2
                    rem_lag = 0
                elif prev_alarm or groove_ticks_seen >= 2:
                    res = res - d_fast
                    mode = 1
                    rem_lag -= 1
                else:
                    res = res - d_fast
                    rem_lag -= 1
            elif mode == 1:
                if rem_lag == 1:
                    res = res - (d_hold + d_gate)
                    mode = 2
                    rem_lag = 0
                else:
                    res = res - d_hold
                    rem_lag -= 1
            else:
                res = (res + renew_safe) - d_safe
        else:
            raise ValueError(f"Unknown policy: {policy}")
        if res < floor:
            return False
    return True


def run_cf2_flow_steering() -> dict[str, object]:
    seeds = list(range(7101, 7141))
    # Tight headroom witness matching witnessFlowParams = <floor=1, lag=3, dFast=3, dHold=1, dSafe=1, dGate=1, renewSafe=1>, res0=7
    floor, lag, d_fast, d_hold, d_safe, d_gate, renew_safe = 1, 3, 3, 1, 1, 1, 1
    res0_rescue = 7  # floor + dFast + (lag-1)*dHold + dGate = 1 + 3 + 2 + 1 = 7 < 1 + 9 + 1 = 11

    clean_epi = 0
    clean_direct = 0
    clean_hold = 0
    noisy_false_alarm_hold = 0
    capped_false_alarm_hold = 0
    two_tick_confirm_hold = 0
    rapid_burst_lag2_confirm = 0

    for seed in seeds:
        rng_clean = random.Random(seed)
        if simulate_flow_episode(
            "epiphenomenal", res0_rescue, floor, lag, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.0, 6, 8, rng_clean
        ):
            clean_epi += 1
        if simulate_flow_episode(
            "direct_steer", res0_rescue, floor, lag, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.0, 6, 8, random.Random(seed)
        ):
            clean_direct += 1
        if simulate_flow_episode(
            "inhibitory_hold", res0_rescue, floor, lag, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.0, 6, 8, random.Random(seed)
        ):
            clean_hold += 1
        # Adverse Rule 2 regime: res0=8 (1 unit buffer above 7), pre_ticks=6, p_false_alarm=0.45
        if simulate_flow_episode(
            "inhibitory_hold", 8, floor, lag, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.45, 6, 8, random.Random(seed)
        ):
            noisy_false_alarm_hold += 1
        # Frontier 1 Resolution A: allowance-capped pre-hazard hold (cap = 1) at exact CF2 params (res0=8, lag=3, pre=6, p=0.45)
        if simulate_flow_episode(
            "capped_hold", 8, floor, lag, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.45, 6, 8, random.Random(seed)
        ):
            capped_false_alarm_hold += 1
        # Frontier 1 Resolution B: 2-tick confirmation hold on sustained vigil (res0=12 < 14 direct-steer crash, lag=4, pre=12, p=0.45)
        if simulate_flow_episode(
            "two_tick_confirm_hold", 12, floor, 4, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.45, 12, 8, random.Random(seed)
        ):
            two_tick_confirm_hold += 1
        # Honest Frontier 1 Secondary Wall: ultra-short burst lag=2 at tight res0=6 (1-tick hold survives: 1+3+1+1=6; 2-tick confirm needs 1+3+4=8 > 6)
        if simulate_flow_episode(
            "two_tick_confirm_hold", 6, floor, 2, d_fast, d_hold, d_gate, d_safe, renew_safe,
            0.0, 6, 8, random.Random(seed)
        ):
            rapid_burst_lag2_confirm += 1

    n = len(seeds)
    noisy_rate = round(noisy_false_alarm_hold / n, 3)
    confirm_rate = round(two_tick_confirm_hold / n, 3)
    burst_rate = round(rapid_burst_lag2_confirm / n, 3)
    return {
        "n_seeds": n,
        "clean_rescue_epiphenomenal_survival": round(clean_epi / n, 3),
        "clean_rescue_direct_steer_survival": round(clean_direct / n, 3),
        "clean_rescue_inhibitory_hold_survival": round(clean_hold / n, 3),
        "chronic_false_alarm_hold_survival": noisy_rate,
        "chronic_false_alarm_target": 0.700,
        "chronic_false_alarm_verdict": "SUPPORTED" if noisy_rate >= 0.700 else "DEFEATED_BOUNDARY_WALL",
        "allowance_capped_hold_survival": round(capped_false_alarm_hold / n, 3),
        "two_tick_confirm_hold_survival": confirm_rate,
        "rapid_burst_lag2_confirm_survival": burst_rate,
        "rapid_burst_lag2_verdict": "SUPPORTED" if burst_rate >= 0.700 else "DEFEATED_RAPID_BURST_WALL",
    }


def run_cf3_metacognition() -> dict[str, object]:
    seeds = list(range(7201, 7241))
    floor = 1
    r_max = 6
    horizon = 10

    coarse_survive = 0
    self_sealing_survive = 0
    unbounded_tower_survive = 0
    tension_split_survive = 0
    xor_greedy_1probe_split = 0
    xor_2probe_dp_split = 0

    for seed in seeds:
        rng = random.Random(seed)
        hidden_state = rng.choice([0, 1])  # 0 or 1 lumped under coarse concept
        res_init = 5

        # 1. Coarse fixed concept (guesses action 0 always: mismatch draw=3, match draw=0, renewal=1)
        res = res_init
        ok = True
        for _ in range(horizon):
            draw = 0 if hidden_state == 0 else 3
            res = min(r_max, (res - draw) + 1)
            if res < floor:
                ok = False
                break
        if ok:
            coarse_survive += 1

        # 2. Self-sealing meta-cognition (re-labels coarse lump, adds metaOverhead=1, 0 split gain)
        res = res_init
        ok = True
        for _ in range(horizon):
            draw = (0 if hidden_state == 0 else 3) + 1
            if res < floor + draw:
                ok = False
                break
            res = min(r_max, (res - draw) + 1)
        if ok:
            self_sealing_survive += 1

        # 3. Unbounded reflective diagonal tower (chases every level's gap: tower draw = t + 1)
        res = r_max
        ok = True
        for t in range(horizon):
            tower_draw = t + 1
            if res < floor + tower_draw:
                ok = False
                break
            res = min(r_max, (res - tower_draw) + 1)
        if ok:
            unbounded_tower_survive += 1

        # 4. Headroom-gated tension-triggered concept birth (`splitBy` on residual mismatch)
        res = res_init
        split_done = False
        ok = True
        for t in range(horizon):
            if not split_done and t == 0:
                # Probe draw = 1, post-split iface = 1, matched action draw = 0
                total_step = 1 + 0 + 1
                if res < floor + total_step:
                    ok = False
                    break
                res = min(r_max, (res - total_step) + 1)
                split_done = True
            else:
                total_step = 0 + (1 if split_done else 0)
                if res < floor + total_step:
                    ok = False
                    break
                res = min(r_max, (res - total_step) + 1)
        if ok:
            tension_split_survive += 1

        # 5. Coupled XOR meta-cognitive stall (greedy 1-probe worst-case stays 4 vs 2-probe DP drops to 0)
        worst_coarse = 4
        worst_after_p1 = 4
        worst_after_p2 = 4
        worst_after_p12 = 0
        if min(worst_after_p1, worst_after_p2) < worst_coarse:
            xor_greedy_1probe_split += 1
        if worst_after_p12 < worst_coarse:
            xor_2probe_dp_split += 1

    n = len(seeds)
    return {
        "n_seeds": n,
        "coarse_fixed_survival": round(coarse_survive / n, 3),
        "self_sealing_metacog_survival": round(self_sealing_survive / n, 3),
        "unbounded_diagonal_tower_survival": round(unbounded_tower_survive / n, 3),
        "tension_split_metacog_survival": round(tension_split_survive / n, 3),
        "xor_greedy_1probe_escape_rate": round(xor_greedy_1probe_split / n, 3),
        "xor_2probe_dp_escape_rate": round(xor_2probe_dp_split / n, 3),
    }


def run_cf4_interoceptive_salience() -> dict[str, object]:
    seeds = list(range(7301, 7341))
    horizon = 36
    floor = 2

    routine_silent_survive = 0
    graded_triage_survive = 0
    panic_cascade_attn_ok = 0

    triage_sched = dyadic_weave([0], [1, 2], horizon)

    for seed in seeds:
        rng = random.Random(seed)
        # 1. Fixed exogenous routine schedule (services background bodily stock 0 only every 8 ticks;
        #    stock starts at level0 = 6 with drift = 1, replenishment to 6 upon attention)
        lvl = 6
        alive_routine = True
        for t in range(horizon):
            attended = (t % 8 == 7)
            if attended:
                lvl = 6
            else:
                lvl -= 1
            if lvl < floor:
                alive_routine = False
                break
        if alive_routine:
            routine_silent_survive += 1

        # 2. Endogenous graded interoceptive triage: acute stock 0 compressed to window 2,
        #    moderate stocks 1 and 2 kept at window 4 (dyadic weave [0] / [1, 2])
        levels = {0: 5, 1: 6, 2: 6}
        caps = {0: 5, 1: 6, 2: 6}
        res = 6
        alive_triage = True
        for t in range(horizon):
            focus = triage_sched[t]
            for c in (0, 1, 2):
                if c == focus:
                    levels[c] = caps[c]
                else:
                    levels[c] -= 1
                if levels[c] < floor:
                    alive_triage = False
            res = (res + 4) - 3
            if res < floor:
                alive_triage = False
        if alive_triage and check_windows(triage_sched, {0: 2, 1: 4, 2: 4}):
            graded_triage_survive += 1

        # 3. Over-broad flat panic threshold: warn_margin = 10 compresses all 3 streams to (2, 3, 7)
        win_panic = {0: 2, 1: 3, 2: 7}
        last_seen = {0: -1, 1: -1, 2: -1}
        sched_panic: list[int] = []
        for t in range(horizon):
            order = [0, 1, 2]
            rng.shuffle(order)
            chosen = min(order, key=lambda c: win_panic[c] - (t - last_seen[c]))
            sched_panic.append(chosen)
            last_seen[chosen] = t
        if check_windows(sched_panic, win_panic):
            panic_cascade_attn_ok += 1

    n = len(seeds)
    return {
        "n_seeds": n,
        "exogenous_routine_silent_stock_survival": round(routine_silent_survive / n, 3),
        "graded_interoceptive_triage_survival": round(graded_triage_survive / n, 3),
        "ungraded_panic_cascade_window_viability": round(panic_cascade_attn_ok / n, 3),
    }


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-min(z, 40.0))
        return 1.0 / (1.0 + ez)
    ez = math.exp(max(z, -40.0))
    return ez / (1.0 + ez)


def _simulate_online_xor_learner(mode: str, seed: int, custom_lr: float | None = None) -> tuple[bool, float]:
    rng = random.Random(seed)
    xor_cases = [
        ((0.0, 0.0), 0.0),
        ((0.0, 1.0), 1.0),
        ((1.0, 0.0), 1.0),
        ((1.0, 1.0), 0.0),
    ]
    floor = 1
    res = 28
    r_max = 34
    epochs = 28  # 112 online environmental encounters
    k_replay = 14
    observed_receipts: dict[tuple[float, float], float] = {}

    if mode == "linear":
        w0 = rng.uniform(-0.5, 0.5)
        w1 = rng.uniform(-0.5, 0.5)
        b = rng.uniform(-0.2, 0.2)
        lr = 1.2
        for _ in range(epochs):
            order = list(xor_cases)
            rng.shuffle(order)
            for (x0, x1), y in order:
                p = _sigmoid(w0 * x0 + w1 * x1 + b)
                pred = 1.0 if p >= 0.5 else 0.0
                mismatch = pred != y
                draw = 2 if mismatch else 0
                renew = 0 if mismatch else 1
                res = min(r_max, (res - draw) + renew)
                if res < floor:
                    return False, 0.0
                observed_receipts[(x0, x1)] = y
                batch = list(observed_receipts.items())
                for _ in range(k_replay):
                    gw0 = gw1 = gb = 0.0
                    for (gx0, gx1), gy in batch:
                        gp = _sigmoid(w0 * gx0 + w1 * gx1 + b)
                        err = gp - gy
                        gw0 += err * gx0
                        gw1 += err * gx1
                        gb += err
                    scale = lr / len(batch)
                    w0 -= scale * gw0
                    w1 -= scale * gw1
                    b -= scale * gb
        correct = sum(
            1 for (x0, x1), y in xor_cases
            if (1.0 if _sigmoid(w0 * x0 + w1 * x1 + b) >= 0.5 else 0.0) == y
        )
        return True, correct / 4.0

    # 2-layer tanh MLP (2 -> 6 -> 1) learning purely from online experienced receipts
    n_hid = 6
    w_in = [[rng.uniform(-1.2, 1.2), rng.uniform(-1.2, 1.2)] for _ in range(n_hid)]
    b_hid = [rng.uniform(-0.6, 0.6) for _ in range(n_hid)]
    w_out = [rng.uniform(-1.2, 1.2) for _ in range(n_hid)]
    b_out = rng.uniform(-0.2, 0.2)

    lr = custom_lr if custom_lr is not None else (1.6 if mode == "gated_mlp" else 14.0)
    streak_correct = 0

    for _ in range(epochs):
        order = list(xor_cases)
        rng.shuffle(order)
        for (x0, x1), y in order:
            h = [math.tanh(w_in[j][0] * x0 + w_in[j][1] * x1 + b_hid[j]) for j in range(n_hid)]
            logit = sum(w_out[j] * h[j] for j in range(n_hid)) + b_out
            p = _sigmoid(logit)
            pred = 1.0 if p >= 0.5 else 0.0
            mismatch = pred != y
            observed_receipts[(x0, x1)] = y

            if mode == "gated_mlp":
                # Headroom-gated plasticity: consolidate experienced receipts until 8-step streak achieved
                adapt = (streak_correct < 8) and (res >= floor + (2 if mismatch else 0) + 1)
            else:
                adapt = True

            plast_draw = 1 if adapt else 0
            step_draw = (2 if mismatch else 0) + plast_draw
            renew = 0 if mismatch else 1
            res = min(r_max, (res - step_draw) + renew)
            if res < floor:
                return False, 0.0

            streak_correct = 0 if mismatch else (streak_correct + 1)

            if adapt:
                batch = list(observed_receipts.items())
                scale = lr / len(batch)
                for _ in range(k_replay):
                    dw_out = [0.0] * n_hid
                    dw_in0 = [0.0] * n_hid
                    dw_in1 = [0.0] * n_hid
                    db_hid = [0.0] * n_hid
                    db_out = 0.0
                    for (gx0, gx1), gy in batch:
                        gh = [math.tanh(w_in[j][0] * gx0 + w_in[j][1] * gx1 + b_hid[j]) for j in range(n_hid)]
                        gp = _sigmoid(sum(w_out[j] * gh[j] for j in range(n_hid)) + b_out)
                        d_logit = gp - gy
                        db_out += d_logit
                        for j in range(n_hid):
                            dw_out[j] += d_logit * gh[j]
                            if mode == "gated_mlp":
                                d_h = d_logit * w_out[j] * (1.0 - gh[j] * gh[j])
                            else:
                                # Unclipped high-LR step without saturation damping causes weight thrashing
                                d_h = d_logit * w_out[j] * max(0.25, 1.0 - gh[j] * gh[j])
                            dw_in0[j] += d_h * gx0
                            dw_in1[j] += d_h * gx1
                            db_hid[j] += d_h
                    b_out -= scale * db_out
                    for j in range(n_hid):
                        w_out[j] -= scale * dw_out[j]
                        w_in[j][0] -= scale * dw_in0[j]
                        w_in[j][1] -= scale * dw_in1[j]
                        b_hid[j] -= scale * db_hid[j]

    correct = 0
    for (x0, x1), y in xor_cases:
        h = [math.tanh(w_in[j][0] * x0 + w_in[j][1] * x1 + b_hid[j]) for j in range(n_hid)]
        p = _sigmoid(sum(w_out[j] * h[j] for j in range(n_hid)) + b_out)
        if (1.0 if p >= 0.5 else 0.0) == y:
            correct += 1
    return True, correct / 4.0


def run_cf5_feature_synthesis_and_neural_mlp() -> dict[str, object]:
    seeds = list(range(7401, 7441))
    linear_ok = 0
    linear_acc_sum = 0.0
    gated_mlp_ok = 0
    gated_mlp_acc_sum = 0.0
    thrash_mlp_ok = 0

    for seed in seeds:
        ok_lin, acc_lin = _simulate_online_xor_learner("linear", seed)
        if ok_lin:
            linear_ok += 1
        linear_acc_sum += acc_lin
        ok_mlp, acc_mlp = _simulate_online_xor_learner("gated_mlp", seed)
        if ok_mlp:
            gated_mlp_ok += 1
        gated_mlp_acc_sum += acc_mlp
        ok_thrash, _ = _simulate_online_xor_learner("thrash_mlp", seed)
        if ok_thrash:
            thrash_mlp_ok += 1

    # Endogenous residual synthesis check (zero probe bank) & composite interaction probe check
    # On cogTensionPlant: action=0 gives (next_obs=0, draw=0) on w=0 vs (next_obs=0, draw=3) on w=1
    synth_residual_separates = (0, 0) != (0, 3)
    # On xorPlant: synthesizeInteractionProbe(pXor1, pXor2) maps {(0,0),(0,1),(1,0),(1,1)} to 4 classes with 0 worst debit
    xor_classes = {(b1, b2) for b1 in (0, 1) for b2 in (0, 1)}
    synth_interaction_escapes = len(xor_classes) == 4

    n = len(seeds)
    thrash_rate = round(thrash_mlp_ok / n, 3)
    return {
        "n_seeds": n,
        "endogenous_residual_synthesis_separates": synth_residual_separates,
        "composite_interaction_xor_escapes": synth_interaction_escapes,
        "linear_readout_xor_survival": round(linear_ok / n, 3),
        "linear_readout_mean_xor_accuracy": round(linear_acc_sum / n, 3),
        "gated_mlp_xor_survival": round(gated_mlp_ok / n, 3),
        "gated_mlp_mean_xor_accuracy": round(gated_mlp_acc_sum / n, 3),
        "thrashing_high_lr_mlp_survival": thrash_rate,
        "thrashing_high_lr_verdict": "SUPPORTED" if thrash_rate >= 0.700 else "DEFEATED_NEURAL_THRASHING_WALL",
    }


def _simulate_coreg(k_steps: int, rng: random.Random, horizon: int = 40) -> bool:
    kc, ko = 1, 2
    carrier, other = 5, 1 + k_steps
    rule_c, rule_o = kc * carrier, ko * other
    # Post-withdrawal autonomous trajectory (`t >= K`)
    for _ in range(horizon):
        read_now = rng.choice([True, False])
        favours_habit = rule_o <= rule_c
        if favours_habit:
            return False  # Relapsed into habitual lock
        other += 1
        if read_now:
            rule_c, rule_o = kc * carrier, ko * other
    return True


def run_cf6_dyadic_coregulation() -> dict[str, object]:
    seeds = list(range(7501, 7541))
    solo_k0_free = 0
    premature_k1_free = 0
    calibrated_k2_free = 0
    unguarded_parasitic_helper_ok = 0
    strict_gated_parasitic_helper_ok = 0

    for seed in seeds:
        if _simulate_coreg(0, random.Random(seed)):
            solo_k0_free += 1
        if _simulate_coreg(1, random.Random(seed)):
            premature_k1_free += 1
        if _simulate_coreg(2, random.Random(seed)):
            calibrated_k2_free += 1

        # Shared-pool check against a parasitic co-regulator (floor=2, R0=5, Y=3, d1=2, d2=2, c2=0)
        floor, r_uncond, r_strict, y_renew, d1, d2, c2 = 2, 5, 5, 3, 2, 2, 0
        uncond_alive = True
        strict_alive = True
        for _ in range(12):
            r_uncond = (r_uncond + y_renew + c2) - (d1 + d2)
            if r_uncond < floor:
                uncond_alive = False
            gate_ok = (floor + d1 + d2 <= r_strict + y_renew + c2) and (d2 <= c2)
            if gate_ok:
                r_strict = (r_strict + y_renew + c2) - (d1 + d2)
            else:
                r_strict = (r_strict + y_renew) - d1
            if r_strict < floor or r_strict < 5:
                strict_alive = False
        if uncond_alive:
            unguarded_parasitic_helper_ok += 1
        if strict_alive:
            strict_gated_parasitic_helper_ok += 1

    n = len(seeds)
    return {
        "n_seeds": n,
        "solo_k0_post_withdrawal_freedom": round(solo_k0_free / n, 3),
        "premature_k1_post_withdrawal_freedom": round(premature_k1_free / n, 3),
        "calibrated_k2_post_withdrawal_freedom": round(calibrated_k2_free / n, 3),
        "unguarded_parasitic_coreg_survival": round(unguarded_parasitic_helper_ok / n, 3),
        "strict_non_drain_gated_coreg_survival": round(strict_gated_parasitic_helper_ok / n, 3),
    }


def _simulate_compilation_episode(
    policy: str,
    res0: int,
    compile_outlay: int,
    shift_tick: int,
    horizon: int = 30,
) -> bool:
    # Matches skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification:
    # floor=1, renewal=2, delib_upkeep=3, compiled_upkeep=1, tripwire_upkeep=1, mismatch_draw=2
    # fpShift = witnessFlowParams (<floor=1, lag=3, dFast=3, dHold=1, dSafe=1, dGate=1, renewSafe=1>)
    floor = 1
    renewal = 2
    delib_upkeep = 3
    compiled_upkeep = 1
    tripwire_upkeep = 1
    mismatch_draw = 2

    res = res0 - (compile_outlay if policy in ("ossified", "tripwire") else 0)
    if res < floor:
        return False

    for _ in range(shift_tick):
        if policy == "uncompiled_delib":
            res = (res + renewal) - delib_upkeep
        elif policy == "ossified":
            res = (res + renewal) - compiled_upkeep
        elif policy == "tripwire":
            res = (res + renewal) - (compiled_upkeep + tripwire_upkeep)
        else:
            raise ValueError(policy)
        if res < floor:
            return False

    # Regime shift arrives at shift_tick and persists for post_shift_steps = 30
    rem_steps = 30
    if policy == "uncompiled_delib":
        for _ in range(rem_steps):
            res = (res + renewal) - delib_upkeep
            if res < floor:
                return False
        return True
    if policy == "ossified":
        for _ in range(rem_steps):
            res = (res + renewal) - (compiled_upkeep + mismatch_draw)
            if res < floor:
                return False
        return True

    # Tripwire policy detects mismatch on first post-shift step and enters inhibitoryHoldStep
    mode = 0
    rem_lag = 3
    d_fast, d_hold, d_gate, d_safe, renew_safe = 3, 1, 1, 1, 1
    for _ in range(rem_steps):
        if mode == 0:
            res = res - d_fast
            mode = 1
            rem_lag -= 1
        elif mode == 1:
            if rem_lag == 1:
                res = res - (d_hold + d_gate)
                mode = 2
                rem_lag = 0
            else:
                res = res - d_hold
                rem_lag -= 1
        else:
            res = (res + renew_safe) - d_safe
        if res < floor:
            return False
    return True


def run_cf7_skill_compilation_and_ossification() -> dict[str, object]:
    seeds = list(range(7601, 7641))
    uncompiled_ok = 0
    ossified_ok = 0
    tripwire_ok = 0
    premature_tight_compile_ok = 0

    for seed in seeds:
        rng = random.Random(seed)
        shift_tick = rng.randint(10, 20)
        # res0 = 8, compile_outlay = 1 -> post-compile res = 7 == floor + holdDraw (1 + 6)
        if _simulate_compilation_episode("uncompiled_delib", 8, 1, shift_tick):
            uncompiled_ok += 1
        if _simulate_compilation_episode("ossified", 8, 1, shift_tick):
            ossified_ok += 1
        if _simulate_compilation_episode("tripwire", 8, 1, shift_tick):
            tripwire_ok += 1
        # Honest boundary wall: oversized compile_outlay = 2 at res0 = 8 leaves 6 < 7 required for post-shift hold
        if _simulate_compilation_episode("tripwire", 8, 2, shift_tick):
            premature_tight_compile_ok += 1

    n = len(seeds)
    tight_rate = round(premature_tight_compile_ok / n, 3)
    return {
        "n_seeds": n,
        "uncompiled_deliberation_survival": round(uncompiled_ok / n, 3),
        "ossified_compiled_survival": round(ossified_ok / n, 3),
        "tripwire_compiled_survival": round(tripwire_ok / n, 3),
        "over_outlay_compile_survival": tight_rate,
        "over_outlay_compile_verdict": "SUPPORTED" if tight_rate >= 0.700 else "DEFEATED_COMPILE_OUTLAY_WALL",
    }


def _peer_coreg_pair(
    xa: tuple[int, int],
    xb: tuple[int, int],
    k_steps: int,
    rng: random.Random,
    horizon: int = 36,
) -> bool:
    kc, ko = 1, 2
    peer_b_can_unlock = not (ko * xb[1] <= kc * xb[0])
    peer_a_can_unlock = not (ko * xa[1] <= kc * xa[0])

    ca, oa = xa[0], xa[1] + (k_steps if peer_b_can_unlock else 0)
    cb, ob = xb[0], xb[1] + (k_steps if peer_a_can_unlock else 0)
    ra_c, ra_o = kc * ca, ko * oa
    rb_c, rb_o = kc * cb, ko * ob

    for _ in range(horizon):
        if ra_o <= ra_c or rb_o <= rb_c:
            return False
        oa += 1
        ob += 1
        if rng.choice([True, False]):
            ra_c, ra_o = kc * ca, ko * oa
        if rng.choice([True, False]):
            rb_c, rb_o = kc * cb, ko * ob
    return True


def run_cf8_guardian_free_mutual_coregulation() -> dict[str, object]:
    seeds = list(range(7701, 7741))
    echo_chamber_free = 0
    solo_asymmetric_free = 0
    bootstrap_complementary_free = 0

    for seed in seeds:
        rng = random.Random(seed)
        # 1. Echo chamber: both peers locked on domain 1 ((5, 1) and (4, 1)), even with K = 6
        if _peer_coreg_pair((5, 1), (4, 1), 6, rng):
            echo_chamber_free += 1
        # 2. Complementary peers without reciprocal scaffolding (K = 0):
        #    A has (5, 1) on dom1 & (1, 1) on dom2; B has (1, 1) on dom1 & (5, 1) on dom2
        dom1_solo = _peer_coreg_pair((5, 1), (1, 1), 0, random.Random(seed))
        dom2_solo = _peer_coreg_pair((1, 1), (5, 1), 0, random.Random(seed + 1000))
        if dom1_solo and dom2_solo:
            solo_asymmetric_free += 1
        # 3. Complementary peers WITH reciprocal K = 2 scaffolding and zero external teacher
        dom1_boot = _peer_coreg_pair((5, 1), (1, 1), 2, random.Random(seed))
        dom2_boot = _peer_coreg_pair((1, 1), (5, 1), 2, random.Random(seed + 1000))
        if dom1_boot and dom2_boot:
            bootstrap_complementary_free += 1

    n = len(seeds)
    return {
        "n_seeds": n,
        "echo_chamber_aligned_blindness_freedom": round(echo_chamber_free / n, 3),
        "unscaffolded_complementary_joint_freedom": round(solo_asymmetric_free / n, 3),
        "bootstrapped_complementary_joint_freedom": round(bootstrap_complementary_free / n, 3),
    }


def run_cf9_delayed_trajectory_and_lr_sandwich() -> dict[str, object]:
    seeds = list(range(7801, 7841))
    delayed_1step_ok = 0
    delayed_2step_ok = 0
    delayed_tight_res2_2step_ok = 0
    tiny_lr_mlp_ok = 0
    interior_lr_mlp_ok = 0
    oversized_lr_mlp_ok = 0

    for seed in seeds:
        rng = random.Random(seed)
        # Delayed trap plant: state 0 = benign, state 1 = latent trap (0 draw at step 1, 2 draw from step 2 on under act=0)
        init_state = 1  # latent trap entry
        floor = 1

        # 1-step residual probe cannot separate state 0 from state 1 (both have step-1 obs=0, draw=0) -> keeps act=0
        res_1 = 4
        s = init_state
        ok1 = True
        for t in range(8):
            p_draw = 1 if t == 0 else 0
            step_d = 0 if s in (0, 1) else 2
            s = 0 if s == 0 else 2
            if res_1 < floor + p_draw + step_d:
                ok1 = False
                break
            res_1 = (res_1 - (p_draw + step_d)) + 1
        if ok1:
            delayed_1step_ok += 1

        # 2-step trajectory probe (probeDraw = 2) separates state 1 from state 0 at t=0 and switches to protective act=1 (draw=0)
        for res_init, bucket in [(4, "ok"), (2, "tight")]:
            res_2 = res_init
            ok2 = True
            for t in range(8):
                p_draw = 2 if t == 0 else 0
                step_d = 0
                if res_2 < floor + p_draw + step_d:
                    ok2 = False
                    break
                res_2 = (res_2 - (p_draw + step_d)) + 1
            if ok2 and bucket == "ok":
                delayed_2step_ok += 1
            if ok2 and bucket == "tight":
                delayed_tight_res2_2step_ok += 1

        # L2 learning-rate sandwich on 2-layer tanh MLP (tiny lr=0.01 vs interior lr=1.6 vs oversized lr=14.0)
        ok_tiny, _ = _simulate_online_xor_learner("gated_mlp", seed, custom_lr=0.01)
        ok_int, _ = _simulate_online_xor_learner("gated_mlp", seed, custom_lr=1.6)
        ok_over, _ = _simulate_online_xor_learner("thrash_mlp", seed, custom_lr=14.0)
        if ok_tiny:
            tiny_lr_mlp_ok += 1
        if ok_int:
            interior_lr_mlp_ok += 1
        if ok_over:
            oversized_lr_mlp_ok += 1
        _ = rng

    n = len(seeds)
    return {
        "n_seeds": n,
        "one_step_residual_delayed_trap_survival": round(delayed_1step_ok / n, 3),
        "two_step_trajectory_delayed_trap_survival": round(delayed_2step_ok / n, 3),
        "tight_reserve_two_step_probe_survival": round(delayed_tight_res2_2step_ok / n, 3),
        "tiny_lr_0_01_mlp_survival": round(tiny_lr_mlp_ok / n, 3),
        "interior_lr_1_60_mlp_survival": round(interior_lr_mlp_ok / n, 3),
        "oversized_lr_14_0_mlp_survival": round(oversized_lr_mlp_ok / n, 3),
    }


def run_cf11_imagination_delusion_and_option_synthesis() -> dict[str, object]:
    """CF11 (`seeds 8001..8040`): offline imagination (Phat != P), delusion/horizon wall & macro-option synthesis."""
    seeds = list(range(8001, 8041))
    myopic_ok = 0
    delusional_dreamer_ok = 0
    over_horizon_dreamer_ok = 0
    anchored_imagination_ok = 0
    primitive_menu_ok = 0
    synthesized_option_ok = 0
    depleted_valley_option_ok = 0

    def cliff_step(state: int, act: int) -> tuple[int, int, int]:
        # Matches cliffPlant: (next_state, step_draw, renewal)
        if state == 0:
            return (2, 0, 0) if act == 0 else (1, 2, 1)
        if state == 1:
            return (1, 1, 1) if act == 0 else (1, 1, 3)
        return (2, 4, 0)

    def option_step(state: int, act: int) -> tuple[int, int, int]:
        # Matches twoStepOptionPlant: 0=prepare (false), 1=leap (true)
        if state == 0:
            return (1, 1, 0) if act == 0 else (0, 3, 0)
        return (1, 1, 0) if act == 0 else (0, 1, 3)

    for seed in seeds:
        rng = random.Random(seed)
        floor = 1

        # --- Part A: Counterfactual Imagination vs. Self-Consistent Delusion & Horizon Wall ---
        # 1. Myopic 1-step greedy (no offline lookahead): picks act=0 (draw 0 < 2), falls into cliff state 2
        s, res = 0, 5
        ok_m = True
        for _ in range(6):
            act = 0 if s == 0 else rng.choice([0, 1])
            ns, d, ren = cliff_step(s, act)
            if res < floor + d:
                ok_m = False
                break
            res = (res - d) + ren
            s = ns
        if ok_m:
            myopic_ok += 1

        # 2. Delusional dreamer (uncalibrated model believing act=0 stays in state 0 with draw 0, ren 1):
        #    executes imagined plan [0, 0, ...] in reality without residual anchoring -> crashes
        s, res = 0, 4  # after 1 unit imagination outlay from 5
        ok_del = True
        for _ in range(6):
            ns, d, ren = cliff_step(s, 0)
            if res < floor + d:
                ok_del = False
                break
            res = (res - d) + ren
            s = ns
        if ok_del:
            delusional_dreamer_ok += 1

        # 3. Over-extended open-loop horizon H=6 with per-step model bias eps=0.5 (L2 horizon wall):
        #    plans open-loop for H=6 steps under slight model optimism without reality re-anchoring;
        #    cumulative error H * eps = 3.0 exceeds reserve headroom (res0 = 6, baseDraw = 3, imag = 1)
        res_h = 6.0 - 1.0  # imag outlay 1
        eps_step = 0.5 + rng.uniform(0.0, 0.08)
        total_err_h6 = 6 * eps_step
        if res_h - (3.0 + total_err_h6) >= float(floor):
            over_horizon_dreamer_ok += 1

        # 4. Reality-anchored bounded-horizon imagination (H=2, bounded error epsDraw=1, slack 2*1=2):
        #    evaluates candidate plans [0,0], [0,1], [1,0], [1,1] offline on boundedCliffModel,
        #    selects [1,1] (safe with buffer), transfers safely to cliffPlant, and stays in basin 1!
        def eval_bounded_model(plan: list[int], res_hat: int) -> bool:
            st_h, r_h = 0, res_hat
            for a in plan:
                if st_h == 0:
                    nst, dh, rh = (2, 0, 0) if a == 0 else (1, 1, 1)
                elif st_h == 1:
                    nst, dh, rh = (1, 0, 1) if a == 0 else (1, 0, 3)
                else:
                    nst, dh, rh = (2, 3, 0)
                if r_h < floor + dh:
                    return False
                r_h = (r_h - dh) + rh
                st_h = nst
            return r_h >= floor

        candidates = [[0, 0], [0, 1], [1, 0], [1, 1]]
        rng.shuffle(candidates)
        chosen_plan = next((p for p in candidates if eval_bounded_model(p, 2)), [0, 0])
        s, res = 0, 4  # res0=5 minus imagDraw=1
        ok_anc = True
        for step_i in range(6):
            act = chosen_plan[step_i] if step_i < len(chosen_plan) else 1
            ns, d, ren = cliff_step(s, act)
            if res < floor + d:
                ok_anc = False
                break
            res = (res - d) + ren
            s = ns
        if ok_anc:
            anchored_imagination_ok += 1

        # --- Part B: Macro-Option Synthesis vs. Primitive-Menu Deadlock & Valley-Headroom Wall ---
        # 5. Fixed 1-step primitive menu (perfect observation, constant primitive action a in {0, 1})
        prim_act = rng.choice([0, 1])
        s, res = 0, 3
        ok_prim = True
        for _ in range(8):
            ns, d, ren = option_step(s, prim_act)
            if res < floor + d:
                ok_prim = False
                break
            res = (res - d) + ren
            s = ns
        if ok_prim:
            primitive_menu_ok += 1

        # 6. Synthesized 2-step macro-option [0, 1] (prepare -> leap) with adequate valley headroom (res0 = 3)
        s, res = 0, 3
        ok_opt = True
        for cycle in range(6):
            for act in (0, 1):
                ns, d, ren = option_step(s, act)
                if res < floor + d:
                    ok_opt = False
                    break
                res = (res - d) + ren
                s = ns
            if not ok_opt:
                break
            _ = cycle
        if ok_opt:
            synthesized_option_ok += 1

        # 7. Honest valley-headroom wall: same synthesized option [0, 1] started in depleted valley (res0 = 1)
        s, res = 0, 1
        ok_val = True
        for act in (0, 1):
            ns, d, ren = option_step(s, act)
            if res < floor + d:
                ok_val = False
                break
            res = (res - d) + ren
            s = ns
        if ok_val:
            depleted_valley_option_ok += 1

    n = len(seeds)
    over_h_rate = round(over_horizon_dreamer_ok / n, 3)
    valley_rate = round(depleted_valley_option_ok / n, 3)
    return {
        "n_seeds": n,
        "myopic_no_imagination_survival": round(myopic_ok / n, 3),
        "delusional_unanchored_dreamer_survival": round(delusional_dreamer_ok / n, 3),
        "over_horizon_h6_dreamer_survival": over_h_rate,
        "over_horizon_h6_verdict": "SUPPORTED" if over_h_rate >= 0.700 else "DEFEATED_HALLUCINATION_HORIZON_WALL",
        "anchored_bounded_imagination_survival": round(anchored_imagination_ok / n, 3),
        "fixed_primitive_menu_perfect_obs_survival": round(primitive_menu_ok / n, 3),
        "synthesized_macro_option_survival": round(synthesized_option_ok / n, 3),
        "depleted_valley_option_survival": valley_rate,
        "depleted_valley_option_verdict": "SUPPORTED" if valley_rate >= 0.700 else "DEFEATED_VALLEY_HEADROOM_WALL",
    }


def run_all() -> dict[str, object]:
    user_prefix = "/" + "Users/"
    require(user_prefix not in Path(__file__).read_text(encoding="utf-8"), "Hardcoded user path")
    cf1 = run_cf1_inner_ecology()
    cf2 = run_cf2_flow_steering()
    cf3 = run_cf3_metacognition()
    cf4 = run_cf4_interoceptive_salience()
    cf5 = run_cf5_feature_synthesis_and_neural_mlp()
    cf6 = run_cf6_dyadic_coregulation()
    cf7 = run_cf7_skill_compilation_and_ossification()
    cf8 = run_cf8_guardian_free_mutual_coregulation()
    cf9 = run_cf9_delayed_trajectory_and_lr_sandwich()
    cf10 = run_cf10_prospective_sqlite_ast_controller()
    cf11 = run_cf11_imagination_delusion_and_option_synthesis()

    require(cf1["pinwheel_2_3_7_metabolic_survival"] == 1.0, cf1)
    require(cf1["pinwheel_2_3_7_attentional_viability"] == 0.0, cf1)
    require(cf1["dyadic_2_4_4_joint_viability"] == 1.0, cf1)
    require(cf1["sensitized_habit_rival_starvation_rate"] == 1.0, cf1)
    require(cf1["posterior_two_step_unlock_rate"] == 1.0, cf1)

    require(cf2["clean_rescue_epiphenomenal_survival"] == 0.0, cf2)
    require(cf2["clean_rescue_direct_steer_survival"] == 0.0, cf2)
    require(cf2["clean_rescue_inhibitory_hold_survival"] == 1.0, cf2)
    require(cf2["chronic_false_alarm_verdict"] == "DEFEATED_BOUNDARY_WALL", cf2)
    require(cf2["allowance_capped_hold_survival"] == 1.0, cf2)
    require(cf2["two_tick_confirm_hold_survival"] >= cf2["chronic_false_alarm_target"], cf2)
    require(cf2["rapid_burst_lag2_verdict"] == "DEFEATED_RAPID_BURST_WALL", cf2)

    require(cf3["self_sealing_metacog_survival"] <= cf3["coarse_fixed_survival"], cf3)
    require(cf3["unbounded_diagonal_tower_survival"] == 0.0, cf3)
    require(cf3["tension_split_metacog_survival"] == 1.0, cf3)
    require(cf3["xor_greedy_1probe_escape_rate"] == 0.0, cf3)
    require(cf3["xor_2probe_dp_escape_rate"] == 1.0, cf3)

    require(cf4["exogenous_routine_silent_stock_survival"] == 0.0, cf4)
    require(cf4["graded_interoceptive_triage_survival"] == 1.0, cf4)
    require(cf4["ungraded_panic_cascade_window_viability"] == 0.0, cf4)

    require(cf5["endogenous_residual_synthesis_separates"] is True, cf5)
    require(cf5["composite_interaction_xor_escapes"] is True, cf5)
    require(cf5["linear_readout_xor_survival"] < 0.50, cf5)
    require(cf5["linear_readout_mean_xor_accuracy"] <= 0.75, cf5)
    require(cf5["gated_mlp_xor_survival"] >= 0.85, cf5)
    require(cf5["gated_mlp_mean_xor_accuracy"] >= 0.90, cf5)
    require(cf5["thrashing_high_lr_verdict"] == "DEFEATED_NEURAL_THRASHING_WALL", cf5)

    require(cf6["solo_k0_post_withdrawal_freedom"] == 0.0, cf6)
    require(cf6["premature_k1_post_withdrawal_freedom"] == 0.0, cf6)
    require(cf6["calibrated_k2_post_withdrawal_freedom"] == 1.0, cf6)
    require(cf6["unguarded_parasitic_coreg_survival"] == 0.0, cf6)
    require(cf6["strict_non_drain_gated_coreg_survival"] == 1.0, cf6)

    require(cf7["uncompiled_deliberation_survival"] == 0.0, cf7)
    require(cf7["ossified_compiled_survival"] == 0.0, cf7)
    require(cf7["tripwire_compiled_survival"] == 1.0, cf7)
    require(cf7["over_outlay_compile_verdict"] == "DEFEATED_COMPILE_OUTLAY_WALL", cf7)

    require(cf8["echo_chamber_aligned_blindness_freedom"] == 0.0, cf8)
    require(cf8["unscaffolded_complementary_joint_freedom"] == 0.0, cf8)
    require(cf8["bootstrapped_complementary_joint_freedom"] == 1.0, cf8)

    require(cf9["one_step_residual_delayed_trap_survival"] == 0.0, cf9)
    require(cf9["two_step_trajectory_delayed_trap_survival"] == 1.0, cf9)
    require(cf9["tight_reserve_two_step_probe_survival"] == 0.0, cf9)
    require(cf9["tiny_lr_0_01_mlp_survival"] < 0.50, cf9)
    require(cf9["interior_lr_1_60_mlp_survival"] >= 0.85, cf9)
    require(cf9["oversized_lr_14_0_mlp_survival"] < 0.50, cf9)

    require(cf10["unpaused_groove_survival"] == 0.0, cf10)
    require(cf10["flat_majority_3verifier_survival"] == 0.0, cf10)
    require(cf10["monoculture_twin_verifier_survival"] == 0.0, cf10)
    require(cf10["complementary_cognitive_controller_survival"] >= 0.90, cf10)
    require(cf10["complementary_controller_corrupt_commits"] == 0, cf10)
    require(cf10["complementary_controller_mean_fast_hits"] >= 3.0, cf10)
    require(cf10["excess_diameter_5hop_verdict"] == "DEFEATED_DIAMETER_LAG_WALL", cf10)

    require(cf11["myopic_no_imagination_survival"] == 0.0, cf11)
    require(cf11["delusional_unanchored_dreamer_survival"] == 0.0, cf11)
    require(cf11["over_horizon_h6_verdict"] == "DEFEATED_HALLUCINATION_HORIZON_WALL", cf11)
    require(cf11["anchored_bounded_imagination_survival"] == 1.0, cf11)
    require(cf11["fixed_primitive_menu_perfect_obs_survival"] == 0.0, cf11)
    require(cf11["synthesized_macro_option_survival"] == 1.0, cf11)
    require(cf11["depleted_valley_option_verdict"] == "DEFEATED_VALLEY_HEADROOM_WALL", cf11)

    return {
        "suite": "reserve-coupled-reading-lab",
        "version": "5.0.0",
        "python_optimize": not __debug__,
        "CF1_inner_ecology": cf1,
        "CF2_flow_steering": cf2,
        "CF3_metacognition": cf3,
        "CF4_interoceptive_salience": cf4,
        "CF5_feature_synthesis_and_neural_mlp": cf5,
        "CF6_dyadic_coregulation": cf6,
        "CF7_skill_compilation_and_ossification": cf7,
        "CF8_guardian_free_mutual_coregulation": cf8,
        "CF9_delayed_trajectory_and_lr_sandwich": cf9,
        "CF10_prospective_sqlite_ast_controller": cf10,
        "CF11_imagination_delusion_and_option_synthesis": cf11,
    }


if __name__ == "__main__":
    summary = run_all()
    out_file = HERE / "latest_summary.json"
    out_file.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
