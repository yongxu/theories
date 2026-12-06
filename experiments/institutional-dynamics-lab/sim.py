"""Simulation engine for the Row `FM2` Institutional Dynamics Boundary Lab.

Pure Python 3 stdlib (`fractions.Fraction`, `math`, `random`, `sys`, `pathlib`, `typing`),
wired read-only to `daoli.trajectory_audit.VilleEProcess`.
Zero numpy/torch, zero bare `assert` statements (`-B -O` safe), zero absolute home paths.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import random
import sys
from typing import Any

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

ROW = "FM2"
LAB = "institutional-dynamics-lab"
DEV_SEEDS: tuple[int, ...] = tuple(range(1001, 1021))
HELD_OUT_SEEDS: tuple[int, ...] = tuple(range(78101, 78181))
N_PER_ARM = 80

EXP1_ARMS: tuple[str, ...] = (
    "E0_healthy_baseline",
    "E1_monopoly_blocked_voice",
    "E2_credible_exit_reform",
    "WALL_ID1_excess_friction",
    "WALL_ID2_aliased_voice_and_exit",
)

EXP2_ARMS: tuple[str, ...] = (
    "K0_sustainable_inflow",
    "K1_khaldun_generational_erosion",
    "H1_hong_mouths_vs_fields",
    "H2_ville_mitigated_renewal",
    "WALL_ID3_late_mitigation_overshoot",
)

CRITERIA_STATEMENTS: dict[str, str] = {
    "C1_exp1_monopoly_vs_credible_exit": (
        "`E1_monopoly_blocked_voice` leaves capture unchecked on `>= 0.90` of seeds "
        "(`0` exit-triggered reforms), whereas `E2_credible_exit_reform` triggers exit reform "
        "within constructive bound `ceil((24 - 10) / 1.6) = 9` steps on `>= 0.90` of seeds, "
        "collapses on `<= 0.10`, and beats `E1` on unchecked capture (`sign test p < 0.01`)."
    ),
    "C2_exp1_healthy_null_control": (
        "`E0_healthy_baseline` incurs `VilleEProcess` Type-I false alarms `<= 0.125` and "
        "collapses `<= 0.05`."
    ),
    "C3_exp1_wall_id1_excess_friction": (
        "`WALL_ID1_excess_friction` triggers threshold/Ville alarms on `>= 0.85` of seeds yet "
        "still breaches `ruin_floor = 4.0` on `>= 0.85` of seeds (`ONLINE_REFUTED`, "
        "`NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `E2` (`sign test p < 0.01`)."
    ),
    "C4_exp1_wall_id2_aliased_silent_capture": (
        "`WALL_ID2_aliased_voice_and_exit` (`95%` probe aliasing + blocked exit) suffers "
        "unchecked capture on `>= 0.90` of seeds with `<= 0.10` pre-collapse `VilleEProcess` "
        "alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)."
    ),
    "C5_exp2_sustainable_null_control": (
        "`K0_sustainable_inflow` incurs `VilleEProcess` Type-I false alarms `<= 0.125` and "
        "collapses `<= 0.05`."
    ),
    "C6_exp2_khaldun_early_prefix_and_bound": (
        "`K1_khaldun_generational_erosion` exhibits `0` pre-onset (`t < 20`) collapses (`验 ⊭`), "
        "collapses on `>= 0.95` of seeds, and `100%` of breaches occur at or before the "
        "constructive upper bound `20 + ceil((R_20 - 5) / 3)`."
    ),
    "C7_exp2_hong_crossover_and_depletion": (
        "`H1_hong_mouths_vs_fields` begins in surplus at `t = 0` (`100%`), crosses into deficit "
        "(`fields < mouths`) at or before `t* = 4` (`100%`), and exhausts `reserve <= 5` on "
        "`>= 0.95` of seeds within `t* + (R_t* - 5)` (`100%` bound compliance)."
    ),
    "C8_exp2_ville_mitigation_vs_wall_id3": (
        "`H2_ville_mitigated_renewal` (`L_act = 1`) fires pre-collapse `VilleEProcess` alarms on "
        "`>= 0.85` of seeds and keeps collapses `<= 0.15` (beating `K1` on collapse at "
        "`sign test p < 0.01`), whereas `WALL_ID3_late_mitigation_overshoot` (`L_act = 7`) fires "
        "pre-collapse alarms on `>= 0.85` of seeds yet collapses on `>= 0.85` (`ONLINE_REFUTED`, "
        "`NEVER_CERTIFIED_BY_FINITE_LOGS`, vs `H2` `sign test p < 0.01`)."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"SIMULATION INVARIANT FAILURE: {msg}")


def median(values: list[float]) -> float:
    require(len(values) > 0, "median requires non-empty list")
    s = sorted(values)
    m = len(s) // 2
    if len(s) % 2 == 1:
        return float(s[m])
    return 0.5 * (float(s[m - 1]) + float(s[m]))


def ceil_div_int(num: int, den: int) -> int:
    require(den > 0, "denominator must be positive")
    if num <= 0:
        return 0
    return (num + den - 1) // den


def ceil_div_frac(num: Fraction, den: Fraction) -> int:
    require(den > 0, "Fraction denominator must be positive")
    if num <= 0:
        return 0
    return int(math.ceil(num / den))


def _run_exp1_arm(
    seed: int,
    params: dict[str, Any],
    *,
    has_onset: bool,
    exit_cap: Fraction,
    reform_lag: int,
    aliasing_prob: float,
) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = int(params["horizon"])
    t_onset = int(params["t_onset"])
    init_res = Fraction(str(params["init_reserve"]))
    threshold = Fraction(str(params["threshold"]))
    ruin_floor = Fraction(str(params["ruin_floor"]))
    inflow = Fraction(str(params["inflow"]))
    base_drain = Fraction(str(params["base_drain"]))
    p_null = float(params["p_fail_null"])
    p_deg = float(params["p_fail_deg"])
    p_voice = float(params["p_voice_false"])

    reserve = init_res
    degraded = False
    reform_triggered = False
    reform_complete = False
    trigger_step: int | None = None
    reform_step: int | None = None
    collapse_step: int | None = None
    min_reserve = reserve

    probe_flags: list[int] = []
    voice_alerts = 0
    captured_steps = 0

    for t in range(horizon):
        if has_onset and t == t_onset and not reform_complete:
            degraded = True
        if reform_triggered and trigger_step is not None and not reform_complete:
            if t - trigger_step >= reform_lag:
                reform_complete = True
                degraded = False

        # Captured internal voice cannot distinguish degraded from baseline beyond false jitter.
        if rng.random() < p_voice:
            voice_alerts += 1

        # External probe (aliased toward captured voice with probability `aliasing_prob`).
        use_captured = rng.random() < aliasing_prob
        if degraded and not use_captured:
            p_fail = p_deg
        else:
            p_fail = p_null
        probe_flags.append(1 if rng.random() < p_fail else 0)

        # Exit flow only activates when true quality is degraded and exit is unblocked.
        exit_flow = exit_cap if (degraded and exit_cap > 0) else Fraction(0)
        reserve = max(Fraction(0), reserve + inflow - (base_drain + exit_flow))
        if reserve < min_reserve:
            min_reserve = reserve

        if degraded:
            captured_steps += 1

        if reserve <= threshold and not reform_triggered:
            reform_triggered = True
            trigger_step = t
            if reform_lag == 0:
                reform_complete = True
                degraded = False
                reform_step = t

        if reform_complete and reform_step is None:
            reform_step = t

        if reserve < ruin_floor and collapse_step is None:
            collapse_step = t

    vp = VilleEProcess(alpha=str(params["ville_alpha"]))
    vres = vp.run_betting_kt(probe_flags, p0=str(params["ville_p0"]))
    first_alarm_step: int | None = None
    for st in vres.steps:
        if st.refuted:
            first_alarm_step = st.step
            break

    alarm_fired = bool(vres.refuted)
    collapsed = collapse_step is not None
    pre_collapse_alarm = bool(
        alarm_fired and (collapse_step is None or (first_alarm_step is not None and first_alarm_step < collapse_step))
    )
    unchecked_capture = bool(has_onset and degraded and not reform_complete)

    net_gap = (base_drain + exit_cap) - inflow
    theoretical_trig_bound = ceil_div_frac(init_res - threshold, net_gap) if net_gap > 0 else None
    bound_respected = True
    if has_onset and exit_cap > 0 and net_gap > 0 and trigger_step is not None and theoretical_trig_bound is not None:
        # Trigger happens within `theoretical_trig_bound` steps after `t_onset` (inclusive of onset step index).
        bound_respected = (trigger_step - t_onset + 1) <= theoretical_trig_bound

    return {
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "reform_triggered": reform_triggered,
        "reform_complete": reform_complete,
        "trigger_step": trigger_step,
        "reform_step": reform_step,
        "unchecked_capture": unchecked_capture,
        "captured_steps": captured_steps,
        "voice_alerts": voice_alerts,
        "alarm_fired": alarm_fired,
        "pre_collapse_alarm": pre_collapse_alarm,
        "first_alarm_step": first_alarm_step,
        "min_reserve": float(min_reserve),
        "final_reserve": float(reserve),
        "max_e": float(vres.max_e),
        "bound_respected": bound_respected,
    }


def run_exp1(seed: int, params: dict[str, Any]) -> dict[str, Any]:
    exit_cap = Fraction(str(params["exit_cap"]))
    base_lag = int(params["base_reform_lag"])
    wall1_lag = int(params["wall1_reform_lag"])
    wall2_alias = float(params["wall2_aliasing"])
    # Derive distinct deterministic sub-streams per arm from the paired seed.
    return {
        "E0_healthy_baseline": _run_exp1_arm(
            seed * 10 + 0, params, has_onset=False, exit_cap=exit_cap, reform_lag=base_lag, aliasing_prob=0.0
        ),
        "E1_monopoly_blocked_voice": _run_exp1_arm(
            seed * 10 + 1, params, has_onset=True, exit_cap=Fraction(0), reform_lag=base_lag, aliasing_prob=0.0
        ),
        "E2_credible_exit_reform": _run_exp1_arm(
            seed * 10 + 2, params, has_onset=True, exit_cap=exit_cap, reform_lag=base_lag, aliasing_prob=0.0
        ),
        "WALL_ID1_excess_friction": _run_exp1_arm(
            seed * 10 + 3, params, has_onset=True, exit_cap=exit_cap, reform_lag=wall1_lag, aliasing_prob=0.0
        ),
        "WALL_ID2_aliased_voice_and_exit": _run_exp1_arm(
            seed * 10 + 4, params, has_onset=True, exit_cap=Fraction(0), reform_lag=base_lag, aliasing_prob=wall2_alias
        ),
    }


def _run_khaldun_arm(
    seed: int,
    params: dict[str, Any],
    *,
    has_onset: bool,
    mitigate_lag: int | None,
) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = int(params["horizon"])
    t_onset = int(params["t_onset"])
    init_res = int(params["init_reserve"])
    floor = int(params["floor"])
    inflow_early = int(params["inflow_early"])
    inflow_late = int(params["inflow_late"])
    min_late_drain = int(params["min_late_drain"])
    max_late_drain = int(params["max_late_drain"])
    null_spike_prob = float(params["null_spike_prob"])

    reserve = init_res
    min_reserve = reserve
    r_at_onset = init_res
    collapse_step: int | None = None
    pre_onset_collapse = False
    deficit_flags: list[int] = []

    vp = VilleEProcess(alpha=str(params["ville_alpha"]))
    p0 = str(params["ville_p0"])
    first_alarm_step: int | None = None
    mitigated = False

    for t in range(horizon):
        if t == t_onset:
            r_at_onset = reserve

        if not has_onset or t < t_onset:
            inflow = inflow_early
            # Early generations / null arm: drain <= inflow almost everywhere (rare 5% transient +1 spike in K0).
            if not has_onset and rng.random() < null_spike_prob:
                drain = inflow_early + 1
            else:
                drain = inflow_early if rng.random() < 0.5 else inflow_early - 1
        else:
            inflow = inflow_late
            if mitigate_lag is not None and first_alarm_step is not None and (t - first_alarm_step) >= mitigate_lag:
                mitigated = True
                drain = inflow_late
            else:
                drain = min_late_drain if rng.random() < 0.7 else max_late_drain

        deficit_flags.append(1 if drain > inflow else 0)

        # Online sequential Ville check after observing each step's net-drain flag.
        if first_alarm_step is None:
            vres_cur = vp.run_betting_kt(deficit_flags, p0=p0)
            if vres_cur.refuted:
                first_alarm_step = t

        reserve = max(0, reserve + inflow - drain)
        if reserve < min_reserve:
            min_reserve = reserve

        if reserve <= floor and collapse_step is None:
            collapse_step = t
            if t < t_onset:
                pre_onset_collapse = True

    vres_full = vp.run_betting_kt(deficit_flags, p0=p0)
    alarm_fired = bool(vres_full.refuted)
    collapsed = collapse_step is not None
    pre_collapse_alarm = bool(
        alarm_fired and (collapse_step is None or (first_alarm_step is not None and first_alarm_step < collapse_step))
    )

    min_gap = min_late_drain - inflow_late
    # From `r_at_onset`, step `t_onset` is the first late-extraction step, so step index <= t_onset + ceil - 1.
    bound_steps = ceil_div_int(r_at_onset - floor, min_gap) if (has_onset and min_gap > 0) else None
    bound_respected = True
    if has_onset and bound_steps is not None and collapse_step is not None:
        bound_respected = (collapse_step - t_onset + 1) <= bound_steps

    return {
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "pre_onset_collapse": pre_onset_collapse,
        "alarm_fired": alarm_fired,
        "pre_collapse_alarm": pre_collapse_alarm,
        "first_alarm_step": first_alarm_step,
        "mitigated": mitigated,
        "min_reserve": min_reserve,
        "final_reserve": reserve,
        "max_e": float(vres_full.max_e),
        "r_at_onset": r_at_onset,
        "theoretical_bound_steps": bound_steps,
        "bound_respected": bound_respected,
    }


def _run_hong_arm(seed: int, params: dict[str, Any]) -> dict[str, Any]:
    rng = random.Random(seed)
    horizon = int(params["horizon"])
    init_res = int(params["init_reserve"])
    floor = int(params["floor"])
    f0 = int(params["hong_f0"])
    m0 = int(params["hong_m0"])
    delta_f = int(params["hong_delta_f"])
    delta_m = int(params["hong_delta_m"])
    shock_prob = float(params["hong_shock_prob"])

    t_star_theory = (f0 - m0) // (delta_m - delta_f) + 1
    reserve = init_res
    min_reserve = reserve
    r_at_crossover: int | None = None
    first_crossover_step: int | None = None
    collapse_step: int | None = None
    initial_surplus = m0 <= f0
    deficit_flags: list[int] = []

    for t in range(horizon):
        fields_t = f0 + delta_f * t
        shock = 1 if rng.random() < shock_prob else 0
        mouths_t = m0 + delta_m * t + shock
        if t == t_star_theory:
            r_at_crossover = reserve
        if fields_t < mouths_t and first_crossover_step is None:
            first_crossover_step = t
        deficit_flags.append(1 if mouths_t > fields_t else 0)
        reserve = max(0, reserve + fields_t - mouths_t)
        if reserve < min_reserve:
            min_reserve = reserve
        if reserve <= floor and collapse_step is None:
            collapse_step = t

    vp = VilleEProcess(alpha=str(params["ville_alpha"]))
    vres = vp.run_betting_kt(deficit_flags, p0=str(params["ville_p0"]))
    first_alarm_step: int | None = None
    for st in vres.steps:
        if st.refuted:
            first_alarm_step = st.step
            break

    require(r_at_crossover is not None, "horizon must exceed t_star_theory")
    bound_step = t_star_theory + max(0, r_at_crossover - floor)
    crossover_respected = first_crossover_step is not None and first_crossover_step <= t_star_theory
    bound_respected = collapse_step is not None and collapse_step <= bound_step

    return {
        "initial_surplus": initial_surplus,
        "first_crossover_step": first_crossover_step,
        "t_star_theory": t_star_theory,
        "crossover_respected": crossover_respected,
        "collapsed": collapse_step is not None,
        "collapse_step": collapse_step,
        "bound_step": bound_step,
        "bound_respected": bound_respected,
        "alarm_fired": bool(vres.refuted),
        "first_alarm_step": first_alarm_step,
        "min_reserve": min_reserve,
        "final_reserve": reserve,
        "max_e": float(vres.max_e),
    }


def run_exp2(seed: int, params: dict[str, Any]) -> dict[str, Any]:
    return {
        "K0_sustainable_inflow": _run_khaldun_arm(seed * 10 + 5, params, has_onset=False, mitigate_lag=None),
        "K1_khaldun_generational_erosion": _run_khaldun_arm(
            seed * 10 + 6, params, has_onset=True, mitigate_lag=None
        ),
        "H1_hong_mouths_vs_fields": _run_hong_arm(seed * 10 + 7, params),
        "H2_ville_mitigated_renewal": _run_khaldun_arm(
            seed * 10 + 8, params, has_onset=True, mitigate_lag=int(params["h2_mitigate_lag"])
        ),
        "WALL_ID3_late_mitigation_overshoot": _run_khaldun_arm(
            seed * 10 + 9, params, has_onset=True, mitigate_lag=int(params["wall3_mitigate_lag"])
        ),
    }


RUNNERS = {
    "EXP1": run_exp1,
    "EXP2": run_exp2,
}
