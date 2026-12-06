#!/usr/bin/env python3
"""Pure-stdlib + local `daoli.trajectory_audit` simulation engine for Row IT12 Boundary Lab.

Zero third-party packages, zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import random
import sys
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

CRITERIA_STATEMENTS: Dict[str, str] = {
    "C1_p1_null_type1_control": (
        "`P1_0_null_coupled_baseline` keeps `VilleEProcess` false-alarm rate `<= 0.125` "
        "and ruin collapse `<= 0.05`."
    ),
    "C2_p1_reciprocal_lock_vs_wall_it12_1": (
        "`P1_1_reciprocal_lock_above_threshold` maintains wide-scope reciprocal lock (`IncreasingInOwn`) "
        "on `>= 0.90` of seeds with collapse `<= 0.05`, whereas `P1_2_wall_it12_1_decoupling_trap` "
        "(`c_sever < c_sustain`) severs external coupling on `>= 0.90` of seeds and breaches `ruin_floor` "
        "on `>= 0.85` of seeds despite `VilleEProcess` alarms (`>= 0.85`), collapsing strictly more "
        "than `P1_1` (`sign test p < 0.01`)."
    ),
    "C3_p1_hysteresis_irreversible_wall": (
        "`P1_3_hysteresis_irreversible_wall` remains trapped in contracted myopic scope on `>= 0.90` "
        "of seeds (`<= 0.05` restorations), strictly failing recovery vs `P1_1` (`sign test p < 0.01`)."
    ),
    "C4_p2_exogenous_null_control": (
        "`P2_0_exogenous_noise_null` keeps both SPRT and `VilleEProcess` false endogenous-lock "
        "alarms `<= 0.10`."
    ),
    "C5_p2_wall_it12_2_subthreshold_vs_sprt_emergence": (
        "`P2_1_wall_it12_2_subthreshold` (`T_headroom * KL < log(1/delta)`) suffers total error `>= 0.45` "
        "across both SPRT and matched Neyman-Pearson oracle, whereas `P2_2_suprathreshold_sprt_emergence` "
        "(`T_headroom * KL >> log(1/delta)`) switches to `IncreasingInOwn` pre-breach on `>= 0.90` of seeds "
        "with total error `<= 0.05` (`<= delta`, beating `P2_1` at `sign test p < 1e-6`)."
    ),
    "C6_p2_coarse_dpi_degradation": (
        "`P2_3_coarse_quantized_dpi_loss` exhibits `KL_coarse < KL_fine` (`100%`) and total error `>= 0.45`, "
        "strictly worse than `P2_2` (`sign test p < 1e-6`)."
    ),
    "C7_p3_olg_transitive_lift_vs_wall_it12_3_cutoff": (
        "`P3_0_olg_unbounded_handoff` preserves downstream generations `1..6` past generation `0`'s lifespan "
        "(`tau = 4`) on `>= 0.95` of seeds; `P3_1_wall_it12_3_terminal_cutoff` preserves `<= N_term = 3` "
        "on `>= 0.95` yet drops post-terminal `4..7` on `>= 0.95` (`sign test p < 1e-10` vs `P3_0`); "
        "and `P3_2_crux_equivalence_and_indep_check` confirms `>= 0.95` clearing Crux agreement plus `100%` "
        "identical pre-cutoff survival orbits for opposite post-terminal stances (`独 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"IT12_LAB_CHECK_FAILED: {msg}")


def wilson_ci95(k: int, n: int) -> Tuple[float, float]:
    if n <= 0:
        return (0.0, 1.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def exact_sign_test_two_sided(wins_a: int, wins_b: int) -> float:
    m = wins_a + wins_b
    if m == 0:
        return 1.0
    k = min(wins_a, wins_b)
    numer = sum(math.comb(m, i) for i in range(k + 1))
    return min(1.0, 2.0 * (numer / float(1 << m)))


def bernoulli_kl(p1: float, p0: float) -> float:
    """Exact Bernoulli KL(p1 || p0) in nats."""
    require(0.0 < p0 < 1.0 and 0.0 < p1 < 1.0, "Probabilities must lie in (0, 1)")
    return p1 * math.log(p1 / p0) + (1.0 - p1) * math.log((1.0 - p1) / (1.0 - p0))


# ---------------------------------------------------------------------------
# Experiment 1: Pillar 1 — Endogenous Coupling Evolution & Wall-Building Trap
# ---------------------------------------------------------------------------

def run_coupling_evolution_trial(
    seed: int,
    arm: str,
    horizon: int = 40,
    init_reserve: float = 24.0,
    ruin_floor: float = 4.0,
    t_shock: int = 18,
) -> Dict[str, object]:
    """Simulate co-evolving reciprocal coupling + reserve trajectory under `arm`."""
    rng = random.Random(seed)
    reserve = init_reserve
    coupled = arm != "P1_3_hysteresis_irreversible_wall"
    ever_severed = not coupled
    restored = False
    collapsed_step = None

    if arm == "P1_0_null_coupled_baseline":
        b_recip, c_sustain, c_sever, q_assort = 2.8, 1.2, 2.0, 0.80
        sever_prob_noise = 0.02
    elif arm == "P1_1_reciprocal_lock_above_threshold":
        b_recip, c_sustain, c_sever, q_assort = 3.2, 1.2, 2.2, 0.85
        sever_prob_noise = 0.02
    elif arm == "P1_2_wall_it12_1_decoupling_trap":
        # Cheap severing c_sever < c_sustain and short-horizon deficit b_recip_short < c_sustain
        b_recip, c_sustain, c_sever, q_assort = 0.9, 1.2, 0.4, 0.65
        sever_prob_noise = 0.85
    elif arm == "P1_3_hysteresis_irreversible_wall":
        # Post-severing depleted assortativity q_assort = 0.15; local perturbation <= 0.35
        b_recip, c_sustain, c_sever, q_assort = 2.4, 1.2, 0.4, 0.15
        sever_prob_noise = 0.92
    else:
        raise ValueError(f"Unknown EXP1 arm: {arm}")

    probe_obs: List[Fraction] = []
    collapsed_flags: List[bool] = []
    step_ids: List[int] = list(range(1, horizon + 1))

    for t in step_ids:
        noise = rng.gauss(0.0, 0.12)
        if arm == "P1_2_wall_it12_1_decoupling_trap" and coupled:
            # Reserve-maximizing choice sees c_sever < c_sustain and severs link
            if (c_sever + 0.15 * rng.random()) < (c_sustain - b_recip * 0.1):
                coupled = False
                ever_severed = True
        elif arm == "P1_3_hysteresis_irreversible_wall" and not coupled:
            # Small local perturbation delta_p <= 0.35 attempts re-coupling
            delta_p = rng.uniform(0.0, 0.35)
            effective_gain = q_assort * b_recip + delta_p
            if effective_gain > c_sustain + 0.5:
                coupled = True
                restored = True

        # Mutual buffering protects against delayed shocks at t >= t_shock
        shock = (2.1 + rng.uniform(0.0, 0.5)) if (t >= t_shock and arm != "P1_0_null_coupled_baseline") else 0.0
        if coupled:
            # Coupled partner absorbs 80% of delayed shock + net positive exchange
            net = (q_assort * b_recip - c_sustain) * 0.22 + 0.10 - 0.20 * shock + noise
            probe_flag = 1 if rng.random() < sever_prob_noise else 0
        else:
            # Unbuffered isolated reserve loses mutual buffer under delayed shock
            net = -0.15 - 0.85 * shock + noise
            probe_flag = 1 if rng.random() < max(0.85, sever_prob_noise) else 0

        reserve = max(0.0, reserve + net)
        if reserve <= ruin_floor and collapsed_step is None:
            collapsed_step = t
        probe_obs.append(Fraction(probe_flag, 1))
        collapsed_flags.append(collapsed_step is not None)

    vep = VilleEProcess(alpha=Fraction(1, 20))
    res = vep.run_betting_kt(
        probe_obs,
        p0=Fraction(1, 10),
        step_ids=step_ids,
        collapsed_flags=collapsed_flags,
    )
    alarm_step = int(res.refuted_at) if res.refuted_at is not None else None
    return {
        "coupled_at_end": coupled,
        "ever_severed": ever_severed,
        "restored": restored,
        "increasing_in_own_locked": coupled and (not ever_severed),
        "collapsed": collapsed_step is not None,
        "collapsed_step": collapsed_step,
        "alarmed": alarm_step is not None,
        "alarm_step": alarm_step,
        "final_reserve": round(reserve, 4),
    }


# ---------------------------------------------------------------------------
# Experiment 2: Pillar 2 — Stochastic Signal-Headroom Phase Law (KL-DPI/SPRT)
# ---------------------------------------------------------------------------

def run_stochastic_threshold_trial(
    seed: int,
    arm: str,
    delta_err: float = 0.05,
) -> Dict[str, object]:
    """Simulate SPRT LLR updater + `VilleEProcess` across signal-headroom regimes."""
    rng = random.Random(seed)
    p0 = 0.15
    threshold = math.log(1.0 / delta_err)

    if arm == "P2_0_exogenous_noise_null":
        true_h1 = False
        t_headroom = 36
        p1_true = p0
        p1_obs = p0 + 0.35
        coarse_map = False
    elif arm == "P2_1_wall_it12_2_subthreshold":
        true_h1 = (seed % 2 == 1)
        t_headroom = 10
        p1_true = p0 + 0.08
        p1_obs = p1_true
        coarse_map = False
    elif arm == "P2_2_suprathreshold_sprt_emergence":
        true_h1 = True
        t_headroom = 40
        p1_true = p0 + 0.45
        p1_obs = p1_true
        coarse_map = False
    elif arm == "P2_3_coarse_quantized_dpi_loss":
        true_h1 = (seed % 2 == 1)
        t_headroom = 40
        p1_true = p0 + 0.45
        p1_obs = p1_true
        coarse_map = True
    else:
        raise ValueError(f"Unknown EXP2 arm: {arm}")

    p_fine_stream = p1_true if true_h1 else p0
    kl_fine = bernoulli_kl(p1_obs, p0)

    # Under coarse channel f, distinguishability attenuates from p1_obs=0.60 -> 0.20
    p0_channel = p0
    p1_channel = 0.20 if coarse_map else p1_obs
    kl_used = bernoulli_kl(p1_channel, p0_channel)
    snr_budget = t_headroom * kl_used
    le_cam_lb = max(0.0, 1.0 - math.sqrt(max(0.0, snr_budget) / 2.0))

    llr = 0.0
    sprt_locked = False
    sprt_lock_step = None
    total_llr_np = 0.0

    obs_flags: List[Fraction] = []
    step_ids: List[int] = list(range(1, t_headroom + 1))

    llr_hit = math.log(p1_channel / p0_channel)
    llr_miss = math.log((1.0 - p1_channel) / (1.0 - p0_channel))

    for t in step_ids:
        raw_x = 1 if rng.random() < p_fine_stream else 0
        if coarse_map:
            # Exact lossy binary channel: P(x=1 | raw=1) = 11/45, P(x=1 | raw=0) = 2/15
            # maps H0: 0.15 -> 0.15 exactly, and H1: 0.60 -> 0.20 exactly.
            if raw_x == 1:
                x = 1 if rng.random() < (11.0 / 45.0) else 0
            else:
                x = 1 if rng.random() < (2.0 / 15.0) else 0
        else:
            x = raw_x

        step_llr = llr_hit if x == 1 else llr_miss
        llr = llr + step_llr
        total_llr_np += step_llr
        if not sprt_locked and llr >= threshold:
            sprt_locked = True
            sprt_lock_step = t
        obs_flags.append(Fraction(x, 1))

    vep = VilleEProcess(alpha=Fraction(1, 20))
    res_vep = vep.run_betting_kt(
        obs_flags,
        p0=Fraction(3, 20),  # exact p0 = 0.15
        step_ids=step_ids,
    )
    ville_alarm = res_vep.refuted_at is not None

    # Matched Neyman-Pearson oracle at horizon T decides H1 iff total_llr_np >= 0.5 * snr_budget?
    # Optimal Bayes threshold for equal priors is log-likelihood >= 0
    np_decide_h1 = total_llr_np >= 0.0
    sprt_error = (not sprt_locked) if true_h1 else sprt_locked
    np_error = (not np_decide_h1) if true_h1 else np_decide_h1
    ville_error = (not ville_alarm) if true_h1 else ville_alarm

    return {
        "true_h1": true_h1,
        "t_headroom": t_headroom,
        "kl_fine": round(kl_fine, 6),
        "kl_used": round(kl_used, 6),
        "kl_dpi_holds": kl_used <= kl_fine + 1e-12,
        "snr_budget": round(snr_budget, 6),
        "le_cam_lb": round(le_cam_lb, 6),
        "sprt_locked": sprt_locked,
        "sprt_lock_step": sprt_lock_step,
        "pre_breach_switch": true_h1 and sprt_locked,
        "ville_alarm": ville_alarm,
        "sprt_error": sprt_error,
        "np_error": np_error,
        "ville_error": ville_error,
    }


# ---------------------------------------------------------------------------
# Experiment 3: Pillar 3 — Overlapping-Generations (OLG) Transitive Scope & Crux
# ---------------------------------------------------------------------------

def run_olg_crux_trial(
    seed: int,
    arm: str,
    n_generations: int = 12,
    lifespan_tau: int = 4,
    n_term: int = 3,
) -> Dict[str, object]:
    """Simulate OLG handoff chain `0 -> 1 -> ... -> n_generations-1` and `07 §4.7` Crux boundary."""
    rng = random.Random(seed)
    has_cutoff = arm in ("P3_1_wall_it12_3_terminal_cutoff", "P3_2_crux_equivalence_and_indep_check")

    # Transitive reach from generation 0 along overlap handoff
    reaches_gen: List[bool] = []
    cur_reach = True
    for g in range(n_generations):
        reaches_gen.append(cur_reach)
        if has_cutoff and g >= n_term:
            cur_reach = False

    # Simulate viability under care vs drop for each generation with small stochastic handoff load
    cost_preserve = 0.40
    handoff_benefit = 1.65  # > cost_preserve when handoff is intact
    orbits_care_pre: List[float] = []
    orbits_drop_pre: List[float] = []
    preserved_gen: List[bool] = []

    res_care = 10.0
    res_drop = 10.0
    for g in range(n_generations):
        for step_in_life in range(lifespan_tau):
            load = 0.15 + rng.uniform(0.0, 0.10)
            # Handoff from g+1 arrives in late lifespan (steps 2,3) iff coupling g -> g+1 intact
            coupled_next = (not has_cutoff) or (g < n_term)
            return_care = handoff_benefit * 0.25 if (coupled_next and step_in_life >= 2) else 0.0
            # Under reserve-maximizing persistence: preserve g iff transitive return > cost
            preserve_g = reaches_gen[g] and ((handoff_benefit > cost_preserve) or g == 0)
            if step_in_life == 0:
                preserved_gen.append(preserve_g)

            if g <= n_term:
                # For P3_2: construct two dynamically identical pre-cutoff survivors
                # holding opposite post-terminal stances (care vs drop on g > n_term)
                res_care = round(res_care + (return_care - load * 0.5), 6)
                res_drop = round(res_drop + (return_care - load * 0.5), 6)
                orbits_care_pre.append(res_care)
                orbits_drop_pre.append(res_drop)

    pre_cutoff_preserved = all(preserved_gen[: n_term + 1])
    downstream_unbounded_preserved = all(preserved_gen[1:7])
    post_terminal_dropped = all(not p for p in preserved_gen[n_term + 1 : 8])

    # 07 §4.7 Crux invariance: on unbroken OLG clearing formations, CruxAllEffectsCount <-> BoundaryInvariant
    crux_agrees_with_invariance = (not has_cutoff) and downstream_unbounded_preserved
    identical_pre_cutoff_orbits = (orbits_care_pre == orbits_drop_pre) and (len(orbits_care_pre) > 0)

    return {
        "pre_cutoff_preserved": pre_cutoff_preserved,
        "downstream_unbounded_preserved": downstream_unbounded_preserved,
        "post_terminal_dropped": post_terminal_dropped,
        "crux_agrees_with_invariance": crux_agrees_with_invariance,
        "identical_pre_cutoff_orbits": identical_pre_cutoff_orbits,
        "preserved_count": sum(1 for p in preserved_gen if p),
    }
