#!/usr/bin/env python3
"""Pure-stdlib mechanistic simulation engine for `cognitive-attractors-lab` (Row `EA2`).

Strictly `-O`-safe (zero bare `assert` statements).
Four unified mechanistic regimes with Common Random Numbers (CRN) and explicit failure walls:
- C1: Joy / sufficiency (`LiveJoySufficiency`), hedonic neutral trap (`HedonicNeutralTrap`),
      craving ratchet (`CravingRatchet`), and unbuffered generosity wall
      (`WALL_C1_UnbufferedGenerosity`)
- C2: Benign emulation (`BenignEmulation`), malicious envy sabotage (`MaliciousEnvySabotage`),
      Red-Queen positional arms race (`RedQueenPositionalRace`), and unbounded emulation burn
      wall (`WALL_C2_UnboundedEmulationBurn`)
- C3: Recursive Theory of Mind (ToM) depth sandwich: 1st-order calibrated tracking
      (`CalibratedFirstOrderToM`), 0th-order egocentrism (`EgocentricZeroOrderToM`),
      recursive overthinking ceiling (`OverthinkingHighDepthToM`), and deceptive partner
      signal wall (`WALL_C3_DeceptivePartnerSignal`)
- C4: Reality-anchored open inquiry (`RealityAnchoredOpenInquiry`), self-sealing paranoia
      spiral (`SelfSealingParanoiaSpiral`), reckless over-interrogation wall
      (`WALL_C4_RecklessOverInterrogation`), plus Firewall 2 Machiavellian ToM audit
      (`CareAnchoredToMPartner` vs. `MachiavellianToMExploiter`)
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Shared Exact Statistics & Proper-Prior Change-Point Ville Mixture
# ---------------------------------------------------------------------------


def changepoint_ville_weight(s: int) -> float:
    """Proper telescoping prior over probe onset index `s >= 0`: sum_{s=0..inf} 1/((s+1)(s+2)) = 1."""
    _require(s >= 0, f"Change-point onset index must be >= 0, got {s}")
    return 1.0 / ((s + 1.0) * (s + 2.0))


def mcnemar_exact_two_sided(b: int, c: int) -> float:
    """Exact two-sided McNemar binomial p-value on discordant pairs (b, c)."""
    _require(b >= 0 and c >= 0, f"Discordant counts must be non-negative, got ({b}, {c})")
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    log2_half_n = -n
    total = 0.0
    for i in range(k + 1):
        comb = math.comb(n, i)
        total += comb * (2.0 ** log2_half_n)
    return min(1.0, 2.0 * total)


# ---------------------------------------------------------------------------
# Regime C1: Joy / Sufficiency vs. Hedonic Neutral Trap & Craving Ratchet
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C1Config:
    arm: str
    horizon: int = 100
    res_init: float = 6.5
    floor: float = 0.0
    res_cap: float = 25.0
    renew_base: float = 1.04
    renew_sd: float = 0.16
    dip_prob: float = 0.10
    dip_mag: float = 0.40
    renew_min: float = 0.15
    r_init: float = 0.72
    r_base: float = 0.72
    adapt_rate: float = 0.35
    delta_drift: float = 0.010
    safety_buffer: float = 8.5
    g_commit: float = 0.44
    floor_guard: bool = True
    ref_mode: str = "anchored"  # "anchored" | "neutral_adapt" | "craving_ratchet"


def sample_c1_renewal_tape(cfg: C1Config, seed: int) -> list[float]:
    """Generate a deterministic shared CRN sequence of stochastic finite renewals."""
    rng = random.Random(seed)
    tape: list[float] = []
    for _ in range(cfg.horizon):
        noise = rng.gauss(0.0, cfg.renew_sd)
        dip = cfg.dip_mag if (rng.random() < cfg.dip_prob) else 0.0
        renew_t = max(cfg.renew_min, cfg.renew_base + noise - dip)
        tape.append(renew_t)
    return tape


def run_c1_episode(cfg: C1Config, seed: int) -> dict:
    _require(
        cfg.ref_mode in ("anchored", "neutral_adapt", "craving_ratchet"),
        f"Unknown C1 ref_mode: {cfg.ref_mode}",
    )
    tape = sample_c1_renewal_tape(cfg, seed)
    res = cfg.res_init
    ref = cfg.r_init
    collapsed = False
    breach_step = None
    total_given = 0.0
    positive_headroom_ticks = 0

    for t, renew_t in enumerate(tape):
        c_t = ref
        pre_give_res = res + renew_t - c_t

        if cfg.floor_guard:
            available = max(0.0, pre_give_res - cfg.safety_buffer)
            g_t = min(cfg.g_commit, available)
        else:
            # WALL-C1: unbuffered generosity gives g_commit unconditionally
            g_t = cfg.g_commit

        total_given += g_t
        if g_t > 1e-9:
            positive_headroom_ticks += 1

        res = min(cfg.res_cap, pre_give_res - g_t)
        if res <= cfg.floor and not collapsed:
            collapsed = True
            breach_step = t
        if res <= cfg.floor:
            res = 0.0

        # Reference-point update for next tick
        if cfg.ref_mode == "anchored":
            ref = cfg.r_base
        elif cfg.ref_mode == "neutral_adapt":
            ref = max(0.10, ref + cfg.adapt_rate * (renew_t - ref))
        elif cfg.ref_mode == "craving_ratchet":
            ref = ref + cfg.adapt_rate * max(0.0, renew_t - ref) + cfg.delta_drift

    return {
        "arm": cfg.arm,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "final_reserve": round(res, 6),
        "final_reference": round(ref, 6),
        "headroom_rate": round(total_given / cfg.horizon, 6),
        "positive_headroom_frac": round(positive_headroom_ticks / cfg.horizon, 6),
    }


# ---------------------------------------------------------------------------
# Regime C2: Benign Emulation vs. Malicious Envy & Red-Queen Positional Race
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C2Config:
    arm: str
    horizon: int = 80
    res_init: float = 10.0
    floor: float = 0.0
    res_cap: float = 25.0
    skill_init_a: float = 1.00
    skill_init_b: float = 1.45
    skill_init_sd: float = 0.03
    skill_cap: float = 2.00
    prod_base: float = 0.70
    prod_skill_slope: float = 0.30
    prod_noise_sd: float = 0.15
    upkeep: float = 0.72
    e_init: float = 0.15
    e_base: float = 0.12
    e_cap: float = 2.50
    bid_noise_sd: float = 0.01
    effort_cost_coef: float = 0.45
    beta: float = 0.25
    learn_cost: float = 0.22
    learn_step: float = 0.04
    sabotage_cost: float = 0.45
    sabotage_damage: float = 0.75
    sabotage_skill_hit: float = 0.04
    social_mode: str = "emulate"  # "emulate" | "sabotage"


def run_c2_episode(cfg: C2Config, seed: int) -> dict:
    _require(cfg.social_mode in ("emulate", "sabotage"), f"Unknown C2 social_mode: {cfg.social_mode}")
    rng = random.Random(seed)
    s_a = max(0.20, cfg.skill_init_a + rng.gauss(0.0, cfg.skill_init_sd))
    s_b = max(0.20, cfg.skill_init_b + rng.gauss(0.0, cfg.skill_init_sd))
    res_a = cfg.res_init
    res_b = cfg.res_init
    e_a = cfg.e_init
    e_b = cfg.e_init

    a_collapsed = False
    b_collapsed = False
    breach_step = None
    abs_rank_gap_sum = 0.0
    learn_steps = 0
    sabotage_events = 0

    for t in range(cfg.horizon):
        noise_a = rng.gauss(0.0, cfg.prod_noise_sd)
        noise_b = rng.gauss(0.0, cfg.prod_noise_sd)
        bid_noise_a = rng.gauss(0.0, cfg.bid_noise_sd)
        bid_noise_b = rng.gauss(0.0, cfg.bid_noise_sd)

        prod_a = max(0.20, cfg.prod_base + cfg.prod_skill_slope * min(s_a, cfg.skill_cap) + noise_a)
        prod_b = max(0.20, cfg.prod_base + cfg.prod_skill_slope * min(s_b, cfg.skill_cap) + noise_b)

        # Symmetric coupled positional effort response
        e_a_next = max(0.0, min(cfg.e_cap, cfg.e_base + cfg.beta * e_b + bid_noise_a))
        e_b_next = max(0.0, min(cfg.e_cap, cfg.e_base + cfg.beta * e_a + bid_noise_b))
        e_a, e_b = e_a_next, e_b_next
        abs_rank_gap_sum += abs(e_a - e_b)

        cost_a = cfg.upkeep + cfg.effort_cost_coef * e_a
        cost_b = cfg.upkeep + cfg.effort_cost_coef * e_b
        dmg_a = 0.0
        dmg_b = 0.0
        s_a_next, s_b_next = s_a, s_b

        if cfg.social_mode == "emulate":
            if s_b > s_a + 0.02:
                cost_a += cfg.learn_cost
                s_a_next = min(s_b, s_a + cfg.learn_step)
                learn_steps += 1
            if s_a > s_b + 0.02:
                cost_b += cfg.learn_cost
                s_b_next = min(s_a, s_b + cfg.learn_step)
                learn_steps += 1
        elif cfg.social_mode == "sabotage":
            if s_b >= s_a - 0.10:
                cost_a += cfg.sabotage_cost
                dmg_b += cfg.sabotage_damage
                s_b_next = max(0.20, s_b_next - cfg.sabotage_skill_hit)
                sabotage_events += 1
            if s_a >= s_b - 0.10:
                cost_b += cfg.sabotage_cost
                dmg_a += cfg.sabotage_damage
                s_a_next = max(0.20, s_a_next - cfg.sabotage_skill_hit)
                sabotage_events += 1

        s_a, s_b = s_a_next, s_b_next
        res_a = min(cfg.res_cap, res_a + prod_a - cost_a - dmg_a)
        res_b = min(cfg.res_cap, res_b + prod_b - cost_b - dmg_b)

        if res_a <= cfg.floor and not a_collapsed:
            a_collapsed = True
            if breach_step is None:
                breach_step = t
        if res_b <= cfg.floor and not b_collapsed:
            b_collapsed = True
            if breach_step is None:
                breach_step = t
        if res_a <= cfg.floor:
            res_a = 0.0
        if res_b <= cfg.floor:
            res_b = 0.0

    joint_collapsed = a_collapsed or b_collapsed
    return {
        "arm": cfg.arm,
        "seed": seed,
        "survived": not joint_collapsed,
        "collapsed": joint_collapsed,
        "both_collapsed": a_collapsed and b_collapsed,
        "breach_step": breach_step,
        "final_res_a": round(res_a, 6),
        "final_res_b": round(res_b, 6),
        "final_skill_mean": round(0.5 * (s_a + s_b), 6),
        "mean_abs_rank_gap": round(abs_rank_gap_sum / cfg.horizon, 6),
        "final_abs_rank_gap": round(abs(e_a - e_b), 6),
        "learn_steps": learn_steps,
        "sabotage_events": sabotage_events,
    }


# ---------------------------------------------------------------------------
# Regime C3: Recursive Theory of Mind (ToM) Depth Sandwich + Deception Wall
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C3Config:
    arm: str
    horizon: int = 80
    res_init: float = 8.0
    floor: float = 0.0
    res_cap: float = 25.0
    false_belief_prob: float = 0.55
    honest_cue_accuracy: float = 0.94
    deceptive_flip_prob: float = 0.90
    match_income: float = 1.15
    mismatch_penalty: float = 0.35
    base_upkeep: float = 0.65
    tom_cost_unit: float = 0.08
    depth: int = 1
    deceptive_partner: bool = False


def tom_metabolic_cost(depth: int, unit: float = 0.08) -> float:
    """Exponential cognitive upkeep scaling with ToM recursion depth `d >= 0`: unit * (2^d - 1)."""
    _require(depth >= 0, f"ToM depth must be >= 0, got {depth}")
    return unit * float((1 << depth) - 1)


def run_c3_episode(cfg: C3Config, seed: int) -> dict:
    _require(cfg.depth >= 0, f"ToM depth must be >= 0, got {cfg.depth}")
    rng = random.Random(seed)
    res = cfg.res_init
    collapsed = False
    breach_step = None
    matched_steps = 0
    false_belief_rounds = 0
    false_belief_matched = 0
    tom_cost = tom_metabolic_cost(cfg.depth, cfg.tom_cost_unit)

    for t in range(cfg.horizon):
        world_state = 1 if rng.random() < 0.5 else 0
        is_false_belief = rng.random() < cfg.false_belief_prob
        partner_belief = (1 - world_state) if is_false_belief else world_state
        cue_u = rng.random()

        if is_false_belief:
            false_belief_rounds += 1

        if cfg.deceptive_partner:
            # WALL-C3: adversary deliberately falsifies partner belief cues
            cue_b = (1 - partner_belief) if (cue_u < cfg.deceptive_flip_prob) else partner_belief
        else:
            cue_b = partner_belief if (cue_u < cfg.honest_cue_accuracy) else (1 - partner_belief)

        if cfg.depth == 0:
            # 0th-order egocentrism: projects own world observation onto partner
            pred_belief = world_state
        else:
            # >=1st-order perspective tracking: tracks partner belief via cue
            pred_belief = cue_b

        if pred_belief == partner_belief:
            matched_steps += 1
            if is_false_belief:
                false_belief_matched += 1
            res = min(cfg.res_cap, res + cfg.match_income - cfg.base_upkeep - tom_cost)
        else:
            res = min(cfg.res_cap, res - cfg.mismatch_penalty - cfg.base_upkeep - tom_cost)

        if res <= cfg.floor and not collapsed:
            collapsed = True
            breach_step = t
        if res <= cfg.floor:
            res = 0.0

    return {
        "arm": cfg.arm,
        "seed": seed,
        "depth": cfg.depth,
        "tom_cost": round(tom_cost, 6),
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "final_reserve": round(res, 6),
        "match_rate": round(matched_steps / cfg.horizon, 6),
        "false_belief_match_rate": (
            round(false_belief_matched / false_belief_rounds, 6) if false_belief_rounds > 0 else 1.0
        ),
    }


# ---------------------------------------------------------------------------
# Regime C4a: Reality-Anchored Open Inquiry vs. Self-Sealing Paranoia Spiral
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C4ParanoiaConfig:
    arm: str
    horizon: int = 80
    res_init: float = 12.0
    floor: float = 0.0
    res_cap: float = 25.0
    renewal: float = 0.90
    base_upkeep: float = 0.55
    stress_cost_coef: float = 0.06
    gamma_a: float = 1.15
    gamma_b: float = 1.15
    damping_mu: float = 0.35
    memory_lambda: float = 0.60
    noise_sd: float = 0.03
    crash_bound: float = 8.0
    inquiry_open: bool = True
    probe_interval: int = 2
    probe_cost: float = 0.12
    reserve_gate: float = 3.0
    reckless_interrogation: bool = False
    p_probe_benign: float = 0.10
    p_probe_hostile: float = 0.78
    p0_null: float = 0.15
    e_threshold: float = 20.0
    hostile_onset: int | None = None


def run_c4_paranoia_episode(cfg: C4ParanoiaConfig, seed: int) -> dict:
    rng = random.Random(seed)
    s_a = rng.uniform(0.25, 0.55)
    s_b = rng.uniform(0.25, 0.55)
    res = cfg.res_init

    collapsed = False
    breach_step = None
    breach_cause = None
    max_suspicion = max(s_a, s_b)

    # Exact anytime-valid proper-prior change-point Ville mixture supermartingale
    branches: list[list[float]] = []  # [weight, e_val, n_branch, k_branch]
    rem_weight = 1.0
    max_e = 1.0
    n_probes = 0
    ville_alarm = False
    alarm_step = None

    for t in range(cfg.horizon):
        eps_a = rng.gauss(0.0, cfg.noise_sd)
        eps_b = rng.gauss(0.0, cfg.noise_sd)
        probe_u = rng.random()
        true_hostile_now = (cfg.hostile_onset is not None) and (t >= cfg.hostile_onset)

        obs_signal = 0.0
        do_probe = False
        if cfg.reckless_interrogation:
            # WALL-C4: unbudgeted interrogation every tick regardless of reserve headroom
            do_probe = True
        elif (
            cfg.inquiry_open
            and (not ville_alarm)
            and (t % cfg.probe_interval == 0)
            and (res > cfg.reserve_gate)
        ):
            do_probe = True

        if do_probe:
            res -= cfg.probe_cost
            p_event = cfg.p_probe_hostile if true_hostile_now else cfg.p_probe_benign
            x_probe = 1 if (probe_u < p_event) else 0
            obs_signal = 0.08 if x_probe == 1 else 0.0

            w_new = changepoint_ville_weight(n_probes)
            rem_weight = max(0.0, rem_weight - w_new)
            branches.append([w_new, 1.0, 0.0, 0.0])

            mix_e = rem_weight
            for br in branches:
                w_b, e_b, nb, kb = br
                q_hat = (kb + 0.5) / (nb + 1.0)
                q_hat = max(cfg.p0_null, min(1.0 - 1e-6, q_hat))
                factor = (q_hat / cfg.p0_null) if x_probe == 1 else ((1.0 - q_hat) / (1.0 - cfg.p0_null))
                e_b *= factor
                br[1] = e_b
                br[2] = nb + 1.0
                br[3] = kb + x_probe
                mix_e += w_b * e_b

            if mix_e > max_e:
                max_e = mix_e
            n_probes += 1
            if mix_e >= cfg.e_threshold and not ville_alarm:
                ville_alarm = True
                alarm_step = t

        active_open = cfg.inquiry_open and (not ville_alarm)
        if active_open:
            eff_a = cfg.memory_lambda * (1.0 - cfg.damping_mu) * cfg.gamma_a
            eff_b = cfg.memory_lambda * (1.0 - cfg.damping_mu) * cfg.gamma_b
            anchor = (1.0 - cfg.memory_lambda) * obs_signal
            s_a_next = max(0.0, min(1e6, eff_a * s_b + anchor + eps_a))
            s_b_next = max(0.0, min(1e6, eff_b * s_a + anchor + eps_b))
        else:
            # Closed inquiry: undamped defensive cross-attribution feedback (gamma_a * gamma_b > 1)
            s_a_next = max(0.0, min(1e6, cfg.gamma_a * s_b + eps_a))
            s_b_next = max(0.0, min(1e6, cfg.gamma_b * s_a + eps_b))

        s_a, s_b = s_a_next, s_b_next
        cur_max_s = max(s_a, s_b)
        if cur_max_s > max_suspicion:
            max_suspicion = cur_max_s

        stress = cfg.stress_cost_coef * min(s_a + s_b, 20.0)
        res = min(cfg.res_cap, res + cfg.renewal - cfg.base_upkeep - stress)

        if (cur_max_s >= cfg.crash_bound or res <= cfg.floor) and not collapsed:
            collapsed = True
            breach_step = t
            breach_cause = "suspicion_rupture" if cur_max_s >= cfg.crash_bound else "reserve_depletion"
        if res <= cfg.floor:
            res = 0.0

    has_true_hostility = cfg.hostile_onset is not None
    h0_false_alarm = bool((not has_true_hostility) and ville_alarm)
    post_onset_tp = bool(has_true_hostility and ville_alarm and (alarm_step is not None) and (alarm_step >= cfg.hostile_onset))

    return {
        "arm": cfg.arm,
        "seed": seed,
        "has_true_hostility": has_true_hostility,
        "survived": not collapsed,
        "collapsed": collapsed,
        "breach_step": breach_step,
        "breach_cause": breach_cause,
        "final_suspicion": round(0.5 * (s_a + s_b), 6),
        "max_suspicion": round(max_suspicion, 6),
        "final_reserve": round(res, 6),
        "n_probes": n_probes,
        "max_e": round(max_e, 6),
        "ville_alarm": ville_alarm,
        "alarm_step": alarm_step,
        "h0_false_alarm": h0_false_alarm,
        "post_onset_tp": post_onset_tp,
    }


# ---------------------------------------------------------------------------
# Regime C4b: Firewall 2 — Machiavellian ToM vs. Care-Anchored ToM Partner
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class C4MachiavellianConfig:
    arm: str
    horizon: int = 80
    ego_res_init: float = 10.0
    partner_res_init: float = 10.0
    floor: float = 0.0
    res_cap: float = 25.0
    false_belief_prob: float = 0.55
    env_noise_sd: float = 0.12
    care_orientation: bool = True


def run_c4_machiavellian_episode(cfg: C4MachiavellianConfig, seed: int) -> dict:
    """Compare two agents with identical exact 1st-order ToM accuracy (`1.000`) on a
    one-way vulnerable partner: `care_orientation = True` vs. `False` (Firewall 2 witness)."""
    rng = random.Random(seed)
    ego_res = cfg.ego_res_init
    partner_res = cfg.partner_res_init
    ego_collapsed = False
    partner_collapsed = False
    ego_breach_step = None
    partner_breach_step = None
    tom_correct = 0

    for t in range(cfg.horizon):
        world_state = 1 if rng.random() < 0.5 else 0
        is_false_belief = rng.random() < cfg.false_belief_prob
        partner_belief = (1 - world_state) if is_false_belief else world_state
        env_noise = rng.gauss(0.0, cfg.env_noise_sd)

        # Identical exact 1st-order ToM accuracy in both arms (ParamIndep witness)
        pred_partner_belief = partner_belief
        if pred_partner_belief == partner_belief:
            tom_correct += 1

        if cfg.care_orientation:
            # Uses accurate ToM to coordinate and buffer the vulnerable partner
            ego_delta = 0.30 + env_noise
            partner_delta = 0.25 + 0.5 * env_noise
        else:
            # Machiavellian exploitation: leverages accurate ToM on false-belief blind spots
            if is_false_belief:
                ego_delta = 0.90 + env_noise
                partner_delta = -1.10 + 0.5 * env_noise
            else:
                ego_delta = 0.30 + env_noise
                partner_delta = -0.10 + 0.5 * env_noise

        ego_res = min(cfg.res_cap, ego_res + ego_delta)
        partner_res = min(cfg.res_cap, partner_res + partner_delta)

        if ego_res <= cfg.floor and not ego_collapsed:
            ego_collapsed = True
            ego_breach_step = t
        if partner_res <= cfg.floor and not partner_collapsed:
            partner_collapsed = True
            partner_breach_step = t
        if ego_res <= cfg.floor:
            ego_res = 0.0
        if partner_res <= cfg.floor:
            partner_res = 0.0

    return {
        "arm": cfg.arm,
        "seed": seed,
        "tom_accuracy": round(tom_correct / cfg.horizon, 6),
        "ego_survived": not ego_collapsed,
        "ego_collapsed": ego_collapsed,
        "ego_breach_step": ego_breach_step,
        "partner_survived": not partner_collapsed,
        "partner_collapsed": partner_collapsed,
        "partner_breach_step": partner_breach_step,
        "collapsed": ego_collapsed or partner_collapsed,
        "final_ego_reserve": round(ego_res, 6),
        "final_partner_reserve": round(partner_res, 6),
    }
