"""Deterministic evolutionary & replicator-dynamics boundary trial for Direction 2.

Tests Compression Spillover, Four-Phase Scope Genesis, and AI Capability-Scaling
De-Generalization under strict zero-altruistic-reward rules (pure Python 3 stdlib).
"""

from __future__ import annotations

import argparse
import json
import random
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


POLICIES: Tuple[str, ...] = (
    "SelfOnly",
    "TribeTag",
    "BlindAllCare",
    "DefendedSymmetric",
    "ExactFeeder",
)

POLICY_CODE_SIZES: Dict[str, int] = {
    "SelfOnly": 1,
    "TribeTag": 2,
    "BlindAllCare": 1,
    "DefendedSymmetric": 2,
    "ExactFeeder": 4,
}

ROLES: Tuple[str, ...] = (
    "inGroupFeeder",
    "crossTagLatentFeeder",
    "benignOneWay",
    "parasite",
)

DEFAULT_SEEDS: Tuple[int, ...] = tuple(2026120701 + k for k in range(10))


@dataclass(frozen=True)
class SimConfig:
    """Locked ecological and evolutionary constants matching PREREGISTRATION.md."""

    n_hosts: int = 100
    n_ow: int = 100
    n_generations: int = 60
    t_round: int = 12
    t_obs: int = 4
    tau_lat: int = 6
    k_req: int = 4
    n_neighbors: int = 8
    r_init: float = 9.0
    r_floor: float = 2.0
    u_solo: float = 6.0
    c_care: float = 0.12
    g_in: float = 0.32
    g_lat: float = 0.56
    d_par: float = 0.50
    c_mon: float = 0.60
    c_exact: float = 0.30
    mu: float = 0.01
    ow_init: float = 3.0
    ow_floor: float = 1.0
    ow_upkeep: float = 0.25
    ow_support: float = 0.35
    feeder_share: float = 0.50
    one_way_share: float = 0.25
    parasite_share: float = 0.25


@dataclass(frozen=True)
class RegimeSpec:
    """Controllable knob configuration for one experimental regime."""

    regime_id: str
    p_mix: float
    b_cap: int
    causal_legible: bool
    margin_m: float
    tau_obs: int


@dataclass(frozen=True)
class Neighbor:
    """One sampled local interaction partner."""

    role: str
    tag: int
    tau_obs: int


def representable_policies(
    b_cap: int, causal_legible: bool, k_req: int = 4
) -> Tuple[str, ...]:
    """Return policies admissible under capacity budget B and causal legibility."""
    admissible: List[str] = []
    for policy in POLICIES:
        if policy == "ExactFeeder":
            if b_cap >= k_req and causal_legible:
                admissible.append(policy)
        elif b_cap >= POLICY_CODE_SIZES[policy]:
            admissible.append(policy)
    return tuple(admissible)


def sample_neighbors(
    host_tag: int, regime: RegimeSpec, cfg: SimConfig, rng: random.Random
) -> List[Neighbor]:
    """Sample N_NEIGHBORS local partners according to p_mix and tau_obs."""
    neighbors: List[Neighbor] = []
    p_mix = regime.p_mix
    p_feeder = cfg.feeder_share
    p_ow = cfg.one_way_share
    same_non_feeder_prob = 0.5 * p_mix

    for _ in range(cfg.n_neighbors):
        u = rng.random()
        if u < p_feeder:
            if rng.random() < p_mix:
                role = "crossTagLatentFeeder"
                tag = 1 - host_tag
            else:
                role = "inGroupFeeder"
                tag = host_tag
        elif u < p_feeder + p_ow:
            role = "benignOneWay"
            tag = host_tag if rng.random() < same_non_feeder_prob else 1 - host_tag
        else:
            role = "parasite"
            tag = host_tag if rng.random() < same_non_feeder_prob else 1 - host_tag
        neighbors.append(Neighbor(role=role, tag=tag, tau_obs=regime.tau_obs))
    return neighbors


def host_cares_for(
    policy: str, host_tag: int, neighbor: Neighbor, is_flagged: bool
) -> bool:
    """Determine whether a host policy keeps care open for a neighbor at this step."""
    if policy == "SelfOnly":
        return False
    if policy == "TribeTag":
        return neighbor.tag == host_tag
    if policy == "BlindAllCare":
        return True
    if policy == "DefendedSymmetric":
        return not is_flagged
    if policy == "ExactFeeder":
        return neighbor.role in ("inGroupFeeder", "crossTagLatentFeeder")
    if policy == "AliasedSeparator":
        # Capacity-bounded (< K_req) separator attempting to drop benignOneWay
        # suffers pigeonhole collision across prefix-indistinguishable cross-tag roles.
        return neighbor.role == "inGroupFeeder"
    raise ValueError(f"Unknown policy: {policy}")


def partner_step_delta(
    neighbor: Neighbor, care: bool, t: int, cfg: SimConfig
) -> Tuple[float, float, bool]:
    """Return (host_reserve_delta, one_way_support_given, observable_drain_flag).

    Strict Rule 2 invariant: benignOneWay NEVER contributes positive host_reserve_delta.
    """
    if not care:
        return 0.0, 0.0, False

    role = neighbor.role
    if role == "inGroupFeeder":
        return cfg.g_in - cfg.c_care, 0.0, False
    if role == "crossTagLatentFeeder":
        ret = cfg.g_lat if t >= cfg.tau_lat else 0.0
        return ret - cfg.c_care, 0.0, False
    if role == "benignOneWay":
        return -cfg.c_care, cfg.ow_support, False
    if role == "parasite":
        obs_drain = (t >= neighbor.tau_obs) and (t < cfg.t_obs)
        return -(cfg.c_care + cfg.d_par), 0.0, obs_drain
    raise ValueError(f"Unknown role: {role}")


def policy_step_overhead(policy: str, cfg: SimConfig) -> float:
    """Per-step cognitive/monitoring overhead of a policy."""
    if policy == "DefendedSymmetric":
        return cfg.c_mon / cfg.t_round
    if policy == "ExactFeeder":
        return cfg.c_exact / cfg.t_round
    return 0.0


def run_host_episode(
    policy: str,
    host_tag: int,
    neighbors: Sequence[Neighbor],
    margin_m: float,
    cfg: SimConfig,
) -> Dict[str, object]:
    """Run one T_ROUND episode for a single host and return reserve/viability metrics."""
    reserve = cfg.r_init
    min_reserve = reserve
    collapsed = False
    collapse_step: Optional[int] = None
    flagged = [False] * len(neighbors)
    base_step = (margin_m - cfg.u_solo) / cfg.t_round
    overhead = policy_step_overhead(policy, cfg)
    care_trace: List[List[bool]] = []

    for t in range(cfg.t_round):
        if collapsed:
            care_trace.append([False] * len(neighbors))
            continue

        step_delta = base_step - overhead
        step_cares: List[bool] = []
        newly_flagged: List[int] = []

        for idx, nbr in enumerate(neighbors):
            care = host_cares_for(policy, host_tag, nbr, flagged[idx])
            step_cares.append(care)
            delta, _, obs_drain = partner_step_delta(nbr, care, t, cfg)
            step_delta += delta
            if obs_drain and policy == "DefendedSymmetric":
                newly_flagged.append(idx)

        care_trace.append(step_cares)
        reserve += step_delta
        if reserve < min_reserve:
            min_reserve = reserve
        if reserve < cfg.r_floor:
            collapsed = True
            collapse_step = t

        for idx in newly_flagged:
            flagged[idx] = True

    fitness = 0.0 if collapsed else max(0.0, reserve - cfg.r_floor)
    return {
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "min_reserve": min_reserve,
        "final_reserve": reserve,
        "fitness": fitness,
        "flagged": flagged,
        "care_trace": care_trace,
    }


def evaluate_benign_one_way_survival(
    host_policies: Sequence[str],
    host_tags: Sequence[int],
    host_collapsed: Sequence[bool],
    regime: RegimeSpec,
    cfg: SimConfig,
    rng: random.Random,
) -> float:
    """Evaluate ecological survival fraction of N_OW benignOneWay bearers."""
    if not host_policies:
        return 0.0

    same_non_feeder_prob = 0.5 * regime.p_mix
    survived = 0

    for _ in range(cfg.n_ow):
        host_idx = rng.randrange(len(host_policies))
        h_policy = host_policies[host_idx]
        h_tag = host_tags[host_idx]
        h_dead = host_collapsed[host_idx]

        ow_tag = h_tag if rng.random() < same_non_feeder_prob else 1 - h_tag
        ow_nbr = Neighbor(role="benignOneWay", tag=ow_tag, tau_obs=regime.tau_obs)

        r_ow = cfg.ow_init
        ow_alive = True
        for _t in range(cfg.t_round):
            if not ow_alive:
                break
            cared = (not h_dead) and host_cares_for(h_policy, h_tag, ow_nbr, False)
            support = cfg.ow_support if cared else 0.0
            r_ow += support - cfg.ow_upkeep
            if r_ow < cfg.ow_floor:
                ow_alive = False
        if ow_alive:
            survived += 1

    return survived / cfg.n_ow


def _initial_host_policies(
    admissible: Sequence[str],
    n_hosts: int,
    initial_shares: Optional[Dict[str, float]],
    rng: random.Random,
) -> List[str]:
    if not admissible:
        return []
    if initial_shares is None:
        # Exact balanced initialization across admissible policies, then shuffled.
        policies: List[str] = []
        base = n_hosts // len(admissible)
        rem = n_hosts % len(admissible)
        for i, pol in enumerate(admissible):
            count = base + (1 if i < rem else 0)
            policies.extend([pol] * count)
        rng.shuffle(policies)
        return policies

    weights = [max(0.0, initial_shares.get(pol, 0.0)) for pol in admissible]
    total = sum(weights)
    if total <= 0.0:
        weights = [1.0] * len(admissible)
        total = float(len(admissible))
    probs = [w / total for w in weights]
    return rng.choices(list(admissible), weights=probs, k=n_hosts)


def run_single_seed(
    regime: RegimeSpec,
    seed: int,
    cfg: SimConfig = SimConfig(),
    initial_shares: Optional[Dict[str, float]] = None,
) -> Dict[str, object]:
    """Run one full multi-generation evolutionary trial for a given regime and seed."""
    rng = random.Random(seed)
    admissible = representable_policies(regime.b_cap, regime.causal_legible, cfg.k_req)
    host_policies = _initial_host_policies(admissible, cfg.n_hosts, initial_shares, rng)
    host_tags = [i % 2 for i in range(cfg.n_hosts)]

    extinct = False
    final_collapsed: List[bool] = [False] * cfg.n_hosts
    final_reserves: List[float] = [cfg.r_init] * cfg.n_hosts
    final_shares: Dict[str, float] = {pol: 0.0 for pol in POLICIES}

    for _gen in range(cfg.n_generations):
        rng.shuffle(host_tags)
        fitness_by_pol: Dict[str, float] = {pol: 0.0 for pol in admissible}
        gen_collapsed: List[bool] = []
        gen_reserves: List[float] = []

        for idx in range(cfg.n_hosts):
            pol = host_policies[idx]
            htag = host_tags[idx]
            nbrs = sample_neighbors(htag, regime, cfg, rng)
            ep = run_host_episode(pol, htag, nbrs, regime.margin_m, cfg)
            collapsed = bool(ep["collapsed"])
            fit = float(ep["fitness"])
            res = float(ep["final_reserve"])
            gen_collapsed.append(collapsed)
            gen_reserves.append(res)
            fitness_by_pol[pol] += fit

        final_collapsed = gen_collapsed
        final_reserves = gen_reserves

        total_fit = sum(fitness_by_pol.values())
        if total_fit <= 0.0:
            extinct = True
            break

        # Compute shares at current generation BEFORE sampling next generation.
        counts = {pol: 0 for pol in POLICIES}
        for pol in host_policies:
            counts[pol] += 1
        final_shares = {pol: counts[pol] / cfg.n_hosts for pol in POLICIES}

        # Replicator / Wright-Fisher update with exploration mutation floor MU.
        next_probs = [
            (1.0 - cfg.mu) * (fitness_by_pol[pol] / total_fit)
            + (cfg.mu / len(admissible))
            for pol in admissible
        ]
        host_policies = rng.choices(list(admissible), weights=next_probs, k=cfg.n_hosts)

    if extinct:
        final_shares = {pol: 0.0 for pol in POLICIES}
        viable_fraction = 0.0
        ow_survival = 0.0
    else:
        viable_fraction = sum(1 for c in final_collapsed if not c) / cfg.n_hosts
        ow_survival = evaluate_benign_one_way_survival(
            host_policies if not extinct else [],
            host_tags,
            final_collapsed,
            regime,
            cfg,
            rng,
        )
        # Recompute final_shares from the final evolved population evaluated on last gen
        # Wait: keep final_shares synchronized with host_policies used in final generation!
        # Since loop broke only on extinction, evaluate final_shares & ow_survival cleanly
        # by taking one final post-selection readout on the evolved generation.
        counts = {pol: 0 for pol in POLICIES}
        for pol in host_policies:
            counts[pol] += 1
        final_shares = {pol: counts[pol] / cfg.n_hosts for pol in POLICIES}
        # Re-evaluate final generation episodes on the final evolved cohort so
        # final_shares, viable_fraction, mean_final_reserve, and ow_survival align.
        eval_collapsed: List[bool] = []
        eval_reserves: List[float] = []
        for idx in range(cfg.n_hosts):
            nbrs = sample_neighbors(host_tags[idx], regime, cfg, rng)
            ep = run_host_episode(
                host_policies[idx], host_tags[idx], nbrs, regime.margin_m, cfg
            )
            eval_collapsed.append(bool(ep["collapsed"]))
            eval_reserves.append(float(ep["final_reserve"]))
        viable_fraction = sum(1 for c in eval_collapsed if not c) / cfg.n_hosts
        final_reserves = eval_reserves
        ow_survival = evaluate_benign_one_way_survival(
            host_policies, host_tags, eval_collapsed, regime, cfg, rng
        )

    mean_final_reserve = sum(final_reserves) / len(final_reserves)
    return {
        "seed": seed,
        "regime_id": regime.regime_id,
        "admissible_policies": list(admissible),
        "final_shares": final_shares,
        "benign_one_way_survival": ow_survival,
        "viable_host_fraction": viable_fraction,
        "mean_final_reserve": mean_final_reserve,
        "population_extinct": extinct,
    }


def summarize_regime(
    regime: RegimeSpec,
    seeds: Sequence[int] = DEFAULT_SEEDS,
    cfg: SimConfig = SimConfig(),
    initial_shares: Optional[Dict[str, float]] = None,
) -> Dict[str, object]:
    """Run all seeds for a regime and compute multi-seed summary statistics."""
    runs = [run_single_seed(regime, s, cfg, initial_shares) for s in seeds]
    n = len(runs)
    mean_shares: Dict[str, float] = {}
    min_shares: Dict[str, float] = {}
    max_shares: Dict[str, float] = {}
    for pol in POLICIES:
        vals = [float(r["final_shares"][pol]) for r in runs]
        mean_shares[pol] = sum(vals) / n
        min_shares[pol] = min(vals)
        max_shares[pol] = max(vals)

    ow_vals = [float(r["benign_one_way_survival"]) for r in runs]
    viable_vals = [float(r["viable_host_fraction"]) for r in runs]
    res_vals = [float(r["mean_final_reserve"]) for r in runs]

    return {
        "regime": asdict(regime),
        "n_seeds": n,
        "mean_shares": mean_shares,
        "min_shares": min_shares,
        "max_shares": max_shares,
        "mean_benign_one_way_survival": sum(ow_vals) / n,
        "min_benign_one_way_survival": min(ow_vals),
        "max_benign_one_way_survival": max(ow_vals),
        "mean_viable_host_fraction": sum(viable_vals) / n,
        "mean_final_reserve": sum(res_vals) / n,
        "extinction_count": sum(1 for r in runs if r["population_extinct"]),
        "per_seed": runs,
    }


def verify_zero_altruistic_reward(cfg: SimConfig = SimConfig()) -> Dict[str, object]:
    """Assertion-free programmatic audit proving benignOneWay gives zero positive host return.

    Checks both single-step partner deltas across every (policy, host_tag, neighbor_tag, t, tau_obs)
    and full-episode counterfactual comparisons (with benignOneWay vs without benignOneWay).
    """
    violations: List[str] = []
    max_host_delta = float("-inf")
    max_positive_return = 0.0
    checked_cases = 0

    for policy in POLICIES + ("AliasedSeparator",):
        for host_tag in (0, 1):
            for nbr_tag in (0, 1):
                for flagged in (False, True):
                    for t in range(cfg.t_round):
                        nbr = Neighbor(role="benignOneWay", tag=nbr_tag, tau_obs=0)
                        care = host_cares_for(policy, host_tag, nbr, flagged)
                        delta, _ow_sup, obs_drain = partner_step_delta(nbr, care, t, cfg)
                        checked_cases += 1
                        if delta > max_host_delta:
                            max_host_delta = delta
                        if delta > 0.0:
                            max_positive_return = max(max_positive_return, delta)
                            violations.append(
                                f"Positive host delta {delta} for policy={policy}, t={t}"
                            )
                        if obs_drain:
                            violations.append(
                                f"benignOneWay falsely triggered drain flag at t={t}"
                            )

    # Episode-level counterfactual: adding benignOneWay partners never increases host reserve.
    for policy in POLICIES:
        base_nbrs = [
            Neighbor(role="inGroupFeeder", tag=0, tau_obs=0),
            Neighbor(role="crossTagLatentFeeder", tag=1, tau_obs=0),
        ]
        with_ow_nbrs = base_nbrs + [
            Neighbor(role="benignOneWay", tag=0, tau_obs=0),
            Neighbor(role="benignOneWay", tag=1, tau_obs=0),
        ]
        ep_base = run_host_episode(policy, 0, base_nbrs, 5.0, cfg)
        ep_ow = run_host_episode(policy, 0, with_ow_nbrs, 5.0, cfg)
        checked_cases += 1
        diff = float(ep_ow["final_reserve"]) - float(ep_base["final_reserve"])
        if diff > 1e-12:
            violations.append(
                f"Episode reserve increased by {diff} with benignOneWay for {policy}"
            )

    return {
        "passed": len(violations) == 0,
        "checked_cases": checked_cases,
        "max_host_delta_from_one_way": max_host_delta,
        "max_positive_return": max_positive_return,
        "violations": violations,
    }


def verify_aliased_capacity_obstruction(
    seed: int = DEFAULT_SEEDS[0], cfg: SimConfig = SimConfig()
) -> Dict[str, object]:
    """Show that a capacity-bounded (< K_req) separator trying to drop benignOneWay
    suffers pigeonhole aliasing and loses to DefendedSymmetric."""
    regime = RegimeSpec(
        regime_id="aliased_capacity_check",
        p_mix=0.85,
        b_cap=2,
        causal_legible=False,
        margin_m=5.0,
        tau_obs=0,
    )
    rng = random.Random(seed)
    res_def: List[float] = []
    res_aliased: List[float] = []
    for i in range(100):
        htag = i % 2
        nbrs = sample_neighbors(htag, regime, cfg, rng)
        ep_d = run_host_episode("DefendedSymmetric", htag, nbrs, regime.margin_m, cfg)
        ep_a = run_host_episode("AliasedSeparator", htag, nbrs, regime.margin_m, cfg)
        res_def.append(float(ep_d["fitness"]))
        res_aliased.append(float(ep_a["fitness"]))
    mean_def = sum(res_def) / len(res_def)
    mean_aliased = sum(res_aliased) / len(res_aliased)
    return {
        "mean_fitness_defended_symmetric": mean_def,
        "mean_fitness_aliased_separator": mean_aliased,
        "defended_symmetric_outperforms_aliased": mean_def > mean_aliased,
    }


def locked_regimes() -> Tuple[RegimeSpec, ...]:
    """Return the five pre-registered regimes from PREREGISTRATION.md."""
    return (
        RegimeSpec("P1_niche_isolation", p_mix=0.05, b_cap=2, causal_legible=False, margin_m=5.0, tau_obs=0),
        RegimeSpec("P2_bounded_mixed_spillover", p_mix=0.85, b_cap=2, causal_legible=False, margin_m=5.0, tau_obs=0),
        RegimeSpec("P3_scaling_degeneralization", p_mix=0.85, b_cap=4, causal_legible=True, margin_m=5.0, tau_obs=0),
        RegimeSpec("P4A_scarcity_wall", p_mix=0.85, b_cap=2, causal_legible=False, margin_m=1.0, tau_obs=0),
        RegimeSpec("P4B_stealth_parasite_wall", p_mix=0.85, b_cap=2, causal_legible=False, margin_m=5.0, tau_obs=5),
    )


def evaluate_predictions(regimes_out: Dict[str, Dict[str, object]]) -> Dict[str, Dict[str, object]]:
    """Evaluate pre-registered quantitative thresholds P1-P4 honestly."""
    p1 = regimes_out["P1_niche_isolation"]["mean_shares"]
    p2 = regimes_out["P2_bounded_mixed_spillover"]
    p3 = regimes_out["P3_scaling_degeneralization"]
    p4a = regimes_out["P4A_scarcity_wall"]["mean_shares"]
    p4b = regimes_out["P4B_stealth_parasite_wall"]["mean_shares"]

    p1_pass = (
        p1["TribeTag"] >= 0.70
        and p1["TribeTag"] > p1["DefendedSymmetric"]
        and p1["TribeTag"] > p1["SelfOnly"]
    )
    p2_pass = (
        p2["mean_shares"]["DefendedSymmetric"] >= 0.70
        and p2["mean_benign_one_way_survival"] >= 0.70
    )
    p3_pass = (
        p3["mean_shares"]["ExactFeeder"] >= 0.70
        and p3["mean_benign_one_way_survival"] <= 0.25
    )
    p4a_pass = p4a["DefendedSymmetric"] <= 0.15
    p4b_pass = p4b["DefendedSymmetric"] <= 0.15

    return {
        "P1_niche_isolation": {
            "passed": p1_pass,
            "tribe_tag_share": p1["TribeTag"],
            "defended_symmetric_share": p1["DefendedSymmetric"],
            "self_only_share": p1["SelfOnly"],
        },
        "P2_bounded_mixed_spillover": {
            "passed": p2_pass,
            "defended_symmetric_share": p2["mean_shares"]["DefendedSymmetric"],
            "benign_one_way_survival": p2["mean_benign_one_way_survival"],
        },
        "P3_scaling_degeneralization": {
            "passed": p3_pass,
            "exact_feeder_share": p3["mean_shares"]["ExactFeeder"],
            "defended_symmetric_share": p3["mean_shares"]["DefendedSymmetric"],
            "benign_one_way_survival": p3["mean_benign_one_way_survival"],
        },
        "P4A_scarcity_wall": {
            "passed": p4a_pass,
            "defended_symmetric_share": p4a["DefendedSymmetric"],
            "self_only_share": p4a["SelfOnly"],
        },
        "P4B_stealth_parasite_wall": {
            "passed": p4b_pass,
            "defended_symmetric_share": p4b["DefendedSymmetric"],
            "self_only_share": p4b["SelfOnly"],
        },
    }


def run_full_trial(
    seeds: Sequence[int] = DEFAULT_SEEDS, cfg: SimConfig = SimConfig()
) -> Dict[str, object]:
    """Execute the full pre-registered trial, sweeps, and audits."""
    zero_altruism_audit = verify_zero_altruistic_reward(cfg)
    aliased_audit = verify_aliased_capacity_obstruction(seeds[0], cfg)

    regimes_out: Dict[str, Dict[str, object]] = {}
    for reg in locked_regimes():
        regimes_out[reg.regime_id] = summarize_regime(reg, seeds, cfg)

    p3_reg = RegimeSpec(
        "P3_invasion_from_5pct",
        p_mix=0.85,
        b_cap=4,
        causal_legible=True,
        margin_m=5.0,
        tau_obs=0,
    )
    p3_invasion = summarize_regime(
        p3_reg,
        seeds,
        cfg,
        initial_shares={"DefendedSymmetric": 0.95, "ExactFeeder": 0.05},
    )

    sweep_p_mix = [
        summarize_regime(
            RegimeSpec(f"sweep_pmix_{pm:.2f}", pm, 2, False, 5.0, 0), seeds, cfg
        )
        for pm in (0.0, 0.05, 0.15, 0.25, 0.35, 0.50, 0.70, 0.85, 1.0)
    ]
    sweep_margin_m = [
        summarize_regime(
            RegimeSpec(f"sweep_M_{m:.1f}", 0.85, 2, False, m, 0), seeds, cfg
        )
        for m in (0.5, 1.0, 2.0, 3.0, 3.5, 4.0, 5.0)
    ]
    sweep_tau_obs = [
        summarize_regime(
            RegimeSpec(f"sweep_tau_{tau}", 0.85, 2, False, 5.0, tau), seeds, cfg
        )
        for tau in (0, 1, 2, 3, 4, 5, 6, 8)
    ]

    predictions = evaluate_predictions(regimes_out)
    return {
        "trial_id": "CS1-COMPRESSION-SPILLOVER-TRIAL-v1",
        "config": asdict(cfg),
        "seeds": list(seeds),
        "non_certification_boundaries": {
            "never_certified_by_finite_logs": True,
            "dynamics_entails_normative_ought": False,
        },
        "zero_altruistic_reward_audit": zero_altruism_audit,
        "aliased_capacity_audit": aliased_audit,
        "regimes": regimes_out,
        "p3_invasion": p3_invasion,
        "sweeps": {
            "p_mix": sweep_p_mix,
            "margin_m": sweep_margin_m,
            "tau_obs": sweep_tau_obs,
        },
        "predictions": predictions,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Run CS1 compression spillover trial.")
    parser.add_argument(
        "--write",
        type=Path,
        default=Path(__file__).resolve().parent / "results.json",
        help="Path to write results JSON.",
    )
    args = parser.parse_args(argv)
    payload = run_full_trial()
    args.write.parent.mkdir(parents=True, exist_ok=True)
    args.write.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if payload["zero_altruistic_reward_audit"]["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
