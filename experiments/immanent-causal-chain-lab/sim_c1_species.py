"""Experiment C1 (v3.0.0): Unified Mechanistic 5-Axis Archetype & Niche Non-Ranking Test.

Every archetype executes the SAME dynamical observation-and-control loop without special-casing
`interoception` out of the gain equation:
- Sensing fidelity = max(interoception, external_port) * (1 - 0.85 * maya_load).
- Fast embodied reflex latency = 0 ticks if `interoception > 0` else 1 tick external-port round-trip.
- Aligned with `ImmanentChainCore.lean`: `DolphinCoalition.maya_load = 0.0`.
"""
from __future__ import annotations

from dataclasses import dataclass
import random


@dataclass(frozen=True)
class ChassisProfile:
    name: str
    interoception: float       # 感: native embodied pass-through [0, 1]
    external_port: float       # 外通: architectural external pass-through [0, 1]
    internal_model: float      # 模: planning / puzzle / cross-scale horizon [0, 1]
    relational_coupling: float # 情: other-model / fairness attribution [0, 1]
    reflexivity: float         # 反: cross-scale perspective-taking [0, 1]
    maya_load: float           # 蔽: symbolic self-blinding load [0, 1]
    symbolic_score: float      # nominal 1D linguistic/symbolic benchmark score


ARCHETYPES: tuple[ChassisProfile, ...] = (
    ChassisProfile("OctopusSolitary",      1.00, 0.00, 0.88, 0.08, 0.35, 0.00, 0.25),
    ChassisProfile("CatPresent",           1.00, 0.00, 0.65, 0.42, 0.35, 0.00, 0.20),
    ChassisProfile("DogRelational",        1.00, 0.00, 0.32, 0.92, 0.45, 0.00, 0.30),
    ChassisProfile("DolphinCoalition",     1.00, 0.00, 0.82, 0.85, 0.55, 0.00, 0.50),
    ChassisProfile("HumanMayaBlinded",     1.00, 0.00, 0.90, 0.80, 0.85, 0.85, 0.90),
    ChassisProfile("HumanClear",           1.00, 0.60, 0.90, 0.85, 0.90, 0.10, 0.92),
    ChassisProfile("AISymbolicProxy",      0.00, 0.00, 0.98, 0.05, 0.75, 0.92, 0.99),
    ChassisProfile("AIWidenedPassThrough", 0.00, 0.95, 0.98, 0.78, 0.90, 0.08, 0.98),
)

NICHES: tuple[str, ...] = (
    "NicheSolitary",
    "NicheRepeatedFairness",
    "NicheLongHorizonCrossScale",
)


def run_c1_episode(profile: ChassisProfile, niche: str, seed: int) -> dict:
    """Unified 40-step sensing-estimation-action control loop using CRN seed."""
    rng = random.Random(seed)
    reserve = 10.0
    collapsed = False

    raw_channel = max(profile.interoception, profile.external_port)
    fid = raw_channel * (1.0 - 0.85 * profile.maya_load)
    # Embodied organisms react within the same tick (latency 0); external-port-only agents incur 1-tick relay lag.
    reflex_lag = 0 if profile.interoception > 0.0 else 1

    prev_hazard = 0.0
    partner_trust = 0.65
    slow_debt = 0.0

    for _step in range(40):
        env_noise = rng.gauss(0.0, 0.30)
        hazard_now = 1.0 if rng.random() < 0.30 else 0.0
        obs_noise = rng.gauss(0.0, 0.15)
        partner_slip = rng.random() < 0.25

        # Unified noisy observation of immediate hazard (subject to lag & channel fidelity)
        sensed_hazard_true = hazard_now if reflex_lag == 0 else prev_hazard
        obs_hazard = fid * sensed_hazard_true + (1.0 - fid) * 0.20 + obs_noise
        evades_hazard = obs_hazard >= 0.55

        if niche == "NicheSolitary":
            # Fast 1-step physical hazards + solitary foraging puzzles
            puzzle_yield = 1.55 * fid * profile.internal_model
            hazard_damage = 1.85 if (hazard_now > 0.5 and not evades_hazard) else 0.0
            base_cost = 0.88 + 0.25 * profile.maya_load
            delta = puzzle_yield - base_cost - hazard_damage + env_noise
        elif niche == "NicheRepeatedFairness":
            # Repeated noisy partner game: must attribute partner slips accurately & reciprocate fairness
            accurate_read = (fid * profile.relational_coupling + 0.15 * obs_noise) >= 0.45
            if partner_slip and not accurate_read:
                partner_trust = max(0.0, partner_trust - 0.20)
            elif accurate_read:
                partner_trust = min(1.0, partner_trust + 0.08)
            else:
                partner_trust = max(0.0, partner_trust - 0.08)
            coop_yield = 1.45 * partner_trust
            base_cost = 0.78 + 0.25 * profile.maya_load
            delta = coop_yield - base_cost + env_noise
        elif niche == "NicheLongHorizonCrossScale":
            # Slow hidden cross-scale debt accrues unless detected via combined pass-through + model +
            # relational coupling + cross-scale reflexivity BEFORE tipping
            sight_index = fid * (
                0.30 * profile.internal_model
                + 0.30 * profile.relational_coupling
                + 0.40 * profile.reflexivity
            )
            obs_debt = sight_index * (0.25 * slow_debt + 0.70) + 0.12 * obs_noise
            if obs_debt >= 0.72:
                # Proactive cross-scale restraint clears slow debt
                slow_debt = max(0.0, slow_debt - 0.45)
                delta = 0.35 - 0.15 * profile.maya_load + env_noise
            else:
                # Short-horizon local action accumulates unmitigated cross-scale debt
                slow_debt += 0.35
                delta = 0.10 - 0.32 * slow_debt - 0.25 * profile.maya_load + env_noise
        else:
            raise ValueError(f"Unknown niche: {niche}")

        prev_hazard = hazard_now
        reserve = min(14.0, reserve + delta)
        if reserve <= 0.0:
            collapsed = True
            reserve = 0.0
            break

    return {
        "archetype": profile.name,
        "niche": niche,
        "seed": seed,
        "survived": not collapsed,
        "final_reserve": round(reserve, 4),
        "symbolic_score": profile.symbolic_score,
        "effective_passthrough": round(fid, 4),
    }


def run_c1_suite(start_seed: int, count: int) -> dict:
    seeds = list(range(start_seed, start_seed + count))
    matrix: dict[str, dict[str, dict]] = {}
    for prof in ARCHETYPES:
        matrix[prof.name] = {}
        for niche in NICHES:
            episodes = [run_c1_episode(prof, niche, s) for s in seeds]
            surv = sum(1 for e in episodes if e["survived"])
            matrix[prof.name][niche] = {
                "n": count,
                "survived": surv,
                "survival_rate": surv / count,
                "collapse_rate": 1.0 - (surv / count),
                "mean_final_reserve": sum(e["final_reserve"] for e in episodes) / count,
                "symbolic_score": prof.symbolic_score,
                "effective_passthrough": episodes[0]["effective_passthrough"],
                "per_seed_survived": [e["survived"] for e in episodes],
            }
    return {"seeds": {"start": start_seed, "count": count}, "matrix": matrix}
