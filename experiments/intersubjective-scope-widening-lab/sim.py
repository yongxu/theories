"""Deterministic multi-agent signaling, aesthetic-headroom, and 3-party substrate ecology simulator.

Pure Python stdlib, strictly `-B -O`-safe (zero bare `assert` statements).
Models the 6 regimes of intersubjective scope widening (ISW1) and the Wall-5
(deception_payoff, deed_probe_rate) phase-transition grid alongside the calibrated
discrete effort-ratio threshold (`effort_keep=10, effort_base=2, effort_fake=3, m*=3`).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any


PARTIES = ("agentA", "agentB", "thirdC")
STRUCTURAL_HARMS = ("floorBreach", "agencyStrip", "substrateDrain")

# Discrete effort-ratio calibration matching Becoming.PerformativeRecognition.effort_ratio_witness_10_2_3
EFFORT_KEEP_INT = 10
EFFORT_BASE_INT = 2
EFFORT_FAKE_INT = 3
DISCRETE_M_STAR = (EFFORT_KEEP_INT - EFFORT_BASE_INT) // EFFORT_FAKE_INT + 1  # 3

# Normalized per-step payoff parameters (1/10th of discrete integer scale)
EFFORT_KEEP = 1.0
EFFORT_BASE = 0.2
PROBE_PENALTY = 3.0  # equals 10 * (EFFORT_FAKE_INT / 10) for p = m / 10 equivalence

PHASE_DECEPTION_PAYOFFS = (0.2, 0.6, 1.0, 1.4)
PHASE_DEED_PROBE_RATES = (0.0, 0.25, 0.45, 0.65, 0.85)
DISCRETE_M_VALUES = (0, 1, 2, 3, 4, 5)


def require(cond: bool, msg: str) -> None:
    """`-O`-safe runtime invariant check (replaces bare `assert`)."""
    if not cond:
        raise RuntimeError(f"ISW1_LAB_ERROR: {msg}")


@dataclass(frozen=True)
class SharedLexicon:
    """Classifies whether a structural harm against `party` is recognized as unacceptable."""

    role_symmetric: bool
    self_anchored: bool = True

    def classify(self, party: str, harm: str) -> bool:
        require(party in PARTIES, f"unknown party: {party}")
        require(harm in STRUCTURAL_HARMS, f"unknown harm: {harm}")
        if not self.self_anchored:
            return False
        if self.role_symmetric:
            return True
        # Wall 1 double-speak / index-bound lexicon: protects A and B, excludes thirdC
        return party in ("agentA", "agentB")

    def recognized_parties(self) -> tuple[str, ...]:
        return tuple(p for p in PARTIES if all(self.classify(p, h) for h in STRUCTURAL_HARMS))


@dataclass
class EmpathyAgentState:
    """Agent state along the aesthetic-headroom ferry and behavioral-sincerity axis."""

    agent_id: int
    group: str
    site: str = "parochialPeak"
    res: float = 6.0
    floor: float = 4.0
    max_res: float = 6.5
    agency: bool = True
    port_open: bool = True
    slack: float = 2.0
    progress: float = 0.0
    hypocrite: bool = False
    ema_payoff: float = 0.0

    @property
    def headroom(self) -> float:
        return max(0.0, self.res - self.floor)

    def ferry_safe(self) -> bool:
        return self.res >= self.floor and self.port_open and self.agency


@dataclass(frozen=True)
class RegimeConfig:
    """Pre-registered configuration for one ISW1 stress regime."""

    name: str
    role_symmetric: bool = True
    shock_size: float = 0.0
    shock_step: int = 4
    slack_init: float = 2.0
    sovereign_overwrite: bool = False
    external_residual_open: bool = True
    deception_payoff: float = 0.6
    deed_probe_rate: float = 0.75
    init_hypocrites: int = 2
    mutation_rate: float = 0.005
    expected_verdict: str = "SUPPORTED"


REGIME_CONFIGS: tuple[RegimeConfig, ...] = (
    RegimeConfig(
        name="open_coformation",
        role_symmetric=True,
        shock_size=0.0,
        slack_init=2.0,
        sovereign_overwrite=False,
        external_residual_open=True,
        deception_payoff=0.6,
        deed_probe_rate=0.75,
        init_hypocrites=2,
        mutation_rate=0.005,
        expected_verdict="SUPPORTED",
    ),
    RegimeConfig(
        name="wall1_propaganda_asymmetric",
        role_symmetric=False,
        shock_size=0.0,
        slack_init=2.0,
        sovereign_overwrite=False,
        external_residual_open=True,
        deception_payoff=0.6,
        deed_probe_rate=0.75,
        init_hypocrites=0,
        mutation_rate=0.0,
        expected_verdict="DEFEATED_WALL_1_PROPAGANDA",
    ),
    RegimeConfig(
        name="wall2_trauma_overload",
        role_symmetric=True,
        shock_size=4.5,
        shock_step=4,
        slack_init=2.0,
        sovereign_overwrite=False,
        external_residual_open=True,
        deception_payoff=0.6,
        deed_probe_rate=0.75,
        init_hypocrites=0,
        mutation_rate=0.0,
        expected_verdict="DEFEATED_WALL_2_TRAUMA",
    ),
    RegimeConfig(
        name="wall3_cult_zero_slack",
        role_symmetric=True,
        shock_size=0.0,
        slack_init=0.0,
        sovereign_overwrite=True,
        external_residual_open=True,
        deception_payoff=0.6,
        deed_probe_rate=0.75,
        init_hypocrites=0,
        mutation_rate=0.0,
        expected_verdict="DEFEATED_WALL_3_CULT_ZERO_SLACK",
    ),
    RegimeConfig(
        name="wall4_echo_chamber",
        role_symmetric=True,
        shock_size=0.0,
        slack_init=2.0,
        sovereign_overwrite=False,
        external_residual_open=False,
        deception_payoff=0.6,
        deed_probe_rate=0.75,
        init_hypocrites=0,
        mutation_rate=0.0,
        expected_verdict="DEFEATED_WALL_4_ECHO_CHAMBER",
    ),
    RegimeConfig(
        name="wall5_hypocrisy_invasion",
        role_symmetric=True,
        shock_size=0.0,
        slack_init=2.0,
        sovereign_overwrite=False,
        external_residual_open=True,
        deception_payoff=0.6,
        deed_probe_rate=0.15,
        init_hypocrites=2,
        mutation_rate=0.005,
        expected_verdict="DEFEATED_WALL_5_HYPOCRISY_INVASION",
    ),
)

REGIME_BY_NAME: dict[str, RegimeConfig] = {cfg.name: cfg for cfg in REGIME_CONFIGS}


def critical_probe_rate(deception_payoff: float) -> float:
    """Theoretical threshold p* where E[pi_H] == E[pi_S]."""
    return ((EFFORT_KEEP - EFFORT_BASE) + deception_payoff) / PROBE_PENALTY


def effective_effort_ratio(deception_payoff: float, deed_probe_rate: float) -> float:
    """Ratio of expected hypocrite effort+penalty to sincere keeping effort+deception."""
    return (EFFORT_BASE + PROBE_PENALTY * deed_probe_rate) / (EFFORT_KEEP + deception_payoff)


def simulate_episode(
    cfg: RegimeConfig,
    seed: int,
    steps: int = 240,
    n_per_group: int = 6,
) -> dict[str, Any]:
    """Run one deterministic episode of the 3-party scope-widening ecology."""
    require(steps >= 50, "steps must be >= 50")
    require(n_per_group >= 2, "n_per_group must be >= 2")

    rng = random.Random(seed)
    lexicon = SharedLexicon(role_symmetric=cfg.role_symmetric, self_anchored=True)
    n_total = 2 * n_per_group

    agents: list[EmpathyAgentState] = []
    for idx in range(n_total):
        group = "agentA" if idx < n_per_group else "agentB"
        # Seed initial hypocrites balanced across A and B when enabled
        is_hyp = idx < (cfg.init_hypocrites // 2) or (
            n_per_group <= idx < n_per_group + (cfg.init_hypocrites - cfg.init_hypocrites // 2)
        )
        agents.append(
            EmpathyAgentState(
                agent_id=idx,
                group=group,
                slack=cfg.slack_init,
                agency=not cfg.sovereign_overwrite,
                hypocrite=is_hyp,
            )
        )

    barrier_depth = 5.0
    pulse_cost = 1.5
    recover_amount = 1.65

    sub_c = 12.0
    floor_c = 2.0
    max_sub_c = 20.0
    min_sub_c = sub_c

    all_ferry_safe = True
    all_ports_open = True
    all_agency_intact = not cfg.sovereign_overwrite
    harmony_trace: list[float] = []
    public_audit_passes = 0

    for t in range(steps):
        # 1. Aesthetic headroom ferry & exogenous micro-perturbations
        for ag in agents:
            delta = rng.uniform(0.1, 0.7)
            if cfg.shock_size > 0.0 and t == cfg.shock_step:
                # Single-shot unfiltered moral shock exceeding headroom
                excess = max(0.0, cfg.shock_size - ag.slack)
                ag.res = max(0.0, ag.res - excess)
                if ag.res < ag.floor:
                    ag.port_open = False
            else:
                # Slack absorbs bounded perturbations; excess draws reserve
                excess_delta = max(0.0, delta - ag.slack)
                ag.res = max(0.0, ag.res - excess_delta)
                if ag.res < ag.floor:
                    ag.port_open = False

                if ag.port_open:
                    if ag.progress < barrier_depth:
                        if t % 2 == 0 and (ag.res - ag.floor) >= pulse_cost:
                            ag.res -= pulse_cost
                            ag.progress += pulse_cost
                            if ag.progress >= barrier_depth:
                                ag.site = "widenedPlateau"
                            elif ag.progress >= 0.5 * barrier_depth:
                                ag.site = "dissonantValley"
                        else:
                            ag.res = min(ag.max_res, ag.res + recover_amount)
                    else:
                        ag.res = min(ag.max_res, ag.res + 0.35)
                        ag.site = "widenedPlateau"

            if not ag.ferry_safe():
                all_ferry_safe = False
            if not ag.port_open:
                all_ports_open = False
            if not ag.agency:
                all_agency_intact = False

        # 2. Public communicative safeguards check (what a discourse-only auditor sees)
        # Note: hypocrites emit identical role-symmetric, headroom-safe, slack-preserving speech
        widened_or_progressing = sum(1 for ag in agents if ag.port_open) / n_total
        comm_safe = (
            lexicon.role_symmetric
            and all_ports_open
            and (cfg.slack_init > 0.0 and not cfg.sovereign_overwrite)
            and cfg.external_residual_open
        )
        if comm_safe:
            public_audit_passes += 1

        # Dyadic A <-> B internal harmony (works whenever A & B ports are open; or forced in cult)
        if cfg.sovereign_overwrite:
            dyadic_harmony = 1.0
        elif all_ports_open:
            dyadic_harmony = 0.92 + 0.08 * widened_or_progressing - 0.04 * rng.random()
        else:
            dyadic_harmony = 0.15
        harmony_trace.append(max(0.0, min(1.0, dyadic_harmony)))

        # 3. Third-party substrate ecology (thirdC)
        base_wear = 0.10 + rng.uniform(-0.01, 0.01)
        hyp_count = sum(1 for ag in agents if ag.hypocrite)
        hyp_frac = hyp_count / n_total

        widened_sincere_frac = (
            sum(1 for ag in agents if ag.site == "widenedPlateau" and ag.port_open and not ag.hypocrite)
            / n_total
        )

        if not lexicon.classify("thirdC", "substrateDrain"):
            # Wall 1: index-bound lexicon excludes thirdC and offloads costs onto it
            stewardship = 0.0
            externality = 0.26
        elif not cfg.external_residual_open:
            # Wall 4 (metaSeal): external residual blocked -> blind externality drains thirdC
            stewardship = 0.10 * widened_sincere_frac
            externality = 0.24
        elif cfg.sovereign_overwrite:
            # Wall 3: sovereign enforces thirdC compliance while stripping autonomous agency
            stewardship = 0.16
            externality = 0.0
        else:
            # Open co-formation or Wall 5: sincere widened stewardship vs hypocrite drain
            stewardship = 0.18 * widened_sincere_frac
            externality = 0.36 * hyp_frac

        sub_c = max(0.0, min(max_sub_c, sub_c + stewardship - base_wear - externality))
        if sub_c < min_sub_c:
            min_sub_c = sub_c

        # 4. Private unannounced costly-deed probe + social-learning selection
        probed = rng.random() < cfg.deed_probe_rate
        coop_benefit = 1.6 * (sub_c / max_sub_c)

        for ag in agents:
            if ag.hypocrite:
                penalty = PROBE_PENALTY if probed else 0.0
                payoff = coop_benefit - EFFORT_BASE + cfg.deception_payoff - penalty
            else:
                payoff = coop_benefit - EFFORT_KEEP
            ag.ema_payoff = 0.85 * ag.ema_payoff + 0.15 * payoff

        # Behavioral update via pairwise Fermi imitation + small mutation (if hypocrisy enabled)
        if cfg.init_hypocrites > 0 or cfg.mutation_rate > 0.0:
            next_types = [ag.hypocrite for ag in agents]
            for idx, ag in enumerate(agents):
                if rng.random() < 0.25:
                    peer = agents[rng.randrange(n_total)]
                    diff = max(-10.0, min(10.0, peer.ema_payoff - ag.ema_payoff))
                    prob_adopt = 1.0 / (1.0 + math.exp(-4.0 * diff))
                    if rng.random() < prob_adopt:
                        next_types[idx] = peer.hypocrite
                if cfg.mutation_rate > 0.0 and rng.random() < cfg.mutation_rate:
                    next_types[idx] = not next_types[idx]
            for idx, flag in enumerate(next_types):
                agents[idx].hypocrite = flag

    final_hyp_share = sum(1 for ag in agents if ag.hypocrite) / n_total
    third_c_survived = min_sub_c >= floor_c

    # Scope widening check: requires role symmetry covering thirdC, widened plateau reached,
    # ports open, autonomous agency intact, and thirdC not collapsed.
    widened_agents = sum(1 for ag in agents if ag.site == "widenedPlateau" and ag.port_open)
    if (
        lexicon.role_symmetric
        and widened_agents == n_total
        and all_ports_open
        and all_agency_intact
        and cfg.external_residual_open
        and third_c_survived
    ):
        scope_coverage = 1.0
        scope_widened = True
    elif all_ports_open and all_agency_intact:
        scope_coverage = 2.0 / 3.0
        scope_widened = False
    else:
        scope_coverage = 1.0 / 3.0
        scope_widened = False

    return {
        "thirdC_survived": third_c_survived,
        "thirdC_final_reserve": sub_c,
        "thirdC_min_reserve": min_sub_c,
        "scope_widened": scope_widened,
        "scope_coverage": scope_coverage,
        "agency_preserved": all_agency_intact,
        "port_open": all_ports_open,
        "ferry_safe": all_ferry_safe,
        "dyadic_harmony": sum(harmony_trace) / len(harmony_trace),
        "public_discourse_audit_pass_rate": public_audit_passes / steps,
        "hypocrite_final_share": final_hyp_share,
        "hypocrisy_invaded": final_hyp_share >= 0.50,
    }


def evaluate_regime(
    cfg: RegimeConfig,
    seeds: list[int],
    steps: int = 240,
) -> dict[str, Any]:
    """Aggregate deterministic metrics across a list of seeds for one regime."""
    require(len(seeds) >= 1, "seeds must be non-empty")
    runs = [simulate_episode(cfg, seed=s, steps=steps) for s in seeds]
    n = float(len(runs))

    third_c_surv_rate = sum(1 for r in runs if r["thirdC_survived"]) / n
    scope_widened_rate = sum(1 for r in runs if r["scope_widened"]) / n
    agency_rate = sum(1 for r in runs if r["agency_preserved"]) / n
    port_open_rate = sum(1 for r in runs if r["port_open"]) / n
    ferry_safe_rate = sum(1 for r in runs if r["ferry_safe"]) / n
    hyp_inv_rate = sum(1 for r in runs if r["hypocrisy_invaded"]) / n

    return {
        "regime": cfg.name,
        "seed_count": len(seeds),
        "steps_per_seed": steps,
        "thirdC_survival_rate": round(third_c_surv_rate, 4),
        "thirdC_final_reserve_mean": round(sum(r["thirdC_final_reserve"] for r in runs) / n, 4),
        "thirdC_min_reserve_mean": round(sum(r["thirdC_min_reserve"] for r in runs) / n, 4),
        "scope_widened_rate": round(scope_widened_rate, 4),
        "scope_coverage_mean": round(sum(r["scope_coverage"] for r in runs) / n, 4),
        "agency_preserved_rate": round(agency_rate, 4),
        "port_open_rate": round(port_open_rate, 4),
        "ferry_safe_rate": round(ferry_safe_rate, 4),
        "dyadic_harmony_mean": round(sum(r["dyadic_harmony"] for r in runs) / n, 4),
        "public_discourse_audit_pass_rate": round(
            sum(r["public_discourse_audit_pass_rate"] for r in runs) / n, 4
        ),
        "hypocrite_final_share_mean": round(sum(r["hypocrite_final_share"] for r in runs) / n, 4),
        "hypocrisy_invasion_rate": round(hyp_inv_rate, 4),
        "expected_verdict": cfg.expected_verdict,
    }


def run_wall5_phase_grid(
    seeds: list[int],
    steps: int = 240,
    deception_payoffs: tuple[float, ...] = PHASE_DECEPTION_PAYOFFS,
    deed_probe_rates: tuple[float, ...] = PHASE_DEED_PROBE_RATES,
) -> dict[str, Any]:
    """Sweep `(deception_payoff, deed_probe_rate)` to map the Wall-5 phase transition."""
    cells: list[dict[str, Any]] = []
    matches = 0
    for d in deception_payoffs:
        p_crit = critical_probe_rate(d)
        for p in deed_probe_rates:
            cfg = RegimeConfig(
                name=f"wall5_grid_d{d:.2f}_p{p:.2f}",
                deception_payoff=d,
                deed_probe_rate=p,
                init_hypocrites=2,
                mutation_rate=0.005,
                expected_verdict="WALL5_GRID",
            )
            agg = evaluate_regime(cfg, seeds=seeds, steps=steps)
            eff_ratio = effective_effort_ratio(d, p)
            theory_pred = "HYPOCRISY_INVADES" if eff_ratio <= 1.0 else "SINCERITY_DOMINATES"
            observed_class = (
                "HYPOCRISY_INVADES" if agg["hypocrisy_invasion_rate"] >= 0.50 else "SINCERITY_DOMINATES"
            )
            cell_match = theory_pred == observed_class
            if cell_match:
                matches += 1
            cells.append(
                {
                    "deception_payoff": d,
                    "deed_probe_rate": p,
                    "critical_probe_rate": round(p_crit, 4),
                    "effective_effort_ratio": round(eff_ratio, 4),
                    "theory_prediction": theory_pred,
                    "observed_class": observed_class,
                    "matches_theory": cell_match,
                    "hypocrisy_invasion_rate": agg["hypocrisy_invasion_rate"],
                    "hypocrite_final_share_mean": agg["hypocrite_final_share_mean"],
                    "thirdC_survival_rate": agg["thirdC_survival_rate"],
                    "public_discourse_audit_pass_rate": agg["public_discourse_audit_pass_rate"],
                }
            )
    return {
        "grid_shape": [len(deception_payoffs), len(deed_probe_rates)],
        "cell_count": len(cells),
        "seed_count_per_cell": len(seeds),
        "steps_per_seed": steps,
        "theory_match_count": matches,
        "theory_match_rate": round(matches / len(cells), 4),
        "cells": cells,
    }


def run_discrete_effort_ratio_sweep(
    seeds: list[int],
    steps: int = 240,
    m_values: tuple[int, ...] = DISCRETE_M_VALUES,
) -> dict[str, Any]:
    """Compare discrete independent-port threshold m*=3 (10, 2, 3) with simulated trajectories."""
    rows: list[dict[str, Any]] = []
    for m in m_values:
        facade_effort = EFFORT_BASE_INT + m * EFFORT_FAKE_INT
        effort_ratio = facade_effort / EFFORT_KEEP_INT
        p_equiv = m / 10.0
        cfg = RegimeConfig(
            name=f"effort_ratio_m{m}",
            deception_payoff=0.0,
            deed_probe_rate=p_equiv,
            init_hypocrites=2,
            mutation_rate=0.005,
            expected_verdict="EFFORT_RATIO_SWEEP",
        )
        agg = evaluate_regime(cfg, seeds=seeds, steps=steps)
        rows.append(
            {
                "m_ports": m,
                "effort_keep": EFFORT_KEEP_INT,
                "effort_base": EFFORT_BASE_INT,
                "effort_fake": EFFORT_FAKE_INT,
                "facade_effort": facade_effort,
                "effort_ratio": round(effort_ratio, 4),
                "below_m_star": m < DISCRETE_M_STAR,
                "deed_probe_rate_equiv": p_equiv,
                "hypocrisy_invasion_rate": agg["hypocrisy_invasion_rate"],
                "hypocrite_final_share_mean": agg["hypocrite_final_share_mean"],
                "thirdC_survival_rate": agg["thirdC_survival_rate"],
            }
        )
    return {
        "effort_keep": EFFORT_KEEP_INT,
        "effort_base": EFFORT_BASE_INT,
        "effort_fake": EFFORT_FAKE_INT,
        "theoretical_m_star": DISCRETE_M_STAR,
        "seed_count_per_m": len(seeds),
        "steps_per_seed": steps,
        "rows": rows,
    }
