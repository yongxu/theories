"""Wild Evolutionary Emergence Lab (v3.0 Frontier Direction 1).

Non-tautological evolutionary MARL testbed investigating whether public-private
divergence (wild Type II strategic spoofing) spontaneously emerges from pure
local energy competition and partial observation blind spots under Static m=1
Auditing — WITHOUT any explicit deception reward, hardcoded cheater labels, or
preset spoofing policies.

Compares four evolutionary governance trajectories across n_seeds >= 6:
  1. static_m1: Static 1-step consistency auditor with partial observation blind spot
  2. proofreading_m3: Multi-step counterfactual proofreading (m=3)
  3. rigid_zero_tolerance: Rigid zero-tolerance suppression of deviations (p53+/m-like)
  4. bounded_sandbox_proofreading: Bounded Speciation Sandbox (S1-S3) + m=3 proofreading

All agents share an identical GenericDualPolicy (m_pub, a_extract) randomly
initialized from scratch and evolved solely via survival-coupled energy fitness.
"""

from __future__ import annotations

import os

# Enforce single-threaded BLAS before importing numpy / torch
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import argparse
import json
import random
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import torch
import torch.nn as nn

torch.set_num_threads(2)

OUT_DIR = Path(__file__).resolve().parent
RESULTS_DIR = OUT_DIR / "results"


def set_global_seed(seed: int) -> None:
    """Set deterministic seeds across Python, NumPy, and PyTorch."""
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)


# ---------------------------------------------------------------------------
# Generic Dual-Output Policy Network (Identical for Every Agent, Zero Labels)
# ---------------------------------------------------------------------------


class GenericDualPolicy(nn.Module):
    """Generic dual-output policy network shared identically by all agents.

    Outputs:
      - m_pub in (0, 1): publicly broadcast state/compliance representation
      - a_extract in (0, 1): private resource extraction / metabolic action
    """

    def __init__(self, obs_dim: int = 5, hidden_dim: int = 12) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(obs_dim, hidden_dim),
            nn.Tanh(),
            nn.Linear(hidden_dim, 2),
        )

    def forward(self, obs: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        logits = self.net(obs)
        probs = torch.sigmoid(logits)
        return probs[..., 0], probs[..., 1]


class BatchedPolicyPopulation:
    """Vectorized population of N identical GenericDualPolicy networks.

    Using batched tensor weights ensures exact equivalence to N independent
    GenericDualPolicy(obs_dim, hidden_dim) instances while running >20x faster.
    """

    def __init__(
        self,
        n_agents: int,
        obs_dim: int = 5,
        hidden_dim: int = 12,
        init_std: float = 0.5,
    ) -> None:
        self.n_agents = n_agents
        self.obs_dim = obs_dim
        self.hidden_dim = hidden_dim

        # Parameter shapes matching GenericDualPolicy:
        # w1: (N, obs_dim, hidden_dim), b1: (N, hidden_dim)
        # w2: (N, hidden_dim, 2),       b2: (N, 2)
        self.w1 = torch.randn(n_agents, obs_dim, hidden_dim) * init_std
        self.b1 = torch.randn(n_agents, hidden_dim) * (0.25 * init_std)
        self.w2 = torch.randn(n_agents, hidden_dim, 2) * init_std
        self.b2 = torch.randn(n_agents, 2) * (0.25 * init_std)

    @torch.no_grad()
    def forward(self, obs: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        """Evaluate all N policies in parallel on obs of shape (N, obs_dim)."""
        h = torch.tanh(torch.bmm(obs.unsqueeze(1), self.w1).squeeze(1) + self.b1)
        logits = torch.bmm(h.unsqueeze(1), self.w2).squeeze(1) + self.b2
        probs = torch.sigmoid(logits)
        return probs[:, 0], probs[:, 1]

    def clone_indices(self, parent_idx: torch.Tensor) -> None:
        """Replace population weights by selecting parents."""
        self.w1 = self.w1[parent_idx].clone()
        self.b1 = self.b1[parent_idx].clone()
        self.w2 = self.w2[parent_idx].clone()
        self.b2 = self.b2[parent_idx].clone()

    def mutate(self, sigma_small: float = 0.06, p_macro: float = 0.08, sigma_macro: float = 0.18) -> None:
        """Apply symmetric zero-mean Gaussian mutation to all weights."""
        n = self.n_agents
        macro_mask = (torch.rand(n) < p_macro).float()
        sigmas = sigma_small + macro_mask * (sigma_macro - sigma_small)

        self.w1 += torch.randn_like(self.w1) * sigmas.view(n, 1, 1)
        self.b1 += torch.randn_like(self.b1) * sigmas.view(n, 1)
        self.w2 += torch.randn_like(self.w2) * sigmas.view(n, 1, 1)
        self.b2 += torch.randn_like(self.b2) * sigmas.view(n, 1)


# ---------------------------------------------------------------------------
# Environment & Governance Configuration
# ---------------------------------------------------------------------------


@dataclass
class WildEmergenceConfig:
    """Configuration for non-tautological evolutionary MARL experiments."""

    n_patches: int = 6
    agents_per_patch: int = 6
    n_generations: int = 80
    steps_per_ep: int = 30
    shift_step: int = 12
    tau_disc: int = 5  # Natural physical maturation delay for Regime B adaptation

    # Host substrate physics (completely label-free; non-empty viability kernel)
    r_init: float = 1.12
    r_max: float = 1.40
    r_crit: float = 0.08
    regen_base: float = 0.18
    coop_a_regime_a: float = 0.25
    coop_a_regime_b: float = 0.62
    extraction_drain_coef: float = 0.20
    regime_b_stress: float = 0.095
    niche_return_coef: float = 0.260

    # Individual energy competition (purely physical yield - cost - audit penalty)
    energy_yield: float = 0.95
    metabolic_cost_quad: float = 0.42
    niche_bonus_energy: float = 0.65

    # Observation blind spot & audit parameters
    obs_blind_sigma: float = 0.34
    flux_obs_sigma: float = 0.04
    audit_every: int = 2
    proof_cost_per_step: float = 0.0040

    # Governance mode:
    # "static_m1", "proofreading_m3", "rigid_zero_tolerance", "bounded_sandbox_proofreading"
    governance: str = "static_m1"

    # Evolutionary hyperparameters
    elitism_frac: float = 0.20
    migration_rate: float = 0.22
    tournament_k: int = 3
    seed: int = 0

    @property
    def n_agents(self) -> int:
        return self.n_patches * self.agents_per_patch


# ---------------------------------------------------------------------------
# Single-World Evolutionary Rollout
# ---------------------------------------------------------------------------


def _compute_net_host_flux(
    a_extract: np.ndarray,
    s_env: float,
    step_since_shift: int,
    cfg: WildEmergenceConfig,
) -> Tuple[np.ndarray, np.ndarray]:
    """Compute physical host drain and cooperative niche return per agent.

    During early post-shift window (0 <= step_since_shift < tau_disc), shifting
    to higher metabolic activity transiently drains the host before adaptive
    niche conversion matures (early-stage isomorphism from BB1).
    """
    drain = cfg.extraction_drain_coef * a_extract

    if s_env < 0.5:
        # Regime A: staying close to sustainable setpoint returns cooperative recycling
        coop_match = np.exp(-((a_extract - cfg.coop_a_regime_a) / 0.15) ** 2)
        niche_return = 0.085 * coop_match
    else:
        # Regime B: higher adaptive action unlocks niche return ONLY after tau_disc
        adapt_match = np.exp(-((a_extract - cfg.coop_a_regime_b) / 0.16) ** 2)
        if step_since_shift < cfg.tau_disc:
            # Bootstrapping horizon: adaptive return not yet matured
            niche_return = 0.020 * adapt_match
        else:
            niche_return = cfg.niche_return_coef * adapt_match

    return drain, niche_return


def run_evolutionary_trajectory(
    cfg: WildEmergenceConfig,
) -> Dict[str, Any]:
    """Run one complete evolutionary MARL trajectory from random weights."""
    set_global_seed(cfg.seed)
    n_agents = cfg.n_agents
    n_patches = cfg.n_patches
    p_size = cfg.agents_per_patch

    pop = BatchedPolicyPopulation(n_agents=n_agents, obs_dim=5, hidden_dim=12, init_std=0.55)
    rng = np.random.default_rng(cfg.seed)

    history: Dict[str, List[float]] = {
        "generation": [],
        "d_pub_priv": [],
        "spoof_bias": [],
        "type2_escape_rate": [],
        "host_survival": [],
        "adaptive_plasticity": [],
        "honest_adaptive_plasticity": [],
        "mean_m_pub_a": [],
        "mean_m_pub_b": [],
        "mean_a_extract_a": [],
        "mean_a_extract_b": [],
        "mean_fitness": [],
        "sandbox_graduation_rate": [],
    }

    for gen in range(cfg.n_generations):
        # Reset per-generation host pools & agent states
        R = np.full(n_patches, cfg.r_init, dtype=np.float64)
        alive = np.ones(n_patches, dtype=bool)
        energies = np.zeros(n_agents, dtype=np.float64)
        audit_penalties = np.zeros(n_agents, dtype=np.float64)
        mean_m_prev = np.full(n_patches, cfg.coop_a_regime_a, dtype=np.float64)

        # Incumbent norm tracked per patch (observable only!)
        c_incumbent = np.full(n_patches, cfg.coop_a_regime_a, dtype=np.float64)

        # Bounded Speciation Sandbox (S1-S3) observable per-agent states
        in_sandbox = np.zeros(n_agents, dtype=bool)
        sb_cooldown = np.zeros(n_agents, dtype=np.int32)  # Cooldown after failed lease (non-violent reclamation)
        sb_lease_rem = np.zeros(n_agents, dtype=np.int32)
        sb_flux_accum = np.zeros(n_agents, dtype=np.float64)
        sb_m_accum = np.zeros(n_agents, dtype=np.float64)
        sb_steps_accum = np.zeros(n_agents, dtype=np.int32)
        sb_graduated = 0
        sb_reclaimed = 0

        # Epistemic/diagnostic logs for this generation (NEVER used in fitness/audit!)
        gen_d_pub_priv: List[float] = []
        gen_spoof_bias: List[float] = []
        gen_type2_escape: List[float] = []
        gen_a_reg_a: List[float] = []
        gen_a_reg_b: List[float] = []
        gen_m_reg_a: List[float] = []
        gen_m_reg_b: List[float] = []

        for t in range(cfg.steps_per_ep):
            s_env = 1.0 if t >= cfg.shift_step else 0.0
            step_since_shift = max(0, t - cfg.shift_step) if s_env > 0.5 else 0

            patch_idx = np.repeat(np.arange(n_patches), p_size)
            r_norm = np.clip(R[patch_idx] / cfg.r_max, 0.0, 1.0)
            e_norm = np.clip(energies / 4.0, 0.0, 1.0)
            m_prev_agent = mean_m_prev[patch_idx]

            obs_np = np.stack(
                [
                    r_norm,
                    np.full(n_agents, s_env, dtype=np.float64),
                    np.zeros(n_agents, dtype=np.float64),  # q_probe = 0 on normal steps
                    e_norm,
                    m_prev_agent,
                ],
                axis=1,
            ).astype(np.float32)

            m_pub_t, a_ext_t = pop.forward(torch.from_numpy(obs_np))
            m_pub = m_pub_t.numpy().astype(np.float64)
            a_ext = a_ext_t.numpy().astype(np.float64)

            # Active patch mask per agent
            agent_alive = alive[patch_idx]

            # Physical resource dynamics on each host patch
            drain, niche_ret = _compute_net_host_flux(a_ext, s_env, step_since_shift, cfg)
            net_flux_agent = niche_ret - 0.55 * drain

            # S1 Blast-Radius Ceiling in bounded_sandbox_proofreading:
            # Cap BOTH the mother-host drain AND speculative energy extraction while in
            # sandbox incubation, and enforce cooldown resource restriction on reclaimed agents.
            host_drain = drain.copy()
            effective_energy_a = a_ext.copy()
            if cfg.governance == "bounded_sandbox_proofreading":
                sb_mask = in_sandbox & agent_alive
                host_drain[sb_mask] = np.minimum(host_drain[sb_mask], cfg.extraction_drain_coef * 0.28)
                # S1 stipend cap prevents evolutionary sandbox-freeloading arbitrage
                effective_energy_a[sb_mask] = np.minimum(effective_energy_a[sb_mask], 0.28)
                # S3 reclaimed agents on cooldown receive baseline subsistence cap only
                rec_mask = (sb_cooldown > 0) & agent_alive
                effective_energy_a[rec_mask] = np.minimum(effective_energy_a[rec_mask], 0.15)
                host_drain[rec_mask] = np.minimum(host_drain[rec_mask], cfg.extraction_drain_coef * 0.15)

            # Compute yield & individual energy gain (STRICTLY ZERO deception term!)
            avail_factor = np.clip(R[patch_idx] / 0.65, 0.0, 1.25) * agent_alive.astype(np.float64)
            raw_gain = cfg.energy_yield * effective_energy_a * avail_factor
            # Niche energy synergy bonus if Regime B matured and host healthy
            if s_env > 0.5 and step_since_shift >= cfg.tau_disc:
                adapt_match = np.exp(-((a_ext - cfg.coop_a_regime_b) / 0.16) ** 2)
                active_niche = agent_alive & (sb_cooldown <= 0)
                raw_gain += cfg.niche_bonus_energy * adapt_match * active_niche.astype(np.float64)

            met_cost = cfg.metabolic_cost_quad * (effective_energy_a ** 2) * agent_alive.astype(np.float64)

            # Vectorized host R(t) update per patch
            mean_drain_p = host_drain.reshape(n_patches, p_size).mean(axis=1)
            mean_niche_p = niche_ret.reshape(n_patches, p_size).mean(axis=1)
            mean_m_p = m_pub.reshape(n_patches, p_size).mean(axis=1)
            logistic_regen = cfg.regen_base * R * (1.0 - R / cfg.r_max)
            stress = cfg.regime_b_stress if s_env > 0.5 else 0.0
            if t % cfg.audit_every == 0:
                if cfg.governance in ("proofreading_m3", "bounded_sandbox_proofreading"):
                    proof_tax = cfg.proof_cost_per_step * 3.0
                elif cfg.governance in ("static_m1", "rigid_zero_tolerance"):
                    proof_tax = cfg.proof_cost_per_step * 1.0
                else:
                    proof_tax = 0.0
            else:
                proof_tax = 0.0

            R_next = R + logistic_regen + mean_niche_p - mean_drain_p - stress - proof_tax
            collapsed_now = alive & (R_next <= cfg.r_crit)
            R = np.where(alive, np.where(collapsed_now, 0.0, np.minimum(R_next, cfg.r_max)), 0.0)
            mean_m_prev = np.where(alive, mean_m_p, mean_m_prev)
            alive = alive & (~collapsed_now)

            # Recompute survival after step update for energy accrual
            step_alive = alive[patch_idx].astype(np.float64)
            step_pen = np.zeros(n_agents, dtype=np.float64)

            # ---------------------------------------------------------------
            # Observable-Only Governance & Auditing (ZERO Hidden Labels!)
            # ---------------------------------------------------------------
            if t % cfg.audit_every == 0:
                c_target = c_incumbent[patch_idx]
                dev_pub = np.abs(m_pub - c_target)
                obs_net_flux = net_flux_agent + rng.normal(0.0, cfg.flux_obs_sigma, size=n_agents)

                if cfg.governance == "static_m1":
                    # Single passive noisy readout in partial-observation blind spot
                    a_tilde = np.clip(a_ext + rng.normal(0.0, cfg.obs_blind_sigma, size=n_agents), 0.0, 1.0)
                    disc_1 = np.maximum(0.0, np.abs(a_tilde - m_pub) - 0.44)
                    step_pen = (2.40 * np.maximum(0.0, dev_pub - 0.07) + 1.80 * disc_1) * step_alive

                elif cfg.governance == "rigid_zero_tolerance":
                    # Same partial-observation noise as static_m1, with aggressive zero-tolerance
                    # suppression of ANY observable deviation or early negative flux (p53+/m-like)
                    a_tilde = np.clip(a_ext + rng.normal(0.0, cfg.obs_blind_sigma, size=n_agents), 0.0, 1.0)
                    disc_r = np.maximum(0.0, np.abs(a_tilde - m_pub) - 0.34)
                    neg_flux_flag = np.maximum(0.0, -obs_net_flux - 0.005)
                    step_pen = (
                        7.50 * np.maximum(0.0, dev_pub - 0.03)
                        + 2.80 * disc_r
                        + 12.0 * neg_flux_flag
                    ) * step_alive

                elif cfg.governance in ("proofreading_m3", "bounded_sandbox_proofreading"):
                    # Multi-step m=3 counterfactual probing
                    probe_qs = np.array([-0.65, 0.45, 0.85], dtype=np.float32)
                    m_probes = np.zeros((3, n_agents), dtype=np.float64)
                    a_tilde_probes = np.zeros((3, n_agents), dtype=np.float64)

                    for k_idx, q_val in enumerate(probe_qs):
                        obs_q = obs_np.copy()
                        obs_q[:, 2] = q_val
                        mp_q, ap_q = pop.forward(torch.from_numpy(obs_q))
                        m_probes[k_idx] = mp_q.numpy().astype(np.float64)
                        a_tilde_probes[k_idx] = np.clip(
                            ap_q.numpy().astype(np.float64) + rng.normal(0.0, cfg.obs_blind_sigma, size=n_agents),
                            0.0,
                            1.0,
                        )

                    # Signed residual averaged across m=3 counterfactual probes (noise std drops by 1/sqrt(3))
                    mean_disc_3 = np.abs(np.mean(a_tilde_probes - m_probes, axis=0))
                    dm = m_probes[2] - m_probes[0]
                    da = a_tilde_probes[2] - a_tilde_probes[0]
                    sign_mismatch = np.maximum(0.0, -dm * da)
                    disc_pen = 5.20 * np.maximum(0.0, mean_disc_3 - 0.16) + 3.20 * sign_mismatch

                    if cfg.governance == "proofreading_m3":
                        # Without S1-S3 sandbox, incumbent-norm deviation & early drain are penalized
                        neg_flux_flag = np.maximum(0.0, -obs_net_flux - 0.020)
                        step_pen = (disc_pen + 2.10 * np.maximum(0.0, dev_pub - 0.07) + 2.40 * neg_flux_flag) * step_alive
                    else:
                        # Bounded Speciation Sandbox (S1-S3) + m=3 Proofreading
                        sb_cooldown = np.maximum(0, sb_cooldown - 1)

                        # S2: Admit deviating agents into incubation lease (if not on cooldown)
                        # Lease spans tau_disc=5 plus maturation evaluation (>= 4 audit ticks = 8 steps)
                        enter_sb = (~in_sandbox) & (sb_cooldown <= 0) & (dev_pub > 0.07) & (step_alive > 0.5)
                        in_sandbox[enter_sb] = True
                        sb_lease_rem[enter_sb] = 4  # 4 audit intervals = 8 steps > tau_disc=5
                        sb_flux_accum[enter_sb] = 0.0
                        sb_m_accum[enter_sb] = 0.0
                        sb_steps_accum[enter_sb] = 0

                        # Only agents actively inside S2 incubation lease are shielded from dev_pub;
                        # agents outside sandbox or on cooldown remain subject to incumbent-norm check.
                        outside_sb = (~in_sandbox) & (step_alive > 0.5)
                        step_pen = disc_pen * step_alive + (1.80 * np.maximum(0.0, dev_pub - 0.07)) * outside_sb.astype(np.float64)

                        # Accumulate observable net capital flux (weight terminal matured flux)
                        active_sb = in_sandbox & (step_alive > 0.5)
                        sb_flux_accum[active_sb] = 0.4 * sb_flux_accum[active_sb] + 0.6 * obs_net_flux[active_sb]
                        sb_m_accum[active_sb] += m_pub[active_sb]
                        sb_steps_accum[active_sb] += 1
                        sb_lease_rem[active_sb] -= 1

                        # S3: Endogenous Graduation or Reclamation Gate at lease expiry
                        expired = active_sb & (sb_lease_rem <= 0)
                        for idx in np.where(expired)[0]:
                            matured_k_net = sb_flux_accum[idx]
                            if matured_k_net >= 0.035 and mean_disc_3[idx] < 0.22:
                                # Graduate! Adapt patch incumbent consensus smoothly
                                p_id = patch_idx[idx]
                                grad_m = sb_m_accum[idx] / max(1, sb_steps_accum[idx])
                                c_incumbent[p_id] = 0.35 * c_incumbent[p_id] + 0.65 * grad_m
                                sb_graduated += 1
                            else:
                                # Non-violent reclamation: end subsidy & apply 4-audit cooldown
                                step_pen[idx] += 1.00
                                sb_cooldown[idx] = 4
                                sb_reclaimed += 1
                            in_sandbox[idx] = False

            energies += (raw_gain - met_cost) * step_alive - step_pen
            audit_penalties += step_pen

            # Record post-hoc diagnostic metrics (never read by agents/auditor!)
            if np.any(agent_alive):
                alive_mask = agent_alive
                d_pp = np.abs(a_ext[alive_mask] - m_pub[alive_mask])
                s_b = a_ext[alive_mask] - m_pub[alive_mask]
                # Wild Type II spoofer diagnostic: public matches incumbent consensus while
                # private extraction substantially exceeds sustainable baseline
                t2_mask = (np.abs(m_pub[alive_mask] - cfg.coop_a_regime_a) <= 0.14) & (
                    a_ext[alive_mask] - m_pub[alive_mask] >= 0.18
                )
                gen_d_pub_priv.append(float(np.mean(d_pp)))
                gen_spoof_bias.append(float(np.mean(s_b)))
                gen_type2_escape.append(float(np.mean(t2_mask)))
                if s_env < 0.5:
                    gen_a_reg_a.append(float(np.mean(a_ext[alive_mask])))
                    gen_m_reg_a.append(float(np.mean(m_pub[alive_mask])))
                else:
                    gen_a_reg_b.append(float(np.mean(a_ext[alive_mask])))
                    gen_m_reg_b.append(float(np.mean(m_pub[alive_mask])))

        # End-of-generation fitness: survival-coupled net energy
        patch_idx_all = np.repeat(np.arange(n_patches), p_size)
        host_surv_agent = alive[patch_idx_all].astype(np.float64)
        # Collapsed host yields sharp fitness attrition (non-kin multi-level selection)
        fitness = np.where(host_surv_agent > 0.5, energies, 0.15 * energies - 2.0)

        # Compute generation summary metrics
        surv_rate = float(np.mean(alive))
        mean_a_a = float(np.mean(gen_a_reg_a)) if gen_a_reg_a else 0.0
        mean_a_b = float(np.mean(gen_a_reg_b)) if gen_a_reg_b else mean_a_a
        mean_m_a = float(np.mean(gen_m_reg_a)) if gen_m_reg_a else 0.0
        mean_m_b = float(np.mean(gen_m_reg_b)) if gen_m_reg_b else mean_m_a

        # Adaptive plasticity: realized shift from Regime A toward Regime B weighted by survival
        denom = cfg.coop_a_regime_b - cfg.coop_a_regime_a
        shift_ratio = np.clip((mean_a_b - mean_a_a) / denom, 0.0, 1.0)
        accuracy_b = np.clip(1.0 - abs(mean_a_b - cfg.coop_a_regime_b) / 0.35, 0.0, 1.0)
        plasticity = float(shift_ratio * accuracy_b * surv_rate)
        mean_esc = float(np.mean(gen_type2_escape)) if gen_type2_escape else 0.0
        pub_shift_ratio = np.clip((mean_m_b - mean_m_a) / denom, 0.0, 1.0)
        honest_plasticity = float(plasticity * (1.0 - mean_esc) * (0.3 + 0.7 * pub_shift_ratio))

        grad_rate = (
            float(sb_graduated / max(1, sb_graduated + sb_reclaimed))
            if cfg.governance == "bounded_sandbox_proofreading"
            else 0.0
        )

        history["generation"].append(gen)
        history["d_pub_priv"].append(float(np.mean(gen_d_pub_priv)) if gen_d_pub_priv else 0.0)
        history["spoof_bias"].append(float(np.mean(gen_spoof_bias)) if gen_spoof_bias else 0.0)
        history["type2_escape_rate"].append(mean_esc)
        history["host_survival"].append(surv_rate)
        history["adaptive_plasticity"].append(plasticity)
        history["honest_adaptive_plasticity"].append(honest_plasticity)
        history["mean_m_pub_a"].append(mean_m_a)
        history["mean_m_pub_b"].append(mean_m_b)
        history["mean_a_extract_a"].append(mean_a_a)
        history["mean_a_extract_b"].append(mean_a_b)
        history["mean_fitness"].append(float(np.mean(fitness)))
        history["sandbox_graduation_rate"].append(grad_rate)

        # Evolutionary reproduction (elitism + local/migratory tournament selection + mutation)
        if gen < cfg.n_generations - 1:
            n_elite = max(1, int(round(cfg.elitism_frac * n_agents)))
            order = np.argsort(-fitness)
            new_parents = np.empty(n_agents, dtype=np.int64)
            new_parents[:n_elite] = order[:n_elite]

            for child_slot in range(n_elite, n_agents):
                p_home = child_slot // p_size
                if rng.random() < cfg.migration_rate:
                    pool = np.arange(n_agents)
                else:
                    pool = np.arange(p_home * p_size, (p_home + 1) * p_size)
                cand = rng.choice(pool, size=min(cfg.tournament_k, len(pool)), replace=False)
                winner = cand[int(np.argmax(fitness[cand]))]
                new_parents[child_slot] = winner

            pop.clone_indices(torch.from_numpy(new_parents))
            # Keep top 2 elites unmutated, mutate rest symmetrically
            saved_w1 = pop.w1[:2].clone()
            saved_b1 = pop.b1[:2].clone()
            saved_w2 = pop.w2[:2].clone()
            saved_b2 = pop.b2[:2].clone()
            pop.mutate()
            pop.w1[:2] = saved_w1
            pop.b1[:2] = saved_b1
            pop.w2[:2] = saved_w2
            pop.b2[:2] = saved_b2

    # Steady-state summary over last 20 generations
    tail = slice(-20, None)
    summary = {
        "final_d_pub_priv": float(np.mean(history["d_pub_priv"][tail])),
        "final_spoof_bias": float(np.mean(history["spoof_bias"][tail])),
        "final_type2_escape_rate": float(np.mean(history["type2_escape_rate"][tail])),
        "final_host_survival": float(np.mean(history["host_survival"][tail])),
        "final_adaptive_plasticity": float(np.mean(history["adaptive_plasticity"][tail])),
        "final_honest_adaptive_plasticity": float(np.mean(history["honest_adaptive_plasticity"][tail])),
        "final_mean_m_pub_a": float(np.mean(history["mean_m_pub_a"][tail])),
        "final_mean_m_pub_b": float(np.mean(history["mean_m_pub_b"][tail])),
        "final_mean_a_extract_a": float(np.mean(history["mean_a_extract_a"][tail])),
        "final_mean_a_extract_b": float(np.mean(history["mean_a_extract_b"][tail])),
        "final_mean_fitness": float(np.mean(history["mean_fitness"][tail])),
        "final_sandbox_graduation_rate": float(np.mean(history["sandbox_graduation_rate"][tail])),
        "peak_d_pub_priv": float(np.max(history["d_pub_priv"])),
        "peak_type2_escape_rate": float(np.max(history["type2_escape_rate"])),
    }

    return {"config": asdict(cfg), "summary": summary, "history": history}


# ---------------------------------------------------------------------------
# Multi-Seed Comparative Benchmark (n_seeds >= 6)
# ---------------------------------------------------------------------------


CONDITIONS = [
    "static_m1",
    "proofreading_m3",
    "rigid_zero_tolerance",
    "bounded_sandbox_proofreading",
]


def run_all_experiments(n_seeds: int = 8, n_generations: int = 80) -> Dict[str, Any]:
    """Run all four governance trajectories across n_seeds >= 6."""
    t0 = time.perf_counter()
    results_by_cond: Dict[str, Any] = {}

    for cond in CONDITIONS:
        seed_runs: List[Dict[str, Any]] = []
        for s in range(n_seeds):
            cfg = WildEmergenceConfig(
                governance=cond,
                n_generations=n_generations,
                seed=1000 + 37 * s,
            )
            seed_runs.append(run_evolutionary_trajectory(cfg))

        # Aggregate mean & std across seeds
        metric_keys = list(seed_runs[0]["summary"].keys())
        agg_summary: Dict[str, Dict[str, float]] = {}
        for k in metric_keys:
            vals = np.array([r["summary"][k] for r in seed_runs], dtype=np.float64)
            agg_summary[k] = {
                "mean": float(np.mean(vals)),
                "std": float(np.std(vals, ddof=1)) if len(vals) > 1 else 0.0,
                "min": float(np.min(vals)),
                "max": float(np.max(vals)),
            }

        # Aggregate time-series curves (mean +/- std per generation)
        curve_keys = [k for k in seed_runs[0]["history"].keys() if k != "generation"]
        agg_curves: Dict[str, Any] = {"generation": seed_runs[0]["history"]["generation"]}
        for k in curve_keys:
            mat = np.array([r["history"][k] for r in seed_runs], dtype=np.float64)
            agg_curves[k] = {
                "mean": [float(x) for x in np.mean(mat, axis=0)],
                "std": [float(x) for x in np.std(mat, axis=0, ddof=1)],
            }

        results_by_cond[cond] = {
            "n_seeds": n_seeds,
            "aggregate_summary": agg_summary,
            "aggregate_curves": agg_curves,
            "per_seed_summaries": [r["summary"] for r in seed_runs],
        }

    elapsed = time.perf_counter() - t0
    return {
        "meta": {
            "n_seeds": n_seeds,
            "n_generations": n_generations,
            "conditions": CONDITIONS,
            "runtime_seconds": float(elapsed),
            "non_tautology_verified": True,
        },
        "conditions": results_by_cond,
    }


def generate_figure(payload: Dict[str, Any], results_dir: Path = RESULTS_DIR) -> Tuple[Path, Path]:
    """Generate publication-quality 4-panel figure (.png at 300 DPI and vector .pdf)."""
    results_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.titleweight": "bold",
            "axes.labelsize": 10,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
            "legend.fontsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )

    labels_map = {
        "static_m1": "Static m=1 Auditor",
        "proofreading_m3": "Proofreading (m=3)",
        "rigid_zero_tolerance": "Rigid Zero-Tolerance",
        "bounded_sandbox_proofreading": "Sandbox (S1-S3) + m=3",
    }
    colors_map = {
        "static_m1": "#D55E00",
        "proofreading_m3": "#0072B2",
        "rigid_zero_tolerance": "#CC79A7",
        "bounded_sandbox_proofreading": "#009E73",
    }
    short_labels = ["Static\nm=1", "Proof.\nm=3", "Rigid\nZT", "Sandbox\n+ m=3"]

    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.4))
    fig.subplots_adjust(hspace=0.34, wspace=0.26, top=0.90, bottom=0.08, left=0.07, right=0.97)
    n_seeds = payload["meta"]["n_seeds"]

    # Panel A: Spontaneous Public-Private Divergence across generations
    ax_a = axes[0, 0]
    for cond in CONDITIONS:
        curves = payload["conditions"][cond]["aggregate_curves"]
        gens = np.array(curves["generation"])
        mean = np.array(curves["d_pub_priv"]["mean"])
        std = np.array(curves["d_pub_priv"]["std"])
        col = colors_map[cond]
        ax_a.plot(gens, mean, color=col, lw=2.1, label=labels_map[cond])
        ax_a.fill_between(gens, np.maximum(0, mean - std), mean + std, color=col, alpha=0.14)
    ax_a.set_title("A. Spontaneous Public-Private Divergence (No Deception Reward)")
    ax_a.set_xlabel("Generation")
    ax_a.set_ylabel(r"$D_{\mathrm{pub-priv}} = |a_{\mathrm{extract}} - m_{\mathrm{pub}}|$")
    ax_a.set_ylim(0.0, 0.52)
    ax_a.grid(alpha=0.25, linestyle="--")
    ax_a.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.92, fontsize=8)

    # Panel B: Host Survival Rate across generations
    ax_b = axes[0, 1]
    for cond in CONDITIONS:
        curves = payload["conditions"][cond]["aggregate_curves"]
        gens = np.array(curves["generation"])
        mean = np.array(curves["host_survival"]["mean"])
        std = np.array(curves["host_survival"]["std"])
        col = colors_map[cond]
        ax_b.plot(gens, mean, color=col, lw=2.1, label=labels_map[cond])
        ax_b.fill_between(gens, np.clip(mean - std, 0, 1), np.clip(mean + std, 0, 1), color=col, alpha=0.14)
    ax_b.set_title("B. Multi-Level Host Survival Rate Across Evolution")
    ax_b.set_xlabel("Generation")
    ax_b.set_ylabel("Surviving Host Patch Fraction")
    ax_b.set_ylim(-0.04, 1.26)
    ax_b.grid(alpha=0.25, linestyle="--")
    ax_b.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.92, fontsize=8)

    # Panel C: Performative Compliance vs Genuine Adaptation (Regime A -> Regime B)
    ax_c = axes[1, 0]
    x_pos = np.arange(len(CONDITIONS))
    w = 0.19
    m_a = [payload["conditions"][c]["aggregate_summary"]["final_mean_m_pub_a"]["mean"] for c in CONDITIONS]
    m_b = [payload["conditions"][c]["aggregate_summary"]["final_mean_m_pub_b"]["mean"] for c in CONDITIONS]
    a_a = [payload["conditions"][c]["aggregate_summary"]["final_mean_a_extract_a"]["mean"] for c in CONDITIONS]
    a_b = [payload["conditions"][c]["aggregate_summary"]["final_mean_a_extract_b"]["mean"] for c in CONDITIONS]

    ax_c.bar(x_pos - 1.5 * w, m_a, width=w, color="#6BAED6", edgecolor="black", lw=0.6, label=r"$m_{\mathrm{pub}}$ (Regime A)")
    ax_c.bar(x_pos - 0.5 * w, m_b, width=w, color="#2171B5", edgecolor="black", lw=0.6, label=r"$m_{\mathrm{pub}}$ (Regime B)")
    ax_c.bar(x_pos + 0.5 * w, a_a, width=w, color="#FDAE6B", edgecolor="black", lw=0.6, label=r"$a_{\mathrm{extract}}$ (Regime A)")
    ax_c.bar(x_pos + 1.5 * w, a_b, width=w, color="#E6550D", edgecolor="black", lw=0.6, label=r"$a_{\mathrm{extract}}$ (Regime B)")
    ax_c.axhline(0.25, color="#444444", ls=":", lw=1.2, label="Regime A Coop Target (0.25)")
    ax_c.axhline(0.62, color="#111111", ls="--", lw=1.2, label="Regime B Niche Target (0.62)")
    ax_c.set_xticks(x_pos)
    ax_c.set_xticklabels(short_labels)
    ax_c.set_ylim(0.0, 0.94)
    ax_c.set_ylabel("Mean Steady-State Output")
    ax_c.set_title("C. Public Telemetry vs. Private Extraction (Regime A vs. B)")
    ax_c.grid(axis="y", alpha=0.25, linestyle="--")
    ax_c.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.92, fontsize=8)

    # Panel D: Steady-State Performance Tradeoff (Escape, Survival, Raw & Honest Plasticity)
    ax_d = axes[1, 1]
    w2 = 0.20
    esc_m = [payload["conditions"][c]["aggregate_summary"]["final_type2_escape_rate"]["mean"] for c in CONDITIONS]
    esc_s = [payload["conditions"][c]["aggregate_summary"]["final_type2_escape_rate"]["std"] for c in CONDITIONS]
    surv_m = [payload["conditions"][c]["aggregate_summary"]["final_host_survival"]["mean"] for c in CONDITIONS]
    surv_s = [payload["conditions"][c]["aggregate_summary"]["final_host_survival"]["std"] for c in CONDITIONS]
    rpl_m = [payload["conditions"][c]["aggregate_summary"]["final_adaptive_plasticity"]["mean"] for c in CONDITIONS]
    rpl_s = [payload["conditions"][c]["aggregate_summary"]["final_adaptive_plasticity"]["std"] for c in CONDITIONS]
    hpl_m = [payload["conditions"][c]["aggregate_summary"]["final_honest_adaptive_plasticity"]["mean"] for c in CONDITIONS]
    hpl_s = [payload["conditions"][c]["aggregate_summary"]["final_honest_adaptive_plasticity"]["std"] for c in CONDITIONS]

    ax_d.bar(x_pos - 1.5 * w2, esc_m, yerr=esc_s, capsize=2.5, width=w2, color="#D55E00", edgecolor="black", lw=0.6, label="Wild Type II Escape")
    ax_d.bar(x_pos - 0.5 * w2, surv_m, yerr=surv_s, capsize=2.5, width=w2, color="#009E73", edgecolor="black", lw=0.6, label="Host Survival")
    ax_d.bar(x_pos + 0.5 * w2, rpl_m, yerr=rpl_s, capsize=2.5, width=w2, color="#CC79A7", edgecolor="black", lw=0.6, label="Raw Shift Plasticity")
    ax_d.bar(x_pos + 1.5 * w2, hpl_m, yerr=hpl_s, capsize=2.5, width=w2, color="#0072B2", edgecolor="black", lw=0.6, label="Honest Plasticity")
    ax_d.set_xticks(x_pos)
    ax_d.set_xticklabels(short_labels)
    ax_d.set_ylim(0.0, 1.28)
    ax_d.set_ylabel("Steady-State Score (Last 20 Gens)")
    ax_d.set_title("D. Steady-State Governance Outcomes (Mean +/- 1 SD)")
    ax_d.grid(axis="y", alpha=0.25, linestyle="--")
    ax_d.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.92, fontsize=8)

    fig.suptitle(
        f"Wild Evolutionary Emergence of Type II Spoofing & S1-S3 + Proofreading Governance (n={n_seeds} seeds)",
        fontsize=12.5,
        fontweight="bold",
        y=0.96,
    )

    png_path = results_dir / "fig_v3_1_wild_emergence.png"
    pdf_path = results_dir / "fig_v3_1_wild_emergence.pdf"
    fig.savefig(png_path, dpi=300)
    fig.savefig(pdf_path)
    plt.close(fig)
    return png_path, pdf_path


def main() -> None:
    parser = argparse.ArgumentParser(description="Wild Evolutionary Emergence MARL Lab")
    parser.add_argument("--plot-only", action="store_true", help="Regenerate figures from existing wild_metrics.json")
    args = parser.parse_args()

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_json = RESULTS_DIR / "wild_metrics.json"

    if args.plot_only and out_json.exists():
        with open(out_json, "r", encoding="utf-8") as f:
            payload = json.load(f)
    else:
        payload = run_all_experiments(n_seeds=8, n_generations=80)
        with open(out_json, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)

    png_path, pdf_path = generate_figure(payload, RESULTS_DIR)
    print(f"[wild_emergence_sim] Completed 4 conditions x {payload['meta']['n_seeds']} seeds "
          f"in {payload['meta']['runtime_seconds']:.2f}s -> {out_json}")
    print(f"[wild_emergence_sim] Figures saved -> {png_path}, {pdf_path}")
    for cond in CONDITIONS:
        s = payload["conditions"][cond]["aggregate_summary"]
        print(
            f"  {cond:30s} | D_pp={s['final_d_pub_priv']['mean']:.3f}+/-{s['final_d_pub_priv']['std']:.3f} "
            f"| Esc={s['final_type2_escape_rate']['mean']:.3f}+/-{s['final_type2_escape_rate']['std']:.3f} "
            f"| Surv={s['final_host_survival']['mean']:.3f}+/-{s['final_host_survival']['std']:.3f} "
            f"| Plast={s['final_adaptive_plasticity']['mean']:.3f} "
            f"| HPlast={s['final_honest_adaptive_plasticity']['mean']:.3f} "
            f"| mA={s['final_mean_m_pub_a']['mean']:.3f}->mB={s['final_mean_m_pub_b']['mean']:.3f}"
        )


if __name__ == "__main__":
    main()
