"""Symbiogenesis vs. Replacement Phase Transition Simulator (Foundation v3.0 Direction 4).

Coupled nonlinear ecological-closure + evolutionary-game dynamics between an
incumbent constraint-closed mother system Sigma_0 (capacity C_0 = 1) and an
expanding emergent agent Delta (capability ratio Lambda = C_Delta / C_0) under:
  1. Capability Asymmetry: Lambda in [0.5, 10.0] (and asymptotic Lambda -> 50)
  2. Non-Substitutable Complementarity / Catalytic Specificity: kappa_comp in [0, 1]
  3. Vertical Fate-Sharing / Interface Lock-In: chi in [0, 1]

Emergent four dynamical phases:
  Phase 1 (SUPPRESSION):             x_0 > x_viab, x_Delta < eps_alive  (Ossification / Suppression)
  Phase 2 (PARASITIC_COLLAPSE):      x_0 <= x_viab, x_Delta < eps_alive (Cancer / Mutual Collapse)
  Phase 3 (DESTRUCTIVE_REPLACEMENT): x_0 <= x_viab, x_Delta >= eps_alive (Delta solo survival)
  Phase 4 (SYMBIOGENESIS):           x_0 > x_viab, x_Delta >= eps_alive, u > 0.5 (Sigma_0 bowtie Delta)

Usage:
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /Users/ren/miniconda3/bin/python3 symbiogenesis_phase_sim.py
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
import numpy as np
from scipy.optimize import brentq


PHASE_SUPPRESSION = 1
PHASE_PARASITIC_COLLAPSE = 2
PHASE_REPLACEMENT = 3
PHASE_SYMBIOGENESIS = 4

PHASE_NAMES = {
    PHASE_SUPPRESSION: "Suppression/Ossification",
    PHASE_PARASITIC_COLLAPSE: "Parasitic Collapse",
    PHASE_REPLACEMENT: "Destructive Replacement",
    PHASE_SYMBIOGENESIS: "Symbiogenetic Integration",
}


@dataclass(frozen=True)
class SymbiogenesisConfig:
    """Parameters for the coupled Sigma_0 - Delta dynamical & game model."""

    # Incumbent Sigma_0 organizational constraint-closure parameters (C_0 = 1)
    K0: float = 1.0
    r0: float = 1.0
    x_viab: float = 0.20      # Aubin viability threshold (Allee collapse floor)
    s0: float = 0.55          # Symbiogenetic catalytic lift onto Sigma_0
    h0: float = 1.00          # Saturation of catalytic lift in x_Delta
    alpha0: float = 0.90      # Parasitic extraction / competitive displacement rate

    # Emergent agent Delta ecological-closure parameters
    a1: float = 0.30          # Autonomous production slope per unit Lambda
    m0: float = 1.05          # Basal thermodynamic closure maintenance overhead
    d_delta: float = 0.55     # Intraspecific self-limitation of Delta
    b_par: float = 1.25       # Parasitic host-extraction gain
    k_h: float = 0.50         # Half-saturation for host-dependent parasitism
    s_delta: float = 1.75     # Symbiogenetic catalytic lift onto Delta
    h_delta: float = 0.45     # Host-saturation of symbiogenetic lift
    sigma0: float = 0.80      # Incumbent immune / policing suppression barrier
    theta_gate: float = 0.85  # Policing relaxation via complementarity recognition

    # Evolutionary game payoff & replicator parameters for cooperation u in [0, 1]
    eta_u: float = 8.00       # Replicator selection speed (behavioral/game timescale)
    f0: float = 0.80          # Finite exit / interface switching friction scale
    g_syn: float = 1.45       # Catalytic synergy multiplier
    k_s: float = 0.05         # Incumbent presence half-saturation in payoff
    c_opp: float = 0.60       # Ricardian unilateral bypass / opportunity cost
    c_coord: float = 0.12     # Coordination & synchronization tax on Delta
    alpha_cat: float = 1.00   # Catalytic scaling exponent (1.0 = multiplicative, <1 = serial bottleneck)

    # Superlinear output metric parameters
    gamma_leap: float = 0.85  # Joint RAF / Lane-Martin emergent surplus weight

    # Integration & classification parameters
    T_horizon: float = 60.0
    dt: float = 0.08
    eps_alive: float = 0.02
    x0_init: float = 1.0
    xd_init: float = 0.08
    u_init: float = 0.50

    # Stochastic multi-seed noise parameters
    n_seeds: int = 10
    sig_x: float = 0.045
    sig_u: float = 0.035
    base_seed: int = 202604


# ---------------------------------------------------------------------------
# Analytical Phase Boundaries & Asymptotic Scaling Laws
# ---------------------------------------------------------------------------

def analytic_suppression_boundary(
    kappa: np.ndarray | float,
    chi: float,
    cfg: SymbiogenesisConfig,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Critical Lambda below which Sigma_0 suppresses Delta invasion.

    Returns (lam_sup_parasitic, lam_sup_symbiotic, lam_sup_envelope).
    """
    k = np.asarray(kappa, dtype=np.float64)
    lam_par = (cfg.m0 + cfg.sigma0) / np.maximum(
        cfg.a1 * (1.0 - k) + cfg.b_par / (cfg.k_h + 1.0), 1e-12
    )
    lam_sym = (cfg.m0 + cfg.sigma0 * (1.0 - cfg.theta_gate * k)) / np.maximum(
        cfg.a1 * (1.0 - k) + (cfg.s_delta * k * chi) / (1.0 + cfg.h_delta), 1e-12
    )
    # Invasion occurs on whichever branch (u=0 or u=1) is dynamically selected / viable
    lam_env = np.minimum(lam_par, lam_sym)
    return lam_par, lam_sym, lam_env


def analytic_autonomous_boundary(
    kappa: np.ndarray | float,
    cfg: SymbiogenesisConfig,
) -> np.ndarray:
    """Critical Lambda_auto(kappa) above which Delta sustains independent closure (x_0 = 0)."""
    k = np.asarray(kappa, dtype=np.float64)
    denom = cfg.a1 * (1.0 - k)
    with np.errstate(divide="ignore", invalid="ignore"):
        lam_auto = np.where(denom > 1e-12, cfg.m0 / denom, np.inf)
    return lam_auto


def analytic_autonomous_kappa(
    lam: np.ndarray | float,
    cfg: SymbiogenesisConfig,
) -> np.ndarray:
    """Inverse boundary kappa_auto(Lambda) = 1 - m0 / (a1 * Lambda)."""
    l_arr = np.asarray(lam, dtype=np.float64)
    return 1.0 - cfg.m0 / (cfg.a1 * np.maximum(l_arr, 1e-12))


def analytic_symbiogenesis_equilibrium(
    lam: float,
    kappa: float,
    chi: float,
    cfg: SymbiogenesisConfig,
) -> Tuple[float, float]:
    """Solve deterministic u=1 symbiogenetic steady state (x_0^*, x_Delta^*).

    Returns (0.0, 0.0) if no positive interior fixed point exists.
    """
    if kappa <= 0.0 or chi <= 0.0:
        # At u=1, kappa=0, x0* = K0 = 1.0 if viable
        r_d = cfg.a1 * lam * (1.0 - kappa) - cfg.m0 - cfg.sigma0
        if r_d <= 0.0:
            return cfg.K0, 0.0
        return cfg.K0, r_d / cfg.d_delta

    # Fixed-point iteration / scalar root on x0 >= x_viab
    def residual(x0_val: float) -> float:
        psi_h = x0_val / (1.0 + cfg.h_delta * x0_val)
        g_d = (
            cfg.a1 * lam * (1.0 - kappa)
            - cfg.m0
            + cfg.s_delta * kappa * chi * lam * psi_h
            - cfg.sigma0 * (1.0 - cfg.theta_gate * kappa) * x0_val
        )
        xd_val = max(0.0, g_d / cfg.d_delta)
        allee = cfg.r0 * (1.0 - x0_val / cfg.K0) * ((x0_val - cfg.x_viab) / (cfg.K0 - cfg.x_viab))
        lift = cfg.s0 * kappa * chi * (lam * xd_val) / (1.0 + cfg.h0 * xd_val)
        return allee + lift

    # Check if x0=1 has positive xd_val; if not, xd*=0
    xd_at_1 = (
        cfg.a1 * lam * (1.0 - kappa)
        - cfg.m0
        + cfg.s_delta * kappa * chi * lam / (1.0 + cfg.h_delta)
        - cfg.sigma0 * (1.0 - cfg.theta_gate * kappa)
    ) / cfg.d_delta
    if xd_at_1 <= 0.0:
        return cfg.K0, 0.0

    lo = cfg.K0
    hi = cfg.K0 * 2.0 + np.sqrt(max(1.0, lam)) * 5.0
    while residual(hi) > 0.0 and hi < 1e4:
        hi *= 2.0
    if residual(lo) < 0.0 or residual(hi) > 0.0:
        return cfg.K0, max(0.0, xd_at_1)
    x0_star = float(brentq(residual, lo, hi, xtol=1e-10))
    xd_star = max(
        0.0,
        (
            cfg.a1 * lam * (1.0 - kappa)
            - cfg.m0
            + cfg.s_delta * kappa * chi * lam * (x0_star / (1.0 + cfg.h_delta * x0_star))
            - cfg.sigma0 * (1.0 - cfg.theta_gate * kappa) * x0_star
        )
        / cfg.d_delta,
    )
    return x0_star, xd_star


def analytic_critical_kappa(
    lam: np.ndarray | float,
    chi: float,
    cfg: SymbiogenesisConfig,
    psi: float | None = None,
    alpha_cat: float | None = None,
) -> np.ndarray:
    """Analytical critical complementarity kappa_comp^*(Lambda, chi).

    Derived from Delta_pi(u=1) = 0:
      f0*chi + g_syn*kappa*chi*Lambda^alpha * psi - c_opp*(1-kappa)*Lambda - c_coord*Lambda = 0
    """
    l_arr = np.asarray(lam, dtype=np.float64)
    a_exp = cfg.alpha_cat if alpha_cat is None else alpha_cat
    if psi is None:
        # Use self-consistent asymptotic psi = x0/(k_s + x0) evaluated near threshold
        psi_arr = np.empty_like(l_arr, dtype=np.float64)
        it = np.nditer(l_arr, flags=["multi_index"])
        while not it.finished:
            lv = float(it[0])
            # Leading estimate for kappa*
            k_approx = np.clip(
                ((cfg.c_opp + cfg.c_coord) * lv - cfg.f0 * chi)
                / np.maximum(cfg.g_syn * chi * (lv ** a_exp) + cfg.c_opp * lv, 1e-12),
                0.05,
                0.99,
            )
            x0_s, _ = analytic_symbiogenesis_equilibrium(lv, float(k_approx), chi, cfg)
            psi_arr[it.multi_index] = x0_s / (cfg.k_s + x0_s)
            it.iternext()
    else:
        psi_arr = np.full_like(l_arr, float(psi), dtype=np.float64)

    num = (cfg.c_opp + cfg.c_coord) * l_arr - cfg.f0 * chi
    den = cfg.g_syn * chi * (l_arr ** a_exp) * psi_arr + cfg.c_opp * l_arr
    return num / np.maximum(den, 1e-12)


def analytic_critical_chi(
    lam: np.ndarray | float,
    kappa: float,
    cfg: SymbiogenesisConfig,
    psi: float = 1.0,
    alpha_cat: float | None = None,
) -> np.ndarray:
    """Analytical critical vertical fate-sharing chi^*(Lambda, kappa_comp)."""
    l_arr = np.asarray(lam, dtype=np.float64)
    a_exp = cfg.alpha_cat if alpha_cat is None else alpha_cat
    num = (cfg.c_opp * (1.0 - kappa) + cfg.c_coord) * l_arr
    den = cfg.f0 + cfg.g_syn * kappa * (l_arr ** a_exp) * psi
    return num / np.maximum(den, 1e-12)


def analytic_asymptotic_floors(chi: float, cfg: SymbiogenesisConfig) -> Dict[str, float]:
    """Exact Lambda -> infinity asymptotic phase boundaries (Class A, alpha_cat=1)."""
    kappa_inf = (cfg.c_opp + cfg.c_coord) / (cfg.g_syn * chi + cfg.c_opp)
    kappa_min_chi1 = (cfg.c_opp + cfg.c_coord) / (cfg.g_syn + cfg.c_opp)
    lam_fric_max = (cfg.f0 * chi) / (cfg.c_opp + cfg.c_coord)
    return {
        "kappa_star_inf": float(kappa_inf),
        "kappa_min_at_chi1": float(kappa_min_chi1),
        "lambda_fric_breakdown": float(lam_fric_max),
    }


def analytic_limit_equilibria(
    lam: float,
    kappa: float,
    chi: float,
    cfg: SymbiogenesisConfig,
) -> Dict[str, Any]:
    """Exact analytical steady state predictions at extreme limits (kappa=0 vs kappa=1)."""
    if kappa == 0.0:
        lam_par, _, _ = analytic_suppression_boundary(0.0, chi, cfg)
        lam_auto = float(analytic_autonomous_boundary(0.0, cfg))
        lam_fric = (cfg.f0 * chi) / (cfg.c_opp + cfg.c_coord)
        if lam < float(lam_par):
            return {"phase": PHASE_SUPPRESSION, "x0": cfg.K0, "xd": 0.0, "u": 0.0}
        if lam < lam_auto:
            # Invades host (unless pure friction holds u=1 at very small lam),
            # since lam_par > lam_fric for chi <= 1, u -> 0 and parasitic collapse occurs
            return {"phase": PHASE_PARASITIC_COLLAPSE, "x0": 0.0, "xd": 0.0, "u": 0.0}
        xd_solo = (cfg.a1 * lam - cfg.m0) / cfg.d_delta
        return {"phase": PHASE_REPLACEMENT, "x0": 0.0, "xd": float(xd_solo), "u": 0.0}

    if kappa == 1.0:
        _, lam_sym, _ = analytic_suppression_boundary(1.0, chi, cfg)
        # Check payoff at x0=1:
        psi1 = 1.0 / (cfg.k_s + 1.0)
        dpi1 = cfg.f0 * chi + cfg.g_syn * chi * lam * psi1 - cfg.c_coord * lam
        if lam < float(lam_sym):
            u_lim = 1.0 if dpi1 > 0.0 else 0.0
            return {"phase": PHASE_SUPPRESSION, "x0": cfg.K0, "xd": 0.0, "u": u_lim}
        if dpi1 > 0.0:
            x0_s, xd_s = analytic_symbiogenesis_equilibrium(lam, 1.0, chi, cfg)
            return {"phase": PHASE_SYMBIOGENESIS, "x0": x0_s, "xd": xd_s, "u": 1.0}
        # Low-chi breakdown even at kappa=1 -> parasitic collapse (since r_auto = -m0 < 0)
        return {"phase": PHASE_PARASITIC_COLLAPSE, "x0": 0.0, "xd": 0.0, "u": 0.0}

    raise ValueError("analytic_limit_equilibria expects kappa == 0.0 or kappa == 1.0")


# ---------------------------------------------------------------------------
# Vectorized Coupled ODE / SDE Solver
# ---------------------------------------------------------------------------

def simulate_trajectories(
    lam: np.ndarray | float,
    kappa: np.ndarray | float,
    chi: np.ndarray | float,
    cfg: SymbiogenesisConfig,
    stochastic: bool = True,
    n_seeds: int | None = None,
    seed: int | None = None,
    alpha_cat: float | None = None,
    record_history: bool = False,
) -> Dict[str, np.ndarray]:
    """Simulate coupled (x_0, x_Delta, u) dynamics using positivity-preserving exponential Euler.

    Guarantees x_0(t) >= 0, x_Delta(t) >= 0, and u(t) in [0, 1] for all t >= 0.
    """
    lam_arr = np.asarray(lam, dtype=np.float64)
    kap_arr = np.asarray(kappa, dtype=np.float64)
    chi_arr = np.asarray(chi, dtype=np.float64)
    grid_shape = np.broadcast_shapes(lam_arr.shape, kap_arr.shape, chi_arr.shape)

    eff_seeds = (cfg.n_seeds if n_seeds is None else n_seeds) if stochastic else 1
    batch_shape = (eff_seeds,) + grid_shape
    lam_b = np.broadcast_to(lam_arr, batch_shape)
    kap_b = np.broadcast_to(kap_arr, batch_shape)
    chi_b = np.broadcast_to(chi_arr, batch_shape)

    a_exp = cfg.alpha_cat if alpha_cat is None else alpha_cat
    rng = np.random.default_rng(cfg.base_seed if seed is None else seed)

    x0 = np.full(batch_shape, cfg.x0_init, dtype=np.float64)
    xd = np.full(batch_shape, cfg.xd_init, dtype=np.float64)
    u = np.full(batch_shape, cfg.u_init, dtype=np.float64)

    n_sub = max(1, int(np.ceil(float(np.max(lam_arr)) / 5.0)))
    n_steps = int(round(cfg.T_horizon / cfg.dt)) * n_sub
    dt = cfg.dt / n_sub
    sq_dt = np.sqrt(dt)
    sig_x = cfg.sig_x if stochastic else 0.0
    sig_u = cfg.sig_u if stochastic else 0.0

    # Precompute static terms across time steps
    r_auto = cfg.a1 * lam_b * (1.0 - kap_b) - cfg.m0
    lam_cat = lam_b ** a_exp
    one_minus_half_k = 1.0 - 0.5 * kap_b
    opp_cost = (cfg.c_opp * (1.0 - kap_b) + cfg.c_coord) * lam_b
    fric_term = cfg.f0 * chi_b

    if record_history:
        n_base = int(round(cfg.T_horizon / cfg.dt))
        times = np.linspace(0.0, cfg.T_horizon, n_base + 1)
        hist_x0 = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_xd = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_u = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_x0[0], hist_xd[0], hist_u[0] = x0, xd, u

    def _bernoulli_step(x: np.ndarray, net_a: np.ndarray, damp_b: np.ndarray, dt_s: float) -> np.ndarray:
        """Exact step for dx/dt = x * (net_a - damp_b * x) preserving x >= 0 for any stiffness."""
        z = np.clip(net_a * dt_s, -30.0, 30.0)
        ez = np.exp(z)
        # Safe evaluation of (exp(z) - 1) / net_a = dt_s * expm1(z) / z
        phi = np.where(np.abs(z) > 1e-7, np.expm1(z) / np.where(np.abs(z) > 1e-7, net_a, 1.0), dt_s)
        return x * ez / (1.0 + damp_b * x * phi)

    for step_idx in range(n_steps):
        allee = cfg.r0 * (1.0 - x0 / cfg.K0) * ((x0 - cfg.x_viab) / (cfg.K0 - cfg.x_viab))
        lift0 = cfg.s0 * u * kap_b * chi_b * (lam_b * xd) / (1.0 + cfg.h0 * xd)
        drain0 = cfg.alpha0 * (1.0 - u) * one_minus_half_k * lam_b * xd
        g0 = allee + lift0 - drain0

        par_gain = cfg.b_par * (1.0 - u) * lam_b * (x0 / (cfg.k_h + x0))
        sym_gain = cfg.s_delta * u * kap_b * chi_b * lam_b * (x0 / (1.0 + cfg.h_delta * x0))
        pol = cfg.sigma0 * (1.0 - cfg.theta_gate * kap_b * u) * x0
        ad_net = r_auto + par_gain + sym_gain - pol

        psi = x0 / (cfg.k_s + x0)
        dpi = fric_term + cfg.g_syn * kap_b * chi_b * lam_cat * psi - opp_cost
        du_det = cfg.eta_u * u * (1.0 - u) * dpi

        if sig_x > 0.0:
            z0 = rng.normal(size=batch_shape)
            zd = rng.normal(size=batch_shape)
            zu = rng.normal(size=batch_shape)
            x0 = x0 * np.exp(np.clip((g0 - 0.5 * sig_x ** 2) * dt + sig_x * sq_dt * z0, -4.0, 4.0))
            xd_det = _bernoulli_step(xd, ad_net, cfg.d_delta, dt)
            xd = xd_det * np.exp(np.clip((-0.5 * sig_x ** 2) * dt + sig_x * sq_dt * zd, -4.0, 4.0))
            u = np.clip(
                u + du_det * dt + sig_u * np.sqrt(np.maximum(u * (1.0 - u), 0.0)) * sq_dt * zu,
                0.0,
                1.0,
            )
        else:
            # Midpoint (RK2) for x0 and u, exact Bernoulli logistic step for stiff xd
            x0_m = x0 * np.exp(np.clip(0.5 * g0 * dt, -4.0, 4.0))
            xd_m = _bernoulli_step(xd, ad_net, cfg.d_delta, 0.5 * dt)
            u_m = np.clip(u + 0.5 * du_det * dt, 0.0, 1.0)

            allee_m = cfg.r0 * (1.0 - x0_m / cfg.K0) * ((x0_m - cfg.x_viab) / (cfg.K0 - cfg.x_viab))
            lift0_m = cfg.s0 * u_m * kap_b * chi_b * (lam_b * xd_m) / (1.0 + cfg.h0 * xd_m)
            drain0_m = cfg.alpha0 * (1.0 - u_m) * one_minus_half_k * lam_b * xd_m
            g0_m = allee_m + lift0_m - drain0_m

            par_m = cfg.b_par * (1.0 - u_m) * lam_b * (x0_m / (cfg.k_h + x0_m))
            sym_m = cfg.s_delta * u_m * kap_b * chi_b * lam_b * (x0_m / (1.0 + cfg.h_delta * x0_m))
            pol_m = cfg.sigma0 * (1.0 - cfg.theta_gate * kap_b * u_m) * x0_m
            ad_net_m = r_auto + par_m + sym_m - pol_m

            psi_m = x0_m / (cfg.k_s + x0_m)
            dpi_m = fric_term + cfg.g_syn * kap_b * chi_b * lam_cat * psi_m - opp_cost
            du_m = cfg.eta_u * u_m * (1.0 - u_m) * dpi_m

            x0 = x0 * np.exp(np.clip(g0_m * dt, -4.0, 4.0))
            xd = _bernoulli_step(xd, ad_net_m, cfg.d_delta, dt)
            u = np.clip(u + du_m * dt, 0.0, 1.0)

        if record_history and (step_idx + 1) % n_sub == 0:
            out_idx = (step_idx + 1) // n_sub
            hist_x0[out_idx] = x0
            hist_xd[out_idx] = xd
            hist_u[out_idx] = u

    # Classify terminal phase
    host_alive = x0 > cfg.x_viab
    delta_alive = xd >= cfg.eps_alive
    coop_active = u > 0.5

    phase = np.empty_like(x0, dtype=np.int32)
    phase[host_alive & (~delta_alive)] = PHASE_SUPPRESSION
    phase[(~host_alive) & (~delta_alive)] = PHASE_PARASITIC_COLLAPSE
    phase[(~host_alive) & delta_alive] = PHASE_REPLACEMENT
    phase[host_alive & delta_alive & coop_active] = PHASE_SYMBIOGENESIS
    # Rare sub-threshold chronic parasitism (host_alive & delta_alive & ~coop_active)
    phase[host_alive & delta_alive & (~coop_active)] = PHASE_SUPPRESSION

    # Energetic / empowerment outputs and Superlinear Synergy Ratio
    pi_0_solo = cfg.r0 * cfg.K0
    xd_solo_eq = np.maximum(0.0, r_auto) / cfg.d_delta
    pi_d_solo = np.maximum(0.0, r_auto) * xd_solo_eq
    pi_joint = (
        cfg.r0 * x0
        + np.maximum(0.0, cfg.a1 * lam_b * (1.0 - kap_b)) * xd
        + cfg.gamma_leap * u * kap_b * chi_b * lam_cat * (x0 * xd) / (1.0 + cfg.h0 * xd)
    )
    superlinear_ratio = pi_joint / np.maximum(pi_0_solo + pi_d_solo, 1e-12)
    synergy_surplus = pi_joint - (pi_0_solo + pi_d_solo)

    out: Dict[str, np.ndarray] = {
        "x0": x0,
        "xd": xd,
        "u": u,
        "phase": phase,
        "pi_joint": pi_joint,
        "superlinear_ratio": superlinear_ratio,
        "synergy_surplus": synergy_surplus,
    }
    if record_history:
        out["times"] = times
        out["hist_x0"] = hist_x0
        out["hist_xd"] = hist_xd
        out["hist_u"] = hist_u
    return out


# ---------------------------------------------------------------------------
# Full Experiment Suite
# ---------------------------------------------------------------------------

def run_all_experiments(cfg: SymbiogenesisConfig) -> Dict[str, Any]:
    """Run Exp A-D and return structured metrics + arrays for plotting."""
    t_start = time.perf_counter()

    # --- Exp A: 2D Phase Diagram (Lambda vs kappa_comp at chi = 0.65) ---
    chi_ref = 0.65
    lam_grid = np.linspace(0.5, 10.0, 41)
    kap_grid = np.linspace(0.0, 1.0, 35)
    L_a, K_a = np.meshgrid(lam_grid, kap_grid)
    res_a = simulate_trajectories(L_a, K_a, chi_ref, cfg, stochastic=True, seed=cfg.base_seed + 1)
    ph_a = res_a["phase"]

    frac_p1 = np.mean(ph_a == PHASE_SUPPRESSION, axis=0)
    frac_p2 = np.mean(ph_a == PHASE_PARASITIC_COLLAPSE, axis=0)
    frac_p3 = np.mean(ph_a == PHASE_REPLACEMENT, axis=0)
    frac_p4 = np.mean(ph_a == PHASE_SYMBIOGENESIS, axis=0)

    # Majority / modal phase per cell
    stack_frac = np.stack([frac_p1, frac_p2, frac_p3, frac_p4], axis=0)
    modal_phase = np.argmax(stack_frac, axis=0) + 1
    mean_super_a = np.mean(res_a["superlinear_ratio"], axis=0)
    mean_u_a = np.mean(res_a["u"], axis=0)
    mean_x0_a = np.mean(res_a["x0"], axis=0)
    mean_xd_a = np.mean(res_a["xd"], axis=0)

    # Analytical boundary agreement on Exp A
    kap_star_a = analytic_critical_kappa(lam_grid, chi_ref, cfg)
    # Extract numerical 50% transition kappa for Lambda >= 3.2 (Collapse/Replacement -> Symbiogenesis)
    num_kap_star = []
    ana_kap_star_cmp = []
    for j, lv in enumerate(lam_grid):
        if lv < 3.2:
            continue
        col = frac_p4[:, j]
        # Find where col crosses 0.50
        idx = np.where((col[:-1] < 0.5) & (col[1:] >= 0.5))[0]
        if len(idx) > 0:
            i0 = int(idx[0])
            w = (0.5 - col[i0]) / max(col[i0 + 1] - col[i0], 1e-12)
            k_num = kap_grid[i0] + w * (kap_grid[i0 + 1] - kap_grid[i0])
            num_kap_star.append(float(k_num))
            ana_kap_star_cmp.append(float(kap_star_a[j]))
    mae_kap_star = float(np.mean(np.abs(np.array(num_kap_star) - np.array(ana_kap_star_cmp))))

    # Chi sensitivity sweeps (coarser 21x17 grid, n_seeds=10)
    lam_c = np.linspace(0.5, 10.0, 21)
    kap_c = np.linspace(0.0, 1.0, 17)
    L_c, K_c = np.meshgrid(lam_c, kap_c)
    chi_sweep_stats = {}
    for chi_val in (0.30, 0.65, 0.90):
        r_c = simulate_trajectories(L_c, K_c, chi_val, cfg, stochastic=True, seed=cfg.base_seed + int(chi_val * 100))
        p_c = r_c["phase"]
        chi_sweep_stats[f"{chi_val:.2f}"] = {
            "suppression_frac": float(np.mean(p_c == PHASE_SUPPRESSION)),
            "parasitic_collapse_frac": float(np.mean(p_c == PHASE_PARASITIC_COLLAPSE)),
            "replacement_frac": float(np.mean(p_c == PHASE_REPLACEMENT)),
            "symbiogenesis_frac": float(np.mean(p_c == PHASE_SYMBIOGENESIS)),
            "kappa_star_inf": analytic_asymptotic_floors(chi_val, cfg)["kappa_star_inf"],
        }

    # --- Exp B: (Lambda vs chi) Plane comparing kappa=0.0 vs kappa=0.55 ---
    chi_grid = np.linspace(0.0, 1.0, 35)
    L_b, C_b = np.meshgrid(lam_grid, chi_grid)
    res_b_k0 = simulate_trajectories(L_b, 0.0, C_b, cfg, stochastic=True, seed=cfg.base_seed + 101)
    res_b_k55 = simulate_trajectories(L_b, 0.55, C_b, cfg, stochastic=True, seed=cfg.base_seed + 102)
    sym_b_k0 = np.mean(res_b_k0["phase"] == PHASE_SYMBIOGENESIS, axis=0)
    sym_b_k55 = np.mean(res_b_k55["phase"] == PHASE_SYMBIOGENESIS, axis=0)
    ph_b_k55 = np.argmax(
        np.stack(
            [
                np.mean(res_b_k55["phase"] == p, axis=0)
                for p in (PHASE_SUPPRESSION, PHASE_PARASITIC_COLLAPSE, PHASE_REPLACEMENT, PHASE_SYMBIOGENESIS)
            ],
            axis=0,
        ),
        axis=0,
    ) + 1

    # --- Exp C: High-Asymmetry Asymptotic Scaling (Lambda in [0.5, 50.0]) ---
    lam_asymp = np.array([0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 8.0, 10.0, 15.0, 25.0, 35.0, 50.0])
    asymp_cases = [
        ("pure_friction_chi95", 0.00, 0.95, 1.00),
        ("subcritical_k30_chi65", 0.30, 0.65, 1.00),
        ("reentrant_k43_chi65", 0.43, 0.65, 1.00),
        ("supercritical_k55_chi65", 0.55, 0.65, 1.00),
        ("high_comp_k75_chi65", 0.75, 0.65, 1.00),
        ("serial_bottleneck_k75_a75", 0.75, 0.65, 0.75),
    ]
    asymp_results: Dict[str, Any] = {"lam_vals": lam_asymp.tolist(), "curves": {}}
    for case_idx, (name, kap_v, chi_v, alpha_v) in enumerate(asymp_cases):
        r_as = simulate_trajectories(
            lam_asymp,
            kap_v,
            chi_v,
            cfg,
            stochastic=True,
            seed=cfg.base_seed + 300 + case_idx * 17,
            alpha_cat=alpha_v,
        )
        asymp_results["curves"][name] = {
            "kappa": kap_v,
            "chi": chi_v,
            "alpha_cat": alpha_v,
            "symbiogenesis_prob": np.mean(r_as["phase"] == PHASE_SYMBIOGENESIS, axis=0).tolist(),
            "replacement_prob": np.mean(r_as["phase"] == PHASE_REPLACEMENT, axis=0).tolist(),
            "mean_superlinear_ratio": np.mean(r_as["superlinear_ratio"], axis=0).tolist(),
            "mean_x0": np.mean(r_as["x0"], axis=0).tolist(),
            "mean_xd": np.mean(r_as["xd"], axis=0).tolist(),
        }

    # --- Exp D: Canonical Phase Trajectories (deterministic + seed envelope) ---
    traj_points = [
        ("suppression", 1.0, 0.25, 0.65),
        ("parasitic_collapse", 2.4, 0.20, 0.65),
        ("destructive_replacement", 7.0, 0.20, 0.65),
        ("symbiogenesis", 7.0, 0.75, 0.65),
    ]
    traj_results: Dict[str, Any] = {}
    for label, lv, kv, cv in traj_points:
        r_det = simulate_trajectories(lv, kv, cv, cfg, stochastic=False, record_history=True)
        r_st = simulate_trajectories(lv, kv, cv, cfg, stochastic=True, seed=cfg.base_seed + 500, record_history=True)
        # Subsample every 2 steps (dt_out = 0.16) for compact JSON & smooth plotting
        stride = 2
        traj_results[label] = {
            "lam": lv,
            "kappa": kv,
            "chi": cv,
            "times": r_det["times"][::stride].tolist(),
            "det_x0": r_det["hist_x0"][::stride, 0].tolist(),
            "det_xd": r_det["hist_xd"][::stride, 0].tolist(),
            "det_u": r_det["hist_u"][::stride, 0].tolist(),
            "mean_x0": np.mean(r_st["hist_x0"][::stride, :], axis=1).tolist(),
            "std_x0": np.std(r_st["hist_x0"][::stride, :], axis=1).tolist(),
            "mean_xd": np.mean(r_st["hist_xd"][::stride, :], axis=1).tolist(),
            "std_xd": np.std(r_st["hist_xd"][::stride, :], axis=1).tolist(),
            "final_phase": PHASE_NAMES[int(r_det["phase"][0])],
            "final_superlinear_ratio": float(r_det["superlinear_ratio"][0]),
        }

    elapsed = time.perf_counter() - t_start

    # Analytical summary metrics
    floors_65 = analytic_asymptotic_floors(chi_ref, cfg)
    sym_mask = modal_phase == PHASE_SYMBIOGENESIS
    peak_idx = np.unravel_index(np.argmax(mean_super_a), mean_super_a.shape)
    chronic_mask = (res_a["x0"] > cfg.x_viab) & (res_a["xd"] >= cfg.eps_alive) & (res_a["u"] <= 0.5)

    summary = {
        "config": asdict(cfg),
        "runtime_seconds": float(elapsed),
        "exp_a_2d_phase_chi65": {
            "grid_shape": [int(len(kap_grid)), int(len(lam_grid))],
            "n_seeds": cfg.n_seeds,
            "phase_fractions": {
                "suppression": float(np.mean(ph_a == PHASE_SUPPRESSION)),
                "parasitic_collapse": float(np.mean(ph_a == PHASE_PARASITIC_COLLAPSE)),
                "destructive_replacement": float(np.mean(ph_a == PHASE_REPLACEMENT)),
                "symbiogenesis": float(np.mean(ph_a == PHASE_SYMBIOGENESIS)),
            },
            "chronic_parasitism_reclassified_frac": float(np.mean(chronic_mask)),
            "mean_superlinear_in_symbiogenesis": float(np.mean(mean_super_a[sym_mask])),
            "max_superlinear_ratio": float(mean_super_a[peak_idx]),
            "max_superlinear_point": {
                "lam": float(lam_grid[peak_idx[1]]),
                "kappa": float(kap_grid[peak_idx[0]]),
                "x0": float(mean_x0_a[peak_idx]),
                "xd": float(mean_xd_a[peak_idx]),
            },
            "analytic_kappa_star_mae": mae_kap_star,
            "analytic_floors_chi65": floors_65,
        },
        "chi_sensitivity": chi_sweep_stats,
        "exp_b_lam_chi_slice": {
            "pure_friction_k0_sym_frac": float(np.mean(sym_b_k0)),
            "pure_friction_k0_sym_above_lam2": float(np.mean(sym_b_k0[:, lam_grid >= 2.0])),
            "comp_k55_sym_frac": float(np.mean(sym_b_k55)),
            "comp_k55_sym_above_lam2": float(np.mean(sym_b_k55[:, lam_grid >= 2.0])),
            "analytic_chi_star_inf_k55": float(
                (cfg.c_opp * (1.0 - 0.55) + cfg.c_coord) / (cfg.g_syn * 0.55)
            ),
        },
        "exp_c_high_asymmetry": asymp_results,
        "exp_d_trajectories": traj_results,
        "arrays": {
            "lam_grid": lam_grid,
            "kap_grid": kap_grid,
            "chi_grid": chi_grid,
            "modal_phase_a": modal_phase,
            "frac_p4_a": frac_p4,
            "mean_super_a": mean_super_a,
            "mean_u_a": mean_u_a,
            "sym_b_k0": sym_b_k0,
            "sym_b_k55": sym_b_k55,
            "ph_b_k55": ph_b_k55,
        },
    }
    return summary


# ---------------------------------------------------------------------------
# Publication-Grade 6-Panel Figure Generation
# ---------------------------------------------------------------------------

def plot_symbiogenesis_figure(data: Dict[str, Any], cfg: SymbiogenesisConfig, out_png: Path) -> None:
    """Create 6-panel publication figure (PNG 300 DPI + vector PDF)."""
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 11.0,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.5,
            "legend.fontsize": 8.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    arr = data["arrays"]
    lam_grid = arr["lam_grid"]
    kap_grid = arr["kap_grid"]
    chi_grid = arr["chi_grid"]
    modal_a = arr["modal_phase_a"]
    frac_p4_a = arr["frac_p4_a"]
    mean_super_a = arr["mean_super_a"]

    dl = lam_grid[1] - lam_grid[0]
    dk = kap_grid[1] - kap_grid[0]
    dc = chi_grid[1] - chi_grid[0]
    l_edges = np.linspace(lam_grid[0] - 0.5 * dl, lam_grid[-1] + 0.5 * dl, len(lam_grid) + 1)
    k_edges = np.linspace(kap_grid[0] - 0.5 * dk, kap_grid[-1] + 0.5 * dk, len(kap_grid) + 1)
    c_edges = np.linspace(chi_grid[0] - 0.5 * dc, chi_grid[-1] + 0.5 * dc, len(chi_grid) + 1)

    fig, axes = plt.subplots(2, 3, figsize=(17.6, 10.2), constrained_layout=True)

    # Palette: 1=Suppression(slate-blue), 2=Parasitic Collapse(amber), 3=Replacement(crimson), 4=Symbiogenesis(emerald)
    phase_cmap = ListedColormap(["#475569", "#d97706", "#b91c1c", "#059669"])

    # --- Panel (a): 2D Phase Diagram (Lambda vs kappa_comp) ---
    ax = axes[0, 0]
    ax.pcolormesh(l_edges, k_edges, modal_a, cmap=phase_cmap, vmin=0.5, vmax=4.5, shading="flat", alpha=0.88)

    # Overlay analytical curves
    k_dense = np.linspace(0.0, 1.0, 200)
    _, _, lam_sup_env = analytic_suppression_boundary(k_dense, 0.65, cfg)
    lam_auto = analytic_autonomous_boundary(k_dense, cfg)
    l_dense = np.linspace(1.2, 10.0, 200)
    kap_star_curve = analytic_critical_kappa(l_dense, 0.65, cfg)

    ax.plot(lam_sup_env, k_dense, color="#f8fafc", lw=2.0, ls="-", label=r"Analytic $\Lambda_{\mathrm{sup}}(\kappa)$")
    valid_auto = lam_auto <= 10.2
    ax.plot(lam_auto[valid_auto], k_dense[valid_auto], color="#fef08a", lw=2.0, ls="--", label=r"Analytic $\Lambda_{\mathrm{auto}}(\kappa)$")
    valid_ks = (kap_star_curve >= 0.0) & (kap_star_curve <= 1.0)
    ax.plot(l_dense[valid_ks], kap_star_curve[valid_ks], color="#0f172a", lw=2.2, ls="-.", label=r"Analytic $\kappa_{\mathrm{comp}}^*(\Lambda)$")

    # Mark the 4 canonical points from Exp D
    pts = [
        ("I", 1.0, 0.25),
        ("II", 2.4, 0.20),
        ("III", 7.0, 0.20),
        ("IV", 7.0, 0.75),
    ]
    for tag, px, py in pts:
        ax.scatter([px], [py], s=65, color="white", edgecolor="#0f172a", linewidth=1.2, zorder=6)
        ax.text(px + 0.18, py + 0.02, tag, color="white", fontsize=8.5, fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.12", fc="#0f172a", alpha=0.75, ec="none"), zorder=6)

    ax.text(1.06, 0.72, "I. Suppression\n/ Ossification", color="white", fontsize=7.5, fontweight="bold", ha="center",
            bbox=dict(boxstyle="round,pad=0.18", fc="#1e293b", alpha=0.78, ec="none"))
    ax.text(2.65, 0.09, "II. Parasitic\nCollapse", color="white", fontsize=8.0, fontweight="bold", ha="center",
            bbox=dict(boxstyle="round,pad=0.18", fc="#92400e", alpha=0.80, ec="none"))
    ax.text(8.45, 0.30, "III. Destructive\nReplacement", color="white", fontsize=8.2, fontweight="bold", ha="center",
            bbox=dict(boxstyle="round,pad=0.18", fc="#7f1d1d", alpha=0.82, ec="none"))
    ax.text(5.85, 0.84, "IV. Symbiogenetic\nIntegration ($\\Sigma_0 \\bowtie \\Delta$)", color="white", fontsize=8.5, fontweight="bold", ha="center",
            bbox=dict(boxstyle="round,pad=0.20", fc="#064e3b", alpha=0.82, ec="none"))

    ax.set_xlim(0.5, 10.0)
    ax.set_ylim(0.0, 1.0)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda = C_\Delta / C_0$")
    ax.set_ylabel(r"Complementarity $\kappa_{\mathrm{comp}}$")
    ax.set_title(r"(a) 4-Phase Transition Diagram ($\chi=0.65$, $n=10$ seeds)")
    ax.legend(loc="lower right", framealpha=0.88, fontsize=7.6)

    # --- Panel (b): Superlinear Synergy Leap ---
    ax = axes[0, 1]
    cm_sup = ax.pcolormesh(l_edges, k_edges, mean_super_a, cmap="viridis", vmin=0.0, vmax=np.percentile(mean_super_a, 98), shading="flat")
    ax.contour(lam_grid, kap_grid, frac_p4_a, levels=[0.5], colors=["white"], linewidths=1.8, linestyles="--")
    ax.plot(l_dense[valid_ks], kap_star_curve[valid_ks], color="#fbbf24", lw=1.8, ls="-.", label=r"$\kappa_{\mathrm{comp}}^*(\Lambda)$")
    cb = fig.colorbar(cm_sup, ax=ax, shrink=0.92, pad=0.02)
    cb.set_label(r"Superlinear Synergy Ratio $\mathcal{S}_{\mathrm{super}}$")
    ax.set_xlim(0.5, 10.0)
    ax.set_ylim(0.0, 1.0)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda = C_\Delta / C_0$")
    ax.set_ylabel(r"Complementarity $\kappa_{\mathrm{comp}}$")
    ax.set_title(r"(b) Lane–Martin / RAF Superlinear Leap $\mathcal{S}_{\mathrm{super}}$")
    ax.legend(loc="lower right", framealpha=0.85)

    # --- Panel (c): (Lambda vs chi) Slice: Pure Friction vs Complementarity ---
    ax = axes[0, 2]
    cm_b = ax.pcolormesh(l_edges, c_edges, arr["sym_b_k55"], cmap="YlGn", vmin=0.0, vmax=1.0, shading="flat")
    chi_star_55 = analytic_critical_chi(l_dense, 0.55, cfg)
    valid_c55 = (chi_star_55 >= 0.0) & (chi_star_55 <= 1.0)
    ax.plot(l_dense[valid_c55], chi_star_55[valid_c55], color="#0f172a", lw=2.2, ls="-.", label=r"Analytic $\chi^*(\Lambda,\ \kappa=0.55)$")

    # Overlay kappa=0.0 finite friction breakdown curve
    chi_star_0 = analytic_critical_chi(np.linspace(0.5, 2.0, 100), 0.0, cfg)
    lam_0 = np.linspace(0.5, 2.0, 100)
    v0 = chi_star_0 <= 1.0
    ax.plot(lam_0[v0], chi_star_0[v0], color="#dc2626", lw=2.2, ls="--", label=r"$\kappa=0$: $\chi^* = 0.72\Lambda / f_0$ (fails $\Lambda>1.11$)")
    ax.axvline(data["exp_a_2d_phase_chi65"]["analytic_floors_chi65"]["lambda_fric_breakdown"] / 0.65,
               color="#dc2626", lw=1.1, ls=":", alpha=0.85)

    cb_c = fig.colorbar(cm_b, ax=ax, shrink=0.92, pad=0.02)
    cb_c.set_label(r"Symbiogenesis Prob. ($\kappa_{\mathrm{comp}}=0.55$)")
    ax.set_xlim(0.5, 10.0)
    ax.set_ylim(0.0, 1.0)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda = C_\Delta / C_0$")
    ax.set_ylabel(r"Vertical Fate-Sharing $\chi$")
    ax.set_title(r"(c) Fate-Sharing $\chi$ vs. Pure Friction Breakdown")
    ax.legend(loc="lower right", framealpha=0.88, fontsize=7.6)

    # --- Panel (d): High-Asymmetry Scaling Sweep (Lambda up to 50) ---
    ax = axes[1, 0]
    lam_as = np.array(data["exp_c_high_asymmetry"]["lam_vals"])
    curves_meta = [
        ("pure_friction_chi95", r"$\kappa=0.00,\ \chi=0.95$ (Pure Friction)", "#dc2626", "--", "o"),
        ("subcritical_k30_chi65", r"$\kappa=0.30,\ \chi=0.65$ (Sub-critical)", "#d97706", ":", "s"),
        ("reentrant_k43_chi65", r"$\kappa=0.43,\ \chi=0.65$ (Re-entrant)", "#7c3aed", "-.", "^"),
        ("serial_bottleneck_k75_a75", r"$\kappa=0.75,\ \alpha_{\mathrm{cat}}=0.75$ (Bottleneck)", "#0284c7", "--", "d"),
        ("supercritical_k55_chi65", r"$\kappa=0.55,\ \chi=0.65$ (Super-critical)", "#059669", "-", "o"),
        ("high_comp_k75_chi65", r"$\kappa=0.75,\ \chi=0.65$ (Deep Symbiosis)", "#064e3b", "-", "*"),
    ]
    for key, label, col, ls, mk in curves_meta:
        prob = data["exp_c_high_asymmetry"]["curves"][key]["symbiogenesis_prob"]
        ax.plot(lam_as, prob, color=col, ls=ls, marker=mk, markersize=4.8, lw=1.9, label=label)

    ax.set_xscale("log")
    ax.set_ylim(-0.04, 1.06)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale, $0.5 \to 50$)")
    ax.set_ylabel(r"Symbiogenesis Survival Prob. $P(\Sigma_0 \bowtie \Delta)$")
    ax.set_title(r"(d) High-Asymmetry Scaling ($\Lambda \gg 1$)")
    ax.grid(True, which="both", alpha=0.22)
    ax.legend(loc="center left", bbox_to_anchor=(0.01, 0.56), framealpha=0.88, fontsize=7.3)

    # --- Panel (e): Exact Analytical Phase Boundary Families ---
    ax = axes[1, 1]
    l_long = np.geomspace(1.0, 60.0, 200)
    for chi_v, col, ls in [(0.35, "#b91c1c", "--"), (0.65, "#0f172a", "-"), (0.95, "#059669", "-.")]:
        ks = np.clip(analytic_critical_kappa(l_long, chi_v, cfg), 0.0, 1.0)
        k_inf = analytic_asymptotic_floors(chi_v, cfg)["kappa_star_inf"]
        ax.plot(l_long, ks, color=col, ls=ls, lw=2.0, label=rf"$\chi={chi_v:.2f}$ ($\kappa_\infty^*={k_inf:.3f}$)")
        ax.axhline(k_inf, color=col, ls=":", lw=1.0, alpha=0.6)

    # Plot Class-B bottleneck curve (alpha=0.75, chi=0.65)
    ks_bot = np.clip(analytic_critical_kappa(l_long, 0.65, cfg, psi=1.0, alpha_cat=0.75), 0.0, 1.0)
    ax.plot(l_long, ks_bot, color="#0284c7", ls="--", lw=1.9, label=r"Serial bottleneck $\alpha_{\mathrm{cat}}=0.75 \to 1$")

    # Overlay empirical 50% contour points from Exp A (chi=0.65)
    emp_l, emp_k = [], []
    for j, lv in enumerate(lam_grid):
        if lv < 3.2:
            continue
        col_p4 = frac_p4_a[:, j]
        idx = np.where((col_p4[:-1] < 0.5) & (col_p4[1:] >= 0.5))[0]
        if len(idx) > 0:
            i0 = int(idx[0])
            w = (0.5 - col_p4[i0]) / max(col_p4[i0 + 1] - col_p4[i0], 1e-12)
            emp_l.append(float(lv))
            emp_k.append(float(kap_grid[i0] + w * (kap_grid[i0 + 1] - kap_grid[i0])))
    ax.scatter(emp_l[::2], emp_k[::2], color="#fbbf24", edgecolor="#0f172a", s=34, zorder=6, label=r"Numerical 50% ($\chi=0.65$)")

    k_floor = analytic_asymptotic_floors(1.0, cfg)["kappa_min_at_chi1"]
    ax.axhspan(0.0, k_floor, color="#fee2e2", alpha=0.45, label=rf"Hard floor $\kappa_{{\min}}={k_floor:.3f}$ ($\chi=1$)")
    ax.set_xscale("log")
    ax.set_ylim(0.0, 1.02)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale)")
    ax.set_ylabel(r"Critical Complementarity $\kappa_{\mathrm{comp}}^*(\Lambda, \chi)$")
    ax.set_title(r"(e) Analytical Phase Boundaries & Asymptotic Floors")
    ax.grid(True, which="both", alpha=0.22)
    ax.legend(loc="lower right", framealpha=0.88, fontsize=7.2)

    # --- Panel (f): Canonical Dynamical Trajectories Across 4 Phases ---
    ax = axes[1, 2]
    traj = data["exp_d_trajectories"]
    t_arr = np.array(traj["symbiogenesis"]["times"])
    styles = [
        ("suppression", r"I. Suppression ($x_0$)", "#475569", "--"),
        ("parasitic_collapse", r"II. Parasitic Collapse ($x_0$)", "#d97706", ":"),
        ("destructive_replacement", r"III. Replacement ($x_\Delta$)", "#b91c1c", "-."),
        ("symbiogenesis", r"IV. Symbiogenesis ($x_0, x_\Delta$)", "#059669", "-"),
    ]
    ax.plot(t_arr, traj["suppression"]["det_x0"], color="#475569", ls="--", lw=1.8, label=r"I. Suppression ($x_0 \to 1, x_\Delta \to 0$)")
    ax.plot(t_arr, traj["parasitic_collapse"]["det_x0"], color="#d97706", ls=":", lw=2.0, label=r"II. Parasitic Collapse ($x_0, x_\Delta \to 0$)")
    ax.plot(t_arr, traj["destructive_replacement"]["det_xd"], color="#b91c1c", ls="-.", lw=2.0, label=r"III. Replacement ($x_\Delta \to 1.15, x_0 \to 0$)")
    ax.plot(t_arr, traj["symbiogenesis"]["det_x0"], color="#059669", ls="-", lw=2.2, label=r"IV. Symbiogenesis ($x_0^* > K_0$)")
    ax.plot(t_arr, traj["symbiogenesis"]["det_xd"], color="#10b981", ls="-", lw=1.5, alpha=0.85, label=r"IV. Symbiogenesis ($x_\Delta^* > 0$)")
    ax.axhline(cfg.x_viab, color="#64748b", ls=":", lw=1.0, label=rf"Viability threshold $x_{{\mathrm{{viab}}}}={cfg.x_viab}$")

    ax.set_xlim(0.0, 45.0)
    ax.set_yscale("symlog", linthresh=1.0)
    ax.set_ylim(-0.02, 22.0)
    ax.set_xlabel(r"Dynamical Time $t$")
    ax.set_ylabel(r"Closure Biomass / Viability ($x_0, x_\Delta$, symlog)")
    ax.set_title("(f) Representative 4-Phase Dynamical Trajectories")
    ax.legend(loc="center right", framealpha=0.90, fontsize=7.2)

    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg = SymbiogenesisConfig()
    data = run_all_experiments(cfg)

    # Plot PNG + PDF
    fig_path = out_dir / "fig_v3_4_symbiogenesis_phase.png"
    plot_symbiogenesis_figure(data, cfg, fig_path)

    # Strip large raw grid arrays before saving JSON metrics summary
    json_payload = {k: v for k, v in data.items() if k != "arrays"}
    json_path = out_dir / "symbiogenesis_metrics.json"
    json_path.write_text(json.dumps(json_payload, indent=2), encoding="utf-8")

    print(f"Completed in {data['runtime_seconds']:.2f}s")
    print("Exp A Phase Fractions:", json.dumps(data["exp_a_2d_phase_chi65"]["phase_fractions"]))
    print("Analytic kappa* MAE:", f"{data['exp_a_2d_phase_chi65']['analytic_kappa_star_mae']:.4f}")
    print("Max Superlinear Ratio:", f"{data['exp_a_2d_phase_chi65']['max_superlinear_ratio']:.3f}")
    print(f"Saved JSON: {json_path}")
    print(f"Saved Fig:  {fig_path} (+ .pdf)")


if __name__ == "__main__":
    main()
