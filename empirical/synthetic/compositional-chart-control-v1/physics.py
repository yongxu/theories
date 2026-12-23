"""Henson & Seborg (1997) 2-Input Non-Isothermal Exothermic CSTR Benchmark Physics.

DE-31 tag: external-standard-physics-sim
T1-18: Pure physical chemical-reactor state-space simulation (no market metaphors).

Canonical plant parameters (Henson & Seborg 1997, nonlinear process control):
  States:  x = (C_A [mol/L], T [K])            (n = 2)
  Inputs:  u = (T_c [K], q [L/min])            (m = 2)
  Nominal: x_nom = [0.5, 350.0], u_nom = [300.0, 100.0]
  Scaling: sx = [0.2, 20.0], su = [25.0, 50.0]
  Bounds:  C_A in [0.05, 0.95], T in [300.0, 405.0]
           T_c in [250.0, 350.0], q in [30.0, 200.0]
  Sample:  dt = 0.15 min, RK4 with 8 sub-steps

Strata (5 clean regimes; zero oracle flags exposed to non-oracle controllers):
  1. stationary               (350 steps; G5 negative control past windup scale)
  2. single_sensor_chart      (180 steps; continuous novel Phi_1 in GL(2) onset at t=60)
  3. single_actuator_routing  (180 steps; continuous novel Psi_1 in GL(2) onset at t=60)
  4. zero_shot_composition    (310 steps; Phase 0: (I,I), Phase 1: (Phi_1,I),
                               washout: (I,I), Phase 2: (I,Psi_1),
                               Phase 3: UNSEEN (Phi_1,Psi_1) under tight disturbance)
  5. wall_w1_diagnostic       (180 steps; simultaneous kinetics shift + Phi_1;
                               logged separately as expected-impossibility diagnostic)
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any

import numpy as np

STRATA: tuple[str, ...] = (
    "stationary",
    "single_sensor_chart",
    "single_actuator_routing",
    "zero_shot_composition",
    "wall_w1_diagnostic",
)

ACTIVE_NONSTATIONARY_STRATA: tuple[str, ...] = (
    "single_sensor_chart",
    "single_actuator_routing",
    "zero_shot_composition",
)

DEV_COUNTS: dict[str, int] = {
    "stationary": 8,
    "single_sensor_chart": 8,
    "single_actuator_routing": 8,
    "zero_shot_composition": 8,
    "wall_w1_diagnostic": 4,
}

HELDOUT_COUNTS: dict[str, int] = {
    "stationary": 30,
    "single_sensor_chart": 30,
    "single_actuator_routing": 30,
    "zero_shot_composition": 30,
    "wall_w1_diagnostic": 15,
}

DEV_SEED_BASE = 100_000
HELDOUT_SEED_BASE = 200_000

# Canonical phase boundaries for zero_shot_composition (total = 420 steps)
ZSC_PHASE0_END = 60     # [0, 60):    (Phi_0, Psi_0) burn-in
ZSC_PHASE1_END = 175    # [60, 175):  (Phi_1, Psi_0) learn Phi_1 (55-step geodesic + 60-step plateau)
ZSC_WASHOUT_END = 255   # [175, 255): (Phi_0, Psi_0) return to nominal (1-factor geodesic)
ZSC_PHASE2_END = 370    # [255, 370): (Phi_0, Psi_1) learn Psi_1 (55-step geodesic + 60-step plateau)
ZSC_HORIZON = 420       # [370, 420): ABRUPT UNSEEN (Phi_1, Psi_1) under tight disturbance
LEARN_RAMP_STEPS = 55


@dataclass(frozen=True)
class CSTRParams:
    """Immutable Henson-Seborg (1997) 2-input exothermic CSTR parameters."""

    V: float = 100.0
    C_Af: float = 1.0
    T_f: float = 350.0
    rho: float = 1000.0
    C_p: float = 0.239
    neg_dH: float = 5.0e4
    k0: float = 7.2e10
    E_R: float = 8750.0
    UA: float = 5.0e4

    dt: float = 0.15
    rk4_substeps: int = 8

    x_nom: tuple[float, float] = (0.5, 350.0)
    u_nom: tuple[float, float] = (300.0, 100.0)
    sx: tuple[float, float] = (0.2, 20.0)
    su: tuple[float, float] = (25.0, 50.0)
    x_lo: tuple[float, float] = (0.05, 300.0)
    x_hi: tuple[float, float] = (0.95, 405.0)
    u_lo: tuple[float, float] = (250.0, 30.0)
    u_hi: tuple[float, float] = (350.0, 200.0)

    sigma_meas: float = 0.03
    sigma_dist_stationary: float = 0.05
    sigma_dist_learn: float = 0.015
    sigma_dist_tight: float = 0.11
    kick_bound_tight: float = 0.35

    @property
    def n(self) -> int:
        return 2

    @property
    def m(self) -> int:
        return 2

    def x_nom_arr(self) -> np.ndarray:
        return np.array(self.x_nom, dtype=np.float64)

    def u_nom_arr(self) -> np.ndarray:
        return np.array(self.u_nom, dtype=np.float64)

    def sx_arr(self) -> np.ndarray:
        return np.array(self.sx, dtype=np.float64)

    def su_arr(self) -> np.ndarray:
        return np.array(self.su, dtype=np.float64)

    def x_lo_arr(self) -> np.ndarray:
        return np.array(self.x_lo, dtype=np.float64)

    def x_hi_arr(self) -> np.ndarray:
        return np.array(self.x_hi, dtype=np.float64)

    def u_lo_arr(self) -> np.ndarray:
        return np.array(self.u_lo, dtype=np.float64)

    def u_hi_arr(self) -> np.ndarray:
        return np.array(self.u_hi, dtype=np.float64)


@dataclass(frozen=True)
class EpisodeSpec:
    """Complete deterministic specification of one simulated plant episode."""

    episode_id: str
    split: str
    stratum: str
    stratum_idx: int
    seed: int
    horizon: int
    phi1: tuple[tuple[float, float], tuple[float, float]]
    psi1: tuple[tuple[float, float], tuple[float, float]]
    phi1_angle: float = 0.0
    phi1_scales: tuple[float, float] = (1.0, 1.0)
    psi1_angle: float = 0.0
    psi1_scales: tuple[float, float] = (1.0, 1.0)
    k0_mult: float = 1.0
    ua_mult: float = 1.0
    onset_step: int = 60
    phase3_step: int = ZSC_PHASE2_END


def cstr_rhs(
    x: np.ndarray,
    u: np.ndarray,
    p: CSTRParams,
    k0_mult: float = 1.0,
    ua_mult: float = 1.0,
) -> np.ndarray:
    """Continuous-time nonlinear ODE for the Henson-Seborg (1997) 2-input CSTR."""
    ca = float(x[0])
    temp = float(np.clip(x[1], 200.0, 600.0))
    tc = float(u[0])
    q = float(max(u[1], 10.0))
    k = (p.k0 * k0_mult) * math.exp(-p.E_R / temp)
    rate = k * max(ca, 0.0)
    dca = (q / p.V) * (p.C_Af - ca) - rate
    dtemp = (
        (q / p.V) * (p.T_f - temp)
        + (p.neg_dH / (p.rho * p.C_p)) * rate
        + ((p.UA * ua_mult) / (p.V * p.rho * p.C_p)) * (tc - temp)
    )
    return np.array([dca, dtemp], dtype=np.float64)


def rk4_step(
    x: np.ndarray,
    u: np.ndarray,
    p: CSTRParams,
    k0_mult: float = 1.0,
    ua_mult: float = 1.0,
) -> np.ndarray:
    """Advance nonlinear CSTR state by dt using fixed-step RK4 integration."""
    h = p.dt / float(p.rk4_substeps)
    y = x.astype(np.float64, copy=True)
    for _ in range(p.rk4_substeps):
        k1 = cstr_rhs(y, u, p, k0_mult=k0_mult, ua_mult=ua_mult)
        k2 = cstr_rhs(y + 0.5 * h * k1, u, p, k0_mult=k0_mult, ua_mult=ua_mult)
        k3 = cstr_rhs(y + 0.5 * h * k2, u, p, k0_mult=k0_mult, ua_mult=ua_mult)
        k4 = cstr_rhs(y + h * k3, u, p, k0_mult=k0_mult, ua_mult=ua_mult)
        y = y + (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    return y


def discrete_lqr(
    a_mat: np.ndarray,
    b_mat: np.ndarray,
    q_mat: np.ndarray,
    r_mat: np.ndarray,
    iters: int = 45,
) -> np.ndarray:
    """Solve discrete-time algebraic Riccati equation by value iteration."""
    q_sym = 0.5 * (q_mat + q_mat.T)
    r_sym = 0.5 * (r_mat + r_mat.T)
    p_mat = q_sym.copy()
    for _ in range(iters):
        bt_p_b = r_sym + b_mat.T @ p_mat @ b_mat
        bt_p_b = 0.5 * (bt_p_b + bt_p_b.T)
        k_mat = np.linalg.solve(bt_p_b, b_mat.T @ p_mat @ a_mat)
        p_new = q_sym + a_mat.T @ p_mat @ (a_mat - b_mat @ k_mat)
        p_new = 0.5 * (p_new + p_new.T)
        if not np.all(np.isfinite(p_new)):
            raise ValueError("Riccati iteration diverged")
        if float(np.max(np.abs(p_new - p_mat))) < 1e-6:
            return k_mat
        p_mat = p_new
    bt_p_b = r_sym + b_mat.T @ p_mat @ b_mat
    return np.linalg.solve(bt_p_b, b_mat.T @ p_mat @ a_mat)


def linearize_nominal(p: CSTRParams | None = None) -> tuple[np.ndarray, np.ndarray]:
    """Central-difference linearization in dimensionless (dx, du) coordinates."""
    if p is None:
        p = CSTRParams()
    x_nom = p.x_nom_arr()
    u_nom = p.u_nom_arr()
    sx = p.sx_arr()
    su = p.su_arr()
    eps = 1e-5
    a_d = np.zeros((p.n, p.n), dtype=np.float64)
    b_d = np.zeros((p.n, p.m), dtype=np.float64)
    for j in range(p.n):
        dp = np.zeros(p.n, dtype=np.float64)
        dp[j] = eps * sx[j]
        xp = rk4_step(x_nom + dp, u_nom, p)
        xm = rk4_step(x_nom - dp, u_nom, p)
        a_d[:, j] = ((xp - xm) / sx) / (2.0 * eps)
    for j in range(p.m):
        du = np.zeros(p.m, dtype=np.float64)
        du[j] = eps * su[j]
        xp = rk4_step(x_nom, u_nom + du, p)
        xm = rk4_step(x_nom, u_nom - du, p)
        b_d[:, j] = ((xp - xm) / sx) / (2.0 * eps)
    return a_d, b_d


def sylvester_smin(
    a_d: np.ndarray, b_d: np.ndarray, alpha: float = 1.0
) -> tuple[float, float]:
    """Singular values of L(Phi) = [Phi A - A Phi; sqrt(alpha) Phi B]."""
    n = a_d.shape[0]
    cols = []
    w = math.sqrt(alpha)
    for k in range(n * n):
        e_k = np.zeros((n, n), dtype=np.float64)
        e_k.flat[k] = 1.0
        r1 = (e_k @ a_d - a_d @ e_k).reshape(-1)
        r2 = (w * (e_k @ b_d)).reshape(-1)
        cols.append(np.concatenate([r1, r2]))
    l_mat = np.column_stack(cols)
    s_vals = np.linalg.svd(l_mat, compute_uv=False)
    return float(s_vals[-1]), float(s_vals[0] / max(s_vals[-1], 1e-15))


def nominal_model_info(p: CSTRParams | None = None) -> dict[str, Any]:
    """Public nominal model metadata passed to every controller on reset().

    Contains ZERO simulator noise priors (no sigma_meas, no sigma_dist),
    ZERO fault flags, and ZERO episode metadata (DE-37).
    """
    if p is None:
        p = CSTRParams()
    a_d, b_d = linearize_nominal(p)
    q_nom = np.eye(p.n, dtype=np.float64)
    r_nom = 0.35 * np.eye(p.m, dtype=np.float64)
    k_nom = discrete_lqr(a_d, b_d, q_nom, r_nom)
    dx_lo = (p.x_lo_arr() - p.x_nom_arr()) / p.sx_arr()
    dx_hi = (p.x_hi_arr() - p.x_nom_arr()) / p.sx_arr()
    du_lo = (p.u_lo_arr() - p.u_nom_arr()) / p.su_arr()
    du_hi = (p.u_hi_arr() - p.u_nom_arr()) / p.su_arr()
    return {
        "n": p.n,
        "m": p.m,
        "dt": p.dt,
        "A_d": a_d,
        "B_d": b_d,
        "Q_lqr": q_nom,
        "R_lqr": r_nom,
        "K_nom": k_nom,
        "dx_lo": dx_lo,
        "dx_hi": dx_hi,
        "du_lo": du_lo,
        "du_hi": du_hi,
    }


def cstr_causal_sanity_check(p: CSTRParams | None = None) -> dict[str, Any]:
    """Verify nominal operating point, open-loop instability, and Sylvester rank."""
    if p is None:
        p = CSTRParams()
    rhs_nom = cstr_rhs(p.x_nom_arr(), p.u_nom_arr(), p)
    a_d, b_d = linearize_nominal(p)
    eigs_ad = sorted(float(abs(v)) for v in np.linalg.eigvals(a_d))
    sv_b = np.linalg.svd(b_d, compute_uv=False)
    smin_1, scond_1 = sylvester_smin(a_d, b_d, alpha=1.0)
    smin_5, scond_5 = sylvester_smin(a_d, b_d, alpha=5.0)
    k_nom = discrete_lqr(a_d, b_d, np.eye(p.n), 0.35 * np.eye(p.m))
    rho_cl = float(np.max(np.abs(np.linalg.eigvals(a_d - b_d @ k_nom))))
    return {
        "rhs_nom_norm": float(np.linalg.norm(rhs_nom)),
        "eig_abs_Ad": eigs_ad,
        "cond_B": float(sv_b[0] / max(sv_b[-1], 1e-15)),
        "sylv_smin_alpha_1": smin_1,
        "sylv_cond_alpha_1": scond_1,
        "sylv_smin_alpha_5": smin_5,
        "sylv_cond_alpha_5": scond_5,
        "rho_cl_nom": rho_cl,
    }


def _mat_to_tuple(mat: np.ndarray) -> tuple[tuple[float, float], tuple[float, float]]:
    return (
        (float(mat[0, 0]), float(mat[0, 1])),
        (float(mat[1, 0]), float(mat[1, 1])),
    )


def _rot2(angle: float) -> np.ndarray:
    c = math.cos(angle)
    s = math.sin(angle)
    return np.array([[c, -s], [s, c]], dtype=np.float64)


def _geodesic_phi(alpha: float, angle: float, scales: tuple[float, float]) -> np.ndarray:
    a = float(np.clip(alpha, 0.0, 1.0))
    sc = np.array([scales[0] ** a, scales[1] ** a], dtype=np.float64)
    return np.diag(sc) @ _rot2(a * angle)


def _geodesic_psi(alpha: float, angle: float, scales: tuple[float, float]) -> np.ndarray:
    a = float(np.clip(alpha, 0.0, 1.0))
    sc = np.array([scales[0] ** a, scales[1] ** a], dtype=np.float64)
    return _rot2(a * angle) @ np.diag(sc)


def sample_sensor_chart(rng: np.random.Generator, n: int = 2) -> tuple[np.ndarray, float, tuple[float, float]]:
    """Continuous randomized GL+(2) sensor chart far from identity (no menu)."""
    if n != 2:
        raise ValueError("GL+(2) generator requires n=2")
    angle = float(rng.uniform(1.35, 2.85)) * float(rng.choice([-1.0, 1.0]))
    scales_arr = rng.uniform(0.78, 1.28, size=2)
    scales = (float(scales_arr[0]), float(scales_arr[1]))
    phi = np.diag(scales_arr) @ _rot2(angle)
    return phi, angle, scales


def sample_actuator_routing(rng: np.random.Generator, m: int = 2) -> tuple[np.ndarray, float, tuple[float, float]]:
    """Continuous randomized GL+(2) actuator routing far from identity (no menu)."""
    if m != 2:
        raise ValueError("GL+(2) generator requires m=2")
    angle = float(rng.uniform(1.35, 2.85)) * float(rng.choice([-1.0, 1.0]))
    scales_arr = rng.uniform(0.78, 1.28, size=2)
    scales = (float(scales_arr[0]), float(scales_arr[1]))
    psi = _rot2(angle) @ np.diag(scales_arr)
    return psi, angle, scales


def generate_episode_specs(split: str) -> list[EpisodeSpec]:
    """Generate strictly disjoint deterministic episode lists for dev or heldout."""
    if split == "dev":
        counts = DEV_COUNTS
        seed_base = DEV_SEED_BASE
    elif split == "heldout":
        counts = HELDOUT_COUNTS
        seed_base = HELDOUT_SEED_BASE
    else:
        raise ValueError(f"Unsupported split: {split!r}")

    specs: list[EpisodeSpec] = []
    for s_order, stratum in enumerate(STRATA):
        n_ep = counts[stratum]
        if stratum == "stationary":
            horizon = 350
        elif stratum == "zero_shot_composition":
            horizon = ZSC_HORIZON
        else:
            horizon = 180
        for idx in range(n_ep):
            seed = seed_base + s_order * 1000 + idx
            rng = np.random.default_rng(seed)
            phi1, phi_ang, phi_sc = sample_sensor_chart(rng, 2)
            psi1, psi_ang, psi_sc = sample_actuator_routing(rng, 2)
            k0_mult = 1.0
            ua_mult = 1.0
            if stratum == "wall_w1_diagnostic":
                # Simultaneous internal kinetics + heat-transfer shift (unidentifiable W1)
                k0_mult = float(rng.uniform(0.65, 0.80) if rng.random() < 0.5 else rng.uniform(1.25, 1.45))
                ua_mult = float(rng.uniform(0.65, 0.80) if rng.random() < 0.5 else rng.uniform(1.25, 1.45))
            specs.append(
                EpisodeSpec(
                    episode_id=f"{split}_{stratum}_{idx:02d}",
                    split=split,
                    stratum=stratum,
                    stratum_idx=idx,
                    seed=seed,
                    horizon=horizon,
                    phi1=_mat_to_tuple(phi1),
                    psi1=_mat_to_tuple(psi1),
                    phi1_angle=phi_ang,
                    phi1_scales=phi_sc,
                    psi1_angle=psi_ang,
                    psi1_scales=psi_sc,
                    k0_mult=k0_mult,
                    ua_mult=ua_mult,
                    onset_step=60,
                    phase3_step=ZSC_PHASE2_END,
                )
            )
    return specs


def build_partner_map(specs: list[EpisodeSpec]) -> dict[str, EpisodeSpec]:
    """Deterministic disjoint partner assignment within the same stratum (no self)."""
    by_stratum: dict[str, list[EpisodeSpec]] = {}
    for sp in specs:
        by_stratum.setdefault(sp.stratum, []).append(sp)
    mapping: dict[str, EpisodeSpec] = {}
    for stratum, group in by_stratum.items():
        if len(group) < 2:
            raise ValueError(f"Stratum {stratum!r} needs >= 2 episodes for yoked partners")
        shift = max(1, len(group) // 2)
        for i, sp in enumerate(group):
            mapping[sp.episode_id] = group[(i + shift) % len(group)]
    return mapping


def _regime_at(
    spec: EpisodeSpec, t: int, p: CSTRParams
) -> tuple[np.ndarray, np.ndarray, float, float, float, int]:
    """Return (Phi_t, Psi_t, k0_mult, ua_mult, sigma_dist, phase_id) at step t."""
    eye2 = np.eye(2, dtype=np.float64)
    phi1 = np.array(spec.phi1, dtype=np.float64)
    psi1 = np.array(spec.psi1, dtype=np.float64)

    if spec.stratum == "stationary":
        return eye2, eye2, 1.0, 1.0, p.sigma_dist_stationary, 0
    if spec.stratum == "single_sensor_chart":
        if t < spec.onset_step:
            return eye2, eye2, 1.0, 1.0, p.sigma_dist_stationary, 0
        alpha = min(1.0, float(t - spec.onset_step + 1) / float(LEARN_RAMP_STEPS))
        phi_t = _geodesic_phi(alpha, spec.phi1_angle, spec.phi1_scales) if alpha < 1.0 else phi1
        return phi_t, eye2, 1.0, 1.0, p.sigma_dist_learn, 1
    if spec.stratum == "single_actuator_routing":
        if t < spec.onset_step:
            return eye2, eye2, 1.0, 1.0, p.sigma_dist_stationary, 0
        alpha = min(1.0, float(t - spec.onset_step + 1) / float(LEARN_RAMP_STEPS))
        psi_t = _geodesic_psi(alpha, spec.psi1_angle, spec.psi1_scales) if alpha < 1.0 else psi1
        return eye2, psi_t, 1.0, 1.0, p.sigma_dist_learn, 2
    if spec.stratum == "wall_w1_diagnostic":
        if t < spec.onset_step:
            return eye2, eye2, 1.0, 1.0, p.sigma_dist_stationary, 0
        alpha = min(1.0, float(t - spec.onset_step + 1) / float(LEARN_RAMP_STEPS))
        phi_t = _geodesic_phi(alpha, spec.phi1_angle, spec.phi1_scales) if alpha < 1.0 else phi1
        k0_t = 1.0 + alpha * (spec.k0_mult - 1.0)
        ua_t = 1.0 + alpha * (spec.ua_mult - 1.0)
        return phi_t, eye2, k0_t, ua_t, p.sigma_dist_learn, 1
    if spec.stratum == "zero_shot_composition":
        if t < ZSC_PHASE0_END:
            return eye2, eye2, 1.0, 1.0, p.sigma_dist_stationary, 0
        if t < ZSC_PHASE1_END:
            alpha = min(1.0, float(t - ZSC_PHASE0_END + 1) / float(LEARN_RAMP_STEPS))
            phi_t = _geodesic_phi(alpha, spec.phi1_angle, spec.phi1_scales) if alpha < 1.0 else phi1
            return phi_t, eye2, 1.0, 1.0, p.sigma_dist_learn, 1
        if t < ZSC_WASHOUT_END:
            alpha = max(0.0, 1.0 - float(t - ZSC_PHASE1_END + 1) / float(LEARN_RAMP_STEPS))
            phi_t = _geodesic_phi(alpha, spec.phi1_angle, spec.phi1_scales) if alpha > 0.0 else eye2
            return phi_t, eye2, 1.0, 1.0, p.sigma_dist_learn, 0
        if t < ZSC_PHASE2_END:
            alpha = min(1.0, float(t - ZSC_WASHOUT_END + 1) / float(LEARN_RAMP_STEPS))
            psi_t = _geodesic_psi(alpha, spec.psi1_angle, spec.psi1_scales) if alpha < 1.0 else psi1
            return eye2, psi_t, 1.0, 1.0, p.sigma_dist_learn, 2
        return phi1, psi1, 1.0, 1.0, p.sigma_dist_tight, 3
    raise ValueError(f"Unknown stratum: {spec.stratum!r}")


def _normalized_margin(x: np.ndarray, p: CSTRParams) -> float:
    """Normalized physical viability margin in dx units (>= 0 inside box)."""
    x_lo = p.x_lo_arr()
    x_hi = p.x_hi_arr()
    sx = p.sx_arr()
    margins = np.minimum((x - x_lo) / sx, (x_hi - x) / sx)
    return float(np.min(margins))


def run_episode(
    controller: Any,
    spec: EpisodeSpec,
    p: CSTRParams | None = None,
    record_trace: bool = False,
) -> dict[str, Any]:
    """Run one closed-loop episode with strict zero-leakage observation interface."""
    if p is None:
        p = CSTRParams()
    rng = np.random.default_rng(spec.seed + 77)
    model_info = nominal_model_info(p)
    controller.reset(model_info)

    x_nom = p.x_nom_arr()
    u_nom = p.u_nom_arr()
    sx = p.sx_arr()
    su = p.su_arr()
    x_lo = p.x_lo_arr()
    x_hi = p.x_hi_arr()
    u_lo = p.u_lo_arr()
    u_hi = p.u_hi_arr()

    # Pre-generate common random numbers for exact paired arm comparisons
    z_meas = rng.normal(0.0, 1.0, size=(spec.horizon, p.n))
    z_dist = rng.normal(0.0, 1.0, size=(spec.horizon, p.n))
    x0_kick = rng.uniform(-0.08, 0.08, size=p.n) * sx
    p3_kick = rng.uniform(-p.kick_bound_tight, p.kick_bound_tight, size=p.n) * sx

    x = x_nom + x0_kick
    is_oracle = bool(getattr(controller, "is_oracle", False))

    tripped = False
    trip_step = spec.horizon
    phase3_reached = spec.stratum != "zero_shot_composition"
    phase3_survived = False
    margin_sum = 0.0
    action_energy_sum = 0.0
    pred_sq_sum = 0.0
    pred_count = 0
    trace: list[dict[str, Any]] = []
    actions: list[list[float]] = []

    first_meta_step: int | None = None
    meta_event_count = 0
    atlas_hits = 0
    atlas_zero_shot_hits = 0
    coalesce_count = 0
    truncation_count = 0

    for t in range(spec.horizon):
        phi_t, psi_t, k0_m, ua_m, sig_dist, phase_id = _regime_at(spec, t, p)

        # At Phase 3 onset, apply the physical disturbance burst (identical across arms!)
        if spec.stratum == "zero_shot_composition" and t == spec.phase3_step:
            phase3_reached = True
            x = x_nom + p3_kick

        dx_true = (x - x_nom) / sx
        v_t = p.sigma_meas * z_meas[t]
        y_obs = phi_t @ (dx_true + v_t)

        if is_oracle:
            du_cmd, info = controller.step_oracle(t, y_obs, phi_t, psi_t)
        else:
            du_cmd, info = controller.step(t, y_obs)

        du_cmd = np.asarray(du_cmd, dtype=np.float64)
        if du_cmd.shape != (p.m,) or not np.all(np.isfinite(du_cmd)):
            du_cmd = np.zeros(p.m, dtype=np.float64)

        u_cmd = np.clip(u_nom + su * du_cmd, u_lo, u_hi)
        du_clipped = (u_cmd - u_nom) / su
        u_eff = np.clip(u_nom + su * (psi_t @ du_clipped), u_lo, u_hi)

        action_energy_sum += float(np.dot(du_clipped, du_clipped))
        if hasattr(controller, "record_applied_input"):
            controller.record_applied_input(du_clipped)

        if info.get("meta_event", False):
            meta_event_count += 1
            if first_meta_step is None:
                first_meta_step = t
        if info.get("atlas_hit", False):
            atlas_hits += 1
        if info.get("atlas_zero_shot_hit", False):
            atlas_zero_shot_hits += 1
        if info.get("coalesced", False):
            coalesce_count += 1
        if info.get("truncated", False):
            truncation_count += 1
        if info.get("pred_err_sq") is not None:
            pred_sq_sum += float(info["pred_err_sq"])
            pred_count += 1

        if record_trace:
            actions.append([float(du_clipped[0]), float(du_clipped[1])])
            trace.append(
                {
                    "t": t,
                    "phase_id": phase_id,
                    "meta_event": bool(info.get("meta_event", False)),
                    "alarm": bool(info.get("alarm", False)),
                    "atlas_hit": bool(info.get("atlas_hit", False)),
                    "atlas_zero_shot_hit": bool(info.get("atlas_zero_shot_hit", False)),
                    "coalesced": bool(info.get("coalesced", False)),
                    "d2": float(info.get("d2", 0.0)),
                    "mode": str(info.get("mode", "")),
                    "active_phi": info.get("active_phi"),
                    "active_psi": info.get("active_psi"),
                    "bank_phi": info.get("bank_phi"),
                    "bank_psi": info.get("bank_psi"),
                }
            )

        w_t = sig_dist * z_dist[t] * sx
        x_next = rk4_step(x, u_eff, p, k0_mult=k0_m, ua_mult=ua_m) + w_t

        if not np.all(np.isfinite(x_next)) or np.any(x_next <= x_lo) or np.any(x_next >= x_hi):
            tripped = True
            trip_step = t + 1
            x = x_next
            break

        margin_sum += max(0.0, _normalized_margin(x_next, p))
        x = x_next

    survived = not tripped
    if spec.stratum == "zero_shot_composition":
        phase3_survived = bool(phase3_reached and survived)
    else:
        phase3_survived = survived

    m_viab = margin_sum / float(spec.horizon)
    mean_action_energy = action_energy_sum / float(max(1, trip_step))
    pred_mse = pred_sq_sum / float(max(1, pred_count))

    result: dict[str, Any] = {
        "episode_id": spec.episode_id,
        "split": spec.split,
        "stratum": spec.stratum,
        "stratum_idx": spec.stratum_idx,
        "seed": spec.seed,
        "horizon": spec.horizon,
        "survived": survived,
        "v_surv": 1.0 if survived else 0.0,
        "trip_step": trip_step,
        "m_viab": m_viab,
        "phase3_reached": bool(phase3_reached),
        "phase3_survived": bool(phase3_survived),
        "first_meta_step": first_meta_step,
        "meta_event_count": meta_event_count,
        "atlas_hits": atlas_hits,
        "atlas_zero_shot_hits": atlas_zero_shot_hits,
        "coalesce_count": coalesce_count,
        "truncation_count": truncation_count,
        "action_energy": mean_action_energy,
        "pred_mse": pred_mse,
    }
    if record_trace:
        result["trace"] = trace
        result["actions"] = actions
    return result
