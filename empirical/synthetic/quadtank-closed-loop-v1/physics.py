"""Johansson (2000) IEEE TCST Quadruple-Tank Process physics simulator.

Honest DE-31 provenance tag: `external-standard-physics-sim`
This is a published, community-authored nonlinear multivariable process
benchmark (K. H. Johansson, "The quadruple-tank process: a multivariable
laboratory process with an adjustable zero," IEEE Trans. Control Syst.
Technol., 8(3):456-465, 2000). It is NOT hardware / `external-world` data.

Zero oracle fault flags, true states, or fault onset times are exposed to
controllers. Controllers receive only the noisy measurement vector
`y_t in R^4` and command pump voltages `u_t in [0.0, 6.5]^2`.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Sequence

import numpy as np

DE31_TAG = "external-standard-physics-sim"

STRATA: tuple[str, ...] = (
    "drift",
    "pc1_reversal",
    "de19_reencode",
    "stationary",
)

NONSTATIONARY_STRATA: tuple[str, ...] = (
    "drift",
    "pc1_reversal",
    "de19_reencode",
)

DEV_COUNTS: dict[str, int] = {
    "drift": 8,
    "pc1_reversal": 8,
    "de19_reencode": 8,
    "stationary": 6,
}

HELDOUT_COUNTS: dict[str, int] = {
    "drift": 30,
    "pc1_reversal": 30,
    "de19_reencode": 30,
    "stationary": 30,
}

DEV_SEED_BASE = 100_000
HELDOUT_SEED_BASE = 200_000
STRATUM_SEED_STRIDE = 10_000


@dataclass(frozen=True)
class QuadTankParams:
    """Canonical minimum-phase Table I parameters from Johansson (2000)."""

    A: tuple[float, float, float, float] = (28.0, 32.0, 28.0, 32.0)
    a: tuple[float, float, float, float] = (0.071, 0.057, 0.071, 0.057)
    g: float = 981.0
    k1: float = 3.33
    k2: float = 3.35
    gamma1: float = 0.70
    gamma2: float = 0.60
    u_nom: tuple[float, float] = (3.0, 3.0)
    u_min: float = 0.0
    u_max: float = 6.5
    h_min: float = 1.0
    h_max: float = 20.0
    dt: float = 2.0
    rk4_substeps: int = 4
    steps: int = 300
    sig_h: float = 0.12


def quadtank_steady_state(p: QuadTankParams = QuadTankParams()) -> np.ndarray:
    """Exact analytical steady-state tank levels (cm) at nominal voltages."""
    u1, u2 = p.u_nom
    h3 = (((1.0 - p.gamma2) * p.k2 * u2) / p.a[2]) ** 2 / (2.0 * p.g)
    h4 = (((1.0 - p.gamma1) * p.k1 * u1) / p.a[3]) ** 2 / (2.0 * p.g)
    q1 = p.gamma1 * p.k1 * u1 + p.a[2] * math.sqrt(2.0 * p.g * h3)
    q2 = p.gamma2 * p.k2 * u2 + p.a[3] * math.sqrt(2.0 * p.g * h4)
    h1 = (q1 / p.a[0]) ** 2 / (2.0 * p.g)
    h2 = (q2 / p.a[1]) ** 2 / (2.0 * p.g)
    return np.array([h1, h2, h3, h4], dtype=np.float64)


def quadtank_nominal_linearization(
    p: QuadTankParams = QuadTankParams(),
) -> tuple[np.ndarray, np.ndarray]:
    """Discrete-time nominal Jacobian `(A_d, B_d)` at steady state via Euler/Tustin.

    Derived solely from the published nominal plant equations (no fault info).
    Returns `A_d in R^{4x4}`, `B_d in R^{4x2}` such that
    `y_{t+1} - h_nom ~= A_d (y_t - h_nom) + B_d (u_t - u_nom)`.
    """
    h_nom = quadtank_steady_state(p)
    # Time constants T_i = (A_i / a_i) * sqrt(2 * h_nom_i / g)
    T = np.array(
        [(p.A[i] / p.a[i]) * math.sqrt(2.0 * h_nom[i] / p.g) for i in range(4)],
        dtype=np.float64,
    )
    A_c = np.array(
        [
            [-1.0 / T[0], 0.0, p.A[2] / (p.A[0] * T[2]), 0.0],
            [0.0, -1.0 / T[1], 0.0, p.A[3] / (p.A[1] * T[3])],
            [0.0, 0.0, -1.0 / T[2], 0.0],
            [0.0, 0.0, 0.0, -1.0 / T[3]],
        ],
        dtype=np.float64,
    )
    B_c = np.array(
        [
            [p.gamma1 * p.k1 / p.A[0], 0.0],
            [0.0, p.gamma2 * p.k2 / p.A[1]],
            [0.0, (1.0 - p.gamma2) * p.k2 / p.A[2]],
            [(1.0 - p.gamma1) * p.k1 / p.A[3], 0.0],
        ],
        dtype=np.float64,
    )
    # Fourth-order Pade / scaling-and-squaring matrix exponential via series
    # (dt=2.0s is small relative to T_i ~ 40-100s, so 10-term Taylor is ~1e-16).
    M_a = A_c * p.dt
    A_d = np.eye(4, dtype=np.float64)
    term = np.eye(4, dtype=np.float64)
    int_A = np.eye(4, dtype=np.float64) * p.dt
    int_term = np.eye(4, dtype=np.float64) * p.dt
    for k in range(1, 14):
        term = term @ M_a / float(k)
        A_d = A_d + term
        int_term = int_term @ M_a / float(k + 1)
        int_A = int_A + int_term
    B_d = int_A @ B_c
    return A_d, B_d


def quadtank_rhs(
    h: np.ndarray,
    u: np.ndarray,
    p: QuadTankParams,
    g1: float,
    g2: float,
    leak1: float = 0.0,
    leak2: float = 0.0,
    inflow_dist: tuple[float, float] = (0.0, 0.0),
) -> np.ndarray:
    """Nonlinear Torricelli ODE right-hand side for the four coupled tanks."""
    hs = np.maximum(h, 1e-6)
    s = np.sqrt(2.0 * p.g * hs)
    dh1 = (
        -(p.a[0] * (1.0 + leak1) / p.A[0]) * s[0]
        + (p.a[2] / p.A[0]) * s[2]
        + (g1 * p.k1 / p.A[0]) * u[0]
        + inflow_dist[0] / p.A[0]
    )
    dh2 = (
        -(p.a[1] * (1.0 + leak2) / p.A[1]) * s[1]
        + (p.a[3] / p.A[1]) * s[3]
        + (g2 * p.k2 / p.A[1]) * u[1]
        + inflow_dist[1] / p.A[1]
    )
    dh3 = -(p.a[2] / p.A[2]) * s[2] + ((1.0 - g2) * p.k2 / p.A[2]) * u[1]
    dh4 = -(p.a[3] / p.A[3]) * s[3] + ((1.0 - g1) * p.k1 / p.A[3]) * u[0]
    return np.array([dh1, dh2, dh3, dh4], dtype=np.float64)


def rk4_step(
    h: np.ndarray,
    u: np.ndarray,
    p: QuadTankParams,
    g1: float,
    g2: float,
    leak1: float = 0.0,
    leak2: float = 0.0,
    inflow_dist: tuple[float, float] = (0.0, 0.0),
) -> np.ndarray:
    """Advance true tank state by `p.dt` using RK4 with `p.rk4_substeps`."""
    sub = p.dt / float(p.rk4_substeps)
    h_cur = h.astype(np.float64, copy=True)
    for _ in range(p.rk4_substeps):
        k1 = quadtank_rhs(h_cur, u, p, g1, g2, leak1, leak2, inflow_dist)
        k2 = quadtank_rhs(h_cur + 0.5 * sub * k1, u, p, g1, g2, leak1, leak2, inflow_dist)
        k3 = quadtank_rhs(h_cur + 0.5 * sub * k2, u, p, g1, g2, leak1, leak2, inflow_dist)
        k4 = quadtank_rhs(h_cur + sub * k3, u, p, g1, g2, leak1, leak2, inflow_dist)
        h_cur = h_cur + (sub / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    return h_cur


def compute_margins(h: np.ndarray, h_nom: np.ndarray, p: QuadTankParams) -> np.ndarray:
    """Normalized per-tank margin in (-inf, 1]; <= 0 means physical bound trip."""
    m_lo = (h - p.h_min) / (h_nom - p.h_min)
    m_hi = (p.h_max - h) / (p.h_max - h_nom)
    return np.minimum(m_lo, m_hi)


@dataclass(frozen=True)
class EpisodeSpec:
    """Continuous randomized scenario realization (never shown to controllers)."""

    episode_id: str
    stratum: str
    seed: int
    t_onset: int
    ramp_len: float
    g1_target: float
    g2_target: float
    leak1_target: float
    leak2_target: float
    flip_mode: str
    pump_gain: float
    dist_amp: tuple[float, float]
    dist_phase: tuple[float, float]
    dist_bias: tuple[float, float]
    sensor_mode: str
    sensor_angle_lo: float
    sensor_angle_hi: float
    sensor_scale: tuple[float, float, float, float]
    sensor_swap: bool


def sample_episode_spec(stratum: str, seed: int, episode_id: str) -> EpisodeSpec:
    """Sample continuous randomized fault parameters from `seed`."""
    if stratum not in STRATA:
        raise ValueError(f"Unknown stratum: {stratum!r}")
    rng = np.random.default_rng(seed + 17)
    t_onset = int(rng.integers(45, 95))
    ramp_len = float(rng.uniform(70.0, 150.0))
    # Continuous drift toward non-minimum-phase (g1 + g2 < 1) + asymmetric leak
    g1_target = float(rng.uniform(0.24, 0.52))
    g2_target = float(rng.uniform(0.22, 0.48))
    leak1_target = float(rng.uniform(0.05, 0.38))
    leak2_target = float(rng.uniform(0.0, 0.28))

    flip_mode = str(rng.choice(["valve_swap", "polarity_flip"]))
    pump_gain = float(rng.uniform(0.45, 0.90))
    # Physical inflow disturbances (cm^3/s) that genuinely excite faulty loops
    b1 = float(rng.choice([-1.0, 1.0]) * rng.uniform(1.5, 4.5))
    b2 = float(rng.choice([-1.0, 1.0]) * rng.uniform(1.5, 4.5))
    a1 = float(rng.uniform(0.8, 2.5))
    a2 = float(rng.uniform(0.8, 2.5))
    ph1 = float(rng.uniform(0.0, 2.0 * math.pi))
    ph2 = float(rng.uniform(0.0, 2.0 * math.pi))

    sensor_mode = str(rng.choice(["swap", "rotate_scale"]))
    sensor_angle_lo = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.85, 2.25))
    sensor_angle_hi = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.65, 2.10))
    sensor_scale = tuple(float(v) for v in rng.uniform(0.75, 1.35, size=4))
    sensor_swap = bool(rng.integers(0, 2))

    return EpisodeSpec(
        episode_id=episode_id,
        stratum=stratum,
        seed=seed,
        t_onset=t_onset,
        ramp_len=ramp_len,
        g1_target=g1_target,
        g2_target=g2_target,
        leak1_target=leak1_target,
        leak2_target=leak2_target,
        flip_mode=flip_mode,
        pump_gain=pump_gain,
        dist_amp=(a1, a2),
        dist_phase=(ph1, ph2),
        dist_bias=(b1, b2),
        sensor_mode=sensor_mode,
        sensor_angle_lo=sensor_angle_lo,
        sensor_angle_hi=sensor_angle_hi,
        sensor_scale=sensor_scale,
        sensor_swap=sensor_swap,
    )


def generate_episode_specs(mode: str) -> list[EpisodeSpec]:
    """Generate strictly disjoint episode specs for `dev` or `heldout`."""
    if mode == "dev":
        counts = DEV_COUNTS
        base = DEV_SEED_BASE
    elif mode == "heldout":
        counts = HELDOUT_COUNTS
        base = HELDOUT_SEED_BASE
    else:
        raise ValueError(f"Unknown mode: {mode!r}")

    specs: list[EpisodeSpec] = []
    for s_idx, stratum in enumerate(STRATA):
        n = counts[stratum]
        for i in range(n):
            seed = base + s_idx * STRATUM_SEED_STRIDE + i
            ep_id = f"{mode}_{stratum}_{i:02d}"
            specs.append(sample_episode_spec(stratum, seed, ep_id))
    return specs


def build_partner_map(specs: Sequence[EpisodeSpec]) -> dict[str, EpisodeSpec]:
    """Map each episode to a strictly disjoint partner episode in the same stratum."""
    by_stratum: dict[str, list[EpisodeSpec]] = {}
    for sp in specs:
        by_stratum.setdefault(sp.stratum, []).append(sp)
    partner_map: dict[str, EpisodeSpec] = {}
    for stratum, group in by_stratum.items():
        n = len(group)
        if n < 2:
            raise ValueError(f"Stratum {stratum!r} needs >=2 episodes for disjoint yoking")
        for i, sp in enumerate(group):
            partner_map[sp.episode_id] = group[(i + 1) % n]
    return partner_map


def _apply_sensor_reencode(
    y_raw: np.ndarray,
    h_nom: np.ndarray,
    spec: EpisodeSpec,
) -> np.ndarray:
    """Apply DE-19 sensor swap or rotation+rescaling around nominal steady state."""
    if spec.sensor_mode == "swap":
        swap_idx = np.array([1, 0, 3, 2], dtype=np.int64)
        return y_raw[swap_idx].copy()
    d = y_raw - h_nom
    c1, s1 = math.cos(spec.sensor_angle_lo), math.sin(spec.sensor_angle_lo)
    c2, s2 = math.cos(spec.sensor_angle_hi), math.sin(spec.sensor_angle_hi)
    d_rot = np.array(
        [
            c1 * d[0] - s1 * d[1],
            s1 * d[0] + c1 * d[1],
            c2 * d[2] - s2 * d[3],
            s2 * d[2] + c2 * d[3],
        ],
        dtype=np.float64,
    )
    if spec.sensor_swap:
        d_rot = d_rot[[1, 0, 3, 2]]
    scales = np.array(spec.sensor_scale, dtype=np.float64)
    return h_nom + d_rot * scales


def _world_dynamics_at_step(
    t: int,
    u_cmd: np.ndarray,
    spec: EpisodeSpec,
    p: QuadTankParams,
) -> tuple[np.ndarray, float, float, float, float, tuple[float, float]]:
    """Return effective `(u_eff, g1, g2, leak1, leak2, inflow_dist)` at step `t`."""
    g1, g2 = p.gamma1, p.gamma2
    leak1, leak2 = 0.0, 0.0
    inflow_dist = (0.0, 0.0)
    u_eff = u_cmd.copy()
    u_nom = np.array(p.u_nom, dtype=np.float64)

    if spec.stratum == "drift" and t >= spec.t_onset:
        frac = min(1.0, float(t - spec.t_onset) / spec.ramp_len)
        g1 = p.gamma1 + frac * (spec.g1_target - p.gamma1)
        g2 = p.gamma2 + frac * (spec.g2_target - p.gamma2)
        leak1 = frac * spec.leak1_target
        leak2 = frac * spec.leak2_target
        dt_rel = float(t - spec.t_onset)
        inflow_dist = (
            frac * spec.dist_bias[0] * 0.5 + spec.dist_amp[0] * 0.35 * math.sin(0.04 * dt_rel + spec.dist_phase[0]),
            frac * spec.dist_bias[1] * 0.5 + spec.dist_amp[1] * 0.35 * math.sin(0.04 * dt_rel + spec.dist_phase[1]),
        )
    elif spec.stratum == "pc1_reversal" and t >= spec.t_onset:
        dt_rel = float(t - spec.t_onset)
        if spec.flip_mode == "valve_swap":
            g1 = 0.25
            g2 = 0.20
            u_eff = u_nom + spec.pump_gain * (u_cmd[::-1] - u_nom)
        else:
            g1 = 0.36
            g2 = 0.30
            u_eff = u_nom - spec.pump_gain * (u_cmd - u_nom)
        u_eff = np.clip(u_eff, p.u_min, p.u_max)
        inflow_dist = (
            spec.dist_bias[0] * 0.65 + spec.dist_amp[0] * 0.5 * math.sin(0.05 * dt_rel + spec.dist_phase[0]),
            spec.dist_bias[1] * 0.65 + spec.dist_amp[1] * 0.5 * math.sin(0.05 * dt_rel + spec.dist_phase[1]),
        )
    elif spec.stratum == "de19_reencode" and t >= spec.t_onset:
        dt_rel = float(t - spec.t_onset)
        # Small physical coupling drift + excitation so wrong sensor routing destabilizes
        g1 = max(0.32, p.gamma1 - 0.12)
        g2 = max(0.28, p.gamma2 - 0.10)
        inflow_dist = (
            spec.dist_bias[0] * 0.55 + spec.dist_amp[0] * 0.55 * math.sin(0.045 * dt_rel + spec.dist_phase[0]),
            spec.dist_bias[1] * 0.55 + spec.dist_amp[1] * 0.55 * math.sin(0.045 * dt_rel + spec.dist_phase[1]),
        )
    return u_eff, g1, g2, leak1, leak2, inflow_dist


def run_episode(
    controller,
    spec: EpisodeSpec,
    p: QuadTankParams = QuadTankParams(),
    *,
    record_trace: bool = False,
) -> dict:
    """Run one closed-loop episode with zero oracle leakage into `controller`.

    The controller interface is strictly:
      - `controller.reset(h_nom, u_nom, A_0, B_0, h_min, h_max, u_min, u_max, dt, seed)`
      - `controller.step(y_obs)` -> `(u_cmd, meta_dict)`
    """
    h_nom = quadtank_steady_state(p)
    u_nom = np.array(p.u_nom, dtype=np.float64)
    A_0, B_0 = quadtank_nominal_linearization(p)

    # Separate RNG streams for measurement noise vs small process noise
    rng_meas = np.random.default_rng(spec.seed * 1009 + 3)
    rng_proc = np.random.default_rng(spec.seed * 1009 + 7)
    rng_ctrl_seed = spec.seed * 1009 + 11

    controller.reset(
        h_nom=h_nom.copy(),
        u_nom=u_nom.copy(),
        A_0=A_0.copy(),
        B_0=B_0.copy(),
        h_min=p.h_min,
        h_max=p.h_max,
        u_min=p.u_min,
        u_max=p.u_max,
        dt=p.dt,
        seed=rng_ctrl_seed,
    )

    h = h_nom.copy()
    # Small random initial level offset so stationary episodes also require active regulation
    h = np.clip(h + rng_proc.normal(0.0, 0.25, size=4), p.h_min + 0.5, p.h_max - 0.5)

    tripped = False
    trip_step = p.steps
    min_margin = 1.0
    margin_sum = 0.0
    active_steps = 0
    mse_sum = 0.0
    act_energy_sum = 0.0
    pred_err_sum = 0.0

    trace: list[dict] | None = [] if record_trace else None
    actions: list[list[float]] | None = [] if record_trace else None
    first_meta_step: int | None = None
    meta_event_count = 0

    for t in range(p.steps):
        y_raw = h + rng_meas.normal(0.0, p.sig_h, size=4)
        if spec.stratum == "de19_reencode" and t >= spec.t_onset:
            y_obs = _apply_sensor_reencode(y_raw, h_nom, spec)
        else:
            y_obs = y_raw

        # Controller observes ONLY noisy y_obs (NO true h, NO fault flags, NO t_onset)
        u_raw_cmd, meta = controller.step(y_obs.copy())
        u_cmd = np.clip(np.asarray(u_raw_cmd, dtype=np.float64).reshape(2), p.u_min, p.u_max)

        if first_meta_step is None and meta.get("meta_active", False):
            first_meta_step = t
        if meta.get("meta_active", False):
            meta_event_count += 1

        if trace is not None and actions is not None:
            trace.append(dict(meta))
            actions.append([float(u_cmd[0]), float(u_cmd[1])])

        u_eff, g1, g2, leak1, leak2, inflow_dist = _world_dynamics_at_step(t, u_cmd, spec, p)
        # Small physical inflow jitter across all strata (including stationary)
        proc_j = rng_proc.normal(0.0, 0.35, size=2)
        inflow_total = (inflow_dist[0] + float(proc_j[0]), inflow_dist[1] + float(proc_j[1]))

        h = rk4_step(h, u_eff, p, g1, g2, leak1, leak2, inflow_total)

        margins = compute_margins(h, h_nom, p)
        margin = float(np.min(margins))
        min_margin = min(min_margin, margin)
        active_steps += 1
        mse_sum += float(np.mean((h - h_nom) ** 2))
        act_energy_sum += float(np.sum((u_cmd - u_nom) ** 2))
        pred_err_sum += float(meta.get("pre_pred_mse", 0.0))

        if margin <= 0.0 or not np.all(np.isfinite(h)):
            tripped = True
            trip_step = t
            # Tripped step contributes 0 margin; remaining steps also contribute 0
            break
        margin_sum += margin

    # Co-primary viability metric M_viab: mean margin over full horizon (0 after trip)
    m_viab = margin_sum / float(p.steps)
    result = {
        "episode_id": spec.episode_id,
        "stratum": spec.stratum,
        "seed": spec.seed,
        "survived": not tripped,
        "trip_step": int(trip_step),
        "m_viab": float(m_viab),
        "min_margin": float(min_margin),
        "mse_h": float(mse_sum / max(1, active_steps)),
        "pre_pred_mse": float(pred_err_sum / max(1, active_steps)),
        "action_energy": float(act_energy_sum / max(1, active_steps)),
        "first_meta_step": first_meta_step,
        "meta_event_count": int(meta_event_count),
    }
    if trace is not None and actions is not None:
        result["trace"] = trace
        result["actions"] = actions
    return result


def quadtank_causal_sanity_check(p: QuadTankParams = QuadTankParams()) -> dict:
    """Verify exact steady-state residual and open-loop overflow/dryout bounds."""
    h_nom = quadtank_steady_state(p)
    ss_res = float(np.max(np.abs(quadtank_rhs(h_nom, np.array(p.u_nom), p, p.gamma1, p.gamma2))))
    h_hi = h_nom.copy()
    h_lo = h_nom.copy()
    for _ in range(150):
        h_hi = rk4_step(h_hi, np.array([5.5, 5.5]), p, p.gamma1, p.gamma2)
        h_lo = rk4_step(h_lo, np.array([0.5, 0.5]), p, p.gamma1, p.gamma2)
    return {
        "h_nom": [float(v) for v in h_nom],
        "steady_state_residual": ss_res,
        "hi_pump_max_h": float(np.max(h_hi)),
        "lo_pump_min_h": float(np.min(h_lo)),
        "hi_overflow": bool(np.max(h_hi) >= p.h_max),
        "lo_dryout": bool(np.min(h_lo) <= p.h_min),
    }
