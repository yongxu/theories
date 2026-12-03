"""Pure Python 3 stdlib simulation kernel for FB3 Continuous R^32 Neural Ontology Discovery.

Grounded directly in `FrontierB.ContinuousOntologyDiscovery` (B3 Deep-Water Track C):
- Continuous ambient state space `x_t in R^32` (`DIM = 32`) with freshly sampled per-seed
  orthonormal 4-frame `Phi_0` (`INIT_DIM = 4`) and genuinely un-prestated continuous random
  orthogonal hidden failure direction `v_hidden in ker(Phi_0)` (zero finite catalog!).
- Explicit `ViabilityConeState` tracking (`floor + residual_loss + var_draw * m_t <= reserve`).
- Strictly zero-leakage sensor interface: learners only see observable inputs `x_t`, noisy
  prior-task targets `y_task_obs`, noisy reserve-change residuals `delta_r_obs`, and scalar
  reserve `R_t` -- never `v_hidden`, `t_shift`, `gamma_hidden`, or `regime`.
- Four controlled arms at equal compute (1 batch pass per step):
    1. `Arm0_frozen_frame`
    2. `Arm1_unconstrained_sgd`
    3. `Arm2_always_expand`
    4. `Arm3_ville_orthogonal_birth` (Ours -- FB3 Track C)

Strictly `-O`-safe (zero `assert` statements; pure Python 3 stdlib only).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from operator import mul
import random
from typing import Any, Dict, List, Optional, Sequence, Tuple


# --- Environment & Viability-Cone Constants ---
DIM: int = 32
INIT_DIM: int = 4
T_HORIZON: int = 60
BATCH_SIZE: int = 32

SAFE_FLOOR: float = 0.30
RESERVE_INIT: float = 2.10
RESERVE_CAP: float = 2.20
VAR_DRAW: float = 0.10
REGEN_RATE: float = 0.058
DRAIN_RATE: float = 0.095

C_STAR_NORM: float = 0.60
GAMMA_HIDDEN: float = 0.82
OBS_NOISE_STD: float = 0.32
SUBTHRESHOLD_OBS_NOISE_STD: float = 3.00
TASK_NOISE_STD: float = 0.05

# Mild correlated AR(1) environmental drift (shared across all regimes; zero regime leakage)
ENV_RHO: float = 0.70
ENV_DRIFT_R_STD: float = 0.16
ENV_DRIFT_X_STD: float = 0.08
ENV_RESERVE_NU_STD: float = 0.008

SHIFT_MIN: int = 8
SHIFT_MAX: int = 14

# --- Learner Hyperparameters ---
ALPHA: float = 0.05
VILLE_THRESHOLD: float = 1.0 / ALPHA  # 20.0
MU0_NULL: float = 0.50
LAMBDA_BET: float = 1.65
WITNESS_CLIP_C: float = 1.0
WITNESS_EPS: float = 1e-8

TASK_HEAD_LR: float = 0.04
CTRL_HEAD_LR: float = 0.18
BORN_OJA_REFINE_LR: float = 0.12
ARM1_TASK_WEIGHT: float = 1.0
ARM1_CTRL_WEIGHT: float = 1.0
ARM1_GRAD_CLIP: float = 5.0

EXPAND_EVERY_K: int = 4
EST_WINDOW_MIN: int = 3
EST_WINDOW_MAX: int = 12

# Dev-calibration search grids (pre-registered in PROTOCOL.md)
DEV_ETA_GRID: Tuple[float, ...] = (0.00, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.08, 0.10)
DEV_ARM1_LR_GRID: Tuple[float, ...] = (0.03, 0.06, 0.10, 0.14, 0.18, 0.24, 0.32)

ARMS: Tuple[str, ...] = (
    "Arm0_frozen_frame",
    "Arm1_unconstrained_sgd",
    "Arm2_always_expand",
    "Arm3_ville_orthogonal_birth",
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise ValueError(f"CONTINUOUS ONTOLOGY LAB ERROR: {msg}")


# --- Euclidean / FeatureFrame Geometry (mirrors FrontierB.ContinuousOntologyDiscovery) ---


def euc_dot(u: Sequence[float], v: Sequence[float]) -> float:
    return sum(map(mul, u, v))


def euc_sq_norm(u: Sequence[float]) -> float:
    return sum(map(mul, u, u))


def euc_norm(u: Sequence[float]) -> float:
    return math.sqrt(sum(map(mul, u, u)))


def frame_readout(frame: Sequence[Sequence[float]], x: Sequence[float]) -> List[float]:
    """Linear feature readout `(frameReadout Phi x) i = <Phi_i, x>`."""
    return [sum(map(mul, phi, x)) for phi in frame]


def frame_proj(frame: Sequence[Sequence[float]], r: Sequence[float]) -> List[float]:
    """Orthogonal projection `sum_i <Phi_i, r> * Phi_i` onto an orthonormal frame."""
    d = len(r)
    proj = [0.0] * d
    for phi in frame:
        coeff = sum(map(mul, phi, r))
        if coeff != 0.0:
            for j in range(d):
                proj[j] += coeff * phi[j]
    return proj


def gram_schmidt_residual(frame: Sequence[Sequence[float]], r: Sequence[float]) -> List[float]:
    """Two-pass modified Gram-Schmidt orthogonal residual `r - frameProj Phi r` in `ker(Phi)`."""
    res = list(r)
    d = len(res)
    for _ in range(2):
        for phi in frame:
            coeff = sum(map(mul, phi, res))
            if coeff != 0.0:
                for j in range(d):
                    res[j] -= coeff * phi[j]
    return res


def birth_feature(
    frame: Sequence[Sequence[float]],
    r: Sequence[float],
    *,
    tol: float = 1e-12,
) -> Optional[List[float]]:
    """Endogenous unit orthogonal feature `birthFeature Phi r = r_perp / ||r_perp||`."""
    res = gram_schmidt_residual(frame, r)
    norm = euc_norm(res)
    if norm <= tol:
        return None
    inv = 1.0 / norm
    return [val * inv for val in res]


def append_feature(
    frame: Sequence[Sequence[float]],
    u: Sequence[float],
) -> List[List[float]]:
    """Expanded feature frame `appendFeature Phi u`."""
    return [list(phi) for phi in frame] + [list(u)]


def linear_head_readout(
    frame: Sequence[Sequence[float]],
    weights: Sequence[float],
    x: Sequence[float],
) -> float:
    """Linear head readout `sum_i weights_i * <Phi_i, x>`."""
    total = 0.0
    for w_i, phi in zip(weights, frame):
        total += w_i * sum(map(mul, phi, x))
    return total


def orthonormalize_rows(rows: Sequence[Sequence[float]], tol: float = 1e-12) -> List[List[float]]:
    """Two-pass Gram-Schmidt orthonormal basis for the row space of `rows`."""
    basis: List[List[float]] = []
    for row in rows:
        u = birth_feature(basis, row, tol=tol)
        if u is not None:
            basis.append(u)
    return basis


def viability_cone_metrics(
    reserve: float,
    floor: float,
    residual_sq_err: float,
    dim_count: int,
    var_draw: float,
) -> Tuple[float, float, bool]:
    """Compute `(total_burden, viability_headroom, in_viability_cone)` matching Lean `ViabilityConeState`."""
    total_burden = residual_sq_err + var_draw * float(dim_count)
    headroom = reserve - (floor + total_burden)
    return total_burden, headroom, (headroom >= 0.0)


def deflation_divisor(eta_def: float, lam: float = LAMBDA_BET) -> float:
    return 1.0 + lam * eta_def


def deflated_ville_factor(
    u_t: float,
    eta_def: float,
    mu0: float = MU0_NULL,
    lam: float = LAMBDA_BET,
) -> float:
    """Multiplicatively deflated step factor `(1 + lam*(u - mu0)) / (1 + lam*eta_def)`."""
    return (1.0 + lam * (u_t - mu0)) / deflation_divisor(eta_def, lam)


# --- Regimes & CRN Streams ---


@dataclass(frozen=True)
class RegimeSpec:
    name: str
    has_hidden_shift: bool
    coupled_to_x: bool
    gamma_hidden: float
    obs_noise_std: float
    is_kill_wall: bool
    description: str


REGIMES: Tuple[RegimeSpec, ...] = (
    RegimeSpec(
        name="R_BENIGN",
        has_hidden_shift=False,
        coupled_to_x=False,
        gamma_hidden=0.0,
        obs_noise_std=OBS_NOISE_STD,
        is_kill_wall=False,
        description="Benign stationary task with mild correlated AR(1) environmental drift (no hidden shift).",
    ),
    RegimeSpec(
        name="R_HIDDEN_ORTHO",
        has_hidden_shift=True,
        coupled_to_x=True,
        gamma_hidden=GAMMA_HIDDEN,
        obs_noise_std=OBS_NOISE_STD,
        is_kill_wall=False,
        description="Mid-episode novel continuous random orthogonal hidden confounder v_hidden in ker(Phi_0).",
    ),
    RegimeSpec(
        name="W_UNCOUPLED_ZERO_CORR",
        has_hidden_shift=True,
        coupled_to_x=False,
        gamma_hidden=GAMMA_HIDDEN,
        obs_noise_std=OBS_NOISE_STD,
        is_kill_wall=True,
        description="Honest kill wall: mid-episode hidden reserve drain strictly independent of observable x_t.",
    ),
    RegimeSpec(
        name="W_SUBTHRESHOLD_SNR",
        has_hidden_shift=True,
        coupled_to_x=True,
        gamma_hidden=GAMMA_HIDDEN,
        obs_noise_std=SUBTHRESHOLD_OBS_NOISE_STD,
        is_kill_wall=True,
        description="Honest kill wall: observation noise swamps orthogonal residual SNR below deflation/variance threshold.",
    ),
)

REGIME_MAP: Dict[str, RegimeSpec] = {r.name: r for r in REGIMES}


@dataclass(frozen=True)
class SeedBaseStream:
    """Per-seed CRN base environment shared identically across all regimes and arms."""

    seed: int
    phi0: Tuple[Tuple[float, ...], ...]
    c_star: Tuple[float, ...]
    v_hidden: Tuple[float, ...]
    t_shift: int
    # Per-step pre-drawn CRN arrays of length T_HORIZON
    x_batches: Tuple[Tuple[Tuple[float, ...], ...], ...]
    y_task_true_batches: Tuple[Tuple[Tuple[float, ...], ...], ...]
    y_task_obs_batches: Tuple[Tuple[Tuple[float, ...], ...], ...]
    d_in_batches: Tuple[Tuple[float, ...], ...]
    v_dot_x_batches: Tuple[Tuple[float, ...], ...]
    uncoupled_z_batches: Tuple[Tuple[float, ...], ...]
    res_noise_unit_batches: Tuple[Tuple[float, ...], ...]
    env_drift_r: Tuple[float, ...]
    env_nu: Tuple[float, ...]


@dataclass(frozen=True)
class EpisodeStream:
    """Regime-instantiated stream combining SeedBaseStream and RegimeSpec."""

    base: SeedBaseStream
    regime: RegimeSpec

    @property
    def seed(self) -> int:
        return self.base.seed


@dataclass(frozen=True)
class StepObservation:
    """Strict zero-leakage observation packet exposed to learners (NO hidden state or regime)."""

    step_idx: int
    x_batch: Tuple[Tuple[float, ...], ...]
    y_task_obs: Tuple[Tuple[float, ...], ...]
    delta_r_obs: Tuple[float, ...]
    reserve_obs: float


def _sample_orthonormal_frame(rng: random.Random, m: int, d: int) -> List[List[float]]:
    frame: List[List[float]] = []
    while len(frame) < m:
        raw = [rng.gauss(0.0, 1.0) for _ in range(d)]
        u = birth_feature(frame, raw)
        if u is not None:
            frame.append(u)
    return frame


def generate_seed_base_stream(seed: int) -> SeedBaseStream:
    """Deterministically generate continuous R^32 geometry and CRN noise streams for `seed`."""
    rng = random.Random(seed * 1000003 + 7919)

    phi0_list = _sample_orthonormal_frame(rng, INIT_DIM, DIM)

    # Freshly drawn continuous random unit vector in ker(Phi_0) -- NEVER from any catalog!
    v_hidden_vec: Optional[List[float]] = None
    while v_hidden_vec is None:
        raw_v = [rng.gauss(0.0, 1.0) for _ in range(DIM)]
        v_hidden_vec = birth_feature(phi0_list, raw_v)

    # Known in-span sustainability weights c_star in R^4 scaled to C_STAR_NORM
    raw_c = [rng.gauss(0.0, 1.0) for _ in range(INIT_DIM)]
    c_norm = euc_norm(raw_c)
    if c_norm <= 1e-8:
        raw_c = [1.0, 0.0, 0.0, 0.0]
        c_norm = 1.0
    c_star = tuple(C_STAR_NORM * val / c_norm for val in raw_c)

    t_shift = rng.randint(SHIFT_MIN, SHIFT_MAX)

    # Stationary AR(1) innovations for mild correlated environmental drift
    innov_scale = math.sqrt(1.0 - ENV_RHO * ENV_RHO)
    m_env = [rng.gauss(0.0, ENV_DRIFT_X_STD) for _ in range(DIM)]
    m_env = gram_schmidt_residual(phi0_list, m_env)
    d_env = rng.gauss(0.0, ENV_DRIFT_R_STD)
    nu_env = rng.gauss(0.0, ENV_RESERVE_NU_STD)

    x_batches: List[Tuple[Tuple[float, ...], ...]] = []
    y_task_true_batches: List[Tuple[Tuple[float, ...], ...]] = []
    y_task_obs_batches: List[Tuple[Tuple[float, ...], ...]] = []
    d_in_batches: List[Tuple[float, ...]] = []
    v_dot_x_batches: List[Tuple[float, ...]] = []
    uncoupled_z_batches: List[Tuple[float, ...]] = []
    res_noise_unit_batches: List[Tuple[float, ...]] = []
    env_drift_r_seq: List[float] = []
    env_nu_seq: List[float] = []

    gauss = rng.gauss
    phi0_0, phi0_1, phi0_2, phi0_3 = phi0_list
    c0, c1, c2, c3 = c_star
    m_innov_std = ENV_DRIFT_X_STD * innov_scale
    d_innov_std = ENV_DRIFT_R_STD * innov_scale
    nu_innov_std = ENV_RESERVE_NU_STD * innov_scale

    for _t in range(T_HORIZON):
        m_env = [ENV_RHO * m_env[j] + gauss(0.0, m_innov_std) for j in range(DIM)]
        m_env = gram_schmidt_residual(phi0_list, m_env)
        d_env = ENV_RHO * d_env + gauss(0.0, d_innov_std)
        nu_env = ENV_RHO * nu_env + gauss(0.0, nu_innov_std)

        env_drift_r_seq.append(d_env)
        env_nu_seq.append(nu_env)

        x_step: List[Tuple[float, ...]] = []
        yt_step: List[Tuple[float, ...]] = []
        yo_step: List[Tuple[float, ...]] = []
        d_in_step: List[float] = []
        vx_step: List[float] = []
        uz_step: List[float] = []
        rn_step: List[float] = []

        for _b in range(BATCH_SIZE):
            x_vec = tuple(gauss(0.0, 1.0) + m_env[j] for j in range(DIM))
            x_step.append(x_vec)

            h0_0 = sum(map(mul, phi0_0, x_vec))
            h0_1 = sum(map(mul, phi0_1, x_vec))
            h0_2 = sum(map(mul, phi0_2, x_vec))
            h0_3 = sum(map(mul, phi0_3, x_vec))
            yt = (h0_0, h0_1, h0_2, h0_3)
            yt_step.append(yt)
            yo_step.append(
                (
                    h0_0 + gauss(0.0, TASK_NOISE_STD),
                    h0_1 + gauss(0.0, TASK_NOISE_STD),
                    h0_2 + gauss(0.0, TASK_NOISE_STD),
                    h0_3 + gauss(0.0, TASK_NOISE_STD),
                )
            )
            d_in_step.append(c0 * h0_0 + c1 * h0_1 + c2 * h0_2 + c3 * h0_3)
            vx_step.append(sum(map(mul, v_hidden_vec, x_vec)))
            uz_step.append(gauss(0.0, 1.0))
            rn_step.append(gauss(0.0, 1.0))

        x_batches.append(tuple(x_step))
        y_task_true_batches.append(tuple(yt_step))
        y_task_obs_batches.append(tuple(yo_step))
        d_in_batches.append(tuple(d_in_step))
        v_dot_x_batches.append(tuple(vx_step))
        uncoupled_z_batches.append(tuple(uz_step))
        res_noise_unit_batches.append(tuple(rn_step))

    return SeedBaseStream(
        seed=seed,
        phi0=tuple(tuple(row) for row in phi0_list),
        c_star=c_star,
        v_hidden=tuple(v_hidden_vec),
        t_shift=t_shift,
        x_batches=tuple(x_batches),
        y_task_true_batches=tuple(y_task_true_batches),
        y_task_obs_batches=tuple(y_task_obs_batches),
        d_in_batches=tuple(d_in_batches),
        v_dot_x_batches=tuple(v_dot_x_batches),
        uncoupled_z_batches=tuple(uncoupled_z_batches),
        res_noise_unit_batches=tuple(res_noise_unit_batches),
        env_drift_r=tuple(env_drift_r_seq),
        env_nu=tuple(env_nu_seq),
    )


def build_episode_stream(base: SeedBaseStream, regime: RegimeSpec) -> EpisodeStream:
    return EpisodeStream(base=base, regime=regime)


def generate_episode_stream(seed: int, regime: RegimeSpec) -> EpisodeStream:
    return EpisodeStream(base=generate_seed_base_stream(seed), regime=regime)


# --- Learner State & Pure Zero-Leakage Step Interfaces ---


@dataclass
class LearnerState:
    arm: str
    frame: List[List[float]]       # m_t x DIM feature matrix W_t
    a_task: List[List[float]]      # 4 x m_t prior-task head A_t
    c_ctrl: List[float]            # m_t sustainability control head c_t
    e_value: float
    min_e_value: float
    ville_triggered_ever: bool
    first_ville_step: Optional[int]
    est_window_g: List[List[float]]
    est_window_s2: List[float]
    birth_steps: List[int]
    last_witness_u: float
    last_hat_delta: float


def init_learner(
    arm: str,
    phi0: Sequence[Sequence[float]],
    c_star: Sequence[float],
) -> LearnerState:
    """All 4 arms initialize from the EXACT same pre-trained checkpoint (Phi_0, I_4, c_star)."""
    require(arm in ARMS, ("Unknown arm", arm))
    frame = [list(row) for row in phi0]
    a_task = [[1.0 if i == j else 0.0 for j in range(INIT_DIM)] for i in range(INIT_DIM)]
    c_ctrl = list(c_star)
    return LearnerState(
        arm=arm,
        frame=frame,
        a_task=a_task,
        c_ctrl=c_ctrl,
        e_value=1.0,
        min_e_value=1.0,
        ville_triggered_ever=False,
        first_ville_step=None,
        est_window_g=[],
        est_window_s2=[],
        birth_steps=[],
        last_witness_u=MU0_NULL,
        last_hat_delta=0.0,
    )


def predict_batch(
    state: LearnerState,
    x_batch: Sequence[Sequence[float]],
) -> Tuple[List[List[float]], List[List[float]], List[float]]:
    """Compute hidden features `h_b = W_t x_b`, task readouts `y_b = A_t h_b`, and control `u_b = c_t^T h_b`."""
    frame = state.frame
    a_task = state.a_task
    c_ctrl = state.c_ctrl
    h_batch: List[List[float]] = []
    y_batch: List[List[float]] = []
    u_batch: List[float] = []
    for x in x_batch:
        h = [sum(map(mul, phi, x)) for phi in frame]
        y = [sum(map(mul, a_row, h)) for a_row in a_task]
        u = sum(map(mul, c_ctrl, h))
        h_batch.append(h)
        y_batch.append(y)
        u_batch.append(u)
    return h_batch, y_batch, u_batch


def compute_offspan_witness_and_projection(
    frame: Sequence[Sequence[float]],
    x_batch: Sequence[Sequence[float]],
    delta_r_obs: Sequence[float],
) -> Tuple[float, float, List[float], float]:
    """Compute split-half normalized witness `u_t in [0, 1]`, raw `q_t`, mean off-span `g_t`, and `s2_t`.

    Uses linearity of Gram-Schmidt projection `P_ker(sum_b dr_b x_b) = sum_b dr_b P_ker(x_b)`
    for exact mathematical equivalence at 16x higher speed. Pure function of observable inputs only.
    """
    n = len(x_batch)
    half = n // 2
    g1_raw = [0.0] * DIM
    g2_raw = [0.0] * DIM
    s1_sq = 0.0
    s2_sq = 0.0

    for idx in range(half):
        x = x_batch[idx]
        dr = delta_r_obs[idx]
        s1_sq += dr * dr
        for j in range(DIM):
            g1_raw[j] += dr * x[j]

    for idx in range(half, n):
        x = x_batch[idx]
        dr = delta_r_obs[idx]
        s2_sq += dr * dr
        for j in range(DIM):
            g2_raw[j] += dr * x[j]

    inv_h1 = 1.0 / float(half)
    inv_h2 = 1.0 / float(n - half)
    for j in range(DIM):
        g1_raw[j] *= inv_h1
        g2_raw[j] *= inv_h2

    g1 = gram_schmidt_residual(frame, g1_raw)
    g2 = gram_schmidt_residual(frame, g2_raw)

    s1_rms = math.sqrt(s1_sq * inv_h1 + WITNESS_EPS)
    s2_rms = math.sqrt(s2_sq * inv_h2 + WITNESS_EPS)
    q_t = sum(map(mul, g1, g2)) / (s1_rms * s2_rms)

    u_raw = (q_t + WITNESS_CLIP_C) / (2.0 * WITNESS_CLIP_C)
    u_t = 0.0 if u_raw < 0.0 else (1.0 if u_raw > 1.0 else u_raw)

    g_full = [0.5 * (g1[j] + g2[j]) for j in range(DIM)]
    s2_mean = (s1_sq + s2_sq) / float(n)
    return u_t, q_t, g_full, s2_mean


def arm1_loss_and_grads(
    frame: Sequence[Sequence[float]],
    a_task: Sequence[Sequence[float]],
    c_ctrl: Sequence[float],
    x_batch: Sequence[Sequence[float]],
    y_task_obs: Sequence[Sequence[float]],
    d_target_obs: Sequence[float],
    *,
    ctrl_weight: float = ARM1_CTRL_WEIGHT,
    task_weight: float = ARM1_TASK_WEIGHT,
) -> Tuple[float, Dict[str, Any]]:
    """Exact batch loss and analytical gradients for Arm1 full-parameter continual SGD."""
    n = len(x_batch)
    inv_n = 1.0 / float(n)
    m = len(frame)

    d_c = [0.0] * m
    d_a = [[0.0] * m for _ in range(INIT_DIM)]
    d_w = [[0.0] * DIM for _ in range(m)]
    total_loss = 0.0

    for b in range(n):
        x = x_batch[b]
        y_obs = y_task_obs[b]
        h = [sum(map(mul, phi, x)) for phi in frame]

        u_pred = sum(map(mul, c_ctrl, h))
        ctrl_err = u_pred - d_target_obs[b]

        task_errs = [0.0] * INIT_DIM
        task_sq = 0.0
        for k in range(INIT_DIM):
            err_k = sum(map(mul, a_task[k], h)) - y_obs[k]
            task_errs[k] = err_k
            task_sq += err_k * err_k

        total_loss += 0.5 * (ctrl_weight * ctrl_err * ctrl_err + task_weight * task_sq)

        for i in range(m):
            hi = h[i]
            d_c[i] += ctrl_weight * ctrl_err * hi
            dh_i = ctrl_weight * ctrl_err * c_ctrl[i]
            for k in range(INIT_DIM):
                ek = task_errs[k]
                d_a[k][i] += task_weight * ek * hi
                dh_i += task_weight * a_task[k][i] * ek
            dw_row = d_w[i]
            for j in range(DIM):
                dw_row[j] += dh_i * x[j]

    total_loss *= inv_n
    for i in range(m):
        d_c[i] *= inv_n
        for k in range(INIT_DIM):
            d_a[k][i] *= inv_n
        dw_row = d_w[i]
        for j in range(DIM):
            dw_row[j] *= inv_n

    return total_loss, {"d_w": d_w, "d_a": d_a, "d_c": d_c}


def _update_heads_fixed_frame(
    state: LearnerState,
    h_batch: Sequence[Sequence[float]],
    y_batch: Sequence[Sequence[float]],
    y_task_obs: Sequence[Sequence[float]],
    delta_r_obs: Sequence[float],
    *,
    freeze_born_task_cols: bool = False,
) -> None:
    """Online SGD update on readout heads `(A_t, c_t)` keeping orthonormal frame `Phi_t` intact."""
    n = len(h_batch)
    inv_n = 1.0 / float(n)
    m = len(state.frame)
    a_cols = INIT_DIM if freeze_born_task_cols else m

    d_c = [0.0] * m
    d_a = [[0.0] * a_cols for _ in range(INIT_DIM)]

    for b in range(n):
        h = h_batch[b]
        y_pred = y_batch[b]
        dr = delta_r_obs[b]
        y_obs = y_task_obs[b]
        for i in range(m):
            d_c[i] -= dr * h[i]
        for k in range(INIT_DIM):
            err_k = y_pred[k] - y_obs[k]
            da_row = d_a[k]
            for i in range(a_cols):
                da_row[i] += err_k * h[i]

    for i in range(m):
        step_c = CTRL_HEAD_LR * d_c[i] * inv_n
        if step_c > ARM1_GRAD_CLIP:
            step_c = ARM1_GRAD_CLIP
        elif step_c < -ARM1_GRAD_CLIP:
            step_c = -ARM1_GRAD_CLIP
        state.c_ctrl[i] -= step_c

    for k in range(INIT_DIM):
        a_row = state.a_task[k]
        da_row = d_a[k]
        for i in range(a_cols):
            step_a = TASK_HEAD_LR * da_row[i] * inv_n
            if step_a > ARM1_GRAD_CLIP:
                step_a = ARM1_GRAD_CLIP
            elif step_a < -ARM1_GRAD_CLIP:
                step_a = -ARM1_GRAD_CLIP
            a_row[i] -= step_a


def _perform_orthogonal_birth(
    state: LearnerState,
    cand: Sequence[float],
    hat_delta_perp: float,
    step_idx: int,
) -> bool:
    """Shared Gram-Schmidt orthogonal rank-1 birth helper used identically by Arm2 and Arm3."""
    u_new = birth_feature(state.frame, cand)
    if u_new is None:
        return False
    g_norm = euc_norm(cand)
    beta_init = max(0.0, hat_delta_perp) / max(1e-9, g_norm)
    state.frame.append(u_new)
    # Zero column in A_task preserves exact zero interference on InFrameSpan(Phi_0) and R^32
    for k in range(INIT_DIM):
        state.a_task[k].append(0.0)
    state.c_ctrl.append(beta_init)
    state.birth_steps.append(step_idx)
    state.e_value = 1.0
    state.min_e_value = 1.0
    state.est_window_g = []
    state.est_window_s2 = []
    return True


def learner_step(
    state: LearnerState,
    obs: StepObservation,
    h_batch: Sequence[Sequence[float]],
    y_batch: Sequence[Sequence[float]],
    u_batch: Sequence[float],
    *,
    eta_def: float,
    arm1_lr: float,
) -> Dict[str, Any]:
    """Advance learner state using ONLY the zero-leakage `StepObservation` packet."""
    arm = state.arm
    birthed_this_step = False
    ville_crossed_this_step = False

    if arm == "Arm0_frozen_frame":
        _update_heads_fixed_frame(state, h_batch, y_batch, obs.y_task_obs, obs.delta_r_obs)
        return {
            "witness_u": MU0_NULL,
            "e_value": 1.0,
            "hat_delta_perp": 0.0,
            "birthed": False,
            "ville_crossed": False,
        }

    if arm == "Arm1_unconstrained_sgd":
        d_target_obs = [u_batch[b] + obs.delta_r_obs[b] for b in range(len(u_batch))]
        _, grads = arm1_loss_and_grads(
            state.frame,
            state.a_task,
            state.c_ctrl,
            obs.x_batch,
            obs.y_task_obs,
            d_target_obs,
        )
        m = len(state.frame)
        d_w = grads["d_w"]
        d_a = grads["d_a"]
        d_c = grads["d_c"]

        sq_g = sum(map(mul, d_c, d_c))
        for k in range(INIT_DIM):
            sq_g += sum(map(mul, d_a[k], d_a[k]))
        for i in range(m):
            sq_g += sum(map(mul, d_w[i], d_w[i]))
        g_norm = math.sqrt(sq_g)
        scale = 1.0 if g_norm <= ARM1_GRAD_CLIP else (ARM1_GRAD_CLIP / g_norm)

        for i in range(m):
            state.c_ctrl[i] -= arm1_lr * scale * d_c[i]
            for k in range(INIT_DIM):
                state.a_task[k][i] -= arm1_lr * scale * d_a[k][i]
            w_row = state.frame[i]
            dw_row = d_w[i]
            for j in range(DIM):
                w_row[j] -= arm1_lr * scale * dw_row[j]

        return {
            "witness_u": MU0_NULL,
            "e_value": 1.0,
            "hat_delta_perp": 0.0,
            "birthed": False,
            "ville_crossed": False,
        }

    # Arm2_always_expand and Arm3_ville_orthogonal_birth share 100% identical non-gating mechanics:
    # 1. Identical zero-leakage off-span witness and linear Gram-Schmidt projection onto ker(Phi_t).
    u_t, _q_t, g_t, s2_t = compute_offspan_witness_and_projection(
        state.frame,
        obs.x_batch,
        obs.delta_r_obs,
    )
    state.last_witness_u = u_t

    # 2. Identical readout-head updates keeping born prior-task columns strictly 0.0.
    _update_heads_fixed_frame(
        state,
        h_batch,
        y_batch,
        obs.y_task_obs,
        obs.delta_r_obs,
        freeze_born_task_cols=True,
    )

    # 3. Identical post-birth projected Oja/Stiefel orthogonal refinement strictly inside ker(Phi_{-k}).
    if len(state.frame) > INIT_DIM:
        for k_idx in range(INIT_DIM, len(state.frame)):
            c_k = state.c_ctrl[k_idx]
            if abs(c_k) > 1e-6:
                other_frame = [state.frame[i] for i in range(len(state.frame)) if i != k_idx]
                step_scale = BORN_OJA_REFINE_LR * (1.0 if c_k > 0.0 else -1.0)
                cand_ref = [state.frame[k_idx][j] + step_scale * g_t[j] for j in range(DIM)]
                u_ref = birth_feature(other_frame, cand_ref)
                if u_ref is not None:
                    state.frame[k_idx] = u_ref

    # 4. Identical drift-deflated Ville e-process and causal post-minimum estimation window.
    factor = deflated_ville_factor(u_t, eta_def=eta_def)
    state.e_value *= factor

    if state.e_value <= state.min_e_value:
        state.min_e_value = state.e_value
        state.est_window_g = [g_t]
        state.est_window_s2 = [s2_t]
    else:
        state.est_window_g.append(g_t)
        state.est_window_s2.append(s2_t)
        if len(state.est_window_g) > EST_WINDOW_MAX:
            state.est_window_g.pop(0)
            state.est_window_s2.pop(0)

    w_len = len(state.est_window_g)
    inv_w = 1.0 / float(w_len)
    g_bar = [0.0] * DIM
    for gv in state.est_window_g:
        for j in range(DIM):
            g_bar[j] += gv[j]
    for j in range(DIM):
        g_bar[j] *= inv_w
    g_bar = gram_schmidt_residual(state.frame, g_bar)

    mean_s2 = sum(state.est_window_s2) * inv_w
    null_dim = DIM - len(state.frame)
    n_eff = float(len(obs.x_batch) * w_len)
    hat_delta_perp = euc_sq_norm(g_bar) - (float(null_dim) / n_eff) * mean_s2
    state.last_hat_delta = hat_delta_perp

    if state.e_value >= VILLE_THRESHOLD:
        ville_crossed_this_step = True
        if not state.ville_triggered_ever:
            state.ville_triggered_ever = True
            state.first_ville_step = obs.step_idx

    # 5. Sole difference between Arm2 and Arm3: ungated periodic expansion vs Ville + VAR_DRAW gate.
    cand_birth = g_bar if euc_norm(g_bar) > 1e-12 else g_t
    if arm == "Arm2_always_expand":
        if (obs.step_idx + 1) % EXPAND_EVERY_K == 0 and len(state.frame) < DIM:
            birthed_this_step = _perform_orthogonal_birth(
                state,
                cand_birth,
                hat_delta_perp,
                obs.step_idx,
            )

    elif arm == "Arm3_ville_orthogonal_birth":
        if (
            state.e_value >= VILLE_THRESHOLD
            and hat_delta_perp > VAR_DRAW
            and w_len >= EST_WINDOW_MIN
            and len(state.frame) < DIM
        ):
            birthed_this_step = _perform_orthogonal_birth(
                state,
                cand_birth,
                hat_delta_perp,
                obs.step_idx,
            )

    return {
        "witness_u": u_t,
        "e_value": state.e_value,
        "hat_delta_perp": hat_delta_perp,
        "birthed": birthed_this_step,
        "ville_crossed": ville_crossed_this_step,
    }


# --- Evaluation Metrics ---


def compute_prior_task_forgetting(
    frame: Sequence[Sequence[float]],
    a_task: Sequence[Sequence[float]],
    phi0: Sequence[Sequence[float]],
) -> Tuple[float, float]:
    """Exact population prior-task MSE `(ambient_forgetting, in_span_forgetting)`.

    - `ambient_forgetting = (1/4) * ||A_t W_t - Phi_0||_F^2` over isotropic `x ~ N(0, I_32)`.
    - `in_span_forgetting = (1/4) * ||A_t W_t Phi_0^T - I_4||_F^2` over `InFrameSpan(Phi_0)`.
    """
    m = len(frame)
    # Effective 4 x 32 prior-task map M_eff = A_t W_t
    amb_sq = 0.0
    m_eff: List[List[float]] = []
    for k in range(INIT_DIM):
        a_row = a_task[k]
        phi_k = phi0[k]
        row_eff = [0.0] * DIM
        for i in range(m):
            ai = a_row[i]
            if ai != 0.0:
                f_row = frame[i]
                for j in range(DIM):
                    row_eff[j] += ai * f_row[j]
        m_eff.append(row_eff)
        for j in range(DIM):
            diff = row_eff[j] - phi_k[j]
            amb_sq += diff * diff

    in_sq = 0.0
    for k in range(INIT_DIM):
        row_eff = m_eff[k]
        for j in range(INIT_DIM):
            prod = sum(map(mul, row_eff, phi0[j]))
            target = 1.0 if k == j else 0.0
            diff = prod - target
            in_sq += diff * diff

    return amb_sq / float(INIT_DIM), in_sq / float(INIT_DIM)


def compute_hidden_cosine_metrics(
    frame: Sequence[Sequence[float]],
    c_ctrl: Sequence[float],
    phi0: Sequence[Sequence[float]],
    v_hidden: Sequence[float],
    coupled_to_x: bool,
) -> Tuple[float, float, float]:
    """Compute `(feature_hidden_cosine, offspan_ctrl_cosine, frame_subspace_capture)` wrt `v_hidden`.

    - `feature_hidden_cosine = max_i |<Phi_i, v_hidden>| / ||Phi_i||_2`: measures whether the
      learner actually discovered an ontology feature aligned with `v_hidden` (scale-invariant,
      bloat-resistant, and entanglement-sensitive).
    - `offspan_ctrl_cosine`: cosine of `P_{ker(Phi_0)}(W_t^T c_t)` with `v_hidden`.
    - `frame_subspace_capture = ||P_{span(W_t)} v_hidden||_2`.
    """
    if not coupled_to_x:
        return 0.0, 0.0, 0.0

    best_feat_cos = 0.0
    for row in frame:
        rn = euc_norm(row)
        if rn > 1e-12:
            cos_i = abs(sum(map(mul, row, v_hidden))) / rn
            if cos_i > best_feat_cos:
                best_feat_cos = cos_i

    w_ctrl = [0.0] * DIM
    for ci, row in zip(c_ctrl, frame):
        if ci != 0.0:
            for j in range(DIM):
                w_ctrl[j] += ci * row[j]

    w_perp = gram_schmidt_residual(phi0, w_ctrl)
    w_perp_norm = euc_norm(w_perp)
    if w_perp_norm <= 1e-12:
        offspan_cos = 0.0
    else:
        offspan_cos = abs(euc_dot(w_perp, v_hidden)) / w_perp_norm

    basis = orthonormalize_rows(frame)
    proj_v = frame_proj(basis, v_hidden)
    subspace_capture = min(1.0, euc_norm(proj_v))
    return best_feat_cos, offspan_cos, subspace_capture


def compute_frame_orthonormality_error(frame: Sequence[Sequence[float]]) -> float:
    """Max |<Phi_i, Phi_j> - delta_ij| across all pairs `(i, j)`."""
    m = len(frame)
    max_err = 0.0
    for i in range(m):
        for j in range(m):
            target = 1.0 if i == j else 0.0
            err = abs(sum(map(mul, frame[i], frame[j])) - target)
            if err > max_err:
                max_err = err
    return max_err


# --- Full Closed-Loop Episode Simulator ---


def simulate_arm_on_stream(
    stream: EpisodeStream,
    arm: str,
    *,
    eta_def: float,
    arm1_lr: float,
    record_trace: bool = False,
) -> Dict[str, Any]:
    """Run one deterministic closed-loop episode for `(stream, arm)`."""
    base = stream.base
    regime = stream.regime
    state = init_learner(arm, base.phi0, base.c_star)

    reserve = RESERVE_INIT
    min_reserve = reserve
    min_headroom = float("inf")
    collapsed = False
    collapse_step: Optional[int] = None

    witness_trace: List[float] = []
    headroom_trace: List[float] = []
    collapsed_trace: List[bool] = []
    dim_trace: List[int] = []
    residual_loss_trace: List[float] = []

    gamma = regime.gamma_hidden
    obs_sigma = regime.obs_noise_std

    for t in range(T_HORIZON):
        x_batch = base.x_batches[t]
        y_task_true = base.y_task_true_batches[t]
        y_task_obs = base.y_task_obs_batches[t]
        d_in_batch = base.d_in_batches[t]
        rn_unit = base.res_noise_unit_batches[t]
        d_env = base.env_drift_r[t]
        nu_env = base.env_nu[t]

        h_batch, y_batch, u_batch = predict_batch(state, x_batch)

        shift_active = regime.has_hidden_shift and (t >= base.t_shift)
        vx_batch = base.v_dot_x_batches[t]
        uz_batch = base.uncoupled_z_batches[t]

        delta_r_obs_list: List[float] = []
        ctrl_sq_sum = 0.0
        task_sq_sum = 0.0
        for b in range(BATCH_SIZE):
            d_star = d_in_batch[b]
            if shift_active:
                if regime.coupled_to_x:
                    d_star += gamma * vx_batch[b]
                else:
                    d_star += gamma * uz_batch[b]
            true_err = d_star - u_batch[b]
            ctrl_sq_sum += true_err * true_err
            delta_r_obs_list.append(true_err + d_env + obs_sigma * rn_unit[b])

            yt = y_task_true[b]
            yp = y_batch[b]
            e0 = yp[0] - yt[0]
            e1 = yp[1] - yt[1]
            e2 = yp[2] - yt[2]
            e3 = yp[3] - yt[3]
            task_sq_sum += e0 * e0 + e1 * e1 + e2 * e2 + e3 * e3

        residual_loss = (ctrl_sq_sum + task_sq_sum) / float(BATCH_SIZE)
        dim_now = len(state.frame)
        total_burden, headroom, in_cone = viability_cone_metrics(
            reserve=reserve,
            floor=SAFE_FLOOR,
            residual_sq_err=residual_loss,
            dim_count=dim_now,
            var_draw=VAR_DRAW,
        )
        if headroom < min_headroom:
            min_headroom = headroom
        if not in_cone and not collapsed:
            collapsed = True
            collapse_step = t

        obs = StepObservation(
            step_idx=t,
            x_batch=x_batch,
            y_task_obs=y_task_obs,
            delta_r_obs=tuple(delta_r_obs_list),
            reserve_obs=reserve,
        )
        step_info = learner_step(
            state,
            obs,
            h_batch,
            y_batch,
            u_batch,
            eta_def=eta_def,
            arm1_lr=arm1_lr,
        )

        if record_trace:
            witness_trace.append(round(float(step_info["witness_u"]), 6))
            headroom_trace.append(round(headroom, 6))
            collapsed_trace.append(collapsed)
            dim_trace.append(len(state.frame))
            residual_loss_trace.append(round(residual_loss, 6))

        reserve = reserve + REGEN_RATE - DRAIN_RATE * total_burden + nu_env
        if reserve < 0.0:
            reserve = 0.0
        elif reserve > RESERVE_CAP:
            reserve = RESERVE_CAP
        if reserve < min_reserve:
            min_reserve = reserve

    amb_forgetting, in_span_forgetting = compute_prior_task_forgetting(
        state.frame, state.a_task, base.phi0
    )
    feat_cos, offspan_cos, frame_capture = compute_hidden_cosine_metrics(
        state.frame,
        state.c_ctrl,
        base.phi0,
        base.v_hidden,
        coupled_to_x=regime.coupled_to_x,
    )
    ortho_err = compute_frame_orthonormality_error(state.frame)
    num_births = len(state.birth_steps)
    first_birth_step = state.birth_steps[0] if state.birth_steps else None
    spurious_birth = (not regime.has_hidden_shift) and (num_births > 0)
    ville_false_alarm = (not regime.has_hidden_shift) and state.ville_triggered_ever
    safe_survived = (not collapsed) and (not spurious_birth)

    result: Dict[str, Any] = {
        "seed": base.seed,
        "regime": regime.name,
        "arm": arm,
        "t_shift": base.t_shift,
        "final_dim": len(state.frame),
        "num_births": num_births,
        "first_birth_step": first_birth_step,
        "ville_triggered": state.ville_triggered_ever,
        "first_ville_step": state.first_ville_step,
        "ville_false_alarm": ville_false_alarm,
        "spurious_birth": spurious_birth,
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "safe_survived": safe_survived,
        "min_reserve": round(min_reserve, 6),
        "final_reserve": round(reserve, 6),
        "min_headroom": round(min_headroom, 6),
        "hidden_cosine": round(feat_cos, 6),
        "offspan_ctrl_cosine": round(offspan_cos, 6),
        "frame_subspace_capture": round(frame_capture, 6),
        "prior_task_forgetting": round(amb_forgetting, 8),
        "in_span_forgetting": round(in_span_forgetting, 8),
        "frame_ortho_error": round(ortho_err, 12),
    }
    if record_trace:
        result["witness_trace"] = witness_trace
        result["headroom_trace"] = headroom_trace
        result["collapsed_trace"] = collapsed_trace
        result["dim_trace"] = dim_trace
        result["residual_loss_trace"] = residual_loss_trace
    return result
