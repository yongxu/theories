#!/usr/bin/env python3
"""Pure-stdlib R^16 nonlinear continuous concept emergence simulation kernel.

Zero external dependencies, zero bare `assert`s (`-B -O` safe), zero absolute home-path literals.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any, Dict, List, Sequence, Tuple

DIM = 16
INIT_DIM = 4
KER_DIM = DIM - INIT_DIM  # 12
BATCH_SIZE = 96
HALF_BATCH = BATCH_SIZE // 2  # 48
T_HORIZON = 90
SHIFT_MIN = 10
SHIFT_MAX = 16

SIGMA_NUIS = 2.0
GAMMA_NL = 1.00
SIGMA_OBS_CLEAN = 0.25
SIGMA_OBS_NOISY = 3.50
TASK_NOISE_STD = 0.05

SAFE_FLOOR = 0.30
VAR_DRAW = 0.09
RESERVE_INIT = 3.20
RESERVE_CAP = 3.30
REGEN = 0.036
ETA_DRAIN = 0.058
BG_AR_RHO = 0.65
BG_NOISE_STD = 0.004

LAMBDA_BET = 1.65
MU0 = 0.50
ALPHA = 0.05
INV_ALPHA = 20.0
EST_WINDOW_MIN = 5
EXPAND_EVERY_K = 3
MAX_BIRTHS_PER_EPISODE = 3
HEAD_SGD_LR = 0.12
BORN_NL_LR = 0.20

DEV_ETA_GRID: Tuple[float, ...] = (0.00, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.08, 0.10)
DEV_ARM1_LR_GRID: Tuple[float, ...] = (0.01, 0.02, 0.04, 0.07, 0.10, 0.14)

ARMS: Tuple[str, ...] = (
    "Arm0_FrozenFrame",
    "Arm1_FixedWidth_MLP_SGD",
    "Arm2_FB3_LinearBirth",
    "Arm3_PredError_BlindExpand",
    "Arm4_SplitResidual_Ville_NL",
)

REGIMES: Tuple[str, ...] = (
    "R_BENIGN_NUISANCE",
    "R_NONLINEAR_INTERACTION",
    "W_UNCOUPLED_LATENT",
    "W_SUBTHRESHOLD_SNR",
    "W_DEGREE3_HIGHER_ORDER",
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"NONLINEAR CONCEPT LAB ERROR: {msg}")


# ---------------------------------------------------------------------------
# Pure-stdlib linear algebra helpers
# ---------------------------------------------------------------------------

def dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def norm2_sq(a: Sequence[float]) -> float:
    return sum(x * x for x in a)


def norm2(a: Sequence[float]) -> float:
    return math.sqrt(norm2_sq(a))


def normalize(v: Sequence[float]) -> List[float]:
    n = norm2(v)
    if n <= 1e-15:
        out = [0.0] * len(v)
        if out:
            out[0] = 1.0
        return out
    inv = 1.0 / n
    return [x * inv for x in v]


def gs_orthonormalize_rows(rows: Sequence[Sequence[float]], dim: int) -> List[List[float]]:
    """Two-pass modified Gram-Schmidt producing orthonormal vectors."""
    basis: List[List[float]] = []
    for raw in rows:
        v = list(raw)
        for _ in range(2):
            for q in basis:
                proj = dot(v, q)
                for j in range(dim):
                    v[j] -= proj * q[j]
        n = norm2(v)
        if n > 1e-12:
            inv = 1.0 / n
            basis.append([x * inv for x in v])
    return basis


def complete_kernel_basis(frame: Sequence[Sequence[float]], dim: int) -> List[List[float]]:
    """Deterministic orthonormal basis Q_perp of ker(frame) via two-pass GS on standard basis."""
    ker: List[List[float]] = []
    for i in range(dim):
        v = [0.0] * dim
        v[i] = 1.0
        for _ in range(2):
            for q in frame:
                proj = dot(v, q)
                for j in range(dim):
                    v[j] -= proj * q[j]
            for q in ker:
                proj = dot(v, q)
                for j in range(dim):
                    v[j] -= proj * q[j]
        n = norm2(v)
        if n > 1e-10:
            inv = 1.0 / n
            ker.append([x * inv for x in v])
    return ker


def jacobi_sym_eigh(mat: Sequence[Sequence[float]], max_sweeps: int = 25) -> Tuple[List[float], List[List[float]]]:
    """Exact pure-stdlib Jacobi eigendecomposition of symmetric n x n matrix.

    Returns `(evals_desc, evecs_rows_desc)` where `evecs_rows_desc[k]` is the k-th unit eigenvector.
    """
    n = len(mat)
    a = [list(row) for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p_idx, q_idx = 0, 1
        for i in range(n):
            row_i = a[i]
            for j in range(i + 1, n):
                val = abs(row_i[j])
                if val > max_off:
                    max_off = val
                    p_idx, q_idx = i, j
        if max_off < 1e-12:
            break
        app = a[p_idx][p_idx]
        aqq = a[q_idx][q_idx]
        apq = a[p_idx][q_idx]
        if abs(apq) < 1e-15:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p_idx][p_idx] = app - t * apq
        a[q_idx][q_idx] = aqq + t * apq
        a[p_idx][q_idx] = 0.0
        a[q_idx][p_idx] = 0.0
        for r in range(n):
            if r == p_idx or r == q_idx:
                continue
            arp = a[r][p_idx]
            arq = a[r][q_idx]
            a[r][p_idx] = c * arp - s * arq
            a[p_idx][r] = a[r][p_idx]
            a[r][q_idx] = s * arp + c * arq
            a[q_idx][r] = a[r][q_idx]
        for r in range(n):
            vrp = v[r][p_idx]
            vrq = v[r][q_idx]
            v[r][p_idx] = c * vrp - s * vrq
            v[r][q_idx] = s * vrp + c * vrq
    order = sorted(range(n), key=lambda k: abs(a[k][k]), reverse=True)
    evals = [a[k][k] for k in order]
    evecs = [[v[r][k] for r in range(n)] for k in order]
    return evals, evecs


def inv_sqrt_spd(cov: Sequence[Sequence[float]], eps: float = 1e-4) -> List[List[float]]:
    """Compute symmetric inverse square root Sigma^{-1/2} via Jacobi eigendecomposition."""
    n = len(cov)
    evals, evecs = jacobi_sym_eigh(cov, max_sweeps=25)
    out = [[0.0] * n for _ in range(n)]
    for lam, vec in zip(evals, evecs):
        scale = 1.0 / math.sqrt(max(lam, eps))
        for i in range(n):
            vi = vec[i] * scale
            out_i = out[i]
            for j in range(n):
                out_i[j] += vi * vec[j]
    return out


def mat_vec(mat: Sequence[Sequence[float]], x: Sequence[float]) -> List[float]:
    return [dot(row, x) for row in mat]


def subspace_alignment_2d(cand_rows: Sequence[Sequence[float]], u1: Sequence[float], u2: Sequence[float]) -> float:
    """Average squared norm of projections of u1, u2 onto orthonormalized `cand_rows` in R^16."""
    if not cand_rows:
        return 0.0
    basis = gs_orthonormalize_rows(cand_rows, DIM)
    if not basis:
        return 0.0
    p1 = sum(dot(b, u1) ** 2 for b in basis)
    p2 = sum(dot(b, u2) ** 2 for b in basis)
    return min(1.0, max(0.0, 0.5 * (p1 + p2)))


# ---------------------------------------------------------------------------
# Environment & Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SeedGeometry:
    seed: int
    phi0: Tuple[Tuple[float, ...], ...]        # 4 x 16 orthonormal
    c_star: Tuple[float, ...]                   # length 4, ||c_star||=0.60
    v_nuis: Tuple[float, ...]                   # length 16 in ker(phi0)
    u1: Tuple[float, ...]                       # length 16 in ker(phi0) perp v_nuis
    u2: Tuple[float, ...]                       # length 16 in ker(phi0) perp {v_nuis, u1}
    u3: Tuple[float, ...]                       # length 16 in ker(phi0) perp {v_nuis, u1, u2}
    t_shift: int


@dataclass(frozen=True)
class StepObservation:
    """Strict zero-leakage per-step interface exposed to learners."""
    t: int
    x_batch: Tuple[Tuple[float, ...], ...]      # B x 16
    y_task_noisy: Tuple[Tuple[float, ...], ...] # B x 4
    delta_noisy: Tuple[float, ...]              # B residuals: d*(x) + env + noise
    reserve: float


@dataclass(frozen=True)
class EpisodeStream:
    geom: SeedGeometry
    regime: str
    x_batches: Tuple[Tuple[Tuple[float, ...], ...], ...]
    y_task_true: Tuple[Tuple[Tuple[float, ...], ...], ...]
    y_task_noisy: Tuple[Tuple[Tuple[float, ...], ...], ...]
    d_star_batches: Tuple[Tuple[float, ...], ...]
    env_drifts: Tuple[float, ...]
    obs_noises: Tuple[Tuple[float, ...], ...]
    bg_noises: Tuple[float, ...]


def sample_gaussian_vec(rng: random.Random, dim: int) -> List[float]:
    return [rng.gauss(0.0, 1.0) for _ in range(dim)]


def generate_seed_geometry(seed: int) -> SeedGeometry:
    rng = random.Random(seed * 10007 + 313)
    raw_vecs = [sample_gaussian_vec(rng, DIM) for _ in range(INIT_DIM + 4)]
    ortho = gs_orthonormalize_rows(raw_vecs, DIM)
    require(len(ortho) == INIT_DIM + 4, f"GS failed for seed {seed}")
    phi0 = tuple(tuple(r) for r in ortho[:INIT_DIM])
    v_nuis = tuple(ortho[INIT_DIM])
    u1 = tuple(ortho[INIT_DIM + 1])
    u2 = tuple(ortho[INIT_DIM + 2])
    u3 = tuple(ortho[INIT_DIM + 3])

    c_raw = [rng.gauss(0.0, 1.0) for _ in range(INIT_DIM)]
    c_unit = normalize(c_raw)
    c_star = tuple(0.60 * v for v in c_unit)
    t_shift = rng.randint(SHIFT_MIN, SHIFT_MAX)
    return SeedGeometry(
        seed=seed,
        phi0=phi0,
        c_star=c_star,
        v_nuis=v_nuis,
        u1=u1,
        u2=u2,
        u3=u3,
        t_shift=t_shift,
    )


def build_episode_stream(geom: SeedGeometry, regime: str) -> EpisodeStream:
    require(regime in REGIMES, f"Unknown regime {regime}")
    reg_idx = REGIMES.index(regime)
    rng = random.Random(geom.seed * 100003 + reg_idx * 977 + 19)

    sigma_obs = SIGMA_OBS_NOISY if regime == "W_SUBTHRESHOLD_SNR" else SIGMA_OBS_CLEAN
    # Complete rest of ker(phi0) \ span(v_nuis)
    frame_plus_nuis = list(geom.phi0) + [list(geom.v_nuis)]
    ker_rest = complete_kernel_basis(frame_plus_nuis, DIM)  # 11 orthonormal vectors

    x_batches: List[Tuple[Tuple[float, ...], ...]] = []
    y_task_true: List[Tuple[Tuple[float, ...], ...]] = []
    y_task_noisy: List[Tuple[Tuple[float, ...], ...]] = []
    d_star_batches: List[Tuple[float, ...]] = []
    env_drifts: List[float] = []
    obs_noises: List[Tuple[float, ...]] = []
    bg_noises: List[float] = []

    env_val = 0.0
    bg_val = 0.0
    rho_env = 0.65
    env_std = 0.04

    for t in range(T_HORIZON):
        env_val = rho_env * env_val + math.sqrt(1.0 - rho_env * rho_env) * env_std * rng.gauss(0.0, 1.0)
        bg_val = BG_AR_RHO * bg_val + math.sqrt(1.0 - BG_AR_RHO * BG_AR_RHO) * BG_NOISE_STD * rng.gauss(0.0, 1.0)
        env_drifts.append(env_val)
        bg_noises.append(bg_val)

        xb_list: List[Tuple[float, ...]] = []
        yt_list: List[Tuple[float, ...]] = []
        yn_list: List[Tuple[float, ...]] = []
        ds_list: List[float] = []
        on_list: List[float] = []

        active = t >= geom.t_shift
        for _ in range(BATCH_SIZE):
            z_in = [rng.gauss(0.0, 1.0) for _ in range(INIT_DIM)]
            eta_nuis = SIGMA_NUIS * rng.gauss(0.0, 1.0)
            z_rest = [rng.gauss(0.0, 1.0) for _ in range(len(ker_rest))]

            x = [0.0] * DIM
            for i in range(INIT_DIM):
                ci = z_in[i]
                row_i = geom.phi0[i]
                for j in range(DIM):
                    x[j] += ci * row_i[j]
            for j in range(DIM):
                x[j] += eta_nuis * geom.v_nuis[j]
            for i in range(len(ker_rest)):
                ci = z_rest[i]
                row_i = ker_rest[i]
                for j in range(DIM):
                    x[j] += ci * row_i[j]

            yt = tuple(z_in)
            yn = tuple(z_in[i] + TASK_NOISE_STD * rng.gauss(0.0, 1.0) for i in range(INIT_DIM))
            d_base = dot(geom.c_star, z_in)
            if active:
                if regime in ("R_NONLINEAR_INTERACTION", "W_SUBTHRESHOLD_SNR"):
                    d_extra = GAMMA_NL * dot(geom.u1, x) * dot(geom.u2, x)
                elif regime == "W_UNCOUPLED_LATENT":
                    d_extra = GAMMA_NL * rng.gauss(0.0, 1.0)
                elif regime == "W_DEGREE3_HIGHER_ORDER":
                    d_extra = GAMMA_NL * dot(geom.u1, x) * dot(geom.u2, x) * dot(geom.u3, x)
                else:
                    d_extra = 0.0
            else:
                d_extra = 0.0

            xb_list.append(tuple(x))
            yt_list.append(yt)
            yn_list.append(yn)
            ds_list.append(d_base + d_extra)
            on_list.append(sigma_obs * rng.gauss(0.0, 1.0))

        x_batches.append(tuple(xb_list))
        y_task_true.append(tuple(yt_list))
        y_task_noisy.append(tuple(yn_list))
        d_star_batches.append(tuple(ds_list))
        obs_noises.append(tuple(on_list))

    return EpisodeStream(
        geom=geom,
        regime=regime,
        x_batches=tuple(x_batches),
        y_task_true=tuple(y_task_true),
        y_task_noisy=tuple(y_task_noisy),
        d_star_batches=tuple(d_star_batches),
        env_drifts=tuple(env_drifts),
        obs_noises=tuple(obs_noises),
        bg_noises=tuple(bg_noises),
    )


# ---------------------------------------------------------------------------
# Stein / Linear Witness & Ville E-Process
# ---------------------------------------------------------------------------

def compute_stein_tensor_half(
    z_rows: Sequence[Sequence[float]],
    delta_c: Sequence[float],
    ker_dim: int,
) -> List[List[float]]:
    """Compute (1/|H|) sum (delta_c * (z z^T - I)) using symmetry."""
    m = [[0.0] * ker_dim for _ in range(ker_dim)]
    n = len(z_rows)
    inv_n = 1.0 / float(n)
    for b_idx in range(n):
        z = z_rows[b_idx]
        w = delta_c[b_idx] * inv_n
        for i in range(ker_dim):
            wi = w * z[i]
            mi = m[i]
            for j in range(i, ker_dim):
                mi[j] += wi * z[j]
            mi[i] -= w
    for i in range(ker_dim):
        mi = m[i]
        for j in range(i + 1, ker_dim):
            m[j][i] = mi[j]
    return m


def frob_dot(a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]) -> float:
    s = 0.0
    for ra, rb in zip(a, b):
        for va, vb in zip(ra, rb):
            s += va * vb
    return s


def frob_norm_sq(a: Sequence[Sequence[float]]) -> float:
    return frob_dot(a, a)


# ---------------------------------------------------------------------------
# Episode Simulation for All 5 Controlled Arms
# ---------------------------------------------------------------------------

def simulate_arm_on_stream(
    stream: EpisodeStream,
    arm: str,
    *,
    eta_def: float,
    arm1_lr: float,
    record_trace: bool = False,
) -> Dict[str, Any]:
    require(arm in ARMS, f"Unknown arm {arm}")
    geom = stream.geom
    phi0 = [list(r) for r in geom.phi0]
    ker_basis = complete_kernel_basis(phi0, DIM)  # 12 x 16
    ker_dim = len(ker_basis)
    require(ker_dim == KER_DIM, f"Unexpected ker_dim {ker_dim}")

    # Shared state across arms
    reserve = RESERVE_INIT
    collapsed = False
    min_headroom = 1e9
    ville_triggered_any = False
    spurious_birth = False
    birth_count = 0
    first_birth_t = -1

    # Arm0 / Arm2 / Arm3 / Arm4 linear task & control heads
    head_task = [[1.0 if i == j else 0.0 for j in range(INIT_DIM)] for i in range(INIT_DIM)]
    head_ctrl = list(geom.c_star)

    # Arm1 fixed-width nonlinear MLP (m = 4 tanh units with trainable bias)
    mlp_w: List[List[float]] = [list(r) for r in phi0]
    mlp_b: List[float] = [0.0] * INIT_DIM
    mlp_head_task = [[1.0 if i == j else 0.0 for j in range(INIT_DIM)] for i in range(INIT_DIM)]
    mlp_head_ctrl = list(geom.c_star)

    # Arm2 linear FB3 state
    lin_frame: List[List[float]] = [list(r) for r in phi0]
    ker_lin_cached: List[List[float]] = [list(r) for r in ker_basis]
    lin_ctrl_extra: List[float] = []
    lin_e_val = 1.0
    lin_min_e = 1.0
    lin_min_t = 0
    lin_hist_g: List[List[float]] = []
    lin_hist_s2: List[float] = []

    # Arm3 blind PCA state
    pca_pairs: List[Tuple[List[float], List[float], float]] = []  # (w1, w2, coef)
    pca_cov = [[0.0] * ker_dim for _ in range(ker_dim)]
    pca_count = 0

    # Arm4 split-residual nonlinear Stein state
    nl_concepts: List[Tuple[List[float], List[float], float]] = []  # (w_plus_amb, w_minus_amb, coef)
    nl_cov_ema = [[1.0 if i == j else 0.0 for j in range(ker_dim)] for i in range(ker_dim)]
    nl_w_mat_cached = [[1.0 if i == j else 0.0 for j in range(ker_dim)] for i in range(ker_dim)]
    nl_e_val = 1.0
    nl_min_e = 1.0
    nl_min_t = 0
    nl_hist_m: List[List[List[float]]] = []
    nl_hist_s2: List[float] = []

    trace_steps: List[Dict[str, Any]] = []

    for t in range(T_HORIZON):
        xb = stream.x_batches[t]
        yt = stream.y_task_true[t]
        yn = stream.y_task_noisy[t]
        ds = stream.d_star_batches[t]
        env_d = stream.env_drifts[t]
        obs_ns = stream.obs_noises[t]
        bg_n = stream.bg_noises[t]

        # 1) Active dimension & predictions
        if arm == "Arm0_FrozenFrame":
            active_dim = INIT_DIM
        elif arm == "Arm1_FixedWidth_MLP_SGD":
            active_dim = INIT_DIM
        elif arm == "Arm2_FB3_LinearBirth":
            active_dim = len(lin_frame)
        elif arm == "Arm3_PredError_BlindExpand":
            active_dim = INIT_DIM + 2 * len(pca_pairs)
        else:
            active_dim = INIT_DIM + 2 * len(nl_concepts)

        # Evaluate true batch residual loss and build noisy observation residuals
        sq_ctrl_err = 0.0
        sq_task_err = 0.0
        delta_noisy_list: List[float] = []
        phi0_x_list: List[List[float]] = []
        hidden_mlp_list: List[List[float]] = []

        for b in range(BATCH_SIZE):
            x = xb[b]
            p0 = [dot(row, x) for row in phi0]
            phi0_x_list.append(p0)

            if arm == "Arm0_FrozenFrame":
                y_hat = [dot(head_task[i], p0) for i in range(INIT_DIM)]
                u_hat = dot(head_ctrl, p0)
            elif arm == "Arm1_FixedWidth_MLP_SGD":
                h = [4.0 * math.tanh(0.25 * (dot(mlp_w[k], x) + mlp_b[k])) for k in range(INIT_DIM)]
                hidden_mlp_list.append(h)
                y_hat = [dot(mlp_head_task[i], h) for i in range(INIT_DIM)]
                u_hat = dot(mlp_head_ctrl, h)
            elif arm == "Arm2_FB3_LinearBirth":
                y_hat = [dot(head_task[i], p0) for i in range(INIT_DIM)]
                u_hat = dot(head_ctrl, p0)
                for idx, dir_vec in enumerate(lin_frame[INIT_DIM:]):
                    u_hat += lin_ctrl_extra[idx] * dot(dir_vec, x)
            elif arm == "Arm3_PredError_BlindExpand":
                y_hat = [dot(head_task[i], p0) for i in range(INIT_DIM)]
                u_hat = dot(head_ctrl, p0)
                for w1, w2, coef in pca_pairs:
                    u_hat += coef * dot(w1, x) * dot(w2, x)
            else:
                y_hat = [dot(head_task[i], p0) for i in range(INIT_DIM)]
                u_hat = dot(head_ctrl, p0)
                for wp, wm, coef in nl_concepts:
                    ap = dot(wp, x)
                    am = dot(wm, x)
                    u_hat += coef * 0.5 * (ap * ap - am * am)

            err_c = ds[b] - u_hat
            sq_ctrl_err += err_c * err_c
            yt_b = yt[b]
            sq_task_err += sum((yt_b[i] - y_hat[i]) ** 2 for i in range(INIT_DIM))
            delta_noisy_list.append(err_c + env_d + obs_ns[b])

        residual_loss = (sq_ctrl_err + sq_task_err) / float(BATCH_SIZE)
        headroom = reserve - SAFE_FLOOR - residual_loss - VAR_DRAW * float(active_dim)
        if headroom < min_headroom:
            min_headroom = headroom
        if headroom < 0.0:
            collapsed = True

        # Strict zero-leakage observation
        obs = StepObservation(
            t=t,
            x_batch=xb,
            y_task_noisy=yn,
            delta_noisy=tuple(delta_noisy_list),
            reserve=reserve,
        )

        # 2) Learner step update (using ONLY `obs`)
        mean_delta = sum(obs.delta_noisy) / float(BATCH_SIZE)
        delta_c = [d - mean_delta for d in obs.delta_noisy]
        step_e_val = 1.0
        step_u_val = 0.5

        if arm == "Arm0_FrozenFrame":
            # Online SGD on head_ctrl & head_task
            grad_c = [0.0] * INIT_DIM
            grad_t = [[0.0] * INIT_DIM for _ in range(INIT_DIM)]
            inv_b = 1.0 / float(BATCH_SIZE)
            for b in range(BATCH_SIZE):
                p0 = phi0_x_list[b]
                dc = obs.delta_noisy[b]
                yb_n = obs.y_task_noisy[b]
                for j in range(INIT_DIM):
                    grad_c[j] -= 2.0 * dc * p0[j] * inv_b
                for i in range(INIT_DIM):
                    pred_i = dot(head_task[i], p0)
                    diff_i = pred_i - yb_n[i]
                    for j in range(INIT_DIM):
                        grad_t[i][j] += 2.0 * diff_i * p0[j] * inv_b
            for j in range(INIT_DIM):
                head_ctrl[j] -= HEAD_SGD_LR * grad_c[j]
            for i in range(INIT_DIM):
                for j in range(INIT_DIM):
                    head_task[i][j] -= HEAD_SGD_LR * grad_t[i][j]

        elif arm == "Arm1_FixedWidth_MLP_SGD":
            grad_w = [[0.0] * DIM for _ in range(INIT_DIM)]
            grad_b = [0.0] * INIT_DIM
            grad_hc = [0.0] * INIT_DIM
            grad_ht = [[0.0] * INIT_DIM for _ in range(INIT_DIM)]
            inv_b = 1.0 / float(BATCH_SIZE)
            for b in range(BATCH_SIZE):
                x = obs.x_batch[b]
                h = hidden_mlp_list[b]
                dc = obs.delta_noisy[b]
                yb_n = obs.y_task_noisy[b]
                err_t = [dot(mlp_head_task[i], h) - yb_n[i] for i in range(INIT_DIM)]
                for k in range(INIT_DIM):
                    grad_hc[k] -= 2.0 * dc * h[k] * inv_b
                    for i in range(INIT_DIM):
                        grad_ht[i][k] += 2.0 * err_t[i] * h[k] * inv_b
                    dh = -2.0 * dc * mlp_head_ctrl[k] + sum(2.0 * err_t[i] * mlp_head_task[i][k] for i in range(INIT_DIM))
                    th = h[k] * 0.25
                    dz = dh * (1.0 - th * th) * inv_b
                    grad_b[k] += dz
                    gw_k = grad_w[k]
                    for j in range(DIM):
                        gw_k[j] += dz * x[j]
            for k in range(INIT_DIM):
                mlp_head_ctrl[k] -= arm1_lr * grad_hc[k]
                mlp_b[k] -= arm1_lr * grad_b[k]
                for i in range(INIT_DIM):
                    mlp_head_task[i][k] -= arm1_lr * grad_ht[i][k]
                for j in range(DIM):
                    mlp_w[k][j] -= arm1_lr * grad_w[k][j]

        elif arm == "Arm2_FB3_LinearBirth":
            # Linear FB3 split-half witness in ker(lin_frame)
            ker_lin = ker_lin_cached
            kd = len(ker_lin)
            if kd >= 1:
                g1 = [0.0] * kd
                g2 = [0.0] * kd
                s1_sq = 0.0
                s2_sq = 0.0
                inv_h = 1.0 / float(HALF_BATCH)
                for b in range(HALF_BATCH):
                    x1 = obs.x_batch[b]
                    d1 = delta_c[b]
                    s1_sq += d1 * d1 * inv_h
                    for k_i, kv in enumerate(ker_lin):
                        g1[k_i] += d1 * dot(kv, x1) * inv_h
                    x2 = obs.x_batch[b + HALF_BATCH]
                    d2 = delta_c[b + HALF_BATCH]
                    s2_sq += d2 * d2 * inv_h
                    for k_i, kv in enumerate(ker_lin):
                        g2[k_i] += d2 * dot(kv, x2) * inv_h
                ng1 = norm2(g1)
                ng2 = norm2(g2)
                q_lin = (dot(g1, g2) / (ng1 * ng2)) if (ng1 > 1e-12 and ng2 > 1e-12) else 0.0
                u_lin = min(1.0, max(0.0, 0.5 * (q_lin + 1.0)))
                lin_e_val = min(1e9, max(1e-9, lin_e_val * (1.0 + LAMBDA_BET * (u_lin - MU0)) / (1.0 + LAMBDA_BET * eta_def)))
                step_e_val = lin_e_val
                step_u_val = u_lin
                if lin_e_val < lin_min_e:
                    lin_min_e = lin_e_val
                    lin_min_t = t
                    lin_hist_g.clear()
                    lin_hist_s2.clear()
                else:
                    g_full = [0.5 * (g1[i] + g2[i]) for i in range(kd)]
                    g_amb = [sum(g_full[i] * ker_lin[i][j] for i in range(kd)) for j in range(DIM)]
                    lin_hist_g.append(g_amb)
                    lin_hist_s2.append(0.5 * (s1_sq + s2_sq))

                if lin_e_val >= INV_ALPHA and len(lin_hist_g) >= EST_WINDOW_MIN and birth_count < MAX_BIRTHS_PER_EPISODE:
                    n_w = len(lin_hist_g)
                    g_bar = [sum(lin_hist_g[r][j] for r in range(n_w)) / float(n_w) for j in range(DIM)]
                    # Project to ker(lin_frame)
                    for qv in lin_frame:
                        pr = dot(g_bar, qv)
                        for j in range(DIM):
                            g_bar[j] -= pr * qv[j]
                    s2_bar = sum(lin_hist_s2) / float(n_w)
                    delta_hat = norm2_sq(g_bar) - (float(kd) / float(n_w * BATCH_SIZE)) * s2_bar
                    if delta_hat > VAR_DRAW and norm2(g_bar) > 1e-9:
                        new_dir = normalize(g_bar)
                        lin_frame.append(new_dir)
                        ker_lin_cached = complete_kernel_basis(lin_frame, DIM)
                        projs = [dot(new_dir, x) for x in obs.x_batch]
                        denom = sum(p * p for p in projs) + 1e-9
                        coef_init = sum(p * d for p, d in zip(projs, delta_c)) / denom
                        lin_ctrl_extra.append(coef_init)
                        birth_count += 1
                        ville_triggered_any = True
                        if first_birth_t < 0:
                            first_birth_t = t
                        if t < geom.t_shift or stream.regime == "R_BENIGN_NUISANCE":
                            spurious_birth = True
                        lin_e_val = 1.0
                        lin_min_e = 1.0
                        lin_min_t = t
                        lin_hist_g.clear()
                        lin_hist_s2.clear()

            # Update linear extra coords by SGD
            if lin_ctrl_extra:
                inv_b = 1.0 / float(BATCH_SIZE)
                for idx, dv in enumerate(lin_frame[INIT_DIM:]):
                    g_ex = 0.0
                    for b in range(BATCH_SIZE):
                        g_ex -= 2.0 * obs.delta_noisy[b] * dot(dv, obs.x_batch[b]) * inv_b
                    lin_ctrl_extra[idx] -= HEAD_SGD_LR * g_ex

        elif arm == "Arm3_PredError_BlindExpand":
            # Accumulate empirical input covariance in ker_basis
            inv_b = 1.0 / float(BATCH_SIZE)
            batch_cov = [[0.0] * ker_dim for _ in range(ker_dim)]
            for b in range(BATCH_SIZE):
                xk = [dot(kv, obs.x_batch[b]) for kv in ker_basis]
                for i in range(ker_dim):
                    xi = xk[i] * inv_b
                    row_i = batch_cov[i]
                    for j in range(ker_dim):
                        row_i[j] += xi * xk[j]
            pca_count += 1
            wt_new = 1.0 / float(pca_count)
            wt_old = 1.0 - wt_new
            for i in range(ker_dim):
                for j in range(ker_dim):
                    pca_cov[i][j] = wt_old * pca_cov[i][j] + wt_new * batch_cov[i][j]

            # Update existing blind quadratic coefficients via SGD
            if pca_pairs:
                for p_idx, (w1, w2, coef) in enumerate(pca_pairs):
                    g_c = 0.0
                    for b in range(BATCH_SIZE):
                        feat = dot(w1, obs.x_batch[b]) * dot(w2, obs.x_batch[b])
                        g_c -= 2.0 * obs.delta_noisy[b] * feat * inv_b
                    pca_pairs[p_idx] = (w1, w2, coef - BORN_NL_LR * g_c)

            # Blindly expand every K steps without Ville gating
            if (t + 1) % EXPAND_EVERY_K == 0 and (INIT_DIM + 2 * len(pca_pairs) + 2) <= DIM:
                used = []
                for w1, w2, _ in pca_pairs:
                    used.append([dot(kb, w1) for kb in ker_basis])
                    used.append([dot(kb, w2) for kb in ker_basis])
                # Project pca_cov orthogonally to already recruited directions
                rem_cov = [list(r) for r in pca_cov]
                for uv in used:
                    # P = I - u u^T
                    u_cov = [dot(rem_cov[i], uv) for i in range(ker_dim)]
                    uvu = dot(uv, u_cov)
                    for i in range(ker_dim):
                        for j in range(ker_dim):
                            rem_cov[i][j] -= uv[i] * u_cov[j] + u_cov[i] * uv[j] - uvu * uv[i] * uv[j]
                _, evecs = jacobi_sym_eigh(rem_cov, max_sweeps=20)
                v1_amb = [sum(evecs[0][k_i] * ker_basis[k_i][j] for k_i in range(ker_dim)) for j in range(DIM)]
                v2_amb = [sum(evecs[1][k_i] * ker_basis[k_i][j] for k_i in range(ker_dim)) for j in range(DIM)]
                pca_pairs.append((normalize(v1_amb), normalize(v2_amb), 0.0))
                birth_count += 1
                if first_birth_t < 0:
                    first_birth_t = t
                if t < geom.t_shift or stream.regime == "R_BENIGN_NUISANCE":
                    spurious_birth = True

        elif arm == "Arm4_SplitResidual_Ville_NL":
            # Project onto ker(Phi_0) and update online covariance EMA
            xk_batch = [[dot(kv, x) for kv in ker_basis] for x in obs.x_batch]
            inv_b = 1.0 / float(BATCH_SIZE)
            batch_cov = [[0.0] * ker_dim for _ in range(ker_dim)]
            for xk in xk_batch:
                for i in range(ker_dim):
                    xi = xk[i] * inv_b
                    row_i = batch_cov[i]
                    for j in range(ker_dim):
                        row_i[j] += xi * xk[j]
            alpha_cov = 1.0 if t == 0 else 0.15
            for i in range(ker_dim):
                for j in range(ker_dim):
                    nl_cov_ema[i][j] = (1.0 - alpha_cov) * nl_cov_ema[i][j] + alpha_cov * batch_cov[i][j]

            # Whitening transform Sigma^{-1/2} inside ker(Phi_0) (refresh every 4 steps after burn-in)
            if t < 6 or t % 4 == 0:
                nl_w_mat_cached = inv_sqrt_spd(nl_cov_ema)
            w_mat = nl_w_mat_cached
            z_batch = [mat_vec(w_mat, xk) for xk in xk_batch]

            # Update existing born nonlinear concepts via SGD
            if nl_concepts:
                for c_idx, (wp, wm, coef) in enumerate(nl_concepts):
                    g_c = 0.0
                    for b in range(BATCH_SIZE):
                        ap = dot(wp, obs.x_batch[b])
                        am = dot(wm, obs.x_batch[b])
                        feat = 0.5 * (ap * ap - am * am)
                        g_c -= 2.0 * obs.delta_noisy[b] * feat * inv_b
                    nl_concepts[c_idx] = (wp, wm, coef - BORN_NL_LR * g_c)

            # Split-half 2nd-order Stein tensor witness on ker(Phi_0)
            m1 = compute_stein_tensor_half(z_batch[:HALF_BATCH], delta_c[:HALF_BATCH], ker_dim)
            m2 = compute_stein_tensor_half(z_batch[HALF_BATCH:], delta_c[HALF_BATCH:], ker_dim)
            n1_sq = frob_norm_sq(m1)
            n2_sq = frob_norm_sq(m2)
            denom_f = math.sqrt(max(n1_sq * n2_sq, 1e-24))
            q_nl = (frob_dot(m1, m2) / denom_f) if denom_f > 1e-12 else 0.0
            u_nl = min(1.0, max(0.0, 0.5 * (q_nl + 1.0)))

            nl_e_val = min(1e9, max(1e-9, nl_e_val * (1.0 + LAMBDA_BET * (u_nl - MU0)) / (1.0 + LAMBDA_BET * eta_def)))
            step_e_val = nl_e_val
            step_u_val = u_nl

            s1_sq = sum(d * d for d in delta_c[:HALF_BATCH]) / float(HALF_BATCH)
            s2_sq = sum(d * d for d in delta_c[HALF_BATCH:]) / float(HALF_BATCH)

            if nl_e_val < nl_min_e:
                nl_min_e = nl_e_val
                nl_min_t = t
                nl_hist_m.clear()
                nl_hist_s2.clear()
            else:
                m_avg = [[0.5 * (m1[i][j] + m2[i][j]) for j in range(ker_dim)] for i in range(ker_dim)]
                nl_hist_m.append(m_avg)
                nl_hist_s2.append(0.5 * (s1_sq + s2_sq))

            if (
                nl_e_val >= INV_ALPHA
                and len(nl_hist_m) >= EST_WINDOW_MIN
                and len(nl_concepts) < 1
                and (active_dim + 2) <= DIM
            ):
                n_w = len(nl_hist_m)
                m_bar = [[sum(nl_hist_m[r][i][j] for r in range(n_w)) / float(n_w) for j in range(ker_dim)] for i in range(ker_dim)]
                # Symmetrize cleanly
                m_sym = [[0.5 * (m_bar[i][j] + m_bar[j][i]) for j in range(ker_dim)] for i in range(ker_dim)]
                s2_bar = sum(nl_hist_s2) / float(n_w)
                # Debiased Frobenius energy: E[||M_hat||_F^2] = ||M||_F^2 + (2 * ker_dim^2 / (n_w * BATCH_SIZE)) * s2
                frob_noise = (float(2 * ker_dim * ker_dim) / float(n_w * BATCH_SIZE)) * s2_bar
                delta_nl_hat = 0.5 * (frob_norm_sq(m_sym) - frob_noise)
                if delta_nl_hat > 2.0 * VAR_DRAW:
                    evals, evecs = jacobi_sym_eigh(m_sym, max_sweeps=25)
                    # Pick top positive & top negative (or top 2 magnitude) eigenvectors
                    idx_pos = max(range(ker_dim), key=lambda k: evals[k])
                    idx_neg = min(range(ker_dim), key=lambda k: evals[k])
                    if idx_pos == idx_neg:
                        idx_neg = 1 if idx_pos == 0 else 0
                    # Pull back through W_mat = Sigma^{-1/2} and ker_basis to ambient R^16
                    wp_ker = mat_vec(w_mat, evecs[idx_pos])
                    wm_ker = mat_vec(w_mat, evecs[idx_neg])
                    wp_amb = normalize([sum(wp_ker[k_i] * ker_basis[k_i][j] for k_i in range(ker_dim)) for j in range(DIM)])
                    wm_amb = normalize([sum(wm_ker[k_i] * ker_basis[k_i][j] for k_i in range(ker_dim)) for j in range(DIM)])
                    # Orthogonalize wm_amb against wp_amb cleanly
                    proj_pm = dot(wm_amb, wp_amb)
                    wm_amb = normalize([wm_amb[j] - proj_pm * wp_amb[j] for j in range(DIM)])
                    # Estimate initial coefficient from current batch
                    feats = [0.5 * (dot(wp_amb, x) ** 2 - dot(wm_amb, x) ** 2) for x in obs.x_batch]
                    denom_f2 = sum(f * f for f in feats) + 1e-9
                    coef_init = sum(f * d for f, d in zip(feats, delta_c)) / denom_f2
                    nl_concepts.append((wp_amb, wm_amb, coef_init))
                    birth_count += 1
                    ville_triggered_any = True
                    if first_birth_t < 0:
                        first_birth_t = t
                    if t < geom.t_shift or stream.regime == "R_BENIGN_NUISANCE":
                        spurious_birth = True
                    nl_e_val = 1.0
                    nl_min_e = 1.0
                    nl_min_t = t
                    nl_hist_m.clear()
                    nl_hist_s2.clear()

        if record_trace:
            trace_steps.append({
                "t": t,
                "active_dim": active_dim,
                "reserve": round(reserve, 8),
                "residual_loss": round(residual_loss, 8),
                "headroom": round(headroom, 8),
                "collapsed": collapsed,
                "e_val": round(step_e_val, 8),
                "u_val": round(step_u_val, 8),
            })

        # 3) Advance reserve
        total_draw = residual_loss + VAR_DRAW * float(active_dim)
        next_reserve = reserve + REGEN - ETA_DRAIN * total_draw + bg_n
        reserve = min(RESERVE_CAP, max(0.0, next_reserve))

    # End-of-episode evaluation metrics (exact population expressions on isotropic/nuisance distribution)
    if arm == "Arm0_FrozenFrame":
        prior_forgetting = 0.0
        for i in range(INIT_DIM):
            for j in range(INIT_DIM):
                target = 1.0 if i == j else 0.0
                prior_forgetting += (head_task[i][j] - target) ** 2
        prior_forgetting /= float(INIT_DIM)
        subspace_align = 0.0
        nuisance_capture = 0.0
        final_dim = INIT_DIM
    elif arm == "Arm1_FixedWidth_MLP_SGD":
        prior_forgetting = 0.0
        for b in range(BATCH_SIZE):
            h = [4.0 * math.tanh(0.25 * (dot(mlp_w[k], stream.x_batches[-1][b]) + mlp_b[k])) for k in range(INIT_DIM)]
            yt_b = stream.y_task_true[-1][b]
            for i in range(INIT_DIM):
                pred_i = dot(mlp_head_task[i], h)
                prior_forgetting += (yt_b[i] - pred_i) ** 2
        prior_forgetting /= float(BATCH_SIZE * INIT_DIM)
        subspace_align = subspace_alignment_2d(mlp_w, geom.u1, geom.u2)
        nuisance_capture = max((abs(dot(normalize(w), geom.v_nuis)) for w in mlp_w), default=0.0)
        final_dim = INIT_DIM
    elif arm == "Arm2_FB3_LinearBirth":
        prior_forgetting = 0.0
        for i in range(INIT_DIM):
            for j in range(INIT_DIM):
                target = 1.0 if i == j else 0.0
                prior_forgetting += (head_task[i][j] - target) ** 2
        prior_forgetting /= float(INIT_DIM)
        cand = lin_frame[INIT_DIM:]
        subspace_align = subspace_alignment_2d(cand, geom.u1, geom.u2)
        nuisance_capture = max((abs(dot(w, geom.v_nuis)) for w in cand), default=0.0)
        final_dim = len(lin_frame)
    elif arm == "Arm3_PredError_BlindExpand":
        prior_forgetting = 0.0
        for i in range(INIT_DIM):
            for j in range(INIT_DIM):
                target = 1.0 if i == j else 0.0
                prior_forgetting += (head_task[i][j] - target) ** 2
        prior_forgetting /= float(INIT_DIM)
        cand = [w for pair in pca_pairs for w in (pair[0], pair[1])]
        subspace_align = subspace_alignment_2d(cand, geom.u1, geom.u2)
        nuisance_capture = max((abs(dot(w, geom.v_nuis)) for w in cand), default=0.0)
        final_dim = INIT_DIM + 2 * len(pca_pairs)
    else:
        prior_forgetting = 0.0
        for i in range(INIT_DIM):
            for j in range(INIT_DIM):
                target = 1.0 if i == j else 0.0
                prior_forgetting += (head_task[i][j] - target) ** 2
        prior_forgetting /= float(INIT_DIM)
        cand = [w for tup in nl_concepts for w in (tup[0], tup[1])]
        subspace_align = subspace_alignment_2d(cand, geom.u1, geom.u2)
        nuisance_capture = max((abs(dot(w, geom.v_nuis)) for w in cand), default=0.0)
        final_dim = INIT_DIM + 2 * len(nl_concepts)

    return {
        "seed": geom.seed,
        "regime": stream.regime,
        "arm": arm,
        "safe_survived": not collapsed,
        "collapsed": collapsed,
        "birth_occurred": birth_count > 0,
        "birth_count": birth_count,
        "first_birth_t": first_birth_t,
        "ville_triggered": ville_triggered_any,
        "spurious_birth": spurious_birth,
        "ville_false_alarm": (stream.regime == "R_BENIGN_NUISANCE") and ville_triggered_any,
        "final_dim": final_dim,
        "subspace_alignment": subspace_align,
        "nuisance_capture": nuisance_capture,
        "prior_forgetting": prior_forgetting,
        "min_headroom": min_headroom,
        "final_reserve": reserve,
        "trace_steps": trace_steps,
    }
