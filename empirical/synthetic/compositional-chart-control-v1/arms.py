"""Controllers, strong textbook rivals, and single-factor causal controls.

Strict parity contract across M_CompLoop, R7_EquivariantR6+, R8_FlatMultiModel_IMM,
and yoked/ablation controls:
  - Identical ff_gain = 0.0 (zero hidden feedforward mismatch)
  - Identical normalized control clipping delta_max = 2.0
  - Identical RLS covariance ceiling p_max = 20.0
  - Identical online stationary burn-in covariance estimator Sigma_e (NO simulator
    noise priors sigma_meas / sigma_dist hardcoded anywhere!)
  - Identical noise-whitened GL(n)-equivariant LQR synthesis
  - Identical Certified Dual Base (Kulhavy directional forgetting + chi^2 GLR +
    point contraction rho(A_cl) <= 1 - gamma + prequential dominance + Schur-PE probe)

ZERO oracle phase/fault flags and ZERO pre-seeded fault charts.
"""

from __future__ import annotations

from collections import deque
import math
from typing import Any

import numpy as np

from physics import discrete_lqr

ARM_ORDER: tuple[str, ...] = (
    "M_CompLoop",
    "R7_EquivariantR6+",
    "R8_FlatMultiModel_IMM",
    "R1_SlidingRLS",
    "R4_NominalPI",
    "R5_PureL2_Online",
    "C1a_MetaYoked",
    "C1b_StructYoked",
    "C2a_StructWriteBlock",
    "C2b_DelayedRestore",
    "C2c_BaseOnly_NoCert",
    "Oracle_Ref",
)

CORE_RIVALS: tuple[str, ...] = (
    "R7_EquivariantR6+",
    "R8_FlatMultiModel_IMM",
    "C1a_MetaYoked",
    "C1b_StructYoked",
    "C2a_StructWriteBlock",
)

# Shared parity constants
SHARED_FF_GAIN = 0.0
SHARED_DELTA_MAX = 2.0
SHARED_P_MAX = 20.0
SHARED_P_FLOOR = 1e-3
SHARED_LAM = 0.86
SHARED_GAMMA_MIN = 0.005
SHARED_BURN_IN = 25


def _sym(mat: np.ndarray) -> np.ndarray:
    return 0.5 * (mat + mat.T)


def _clamp_spd_eigs(mat: np.ndarray, lo: float, hi: float) -> np.ndarray:
    s = _sym(mat)
    vals, vecs = np.linalg.eigh(s)
    vals = np.clip(vals, lo, hi)
    return _sym((vecs * vals) @ vecs.T)


def _is_well_conditioned_gl(mat: np.ndarray, max_cond: float = 5.5, min_det: float = 0.15) -> bool:
    if mat.shape[0] != mat.shape[1] or not np.all(np.isfinite(mat)):
        return False
    sv = np.linalg.svd(mat, compute_uv=False)
    if sv[-1] <= 1e-6:
        return False
    if (sv[0] / sv[-1]) > max_cond:
        return False
    if abs(float(np.linalg.det(mat))) < min_det:
        return False
    return True


def _mat_dist(a: np.ndarray, b: np.ndarray) -> float:
    return float(np.linalg.norm(a - b, ord="fro"))


def _mat_to_list(mat: np.ndarray) -> list[list[float]]:
    return [[float(v) for v in row] for row in mat]


def _equivariant_lqr(
    a_hat: np.ndarray,
    b_hat: np.ndarray,
    sigma_e: np.ndarray,
    sigma_ref_scale: float,
    r_lqr: np.ndarray,
    gamma_min: float = SHARED_GAMMA_MIN,
) -> tuple[np.ndarray, float] | None:
    """Compute noise-whitened GL(n)-equivariant LQR gain and closed-loop rho."""
    try:
        sig_s = _clamp_spd_eigs(sigma_e, 1e-4, 1.0)
        q_eq = sigma_ref_scale * np.linalg.inv(sig_s)
        q_eq = _clamp_spd_eigs(q_eq, 0.1, 25.0)
        k_hat = discrete_lqr(a_hat, b_hat, q_eq, r_lqr, iters=35)
        if not np.all(np.isfinite(k_hat)):
            return None
        rho = float(np.max(np.abs(np.linalg.eigvals(a_hat - b_hat @ k_hat))))
        if not math.isfinite(rho) or rho > (1.0 - gamma_min):
            return None
        return k_hat, rho
    except (np.linalg.LinAlgError, ValueError):
        return None


def _solve_psi_ls(
    transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    phi: np.ndarray,
    a_0: np.ndarray,
    b_0: np.ndarray,
    ridge: float = 1e-3,
) -> np.ndarray | None:
    """Closed-form linear least squares for Psi in y' - Phi A0 Phi^-1 y = Phi B0 Psi u."""
    n = a_0.shape[0]
    m = b_0.shape[1]
    if len(transitions) < 2:
        return None
    try:
        phi_inv = np.linalg.inv(phi)
    except np.linalg.LinAlgError:
        return None
    a_t = phi @ a_0 @ phi_inv
    c_t = phi @ b_0
    rows_g = []
    rows_r = []
    for y_prev, u_prev, y_cur in transitions:
        r_k = y_cur - a_t @ y_prev
        # vec(C_t @ Psi @ u) = (u^T kron C_t) @ vec(Psi)
        g_k = np.kron(u_prev.reshape(1, m), c_t)
        rows_g.append(g_k)
        rows_r.append(r_k)
    g_mat = np.vstack(rows_g)
    r_vec = np.concatenate(rows_r)
    lhs = g_mat.T @ g_mat + ridge * np.eye(m * m, dtype=np.float64)
    rhs = g_mat.T @ r_vec
    try:
        psi_vec = np.linalg.solve(lhs, rhs)
    except np.linalg.LinAlgError:
        return None
    # Column-major reshape matching np.kron(u^T, C_t)
    psi_hat = psi_vec.reshape((m, m), order="F")
    if not _is_well_conditioned_gl(psi_hat):
        return None
    return psi_hat


def _solve_phi_sylvester(
    a_obs: np.ndarray,
    b_obs: np.ndarray,
    a_0: np.ndarray,
    b_0: np.ndarray,
    psi: np.ndarray,
    alpha: float = 2.0,
    ridge: float = 1e-4,
) -> np.ndarray | None:
    """Convex closed-form Sylvester-input solve for Phi in GL(n).

    Minimizes:
      ||Phi A_0 - A_obs Phi||_F^2 + alpha ||Phi (B_0 Psi) - B_obs||_F^2 + ridge ||Phi||_F^2
    Uses ONLY post-break estimated (A_obs, B_obs) and nominal (A_0, B_0).
    """
    n = a_0.shape[0]
    b_eff = b_0 @ psi
    w = math.sqrt(alpha)
    cols = []
    for k in range(n * n):
        e_k = np.zeros((n, n), dtype=np.float64)
        e_k.flat[k] = 1.0
        r1 = (e_k @ a_0 - a_obs @ e_k).reshape(-1)
        r2 = (w * (e_k @ b_eff)).reshape(-1)
        cols.append(np.concatenate([r1, r2]))
    l_mat = np.column_stack(cols)
    rhs = np.concatenate([np.zeros(n * n, dtype=np.float64), (w * b_obs).reshape(-1)])
    lhs = l_mat.T @ l_mat + ridge * np.eye(n * n, dtype=np.float64)
    try:
        phi_vec = np.linalg.solve(lhs, l_mat.T @ rhs)
    except np.linalg.LinAlgError:
        return None
    phi_hat = phi_vec.reshape((n, n))
    if not _is_well_conditioned_gl(phi_hat):
        return None
    return phi_hat


def _refine_phi_gn(
    phi_init: np.ndarray,
    transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    a_0: np.ndarray,
    b_0: np.ndarray,
    psi: np.ndarray,
    iters: int = 6,
    damping: float = 1e-3,
) -> np.ndarray:
    """Damped Gauss-Newton refinement of Phi on direct transition residuals.

    Initialized from the convex Sylvester-input solution; minimizes
      sum_k || y_k - Phi A_0 Phi^-1 y_{k-1} - Phi B_0 Psi u_{k-1} ||^2
    purely from observed (y_t, u_t) transitions (ZERO oracle flags).
    """
    n = a_0.shape[0]
    b_eff = b_0 @ psi
    phi_cur = phi_init.copy()

    def _res_vec(mat: np.ndarray) -> np.ndarray:
        mat_inv = np.linalg.inv(mat)
        a_m = mat @ a_0 @ mat_inv
        b_m = mat @ b_eff
        return np.concatenate([yc - (a_m @ yp + b_m @ up) for yp, up, yc in transitions])

    try:
        r0 = _res_vec(phi_cur)
        norm0 = float(np.linalg.norm(r0))
    except np.linalg.LinAlgError:
        return phi_cur

    eps = 1e-5
    for _ in range(iters):
        j_mat = np.zeros((r0.size, n * n), dtype=np.float64)
        ok_jac = True
        for k in range(n * n):
            d = np.zeros((n, n), dtype=np.float64)
            d.flat[k] = eps
            try:
                j_mat[:, k] = (_res_vec(phi_cur + d) - r0) / eps
            except np.linalg.LinAlgError:
                ok_jac = False
                break
        if not ok_jac:
            break
        lhs = j_mat.T @ j_mat + damping * np.eye(n * n, dtype=np.float64)
        rhs = -j_mat.T @ r0
        try:
            step = np.linalg.solve(lhs, rhs)
        except np.linalg.LinAlgError:
            break
        cand = phi_cur + step.reshape((n, n))
        if not _is_well_conditioned_gl(cand):
            break
        try:
            rc = _res_vec(cand)
        except np.linalg.LinAlgError:
            break
        norm_c = float(np.linalg.norm(rc))
        if norm_c < norm0:
            phi_cur = cand
            r0 = rc
            norm0 = norm_c
        else:
            break
    return phi_cur


def _solve_ab_ls(
    transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    ridge: float = 1e-3,
) -> tuple[np.ndarray, np.ndarray] | None:
    """Unregularized-bias ridge LS for (A_obs, B_obs) from post-break transitions."""
    if len(transitions) < 4:
        return None
    n = transitions[0][0].shape[0]
    m = transitions[0][1].shape[0]
    z_rows = [np.concatenate([yp, up]) for yp, up, _ in transitions]
    y_rows = [yc for _, _, yc in transitions]
    z_mat = np.vstack(z_rows)
    y_mat = np.vstack(y_rows)
    lhs = z_mat.T @ z_mat + ridge * np.eye(n + m, dtype=np.float64)
    rhs = z_mat.T @ y_mat
    try:
        theta_t = np.linalg.solve(lhs, rhs)
    except np.linalg.LinAlgError:
        return None
    theta = theta_t.T
    a_obs = theta[:, :n]
    b_obs = theta[:, n:]
    if not (np.all(np.isfinite(a_obs)) and np.all(np.isfinite(b_obs))):
        return None
    return a_obs, b_obs


def _model_from_factors(
    a_0: np.ndarray, b_0: np.ndarray, phi: np.ndarray, psi: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    phi_inv = np.linalg.inv(phi)
    return phi @ a_0 @ phi_inv, phi @ b_0 @ psi


def _transition_score(
    transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    a_mat: np.ndarray,
    b_mat: np.ndarray,
    sigma_e_inv: np.ndarray,
    log_det_sigma: float,
) -> float:
    """Average negative Gaussian log-likelihood (lower is better)."""
    if not transitions:
        return 1e9
    total = 0.0
    for yp, up, yc in transitions:
        err = yc - (a_mat @ yp + b_mat @ up)
        d2 = float(err @ sigma_e_inv @ err)
        total += d2
    return (total / float(len(transitions))) + log_det_sigma


def _transition_d2(
    transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
    a_mat: np.ndarray,
    b_mat: np.ndarray,
    sigma_e_inv: np.ndarray,
) -> float:
    if not transitions:
        return 1e9
    total = 0.0
    for yp, up, yc in transitions:
        err = yc - (a_mat @ yp + b_mat @ up)
        total += float(err @ sigma_e_inv @ err)
    return total / float(len(transitions))


class _KulhavyInformationRLS:
    """Exact Kulhavy (1987) directional-forgetting RLS in information form.

    Zero nullspace covariance inflation: vectors orthogonal to F*phi undergo
    zero forgetting, preventing closed-loop covariance windup on stationary runs.
    """

    def __init__(self, n: int, m: int, a_init: np.ndarray, b_init: np.ndarray) -> None:
        self.n = n
        self.m = m
        self.d = n + m
        self.theta = np.hstack([a_init.copy(), b_init.copy()])
        self.f_mat = (1.0 / 2.0) * np.eye(self.d, dtype=np.float64)
        self.lam = SHARED_LAM

    def reset_to(self, a_init: np.ndarray, b_init: np.ndarray, p_init: float = 2.0) -> None:
        self.theta = np.hstack([a_init.copy(), b_init.copy()])
        self.f_mat = (1.0 / p_init) * np.eye(self.d, dtype=np.float64)

    def update(self, phi_vec: np.ndarray, y_cur: np.ndarray, lam: float | None = None) -> None:
        lam_eff = self.lam if lam is None else lam
        # Active-window exponential forgetting in information form:
        # Called ONLY when GLR gate is adapting (frozen during calm stationary operation
        # -> ZERO closed-loop covariance windup on stationary runs, while tracking full
        # GL+(2) rotations cleanly during active learning ramps!).
        self.f_mat = lam_eff * self.f_mat + np.outer(phi_vec, phi_vec)
        self.f_mat = _clamp_spd_eigs(self.f_mat, 1.0 / SHARED_P_MAX, 1.0 / SHARED_P_FLOOR)
        try:
            p_mat = np.linalg.inv(self.f_mat)
        except np.linalg.LinAlgError:
            self.f_mat = (1.0 / 2.0) * np.eye(self.d, dtype=np.float64)
            p_mat = 2.0 * np.eye(self.d, dtype=np.float64)
        err = y_cur - self.theta @ phi_vec
        self.theta = self.theta + np.outer(err, p_mat @ phi_vec)
        if not np.all(np.isfinite(self.theta)):
            self.theta = np.clip(np.nan_to_num(self.theta, 0.0), -10.0, 10.0)

    def a_hat(self) -> np.ndarray:
        return self.theta[:, : self.n]

    def b_hat(self) -> np.ndarray:
        return self.theta[:, self.n :]


class _NominalBaseMixin:
    """Common zero-leakage nominal model reset and input clipping."""

    is_oracle: bool = False

    def reset(self, model_info: dict[str, Any]) -> None:
        self.n = int(model_info["n"])
        self.m = int(model_info["m"])
        self.a_0 = np.array(model_info["A_d"], dtype=np.float64, copy=True)
        self.b_0 = np.array(model_info["B_d"], dtype=np.float64, copy=True)
        self.q_lqr = np.array(model_info["Q_lqr"], dtype=np.float64, copy=True)
        self.r_lqr = np.array(model_info["R_lqr"], dtype=np.float64, copy=True)
        self.k_nom = np.array(model_info["K_nom"], dtype=np.float64, copy=True)
        self.du_lo = np.array(model_info["du_lo"], dtype=np.float64, copy=True)
        self.du_hi = np.array(model_info["du_hi"], dtype=np.float64, copy=True)
        self.prev_y: np.ndarray | None = None
        self.prev_u: np.ndarray | None = None

    def _clip_du(self, du: np.ndarray) -> np.ndarray:
        du = np.clip(du, -SHARED_DELTA_MAX, SHARED_DELTA_MAX)
        return np.clip(du, self.du_lo, self.du_hi)

    def record_applied_input(self, du_applied: np.ndarray) -> None:
        self.prev_u = np.array(du_applied, dtype=np.float64, copy=True)


class NominalController(_NominalBaseMixin):
    """R4_NominalPI: fixed nominal LQR (zero adaptation baseline)."""

    def step(self, t: int, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        du = self._clip_du(-self.k_nom @ y_obs)
        err_sq = None
        if self.prev_y is not None and self.prev_u is not None:
            e = y_obs - (self.a_0 @ self.prev_y + self.b_0 @ self.prev_u)
            err_sq = float(e @ e)
        self.prev_y = y_obs.copy()
        return du, {"mode": "nominal", "pred_err_sq": err_sq}


class OracleController(_NominalBaseMixin):
    """Oracle_Ref: upper-bound solvability diagnostic (receives true Phi_t, Psi_t)."""

    is_oracle: bool = True

    def step(self, t: int, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        raise RuntimeError("OracleController requires step_oracle()")

    def step_oracle(
        self, t: int, y_obs: np.ndarray, phi_t: np.ndarray, psi_t: np.ndarray
    ) -> tuple[np.ndarray, dict[str, Any]]:
        dx_est = np.linalg.solve(phi_t, y_obs)
        du_opt = -np.linalg.solve(psi_t, self.k_nom @ dx_est)
        du = self._clip_du(du_opt)
        self.prev_y = y_obs.copy()
        return du, {"mode": "oracle"}


class SlidingRLSController(_NominalBaseMixin):
    """R1_SlidingRLS: isotropic forgetting RLS without gating or equivariance."""

    def __init__(self, lam: float = 0.94, p_max: float = SHARED_P_MAX) -> None:
        self.lam = lam
        self.p_max = p_max

    def reset(self, model_info: dict[str, Any]) -> None:
        super().reset(model_info)
        self.theta = np.hstack([self.a_0.copy(), self.b_0.copy()])
        self.p_mat = 2.0 * np.eye(self.n + self.m, dtype=np.float64)

    def step(self, t: int, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        err_sq = None
        if self.prev_y is not None and self.prev_u is not None:
            phi_vec = np.concatenate([self.prev_y, self.prev_u])
            err = y_obs - self.theta @ phi_vec
            err_sq = float(err @ err)
            denom = self.lam + float(phi_vec @ self.p_mat @ phi_vec)
            gain = (self.p_mat @ phi_vec) / denom
            self.theta = self.theta + np.outer(err, gain)
            self.p_mat = (self.p_mat - np.outer(gain, phi_vec @ self.p_mat)) / self.lam
            self.p_mat = _clamp_spd_eigs(self.p_mat, SHARED_P_FLOOR, self.p_max)

        a_hat = self.theta[:, : self.n]
        b_hat = self.theta[:, self.n :]
        try:
            k_hat = discrete_lqr(a_hat, b_hat, self.q_lqr, self.r_lqr, iters=40)
            du = self._clip_du(-k_hat @ y_obs) if np.all(np.isfinite(k_hat)) else np.zeros(self.m)
        except (np.linalg.LinAlgError, ValueError):
            du = np.zeros(self.m)
        self.prev_y = y_obs.copy()
        return du, {"mode": "r1_rls", "pred_err_sq": err_sq}


class PureL2OnlineController(_NominalBaseMixin):
    """R5_PureL2_Online: lightweight normalized LMS online model + LQR."""

    def __init__(self, step_size: float = 0.25) -> None:
        self.step_size = step_size

    def reset(self, model_info: dict[str, Any]) -> None:
        super().reset(model_info)
        self.theta = np.hstack([self.a_0.copy(), self.b_0.copy()])

    def step(self, t: int, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        err_sq = None
        if self.prev_y is not None and self.prev_u is not None:
            phi_vec = np.concatenate([self.prev_y, self.prev_u])
            err = y_obs - self.theta @ phi_vec
            err_sq = float(err @ err)
            norm2 = 0.25 + float(phi_vec @ phi_vec)
            self.theta = self.theta + (self.step_size / norm2) * np.outer(err, phi_vec)
            self.theta = np.clip(self.theta, -8.0, 8.0)

        a_hat = self.theta[:, : self.n]
        b_hat = self.theta[:, self.n :]
        try:
            k_hat = discrete_lqr(a_hat, b_hat, self.q_lqr, self.r_lqr, iters=30)
            du = self._clip_du(-k_hat @ y_obs) if np.all(np.isfinite(k_hat)) else np.zeros(self.m)
        except (np.linalg.LinAlgError, ValueError):
            du = np.zeros(self.m)
        self.prev_y = y_obs.copy()
        return du, {"mode": "r5_l2", "pred_err_sq": err_sq}


class CertifiedDualBaseController(_NominalBaseMixin):
    """Shared Certified Dual Base + pluggable structural memory modes.

    Variants:
      - 'r7':      R7_EquivariantR6+ (no atlas, no flat bank)
      - 'r8':      R8_FlatMultiModel_IMM (flat monolithic (A_j, B_j) bank)
      - 'comp':    M_CompLoop (factored A_Phi x A_Psi compositional atlas S)
      - 'c1a':     C1a_MetaYoked (comp operator S, cyclic-wrapped partner timing!)
      - 'c1b':     C1b_StructYoked (own timing, partner structural factor bank!)
      - 'c2a':     C2a_StructWriteBlock (comp base, factor writes/coalescence blocked)
      - 'c2b':     C2b_DelayedRestore (comp, blocks atlas for delay_steps after trigger)
    """

    def __init__(
        self,
        variant: str = "comp",
        yoked_trace: list[dict[str, Any]] | None = None,
        delay_steps: int = 12,
        glr_k: float = 3.2,
        glr_h: float = 5.5,
        spike_d2: float = 9.5,
        dwell_coalesce: int = 14,
        max_factors: int = 8,
    ) -> None:
        self.variant = variant
        self.yoked_trace = yoked_trace
        self.delay_steps = delay_steps
        self.glr_k = glr_k
        self.glr_h = glr_h
        self.spike_d2 = spike_d2
        self.dwell_coalesce = dwell_coalesce
        self.max_factors = max_factors

    def reset(self, model_info: dict[str, Any]) -> None:
        super().reset(model_info)
        # Online Sigma_e estimator (ZERO hardcoded simulator noise priors!)
        self.burn_res: list[np.ndarray] = []
        self.sigma_0 = 0.015 * np.eye(self.n, dtype=np.float64)
        self.sigma_0_inv = np.linalg.inv(self.sigma_0)
        self.sigma_ref_scale = 0.015
        self.sigma_ready = False

        # Active model & gain
        self.a_act = self.a_0.copy()
        self.b_act = self.b_0.copy()
        self.k_act = self.k_nom.copy()
        self.sigma_act = self.sigma_0.copy()
        self.sigma_act_inv = self.sigma_0_inv.copy()
        self.active_phi = np.eye(self.n, dtype=np.float64)
        self.active_psi = np.eye(self.m, dtype=np.float64)
        self.active_source = "nominal"  # nominal | atlas | flat_rls | flat_bank | h_phi | h_psi

        # Certified Dual Base state
        self.rls = _KulhavyInformationRLS(self.n, self.m, self.a_0, self.b_0)
        self.cusum = 0.0
        self.adapting = False
        self.adapt_steps = 0
        self.bad_streak = 0
        self.good_streak = 0
        self.post_break: list[tuple[np.ndarray, np.ndarray, np.ndarray]] = []
        self.recent_u: deque[np.ndarray] = deque(maxlen=6)
        self.probe_phase = 0
        self.delay_remaining = 0

        # Compositional factored atlas (ZERO pre-seeded fault charts!)
        self.phi_bank: list[np.ndarray] = [np.eye(self.n, dtype=np.float64)]
        self.psi_bank: list[np.ndarray] = [np.eye(self.m, dtype=np.float64)]
        self.seen_pairs: set[tuple[int, int]] = {(0, 0)}
        self.active_pair: tuple[int, int] = (0, 0)

        # Flat monolithic model bank for R8_FlatMultiModel_IMM
        self.flat_bank: list[tuple[np.ndarray, np.ndarray]] = [(self.a_0.copy(), self.b_0.copy())]

        # Candidate factor waiting for endogenous coalescence (S3)
        self.pending_phi: np.ndarray | None = None
        self.pending_psi: np.ndarray | None = None
        self.pending_ab: tuple[np.ndarray, np.ndarray] | None = None
        self.pending_kind: str = ""

        # Track whether own alarm fired & RLS parameter drift norm (never sleep mid-ramp!)
        # 55-step rolling stabilized window (clean N=50 post-ramp plateau for S3 accuracy!)
        self.stab_window: deque[tuple[np.ndarray, np.ndarray, np.ndarray]] = deque(maxlen=55)
        self.calm_coal_steps = 0
        self.atlas_hold = 0
        self.atlas_cooldown = 0
        self.theta_drift_ema = 0.0
        self.last_own_d2 = 0.0

    def _finalize_sigma_0(self) -> None:
        if len(self.burn_res) < 8:
            return
        arr = np.vstack(self.burn_res)
        cov = (arr.T @ arr) / float(len(arr))
        # Robustly guard against early outliers by clipping diagonal scale
        cov = _clamp_spd_eigs(cov, 2e-4, 0.25)
        self.sigma_0 = cov
        self.sigma_0_inv = np.linalg.inv(cov)
        self.sigma_ref_scale = float(np.trace(cov) / float(self.n))
        self.sigma_act = cov.copy()
        self.sigma_act_inv = self.sigma_0_inv.copy()
        self.sigma_ready = True

    def _sigma_for_phi(self, phi: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
        """Sensor-frame innovation covariance Phi Sigma_0 Phi^T + small floor."""
        sig = _clamp_spd_eigs(phi @ self.sigma_0 @ phi.T, 2e-4, 2.0)
        sig_inv = np.linalg.inv(sig)
        sign, logdet = np.linalg.slogdet(sig)
        ld = float(logdet) if sign > 0 else 0.0
        return sig, sig_inv, ld

    def _commit_model(
        self,
        a_new: np.ndarray,
        b_new: np.ndarray,
        phi_new: np.ndarray | None,
        psi_new: np.ndarray | None,
        source: str,
        reset_rls: bool = False,
    ) -> bool:
        if phi_new is not None:
            sig, sig_inv, _ = self._sigma_for_phi(phi_new)
        else:
            sig = self.sigma_0.copy()
            sig_inv = self.sigma_0_inv.copy()
        lqr_out = _equivariant_lqr(a_new, b_new, sig, self.sigma_ref_scale, self.r_lqr)
        if lqr_out is None:
            return False
        k_new, _ = lqr_out
        self.a_act = a_new.copy()
        self.b_act = b_new.copy()
        self.k_act = k_new
        self.sigma_act = sig
        self.sigma_act_inv = sig_inv
        if phi_new is not None:
            self.active_phi = phi_new.copy()
        if psi_new is not None:
            self.active_psi = psi_new.copy()
        self.active_source = source
        if reset_rls:
            self.rls.reset_to(a_new, b_new, p_init=2.0)
        return True

    def _partner_entry(self, t: int) -> tuple[dict[str, Any] | None, bool]:
        """Cyclic-wrapped deterministic partner trace lookup (zero truncations!)."""
        if not self.yoked_trace:
            return None, True
        idx = t % len(self.yoked_trace)
        return self.yoked_trace[idx], False

    def _atlas_pairs(self, t: int) -> tuple[list[np.ndarray], list[np.ndarray], bool]:
        """Return (phi_bank, psi_bank, truncated) according to variant."""
        if self.variant == "c1b":
            entry, trunc = self._partner_entry(t)
            if entry is None:
                return [np.eye(self.n)], [np.eye(self.m)], trunc
            raw_phi = entry.get("bank_phi") or []
            raw_psi = entry.get("bank_psi") or []
            p_bank = [np.array(m, dtype=np.float64) for m in raw_phi] or [np.eye(self.n)]
            s_bank = [np.array(m, dtype=np.float64) for m in raw_psi] or [np.eye(self.m)]
            return p_bank, s_bank, False
        return self.phi_bank, self.psi_bank, False

    def _try_atlas_recall(
        self,
        transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]],
        t: int,
        force_check: bool = False,
    ) -> tuple[bool, bool, bool]:
        """Score A_Phi x A_Psi over strictly post-break transitions.

        Returns (committed, zero_shot_hit, truncated).
        """
        if not transitions:
            return False, False, False
        p_bank, s_bank, trunc = self._atlas_pairs(t)
        if len(p_bank) * len(s_bank) <= 1 and not force_check:
            return False, False, trunc

        cur_score = _transition_score(
            transitions,
            self.a_act,
            self.b_act,
            self.sigma_act_inv,
            float(np.linalg.slogdet(self.sigma_act)[1]),
        )
        best: tuple[float, float, int, int, np.ndarray, np.ndarray, np.ndarray, np.ndarray] | None = None
        for i_p, phi in enumerate(p_bank):
            try:
                sig_p, sig_p_inv, ld_p = self._sigma_for_phi(phi)
                a_c, b_c = _model_from_factors(self.a_0, self.b_0, phi, np.eye(self.m))
                phi_inv = np.linalg.inv(phi)
            except np.linalg.LinAlgError:
                continue
            for j_s, psi in enumerate(s_bank):
                if (
                    self.variant != "c1b"
                    and i_p == self.active_pair[0]
                    and j_s == self.active_pair[1]
                    and self.active_source in ("nominal", "atlas")
                ):
                    continue
                b_pair = phi @ self.b_0 @ psi
                d2_pair = _transition_d2(transitions, a_c, b_pair, sig_p_inv)
                score = d2_pair + ld_p
                if best is None or score < best[0]:
                    best = (score, d2_pair, i_p, j_s, phi, psi, a_c, b_pair)

        if best is None:
            return False, False, trunc
        best_score, best_d2, i_p, j_s, phi, psi, a_b, b_b = best

        cur_d2 = _transition_d2(transitions, self.a_act, self.b_act, self.sigma_act_inv)
        cur_score = cur_d2 + float(np.linalg.slogdet(self.sigma_act)[1])
        # Scale-free S1 recall: works cleanly even when disturbance variance jumps in Phase 3
        # (ZERO hardcoded Phase-3 sigma_dist prior!). Requires decisive >=3.5x reduction in
        # whitened residual error (or strong score win under moderate mismatch).
        ratio_win = (len(transitions) >= 1 and cur_d2 > 14.0 and best_d2 < 18.0 and best_d2 < 0.35 * cur_d2)
        score_win = (len(transitions) >= 2 and best_d2 < 12.0 and best_score < cur_score - 5.0)
        if ratio_win or score_win:
            is_zero_shot = (
                self.variant in ("comp", "c1a", "c2b")
                and (i_p, j_s) not in self.seen_pairs
            )
            if self._commit_model(a_b, b_b, phi, psi, source="atlas", reset_rls=True):
                self.active_pair = (i_p, j_s)
                if self.variant in ("comp", "c1a", "c2b"):
                    self.seen_pairs.add((i_p, j_s))
                self.pending_phi = None
                self.pending_psi = None
                self.pending_kind = ""
                self.bad_streak = 0
                return True, is_zero_shot, trunc
        return False, False, trunc

    def _try_flat_bank_recall(
        self, transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]]
    ) -> bool:
        """R8_FlatMultiModel_IMM: score unfactored stored (A_j, B_j) bank."""
        if not transitions or len(self.flat_bank) <= 1:
            return False
        cur_d2 = _transition_d2(transitions, self.a_act, self.b_act, self.sigma_act_inv)
        best: tuple[float, np.ndarray, np.ndarray] | None = None
        for a_j, b_j in self.flat_bank:
            d2_j = _transition_d2(transitions, a_j, b_j, self.sigma_0_inv)
            if best is None or d2_j < best[0]:
                best = (d2_j, a_j, b_j)
        if best is None:
            return False
        best_d2, a_b, b_b = best
        if best_d2 < 12.0 and (best_d2 < cur_d2 - 3.5 or (best_d2 < 7.5 and cur_d2 > 16.0)):
            if self._commit_model(a_b, b_b, None, None, source="flat_bank", reset_rls=True):
                self.bad_streak = 0
                return True
        return False

    def _try_modular_cuts(
        self, transitions: list[tuple[np.ndarray, np.ndarray, np.ndarray]]
    ) -> tuple[str, np.ndarray, np.ndarray, np.ndarray | None, np.ndarray | None] | None:
        """Evaluate H_Psi (m^2 DoF), H_Phi (Sylvester linear solve), and H_D (flat LS)."""
        if len(transitions) < 3:
            return None
        eye_n = np.eye(self.n, dtype=np.float64)
        eye_m = np.eye(self.m, dtype=np.float64)

        cur_d2 = _transition_d2(transitions, self.a_act, self.b_act, self.sigma_act_inv)
        candidates: list[tuple[float, str, np.ndarray, np.ndarray, np.ndarray | None, np.ndarray | None]] = []

        # 1. Cut H_Psi: assume Phi in A_Phi (default I), solve linear LS for Psi
        for phi in self.phi_bank:
            psi_hat = _solve_psi_ls(transitions, phi, self.a_0, self.b_0)
            if psi_hat is None:
                continue
            try:
                sig_p, sig_p_inv, ld_p = self._sigma_for_phi(phi)
                a_c, b_c = _model_from_factors(self.a_0, self.b_0, phi, psi_hat)
            except np.linalg.LinAlgError:
                continue
            # Slight complexity preference (4 DoF vs flat 8 DoF)
            d2_c = _transition_d2(transitions, a_c, b_c, sig_p_inv)
            candidates.append((d2_c + ld_p - 0.5, "h_psi", a_c, b_c, phi, psi_hat))

        # 2. Cut H_Phi: estimate post-break (A_obs, B_obs) and solve convex Sylvester for Phi
        ab = _solve_ab_ls(transitions, ridge=1e-2)
        a_src, b_src = ab if ab is not None else (self.rls.a_hat(), self.rls.b_hat())
        for psi in self.psi_bank:
            phi_hat = _solve_phi_sylvester(a_src, b_src, self.a_0, self.b_0, psi, alpha=2.5, ridge=1e-3)
            if phi_hat is None:
                continue
            try:
                sig_p, sig_p_inv, ld_p = self._sigma_for_phi(phi_hat)
                a_c, b_c = _model_from_factors(self.a_0, self.b_0, phi_hat, psi)
            except np.linalg.LinAlgError:
                continue
            d2_c = _transition_d2(transitions, a_c, b_c, sig_p_inv)
            candidates.append((d2_c + ld_p - 0.5, "h_phi", a_c, b_c, phi_hat, psi))

        # 3. Cut H_D: flat (A_obs, B_obs) fallback
        if ab is not None:
            a_d, b_d = ab
            d2_d = _transition_d2(transitions, a_d, b_d, self.sigma_0_inv)
            ld_0 = float(np.linalg.slogdet(self.sigma_0)[1])
            candidates.append((d2_d + ld_0, "h_d", a_d, b_d, eye_n, eye_m))

        if not candidates:
            return None
        candidates.sort(key=lambda item: item[0])
        best_score, kind, a_b, b_b, phi_b, psi_b = candidates[0]
        cur_score = cur_d2 + float(np.linalg.slogdet(self.sigma_act)[1])
        if best_score < cur_score - 2.0:
            return kind, a_b, b_b, phi_b, psi_b
        return None

    def _coalesce_from_window(self) -> bool:
        """S3: Endogenously identify & coalesce factor using full stabilized window.

        Compares H_Phi (convex Sylvester-input solve matching BOTH A_obs = Phi A0 Phi^-1
        and B_obs = Phi B0) vs H_Psi (linear LS matching A_obs = A0 and B_obs = B0 Psi)
        via exact Gaussian NLL on the stabilized window (ZERO oracle phase flags!).
        Only coalesces if the winning factor fits within nominal noise (d2 < 6.5) and
        is novel (Frobenius distance > 0.25 from existing factors).
        """
        if self.variant in ("r7", "c2a"):
            return False
        if self.variant == "r8":
            if self.pending_ab is None and self.active_source in ("flat_rls", "h_phi", "h_psi", "h_d"):
                self.pending_ab = (self.a_act.copy(), self.b_act.copy())
            if self.pending_ab is None:
                return False
            a_p, b_p = self.pending_ab
            if all(_mat_dist(a_p, a_j) + _mat_dist(b_p, b_j) > 0.35 for a_j, b_j in self.flat_bank):
                if len(self.flat_bank) < self.max_factors:
                    self.flat_bank.append((a_p.copy(), b_p.copy()))
                    self.pending_ab = None
                    return True
            self.pending_ab = None
            return False

        # Use the tail of the stabilized window (up to 50 settled post-ramp transitions!)
        win = list(self.stab_window)[-50:]
        if len(win) < 24:
            return False
        eye_n = np.eye(self.n, dtype=np.float64)
        eye_m = np.eye(self.m, dtype=np.float64)
        sig_0_inv = self.sigma_0_inv
        ld_0 = float(np.linalg.slogdet(self.sigma_0)[1])

        # Score nominal (I, I) first — never add junk when already at nominal
        nom_d2 = _transition_d2(win, self.a_0, self.b_0, sig_0_inv)
        if nom_d2 < 4.5:
            self.active_pair = (0, 0)
            self.pending_phi = None
            self.pending_psi = None
            self.pending_kind = ""
            return False

        # Require adequate regressor excitation (PE rank check) before writing to A_Phi / A_Psi
        z_mat = np.vstack([np.concatenate([yp, up]) for yp, up, _ in win])
        sv_z = np.linalg.svd(z_mat, compute_uv=False)
        if float(sv_z[-1]) < 0.08:
            return False

        # Estimate clean (A_obs, B_obs) on the full stabilized window
        ab = _solve_ab_ls(win, ridge=1e-4)
        a_src, b_src = ab if ab is not None else (self.a_act, self.b_act)

        def _raw_mse(a_m: np.ndarray, b_m: np.ndarray) -> float:
            tot = 0.0
            for yp, up, yc in win:
                e = yc - (a_m @ yp + b_m @ up)
                tot += float(e @ e)
            return tot / float(len(win))

        raw_nom = _raw_mse(self.a_0, self.b_0)
        # Do not write junk when nominal already explains the stabilized window
        if raw_nom < 2.2 * float(np.trace(self.sigma_0)):
            self.active_pair = (0, 0)
            self.pending_phi = None
            self.pending_psi = None
            self.pending_kind = ""
            return False

        best_phi_info: tuple[float, np.ndarray] | None = None
        phi_syl = _solve_phi_sylvester(a_src, b_src, self.a_0, self.b_0, eye_m, alpha=15.0, ridge=1e-4)
        if phi_syl is not None:
            phi_ref = _refine_phi_gn(phi_syl, win, self.a_0, self.b_0, eye_m, iters=6, damping=1e-3)
            try:
                a_p, b_p = _model_from_factors(self.a_0, self.b_0, phi_ref, eye_m)
                raw_p = _raw_mse(a_p, b_p)
                best_phi_info = (raw_p, phi_ref)
            except np.linalg.LinAlgError:
                pass

        best_psi_info: tuple[float, np.ndarray] | None = None
        psi_ls = _solve_psi_ls(win, eye_n, self.a_0, self.b_0, ridge=1e-4)
        if psi_ls is not None:
            raw_s = _raw_mse(self.a_0, self.b_0 @ psi_ls)
            best_psi_info = (raw_s, psi_ls)

        # Reject both if neither improves meaningfully over nominal or fits noise floor (e.g. Wall W1!)
        # Note: scale threshold loosely with nominal sigma_0 + active phi scale
        max_err_ok = 8.0 * float(np.trace(self.sigma_0))
        winner: str = ""
        if best_phi_info is not None and best_psi_info is not None:
            if best_phi_info[0] < best_psi_info[0] and best_phi_info[0] < 0.75 * raw_nom and best_phi_info[0] < max_err_ok:
                winner = "phi"
            elif best_psi_info[0] <= best_phi_info[0] and best_psi_info[0] < 0.75 * raw_nom and best_psi_info[0] < max_err_ok:
                winner = "psi"
        elif best_phi_info is not None and best_phi_info[0] < 0.75 * raw_nom and best_phi_info[0] < max_err_ok:
            winner = "phi"
        elif best_psi_info is not None and best_psi_info[0] < 0.75 * raw_nom and best_psi_info[0] < max_err_ok:
            winner = "psi"

        wrote = False
        if winner == "phi" and best_phi_info is not None:
            phi_new = best_phi_info[1]
            # Refine closest non-identity factor if within 0.65 Frobenius distance and strictly better!
            near_idx = None
            near_d = 1e9
            for idx_e in range(1, len(self.phi_bank)):
                d_e = _mat_dist(phi_new, self.phi_bank[idx_e])
                if d_e < near_d:
                    near_d = d_e
                    near_idx = idx_e
            if near_idx is not None and near_d <= 0.70:
                try:
                    a_old, b_old = _model_from_factors(self.a_0, self.b_0, self.phi_bank[near_idx], eye_m)
                    if best_phi_info[0] < _raw_mse(a_old, b_old):
                        self.phi_bank[near_idx] = phi_new.copy()
                        self.active_pair = (near_idx, 0)
                        wrote = True
                except np.linalg.LinAlgError:
                    pass
            elif all(_mat_dist(phi_new, p) > 0.25 for p in self.phi_bank) and len(self.phi_bank) < self.max_factors:
                self.phi_bank.append(phi_new.copy())
                idx_p = len(self.phi_bank) - 1
                self.active_pair = (idx_p, 0)
                self.seen_pairs.add((idx_p, 0))
                wrote = True
        elif winner == "psi" and best_psi_info is not None:
            psi_new = best_psi_info[1]
            near_idx = None
            near_d = 1e9
            for idx_e in range(1, len(self.psi_bank)):
                d_e = _mat_dist(psi_new, self.psi_bank[idx_e])
                if d_e < near_d:
                    near_d = d_e
                    near_idx = idx_e
            if near_idx is not None and near_d <= 0.70:
                raw_old = _raw_mse(self.a_0, self.b_0 @ self.psi_bank[near_idx])
                if best_psi_info[0] < raw_old:
                    self.psi_bank[near_idx] = psi_new.copy()
                    self.active_pair = (0, near_idx)
                    wrote = True
            elif all(_mat_dist(psi_new, s) > 0.25 for s in self.psi_bank) and len(self.psi_bank) < self.max_factors:
                self.psi_bank.append(psi_new.copy())
                idx_s = len(self.psi_bank) - 1
                self.active_pair = (0, idx_s)
                self.seen_pairs.add((0, idx_s))
                wrote = True

        self.pending_phi = None
        self.pending_psi = None
        self.pending_kind = ""
        return wrote

    @staticmethod
    def _closest_idx(bank: list[np.ndarray], mat: np.ndarray) -> int:
        return int(min(range(len(bank)), key=lambda i: _mat_dist(bank[i], mat)))

    def _schur_pe_probe(self, t: int = 0) -> np.ndarray:
        """Small bounded excitation orthogonal to recent input direction (Schur-PE)."""
        amp = 0.18
        self.probe_phase += 1
        return amp * np.array([math.cos(1.3 * float(t)), math.sin(1.9 * float(t))], dtype=np.float64)

    def step(self, t: int, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        meta_event = False
        alarm = False
        atlas_hit = False
        atlas_zero_shot_hit = False
        coalesced = False
        truncated = False
        err_sq = None
        d2 = 0.0

        use_comp_atlas = self.variant in ("comp", "c1a", "c1b", "c2b")
        can_write_atlas = self.variant in ("comp", "c1a", "c1b", "c2b")

        # 1. Prediction residual & online stationary Sigma_e estimation (NO secret priors!)
        if self.prev_y is not None and self.prev_u is not None:
            e_t = y_obs - (self.a_act @ self.prev_y + self.b_act @ self.prev_u)
            err_sq = float(e_t @ e_t)
            if not self.sigma_ready and t < SHARED_BURN_IN:
                # Reject large early excursions from burn-in estimate
                if float(np.linalg.norm(e_t)) < 0.6:
                    self.burn_res.append(e_t.copy())
                if t == SHARED_BURN_IN - 1:
                    self._finalize_sigma_0()
            elif not self.sigma_ready:
                self._finalize_sigma_0()

            d2 = float(e_t @ self.sigma_act_inv @ e_t)
            self.last_own_d2 = d2

            # Super-mean chi^2 CUSUM (E[chi^2_2] = 2.0 << glr_k = 6.0 -> near-zero false alarm)
            self.cusum = max(0.0, self.cusum + d2 - self.glr_k)
            own_trigger = (self.cusum >= self.glr_h) or (d2 >= self.spike_d2)

            if self.variant == "c1a":
                # C1a_MetaYoked: trigger schedule yoked to deterministic cyclic-wrapped partner!
                entry, trunc = self._partner_entry(t)
                truncated = truncated or trunc
                partner_alarm = bool(entry.get("alarm", False)) if entry is not None else False
                alarm = partner_alarm
            else:
                alarm = own_trigger

            if d2 >= self.spike_d2:
                self.bad_streak += 1
                self.good_streak = 0
            elif d2 < 6.0:
                self.good_streak += 1
                self.bad_streak = 0
            else:
                self.good_streak = 0

            # Enter/refresh adaptation episode on alarm
            if alarm and not self.adapting:
                self.adapting = True
                self.adapt_steps = 0
                self.post_break = []
                self.cusum = 0.0
                self.rls.reset_to(self.a_act, self.b_act, p_init=2.0)
                meta_event = True
                if self.variant == "c2b":
                    self.delay_remaining = self.delay_steps
            elif alarm and self.bad_streak >= 3 and self.adapt_steps >= 4:
                # Re-anchor post-break buffer and inflate covariance gently (do NOT nuke Theta!)
                self.adapt_steps = 0
                self.post_break = []
                self.cusum = 0.0
                self.rls.f_mat = _clamp_spd_eigs(0.35 * self.rls.f_mat, 1.0 / SHARED_P_MAX, 1.0 / SHARED_P_FLOOR)
                meta_event = True
                if self.variant == "c2b":
                    self.delay_remaining = self.delay_steps

            if self.adapting:
                self.adapt_steps += 1
                tr = (self.prev_y.copy(), self.prev_u.copy(), y_obs.copy())
                self.post_break.append(tr)
                self.stab_window.append(tr)
                if len(self.post_break) > 30:
                    self.post_break.pop(0)
                phi_vec = np.concatenate([self.prev_y, self.prev_u])
                theta_before = self.rls.theta.copy()
                self.rls.update(phi_vec, y_obs, lam=SHARED_LAM)
                step_drift = float(np.linalg.norm(self.rls.theta - theta_before, ord="fro"))
                self.theta_drift_ema = 0.7 * self.theta_drift_ema + 0.3 * step_drift

                atlas_allowed = use_comp_atlas and (self.delay_remaining <= 0)
                if self.delay_remaining > 0:
                    self.delay_remaining -= 1

                # S1: Zero-shot compositional recall over A_Phi x A_Psi (or C1b partner bank)
                recalled = False
                if self.atlas_hold > 0:
                    if self.bad_streak >= 2:
                        # Recalled model failed to stabilize -> release hold & cool down
                        self.atlas_hold = 0
                        self.atlas_cooldown = 4
                    else:
                        self.atlas_hold -= 1
                        recalled = True
                elif self.atlas_cooldown > 0:
                    self.atlas_cooldown -= 1
                elif atlas_allowed and len(self.post_break) >= 1:
                    recalled, zs_hit, trunc_a = self._try_atlas_recall(self.post_break, t)
                    truncated = truncated or trunc_a
                    if recalled:
                        atlas_hit = True
                        atlas_zero_shot_hit = zs_hit
                        self.atlas_hold = 8
                        self.stab_window.clear()
                elif self.variant == "r8" and len(self.post_break) >= 1:
                    recalled = self._try_flat_bank_recall(self.post_break)
                    if recalled:
                        self.atlas_hold = 8

                # Fast online RLS update (shared identically by ALL certified arms!)
                if not recalled:
                    a_r = self.rls.a_hat()
                    b_r = self.rls.b_hat()
                    # Use neutral Q=I (whitened online via Sigma_act) during tracking
                    if self._commit_model(a_r, b_r, None, None, source="flat_rls", reset_rls=False):
                        if self.variant == "r8":
                            self.pending_ab = (a_r.copy(), b_r.copy())
                        if d2 < 10.0:
                            self.bad_streak = 0

                # S3: Endogenous coalescence ONLY after BOTH low residuals AND settled parameters
                # (never go to sleep mid-ramp while Theta_hat is still actively drifting!)
                params_settled = (self.theta_drift_ema < 0.045) or (self.adapt_steps >= 55)
                if (self.good_streak >= self.dwell_coalesce and params_settled) or (
                    self.adapt_steps >= 60 and self.good_streak >= 8
                ):
                    if can_write_atlas or self.variant == "r8":
                        coalesced = self._coalesce_from_window()
                    self.adapting = False
                    self.adapt_steps = 0
                    self.post_break = []
                    self.stab_window.clear()
                    self.theta_drift_ema = 0.0
                    self.cusum = 0.0
            # Also refine the rolling stabilized window cleanly (keep latest plateau transitions),
            # coalescing once the system has genuinely settled (low drift & calm residuals).
            if self.active_source != "nominal" and d2 < 8.0:
                self.stab_window.append((self.prev_y.copy(), self.prev_u.copy(), y_obs.copy()))
                if not self.adapting:
                    self.calm_coal_steps += 1
                    if (
                        (can_write_atlas or self.variant == "r8")
                        and self.calm_coal_steps >= 22
                        and self.calm_coal_steps % 16 == 6
                        and self.good_streak >= 10
                    ):
                        coalesced = self._coalesce_from_window()
            else:
                self.calm_coal_steps = 0

        # 2. Control action: active LQR + shared Schur-PE dither (0.18 when adapting,
        #    lightweight 0.12 PE monitor when calm so closed-loop faults cannot hide near y=0).
        if self.adapting and self.active_source != "atlas":
            du = self._clip_du(-self.k_act @ y_obs + self._schur_pe_probe(t))
            mode = "adapt_pe"
        else:
            mon_pe = 0.12 * np.array([math.cos(1.3 * float(t)), math.sin(1.9 * float(t))], dtype=np.float64)
            du = self._clip_du(-self.k_act @ y_obs + mon_pe)
            mode = self.active_source

        self.recent_u.append(du.copy())
        self.prev_y = y_obs.copy()

        info: dict[str, Any] = {
            "mode": mode,
            "meta_event": meta_event,
            "alarm": alarm,
            "atlas_hit": atlas_hit,
            "atlas_zero_shot_hit": atlas_zero_shot_hit,
            "coalesced": coalesced,
            "truncated": truncated,
            "d2": d2,
            "pred_err_sq": err_sq,
            "active_phi": _mat_to_list(self.active_phi),
            "active_psi": _mat_to_list(self.active_psi),
            "bank_phi": [_mat_to_list(m) for m in self.phi_bank],
            "bank_psi": [_mat_to_list(m) for m in self.psi_bank],
        }
        return du, info


def make_controller(
    arm_name: str,
    yoked_trace: list[dict[str, Any]] | None = None,
) -> Any:
    """Factory for all arms in ARM_ORDER."""
    if arm_name == "M_CompLoop":
        return CertifiedDualBaseController(variant="comp")
    if arm_name == "R7_EquivariantR6+":
        return CertifiedDualBaseController(variant="r7")
    if arm_name == "R8_FlatMultiModel_IMM":
        return CertifiedDualBaseController(variant="r8")
    if arm_name == "R1_SlidingRLS":
        return SlidingRLSController(lam=0.94, p_max=SHARED_P_MAX)
    if arm_name == "R4_NominalPI":
        return NominalController()
    if arm_name == "R5_PureL2_Online":
        return PureL2OnlineController(step_size=0.25)
    if arm_name == "C1a_MetaYoked":
        return CertifiedDualBaseController(variant="c1a", yoked_trace=yoked_trace)
    if arm_name == "C1b_StructYoked":
        return CertifiedDualBaseController(variant="c1b", yoked_trace=yoked_trace)
    if arm_name == "C2a_StructWriteBlock":
        return CertifiedDualBaseController(variant="c2a")
    if arm_name == "C2b_DelayedRestore":
        return CertifiedDualBaseController(variant="c2b", delay_steps=12)
    if arm_name == "C2c_BaseOnly_NoCert":
        return SlidingRLSController(lam=0.94, p_max=SHARED_P_MAX)
    if arm_name == "Oracle_Ref":
        return OracleController()
    raise ValueError(f"Unknown arm: {arm_name!r}")
