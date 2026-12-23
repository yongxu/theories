"""Fair 12-arm controller suite for the Quadruple-Tank closed-loop benchmark.

All adaptive arms share:
- Identical noisy sensor input `y_obs in R^4` (zero hidden state access)
- Identical actuator bounds `u in [u_min, u_max]^2`
- Identical nominal model `(A_0, B_0)` at `t = 0`
- Identical parameter capacity: `Theta in R^{4 x 7}` mapping
  `phi = [y_{t-1} - h_nom, u_{t-1} - u_nom, 1.0]` to `y_t - h_nom`.

Arms:
  Target:
    - `M_Loop`             (Stage 0 dual-channel self-observing coupled loop)
  Six strong rivals (DE-10):
    - `R1_SlidingRLS`      (constant exp-forgetting RLS + LQR)
    - `R2_AdaptiveKalman`  (innovation-covariance AKF + online model + LQR)
    - `R3_FixedDualMPC`    (fixed nominal robust LQR + fixed-rate dither)
    - `R4_PersistenceDiurnal` (nominal fixed decentralized PI)
    - `R5_PureL2_Online`   (online gradient-RLS with pure L2 shrinkage + LQR)
    - `R6_VFF_CUSUM_RLS`   (Fortescue VFF + CUSUM cov-reset RLS + LQR)
  Three causal control families (5 arms):
    - `C1a_MetaYoked`      (own U_param; yokes partner eta/rho/S schedule)
    - `C1b_StructYoked`    (own U_param & meta-gate; yokes partner/random S)
    - `C2a_MetaWriteBlock` (identical to M_Loop pre-t*; freezes meta at t*)
    - `C2b_MetaRestore`    (identical to M_Loop pre-t*; restores meta at t*)
    - `C2c_SelfMonitorOff` (disables Channels A & B; keeps base U_param)
"""

from __future__ import annotations

from collections import deque
import math
from typing import Any, Sequence

import numpy as np


ALL_ARMS: tuple[str, ...] = (
    "M_Loop",
    "R1_SlidingRLS",
    "R2_AdaptiveKalman",
    "R3_FixedDualMPC",
    "R4_PersistenceDiurnal",
    "R5_PureL2_Online",
    "R6_VFF_CUSUM_RLS",
    "C1a_MetaYoked",
    "C1b_StructYoked",
    "C2a_MetaWriteBlock",
    "C2b_MetaRestore",
    "C2c_SelfMonitorOff",
)

STRONG_RIVALS: tuple[str, ...] = (
    "R1_SlidingRLS",
    "R2_AdaptiveKalman",
    "R3_FixedDualMPC",
    "R4_PersistenceDiurnal",
    "R5_PureL2_Online",
    "R6_VFF_CUSUM_RLS",
)

CAUSAL_CONTROLS: tuple[str, ...] = (
    "C1a_MetaYoked",
    "C1b_StructYoked",
    "C2a_MetaWriteBlock",
    "C2c_SelfMonitorOff",
)


# ---------------------------------------------------------------------------
# Shared control synthesis & numerical safety helpers
# ---------------------------------------------------------------------------
def _safe_theta(theta: np.ndarray, theta_0: np.ndarray) -> np.ndarray:
    """Keep `(A, B, d)` numerically bounded without imposing plant priors."""
    out = theta.copy()
    if not np.all(np.isfinite(out)):
        return theta_0.copy()
    out[:, :4] = np.clip(out[:, :4], -1.5, 1.5)
    out[:, 4:6] = np.clip(out[:, 4:6], -1.2, 1.2)
    out[:, 6] = np.clip(out[:, 6], -6.0, 6.0)
    # Soft spectral cap on A to keep Riccati backup well-conditioned
    A = out[:, :4]
    frob = float(np.linalg.norm(A, ord="fro"))
    if frob > 3.2:
        out[:, :4] = A * (3.2 / frob)
    return out


def _damped_lqr_gain(
    A: np.ndarray,
    B: np.ndarray,
    Q: np.ndarray,
    R: np.ndarray,
    horizon: int = 14,
    gain_clip: float = 2.5,
) -> np.ndarray:
    """Finite-horizon discrete-time LQR gain `K in R^{2x4}` for `u = -K dy`."""
    if not (np.all(np.isfinite(A)) and np.all(np.isfinite(B))):
        return np.zeros((2, 4), dtype=np.float64)
    P = Q.copy()
    eye2 = np.eye(2, dtype=np.float64)
    for _ in range(horizon):
        S = R + B.T @ P @ B + 1e-3 * eye2
        try:
            K = np.linalg.solve(S, B.T @ P @ A)
        except np.linalg.LinAlgError:
            return np.zeros((2, 4), dtype=np.float64)
        P_next = Q + A.T @ P @ (A - B @ K)
        P_next = 0.5 * (P_next + P_next.T)
        # Bound P growth if A is temporarily estimated unstable
        p_norm = float(np.max(np.abs(P_next)))
        if not math.isfinite(p_norm) or p_norm > 1e5:
            if p_norm > 0 and math.isfinite(p_norm):
                P_next = P_next * (1e5 / p_norm)
            else:
                return np.zeros((2, 4), dtype=np.float64)
        P = P_next
    S = R + B.T @ P @ B + 1e-3 * eye2
    try:
        K = np.linalg.solve(S, B.T @ P @ A)
    except np.linalg.LinAlgError:
        return np.zeros((2, 4), dtype=np.float64)
    if not np.all(np.isfinite(K)):
        return np.zeros((2, 4), dtype=np.float64)
    return np.clip(K, -gain_clip, gain_clip)


def _offset_feedforward(
    B: np.ndarray,
    d_hat: np.ndarray,
    *,
    reg: float = 0.08,
    max_ff: float = 2.0,
) -> np.ndarray:
    """Damped least-squares steady-state bias compensation `u_ff = -B^+ d_hat`."""
    # Only reject persistent lower-tank + weighted upper-tank bias gently
    w = np.array([1.0, 1.0, 0.5, 0.5], dtype=np.float64)
    Bw = B * w[:, None]
    dw = d_hat * w
    BtB = Bw.T @ Bw + reg * np.eye(2, dtype=np.float64)
    try:
        u_ff = -np.linalg.solve(BtB, Bw.T @ dw)
    except np.linalg.LinAlgError:
        return np.zeros(2, dtype=np.float64)
    if not np.all(np.isfinite(u_ff)):
        return np.zeros(2, dtype=np.float64)
    return np.clip(u_ff, -max_ff, max_ff)


def _rls_step_row(
    theta_row: np.ndarray,
    P_row: np.ndarray,
    phi: np.ndarray,
    target: float,
    lam: float,
    *,
    delta_max: float | None = None,
    p_min: float = 1e-3,
    p_max: float = 40.0,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Single-row scalar RLS update with numerical covariance bounding."""
    lam_c = float(min(1.0, max(0.75, lam)))
    err = float(target - float(theta_row @ phi))
    P_phi = P_row @ phi
    denom = lam_c + float(phi @ P_phi)
    if denom < 1e-8 or not math.isfinite(denom):
        return theta_row.copy(), P_row.copy(), err
    gain = P_phi / denom
    dtheta = gain * err
    if delta_max is not None:
        dn = float(np.linalg.norm(dtheta))
        if dn > delta_max and dn > 1e-12:
            dtheta = dtheta * (delta_max / dn)
    new_theta = theta_row + dtheta
    # Joseph-like symmetric update scaled by 1/lam
    new_P = (P_row - np.outer(gain, P_phi)) / lam_c
    new_P = 0.5 * (new_P + new_P.T)
    diag = np.clip(np.diag(new_P), p_min, p_max)
    tr = float(np.trace(new_P))
    if not math.isfinite(tr) or tr > 7.0 * p_max:
        new_P = np.eye(7, dtype=np.float64) * min(p_max, 5.0)
    else:
        np.fill_diagonal(new_P, diag)
    return new_theta, new_P, err


def _default_q_r(dist_nom: np.ndarray, r_u: float = 0.45) -> tuple[np.ndarray, np.ndarray]:
    """Margin-aware shared LQR weights derived solely from declared bounds."""
    # Balance regulating lower tanks with keeping tight upper tanks inside bounds
    w = np.array([1.2, 1.2, 0.9, 1.1], dtype=np.float64) / np.maximum(dist_nom ** 2, 0.25)
    w = w / float(np.mean(w[:2]))
    Q = np.diag(np.clip(w, 0.05, 6.0))
    R = np.eye(2, dtype=np.float64) * float(r_u)
    return Q, R


def _make_base_theta(A_0: np.ndarray, B_0: np.ndarray) -> np.ndarray:
    theta = np.zeros((4, 7), dtype=np.float64)
    theta[:, :4] = A_0
    theta[:, 4:6] = B_0
    return theta


def _refit_from_trace(
    trace_pairs: deque[tuple[np.ndarray, np.ndarray, np.ndarray]],
    theta_0: np.ndarray,
    reg: float = 0.35,
) -> np.ndarray:
    """Ridge refit of `(A, B, d)` from the recent embodied window `z_t`."""
    if len(trace_pairs) < 5:
        return theta_0.copy()
    phis = np.stack([p[0] for p in trace_pairs], axis=0)  # (N, 7)
    ys = np.stack([p[1] for p in trace_pairs], axis=0)    # (N, 4)
    # Center lightly toward zero dynamics (not nominal B signs) so swapped/flipped B emerges cleanly
    G = phis.T @ phis + reg * np.eye(7, dtype=np.float64)
    prior = np.zeros((7, 4), dtype=np.float64)
    prior[:4, :] = 0.65 * np.eye(4, dtype=np.float64)
    rhs = phis.T @ ys + reg * prior
    try:
        W = np.linalg.solve(G, rhs).T  # (4, 7)
    except np.linalg.LinAlgError:
        return theta_0.copy()
    return _safe_theta(W, theta_0)


# ---------------------------------------------------------------------------
# Base controller interface
# ---------------------------------------------------------------------------
class BaseController:
    name: str = "base"

    def reset(
        self,
        *,
        h_nom: np.ndarray,
        u_nom: np.ndarray,
        A_0: np.ndarray,
        B_0: np.ndarray,
        h_min: float,
        h_max: float,
        u_min: float,
        u_max: float,
        dt: float,
        seed: int,
    ) -> None:
        self.h_nom = h_nom.copy()
        self.u_nom = u_nom.copy()
        self.A_0 = A_0.copy()
        self.B_0 = B_0.copy()
        self.theta_0 = _make_base_theta(A_0, B_0)
        self.h_min = float(h_min)
        self.h_max = float(h_max)
        self.u_min = float(u_min)
        self.u_max = float(u_max)
        self.dt = float(dt)
        self.rng = np.random.default_rng(seed)
        self.dist_nom = np.minimum(self.h_nom - self.h_min, self.h_max - self.h_nom)
        self.t = 0
        self.dy_prev: np.ndarray | None = None
        self.du_prev: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        raise NotImplementedError


# ---------------------------------------------------------------------------
# Target: M_Loop (Stage 0 dual-channel self-observing coupled loop)
# ---------------------------------------------------------------------------
class MLoopController(BaseController):
    """Exact Stage 0 `LINE-B-SINGLE-ARROW-STAGE0.zh.md` implementation.

    Supports internal ablation/yoking switches ONLY for causal controls
    (`C1a_MetaYoked`, `C1b_StructYoked`, `C2a_MetaWriteBlock`,
    `C2b_MetaRestore`, `C2c_SelfMonitorOff`). Default mode is pure `M_Loop`.
    """

    name: str = "M_Loop"

    def __init__(
        self,
        *,
        name: str = "M_Loop",
        mode: str = "full",
        params: dict[str, float | int] | None = None,
        yoked_trace: Sequence[dict[str, Any]] | None = None,
        write_block_at: int | None = None,
    ) -> None:
        self.name = name
        self.mode = mode  # full | c1a_meta_yoked | c1b_struct_yoked | c2_block | c2_restore | c2_off
        self.yoked_trace = yoked_trace
        self.write_block_at = write_block_at
        cfg: dict[str, float | int] = {
            "window_k": 18,
            "p_init": 2.5,
            "p_reset": 12.0,
            "lam_min": 0.88,
            "lam_max": 0.995,
            "beta_ref": 0.06,
            "lam_mu": 0.18,
            "lam_idle": 0.03,
            "mu_clip": 6.0,
            "eps_theta": 0.02,
            "lam_nu": 0.04,
            "nu_min": 0.015,
            "frac_ref": 0.65,
            "kappa": 0.25,
            "h_cusum": 2.0,
            "mu_bad": 0.25,
            "c_trip": 3,
            "r_max": 2,
            "eta_max": 1.0,
            "eta_rev": 0.65,
            "eta_wake": 0.55,
            "delta_max": 0.80,
            "rho_probe": 0.06,
            "r_u": 0.65,
            "ff_gain": 0.0,
            "base_eta_off": 0.25,
            "trace_refit_reg": 0.40,
            "det_floor": 0.0025,
        }
        if params:
            cfg.update(params)
        self.cfg = cfg

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.Q, self.R = _default_q_r(self.dist_nom, r_u=float(self.cfg["r_u"]))
        self.theta = self.theta_0.copy()
        self.theta_bar = self.theta_0.copy()
        self.theta_stable = self.theta_0.copy()
        self.P = [np.eye(7, dtype=np.float64) * float(self.cfg["p_init"]) for _ in range(4)]
        self.mu_pred = np.zeros(4, dtype=np.float64)
        self.u_cusum = np.zeros(4, dtype=np.float64)
        self.nu_hat = np.full(4, 0.025, dtype=np.float64)
        self.c_bad = np.zeros(4, dtype=np.int64)
        self.rollback_streak = 0
        self.eta = np.zeros(4, dtype=np.float64)
        self.rho = 0.0
        self.struct_mode = 0
        self.probe_phase = 0
        self.probe_cooldown = 0
        self.z_trace: deque[tuple[np.ndarray, np.ndarray, np.ndarray]] = deque(
            maxlen=int(self.cfg["window_k"])
        )
        self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        self.int_bias = np.zeros(4, dtype=np.float64)
        self.m_ref = float(self.cfg["frac_ref"]) * self.dist_nom
        self.meta_active_seen = False
        self.first_meta_step: int | None = None
        self.struct_resets = 0
        self.rollbacks = 0
        self.last_y_hat_cur: np.ndarray | None = None
        self.last_y_hat_bar: np.ndarray | None = None
        self.last_phi: np.ndarray | None = None
        self.last_mode_pair_mask = np.ones((4, 2), dtype=np.float64)

    def _structural_reallocate(self, *, partner_style: bool = False) -> None:
        """Operator S: reset stale covariance & re-identify pairings from `z_trace`."""
        self.struct_resets += 1
        self.struct_mode = (self.struct_mode + 1) % 4
        p_reset = float(self.cfg["p_reset"])
        for i in range(4):
            self.P[i] = np.eye(7, dtype=np.float64) * p_reset
        if partner_style:
            # Capacity-matched reset without using own recent trace pairing (for C1b)
            # Re-initializes to damped zero-bias nominal magnitude with random orthogonal sign mix
            signs = self.rng.choice([-1.0, 1.0], size=2)
            perm = [1, 0] if (self.struct_mode % 2 == 1) else [0, 1]
            B_new = self.theta_0[:, 4:6][:, perm] * signs[None, :]
            self.theta[:, :4] = 0.75 * self.theta_0[:, :4]
            self.theta[:, 4:6] = B_new
            self.theta[:, 6] = 0.0
        else:
            refit = _refit_from_trace(
                self.z_trace,
                self.theta_0,
                reg=float(self.cfg["trace_refit_reg"]),
            )
            self.theta = _safe_theta(refit, self.theta_0)
            self.theta_bar = self.theta.copy()
        self.int_bias *= 0.25
        self.mu_pred *= 0.0
        self.c_bad[:] = 0
        self.rollback_streak = 0
        self.probe_cooldown = 8
        self.rho = float(self.cfg["rho_probe"])
        self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)

    def _apply_param_update(
        self,
        phi: np.ndarray,
        dy: np.ndarray,
        eta_vec: np.ndarray,
        *,
        allow_trust_region: bool = True,
    ) -> float:
        lam_min = float(self.cfg["lam_min"])
        lam_max = float(self.cfg["lam_max"])
        eta_max = float(self.cfg["eta_max"])
        delta_max = float(self.cfg["delta_max"]) if allow_trust_region else None
        err_sq = 0.0
        for i in range(4):
            e_i = float(dy[i] - float(self.theta[i] @ phi))
            err_sq += e_i * e_i
            gate = float(np.clip(eta_vec[i] / max(1e-6, eta_max), 0.0, 1.0))
            if gate <= 1e-6:
                continue
            lam_i = lam_max - gate * (lam_max - lam_min)
            # Effective step size scales cleanly with meta gate
            dmax_i = delta_max * (0.25 + 0.75 * gate) if delta_max is not None else None
            new_row, new_P, _ = _rls_step_row(
                self.theta[i],
                self.P[i],
                phi,
                float(dy[i]),
                lam_i,
                delta_max=dmax_i,
                p_min=2e-3,
                p_max=30.0,
            )
            self.theta[i] = new_row
            self.P[i] = new_P
        self.theta = _safe_theta(self.theta, self.theta_0)
        return err_sq / 4.0

    def _probe_vector(self) -> np.ndarray:
        """Bounded orthogonal excitation to make Jacobian B identifiable."""
        # Alternating Walsh-like pair (+,+), (+,-), (-,+), (-,-) for 2D rank-2 excitation
        pat = (
            (1.0, 0.0),
            (0.0, 1.0),
            (-1.0, 0.0),
            (0.0, -1.0),
            (0.7, 0.7),
            (-0.7, 0.7),
            (0.7, -0.7),
            (-0.7, -0.7),
        )
        vec = np.array(pat[self.probe_phase % len(pat)], dtype=np.float64)
        self.probe_phase += 1
        return vec

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_pred_mse = 0.0
        did_rollback = False
        did_struct_reset = False
        alarm = np.zeros(4, dtype=bool)
        meta_active = False

        # Step 3: dual-channel self-observation using strictly PRE-UPDATE predictions
        if self.last_phi is not None and self.last_y_hat_cur is not None and self.last_y_hat_bar is not None:
            phi = self.last_phi
            e_cur = dy - self.last_y_hat_cur
            e_bar = dy - self.last_y_hat_bar
            pre_pred_mse = float(np.mean(e_cur ** 2))
            self.z_trace.append((phi.copy(), dy.copy(), self.du_prev.copy()))

            # Robust variance update (capped to prevent fault spikes from blinding detectors)
            lam_nu = float(self.cfg["lam_nu"])
            nu_min = float(self.cfg["nu_min"])
            for i in range(4):
                capped_sq = min(float(e_cur[i] ** 2), max(0.08, 6.0 * self.nu_hat[i]))
                self.nu_hat[i] = max(nu_min, (1.0 - lam_nu) * self.nu_hat[i] + lam_nu * capped_sq)

            # Check write-block state for C2a / C2b
            block_now = (
                self.mode == "c2_block"
                and self.write_block_at is not None
                and self.t >= self.write_block_at
            )

            # Channel B: multi-component noise-normalized CUSUM on observable y_obs
            dist = np.minimum(y_obs - self.h_min, self.h_max - y_obs)
            scale = np.sqrt(np.maximum(self.nu_hat, nu_min))
            # Also track normalized boundary margin shortfall
            g_viab = np.maximum(0.0, self.m_ref - dist) / scale
            # Also include persistent residual magnitude (for rotated/re-encoded sensors)
            g_res = np.maximum(0.0, (np.abs(e_cur) / scale) - 1.65)
            # Combine physical margin shortfall + residual drift pressure
            g_total = np.maximum(g_viab, 0.55 * g_res)
            self.u_cusum = np.maximum(0.0, self.u_cusum + g_total - float(self.cfg["kappa"]))
            alarm = self.u_cusum > float(self.cfg["h_cusum"])

            # Channel A: per-channel pre-update prediction efficacy vs lagged reference
            eps_theta = float(self.cfg["eps_theta"])
            lam_mu = float(self.cfg["lam_mu"])
            lam_idle = float(self.cfg["lam_idle"])
            mu_clip = float(self.cfg["mu_clip"])
            for i in range(4):
                diff_norm = float(np.linalg.norm(self.theta[i] - self.theta_bar[i]))
                if diff_norm > eps_theta:
                    dl_i = float((e_bar[i] ** 2 - e_cur[i] ** 2) / self.nu_hat[i])
                    dl_i = float(np.clip(dl_i, -mu_clip, mu_clip))
                    self.mu_pred[i] = (1.0 - lam_mu) * self.mu_pred[i] + lam_mu * dl_i
                else:
                    # Idle channel decays independently (zero cross-channel contamination)
                    self.mu_pred[i] *= (1.0 - lam_idle)

            if self.mode == "c2_off":
                # C2c: disable both self-observation channels; keep base U_param
                self.eta[:] = float(self.cfg["base_eta_off"])
                self.rho = 0.0
                self._apply_param_update(phi, dy, self.eta)
                self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
                self.int_bias = 0.92 * self.int_bias + 0.08 * e_cur
                meta_active = False

            elif block_now:
                # C2a: freeze meta/structural write-back at t*
                self.eta[:] = 0.0
                self.rho = 0.0
                meta_active = False

            elif self.mode == "c1a_meta_yoked" and self.yoked_trace is not None:
                # C1a: own U_param on own local errors; yokes ONLY partner meta schedule
                rec = self.yoked_trace[self.t] if self.t < len(self.yoked_trace) else {}
                y_eta = np.asarray(rec.get("eta", [0.0, 0.0, 0.0, 0.0]), dtype=np.float64)
                y_rho = float(rec.get("rho", 0.0))
                y_rb = bool(rec.get("rollback", False))
                y_sr = bool(rec.get("struct_reset", False))
                self.eta = np.clip(y_eta, 0.0, float(self.cfg["eta_max"]))
                self.rho = y_rho
                if y_rb:
                    did_rollback = True
                    self.rollbacks += 1
                    self.theta = 0.65 * self.theta + 0.35 * self.theta_bar
                    self.eta *= 0.5
                if y_sr:
                    did_struct_reset = True
                    self._structural_reallocate(partner_style=True)
                else:
                    self._apply_param_update(phi, dy, self.eta)
                    beta = float(self.cfg["beta_ref"])
                    eta_max = float(self.cfg["eta_max"])
                    for i in range(4):
                        self.theta_bar[i] += beta * (self.eta[i] / eta_max) * (self.theta[i] - self.theta_bar[i])
                    self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
                self.int_bias = 0.90 * self.int_bias + 0.10 * (dy - self.theta @ phi)
                meta_active = bool(np.max(self.eta) > 1e-6 or self.rho > 1e-6 or did_rollback or did_struct_reset)

            else:
                # Standard M_Loop coupling gate (also used by c1b_struct_yoked and c2_restore)
                eta_max = float(self.cfg["eta_max"])
                eta_rev = float(self.cfg["eta_rev"])
                eta_wake = float(self.cfg["eta_wake"])
                mu_bad = float(self.cfg["mu_bad"])
                c_trip = int(self.cfg["c_trip"])
                r_max = int(self.cfg["r_max"])
                any_alarm = bool(np.any(alarm))

                tripped_channels = []
                for i in range(4):
                    if alarm[i] and self.mu_pred[i] < -mu_bad:
                        self.c_bad[i] += 1
                    else:
                        self.c_bad[i] = 0
                    if alarm[i] and self.c_bad[i] >= c_trip:
                        tripped_channels.append(i)

                if tripped_channels:
                    # Anti-runaway negative-efficacy protection zone (fixes P0-3)
                    did_rollback = True
                    self.rollbacks += 1
                    self.rollback_streak += 1
                    for i in tripped_channels:
                        self.eta[i] = 0.5 * self.eta[i]
                        self.theta[i] = 0.5 * self.theta[i] + 0.5 * self.theta_bar[i]
                    self.rho = float(self.cfg["rho_probe"])
                    self.probe_cooldown = max(self.probe_cooldown, 6)
                    if self.rollback_streak >= r_max:
                        if self.mode == "c1b_struct_yoked":
                            # Only perform partner-style reset when partner timing signals it
                            pass
                        else:
                            did_struct_reset = True
                            self._structural_reallocate(partner_style=False)
                elif (not any_alarm) and float(np.max(self.mu_pred)) <= 0.0:
                    # Normal / noise-chase freeze zone
                    self.eta[:] = 0.0
                    if self.probe_cooldown > 0:
                        self.probe_cooldown -= 1
                        self.rho = float(self.cfg["rho_probe"]) * 0.5
                    else:
                        self.rho = 0.0
                    self.rollback_streak = max(0, self.rollback_streak - 1)
                else:
                    # Effective adaptation zone
                    for i in range(4):
                        pos_mu = max(0.0, float(self.mu_pred[i]))
                        sig_pos = pos_mu / (1.0 + pos_mu)
                        wake = eta_wake if alarm[i] else (0.35 * eta_wake if any_alarm else 0.0)
                        self.eta[i] = min(eta_max, eta_rev * sig_pos + wake)
                    if any_alarm:
                        self.rho = float(self.cfg["rho_probe"])
                        self.probe_cooldown = max(self.probe_cooldown, 4)
                    elif self.probe_cooldown > 0:
                        self.probe_cooldown -= 1
                        self.rho = float(self.cfg["rho_probe"]) * 0.5
                    else:
                        self.rho = 0.0
                    self.rollback_streak = max(0, self.rollback_streak - 1)

                # For C1b: override ONLY structural reallocation operator & timing with partner
                if self.mode == "c1b_struct_yoked" and self.yoked_trace is not None:
                    rec = self.yoked_trace[self.t] if self.t < len(self.yoked_trace) else {}
                    if bool(rec.get("struct_reset", False)):
                        did_struct_reset = True
                        self._structural_reallocate(partner_style=True)

                if not did_struct_reset:
                    self._apply_param_update(phi, dy, self.eta)
                    # Check ill-conditioning of B_t while alarmed
                    B_cur = self.theta[:, 4:6]
                    svals = np.linalg.svd(B_cur, compute_uv=False)
                    if any_alarm and (len(svals) < 2 or float(svals[0] * svals[1]) < float(self.cfg["det_floor"])):
                        if self.mode != "c1b_struct_yoked":
                            did_struct_reset = True
                            self._structural_reallocate(partner_style=False)
                    # Advance lagged reference per channel
                    beta = float(self.cfg["beta_ref"])
                    for i in range(4):
                        self.theta_bar[i] += beta * (self.eta[i] / eta_max) * (self.theta[i] - self.theta_bar[i])
                    if not any_alarm and float(np.mean(self.mu_pred)) >= -0.05:
                        self.theta_stable = 0.95 * self.theta_stable + 0.05 * self.theta
                    self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)

                # Track persistent residual bias for offset rejection
                post_e = dy - self.theta @ phi
                self.int_bias = 0.88 * self.int_bias + 0.12 * post_e
                meta_active = bool(
                    any_alarm
                    or np.max(self.eta) > 1e-6
                    or self.rho > 1e-6
                    or did_rollback
                    or did_struct_reset
                )

            if meta_active and not self.meta_active_seen:
                self.meta_active_seen = True
                self.first_meta_step = self.t

        # Step 1: compute control action u_t and strictly pre-update predictions for t+1
        u_ff = float(self.cfg["ff_gain"]) * _offset_feedforward(
            self.theta[:, 4:6],
            self.theta[:, 6] + 0.5 * self.int_bias,
        )
        u_probe = self.rho * self._probe_vector() if self.rho > 1e-6 else np.zeros(2, dtype=np.float64)
        u_cmd = self.u_nom - self.K @ dy + u_ff + u_probe
        u_cmd = np.clip(u_cmd, self.u_min, self.u_max)
        du = u_cmd - self.u_nom

        # Pre-update predictions computed BEFORE observing y_{t+1}
        phi_next = np.concatenate([dy, du, np.array([1.0], dtype=np.float64)])
        self.last_phi = phi_next
        self.last_y_hat_cur = self.theta @ phi_next
        self.last_y_hat_bar = self.theta_bar @ phi_next
        self.dy_prev = dy.copy()
        self.du_prev = du.copy()

        meta = {
            "t": self.t,
            "meta_active": meta_active,
            "eta": [float(v) for v in self.eta],
            "rho": float(self.rho),
            "rollback": bool(did_rollback),
            "struct_reset": bool(did_struct_reset),
            "alarm": [bool(v) for v in alarm],
            "mu_pred": [float(v) for v in self.mu_pred],
            "u_cusum": [float(v) for v in self.u_cusum],
            "pre_pred_mse": float(pre_pred_mse),
            "theta_norm": float(np.linalg.norm(self.theta)),
        }
        self.t += 1
        return u_cmd, meta


# ---------------------------------------------------------------------------
# Six strong rivals (DE-10)
# ---------------------------------------------------------------------------
class R1SlidingRLSController(BaseController):
    """Constant exponential-forgetting RLS + certainty-equivalent MIMO LQR."""

    name: str = "R1_SlidingRLS"

    def __init__(self, *, lam: float = 0.995, r_u: float = 0.65, ff_gain: float = 0.25) -> None:
        self.lam = lam
        self.r_u = r_u
        self.ff_gain = ff_gain

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.Q, self.R = _default_q_r(self.dist_nom, r_u=self.r_u)
        self.theta = self.theta_0.copy()
        self.P = [np.eye(7, dtype=np.float64) * 5.0 for _ in range(4)]
        self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        self.last_phi: np.ndarray | None = None
        self.last_yhat: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = 0.0
        if self.last_phi is not None and self.last_yhat is not None:
            pre_mse = float(np.mean((dy - self.last_yhat) ** 2))
            for i in range(4):
                self.theta[i], self.P[i], _ = _rls_step_row(
                    self.theta[i], self.P[i], self.last_phi, float(dy[i]), self.lam, p_max=25.0
                )
            self.theta = _safe_theta(self.theta, self.theta_0)
            self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        u_ff = self.ff_gain * _offset_feedforward(self.theta[:, 4:6], self.theta[:, 6])
        u_cmd = np.clip(self.u_nom - self.K @ dy + u_ff, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_phi = np.concatenate([dy, du, np.array([1.0], dtype=np.float64)])
        self.last_yhat = self.theta @ self.last_phi
        self.t += 1
        return u_cmd, {"t": self.t - 1, "meta_active": False, "pre_pred_mse": pre_mse}


class R2AdaptiveKalmanController(BaseController):
    """Innovation-covariance Adaptive Kalman Filter (state+model) + MIMO LQR."""

    name: str = "R2_AdaptiveKalman"

    def __init__(self, *, q_proc: float = 0.01, r_meas_init: float = 0.03, r_u: float = 0.65) -> None:
        self.q_proc = q_proc
        self.r_meas_init = r_meas_init
        self.r_u = r_u

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.Q_lqr, self.R_lqr = _default_q_r(self.dist_nom, r_u=self.r_u)
        self.theta = self.theta_0.copy()
        self.P_param = [np.eye(7, dtype=np.float64) * 5.0 for _ in range(4)]
        # State KF covariance & adaptive R_cov
        self.x_hat = np.zeros(4, dtype=np.float64)
        self.P_x = np.eye(4, dtype=np.float64) * 0.2
        self.Q_x = np.eye(4, dtype=np.float64) * self.q_proc
        self.R_x = np.eye(4, dtype=np.float64) * self.r_meas_init
        self.K_lqr = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q_lqr, self.R_lqr)
        self.last_du = np.zeros(2, dtype=np.float64)
        self.last_x_prev: np.ndarray | None = None
        self.last_yhat: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = 0.0
        if self.last_x_prev is not None and self.last_yhat is not None:
            A = self.theta[:, :4]
            B = self.theta[:, 4:6]
            d = self.theta[:, 6]
            # Predict
            x_pred = A @ self.x_hat + B @ self.last_du + d
            P_pred = A @ self.P_x @ A.T + self.Q_x
            innov = dy - x_pred
            pre_mse = float(np.mean(innov ** 2))
            S = P_pred + self.R_x + 1e-4 * np.eye(4, dtype=np.float64)
            K_kf = np.linalg.solve(S, P_pred).T
            self.x_hat = x_pred + K_kf @ innov
            self.P_x = (np.eye(4) - K_kf) @ P_pred
            # Sage-Husa innovation covariance adaptation
            self.R_x = 0.96 * self.R_x + 0.04 * np.diag(np.clip(innov ** 2, 0.005, 1.5))
            self.Q_x = 0.96 * self.Q_x + 0.04 * np.diag(np.clip((K_kf @ innov) ** 2, 0.005, 0.6))
            # Online parameter update using innovation magnitude to adapt forgetting
            innov_norm = float(np.mean(innov ** 2))
            lam = float(np.clip(0.99 - 0.10 * min(1.0, innov_norm / 1.5), 0.90, 0.99))
            phi = np.concatenate([self.last_x_prev, self.last_du, np.array([1.0], dtype=np.float64)])
            for i in range(4):
                self.theta[i], self.P_param[i], _ = _rls_step_row(
                    self.theta[i], self.P_param[i], phi, float(dy[i]), lam, p_max=25.0
                )
            self.theta = _safe_theta(self.theta, self.theta_0)
            self.K_lqr = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q_lqr, self.R_lqr)
        else:
            self.x_hat = dy.copy()

        u_ff = 0.50 * _offset_feedforward(self.theta[:, 4:6], self.theta[:, 6])
        u_cmd = np.clip(self.u_nom - self.K_lqr @ self.x_hat + u_ff, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_x_prev = self.x_hat.copy()
        self.last_du = du.copy()
        self.last_yhat = self.theta[:, :4] @ self.x_hat + self.theta[:, 4:6] @ du + self.theta[:, 6]
        self.t += 1
        return u_cmd, {"t": self.t - 1, "meta_active": False, "pre_pred_mse": pre_mse}


class R3FixedDualMPCController(BaseController):
    """Fixed nominal robust MIMO LQR + fixed-rate bounded random dither."""

    name: str = "R3_FixedDualMPC"

    def __init__(self, *, r_u: float = 1.8, dither_std: float = 0.08) -> None:
        self.r_u = r_u
        self.dither_std = dither_std

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        Q, R = _default_q_r(self.dist_nom, r_u=self.r_u)
        self.K = _damped_lqr_gain(self.A_0, self.B_0, Q, R, horizon=20)
        self.last_yhat: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = float(np.mean((dy - self.last_yhat) ** 2)) if self.last_yhat is not None else 0.0
        dither = self.rng.normal(0.0, self.dither_std, size=2)
        u_cmd = np.clip(self.u_nom - self.K @ dy + dither, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_yhat = self.A_0 @ dy + self.B_0 @ du
        self.t += 1
        return u_cmd, {"t": self.t - 1, "meta_active": False, "pre_pred_mse": pre_mse}


class R4PersistenceDiurnalController(BaseController):
    """Canonical nominal fixed decentralized PI controller (Johansson 2000)."""

    name: str = "R4_PersistenceDiurnal"

    def __init__(self, *, kp: float = 0.35, ki: float = 0.015) -> None:
        self.kp = kp
        self.ki = ki

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.int_e = np.zeros(2, dtype=np.float64)
        self.last_yhat: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = float(np.mean((dy - self.last_yhat) ** 2)) if self.last_yhat is not None else 0.0
        e = -dy[:2]
        self.int_e = np.clip(self.int_e + e * self.dt, -80.0, 80.0)
        u_cmd = np.clip(self.u_nom + self.kp * e + self.ki * self.int_e, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_yhat = self.A_0 @ dy + self.B_0 @ du
        self.t += 1
        return u_cmd, {"t": self.t - 1, "meta_active": False, "pre_pred_mse": pre_mse}


class R5PureL2OnlineController(BaseController):
    """Online adaptive `(A, B, d)` with pure L2 shrinkage toward nominal `(A_0, B_0)`."""

    name: str = "R5_PureL2_Online"

    def __init__(self, *, lr: float = 0.08, l2_decay: float = 0.01, r_u: float = 0.65) -> None:
        self.lr = lr
        self.l2_decay = l2_decay
        self.r_u = r_u

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.Q, self.R = _default_q_r(self.dist_nom, r_u=self.r_u)
        self.theta = self.theta_0.copy()
        self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        self.last_phi: np.ndarray | None = None
        self.last_yhat: np.ndarray | None = None

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = 0.0
        if self.last_phi is not None and self.last_yhat is not None:
            err = dy - self.last_yhat
            pre_mse = float(np.mean(err ** 2))
            denom = 1.0 + float(self.last_phi @ self.last_phi)
            grad = np.outer(err, self.last_phi) / denom
            self.theta = self.theta + self.lr * grad - self.l2_decay * (self.theta - self.theta_0)
            self.theta = _safe_theta(self.theta, self.theta_0)
            self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        u_ff = 0.55 * _offset_feedforward(self.theta[:, 4:6], self.theta[:, 6])
        u_cmd = np.clip(self.u_nom - self.K @ dy + u_ff, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_phi = np.concatenate([dy, du, np.array([1.0], dtype=np.float64)])
        self.last_yhat = self.theta @ self.last_phi
        self.t += 1
        return u_cmd, {"t": self.t - 1, "meta_active": False, "pre_pred_mse": pre_mse}


class R6VFFCusumRLSController(BaseController):
    """Textbook Variable-Forgetting-Factor (Fortescue 1981) + CUSUM cov-reset RLS + LQR.

    Genuinely strong published adaptive control baseline:
    - Fortescue-Kershenbaum-Ydstie (1981) information-constant VFF per channel
    - Two-sided Page-Hinkley / CUSUM innovation detector triggering covariance reset
    - Temporary bounded probing excitation after reset to restore persistency of excitation
    - Condition-number regularized indirect adaptive MIMO LQR + bias feedforward
    """

    name: str = "R6_VFF_CUSUM_RLS"

    def __init__(
        self,
        *,
        sigma_0: float = 0.25,
        lam_min: float = 0.93,
        lam_max: float = 0.995,
        cusum_k: float = 0.5,
        cusum_h: float = 10.0,
        p_init: float = 2.0,
        p_reset: float = 5.0,
        dither_after_reset: float = 0.06,
        r_u: float = 0.65,
        ff_gain: float = 0.25,
    ) -> None:
        self.sigma_0 = sigma_0
        self.lam_min = lam_min
        self.lam_max = lam_max
        self.cusum_k = cusum_k
        self.cusum_h = cusum_h
        self.p_init = p_init
        self.p_reset = p_reset
        self.dither_after_reset = dither_after_reset
        self.r_u = r_u
        self.ff_gain = ff_gain

    def reset(self, **kwargs: Any) -> None:
        super().reset(**kwargs)
        self.Q, self.R = _default_q_r(self.dist_nom, r_u=self.r_u)
        self.theta = self.theta_0.copy()
        self.P = [np.eye(7, dtype=np.float64) * self.p_init for _ in range(4)]
        self.cusum = np.zeros(4, dtype=np.float64)
        self.var_hat = np.full(4, 0.03, dtype=np.float64)
        self.reset_timer = 0
        self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)
        self.last_phi: np.ndarray | None = None
        self.last_yhat: np.ndarray | None = None
        self.reset_count = 0

    def step(self, y_obs: np.ndarray) -> tuple[np.ndarray, dict[str, Any]]:
        dy = y_obs - self.h_nom
        pre_mse = 0.0
        did_reset = False
        if self.last_phi is not None and self.last_yhat is not None:
            phi = self.last_phi
            err = dy - self.last_yhat
            pre_mse = float(np.mean(err ** 2))
            for i in range(4):
                # Standardized innovation CUSUM
                sd = math.sqrt(max(0.015, float(self.var_hat[i])))
                z_i = abs(float(err[i])) / sd
                self.cusum[i] = max(0.0, float(self.cusum[i]) + z_i - self.cusum_k)
                # Update rolling baseline variance slowly
                cap_e2 = min(float(err[i] ** 2), max(0.08, 6.0 * float(self.var_hat[i])))
                self.var_hat[i] = 0.96 * self.var_hat[i] + 0.04 * max(0.015, cap_e2)

                if self.cusum[i] > self.cusum_h:
                    # Textbook CUSUM covariance reset
                    self.P[i] = np.eye(7, dtype=np.float64) * self.p_reset
                    self.cusum[i] = 0.0
                    self.reset_timer = max(self.reset_timer, 8)
                    did_reset = True
                    self.reset_count += 1

                # Fortescue (1981) Variable Forgetting Factor
                info_den = 1.0 + float(phi @ (self.P[i] @ phi))
                n_val = (err[i] ** 2) / max(1e-6, self.sigma_0 * info_den)
                lam_i = float(np.clip(1.0 - n_val, self.lam_min, self.lam_max))
                self.theta[i], self.P[i], _ = _rls_step_row(
                    self.theta[i], self.P[i], phi, float(dy[i]), lam_i, p_max=30.0
                )

            self.theta = _safe_theta(self.theta, self.theta_0)
            self.K = _damped_lqr_gain(self.theta[:, :4], self.theta[:, 4:6], self.Q, self.R)

        u_ff = self.ff_gain * _offset_feedforward(self.theta[:, 4:6], self.theta[:, 6])
        if self.reset_timer > 0:
            self.reset_timer -= 1
            dither = self.rng.normal(0.0, self.dither_after_reset, size=2)
        else:
            dither = np.zeros(2, dtype=np.float64)
        u_cmd = np.clip(self.u_nom - self.K @ dy + u_ff + dither, self.u_min, self.u_max)
        du = u_cmd - self.u_nom
        self.last_phi = np.concatenate([dy, du, np.array([1.0], dtype=np.float64)])
        self.last_yhat = self.theta @ self.last_phi
        self.t += 1
        return u_cmd, {
            "t": self.t - 1,
            "meta_active": bool(did_reset),
            "pre_pred_mse": pre_mse,
            "reset_count": self.reset_count,
        }


def make_controller(
    arm_name: str,
    *,
    yoked_trace: Sequence[dict[str, Any]] | None = None,
    write_block_at: int | None = None,
    arm_params: dict[str, dict[str, Any]] | None = None,
) -> BaseController:
    """Factory creating any of the 12 arms with optional dev-calibrated hyperparameters."""
    p = (arm_params or {}).get(arm_name, {})
    if arm_name == "M_Loop":
        return MLoopController(name="M_Loop", mode="full", params=p)
    if arm_name == "R1_SlidingRLS":
        return R1SlidingRLSController(**p)
    if arm_name == "R2_AdaptiveKalman":
        return R2AdaptiveKalmanController(**p)
    if arm_name == "R3_FixedDualMPC":
        return R3FixedDualMPCController(**p)
    if arm_name == "R4_PersistenceDiurnal":
        return R4PersistenceDiurnalController(**p)
    if arm_name == "R5_PureL2_Online":
        return R5PureL2OnlineController(**p)
    if arm_name == "R6_VFF_CUSUM_RLS":
        return R6VFFCusumRLSController(**p)
    if arm_name == "C1a_MetaYoked":
        return MLoopController(
            name="C1a_MetaYoked",
            mode="c1a_meta_yoked",
            params=(arm_params or {}).get("M_Loop", {}),
            yoked_trace=yoked_trace,
        )
    if arm_name == "C1b_StructYoked":
        return MLoopController(
            name="C1b_StructYoked",
            mode="c1b_struct_yoked",
            params=(arm_params or {}).get("M_Loop", {}),
            yoked_trace=yoked_trace,
        )
    if arm_name == "C2a_MetaWriteBlock":
        return MLoopController(
            name="C2a_MetaWriteBlock",
            mode="c2_block",
            params=(arm_params or {}).get("M_Loop", {}),
            write_block_at=write_block_at,
        )
    if arm_name == "C2b_MetaRestore":
        return MLoopController(
            name="C2b_MetaRestore",
            mode="c2_restore",
            params=(arm_params or {}).get("M_Loop", {}),
            write_block_at=write_block_at,
        )
    if arm_name == "C2c_SelfMonitorOff":
        return MLoopController(
            name="C2c_SelfMonitorOff",
            mode="c2_off",
            params=(arm_params or {}).get("M_Loop", {}),
        )
    raise ValueError(f"Unknown arm: {arm_name!r}")
