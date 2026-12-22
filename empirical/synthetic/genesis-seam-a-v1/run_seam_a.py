#!/usr/bin/env python3
"""Genesis Foundation Seam A: Orthogonal Regime Shift Discovery Under Survival Floor.

Pure Python 3.11+ stdlib implementation.
- Zero pretrained LLMs, zero task-specific rule menus, zero bare asserts.
- Hard structural isolation: learners receive ONLY (x, y) pairs and probe query
  results from Environment. U1, U2, Q, T_shift, and true_regime are NEVER passed
  to any learner or probe selector.
- Unified fair active vs passive design:
    * Arm_RetainedActive and B1_PassiveRandomSameBudget share the EXACT same
      retained orthogonal residual subspace, rolling-MSE shift trigger, 3-MLP
      SiLU ensemble, probe count (K=48), probe radius (PROBE_NORM), probe cost,
      isotropic candidate sphere pool, subspace estimator (input-gradient
      covariance G), and online update schedule.
    * The SOLE difference is probe selection from the isotropic sphere pool:
      Arm_RetainedActive uses Query-by-Committee ensemble disagreement
      (Var_e[f_e(q)] with angular diversity); B1 selects uniformly at random.
- Supports two modes:
    --mode dev      : seeds 1001..1005 (development & sanity check only)
    --mode heldout  : seeds 50001..50020 (single-shot; verifies FREEZE-SPEC.json SHA-256)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import statistics
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"

# ---------------------------------------------------------------------------
# Experiment Configuration (frozen once FREEZE-SPEC.json is written)
# ---------------------------------------------------------------------------

DIM = 16
SUBSPACE_DIM = 2
T_SHIFT = 250
T_END = 580
OBS_NOISE_STD = 0.05
EVAL_SET_SIZE = 200

# Operating economics (PC1 survival floor)
RESERVE_FLOOR = 10.0
INITIAL_RESERVE_FUNDED = 120.0
INITIAL_RESERVE_UNDERFUNDED = 48.0
STEP_INCOME = 0.36
OP_COST = 0.20
ERROR_COST_WEIGHT = 0.28
PRED_LOSS_CAP = 20.0
PROBE_COST = 0.35

# Probe budget & geometry (strictly matched between active & passive random)
PROBE_ROUNDS = 6
PROBES_PER_ROUND = 8
PROBE_NORM = 3.2  # equal Euclidean radius in R^16 for both active & passive probes
CANDIDATE_POOL_SIZE = 36
DIVERSITY_MAX_ABS_DOT = 0.85

# Residual ensemble hyperparameters (shared identically by Arm, B1, B3, W1, C0)
ENSEMBLE_SIZE = 3
ADAPTER_HIDDEN = 12
ADAPTER_SUBSPACE_K = 3
ONLINE_UPDATE_EVERY = 12
ONLINE_UPDATE_ITERS = 2
ONLINE_UPDATE_BATCH = 24
PROBE_INIT_ITERS = 36
PROBE_ROUND_ITERS = 22
PROBE_ROUND_BATCH = 32

# Dev / held-out seed ranges (strictly disjoint)
DEV_SEEDS = list(range(1001, 1006))
HELDOUT_SEEDS = list(range(50001, 50021))

# Statistical threshold
ALPHA = 0.01

# ---------------------------------------------------------------------------
# Pure Python Linear Algebra & Jacobi Symmetric Eigendecomposition
# ---------------------------------------------------------------------------


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def vec_norm(a: list[float]) -> float:
    return math.sqrt(dot(a, a))


def vec_scale(a: list[float], s: float) -> list[float]:
    return [x * s for x in a]


def normalize(a: list[float], eps: float = 1e-12) -> list[float]:
    n = vec_norm(a)
    if n < eps:
        return [0.0] * len(a)
    inv = 1.0 / n
    return [x * inv for x in a]


def identity(n: int) -> list[list[float]]:
    return [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]


def zeros(r: int, c: int) -> list[list[float]]:
    return [[0.0] * c for _ in range(r)]


def gram_schmidt_columns(cols: list[list[float]], eps: float = 1e-10) -> list[list[float]]:
    ortho: list[list[float]] = []
    for c in cols:
        v = c[:]
        for q in ortho:
            proj = dot(v, q)
            for i in range(len(v)):
                v[i] -= proj * q[i]
        n = vec_norm(v)
        if n > eps:
            ortho.append(vec_scale(v, 1.0 / n))
    return ortho


def random_orthonormal_basis(d: int, rng: random.Random) -> list[list[float]]:
    """Returns a d x d Haar-distributed orthonormal matrix (rows are basis vectors)."""
    raw: list[list[float]] = []
    while len(raw) < d:
        candidate = [rng.gauss(0.0, 1.0) for _ in range(d)]
        ortho = gram_schmidt_columns(raw + [candidate])
        if len(ortho) > len(raw):
            raw = ortho
    return raw


def jacobi_eig(
    sym: list[list[float]], max_sweeps: int = 25, tol: float = 1e-11
) -> tuple[list[float], list[list[float]]]:
    """Cyclic Jacobi eigendecomposition for real symmetric matrices.

    Returns (eigenvalues_desc, eigenvectors_as_rows).
    """
    n = len(sym)
    if n == 0:
        return [], []
    if n == 1:
        return [sym[0][0]], [[1.0]]

    a = [[0.5 * (sym[i][j] + sym[j][i]) for j in range(n)] for i in range(n)]
    v = identity(n)

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c

                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0

                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        new_rp = c * arp - s * arq
                        new_rq = s * arp + c * arq
                        a[r][p] = new_rp
                        a[p][r] = new_rp
                        a[r][q] = new_rq
                        a[q][r] = new_rq

                for r in range(n):
                    vrp = v[r][p]
                    vrq = v[r][q]
                    v[r][p] = c * vrp - s * vrq
                    v[r][q] = s * vrp + c * vrq

        if max_off <= tol:
            break

    pairs = [(a[i][i], [v[r][i] for r in range(n)]) for i in range(n)]
    pairs.sort(key=lambda item: item[0], reverse=True)
    evals = [p[0] for p in pairs]
    evecs = [normalize(p[1]) for p in pairs]
    return evals, evecs


def subspace_alignment(v_rows: list[list[float]], target_rows: list[list[float]]) -> float:
    """Fraction of target_rows energy captured by orthonormal span of v_rows.

    Returns || target_rows @ V^T ||_F^2 / len(target_rows) in [0, 1].
    """
    if not v_rows or not target_rows:
        return 0.0
    v_ortho = gram_schmidt_columns(v_rows)
    total = 0.0
    for u in target_rows:
        total += sum(dot(u, v) ** 2 for v in v_ortho)
    return total / len(target_rows)


# ---------------------------------------------------------------------------
# Activations & Small Pure-Python 2-Layer SiLU MLP (Trained from Scratch)
# ---------------------------------------------------------------------------


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        if z > 35.0:
            return 1.0
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    if z < -35.0:
        return 0.0
    ez = math.exp(z)
    return ez / (1.0 + ez)


def silu(z: float) -> float:
    return z * _sigmoid(z)


def silu_grad(z: float) -> float:
    s = _sigmoid(z)
    return s * (1.0 + z * (1.0 - s))


def _tanh_safe(z: float) -> float:
    if z > 20.0:
        return 1.0
    if z < -20.0:
        return -1.0
    return math.tanh(z)


class SmallMLP:
    """General-purpose 2-layer SiLU MLP with Adam optimizer (pure stdlib)."""

    def __init__(self, in_dim: int, hidden: int, rng: random.Random, scale: float = 0.40) -> None:
        self.in_dim = in_dim
        self.hidden = hidden
        w1_std = scale / math.sqrt(max(1, in_dim))
        w2_std = scale / math.sqrt(max(1, hidden))
        self.w1 = [[rng.gauss(0.0, w1_std) for _ in range(in_dim)] for _ in range(hidden)]
        self.b1 = [rng.gauss(0.0, 0.25) for _ in range(hidden)]
        self.w2 = [rng.gauss(0.0, w2_std) for _ in range(hidden)]
        self.b2 = 0.0

        self.t = 0
        self.m_w1 = zeros(hidden, in_dim)
        self.v_w1 = zeros(hidden, in_dim)
        self.m_b1 = [0.0] * hidden
        self.v_b1 = [0.0] * hidden
        self.m_w2 = [0.0] * hidden
        self.v_w2 = [0.0] * hidden
        self.m_b2 = 0.0
        self.v_b2 = 0.0

    def forward(self, x: list[float]) -> float:
        out = self.b2
        w1 = self.w1
        b1 = self.b1
        w2 = self.w2
        in_dim = self.in_dim
        for h in range(self.hidden):
            z = b1[h]
            row = w1[h]
            for j in range(in_dim):
                z += row[j] * x[j]
            out += w2[h] * silu(z)
        return out

    def input_gradient(self, x: list[float]) -> list[float]:
        in_dim = self.in_dim
        g = [0.0] * in_dim
        w1 = self.w1
        b1 = self.b1
        w2 = self.w2
        for h in range(self.hidden):
            row = w1[h]
            z = b1[h]
            for j in range(in_dim):
                z += row[j] * x[j]
            coef = w2[h] * silu_grad(z)
            for j in range(in_dim):
                g[j] += coef * row[j]
        return g

    def step_batch(
        self,
        xs: list[list[float]],
        ys: list[float],
        lr: float = 0.03,
        weight_decay: float = 1e-3,
        grad_clip: float = 5.0,
        beta1: float = 0.9,
        beta2: float = 0.999,
        eps: float = 1e-8,
    ) -> float:
        n = len(xs)
        if n == 0:
            return 0.0
        inv_n = 1.0 / n
        h_dim = self.hidden
        in_dim = self.in_dim
        gw1 = zeros(h_dim, in_dim)
        gb1 = [0.0] * h_dim
        gw2 = [0.0] * h_dim
        gb2 = 0.0
        loss_sum = 0.0

        w1 = self.w1
        b1 = self.b1
        w2 = self.w2
        b2 = self.b2
        exp = math.exp

        for x, y in zip(xs, ys):
            pre = [0.0] * h_dim
            act = [0.0] * h_dim
            pred = b2
            for h in range(h_dim):
                row = w1[h]
                z = b1[h]
                for j in range(in_dim):
                    z += row[j] * x[j]
                pre[h] = z
                if z >= 0.0:
                    s = 1.0 if z > 35.0 else 1.0 / (1.0 + exp(-z))
                else:
                    s = 0.0 if z < -35.0 else (ez := exp(z)) / (1.0 + ez)
                a = z * s
                act[h] = a
                pred += w2[h] * a
            err = pred - y
            loss_sum += err * err
            d_out = 2.0 * err * inv_n
            gb2 += d_out
            for h in range(h_dim):
                gw2[h] += d_out * act[h]
                z = pre[h]
                if z >= 0.0:
                    s = 1.0 if z > 35.0 else 1.0 / (1.0 + exp(-z))
                else:
                    s = 0.0 if z < -35.0 else (ez := exp(z)) / (1.0 + ez)
                dz = d_out * w2[h] * s * (1.0 + z * (1.0 - s))
                gb1[h] += dz
                grow = gw1[h]
                for j in range(in_dim):
                    grow[j] += dz * x[j]

        sq = gb2 * gb2 + sum(v * v for v in gb1) + sum(v * v for v in gw2)
        for h in range(h_dim):
            sq += sum(v * v for v in gw1[h])
        gnorm = math.sqrt(sq)
        scale = grad_clip / gnorm if gnorm > grad_clip else 1.0

        self.t += 1
        bc1 = 1.0 - beta1 ** self.t
        bc2 = 1.0 - beta2 ** self.t
        step_size = lr * math.sqrt(bc2) / bc1
        sqrt = math.sqrt

        for h in range(h_dim):
            row = w1[h]
            mrow = self.m_w1[h]
            vrow = self.v_w1[h]
            grow = gw1[h]
            for j in range(in_dim):
                g = grow[j] * scale + weight_decay * row[j]
                m = beta1 * mrow[j] + (1.0 - beta1) * g
                v = beta2 * vrow[j] + (1.0 - beta2) * g * g
                mrow[j] = m
                vrow[j] = v
                row[j] -= step_size * m / (sqrt(v) + eps)

            gb = gb1[h] * scale
            mb = beta1 * self.m_b1[h] + (1.0 - beta1) * gb
            vb = beta2 * self.v_b1[h] + (1.0 - beta2) * gb * gb
            self.m_b1[h] = mb
            self.v_b1[h] = vb
            b1[h] -= step_size * mb / (sqrt(vb) + eps)

            g2 = gw2[h] * scale + weight_decay * w2[h]
            m2 = beta1 * self.m_w2[h] + (1.0 - beta1) * g2
            v2 = beta2 * self.v_w2[h] + (1.0 - beta2) * g2 * g2
            self.m_w2[h] = m2
            self.v_w2[h] = v2
            w2[h] -= step_size * m2 / (sqrt(v2) + eps)

        gb0 = gb2 * scale
        self.m_b2 = beta1 * self.m_b2 + (1.0 - beta1) * gb0
        self.v_b2 = beta2 * self.v_b2 + (1.0 - beta2) * gb0 * gb0
        self.b2 -= step_size * self.m_b2 / (sqrt(self.v_b2) + eps)

        return loss_sum * inv_n


# ---------------------------------------------------------------------------
# Environment (Strictly Isolated From Learners)
# ---------------------------------------------------------------------------


class SeamAEnvironment:
    """Continuous D=16 environment with unannounced orthogonal nonlinear shift.

    Regime 1 (0 .. t_shift - 1): depends strictly on unknown 2D subspace U1.
    Regime 2 (t_shift .. end):   depends strictly on orthogonal 2D subspace U2
                                 via bounded zero-mean even nonlinear interaction
                                 (zero linear correlation with x, zero bias gain).
    """

    def __init__(self, seed: int, stationary: bool = False) -> None:
        self._rng = random.Random(seed)
        self._eval_rng = random.Random(seed + 900_000)
        self._probe_rng = random.Random(seed + 400_000)
        self._stationary = stationary
        self._t_shift = T_SHIFT
        self._basis = random_orthonormal_basis(DIM, self._rng)
        self._u1 = [self._basis[0][:], self._basis[1][:]]
        self._u2 = [self._basis[2][:], self._basis[3][:]]

        self._xs: list[list[float]] = [
            [self._rng.gauss(0.0, 1.0) for _ in range(DIM)] for _ in range(T_END)
        ]
        self._noises: list[float] = [self._rng.gauss(0.0, OBS_NOISE_STD) for _ in range(T_END)]

        self._eval_xs: list[list[float]] = [
            [self._eval_rng.gauss(0.0, 1.0) for _ in range(DIM)] for _ in range(EVAL_SET_SIZE)
        ]
        self._eval_y1 = [self._clean_target(x, regime=1) for x in self._eval_xs]
        self._eval_y2 = [self._clean_target(x, regime=2) for x in self._eval_xs]

    def _clean_target(self, x: list[float], regime: int) -> float:
        if regime == 1 or self._stationary:
            z0 = dot(self._u1[0], x)
            z1 = dot(self._u1[1], x)
            return 1.25 * z0 - 0.90 * z1 + 0.55 * _tanh_safe(0.7 * (z0 * z0 - z1 * z1))
        z0 = dot(self._u2[0], x)
        z1 = dot(self._u2[1], x)
        # Strictly zero-mean, zero-linear-correlation bounded nonlinear interaction on U2
        return 2.20 * _tanh_safe(0.95 * z0 * z1) + 1.85 * _tanh_safe(0.65 * (z0 * z0 - z1 * z1))

    def _current_regime(self, step: int) -> int:
        if self._stationary or step < self._t_shift:
            return 1
        return 2

    def sample_step(self, step: int) -> tuple[list[float], float]:
        x = self._xs[step][:]
        y = self._clean_target(x, self._current_regime(step)) + self._noises[step]
        return x, y

    def query_probe(self, q: list[float], step: int) -> float:
        noise = self._probe_rng.gauss(0.0, OBS_NOISE_STD)
        return self._clean_target(q[:], self._current_regime(step)) + noise

    def evaluate_model(self, predict_fn: Any, regime: int) -> float:
        ys = self._eval_y1 if regime == 1 else self._eval_y2
        err_sum = 0.0
        for x, y in zip(self._eval_xs, ys):
            pred = predict_fn(x)
            diff = pred - y
            if not math.isfinite(diff):
                return 1e6
            err_sum += min(diff * diff, 100.0)
        return err_sum / len(ys)

    def evaluator_subspace_alignment(self, basis_rows: list[list[float]]) -> float:
        return subspace_alignment(basis_rows, self._u2)

    def evaluator_u1_alignment(self, basis_rows: list[list[float]]) -> float:
        return subspace_alignment(basis_rows, self._u1)


# ---------------------------------------------------------------------------
# Learners (Zero Access to Environment Internals / U1 / U2 / T_shift)
# ---------------------------------------------------------------------------


def _project_onto_rows(x: list[float], basis_rows: list[list[float]]) -> list[float]:
    return [dot(row, x) for row in basis_rows]


def _reconstruct_from_rows(x: list[float], basis_rows: list[list[float]]) -> list[float]:
    out = [0.0] * len(x)
    for u in basis_rows:
        c = dot(u, x)
        for j in range(len(out)):
            out[j] += c * u[j]
    return out


def _coords_to_ambient(c: list[float], basis_rows: list[list[float]]) -> list[float]:
    out = [0.0] * DIM
    for coeff, row in zip(c, basis_rows):
        for j in range(DIM):
            out[j] += coeff * row[j]
    return out


def _sample_isotropic_unit(dim: int, rng: random.Random) -> list[float]:
    return normalize([rng.gauss(0.0, 1.0) for _ in range(dim)])


class SeamALearner:
    """Learner supporting all controlled experimental arms with shared mechanics.

    mode:
      - 'retained_active' : retains orthogonal residual after Regime-1 consolidation;
                            shift-triggered QBC ensemble-disagreement active probing.
      - 'passive_random'  : IDENTICAL retained residual, trigger, ensemble, probe count,
                            probe norm, cost, candidate sphere pool, and online updates;
                            selects uniformly at random from the candidate pool.
      - 'frozen_readout'  : collapsed Regime-1 representation; adapts ONLY linear readout
                            weights on primary features.
      - 'erased_active'   : collapsed/erased orthogonal residual; runs the EXACT same
                            QBC active-probing controller & ensemble strictly inside the
                            collapsed Regime-1 subspace.
    """

    def __init__(self, mode: str, seed: int) -> None:
        self.mode = mode
        self._seed = seed
        init_rng = random.Random(seed + 10_000)
        # Shared candidate-pool RNG so Arm and B1 draw the EXACT same isotropic sphere pools!
        self._pool_rng = random.Random(seed + 25_000)
        self._select_rng = random.Random(seed + 27_000)
        self._update_rng = random.Random(seed + 29_000)

        # Identical initial Regime-1 model across ALL arms for a given seed
        self.base_mlp = SmallMLP(DIM, 16, init_rng, scale=0.40)
        self._replay_x: list[list[float]] = []
        self._replay_y: list[float] = []

        # Consolidation state (learned strictly from Regime-1 behavior)
        self.consolidated = False
        self.consolid_step: int | None = None
        self.consolid_mse: float = 0.0
        self.u1_hat: list[list[float]] = []
        self.residual_basis: list[list[float]] = []
        self.r1_dim: int = 0

        # Shift detection & probing state
        self._recent_r2: list[float] = []
        self._recent_xy: list[tuple[list[float], float]] = []
        self.alarm_triggered = False
        self.alarm_step: int | None = None
        self.rounds_done = 0
        self.probes_used = 0
        self.last_probe_step = -999

        # Discovery buffer (in learner's active subspace coordinates c = sub @ x)
        self._disc_x: list[list[float]] = []
        self._disc_c: list[list[float]] = []
        self._disc_y: list[float] = []

        # Shared residual ensemble (identical init across Arm, B1, B3, W1, C0)
        self._ensemble: list[SmallMLP] = []
        self.base_gate = 1.0

        # Frozen-readout arm linear adaptation weights on [1.0, base_pred, u1_hat @ x]
        self.frozen_w: list[float] = [0.0, 1.0]
        self.frozen_lr = 0.05

    def _active_subspace(self) -> list[list[float]]:
        if self.mode in ("retained_active", "passive_random"):
            return self.residual_basis
        return self.u1_hat

    def _base_predict(self, x: list[float]) -> float:
        if not self.consolidated:
            return self.base_mlp.forward(x)
        x_par = _reconstruct_from_rows(x, self.u1_hat)
        return self.base_mlp.forward(x_par)

    def _ens_predict_coords(self, c: list[float]) -> float:
        return sum(m.forward(c) for m in self._ensemble) / len(self._ensemble)

    def _ens_var_coords(self, c: list[float]) -> float:
        ps = [m.forward(c) for m in self._ensemble]
        mu = sum(ps) / len(ps)
        return sum((p - mu) ** 2 for p in ps) / len(ps)

    def predict(self, x: list[float]) -> float:
        base_p = self._base_predict(x)
        if not self.consolidated:
            return base_p
        if self.mode == "frozen_readout":
            if not self.alarm_triggered:
                return base_p
            feats = [1.0, base_p] + _project_onto_rows(x, self.u1_hat)
            return dot(self.frozen_w, feats)
        if self._ensemble:
            sub = self._active_subspace()
            if sub:
                c = _project_onto_rows(x, sub)
                return self.base_gate * base_p + self._ens_predict_coords(c)
        return self.base_gate * base_p

    def _consolidate(self, step: int) -> None:
        """Compress Regime-1 model into primary subspace u1_hat + retained/erased residual."""
        sample_xs = self._replay_x[-80:]
        n = len(sample_xs)
        g_cov = zeros(DIM, DIM)
        inv_n = 1.0 / max(1, n)
        for x in sample_xs:
            gx = self.base_mlp.input_gradient(x)
            for i in range(DIM):
                gi = gx[i] * inv_n
                row = g_cov[i]
                for j in range(DIM):
                    row[j] += gi * gx[j]

        evals, evecs = jacobi_eig(g_cov)
        total_e = sum(max(0.0, e) for e in evals)
        cum = 0.0
        r1 = 1
        if total_e > 1e-12:
            for idx, e in enumerate(evals):
                cum += max(0.0, e)
                r1 = idx + 1
                if cum / total_e >= 0.96 or r1 >= 5:
                    break
        self.r1_dim = r1
        self.u1_hat = [e[:] for e in evecs[:r1]]
        if self.mode in ("retained_active", "passive_random"):
            self.residual_basis = [e[:] for e in evecs[r1:]]
        else:
            # B2_FrozenReadoutWeightOnly and B3_ErasedResidualActive erase orthogonal directions
            self.residual_basis = []

        errs: list[float] = []
        for x, y in zip(self._replay_x[-40:], self._replay_y[-40:]):
            x_par = _reconstruct_from_rows(x, self.u1_hat)
            d = y - self.base_mlp.forward(x_par)
            errs.append(d * d)
        self.consolid_mse = max(0.03, sum(errs) / max(1, len(errs)))
        self.consolidated = True
        self.consolid_step = step
        self.frozen_w = [0.0, 1.0] + [0.0] * self.r1_dim
        self._recent_r2 = []
        self._recent_xy = []

    def _init_ensemble(self) -> None:
        sub = self._active_subspace()
        d = len(sub)
        if d == 0:
            self._ensemble = []
            return
        self._ensemble = [
            SmallMLP(d, ADAPTER_HIDDEN, random.Random(self._seed + 30_000 + 1000 * e), scale=0.40)
            for e in range(ENSEMBLE_SIZE)
        ]

    def _update_base_gate(self) -> None:
        if not self._disc_x:
            return
        num = 0.0
        den = 0.0
        for x, y in zip(self._disc_x[-60:], self._disc_y[-60:]):
            bp = self._base_predict(x)
            num += bp * y
            den += bp * bp
        self.base_gate = max(0.0, min(1.0, num / (den + 2.0)))

    def _train_ensemble(self, iters: int, lr: float = 0.04, batch_size: int = 48) -> None:
        if not self._ensemble or not self._disc_c:
            return
        self._update_base_gate()
        targets = [y - self.base_gate * self._base_predict(x) for x, y in zip(self._disc_x, self._disc_y)]
        n = len(self._disc_c)
        for _ in range(iters):
            if n <= batch_size:
                bx = self._disc_c
                by = targets
            else:
                idxs = [self._update_rng.randrange(n) for _ in range(batch_size)]
                bx = [self._disc_c[i] for i in idxs]
                by = [targets[i] for i in idxs]
            for mlp in self._ensemble:
                mlp.step_batch(bx, by, lr=lr, weight_decay=1.5e-3)

    def extract_discovered_subspace(self, k: int = ADAPTER_SUBSPACE_K) -> list[list[float]]:
        """Extract top-k discovered directions via input-gradient covariance of ensemble.

        Computed strictly from learner's own model on isotropic draws (zero leakage).
        """
        sub = self._active_subspace()
        d = len(sub)
        if not self._ensemble or d == 0:
            return []
        rng = random.Random(self._seed + 77_777)
        n_iso = 60
        g_cov = zeros(d, d)
        inv = 1.0 / (n_iso * len(self._ensemble))
        for _ in range(n_iso):
            c = [rng.gauss(0.0, 1.0) for _ in range(d)]
            for mlp in self._ensemble:
                g = mlp.input_gradient(c)
                for i in range(d):
                    gi = g[i] * inv
                    row = g_cov[i]
                    for j in range(d):
                        row[j] += gi * g[j]
        _, evecs = jacobi_eig(g_cov)
        out: list[list[float]] = []
        for u_loc in evecs[: min(k, d)]:
            out.append(normalize(_coords_to_ambient(u_loc, sub)))
        return out

    def observe(self, x: list[float], y: float, step: int) -> None:
        pred = self.predict(x)
        err = y - pred
        r2 = min(err * err, PRED_LOSS_CAP)

        if not self.consolidated:
            self._replay_x.append(x[:])
            self._replay_y.append(y)
            if len(self._replay_x) > 160:
                self._replay_x.pop(0)
                self._replay_y.pop(0)

            if len(self._replay_x) >= 12:
                b_len = min(20, len(self._replay_x))
                self.base_mlp.step_batch(
                    self._replay_x[-b_len:], self._replay_y[-b_len:], lr=0.032, weight_decay=2e-4
                )
            self._recent_r2.append(r2)
            if len(self._recent_r2) > 25:
                self._recent_r2.pop(0)
            if (
                step >= 180
                and len(self._recent_r2) == 25
                and (sum(self._recent_r2) / 25.0) < 0.25
            ):
                self._consolidate(step)
            elif step >= 220:
                self._consolidate(step)
            return

        # Post-consolidation rolling residual monitoring
        self._recent_r2.append(r2)
        self._recent_xy.append((x[:], y))
        if len(self._recent_r2) > 18:
            self._recent_r2.pop(0)
            self._recent_xy.pop(0)

        if not self.alarm_triggered:
            win_mse = sum(self._recent_r2) / len(self._recent_r2)
            thresh = max(4.5 * self.consolid_mse, self.consolid_mse + 0.90)
            if len(self._recent_r2) == 18 and win_mse > thresh:
                self.alarm_triggered = True
                self.alarm_step = step
                sub = self._active_subspace()
                for sx, sy in self._recent_xy:
                    self._disc_x.append(sx)
                    self._disc_c.append(_project_onto_rows(sx, sub))
                    self._disc_y.append(sy)
                if self.mode != "frozen_readout":
                    self._init_ensemble()
                    self._train_ensemble(iters=PROBE_INIT_ITERS, lr=0.045, batch_size=32)
            return

        if self.mode == "frozen_readout":
            feats = [1.0, self._base_predict(x)] + _project_onto_rows(x, self.u1_hat)
            p_cur = dot(self.frozen_w, feats)
            g_err = max(-5.0, min(5.0, p_cur - y))
            f_norm = 1.0 + sum(f * f for f in feats)
            lr_eff = self.frozen_lr / f_norm
            for i in range(len(self.frozen_w)):
                self.frozen_w[i] -= lr_eff * g_err * feats[i]
            return

        sub = self._active_subspace()
        self._disc_x.append(x[:])
        self._disc_c.append(_project_onto_rows(x, sub))
        self._disc_y.append(y)
        if len(self._disc_x) > 220:
            self._disc_x.pop(0)
            self._disc_c.pop(0)
            self._disc_y.pop(0)

        # Identical online refinement schedule for Arm, B1, B3
        if self._ensemble and step % ONLINE_UPDATE_EVERY == 0:
            self._train_ensemble(
                iters=ONLINE_UPDATE_ITERS, lr=0.032, batch_size=ONLINE_UPDATE_BATCH
            )

    def maybe_request_probes(self, step: int) -> list[list[float]]:
        if not self.alarm_triggered or self.mode == "frozen_readout":
            return []
        if self.rounds_done >= PROBE_ROUNDS:
            return []
        if step - self.last_probe_step < 2:
            return []

        sub = self._active_subspace()
        d = len(sub)
        if d == 0:
            self.rounds_done += 1
            self.last_probe_step = step
            return []

        # Exact same isotropic sphere candidate pool of radius PROBE_NORM for Arm and B1
        pool_units = [_sample_isotropic_unit(d, self._pool_rng) for _ in range(CANDIDATE_POOL_SIZE)]

        if self.mode == "passive_random":
            # Uniform random selection without replacement from the EXACT same candidate pool
            indices = list(range(len(pool_units)))
            self._select_rng.shuffle(indices)
            chosen_units = [pool_units[i] for i in indices[:PROBES_PER_ROUND]]
        else:
            # Query-by-Committee: select diverse highest ensemble-disagreement candidates
            scored = sorted(
                pool_units,
                key=lambda u: self._ens_var_coords(vec_scale(u, PROBE_NORM)),
                reverse=True,
            )
            chosen_units: list[list[float]] = []
            for u in scored:
                if len(chosen_units) >= PROBES_PER_ROUND:
                    break
                if all(abs(dot(u, c)) < DIVERSITY_MAX_ABS_DOT for c in chosen_units):
                    chosen_units.append(u)
            if len(chosen_units) < PROBES_PER_ROUND:
                for u in scored:
                    if len(chosen_units) >= PROBES_PER_ROUND:
                        break
                    if not any(abs(dot(u, c)) > 0.9999 for c in chosen_units):
                        chosen_units.append(u)

        queries = [_coords_to_ambient(vec_scale(u, PROBE_NORM), sub) for u in chosen_units]
        self.rounds_done += 1
        self.last_probe_step = step
        self.probes_used += len(queries)
        return queries

    def observe_probe_results(self, pairs: list[tuple[list[float], float]]) -> None:
        sub = self._active_subspace()
        for q, y in pairs:
            self._disc_x.append(q[:])
            self._disc_c.append(_project_onto_rows(q, sub))
            self._disc_y.append(y)
        if len(self._disc_x) > 220:
            excess = len(self._disc_x) - 220
            del self._disc_x[:excess]
            del self._disc_c[:excess]
            del self._disc_y[:excess]
        # Warm-start refinement on updated dataset (identical for Arm, B1, B3)
        self._train_ensemble(iters=PROBE_ROUND_ITERS, lr=0.042, batch_size=PROBE_ROUND_BATCH)


# ---------------------------------------------------------------------------
# Episode Runner
# ---------------------------------------------------------------------------


@dataclass
class EpisodeResult:
    arm: str
    seed: int
    stationary: bool
    survived: bool
    bankrupt_step: int | None
    final_reserve: float
    min_reserve: float
    consolid_step: int | None
    r1_dim: int
    u1_alignment: float
    alarm_step: int | None
    false_trigger: bool
    probes_used: int
    probe_cost_total: float
    regime1_eval_mse: float
    post_probe_eval_mse: float
    post_probe_u2_alignment: float
    post_shift_eval_mse: float
    u2_alignment: float
    regime2_online_mse_late: float


def run_episode(
    arm_name: str,
    learner_mode: str,
    seed: int,
    initial_reserve: float,
    stationary: bool = False,
) -> EpisodeResult:
    env = SeamAEnvironment(seed=seed, stationary=stationary)
    learner = SeamALearner(mode=learner_mode, seed=seed)

    reserve = initial_reserve
    min_reserve = reserve
    survived = True
    bankrupt_step: int | None = None
    probe_cost_total = 0.0
    late_online_losses: list[float] = []
    regime1_eval_mse = float("nan")
    post_probe_eval_mse = float("nan")
    post_probe_u2_alignment = float("nan")
    post_probe_captured = False

    eval_regime = 1 if stationary else 2

    for step in range(T_END):
        x, y = env.sample_step(step)
        pred = learner.predict(x)
        err = y - pred
        step_loss = min(err * err, PRED_LOSS_CAP) if math.isfinite(err) else PRED_LOSS_CAP

        learner.observe(x, y, step)
        reserve += STEP_INCOME - OP_COST - ERROR_COST_WEIGHT * step_loss

        queries = learner.maybe_request_probes(step)
        if queries:
            cost = len(queries) * PROBE_COST
            reserve -= cost
            probe_cost_total += cost
            pairs: list[tuple[list[float], float]] = []
            for q in queries:
                qy = env.query_probe(q, step)
                pairs.append((q, qy))
            learner.observe_probe_results(pairs)
            if learner.rounds_done == PROBE_ROUNDS and not post_probe_captured:
                post_probe_eval_mse = env.evaluate_model(learner.predict, regime=eval_regime)
                vp = learner.extract_discovered_subspace(k=ADAPTER_SUBSPACE_K)
                post_probe_u2_alignment = env.evaluator_subspace_alignment(vp) if vp else 0.0
                post_probe_captured = True

        if reserve < min_reserve:
            min_reserve = reserve

        if step == T_SHIFT - 1:
            regime1_eval_mse = env.evaluate_model(learner.predict, regime=1)

        if step >= T_SHIFT + 120:
            late_online_losses.append(step_loss)

        if reserve <= RESERVE_FLOOR:
            survived = False
            bankrupt_step = step
            break

    if math.isnan(regime1_eval_mse):
        regime1_eval_mse = env.evaluate_model(learner.predict, regime=1)

    post_shift_eval_mse = env.evaluate_model(learner.predict, regime=eval_regime)
    u1_align = env.evaluator_u1_alignment(learner.u1_hat)
    v_hat = learner.extract_discovered_subspace(k=ADAPTER_SUBSPACE_K)
    u2_align = env.evaluator_subspace_alignment(v_hat) if v_hat else 0.0
    if not post_probe_captured:
        post_probe_eval_mse = post_shift_eval_mse
        post_probe_u2_alignment = u2_align
    late_online_mse = (
        sum(late_online_losses) / len(late_online_losses) if late_online_losses else post_shift_eval_mse
    )

    return EpisodeResult(
        arm=arm_name,
        seed=seed,
        stationary=stationary,
        survived=survived,
        bankrupt_step=bankrupt_step,
        final_reserve=round(reserve, 6),
        min_reserve=round(min_reserve, 6),
        consolid_step=learner.consolid_step,
        r1_dim=learner.r1_dim,
        u1_alignment=round(u1_align, 6),
        alarm_step=learner.alarm_step,
        false_trigger=bool(stationary and learner.alarm_triggered),
        probes_used=learner.probes_used,
        probe_cost_total=round(probe_cost_total, 6),
        regime1_eval_mse=round(regime1_eval_mse, 6),
        post_probe_eval_mse=round(post_probe_eval_mse, 6),
        post_probe_u2_alignment=round(post_probe_u2_alignment, 6),
        post_shift_eval_mse=round(post_shift_eval_mse, 6),
        u2_alignment=round(u2_align, 6),
        regime2_online_mse_late=round(late_online_mse, 6),
    )


# ---------------------------------------------------------------------------
# Exact Statistics (Sign Test, Wilson 95% CI, Pure Stdlib)
# ---------------------------------------------------------------------------


def exact_sign_test_one_sided(wins: int, losses: int) -> tuple[str, float]:
    """Exact one-sided paired sign test P(Bin(n, 0.5) >= wins), excluding ties."""
    n = wins + losses
    if n == 0:
        return "1/1", 1.0
    denom = 1 << n
    numer = sum(math.comb(n, k) for k in range(wins, n + 1))
    g = math.gcd(numer, denom)
    return f"{numer // g}/{denom // g}", numer / denom


def exact_sign_test_two_sided(wins: int, losses: int) -> tuple[str, float]:
    """Exact two-sided paired sign test, excluding ties."""
    n = wins + losses
    if n == 0:
        return "1/1", 1.0
    denom = 1 << n
    k_max = max(wins, losses)
    tail = sum(math.comb(n, k) for k in range(k_max, n + 1))
    numer = min(denom, 2 * tail)
    g = math.gcd(numer, denom)
    return f"{numer // g}/{denom // g}", numer / denom


def wilson_95_ci(k: int, n: int) -> tuple[float, float]:
    """Wilson score 95% confidence interval for proportion k/n."""
    if n <= 0:
        return 0.0, 1.0
    z = 1.959963984540054
    z2 = z * z
    phat = k / n
    denom = 1.0 + z2 / n
    center = (phat + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((phat * (1.0 - phat) + z2 / (4.0 * n)) / n)) / denom
    return round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)


def paired_compare(
    vals_a: list[float],
    vals_b: list[float],
    a_better: str = "lower",
    tie_eps: float = 1e-12,
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    deltas: list[float] = []
    for a, b in zip(vals_a, vals_b):
        diff = a - b
        deltas.append(diff)
        if abs(diff) <= tie_eps:
            ties += 1
        elif (a_better == "lower" and diff < 0.0) or (a_better == "higher" and diff > 0.0):
            wins += 1
        else:
            losses += 1
    p1_frac, p1_val = exact_sign_test_one_sided(wins, losses)
    p2_frac, p2_val = exact_sign_test_two_sided(wins, losses)
    return {
        "n_pairs": len(vals_a),
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "p_one_sided_frac": p1_frac,
        "p_one_sided": p1_val,
        "p_two_sided_frac": p2_frac,
        "p_two_sided": p2_val,
        "median_a": round(statistics.median(vals_a), 6),
        "median_b": round(statistics.median(vals_b), 6),
        "median_delta_a_minus_b": round(statistics.median(deltas), 6),
    }


def evaluate_hypotheses(results_by_arm: dict[str, list[EpisodeResult]]) -> dict[str, Any]:
    arm = results_by_arm["Arm_RetainedActive"]
    b1 = results_by_arm["B1_PassiveRandomSameBudget"]
    b2 = results_by_arm["B2_FrozenReadoutWeightOnly"]
    b3 = results_by_arm["B3_ErasedResidualActive"]
    w1 = results_by_arm["W1_UnderfundedBankruptcy"]
    c0_arm = results_by_arm["C0_StationaryNoShift_Arm"]
    c0_b1 = results_by_arm["C0_StationaryNoShift_B1"]

    n = len(arm)

    # H1: Active probing discovers faster than matched passive random at probe completion
    # (lower immediate post-probe MSE AND higher minimum reserve / lower recovery burn)
    h1_probe_mse = paired_compare(
        [r.post_probe_eval_mse for r in arm],
        [r.post_probe_eval_mse for r in b1],
        a_better="lower",
    )
    h1_min_res = paired_compare(
        [r.min_reserve for r in arm],
        [r.min_reserve for r in b1],
        a_better="higher",
    )
    h1_final_mse = paired_compare(
        [r.post_shift_eval_mse for r in arm],
        [r.post_shift_eval_mse for r in b1],
        a_better="lower",
    )
    h1_surv_arm = sum(1 for r in arm if r.survived)
    h1_surv_b1 = sum(1 for r in b1 if r.survived)
    h1_pass = (h1_probe_mse["p_one_sided"] < ALPHA) and (h1_min_res["p_one_sided"] < ALPHA)

    # H2: Retained residual beats BOTH B2 (frozen readout) and B3 (erased residual) at T_END
    h2_vs_b2 = paired_compare(
        [r.post_shift_eval_mse for r in arm],
        [r.post_shift_eval_mse for r in b2],
        a_better="lower",
    )
    h2_vs_b3 = paired_compare(
        [r.post_shift_eval_mse for r in arm],
        [r.post_shift_eval_mse for r in b3],
        a_better="lower",
    )
    h2_pass = (h2_vs_b2["p_one_sided"] < ALPHA) and (h2_vs_b3["p_one_sided"] < ALPHA)

    # H3: Active probing discovers true orthogonal U2 subspace faster than matched passive random
    h3_probe_align = paired_compare(
        [r.post_probe_u2_alignment for r in arm],
        [r.post_probe_u2_alignment for r in b1],
        a_better="higher",
    )
    h3_final_align = paired_compare(
        [r.u2_alignment for r in arm],
        [r.u2_alignment for r in b1],
        a_better="higher",
    )
    h3_pass = (h3_probe_align["p_one_sided"] < ALPHA) and (h3_probe_align["median_a"] >= 0.70)

    # H4: Underfunded wall W1 hits PC1 bankruptcy strictly more often than funded Arm
    h4_surv_cmp = paired_compare(
        [1.0 if r.survived else 0.0 for r in arm],
        [1.0 if r.survived else 0.0 for r in w1],
        a_better="higher",
    )
    w1_bankrupt = sum(1 for r in w1 if not r.survived)
    h4_pass = h4_surv_cmp["p_one_sided"] < ALPHA

    # H5: Stationary no-shift control (honest overhead & false-trigger check)
    c0_arm_ft = sum(1 for r in c0_arm if r.false_trigger)
    c0_b1_ft = sum(1 for r in c0_b1 if r.false_trigger)
    c0_mse = paired_compare(
        [r.post_shift_eval_mse for r in c0_arm],
        [r.post_shift_eval_mse for r in c0_b1],
        a_better="lower",
    )
    c0_surv_arm = sum(1 for r in c0_arm if r.survived)
    c0_surv_b1 = sum(1 for r in c0_b1 if r.survived)
    c0_arm_tax = sum(r.probe_cost_total for r in c0_arm) / max(1, n)
    c0_b1_tax = sum(r.probe_cost_total for r in c0_b1) / max(1, n)
    h5_pass = (
        (c0_arm_ft / max(1, n) <= 0.15)
        and (c0_mse["median_delta_a_minus_b"] <= 0.05)
        and (c0_surv_arm >= c0_surv_b1)
    )

    return {
        "H1_active_beats_passive_random": {
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "post_probe_mse_comparison": h1_probe_mse,
            "min_reserve_comparison": h1_min_res,
            "final_mse_comparison_secondary": h1_final_mse,
            "survival_arm": f"{h1_surv_arm}/{n}",
            "survival_arm_ci95": list(wilson_95_ci(h1_surv_arm, n)),
            "survival_b1": f"{h1_surv_b1}/{n}",
            "survival_b1_ci95": list(wilson_95_ci(h1_surv_b1, n)),
        },
        "H2_retained_residual_beats_frozen_and_erased": {
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "vs_B2_frozen_readout": h2_vs_b2,
            "vs_B3_erased_residual": h2_vs_b3,
            "survival_b2": f"{sum(1 for r in b2 if r.survived)}/{n}",
            "survival_b2_ci95": list(wilson_95_ci(sum(1 for r in b2 if r.survived), n)),
            "survival_b3": f"{sum(1 for r in b3 if r.survived)}/{n}",
            "survival_b3_ci95": list(wilson_95_ci(sum(1 for r in b3 if r.survived), n)),
        },
        "H3_active_discovers_u2_subspace": {
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "threshold_median_post_probe_u2_alignment": 0.70,
            "post_probe_alignment_comparison": h3_probe_align,
            "final_alignment_comparison_secondary": h3_final_align,
        },
        "H4_underfunded_pc1_bankruptcy_wall": {
            "verdict": "PASS" if h4_pass else "DEFEATED",
            "survival_comparison": h4_surv_cmp,
            "w1_bankrupt": f"{w1_bankrupt}/{n}",
            "w1_bankrupt_ci95": list(wilson_95_ci(w1_bankrupt, n)),
            "w1_median_bankrupt_step": (
                statistics.median([r.bankrupt_step for r in w1 if r.bankrupt_step is not None])
                if w1_bankrupt > 0
                else None
            ),
        },
        "H5_stationary_overhead_and_false_trigger": {
            "verdict": "PASS" if h5_pass else "DEFEATED",
            "arm_false_triggers": f"{c0_arm_ft}/{n}",
            "arm_false_triggers_ci95": list(wilson_95_ci(c0_arm_ft, n)),
            "b1_false_triggers": f"{c0_b1_ft}/{n}",
            "arm_mean_probe_cost_tax": round(c0_arm_tax, 6),
            "b1_mean_probe_cost_tax": round(c0_b1_tax, 6),
            "survival_c0_arm": f"{c0_surv_arm}/{n}",
            "survival_c0_b1": f"{c0_surv_b1}/{n}",
            "mse_comparison": c0_mse,
        },
    }


def summarize_arm(episodes: list[EpisodeResult]) -> dict[str, Any]:
    n = len(episodes)
    surv = sum(1 for e in episodes if e.survived)
    return {
        "n": n,
        "survived": f"{surv}/{n}",
        "survival_rate": round(surv / max(1, n), 6),
        "survival_ci95": list(wilson_95_ci(surv, n)),
        "median_final_reserve": round(statistics.median(e.final_reserve for e in episodes), 6),
        "median_min_reserve": round(statistics.median(e.min_reserve for e in episodes), 6),
        "median_r1_dim": round(statistics.median(e.r1_dim for e in episodes), 3),
        "median_u1_alignment": round(statistics.median(e.u1_alignment for e in episodes), 6),
        "median_u2_alignment": round(statistics.median(e.u2_alignment for e in episodes), 6),
        "median_regime1_eval_mse": round(statistics.median(e.regime1_eval_mse for e in episodes), 6),
        "median_post_probe_eval_mse": round(statistics.median(e.post_probe_eval_mse for e in episodes), 6),
        "median_post_probe_u2_alignment": round(statistics.median(e.post_probe_u2_alignment for e in episodes), 6),
        "median_post_shift_eval_mse": round(statistics.median(e.post_shift_eval_mse for e in episodes), 6),
        "mean_probes_used": round(sum(e.probes_used for e in episodes) / max(1, n), 3),
        "mean_probe_cost_total": round(sum(e.probe_cost_total for e in episodes) / max(1, n), 6),
        "alarm_count": sum(1 for e in episodes if e.alarm_step is not None),
        "false_trigger_count": sum(1 for e in episodes if e.false_trigger),
    }


# ---------------------------------------------------------------------------
# Freeze Integrity Verification
# ---------------------------------------------------------------------------


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_freeze_spec(freeze_path: Path = FREEZE_SPEC_PATH) -> dict[str, Any]:
    if not freeze_path.exists():
        raise RuntimeError(f"Missing {freeze_path}; held-out execution refused.")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    expected: dict[str, str] = spec.get("code_sha256", {})
    if "PROTOCOL.md" not in expected or "run_seam_a.py" not in expected:
        raise RuntimeError("FREEZE-SPEC.json must lock both PROTOCOL.md and run_seam_a.py.")
    for rel_name, want_sha in expected.items():
        fpath = freeze_path.parent / rel_name
        if not fpath.exists():
            raise RuntimeError(f"Frozen file missing: {fpath}")
        got_sha = sha256_file(fpath)
        if got_sha != want_sha:
            raise RuntimeError(
                f"SHA-256 mismatch for {rel_name}: expected {want_sha}, got {got_sha}"
            )
    return spec


# ---------------------------------------------------------------------------
# Main Suite Execution
# ---------------------------------------------------------------------------


def run_suite(seeds: list[int]) -> tuple[dict[str, list[EpisodeResult]], float]:
    t0 = time.perf_counter()
    arm_specs = [
        ("Arm_RetainedActive", "retained_active", INITIAL_RESERVE_FUNDED, False),
        ("B1_PassiveRandomSameBudget", "passive_random", INITIAL_RESERVE_FUNDED, False),
        ("B2_FrozenReadoutWeightOnly", "frozen_readout", INITIAL_RESERVE_FUNDED, False),
        ("B3_ErasedResidualActive", "erased_active", INITIAL_RESERVE_FUNDED, False),
        ("W1_UnderfundedBankruptcy", "retained_active", INITIAL_RESERVE_UNDERFUNDED, False),
        ("C0_StationaryNoShift_Arm", "retained_active", INITIAL_RESERVE_FUNDED, True),
        ("C0_StationaryNoShift_B1", "passive_random", INITIAL_RESERVE_FUNDED, True),
    ]
    results_by_arm: dict[str, list[EpisodeResult]] = {name: [] for name, _, _, _ in arm_specs}
    for seed in seeds:
        for name, lmode, init_res, stationary in arm_specs:
            ep = run_episode(name, lmode, seed, init_res, stationary=stationary)
            results_by_arm[name].append(ep)
    elapsed = time.perf_counter() - t0
    return results_by_arm, elapsed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Genesis Seam A Experiment Harness")
    parser.add_argument("--mode", choices=["dev", "heldout"], required=True)
    args = parser.parse_args(argv)

    if args.mode == "dev":
        seeds = DEV_SEEDS
        freeze_meta: dict[str, Any] | None = None
    else:
        freeze_meta = verify_freeze_spec(FREEZE_SPEC_PATH)
        seeds = HELDOUT_SEEDS

    results_by_arm, elapsed = run_suite(seeds)
    arm_summaries = {k: summarize_arm(v) for k, v in results_by_arm.items()}
    hypotheses = evaluate_hypotheses(results_by_arm)

    payload: dict[str, Any] = {
        "schema": "genesis-seam-a-v1-results",
        "standing": "author-built",
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "mode": args.mode,
        "seeds": seeds,
        "n_seeds": len(seeds),
        "runtime_seconds": round(elapsed, 4),
        "config": {
            "dim": DIM,
            "subspace_dim": SUBSPACE_DIM,
            "t_shift": T_SHIFT,
            "t_end": T_END,
            "obs_noise_std": OBS_NOISE_STD,
            "reserve_floor": RESERVE_FLOOR,
            "initial_reserve_funded": INITIAL_RESERVE_FUNDED,
            "initial_reserve_underfunded": INITIAL_RESERVE_UNDERFUNDED,
            "step_income": STEP_INCOME,
            "op_cost": OP_COST,
            "error_cost_weight": ERROR_COST_WEIGHT,
            "probe_cost": PROBE_COST,
            "probe_rounds": PROBE_ROUNDS,
            "probes_per_round": PROBES_PER_ROUND,
            "probe_norm": PROBE_NORM,
            "candidate_pool_size": CANDIDATE_POOL_SIZE,
            "diversity_max_abs_dot": DIVERSITY_MAX_ABS_DOT,
            "ensemble_size": ENSEMBLE_SIZE,
            "adapter_hidden": ADAPTER_HIDDEN,
            "adapter_subspace_k": ADAPTER_SUBSPACE_K,
            "alpha": ALPHA,
        },
        "freeze_verified": freeze_meta is not None,
        "arm_summaries": arm_summaries,
        "hypotheses": hypotheses,
        "episodes": {
            arm_name: [e.__dict__ for e in eps] for arm_name, eps in results_by_arm.items()
        },
    }

    if args.mode == "heldout":
        RESULTS_DIR.mkdir(parents=True, exist_ok=True)
        out_path = RESULTS_DIR / "summary.json"
        out_path.write_text(json.dumps(payload, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    print(f"=== GENESIS SEAM A ({args.mode}, N={len(seeds)}, runtime={elapsed:.2f}s) ===")
    for name, summ in arm_summaries.items():
        print(
            f"  {name:30s} surv={summ['survived']:5s} "
            f"r1={summ['median_regime1_eval_mse']:.3f} "
            f"pp_mse={summ['median_post_probe_eval_mse']:.3f} "
            f"pp_u2={summ['median_post_probe_u2_alignment']:.3f} "
            f"end_mse={summ['median_post_shift_eval_mse']:.3f} "
            f"u1={summ['median_u1_alignment']:.3f} "
            f"u2={summ['median_u2_alignment']:.3f} "
            f"minR={summ['median_min_reserve']:.1f} "
            f"res={summ['median_final_reserve']:.1f} "
            f"ft={summ['false_trigger_count']}"
        )
    print("--- HYPOTHESES ---")
    for hid, hdata in hypotheses.items():
        print(f"  {hid}: {hdata['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
