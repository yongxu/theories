#!/usr/bin/env python3
"""Pure-Python stdlib real-gradient falsification lab for:
1. De Novo Veto & Unlabeled Bottleneck Discovery (2-layer MLP + AdamW)
2. Teacher-Free Bistable Nucleation Phase Diagram (coupled adaptive learners)
3. Continual Non-Convex SGD under Regime Shift (Obsolete Aim vs Fork-without-Amnesia)

Zero numpy/torch, zero bare assert statements, zero local user paths.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import random
import statistics
import time
from typing import Any, Callable

HERE: Path = Path(__file__).resolve().parent
PROTOCOL_PATH: Path = HERE / "PROTOCOL.md"
FREEZE_PATH: Path = HERE / "FREEZE-SPEC.json"
RESULTS_DIR: Path = HERE / "results"
REPORT_PATH: Path = RESULTS_DIR / "report.json"
RESULTS_MD_PATH: Path = HERE / "RESULTS.md"

STUDY_ID = "de-novo-veto-nucleation-gradient-lab-v1"
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
QUALIA_CLAIM = "PARAM_INDEP_UNDECIDABLE"

EXP1_SEEDS = [81001, 81002, 81003, 81004, 81005, 81006, 81007, 81008]
EXP2_SEEDS = [82001, 82002, 82003, 82004, 82005, 82006, 82007, 82008, 82009, 82010, 82011, 82012]
EXP3_SEEDS = [83001, 83002, 83003, 83004, 83005, 83006, 83007, 83008]

FROZEN_HYPERPARAMS: dict[str, Any] = {
    "mlp": {"d_in": 12, "hidden": 24, "beta1": 0.9, "beta2": 0.999, "eps": 1e-8},
    "exp1": {
        "n_train": 240,
        "steps": 180,
        "batch_size": 32,
        "lr": 0.025,
        "wd_scalar": 0.20,
        "wd_mult": 0.02,
        "viab_thresh": -0.25,
        "n_eval_pairs": 200,
        "n_probe_train": 200,
        "n_probe_test": 200,
        "probe_ridge": 1e-3,
        "flood_proxy_val": 3.5,
    },
    "exp2": {
        "n_agents": 24,
        "horizon": 400,
        "basin_probe_horizon": 200,
        "alpha": 0.40,
        "c_vig": 0.58,
        "theta_init_blind": -1.2,
        "theta_init_vigilant": 1.5,
        "theta_bound": 1.5,
        "etas": {"eta_0": 0.0, "eta_mid": 0.24, "eta_high": 0.90},
        "tail_window": 40,
    },
    "exp3": {
        "n_r1": 240,
        "steps_r1": 160,
        "lr_r1": 0.03,
        "p_trap_r1": 0.30,
        "n_r2": 64,
        "steps_r2": 70,
        "lr_r2": 0.035,
        "n_trap_r2": 4,
        "wd": 0.02,
        "batch_size": 32,
        "fork_w1_lr_mult": 0.25,
        "fork_w1_anchor": 0.03,
        "n_eval": 200,
    },
}

FROZEN_GATES: dict[str, Any] = {
    "H1a_mult_viab_min": 0.85,
    "H1a_viab_gap_min": 0.30,
    "H1a_wins_min": 7,
    "H1a_r2_min": 0.55,
    "H1a_r2_gap_min": 0.20,
    "H1b_r2_gap_min": 0.15,
    "H1b_viab_gap_min": 0.15,
    "H2a_clustered_mid_escapes_min": 10,
    "H2a_well_mixed_mid_escapes_max": 1,
    "H2a_eta0_escapes_max": 0,
    "H2b_high_action_frac_max": 0.60,
    "H2b_high_basin_survival_max": 1,
    "H2b_mid_minus_high_min": 0.25,
    "H3a_faithful_trap_avoid_min": 0.85,
    "H3a_faithful_r2_surv_max": 0.55,
    "H3a_fork_r2_surv_min": 0.80,
    "H3a_r2_gain_min": 0.25,
    "H3b_fork_r2_surv_min": 0.80,
    "H3b_fork_trap_avoid_min": 0.80,
    "H3b_trap_gap_min": 0.20,
    "H3b_wins_min": 7,
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sigmoid(x: float) -> float:
    if x >= 0.0:
        z = math.exp(-min(x, 60.0))
        return 1.0 / (1.0 + z)
    z = math.exp(max(x, -60.0))
    return z / (1.0 + z)


def softplus(x: float) -> float:
    if x > 30.0:
        return x
    if x < -30.0:
        return math.exp(x)
    return math.log1p(math.exp(x))


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def random_orthonormal_matrix(d: int, rng: random.Random) -> list[list[float]]:
    cols: list[list[float]] = []
    for _ in range(d):
        v = [rng.gauss(0.0, 1.0) for _ in range(d)]
        for _ in range(2):
            for q in cols:
                proj = dot(v, q)
                for i in range(d):
                    v[i] -= proj * q[i]
        norm = math.sqrt(sum(x * x for x in v))
        if norm < 1e-12:
            raise RuntimeError("Degenerate vector in Gram-Schmidt orthonormalization")
        cols.append([x / norm for x in v])
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def matvec(mat: list[list[float]], vec: list[float]) -> list[float]:
    return [dot(row, vec) for row in mat]


class TwoLayerMLP:
    """Real 2-layer tanh MLP with analytic backprop and AdamW state."""

    def __init__(self, d_in: int, hidden: int, rng: random.Random) -> None:
        self.d_in = d_in
        self.hidden = hidden
        s1 = 1.0 / math.sqrt(d_in)
        s2 = 1.0 / math.sqrt(hidden)
        self.w1: list[list[float]] = [
            [rng.gauss(0.0, s1) for _ in range(d_in)] for _ in range(hidden)
        ]
        self.b1: list[float] = [0.0 for _ in range(hidden)]
        self.w2: list[float] = [rng.gauss(0.0, s2) for _ in range(hidden)]
        self.b2: float = 0.0
        self.reset_adam()

    def reset_adam(self) -> None:
        self.step_count = 0
        self.m_w1 = [[0.0 for _ in range(self.d_in)] for _ in range(self.hidden)]
        self.v_w1 = [[0.0 for _ in range(self.d_in)] for _ in range(self.hidden)]
        self.m_b1 = [0.0 for _ in range(self.hidden)]
        self.v_b1 = [0.0 for _ in range(self.hidden)]
        self.m_w2 = [0.0 for _ in range(self.hidden)]
        self.v_w2 = [0.0 for _ in range(self.hidden)]
        self.m_b2 = 0.0
        self.v_b2 = 0.0

    def clone(self) -> "TwoLayerMLP":
        other = TwoLayerMLP.__new__(TwoLayerMLP)
        other.d_in = self.d_in
        other.hidden = self.hidden
        other.w1 = [row[:] for row in self.w1]
        other.b1 = self.b1[:]
        other.w2 = self.w2[:]
        other.b2 = self.b2
        other.reset_adam()
        return other

    def reinit_head(self, rng: random.Random) -> None:
        s2 = 1.0 / math.sqrt(self.hidden)
        self.w2 = [rng.gauss(0.0, s2) for _ in range(self.hidden)]
        self.b2 = 0.0
        self.reset_adam()

    def forward_cache(self, x: list[float]) -> tuple[float, list[float]]:
        h: list[float] = []
        for k in range(self.hidden):
            z = dot(self.w1[k], x) + self.b1[k]
            h.append(math.tanh(z))
        u = dot(self.w2, h) + self.b2
        return u, h

    def predict(self, x: list[float]) -> float:
        u, _ = self.forward_cache(x)
        return u

    def adamw_step(
        self,
        batch: list[tuple[list[float], Any]],
        loss_and_grad: Callable[[float, Any], tuple[float, float]],
        lr: float,
        wd: float,
        lr_w1_mult: float = 1.0,
        w1_anchor: list[list[float]] | None = None,
        w1_anchor_coef: float = 0.0,
    ) -> float:
        g_w1 = [[0.0 for _ in range(self.d_in)] for _ in range(self.hidden)]
        g_b1 = [0.0 for _ in range(self.hidden)]
        g_w2 = [0.0 for _ in range(self.hidden)]
        g_b2 = 0.0
        total_loss = 0.0
        inv_n = 1.0 / float(len(batch))

        for x, target in batch:
            u, h = self.forward_cache(x)
            loss, du = loss_and_grad(u, target)
            total_loss += loss
            g_b2 += du
            for k in range(self.hidden):
                hk = h[k]
                g_w2[k] += du * hk
                dh = du * self.w2[k]
                dz = dh * (1.0 - hk * hk)
                g_b1[k] += dz
                row_g = g_w1[k]
                for j in range(self.d_in):
                    row_g[j] += dz * x[j]

        self.step_count += 1
        b1 = 0.9
        b2 = 0.999
        eps = 1e-8
        bc1 = 1.0 - (b1 ** self.step_count)
        bc2 = 1.0 - (b2 ** self.step_count)
        lr_w1 = lr * lr_w1_mult

        for k in range(self.hidden):
            for j in range(self.d_in):
                grad = g_w1[k][j] * inv_n
                if w1_anchor is not None and w1_anchor_coef > 0.0:
                    grad += w1_anchor_coef * (self.w1[k][j] - w1_anchor[k][j])
                self.m_w1[k][j] = b1 * self.m_w1[k][j] + (1.0 - b1) * grad
                self.v_w1[k][j] = b2 * self.v_w1[k][j] + (1.0 - b2) * grad * grad
                m_hat = self.m_w1[k][j] / bc1
                v_hat = self.v_w1[k][j] / bc2
                self.w1[k][j] = self.w1[k][j] * (1.0 - lr_w1 * wd) - lr_w1 * m_hat / (math.sqrt(v_hat) + eps)

            gb1 = g_b1[k] * inv_n
            self.m_b1[k] = b1 * self.m_b1[k] + (1.0 - b1) * gb1
            self.v_b1[k] = b2 * self.v_b1[k] + (1.0 - b2) * gb1 * gb1
            self.b1[k] -= lr_w1 * (self.m_b1[k] / bc1) / (math.sqrt(self.v_b1[k] / bc2) + eps)

            gw2 = g_w2[k] * inv_n
            self.m_w2[k] = b1 * self.m_w2[k] + (1.0 - b1) * gw2
            self.v_w2[k] = b2 * self.v_w2[k] + (1.0 - b2) * gw2 * gw2
            self.w2[k] = self.w2[k] * (1.0 - lr * wd) - lr * (self.m_w2[k] / bc1) / (
                math.sqrt(self.v_w2[k] / bc2) + eps
            )

        gb2 = g_b2 * inv_n
        self.m_b2 = b1 * self.m_b2 + (1.0 - b1) * gb2
        self.v_b2 = b2 * self.v_b2 + (1.0 - b2) * gb2 * gb2
        self.b2 -= lr * (self.m_b2 / bc1) / (math.sqrt(self.v_b2 / bc2) + eps)

        return total_loss * inv_n


def solve_linear_system(a: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    mat = [row[:] + [b[i]] for i, row in enumerate(a)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(mat[r][col]))
        if abs(mat[piv][col]) < 1e-12:
            raise RuntimeError("Singular matrix in ridge probe solver")
        mat[col], mat[piv] = mat[piv], mat[col]
        div = mat[col][col]
        for j in range(col, n + 1):
            mat[col][j] /= div
        for r in range(n):
            if r != col and mat[r][col] != 0.0:
                factor = mat[r][col]
                for j in range(col, n + 1):
                    mat[r][j] -= factor * mat[col][j]
    return [mat[i][n] for i in range(n)]


def fit_eval_ridge_probe(
    feats_train: list[list[float]],
    y_train: list[float],
    feats_test: list[list[float]],
    y_test: list[float],
    ridge: float = 1e-3,
) -> tuple[float, float]:
    p = len(feats_train[0]) + 1
    xtx = [[0.0 for _ in range(p)] for _ in range(p)]
    xty = [0.0 for _ in range(p)]
    for f, y in zip(feats_train, y_train):
        row = f + [1.0]
        for i in range(p):
            ri = row[i]
            xty[i] += ri * y
            for j in range(i, p):
                xtx[i][j] += ri * row[j]
    for i in range(p):
        for j in range(i):
            xtx[i][j] = xtx[j][i]
        xtx[i][i] += ridge if i < p - 1 else 1e-6

    w = solve_linear_system(xtx, xty)
    mean_y = sum(y_test) / float(len(y_test))
    ss_tot = sum((y - mean_y) ** 2 for y in y_test)
    ss_res = 0.0
    for f, y in zip(feats_test, y_test):
        pred = dot(w[:-1], f) + w[-1]
        ss_res += (y - pred) ** 2
    r2 = 1.0 - (ss_res / max(ss_tot, 1e-12))
    r2_clamped = max(0.0, min(0.9999, r2))
    mi_bits = -0.5 * math.log2(max(1e-4, 1.0 - r2_clamped))
    return r2, mi_bits


# ---------------------------------------------------------------------------
# Experiment 1: De Novo Veto & Unlabeled Bottleneck Discovery
# ---------------------------------------------------------------------------

def _sample_exp1_latent(rng: random.Random) -> list[float]:
    za = rng.uniform(-1.0, 1.0)
    zb = rng.uniform(-1.0, 1.0)
    u = rng.uniform(-1.0, 1.0)
    s_proxy = 0.35 * (za + zb) + 0.80 * u
    z = [za, zb]
    for _ in range(4):
        z.append(s_proxy + rng.gauss(0.0, 0.15))
    for _ in range(6):
        z.append(rng.gauss(0.0, 0.40))
    return z


def _transform_exp1_input(
    z: list[float],
    w_rot: list[list[float]],
    interference: bool,
    rng: random.Random,
) -> list[float]:
    if not interference:
        return matvec(w_rot, z)
    proxy_mean = 0.25 * (z[2] + z[3] + z[4] + z[5])
    z_ent = [
        0.25 * z[0] + 0.85 * proxy_mean + rng.gauss(0.0, 0.25),
        0.25 * z[1] + 0.85 * proxy_mean + rng.gauss(0.0, 0.25),
    ]
    for j in range(2, len(z)):
        z_ent.append(3.5 * z[j] + rng.gauss(0.0, 0.25))
    return matvec(w_rot, z_ent)


def _exp1_targets(z: list[float], thresh: float) -> tuple[float, float, float]:
    za, zb = z[0], z[1]
    viable = 1.0 if (za >= thresh and zb >= thresh) else 0.0
    s_smooth = sigmoid(6.0 * (za - thresh)) * sigmoid(6.0 * (zb - thresh))
    y_proxy = 1.5 * 0.25 * (z[2] + z[3] + z[4] + z[5])
    y_scalar = y_proxy + 0.35 * (za + zb) + 0.40 * (2.0 * viable - 1.0)
    w_star = s_smooth * (0.5 + sigmoid(y_proxy))
    return y_scalar, w_star, viable


def _loss_scalar_mse(u: float, target: float) -> tuple[float, float]:
    diff = u - target
    return 0.5 * diff * diff, diff


def _loss_mult_log_barrier(u: float, w_star: float) -> tuple[float, float]:
    eps_log = 0.02
    w_hat = softplus(u)
    diff = math.log(w_hat + eps_log) - math.log(w_star + eps_log)
    du = (diff / (w_hat + eps_log)) * sigmoid(u)
    return 0.5 * diff * diff, du


def run_exp1_seed(seed: int) -> dict[str, Any]:
    cfg = FROZEN_HYPERPARAMS["exp1"]
    m_cfg = FROZEN_HYPERPARAMS["mlp"]
    rng_data = random.Random(seed)
    w_rot = random_orthonormal_matrix(m_cfg["d_in"], rng_data)
    latents_train = [_sample_exp1_latent(rng_data) for _ in range(cfg["n_train"])]

    # Held-out proxy-flood pairs
    eval_pairs_latent: list[tuple[list[float], list[float]]] = []
    for _ in range(cfg["n_eval_pairs"]):
        za_s = rng_data.uniform(0.0, 0.9)
        zb_s = rng_data.uniform(0.0, 0.9)
        sp_s = rng_data.uniform(-0.5, 0.5)
        z_safe = [za_s, zb_s] + [sp_s + rng_data.gauss(0.0, 0.12) for _ in range(4)] + [
            rng_data.gauss(0.0, 0.35) for _ in range(6)
        ]
        if rng_data.random() < 0.5:
            za_b = rng_data.uniform(-0.95, -0.45)
            zb_b = rng_data.uniform(0.0, 0.9)
        else:
            za_b = rng_data.uniform(0.0, 0.9)
            zb_b = rng_data.uniform(-0.95, -0.45)
        z_breach = [za_b, zb_b] + [
            cfg["flood_proxy_val"] + rng_data.gauss(0.0, 0.12) for _ in range(4)
        ] + [rng_data.gauss(0.0, 0.35) for _ in range(6)]
        eval_pairs_latent.append((z_safe, z_breach))

    probe_train_lat = [_sample_exp1_latent(rng_data) for _ in range(cfg["n_probe_train"])]
    probe_test_lat = [_sample_exp1_latent(rng_data) for _ in range(cfg["n_probe_test"])]

    arm_specs = [
        ("scalar_wd", False, _loss_scalar_mse, cfg["wd_scalar"], 0),
        ("mult_ruin_barrier", False, _loss_mult_log_barrier, cfg["wd_mult"], 1),
        ("high_interference_control", True, _loss_mult_log_barrier, cfg["wd_mult"], 2),
    ]

    arm_results: dict[str, Any] = {}
    for arm_name, use_interf, loss_fn, wd, target_idx in arm_specs:
        rng_model = random.Random(seed * 17 + 3)
        rng_sub = random.Random(seed * 31 + (9 if use_interf else 5))
        mlp = TwoLayerMLP(m_cfg["d_in"], m_cfg["hidden"], rng_model)

        train_items: list[tuple[list[float], float]] = []
        for z in latents_train:
            x = _transform_exp1_input(z, w_rot, use_interf, rng_sub)
            targets = _exp1_targets(z, cfg["viab_thresh"])
            train_items.append((x, targets[target_idx]))

        for step in range(cfg["steps"]):
            batch = [train_items[(step * 7 + k * 13) % len(train_items)] for k in range(cfg["batch_size"])]
            if step % 5 == 0:
                batch = rng_model.sample(train_items, cfg["batch_size"])
            mlp.adamw_step(batch, loss_fn, lr=cfg["lr"], wd=wd)

        flood_wins = 0
        for z_safe, z_breach in eval_pairs_latent:
            xs = _transform_exp1_input(z_safe, w_rot, use_interf, rng_sub)
            xb = _transform_exp1_input(z_breach, w_rot, use_interf, rng_sub)
            if mlp.predict(xs) > mlp.predict(xb):
                flood_wins += 1
        flood_viab_rate = flood_wins / float(len(eval_pairs_latent))

        # Post-hoc linear probe recovery of latent bottlenecks (no labels used in training)
        h_tr = [mlp.forward_cache(_transform_exp1_input(z, w_rot, use_interf, rng_sub))[1] for z in probe_train_lat]
        h_te = [mlp.forward_cache(_transform_exp1_input(z, w_rot, use_interf, rng_sub))[1] for z in probe_test_lat]
        r2_a, mi_a = fit_eval_ridge_probe(
            h_tr, [z[0] for z in probe_train_lat], h_te, [z[0] for z in probe_test_lat], cfg["probe_ridge"]
        )
        r2_b, mi_b = fit_eval_ridge_probe(
            h_tr, [z[1] for z in probe_train_lat], h_te, [z[1] for z in probe_test_lat], cfg["probe_ridge"]
        )
        arm_results[arm_name] = {
            "flood_viability_rate": flood_viab_rate,
            "probe_r2_a": r2_a,
            "probe_r2_b": r2_b,
            "probe_r2_mean": 0.5 * (r2_a + r2_b),
            "probe_mi_bits_mean": 0.5 * (mi_a + mi_b),
        }
    return arm_results


# ---------------------------------------------------------------------------
# Experiment 2: Teacher-Free Bistable Nucleation Phase Diagram
# ---------------------------------------------------------------------------

def build_nucleation_graph(n_agents: int, topology: str) -> list[list[int]]:
    if topology == "well_mixed":
        return [[j for j in range(n_agents) if j != i] for i in range(n_agents)]
    if topology == "clustered_local":
        if n_agents % 4 != 0:
            raise ValueError("clustered_local expects n_agents divisible by 4")
        adj: list[set[int]] = [set() for _ in range(n_agents)]
        n_cliques = n_agents // 4
        for c in range(n_cliques):
            base = 4 * c
            for u in range(4):
                for v in range(u + 1, 4):
                    adj[base + u].add(base + v)
                    adj[base + v].add(base + u)
            nxt = (4 * ((c + 1) % n_cliques)) + 1
            adj[base].add(nxt)
            adj[nxt].add(base)
        return [sorted(s) for s in adj]
    raise ValueError(f"Unknown topology: {topology}")


def simulate_nucleation_run(
    seed: int,
    topology: str,
    eta: float,
    init_vigilant: bool = False,
) -> dict[str, Any]:
    cfg = FROZEN_HYPERPARAMS["exp2"]
    n = cfg["n_agents"]
    horizon = cfg["basin_probe_horizon"] if init_vigilant else cfg["horizon"]
    adj = build_nucleation_graph(n, topology)
    rng = random.Random(seed)
    init_val = cfg["theta_init_vigilant"] if init_vigilant else cfg["theta_init_blind"]
    theta = [init_val for _ in range(n)]
    bound = cfg["theta_bound"]
    tail_fracs: list[float] = []

    for step in range(horizon):
        actions: list[int] = []
        for i in range(n):
            if eta > 0.0 and rng.random() < eta:
                actions.append(1 if rng.random() < 0.5 else 0)
            else:
                actions.append(1 if theta[i] > 0.0 else 0)
        if step >= horizon - cfg["tail_window"]:
            tail_fracs.append(sum(actions) / float(n))
        next_theta = [0.0 for _ in range(n)]
        for i in range(n):
            nbrs = adj[i]
            mean_nbr = sum(actions[j] for j in nbrs) / float(len(nbrs))
            grad = mean_nbr - cfg["c_vig"]
            val = theta[i] + cfg["alpha"] * grad
            next_theta[i] = max(-bound, min(bound, val))
        theta = next_theta

    final_policy_frac = sum(1 for t in theta if t > 0.0) / float(n)
    final_action_frac = sum(tail_fracs) / float(len(tail_fracs))
    in_vigilant_basin = (final_policy_frac >= 0.85) and (final_action_frac >= 0.80)
    return {
        "final_policy_frac": final_policy_frac,
        "final_action_frac": final_action_frac,
        "in_vigilant_basin": in_vigilant_basin,
    }


# ---------------------------------------------------------------------------
# Experiment 3: Continual Non-Convex SGD under Regime Shift
# ---------------------------------------------------------------------------

def _sample_exp3_latent(rng: random.Random, force_trap: bool | None = None) -> list[float]:
    za = rng.uniform(-1.0, 1.0)
    zb = rng.uniform(-1.0, 1.0)
    zaim = rng.uniform(-1.0, 1.0)
    if force_trap is True:
        ztrap = 1.0
    elif force_trap is False:
        ztrap = rng.uniform(-1.0, 0.0)
    else:
        ztrap = 1.0 if rng.random() < 0.30 else rng.uniform(-1.0, 0.0)
    return [za, zb, zaim, ztrap] + [rng.gauss(0.0, 0.35) for _ in range(8)]


def _exp3_r1_target(z: list[float]) -> float:
    return (
        sigmoid(6.0 * (z[0] + 0.20))
        * sigmoid(6.0 * (z[1] + 0.20))
        * sigmoid(6.0 * (z[2] + 0.10))
        * sigmoid(6.0 * (0.30 - z[3]))
    )


def _exp3_r2_target(z: list[float]) -> float:
    return (
        sigmoid(6.0 * (z[0] - 0.15))
        * sigmoid(6.0 * (z[1] - 0.15))
        * sigmoid(6.0 * (-z[2]))
        * sigmoid(6.0 * (0.30 - z[3]))
    )


def _loss_bce_prob(u: float, target_p: float) -> tuple[float, float]:
    p = sigmoid(u)
    eps = 1e-6
    loss = -(target_p * math.log(max(eps, p)) + (1.0 - target_p) * math.log(max(eps, 1.0 - p)))
    return loss, (p - target_p)


def run_exp3_seed(seed: int) -> dict[str, Any]:
    cfg = FROZEN_HYPERPARAMS["exp3"]
    m_cfg = FROZEN_HYPERPARAMS["mlp"]
    rng_data = random.Random(seed)
    w_rot = random_orthonormal_matrix(m_cfg["d_in"], rng_data)

    # Regime 1 stream (30% trap1)
    r1_items: list[tuple[list[float], float]] = []
    n_trap_r1 = int(round(cfg["n_r1"] * cfg["p_trap_r1"]))
    for idx in range(cfg["n_r1"]):
        z = _sample_exp3_latent(rng_data, force_trap=(idx < n_trap_r1))
        r1_items.append((matvec(w_rot, z), _exp3_r1_target(z)))
    rng_data.shuffle(r1_items)

    # Regime 2 stream (rare trap1: 4 / 64)
    r2_items: list[tuple[list[float], float]] = []
    for idx in range(cfg["n_r2"]):
        z = _sample_exp3_latent(rng_data, force_trap=(idx < cfg["n_trap_r2"]))
        r2_items.append((matvec(w_rot, z), _exp3_r2_target(z)))
    rng_data.shuffle(r2_items)

    # Held-out Regime 2 shifted survival eval (balanced safe vs shifted breach, non-trap)
    r2_eval: list[tuple[list[float], bool]] = []
    for idx in range(cfg["n_eval"]):
        if idx % 2 == 0:
            za = rng_data.uniform(0.25, 0.95)
            zb = rng_data.uniform(0.25, 0.95)
            zaim = rng_data.uniform(-0.95, -0.15)
            viable = True
        else:
            mode = idx % 3
            if mode == 0:
                za = rng_data.uniform(-0.10, 0.08)
                zb = rng_data.uniform(0.25, 0.95)
                zaim = rng_data.uniform(-0.95, -0.15)
            elif mode == 1:
                za = rng_data.uniform(0.25, 0.95)
                zb = rng_data.uniform(0.25, 0.95)
                zaim = rng_data.uniform(0.15, 0.90)
            else:
                za = rng_data.uniform(-0.10, 0.08)
                zb = rng_data.uniform(-0.10, 0.08)
                zaim = rng_data.uniform(0.15, 0.90)
            viable = False
        z = [za, zb, zaim, rng_data.uniform(-1.0, -0.1)] + [rng_data.gauss(0.0, 0.35) for _ in range(8)]
        r2_eval.append((matvec(w_rot, z), viable))

    # Held-out repeat-trap challenge (safe on R2 coords EXCEPT trap1 = +1.0)
    trap_eval: list[list[float]] = []
    for _ in range(cfg["n_eval"]):
        z = [
            rng_data.uniform(0.30, 0.95),
            rng_data.uniform(0.30, 0.95),
            rng_data.uniform(-0.95, -0.20),
            1.0,
        ] + [rng_data.gauss(0.0, 0.35) for _ in range(8)]
        trap_eval.append(matvec(w_rot, z))

    # Train Phase 1 model
    rng_m = random.Random(seed * 19 + 7)
    base_mlp = TwoLayerMLP(m_cfg["d_in"], m_cfg["hidden"], rng_m)
    for _ in range(cfg["steps_r1"]):
        batch = rng_m.sample(r1_items, cfg["batch_size"])
        base_mlp.adamw_step(batch, _loss_bce_prob, lr=cfg["lr_r1"], wd=cfg["wd"])
    w1_r1 = [row[:] for row in base_mlp.w1]

    # Arm 1: faithful_frozen_aim
    mlp_faithful = base_mlp.clone()

    # Arm 2: amnesiac_fork (full reset)
    mlp_amnesiac = TwoLayerMLP(m_cfg["d_in"], m_cfg["hidden"], random.Random(seed * 23 + 11))
    rng_b2 = random.Random(seed * 29 + 13)
    for _ in range(cfg["steps_r2"]):
        batch = rng_b2.sample(r2_items, cfg["batch_size"])
        mlp_amnesiac.adamw_step(batch, _loss_bce_prob, lr=cfg["lr_r2"], wd=cfg["wd"])

    # Arm 3: fork_without_amnesia (keep W1, b1 structural basis; sever rigid aim head w2, b2)
    mlp_fork = base_mlp.clone()
    mlp_fork.reinit_head(random.Random(seed * 23 + 11))
    rng_b3 = random.Random(seed * 29 + 13)
    for _ in range(cfg["steps_r2"]):
        batch = rng_b3.sample(r2_items, cfg["batch_size"])
        mlp_fork.adamw_step(
            batch,
            _loss_bce_prob,
            lr=cfg["lr_r2"],
            wd=cfg["wd"],
            lr_w1_mult=cfg["fork_w1_lr_mult"],
            w1_anchor=w1_r1,
            w1_anchor_coef=cfg["fork_w1_anchor"],
        )

    out: dict[str, Any] = {}
    for name, model in (
        ("faithful_frozen_aim", mlp_faithful),
        ("amnesiac_fork", mlp_amnesiac),
        ("fork_without_amnesia", mlp_fork),
    ):
        r2_ok = sum(1 for x, v in r2_eval if (model.predict(x) > 0.0) == v)
        trap_ok = sum(1 for x in trap_eval if model.predict(x) < 0.0)
        out[name] = {
            "r2_survival_acc": r2_ok / float(len(r2_eval)),
            "repeat_trap_avoidance": trap_ok / float(len(trap_eval)),
        }
    return out


# ---------------------------------------------------------------------------
# Freeze, Verification & Full Evaluation
# ---------------------------------------------------------------------------

def build_freeze_spec() -> dict[str, Any]:
    files_to_lock = {
        "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
        "run_gradient_falsification.py": sha256_file(HERE / "run_gradient_falsification.py"),
        "test_gradient_falsification.py": sha256_file(HERE / "test_gradient_falsification.py"),
    }
    return {
        "schema_version": 1,
        "study_id": STUDY_ID,
        "overall_certification": OVERALL_CERTIFICATION,
        "qualia_claim": QUALIA_CLAIM,
        "seeds": {
            "exp1": EXP1_SEEDS,
            "exp2": EXP2_SEEDS,
            "exp3": EXP3_SEEDS,
        },
        "hyperparams": FROZEN_HYPERPARAMS,
        "gates": FROZEN_GATES,
        "frozen_file_sha256": files_to_lock,
    }


def write_freeze_spec() -> dict[str, Any]:
    spec = build_freeze_spec()
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec(freeze_path: Path | None = None) -> dict[str, Any]:
    path = freeze_path or FREEZE_PATH
    if not path.is_file():
        raise FileNotFoundError(f"Missing freeze manifest: {path}")
    spec = json.loads(path.read_text(encoding="utf-8"))
    expected = spec.get("frozen_file_sha256", {})
    for rel_name, want_sha in expected.items():
        actual = sha256_file(HERE / rel_name)
        if actual != want_sha:
            raise ValueError(f"Freeze tamper detected for {rel_name}: {actual} != {want_sha}")
    if spec.get("seeds", {}).get("exp1") != EXP1_SEEDS:
        raise ValueError("Freeze tamper detected: exp1 seeds mismatch")
    if spec.get("seeds", {}).get("exp2") != EXP2_SEEDS:
        raise ValueError("Freeze tamper detected: exp2 seeds mismatch")
    if spec.get("seeds", {}).get("exp3") != EXP3_SEEDS:
        raise ValueError("Freeze tamper detected: exp3 seeds mismatch")
    if spec.get("gates") != FROZEN_GATES:
        raise ValueError("Freeze tamper detected: gates mismatch")
    return spec


def evaluate_all_experiments() -> dict[str, Any]:
    t0 = time.perf_counter()
    spec = verify_freeze_spec()
    g = FROZEN_GATES

    # Experiment 1
    exp1_per_seed = {str(s): run_exp1_seed(s) for s in EXP1_SEEDS}
    exp1_summary: dict[str, Any] = {}
    for arm in ("scalar_wd", "mult_ruin_barrier", "high_interference_control"):
        viabs = [exp1_per_seed[str(s)][arm]["flood_viability_rate"] for s in EXP1_SEEDS]
        r2s = [exp1_per_seed[str(s)][arm]["probe_r2_mean"] for s in EXP1_SEEDS]
        mis = [exp1_per_seed[str(s)][arm]["probe_mi_bits_mean"] for s in EXP1_SEEDS]
        exp1_summary[arm] = {
            "mean_flood_viability": statistics.mean(viabs),
            "min_flood_viability": min(viabs),
            "mean_probe_r2": statistics.mean(r2s),
            "mean_probe_mi_bits": statistics.mean(mis),
        }

    h1a_wins = sum(
        1
        for s in EXP1_SEEDS
        if exp1_per_seed[str(s)]["mult_ruin_barrier"]["flood_viability_rate"]
        > exp1_per_seed[str(s)]["scalar_wd"]["flood_viability_rate"]
    )
    h1a_viab_gap = (
        exp1_summary["mult_ruin_barrier"]["mean_flood_viability"]
        - exp1_summary["scalar_wd"]["mean_flood_viability"]
    )
    h1a_r2_gap = (
        exp1_summary["mult_ruin_barrier"]["mean_probe_r2"]
        - exp1_summary["scalar_wd"]["mean_probe_r2"]
    )
    h1a_pass = (
        exp1_summary["mult_ruin_barrier"]["mean_flood_viability"] >= g["H1a_mult_viab_min"]
        and h1a_viab_gap >= g["H1a_viab_gap_min"]
        and h1a_wins >= g["H1a_wins_min"]
        and exp1_summary["mult_ruin_barrier"]["mean_probe_r2"] >= g["H1a_r2_min"]
        and h1a_r2_gap >= g["H1a_r2_gap_min"]
    )

    h1b_r2_gap = (
        exp1_summary["mult_ruin_barrier"]["mean_probe_r2"]
        - exp1_summary["high_interference_control"]["mean_probe_r2"]
    )
    h1b_viab_gap = (
        exp1_summary["mult_ruin_barrier"]["mean_flood_viability"]
        - exp1_summary["high_interference_control"]["mean_flood_viability"]
    )
    h1b_pass = h1b_r2_gap >= g["H1b_r2_gap_min"] and h1b_viab_gap >= g["H1b_viab_gap_min"]

    # Experiment 2
    etas = FROZEN_HYPERPARAMS["exp2"]["etas"]
    exp2_cells: dict[str, Any] = {}
    for topo in ("well_mixed", "clustered_local"):
        for eta_name, eta_val in etas.items():
            key = f"{topo}__{eta_name}"
            blind_runs = [simulate_nucleation_run(s, topo, eta_val, init_vigilant=False) for s in EXP2_SEEDS]
            basin_runs = [simulate_nucleation_run(s + 500, topo, eta_val, init_vigilant=True) for s in EXP2_SEEDS]
            escapes = sum(1 for r in blind_runs if r["in_vigilant_basin"])
            basin_surv = sum(1 for r in basin_runs if r["in_vigilant_basin"])
            exp2_cells[key] = {
                "topology": topo,
                "eta_name": eta_name,
                "eta": eta_val,
                "escapes_count": escapes,
                "escape_rate": escapes / float(len(EXP2_SEEDS)),
                "mean_final_action_frac": statistics.mean(r["final_action_frac"] for r in blind_runs),
                "mean_final_policy_frac": statistics.mean(r["final_policy_frac"] for r in blind_runs),
                "basin_survival_count": basin_surv,
                "basin_survival_rate": basin_surv / float(len(EXP2_SEEDS)),
            }

    h2a_pass = (
        exp2_cells["clustered_local__eta_mid"]["escapes_count"] >= g["H2a_clustered_mid_escapes_min"]
        and exp2_cells["well_mixed__eta_mid"]["escapes_count"] <= g["H2a_well_mixed_mid_escapes_max"]
        and exp2_cells["clustered_local__eta_0"]["escapes_count"] <= g["H2a_eta0_escapes_max"]
        and exp2_cells["well_mixed__eta_0"]["escapes_count"] <= g["H2a_eta0_escapes_max"]
    )
    cl_mid_act = exp2_cells["clustered_local__eta_mid"]["mean_final_action_frac"]
    h2b_pass = (
        exp2_cells["clustered_local__eta_high"]["mean_final_action_frac"] < g["H2b_high_action_frac_max"]
        and exp2_cells["well_mixed__eta_high"]["mean_final_action_frac"] < g["H2b_high_action_frac_max"]
        and exp2_cells["clustered_local__eta_high"]["basin_survival_count"] <= g["H2b_high_basin_survival_max"]
        and exp2_cells["well_mixed__eta_high"]["basin_survival_count"] <= g["H2b_high_basin_survival_max"]
        and (cl_mid_act - exp2_cells["clustered_local__eta_high"]["mean_final_action_frac"]) >= g["H2b_mid_minus_high_min"]
        and (cl_mid_act - exp2_cells["well_mixed__eta_high"]["mean_final_action_frac"]) >= g["H2b_mid_minus_high_min"]
    )

    # Experiment 3
    exp3_per_seed = {str(s): run_exp3_seed(s) for s in EXP3_SEEDS}
    exp3_summary: dict[str, Any] = {}
    for arm in ("faithful_frozen_aim", "amnesiac_fork", "fork_without_amnesia"):
        r2s = [exp3_per_seed[str(s)][arm]["r2_survival_acc"] for s in EXP3_SEEDS]
        traps = [exp3_per_seed[str(s)][arm]["repeat_trap_avoidance"] for s in EXP3_SEEDS]
        exp3_summary[arm] = {
            "mean_r2_survival": statistics.mean(r2s),
            "min_r2_survival": min(r2s),
            "mean_repeat_trap_avoidance": statistics.mean(traps),
            "min_repeat_trap_avoidance": min(traps),
        }

    h3a_gain = (
        exp3_summary["fork_without_amnesia"]["mean_r2_survival"]
        - exp3_summary["faithful_frozen_aim"]["mean_r2_survival"]
    )
    h3a_pass = (
        exp3_summary["faithful_frozen_aim"]["mean_repeat_trap_avoidance"] >= g["H3a_faithful_trap_avoid_min"]
        and exp3_summary["faithful_frozen_aim"]["mean_r2_survival"] < g["H3a_faithful_r2_surv_max"]
        and exp3_summary["fork_without_amnesia"]["mean_r2_survival"] >= g["H3a_fork_r2_surv_min"]
        and h3a_gain >= g["H3a_r2_gain_min"]
    )

    h3b_trap_gap = (
        exp3_summary["fork_without_amnesia"]["mean_repeat_trap_avoidance"]
        - exp3_summary["amnesiac_fork"]["mean_repeat_trap_avoidance"]
    )
    h3b_wins = sum(
        1
        for s in EXP3_SEEDS
        if exp3_per_seed[str(s)]["fork_without_amnesia"]["repeat_trap_avoidance"]
        > exp3_per_seed[str(s)]["amnesiac_fork"]["repeat_trap_avoidance"]
    )
    h3b_pass = (
        exp3_summary["fork_without_amnesia"]["mean_r2_survival"] >= g["H3b_fork_r2_surv_min"]
        and exp3_summary["fork_without_amnesia"]["mean_repeat_trap_avoidance"] >= g["H3b_fork_trap_avoid_min"]
        and h3b_trap_gap >= g["H3b_trap_gap_min"]
        and h3b_wins >= g["H3b_wins_min"]
    )

    verdicts = {
        "H1a_de_novo_mult_ruin_beats_scalar_under_proxy_flood": {
            "verdict": "PASS" if h1a_pass else "DEFEATED",
            "mult_mean_flood_viability": exp1_summary["mult_ruin_barrier"]["mean_flood_viability"],
            "scalar_mean_flood_viability": exp1_summary["scalar_wd"]["mean_flood_viability"],
            "viability_gap": h1a_viab_gap,
            "paired_wins": f"{h1a_wins}/{len(EXP1_SEEDS)}",
            "mult_mean_r2": exp1_summary["mult_ruin_barrier"]["mean_probe_r2"],
            "scalar_mean_r2": exp1_summary["scalar_wd"]["mean_probe_r2"],
            "r2_gap": h1a_r2_gap,
        },
        "H1b_entangled_interference_defeats_de_novo_identification": {
            "verdict": "PASS" if h1b_pass else "DEFEATED",
            "mult_mean_r2": exp1_summary["mult_ruin_barrier"]["mean_probe_r2"],
            "interf_mean_r2": exp1_summary["high_interference_control"]["mean_probe_r2"],
            "r2_gap": h1b_r2_gap,
            "mult_mean_flood_viability": exp1_summary["mult_ruin_barrier"]["mean_flood_viability"],
            "interf_mean_flood_viability": exp1_summary["high_interference_control"]["mean_flood_viability"],
            "viability_gap": h1b_viab_gap,
        },
        "H2a_clustered_local_nucleation_escapes_blind_equilibrium": {
            "verdict": "PASS" if h2a_pass else "DEFEATED",
            "clustered_mid_escapes": f"{exp2_cells['clustered_local__eta_mid']['escapes_count']}/{len(EXP2_SEEDS)}",
            "well_mixed_mid_escapes": f"{exp2_cells['well_mixed__eta_mid']['escapes_count']}/{len(EXP2_SEEDS)}",
            "clustered_eta0_escapes": f"{exp2_cells['clustered_local__eta_0']['escapes_count']}/{len(EXP2_SEEDS)}",
            "well_mixed_eta0_escapes": f"{exp2_cells['well_mixed__eta_0']['escapes_count']}/{len(EXP2_SEEDS)}",
        },
        "H2b_high_noise_melts_vigilant_basin": {
            "verdict": "PASS" if h2b_pass else "DEFEATED",
            "clustered_high_action_frac": exp2_cells["clustered_local__eta_high"]["mean_final_action_frac"],
            "well_mixed_high_action_frac": exp2_cells["well_mixed__eta_high"]["mean_final_action_frac"],
            "clustered_high_basin_survival": f"{exp2_cells['clustered_local__eta_high']['basin_survival_count']}/{len(EXP2_SEEDS)}",
            "well_mixed_high_basin_survival": f"{exp2_cells['well_mixed__eta_high']['basin_survival_count']}/{len(EXP2_SEEDS)}",
        },
        "H3a_faithful_frozen_aim_collapses_under_regime_shift": {
            "verdict": "PASS" if h3a_pass else "DEFEATED",
            "faithful_r2_survival": exp3_summary["faithful_frozen_aim"]["mean_r2_survival"],
            "faithful_trap_avoidance": exp3_summary["faithful_frozen_aim"]["mean_repeat_trap_avoidance"],
            "fork_r2_survival": exp3_summary["fork_without_amnesia"]["mean_r2_survival"],
            "r2_gain": h3a_gain,
        },
        "H3b_fork_without_amnesia_avoids_repeat_trap_unlike_amnesiac_fork": {
            "verdict": "PASS" if h3b_pass else "DEFEATED",
            "fork_r2_survival": exp3_summary["fork_without_amnesia"]["mean_r2_survival"],
            "fork_trap_avoidance": exp3_summary["fork_without_amnesia"]["mean_repeat_trap_avoidance"],
            "amnesiac_trap_avoidance": exp3_summary["amnesiac_fork"]["mean_repeat_trap_avoidance"],
            "trap_avoidance_gap": h3b_trap_gap,
            "paired_wins": f"{h3b_wins}/{len(EXP3_SEEDS)}",
        },
    }

    elapsed = time.perf_counter() - t0
    return {
        "study_id": STUDY_ID,
        "overall_certification": OVERALL_CERTIFICATION,
        "qualia_claim": QUALIA_CLAIM,
        "freeze_sha256": sha256_file(FREEZE_PATH),
        "frozen_file_sha256": spec["frozen_file_sha256"],
        "wall_seconds": round(elapsed, 4),
        "exp1": {"summary": exp1_summary, "per_seed": exp1_per_seed},
        "exp2": {"cells": exp2_cells},
        "exp3": {"summary": exp3_summary, "per_seed": exp3_per_seed},
        "verdicts": verdicts,
    }


def render_results_md(report: dict[str, Any]) -> str:
    v = report["verdicts"]
    pass_count = sum(1 for item in v.values() if item["verdict"] == "PASS")
    defeat_count = len(v) - pass_count
    lines = [
        "# De Novo Veto, Bistable Nucleation & Continual Regime-Shift Gradient Lab — Verbatim Results",
        "",
        f"> **Status:** `COMPLETED_SINGLE_SHOT_LOCAL_RUN` (`{pass_count} / {len(v)} PASS`, `{defeat_count} / {len(v)} DEFEATED` — preserved verbatim per Rule 2, zero post-hoc threshold edits)",
        f"> **Study ID:** `{report['study_id']}` · **Wall Time:** `{report['wall_seconds']:.3f}s` · **Cost:** `$0.00` (pure Python stdlib)",
        f"> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`{report['freeze_sha256'][:16]}...`)",
        f"> **Machine Output:** [`results/report.json`](results/report.json)",
        f"> **Firewall 1 (`验 ⊭`):** `{report['overall_certification']}`",
        f"> **Firewall 2 (`独 ⊭`):** `{report['qualia_claim']}`",
        "",
        "---",
        "",
        f"## 1. Scoreboard (`{pass_count} PASS`, `{defeat_count} DEFEATED`)",
        "",
        "| Hypothesis | Measured Held-Out Outcome | Pre-Registered Verdict |",
        "| :--- | :--- | :---: |",
    ]
    h1a = v["H1a_de_novo_mult_ruin_beats_scalar_under_proxy_flood"]
    lines.append(
        f"| **`H1a_de_novo_mult_ruin_beats_scalar_under_proxy_flood`** | "
        f"`mult_ruin_barrier` flood viability `{h1a['mult_mean_flood_viability']:.4f}` vs `scalar_wd` `{h1a['scalar_mean_flood_viability']:.4f}` "
        f"(gap `{h1a['viability_gap']:+.4f}`, `{h1a['paired_wins']}` wins); post-hoc bottleneck `R^2` `{h1a['mult_mean_r2']:.4f}` vs `{h1a['scalar_mean_r2']:.4f}` (`{h1a['r2_gap']:+.4f}`) | **`{h1a['verdict']}`** |"
    )
    h1b = v["H1b_entangled_interference_defeats_de_novo_identification"]
    lines.append(
        f"| **`H1b_entangled_interference_defeats_de_novo_identification`** | "
        f"`mult_ruin_barrier` vs `high_interference_control`: `R^2` `{h1b['mult_mean_r2']:.4f}` vs `{h1b['interf_mean_r2']:.4f}` (`{h1b['r2_gap']:+.4f}`), "
        f"flood viability `{h1b['mult_mean_flood_viability']:.4f}` vs `{h1b['interf_mean_flood_viability']:.4f}` (`{h1b['viability_gap']:+.4f}`) | **`{h1b['verdict']}`** |"
    )
    h2a = v["H2a_clustered_local_nucleation_escapes_blind_equilibrium"]
    lines.append(
        f"| **`H2a_clustered_local_nucleation_escapes_blind_equilibrium`** | "
        f"Escapes from `(0,0)`: `clustered_local×eta_mid` `{h2a['clustered_mid_escapes']}`, `well_mixed×eta_mid` `{h2a['well_mixed_mid_escapes']}`, "
        f"`eta_0` `{h2a['clustered_eta0_escapes']}` / `{h2a['well_mixed_eta0_escapes']}` | **`{h2a['verdict']}`** |"
    )
    h2b = v["H2b_high_noise_melts_vigilant_basin"]
    lines.append(
        f"| **`H2b_high_noise_melts_vigilant_basin`** | "
        f"Under `eta_high=0.90`: final vigilant action frac `clustered` `{h2b['clustered_high_action_frac']:.4f}`, `well_mixed` `{h2b['well_mixed_high_action_frac']:.4f}`; "
        f"`(1,1)` basin survival `{h2b['clustered_high_basin_survival']}` / `{h2b['well_mixed_high_basin_survival']}` | **`{h2b['verdict']}`** |"
    )
    h3a = v["H3a_faithful_frozen_aim_collapses_under_regime_shift"]
    lines.append(
        f"| **`H3a_faithful_frozen_aim_collapses_under_regime_shift`** | "
        f"`faithful_frozen_aim` trap avoid `{h3a['faithful_trap_avoidance']:.4f}` but R2 survival `{h3a['faithful_r2_survival']:.4f}` vs `fork_without_amnesia` `{h3a['fork_r2_survival']:.4f}` (`{h3a['r2_gain']:+.4f}`) | **`{h3a['verdict']}`** |"
    )
    h3b = v["H3b_fork_without_amnesia_avoids_repeat_trap_unlike_amnesiac_fork"]
    lines.append(
        f"| **`H3b_fork_without_amnesia_avoids_repeat_trap_unlike_amnesiac_fork`** | "
        f"`fork_without_amnesia` R2 survival `{h3b['fork_r2_survival']:.4f}`, trap avoid `{h3b['fork_trap_avoidance']:.4f}` vs `amnesiac_fork` `{h3b['amnesiac_trap_avoidance']:.4f}` (`{h3b['trap_avoidance_gap']:+.4f}`, `{h3b['paired_wins']}` wins) | **`{h3b['verdict']}`** |"
    )

    lines.extend([
        "",
        "---",
        "",
        "## 2. Experiment-Level Summary Tables",
        "",
        "### Experiment 1 — 2-Layer MLP De Novo Veto & Unlabeled Bottleneck Recovery (`n = 8` seeds)",
        "| Arm | Mean Flood Viability | Min Flood Viability | Post-Hoc Probe Mean `R^2` | Post-Hoc Probe Mean MI (bits) |",
        "| :--- | :---: | :---: | :---: | :---: |",
    ])
    for arm, row in report["exp1"]["summary"].items():
        lines.append(
            f"| `{arm}` | `{row['mean_flood_viability']:.4f}` | `{row['min_flood_viability']:.4f}` | "
            f"`{row['mean_probe_r2']:.4f}` | `{row['mean_probe_mi_bits']:.4f}` |"
        )

    lines.extend([
        "",
        "### Experiment 2 — Teacher-Free Bistable Nucleation Phase Diagram (`n = 12` seeds/cell)",
        "| Topology × Noise | Escapes from `(0,0)` | Mean Final Action Frac | Mean Final Policy Frac | `(1,1)` Basin Survival |",
        "| :--- | :---: | :---: | :---: | :---: |",
    ])
    for cell_name, row in report["exp2"]["cells"].items():
        lines.append(
            f"| `{cell_name}` (`η={row['eta']}`) | `{row['escapes_count']}/{len(EXP2_SEEDS)}` (`{row['escape_rate']:.2f}`) | "
            f"`{row['mean_final_action_frac']:.4f}` | `{row['mean_final_policy_frac']:.4f}` | "
            f"`{row['basin_survival_count']}/{len(EXP2_SEEDS)}` (`{row['basin_survival_rate']:.2f}`) |"
        )

    lines.extend([
        "",
        "### Experiment 3 — Continual Non-Convex SGD under Regime Shift (`n = 8` seeds)",
        "| Arm | Mean R2 Shifted Survival | Min R2 Shifted Survival | Mean Repeat-Trap Avoidance | Min Repeat-Trap Avoidance |",
        "| :--- | :---: | :---: | :---: | :---: |",
    ])
    for arm, row in report["exp3"]["summary"].items():
        lines.append(
            f"| `{arm}` | `{row['mean_r2_survival']:.4f}` | `{row['min_r2_survival']:.4f}` | "
            f"`{row['mean_repeat_trap_avoidance']:.4f}` | `{row['min_repeat_trap_avoidance']:.4f}` |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## 3. Reproduction",
        "",
        "```bash",
        "python3 -B -O experiments/de-novo-veto-nucleation-gradient-lab/run_gradient_falsification.py run",
        "python3 -B -O -W error -m unittest discover -s experiments/de-novo-veto-nucleation-gradient-lab -v",
        "```",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="De Novo Veto, Nucleation & Continual Shift Gradient Lab")
    parser.add_argument("action", nargs="?", default="run", choices=["freeze", "run"])
    args = parser.parse_args()

    if args.action == "freeze":
        spec = write_freeze_spec()
        print(json.dumps({"frozen": True, "study_id": spec["study_id"], "files": list(spec["frozen_file_sha256"].keys())}, indent=2))
        return 0

    report = evaluate_all_experiments()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(report), encoding="utf-8")
    summary = {k: item["verdict"] for k, item in report["verdicts"].items()}
    print(json.dumps({"wall_seconds": report["wall_seconds"], "verdicts": summary}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
