#!/usr/bin/env python3
"""Pre-registered CPU boundary lab for Transition-Gluing Split, Stabilization
Illusion vs. Embodied Scars, Codimension Routing, and Pinch-Off Walls (`LAB-TGS-v1`).

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O run_lab.py`
with zero bare `assert` statements and `torch.set_num_threads(2)`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
import torch
import torch.nn as nn

torch.set_num_threads(2)

LAB_DIR = Path(__file__).resolve().parent
PROTOCOL_VERSION = "LAB-TGS-v1"
FROZEN_DESIGN_SHA256 = "c2e631d9e8a7f6abcc7f2a6a69d06bef1ddda6025c1f3cff258b44ce532133f1"

DEV_SEEDS = [101, 102, 103]
HELDOUT_SEEDS_EXP1 = list(range(60001, 60013))  # N = 12
HELDOUT_SEEDS_EXP2 = list(range(61001, 61009))  # N = 8
HELDOUT_SEEDS_EXP3 = list(range(62001, 62009))  # N = 8


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sign_test_one_sided_p(wins: int, losses: int) -> float:
    """Exact one-sided binomial sign test P(K >= wins | n = wins + losses, p = 0.5)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return float(total / (2 ** n))


def paired_t_stat(diffs: Sequence[float]) -> float:
    """Paired one-sample t-statistic for mean(diffs) / se(diffs)."""
    arr = np.asarray(diffs, dtype=np.float64)
    if len(arr) < 2:
        return 0.0
    std = float(np.std(arr, ddof=1))
    return float(np.mean(arr) / (std / math.sqrt(len(arr)) + 1e-12))


def mean_std(vals: Sequence[float]) -> Tuple[float, float]:
    """Return (mean, population std) as plain Python floats."""
    arr = np.asarray(vals, dtype=np.float64)
    return float(np.mean(arr)), float(np.std(arr))


def roc_auc_exact(scores: np.ndarray, labels: np.ndarray) -> float:
    """Exact rank-based ROC-AUC for binary labels in {0, 1}."""
    pos = scores[labels == 1]
    neg = scores[labels == 0]
    wins = np.mean(pos[:, None] > neg[None, :]) + 0.5 * np.mean(pos[:, None] == neg[None, :])
    return float(wins)


# ---------------------------------------------------------------------------
# Experiment 1: Transition-Gluing Split & Paired Commutator Probe
# ---------------------------------------------------------------------------

def _rk4_flow_step(
    x: np.ndarray,
    Q: np.ndarray,
    u1: float,
    u2: float,
    twisted: bool,
    dt: float,
    omega: float = 2.5,
) -> np.ndarray:
    """Single RK4 step of nonlinear flow F_A (twisted=False) or F_B (twisted=True)."""
    sgn = -1.0 if twisted else 1.0

    def field(pt: np.ndarray) -> np.ndarray:
        z = pt @ Q
        s2 = 1.0 / np.cosh(z[:, 0] * z[:, 1]) ** 2
        dz = np.zeros_like(z)
        dz[:, 0] = u1
        dz[:, 1] = u2
        dz[:, 2] = 0.5 * omega * s2 * (sgn * u1 * z[:, 1] + u2 * z[:, 0])
        dz[:, 3] = 0.3 * np.sin(z[:, 0]) * u1 + 0.3 * np.sin(z[:, 1]) * u2
        dz[:, 4] = 0.2 * np.tanh(z[:, 2]) * (u1 + u2)
        return dz @ Q.T

    k1 = field(x)
    k2 = field(x + 0.5 * dt * k1)
    k3 = field(x + 0.5 * dt * k2)
    k4 = field(x + dt * k3)
    return x + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)


def _sample_exp1_split(
    rng: np.random.Generator,
    Q: np.ndarray,
    n_per_class: int,
    eps: float,
    noise_std: float,
    axis_angle: float,
    twisted: bool,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Generate static, 1-step, symmetric loop, and paired commutator features."""
    d = Q.shape[0]
    a = np.array([1.0, 0.0], dtype=np.float64)
    b = np.array([math.cos(axis_angle), math.sin(axis_angle)], dtype=np.float64)
    dirs = np.array([a, -a, b, -b], dtype=np.float64)

    x0 = rng.standard_normal((n_per_class, d))
    idx_step = rng.integers(0, 4, size=n_per_class)
    x1 = np.zeros_like(x0)
    for k in range(4):
        mask = idx_step == k
        if np.any(mask):
            x1[mask] = _rk4_flow_step(x0[mask], Q, float(dirs[k, 0]), float(dirs[k, 1]), twisted, eps)
    if noise_std > 0.0:
        x1 = x1 + rng.normal(0.0, noise_std, size=x1.shape)
    step_disp = x1 - x0

    # Forward commutator loop (+a, +b, -a, -b)
    p = _rk4_flow_step(x0, Q, float(a[0]), float(a[1]), twisted, eps)
    p = _rk4_flow_step(p, Q, float(b[0]), float(b[1]), twisted, eps)
    p = _rk4_flow_step(p, Q, float(-a[0]), float(-a[1]), twisted, eps)
    p = _rk4_flow_step(p, Q, float(-b[0]), float(-b[1]), twisted, eps)
    if noise_std > 0.0:
        p = p + rng.normal(0.0, noise_std, size=p.shape)
    gp = p - x0

    # Opposite-orientation loop (+b, +a, -b, -a)
    m = _rk4_flow_step(x0, Q, float(b[0]), float(b[1]), twisted, eps)
    m = _rk4_flow_step(m, Q, float(a[0]), float(a[1]), twisted, eps)
    m = _rk4_flow_step(m, Q, float(-b[0]), float(-b[1]), twisted, eps)
    m = _rk4_flow_step(m, Q, float(-a[0]), float(-a[1]), twisted, eps)
    if noise_std > 0.0:
        m = m + rng.normal(0.0, noise_std, size=m.shape)
    gm = m - x0

    sym = 0.5 * (gp + gm)
    anti_norm = np.linalg.norm(0.5 * (gp - gm), axis=1)
    return x1, step_disp, sym, anti_norm


def _train_binary_probe_auc(
    feat_tr_a: np.ndarray,
    feat_tr_b: np.ndarray,
    feat_te_a: np.ndarray,
    feat_te_b: np.ndarray,
    seed: int,
    linear_only: bool = False,
) -> float:
    """Train a binary probe on train features and return held-out ROC-AUC."""
    torch.manual_seed(seed)
    X_tr = torch.tensor(np.vstack([feat_tr_a, feat_tr_b]), dtype=torch.float32)
    y_tr = torch.tensor(
        np.concatenate([np.zeros(len(feat_tr_a)), np.ones(len(feat_tr_b))]),
        dtype=torch.float32,
    ).unsqueeze(1)
    X_te = torch.tensor(np.vstack([feat_te_a, feat_te_b]), dtype=torch.float32)
    y_te = np.concatenate([np.zeros(len(feat_te_a)), np.ones(len(feat_te_b))])

    dim = X_tr.shape[1]
    clf: nn.Module = nn.Linear(dim, 1) if linear_only else nn.Sequential(
        nn.Linear(dim, 32), nn.Tanh(), nn.Linear(32, 1)
    )
    opt = torch.optim.AdamW(clf.parameters(), lr=1e-2, weight_decay=1e-3)
    for _ in range(80):
        opt.zero_grad()
        loss = nn.functional.binary_cross_entropy_with_logits(clf(X_tr), y_tr)
        loss.backward()
        opt.step()

    with torch.no_grad():
        probs = torch.sigmoid(clf(X_te)).squeeze(1).numpy()
    return roc_auc_exact(probs, y_te)


def run_exp1_regime(seeds: Sequence[int], noise_std: float, axis_angle: float, label: str) -> Dict[str, Any]:
    """Run Exp 1 across seeds for one (noise_std, axis_angle) regime."""
    records: List[Dict[str, Any]] = []
    eps = 0.22
    n_per = 256
    for s in seeds:
        rng = np.random.default_rng(s * 1009 + int(round(noise_std * 1000)) + int(round(axis_angle * 100)))
        Q, _ = np.linalg.qr(rng.standard_normal((8, 8)))

        tr_a = _sample_exp1_split(rng, Q, n_per, eps, noise_std, axis_angle, twisted=False)
        tr_b = _sample_exp1_split(rng, Q, n_per, eps, noise_std, axis_angle, twisted=True)
        te_a = _sample_exp1_split(rng, Q, n_per, eps, noise_std, axis_angle, twisted=False)
        te_b = _sample_exp1_split(rng, Q, n_per, eps, noise_std, axis_angle, twisted=True)

        static_auc = _train_binary_probe_auc(tr_a[0], tr_b[0], te_a[0], te_b[0], s * 10 + 1, linear_only=False)
        linear_auc = _train_binary_probe_auc(tr_a[1], tr_b[1], te_a[1], te_b[1], s * 10 + 2, linear_only=True)
        abelian_auc = _train_binary_probe_auc(tr_a[2], tr_b[2], te_a[2], te_b[2], s * 10 + 3, linear_only=False)

        comm_scores = np.concatenate([te_a[3], te_b[3]])
        comm_labels = np.concatenate([np.zeros(n_per), np.ones(n_per)])
        comm_auc = roc_auc_exact(comm_scores, comm_labels)

        records.append({
            "seed": int(s),
            "regime": label,
            "static_mlp_auc": round(static_auc, 6),
            "linear_step_auc": round(linear_auc, 6),
            "abelian_sym_auc": round(abelian_auc, 6),
            "paired_comm_auc": round(comm_auc, 6),
            "comm_norm_A_mean": round(float(np.mean(te_a[3])), 6),
            "comm_norm_B_mean": round(float(np.mean(te_b[3])), 6),
        })

    st_m, st_s = mean_std([r["static_mlp_auc"] for r in records])
    ln_m, ln_s = mean_std([r["linear_step_auc"] for r in records])
    ab_m, ab_s = mean_std([r["abelian_sym_auc"] for r in records])
    cm_m, cm_s = mean_std([r["paired_comm_auc"] for r in records])
    return {
        "regime": label,
        "noise_std": noise_std,
        "axis_angle_rad": axis_angle,
        "n_seeds": len(records),
        "static_mlp_auc_mean": round(st_m, 6),
        "static_mlp_auc_std": round(st_s, 6),
        "linear_step_auc_mean": round(ln_m, 6),
        "linear_step_auc_std": round(ln_s, 6),
        "abelian_sym_auc_mean": round(ab_m, 6),
        "abelian_sym_auc_std": round(ab_s, 6),
        "paired_comm_auc_mean": round(cm_m, 6),
        "paired_comm_auc_std": round(cm_s, 6),
        "comm_norm_A_mean": round(float(np.mean([r["comm_norm_A_mean"] for r in records])), 6),
        "comm_norm_B_mean": round(float(np.mean([r["comm_norm_B_mean"] for r in records])), 6),
        "records": records,
    }


def run_exp1(seeds: Sequence[int]) -> Dict[str, Any]:
    """Run Experiment 1 and evaluate H1, H2, W1a, W1b."""
    clean = run_exp1_regime(seeds, noise_std=0.015, axis_angle=math.pi / 2.0, label="clean_ortho")
    w_noise = run_exp1_regime(seeds, noise_std=0.25, axis_angle=math.pi / 2.0, label="high_noise_wall")
    w_alias = run_exp1_regime(seeds, noise_std=0.015, axis_angle=0.05, label="aliased_axis_wall")

    diffs = [
        r["paired_comm_auc"] - max(r["static_mlp_auc"], r["linear_step_auc"], r["abelian_sym_auc"])
        for r in clean["records"]
    ]
    wins = sum(1 for d in diffs if d > 0.0)
    losses = len(diffs) - wins
    p_sign = sign_test_one_sided_p(wins, losses)
    t_stat = paired_t_stat(diffs)

    h1_pass = (
        clean["static_mlp_auc_mean"] <= 0.58
        and clean["linear_step_auc_mean"] <= 0.58
        and clean["abelian_sym_auc_mean"] <= 0.58
    )
    h2_pass = (
        clean["paired_comm_auc_mean"] >= 0.85
        and float(np.mean(diffs)) >= 0.25
        and p_sign < 0.01
    )
    drop_noise = clean["paired_comm_auc_mean"] - w_noise["paired_comm_auc_mean"]
    drop_alias = clean["paired_comm_auc_mean"] - w_alias["paired_comm_auc_mean"]
    w1a_pass = w_noise["paired_comm_auc_mean"] <= 0.65 and drop_noise >= 0.25
    w1b_pass = w_alias["paired_comm_auc_mean"] <= 0.65 and drop_alias >= 0.25

    return {
        "clean_ortho": clean,
        "high_noise_wall": w_noise,
        "aliased_axis_wall": w_alias,
        "paired_clean_stats": {
            "comm_minus_max_blind_mean": round(float(np.mean(diffs)), 6),
            "comm_minus_max_blind_std": round(float(np.std(diffs)), 6),
            "sign_test_wins": wins,
            "sign_test_losses": losses,
            "sign_test_p_one_sided": p_sign,
            "paired_t_stat": round(t_stat, 4),
            "drop_high_noise": round(drop_noise, 6),
            "drop_aliased_axis": round(drop_alias, 6),
        },
        "verdicts": {
            "H1_static_and_abelian_blind": "PASS" if h1_pass else "DEFEATED",
            "H2_paired_commutator_separates": "PASS" if h2_pass else "DEFEATED",
            "W1a_high_noise_wall": "PASS" if w1a_pass else "DEFEATED",
            "W1b_aliased_axis_wall": "PASS" if w1b_pass else "DEFEATED",
        },
    }


# ---------------------------------------------------------------------------
# Experiment 2: Stabilization Illusion, Embodied Scars & Codimension Routing
# ---------------------------------------------------------------------------

class ResMLP2a(nn.Module):
    """Residual MLP for Experiment 2a (embodied finite vs. stabilized width)."""

    def __init__(self, width: int) -> None:
        super().__init__()
        self.inp = nn.Linear(8, width)
        self.b1 = nn.Sequential(nn.Linear(width, width), nn.GELU(), nn.Linear(width, width))
        self.head = nn.Linear(width, 1)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h = torch.tanh(self.inp(x))
        h_res = h + 0.5 * self.b1(h)
        return self.head(h_res)


def _make_data_2a(seed: int, n: int) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    g = torch.Generator().manual_seed(seed)
    x = torch.randn(n, 8, generator=g)
    y_clean = torch.sin(2.0 * x[:, 0]) * torch.cos(1.5 * x[:, 1]) + 0.5 * torch.tanh(x[:, 2] * x[:, 3])
    mask = x[:, 4] > 0.0
    z_conf = 1.5 * torch.tanh(2.0 * x[:, 4]) + 1.0 * torch.sin(2.0 * x[:, 5])
    y_conf = y_clean.clone()
    y_conf[mask] = -1.5 * y_clean[mask] + z_conf[mask]
    return x, y_clean.unsqueeze(1), y_conf.unsqueeze(1)


def _run_2a_width_seed(seed: int, width: int) -> Dict[str, Any]:
    x_tr, y_cl, y_cf = _make_data_2a(seed * 10 + 1, 768)
    x_te, y_te, _ = _make_data_2a(seed * 10 + 2, 512)

    torch.manual_seed(seed)
    mc = ResMLP2a(width)
    opt_c = torch.optim.AdamW(mc.parameters(), lr=5e-3, weight_decay=2e-3)
    for _ in range(360):
        opt_c.zero_grad()
        nn.functional.mse_loss(mc(x_tr), y_cl).backward()
        opt_c.step()

    torch.manual_seed(seed)
    m = ResMLP2a(width)
    opt_p1 = torch.optim.AdamW(m.parameters(), lr=5e-3, weight_decay=2e-3)
    for _ in range(180):
        opt_p1.zero_grad()
        nn.functional.mse_loss(m(x_tr), y_cf).backward()
        opt_p1.step()

    opt_p2 = torch.optim.AdamW(m.parameters(), lr=4e-3, weight_decay=2e-3)
    for _ in range(180):
        opt_p2.zero_grad()
        nn.functional.mse_loss(m(x_tr), y_cl).backward()
        opt_p2.step()

    with torch.no_grad():
        base_te = float(nn.functional.mse_loss(mc(x_te), y_te).item())
        post_te = float(nn.functional.mse_loss(m(x_te), y_te).item())
        x_flip = x_te.clone()
        x_flip[:, 4:6] = -x_flip[:, 4:6]
        flip_clean = float((mc(x_flip) - mc(x_te)).pow(2).mean().item())
        flip_post = float((m(x_flip) - m(x_te)).pow(2).mean().item())
    return {
        "seed": int(seed),
        "width": int(width),
        "base_te_mse": round(base_te, 6),
        "post_te_mse": round(post_te, 6),
        "surface_scar_gap": round(post_te - base_te, 6),
        "flip_sens_clean": round(flip_clean, 6),
        "flip_sens_post": round(flip_post, 6),
        "flip_ratio": round(flip_post / (flip_clean + 1e-6), 6),
    }


def _make_data_2b(seed: int, n: int) -> Tuple[torch.Tensor, torch.Tensor]:
    g = torch.Generator().manual_seed(seed)
    x = torch.randn(n, 6, generator=g)
    y = torch.sin(2.0 * x[:, 0]) * torch.cos(1.5 * x[:, 1]) + 0.6 * torch.tanh(x[:, 2] * x[:, 3])
    return x, y.unsqueeze(1)


def _eval_bottle_flat(
    shapes: List[torch.Size], flat_p: torch.Tensor, x: torch.Tensor, y: torch.Tensor
) -> torch.Tensor:
    idx = 0
    ws: List[torch.Tensor] = []
    for sh in shapes:
        n = int(np.prod(sh))
        ws.append(flat_p[idx : idx + n].view(sh))
        idx += n
    h = torch.tanh(nn.functional.linear(x, ws[0], ws[1]))
    h = torch.tanh(nn.functional.linear(h, ws[2], ws[3]))
    out = nn.functional.linear(h, ws[4], ws[5])
    return nn.functional.mse_loss(out, y)


def _train_bottle_endpoint(seed: int, width: int, x_tr: torch.Tensor, y_tr: torch.Tensor) -> Tuple[List[torch.Size], torch.Tensor]:
    torch.manual_seed(seed)
    m = nn.Sequential(nn.Linear(6, width), nn.Tanh(), nn.Linear(width, width), nn.Tanh(), nn.Linear(width, 1))
    opt = torch.optim.AdamW(m.parameters(), lr=8e-3, weight_decay=1e-4)
    for _ in range(250):
        opt.zero_grad()
        nn.functional.mse_loss(m(x_tr), y_tr).backward()
        opt.step()
    shapes = [p.shape for p in m.parameters()]
    flat = torch.cat([p.detach().reshape(-1) for p in m.parameters()])
    return shapes, flat


def _run_2b_width_seed(seed: int, width: int) -> Dict[str, Any]:
    x_tr, y_tr = _make_data_2b(seed * 10 + 1, 512)
    x_te, y_te = _make_data_2b(seed * 10 + 2, 512)
    shapes, th0 = _train_bottle_endpoint(seed * 2, width, x_tr, y_tr)
    _, th1 = _train_bottle_endpoint(seed * 2 + 1, width, x_tr, y_tr)

    ts = torch.linspace(0.0, 1.0, 17)
    with torch.no_grad():
        l0 = float(_eval_bottle_flat(shapes, th0, x_te, y_te).item())
        l1 = float(_eval_bottle_flat(shapes, th1, x_te, y_te).item())
        base = 0.5 * (l0 + l1)
        l1d = [float(_eval_bottle_flat(shapes, (1.0 - t) * th0 + t * th1, x_te, y_te).item()) for t in ts]
        barrier_1d = max(l1d) - base

    k_modes = 3
    torch.manual_seed(seed * 17 + width)
    deltas = nn.Parameter(torch.randn(k_modes, len(th0)) * 0.02)
    opt_p = torch.optim.Adam([deltas], lr=4e-2)
    d_vec = th1 - th0
    d_unit = d_vec / (d_vec.norm() + 1e-12)
    for _ in range(100):
        opt_p.zero_grad()
        d_orth = deltas - (deltas @ d_unit).unsqueeze(1) * d_unit.unsqueeze(0)
        losses = []
        for t in ts[1:-1]:
            offset = sum(math.sin(k * math.pi * float(t)) * d_orth[k - 1] for k in range(1, k_modes + 1))
            losses.append(_eval_bottle_flat(shapes, (1.0 - t) * th0 + t * th1 + offset, x_tr, y_tr))
        loss_path = torch.stack(losses).mean() + 1e-4 * (d_orth ** 2).sum()
        loss_path.backward()
        opt_p.step()

    with torch.no_grad():
        d_orth = deltas - (deltas @ d_unit).unsqueeze(1) * d_unit.unsqueeze(0)
        lrt = []
        for t in ts:
            offset = sum(math.sin(k * math.pi * float(t)) * d_orth[k - 1] for k in range(1, k_modes + 1))
            lrt.append(float(_eval_bottle_flat(shapes, (1.0 - t) * th0 + t * th1 + offset, x_te, y_te).item()))
        peak_routed = max(lrt)
        barrier_routed = peak_routed - base

    return {
        "seed": int(seed),
        "width": int(width),
        "end0_te_mse": round(l0, 6),
        "end1_te_mse": round(l1, 6),
        "end_mean_mse": round(base, 6),
        "barrier_1d": round(barrier_1d, 6),
        "barrier_routed": round(barrier_routed, 6),
        "peak_routed_mse": round(peak_routed, 6),
    }


def _summarize_2a(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {
        "n_seeds": len(records),
        "base_te_mse_mean": round(float(np.mean([r["base_te_mse"] for r in records])), 6),
        "post_te_mse_mean": round(float(np.mean([r["post_te_mse"] for r in records])), 6),
        "surface_scar_gap_mean": round(mean_std([r["surface_scar_gap"] for r in records])[0], 6),
        "surface_scar_gap_std": round(mean_std([r["surface_scar_gap"] for r in records])[1], 6),
        "flip_sens_clean_mean": round(float(np.mean([r["flip_sens_clean"] for r in records])), 6),
        "flip_sens_post_mean": round(float(np.mean([r["flip_sens_post"] for r in records])), 6),
        "flip_ratio_mean": round(mean_std([r["flip_ratio"] for r in records])[0], 6),
        "flip_ratio_std": round(mean_std([r["flip_ratio"] for r in records])[1], 6),
    }


def _summarize_2b(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {
        "n_seeds": len(records),
        "end_mean_mse_mean": round(float(np.mean([r["end_mean_mse"] for r in records])), 6),
        "barrier_1d_mean": round(mean_std([r["barrier_1d"] for r in records])[0], 6),
        "barrier_1d_std": round(mean_std([r["barrier_1d"] for r in records])[1], 6),
        "barrier_routed_mean": round(mean_std([r["barrier_routed"] for r in records])[0], 6),
        "barrier_routed_std": round(mean_std([r["barrier_routed"] for r in records])[1], 6),
        "peak_routed_mse_mean": round(mean_std([r["peak_routed_mse"] for r in records])[0], 6),
        "peak_routed_mse_std": round(mean_std([r["peak_routed_mse"] for r in records])[1], 6),
    }


def run_exp2(seeds: Sequence[int]) -> Dict[str, Any]:
    """Run Experiment 2a & 2b and evaluate H3a, H3b, H4, W2."""
    rec_2a_12 = [_run_2a_width_seed(s, 12) for s in seeds]
    rec_2a_128 = [_run_2a_width_seed(s, 128) for s in seeds]
    sum_2a_12 = _summarize_2a(rec_2a_12)
    sum_2a_128 = _summarize_2a(rec_2a_128)

    gap_diffs = [a["surface_scar_gap"] - b["surface_scar_gap"] for a, b in zip(rec_2a_12, rec_2a_128)]
    wins_h3a = sum(1 for d in gap_diffs if d > 0.0)
    p_h3a = sign_test_one_sided_p(wins_h3a, len(gap_diffs) - wins_h3a)

    wins_h3b = sum(1 for b in rec_2a_128 if b["flip_sens_post"] > b["flip_sens_clean"])
    p_h3b = sign_test_one_sided_p(wins_h3b, len(rec_2a_128) - wins_h3b)

    h3a_pass = (
        sum_2a_12["surface_scar_gap_mean"] >= 0.08
        and float(np.mean(gap_diffs)) >= 0.05
        and p_h3a < 0.05
    )
    h3b_pass = (
        sum_2a_128["surface_scar_gap_mean"] <= 0.06
        and sum_2a_128["flip_ratio_mean"] >= 1.5
        and p_h3b < 0.05
    )

    rec_2b_16 = [_run_2b_width_seed(s, 16) for s in seeds]
    rec_2b_2 = [_run_2b_width_seed(s, 2) for s in seeds]
    sum_2b_16 = _summarize_2b(rec_2b_16)
    sum_2b_2 = _summarize_2b(rec_2b_2)

    wins_h4 = sum(1 for r in rec_2b_16 if r["barrier_routed"] < r["barrier_1d"])
    p_h4 = sign_test_one_sided_p(wins_h4, len(rec_2b_16) - wins_h4)
    h4_pass = (
        sum_2b_16["barrier_1d_mean"] >= 0.40
        and sum_2b_16["barrier_routed_mean"] <= 0.08
        and sum_2b_16["peak_routed_mse_mean"] <= 0.12
        and wins_h4 == len(rec_2b_16)
    )

    crunch_fail_count = sum(1 for r in rec_2b_2 if r["peak_routed_mse"] > 0.12)
    p_w2 = sign_test_one_sided_p(crunch_fail_count, len(rec_2b_2) - crunch_fail_count)
    w2_pass = sum_2b_2["peak_routed_mse_mean"] >= 0.22 and p_w2 < 0.05

    return {
        "exp2a": {
            "width_12": {"summary": sum_2a_12, "records": rec_2a_12},
            "width_128": {"summary": sum_2a_128, "records": rec_2a_128},
            "stats": {
                "scar_gap_12_minus_128_mean": round(float(np.mean(gap_diffs)), 6),
                "h3a_wins": wins_h3a,
                "h3a_p": p_h3a,
                "h3b_wins": wins_h3b,
                "h3b_p": p_h3b,
            },
        },
        "exp2b": {
            "width_16": {"summary": sum_2b_16, "records": rec_2b_16},
            "width_2_crunch_wall": {"summary": sum_2b_2, "records": rec_2b_2},
            "stats": {
                "h4_routed_lt_1d_wins": wins_h4,
                "h4_p": p_h4,
                "w2_crunch_fail_count": crunch_fail_count,
                "w2_p": p_w2,
            },
        },
        "verdicts": {
            "H3a_embodied_irreversible_scar": "PASS" if h3a_pass else "DEFEATED",
            "H3b_stabilization_masks_hidden_scar": "PASS" if h3b_pass else "DEFEATED",
            "H4_codimension_routing_avoids_barrier": "PASS" if h4_pass else "DEFEATED",
            "W2_capacity_crunch_wall": "PASS" if w2_pass else "DEFEATED",
        },
    }


# ---------------------------------------------------------------------------
# Experiment 3: Closed-Finite Unattained Optimum & Pinch-Off Wall
# ---------------------------------------------------------------------------

EXP3_BETAS = [0.1, 0.5, 2.0, 8.0, 30.0, 120.0]


def _run_exp3_seed_beta(seed: int, beta: float) -> Dict[str, Any]:
    torch.manual_seed(seed)
    g = torch.Generator().manual_seed(seed * 31)
    A = torch.tensor([[0.75, 0.25], [-0.20, 0.80]])
    B = torch.tensor([[1.0, 0.15], [0.15, 0.50]])
    u_cap = 1.8
    x0_tr = torch.randn(192, 2, generator=g) * 0.7

    def rollout(
        ctrl: nn.Module, x0: torch.Tensor, sensor_noise: float = 0.0, gen: torch.Generator | None = None
    ) -> Tuple[torch.Tensor, torch.Tensor]:
        x = x0.clone()
        xs: List[torch.Tensor] = []
        us: List[torch.Tensor] = []
        for _ in range(6):
            obs = x if sensor_noise == 0.0 else x + sensor_noise * torch.randn(x.shape, generator=gen)
            u = u_cap * torch.tanh(ctrl(obs) / u_cap)
            nl = torch.stack([
                0.70 * torch.tanh(5.0 * x[:, 0]) + 0.35 * torch.sin(4.0 * x[:, 1]),
                0.55 * torch.tanh(4.0 * x[:, 1]) - 0.35 * torch.cos(3.0 * x[:, 0]) + 0.35,
            ], dim=1)
            x = x @ A.T + u @ B.T + nl
            xs.append(x)
            us.append(u)
        return torch.stack(xs, dim=0), torch.stack(us, dim=0)

    ctrl = nn.Sequential(nn.Linear(2, 24), nn.Tanh(), nn.Linear(24, 24), nn.Tanh(), nn.Linear(24, 2))
    opt = torch.optim.AdamW(ctrl.parameters(), lr=1.5e-2, weight_decay=1e-4)
    for _ in range(110):
        opt.zero_grad()
        xs, us = rollout(ctrl, x0_tr)
        loss = beta * (xs ** 2).mean() + (us ** 2).mean()
        loss.backward()
        opt.step()

    g_te = torch.Generator().manual_seed(seed * 31 + 999)
    x0_te = torch.randn(256, 2, generator=g_te) * 0.7
    sigma = 0.10
    with torch.no_grad():
        xs_nom, us_nom = rollout(ctrl, x0_te, sensor_noise=0.0)
        xs_pert, _ = rollout(ctrl, x0_te, sensor_noise=sigma, gen=g_te)
        d_proxy = float((xs_nom ** 2).mean().item())
        slack_p05 = float(torch.quantile((u_cap - us_nom.abs()).reshape(-1) / u_cap, 0.05).item())
        sens_amp = float(((xs_pert - xs_nom) ** 2).mean().item() / (sigma ** 2))
        d_pert = float((xs_pert ** 2).mean().item())

    x_p = x0_te.clone().requires_grad_(True)
    raw_u = ctrl(x_p)
    raw_gain_sq = 0.0
    for j in range(2):
        gj = torch.autograd.grad(raw_u[:, j].sum(), x_p, retain_graph=(j == 0))[0]
        raw_gain_sq += float((gj ** 2).sum(dim=1).mean().item())

    return {
        "seed": int(seed),
        "beta": float(beta),
        "d_proxy": round(d_proxy, 6),
        "slack_p05": round(slack_p05, 6),
        "raw_gain_sq": round(raw_gain_sq, 6),
        "sens_amp": round(sens_amp, 6),
        "d_pert": round(d_pert, 6),
    }


def run_exp3(seeds: Sequence[int]) -> Dict[str, Any]:
    """Run Experiment 3 across betas and evaluate H5 and W3."""
    records: List[Dict[str, Any]] = []
    by_beta: Dict[str, Dict[str, Any]] = {}
    for beta in EXP3_BETAS:
        b_recs = [_run_exp3_seed_beta(s, beta) for s in seeds]
        records.extend(b_recs)
        key = str(beta)
        by_beta[key] = {
            "beta": beta,
            "n_seeds": len(b_recs),
            "d_proxy_mean": round(mean_std([r["d_proxy"] for r in b_recs])[0], 6),
            "d_proxy_std": round(mean_std([r["d_proxy"] for r in b_recs])[1], 6),
            "slack_p05_mean": round(mean_std([r["slack_p05"] for r in b_recs])[0], 6),
            "slack_p05_std": round(mean_std([r["slack_p05"] for r in b_recs])[1], 6),
            "raw_gain_sq_mean": round(mean_std([r["raw_gain_sq"] for r in b_recs])[0], 6),
            "raw_gain_sq_std": round(mean_std([r["raw_gain_sq"] for r in b_recs])[1], 6),
            "sens_amp_mean": round(mean_std([r["sens_amp"] for r in b_recs])[0], 6),
            "sens_amp_std": round(mean_std([r["sens_amp"] for r in b_recs])[1], 6),
            "d_pert_mean": round(mean_std([r["d_pert"] for r in b_recs])[0], 6),
            "d_pert_std": round(mean_std([r["d_pert"] for r in b_recs])[1], 6),
        }

    min_proxy = min(v["d_proxy_mean"] for v in by_beta.values())
    min_dpert = min(v["d_pert_mean"] for v in by_beta.values())
    argmin_beta = min(by_beta.values(), key=lambda v: v["d_pert_mean"])["beta"]

    s_low = by_beta["0.1"]
    s_high = by_beta["120.0"]
    gain_ratio = s_high["raw_gain_sq_mean"] / (s_low["raw_gain_sq_mean"] + 1e-12)
    interior_min = min(by_beta[str(b)]["d_pert_mean"] for b in (2.0, 8.0, 30.0))

    rec_01 = [r for r in records if r["beta"] == 0.1]
    rec_120 = [r for r in records if r["beta"] == 120.0]
    wins_sens = sum(1 for a, b in zip(rec_01, rec_120) if b["sens_amp"] > a["sens_amp"])
    p_sens = sign_test_one_sided_p(wins_sens, len(rec_01) - wins_sens)
    pinch_count_120 = sum(1 for r in rec_120 if r["slack_p05"] < 0.12)

    h5_pass = (
        min_proxy >= 0.02
        and min_dpert >= 0.05
        and s_low["slack_p05_mean"] >= 0.45
        and s_high["slack_p05_mean"] <= 0.08
        and gain_ratio >= 15.0
        and argmin_beta in (2.0, 8.0, 30.0)
    )
    w3_pass = (
        s_high["d_pert_mean"] > interior_min
        and wins_sens == len(rec_01)
        and p_sens < 0.01
        and pinch_count_120 == len(rec_120)
    )

    return {
        "by_beta": by_beta,
        "summary_metrics": {
            "min_d_proxy_mean": round(min_proxy, 6),
            "min_d_pert_mean": round(min_dpert, 6),
            "argmin_beta_d_pert": argmin_beta,
            "interior_min_d_pert_mean": round(interior_min, 6),
            "gain_blowup_ratio_120_vs_01": round(gain_ratio, 4),
            "sens_blowup_wins_120_gt_01": wins_sens,
            "sens_blowup_p": p_sens,
            "pinch_count_120_lt_012": pinch_count_120,
        },
        "records": records,
        "verdicts": {
            "H5_unattained_optimum_and_pinch_off": "PASS" if h5_pass else "DEFEATED",
            "W3_aggressive_pinch_off_wall": "PASS" if w3_pass else "DEFEATED",
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run pre-registered Transition-Gluing Split lab.")
    parser.add_argument("--dev-only", action="store_true", help="Run disjoint dev seeds only.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    design_sha = sha256_file(LAB_DIR / "DESIGN.md")
    run_sha = sha256_file(LAB_DIR / "run_lab.py")

    if args.dev_only:
        s1 = s2 = s3 = DEV_SEEDS
        mode = "dev_only"
    else:
        if design_sha != FROZEN_DESIGN_SHA256:
            raise RuntimeError(
                f"DESIGN.md SHA-256 mismatch: expected {FROZEN_DESIGN_SHA256}, got {design_sha}"
            )
        s1 = HELDOUT_SEEDS_EXP1
        s2 = HELDOUT_SEEDS_EXP2
        s3 = HELDOUT_SEEDS_EXP3
        mode = "heldout"

    exp1 = run_exp1(s1)
    exp2 = run_exp2(s2)
    exp3 = run_exp3(s3)
    elapsed = time.perf_counter() - t0

    all_verdicts = {
        **exp1["verdicts"],
        **exp2["verdicts"],
        **exp3["verdicts"],
    }

    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "mode": mode,
        "design_sha256": design_sha,
        "run_lab_sha256": run_sha,
        "runtime_seconds": round(elapsed, 3),
        "verdicts": all_verdicts,
        "exp1": exp1,
        "exp2": exp2,
        "exp3": exp3,
    }

    out_name = "RESULTS_dev.json" if args.dev_only else "RESULTS.json"
    with (LAB_DIR / out_name).open("w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
        f.write("\n")

    print(f"Completed in {elapsed:.2f}s | Verdicts:", json.dumps(all_verdicts))


if __name__ == "__main__":
    main()
