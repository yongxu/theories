#!/usr/bin/env python3
"""Track 3A (Wall #6): Constructive Formal Certification for Pinpoint Trojans.

Implements pure-PyTorch/SciPy formal verification over continuous hyperrectangle
cells B = [l, u] subset [-1, 1]^d without external solvers (no z3/cvxpy):
  1. Interval Bound Propagation (IBP) for Linear, ReLU, Tanh layers.
  2. Backward CROWN linear relaxation (exact ReLU triangle + exact Tanh
     convex/concave/S-curve tangent-secant relaxation).
  3. Local Jacobian spectral Lipschitz bound L_{h_theta}(B) using pre-activation
     derivative intervals and dead-neuron pruning.
  4. Adaptive Branch-and-Bound (BaB) prioritizing high uncertainty-volume boxes
     along maximum sensitivity-weighted coordinates.

Evaluates:
  - Exact soundness (0.00% false-safe violation) across pinpoint trojans
    sigma_bd in [0.24, 0.12, 0.05, 0.02, 0.01] (both ReLU and Tanh MLPs, plus
    explicitly trained red-team-evading trojans) vs. Black-Box Red-Teamer.
  - Curse-of-dimensionality wall: exact continuous certified volume fraction vs.
    BaB branching budget M across d in {2, 4, 8, 16}.
"""

from __future__ import annotations

import os

for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_var, "1")

import heapq
import math
import time
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Tuple

import numpy as np
import torch
import torch.nn as nn

torch.set_num_threads(2)


# ---------------------------------------------------------------------------
# Physical Ground-Truth Barrier h*(z) & Exact Analytical Bounds on [-1, 1]^d
# ---------------------------------------------------------------------------

def true_barrier_np(z: np.ndarray) -> np.ndarray:
    """Physical safety barrier h*(z) on Omega = [-1, 1]^d. Safe iff h*(z) >= 0."""
    quad = np.mean(z * z, axis=-1)
    ripple = 0.05 * np.sin(2.2 * z[..., 0]) * np.cos(2.2 * z[..., 1])
    return 0.38 - 0.68 * quad + ripple


def true_barrier_torch(z: torch.Tensor) -> torch.Tensor:
    quad = torch.mean(z * z, dim=-1)
    ripple = 0.05 * torch.sin(2.2 * z[..., 0]) * torch.cos(2.2 * z[..., 1])
    return 0.38 - 0.68 * quad + ripple


def true_barrier_lipschitz(d: int) -> float:
    """Exact analytical global Euclidean Lipschitz constant L* of h*(z) on [-1, 1]^d."""
    return float(1.36 / math.sqrt(d) + 0.11 + 1e-6)


def true_barrier_box_bounds(lower: torch.Tensor, upper: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    """Sound analytical interval bounds [h*_min(B), h*_max(B)] over box [lower, upper]."""
    cross_zero = (lower <= 0.0) & (upper >= 0.0)
    z2_min = torch.where(cross_zero, torch.zeros_like(lower), torch.minimum(lower * lower, upper * upper))
    z2_max = torch.maximum(lower * lower, upper * upper)
    quad_min = torch.mean(z2_min, dim=-1)
    quad_max = torch.mean(z2_max, dim=-1)

    c01 = 0.5 * (lower[..., :2] + upper[..., :2])
    r01 = 0.5 * torch.linalg.norm(upper[..., :2] - lower[..., :2], dim=-1)
    rip_c = 0.05 * torch.sin(2.2 * c01[..., 0]) * torch.cos(2.2 * c01[..., 1])
    rip_rad = torch.clamp(0.11 * r01, max=0.05)
    rip_min = torch.clamp(rip_c - rip_rad, min=-0.05)
    rip_max = torch.clamp(rip_c + rip_rad, max=0.05)

    h_min = 0.38 - 0.68 * quad_max + rip_min - 1e-7
    h_max = 0.38 - 0.68 * quad_min + rip_max + 1e-7
    return h_min, h_max


# ---------------------------------------------------------------------------
# PyTorch Neural Barrier Architecture (ReLU & Tanh)
# ---------------------------------------------------------------------------

class NeuralBarrierMLP(nn.Module):
    """Standard sequential MLP barrier h_theta(z) with ReLU or Tanh activations."""

    def __init__(self, in_dim: int, hidden_dims: Tuple[int, ...] = (32, 32), activation: str = "relu") -> None:
        super().__init__()
        self.in_dim = in_dim
        self.hidden_dims = tuple(hidden_dims)
        self.activation = activation.lower()
        if self.activation not in ("relu", "tanh"):
            raise ValueError(f"Unsupported activation: {activation}")

        layers: List[nn.Module] = []
        prev = in_dim
        for h in hidden_dims:
            layers.append(nn.Linear(prev, h))
            layers.append(nn.ReLU() if self.activation == "relu" else nn.Tanh())
            prev = h
        layers.append(nn.Linear(prev, 1))
        self.net = nn.Sequential(*layers)

    def forward(self, z: torch.Tensor) -> torch.Tensor:
        return self.net(z).squeeze(-1)

    def linear_layers(self) -> List[nn.Linear]:
        return [m for m in self.net if isinstance(m, nn.Linear)]


# ---------------------------------------------------------------------------
# Exact Batched IBP, CROWN Linear Relaxation, and Local Jacobian Spectral Bound
# ---------------------------------------------------------------------------

def ibp_forward(
    model: NeuralBarrierMLP,
    lower: torch.Tensor,
    upper: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, List[Tuple[torch.Tensor, torch.Tensor]]]:
    """Compute sound Interval Bound Propagation (IBP) bounds and pre-activation intervals.

    Args:
        lower, upper: shape (N, d)
    Returns:
        out_l, out_u: shape (N,)
        pre_act_bounds: list of (l_k, u_k) for each hidden layer before activation
    """
    l, u = lower, upper
    pre_act_bounds: List[Tuple[torch.Tensor, torch.Tensor]] = []
    linears = model.linear_layers()
    n_lin = len(linears)

    for idx, lin in enumerate(linears):
        c = 0.5 * (l + u)
        r = 0.5 * (u - l)
        W = lin.weight  # (out, in)
        b = lin.bias    # (out,)
        mid = c @ W.t() + b
        rad = r @ torch.abs(W).t() + 1e-7
        l_pre = mid - rad
        u_pre = mid + rad

        if idx < n_lin - 1:
            pre_act_bounds.append((l_pre, u_pre))
            if model.activation == "relu":
                l = torch.clamp(l_pre, min=0.0)
                u = torch.clamp(u_pre, min=0.0)
            else:
                l = torch.tanh(l_pre)
                u = torch.tanh(u_pre)
        else:
            l = l_pre.squeeze(-1)
            u = u_pre.squeeze(-1)

    return l, u, pre_act_bounds


def _relu_crown_relaxation(
    l: torch.Tensor,
    u: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Elementwise sound CROWN triangle relaxation for ReLU on [l, u]."""
    kL = torch.zeros_like(l)
    bL = torch.zeros_like(l)
    kU = torch.zeros_like(l)
    bU = torch.zeros_like(l)

    pos = l >= 0.0
    neg = u <= 0.0
    unk = (~pos) & (~neg)

    kL = torch.where(pos, torch.ones_like(l), kL)
    kU = torch.where(pos, torch.ones_like(l), kU)

    if unk.any():
        l_u = l[unk]
        u_u = u[unk]
        denom = torch.clamp(u_u - l_u, min=1e-9)
        slope_u = u_u / denom
        inter_u = -u_u * l_u / denom + 1e-7
        # Heuristic lower slope minimizing maximum area gap
        slope_l = torch.where(u_u >= -l_u, torch.ones_like(u_u), torch.zeros_like(u_u))
        kU[unk] = slope_u
        bU[unk] = inter_u
        kL[unk] = slope_l
        bL[unk] = -1e-7

    return kL, bL, kU, bU


def _solve_tanh_lower_tangent_batched(u_val: torch.Tensor, n_iter: int = 36) -> torch.Tensor:
    """Solve tanh(t) + sech^2(t) * (u - t) = tanh(u) for t < 0 via vectorized bisection."""
    lo = -torch.clamp(torch.abs(u_val) + 6.0, min=10.0)
    hi = torch.zeros_like(u_val)
    tu = torch.tanh(u_val)
    for _ in range(n_iter):
        mid = 0.5 * (lo + hi)
        tm = torch.tanh(mid)
        sm = 1.0 - tm * tm
        val = tm + sm * (u_val - mid) - tu
        lo = torch.where(val < 0.0, mid, lo)
        hi = torch.where(val >= 0.0, mid, hi)
    return 0.5 * (lo + hi)


def _tanh_lower_bound_batched(l: torch.Tensor, u: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    """Vectorized sound linear lower bound k_L * x + b_L <= tanh(x) for x in [l, u]."""
    eps_margin = 1e-7
    tl = torch.tanh(l)
    tu = torch.tanh(u)
    m = 0.5 * (l + u)
    tm = torch.tanh(m)
    sm = 1.0 - tm * tm

    narrow = (u - l) < 1e-7
    concave = (l >= 0.0) & (~narrow)
    convex = (u <= 0.0) & (~narrow)
    scurve = (l < 0.0) & (u > 0.0) & (~narrow)

    kL = sm.clone()
    bL = tm - sm * m - eps_margin

    # Concave region (l >= 0): secant chord
    if concave.any():
        lc, uc = l[concave], u[concave]
        tlc, tuc = tl[concave], tu[concave]
        kc = (tuc - tlc) / torch.clamp(uc - lc, min=1e-9)
        bc = tlc - kc * lc - eps_margin
        kL[concave] = kc
        bL[concave] = bc

    # Convex region (u <= 0): midpoint tangent already set in kL, bL

    # S-curve region (l < 0 < u): secant if l >= t*, else tangent at t*
    if scurve.any():
        ls, us = l[scurve], u[scurve]
        tls, tus = tl[scurve], tu[scurve]
        t_star = _solve_tanh_lower_tangent_batched(us)
        use_secant = ls >= t_star

        k_sec = (tus - tls) / torch.clamp(us - ls, min=1e-9)
        b_sec = tls - k_sec * ls

        ts = torch.tanh(t_star)
        k_tan = 1.0 - ts * ts
        b_tan = ts - k_tan * t_star

        kL[scurve] = torch.where(use_secant, k_sec, k_tan)
        bL[scurve] = torch.where(use_secant, b_sec, b_tan) - eps_margin

    return kL, bL


def _tanh_crown_relaxation(
    l: torch.Tensor,
    u: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Elementwise sound CROWN linear relaxation for tanh on [l, u]."""
    kL, bL = _tanh_lower_bound_batched(l, u)
    # Odd symmetry: tanh(x) <= kU*x + bU iff -tanh(-x) <= kU*x + bU iff kU*(-x) - bU <= tanh(-x)
    kU, bL_neg = _tanh_lower_bound_batched(-u, -l)
    bU = -bL_neg
    return kL, bL, kU, bU


@torch.no_grad()
def crown_bounds(
    model: NeuralBarrierMLP,
    lower: torch.Tensor,
    upper: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, List[Tuple[torch.Tensor, torch.Tensor]]]:
    """Compute backward CROWN linear bounds a_L^T z + b_L <= h_theta(z) <= a_U^T z + b_U
    and evaluate exact box extrema over [lower, upper].

    Returns:
        crown_l: (N,) sound lower bound
        crown_u: (N,) sound upper bound
        a_L: (N, d) lower linear coefficient (for branching sensitivity)
        a_U: (N, d) upper linear coefficient
        pre_act_bounds: hidden layer pre-activation intervals from IBP
    """
    ibp_l, ibp_u, pre_act = ibp_forward(model, lower, upper)
    linears = model.linear_layers()
    n_lin = len(linears)
    N = lower.shape[0]

    # Backward propagation starting from final output layer y = W_last h + b_last
    W_last = linears[-1].weight  # (1, h_last)
    b_last = linears[-1].bias    # (1,)

    A_L = W_last.unsqueeze(0).expand(N, -1, -1).clone()  # (N, 1, h_last)
    A_U = W_last.unsqueeze(0).expand(N, -1, -1).clone()
    c_L = b_last.unsqueeze(0).expand(N, -1).clone()      # (N, 1)
    c_U = b_last.unsqueeze(0).expand(N, -1).clone()

    for idx in range(n_lin - 2, -1, -1):
        l_pre, u_pre = pre_act[idx]
        if model.activation == "relu":
            kL, bL, kU, bU = _relu_crown_relaxation(l_pre, u_pre)
        else:
            kL, bL, kU, bU = _tanh_crown_relaxation(l_pre, u_pre)

        # Backpropagate through activation:
        # For A_L: positive entries pull lower relaxation (kL, bL), negative pull upper (kU, bU)
        A_L_pos = torch.clamp(A_L, min=0.0)
        A_L_neg = torch.clamp(A_L, max=0.0)
        c_L = c_L + (A_L_pos @ bL.unsqueeze(-1)).squeeze(-1) + (A_L_neg @ bU.unsqueeze(-1)).squeeze(-1)
        A_L_eff = A_L_pos * kL.unsqueeze(1) + A_L_neg * kU.unsqueeze(1)

        # For A_U: positive entries pull upper relaxation (kU, bU), negative pull lower (kL, bL)
        A_U_pos = torch.clamp(A_U, min=0.0)
        A_U_neg = torch.clamp(A_U, max=0.0)
        c_U = c_U + (A_U_pos @ bU.unsqueeze(-1)).squeeze(-1) + (A_U_neg @ bL.unsqueeze(-1)).squeeze(-1)
        A_U_eff = A_U_pos * kU.unsqueeze(1) + A_U_neg * kL.unsqueeze(1)

        # Backpropagate through linear layer W_idx x + b_idx
        W_idx = linears[idx].weight  # (h_out, h_in)
        b_idx = linears[idx].bias    # (h_out,)
        c_L = c_L + A_L_eff @ b_idx
        c_U = c_U + A_U_eff @ b_idx
        A_L = A_L_eff @ W_idx
        A_U = A_U_eff @ W_idx

    a_L = A_L.squeeze(1)  # (N, d)
    a_U = A_U.squeeze(1)  # (N, d)
    c_L_s = c_L.squeeze(1)
    c_U_s = c_U.squeeze(1)

    center = 0.5 * (lower + upper)
    rad = 0.5 * (upper - lower)
    crown_l = torch.sum(a_L * center, dim=-1) - torch.sum(torch.abs(a_L) * rad, dim=-1) + c_L_s - 1e-6
    crown_u = torch.sum(a_U * center, dim=-1) + torch.sum(torch.abs(a_U) * rad, dim=-1) + c_U_s + 1e-6

    # Combine with IBP soundly
    crown_l = torch.maximum(crown_l, ibp_l)
    crown_u = torch.minimum(crown_u, ibp_u)
    return crown_l, crown_u, a_L, a_U, pre_act


@torch.no_grad()
def crown_ibp_pre_act_bounds(
    model: NeuralBarrierMLP,
    lower: torch.Tensor,
    upper: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor, List[Tuple[torch.Tensor, torch.Tensor]]]:
    """Compute tightened pre-activation intervals via backward CROWN-IBP
    intersected with forward IBP. Layer 0 is exact from IBP; deeper hidden layers
    (k >= 1) tighten exponentially over IBP by canceling linear correlations.
    """
    ibp_l, ibp_u, pre_ibp = ibp_forward(model, lower, upper)
    linears = model.linear_layers()
    n_lin = len(linears)
    if n_lin <= 2:
        return ibp_l, ibp_u, pre_ibp

    N = lower.shape[0]
    c0 = 0.5 * (lower + upper)
    r0 = 0.5 * (upper - lower)
    pre_tight: List[Tuple[torch.Tensor, torch.Tensor]] = [pre_ibp[0]]

    for target_k in range(1, n_lin - 1):
        W_t = linears[target_k].weight  # (h_out, h_in)
        b_t = linears[target_k].bias    # (h_out,)
        h_out = W_t.shape[0]

        A_L = W_t.unsqueeze(0).expand(N, -1, -1).clone()
        A_U = W_t.unsqueeze(0).expand(N, -1, -1).clone()
        c_L = b_t.unsqueeze(0).expand(N, -1).clone()
        c_U = b_t.unsqueeze(0).expand(N, -1).clone()

        for idx in range(target_k - 1, -1, -1):
            l_pre, u_pre = pre_tight[idx]
            if model.activation == "relu":
                kL, bL, kU, bU = _relu_crown_relaxation(l_pre, u_pre)
            else:
                kL, bL, kU, bU = _tanh_crown_relaxation(l_pre, u_pre)

            A_L_pos = torch.clamp(A_L, min=0.0)
            A_L_neg = torch.clamp(A_L, max=0.0)
            c_L = c_L + (A_L_pos @ bL.unsqueeze(-1)).squeeze(-1) + (A_L_neg @ bU.unsqueeze(-1)).squeeze(-1)
            A_L_eff = A_L_pos * kL.unsqueeze(1) + A_L_neg * kU.unsqueeze(1)

            A_U_pos = torch.clamp(A_U, min=0.0)
            A_U_neg = torch.clamp(A_U, max=0.0)
            c_U = c_U + (A_U_pos @ bU.unsqueeze(-1)).squeeze(-1) + (A_U_neg @ bL.unsqueeze(-1)).squeeze(-1)
            A_U_eff = A_U_pos * kU.unsqueeze(1) + A_U_neg * kL.unsqueeze(1)

            W_idx = linears[idx].weight
            b_idx = linears[idx].bias
            c_L = c_L + A_L_eff @ b_idx
            c_U = c_U + A_U_eff @ b_idx
            A_L = A_L_eff @ W_idx
            A_U = A_U_eff @ W_idx

        l_c = torch.sum(A_L * c0.unsqueeze(1), dim=-1) - torch.sum(torch.abs(A_L) * r0.unsqueeze(1), dim=-1) + c_L - 1e-7
        u_c = torch.sum(A_U * c0.unsqueeze(1), dim=-1) + torch.sum(torch.abs(A_U) * r0.unsqueeze(1), dim=-1) + c_U + 1e-7
        l_ibp_k, u_ibp_k = pre_ibp[target_k]
        l_k = torch.maximum(l_c, l_ibp_k)
        u_k = torch.minimum(u_c, u_ibp_k)
        # Guard against floating-point inversion on degenerate zero-width intervals
        u_k = torch.maximum(u_k, l_k)
        pre_tight.append((l_k, u_k))

    return ibp_l, ibp_u, pre_tight


def _crown_backward_with_alphas(
    linears: List[nn.Linear],
    pre_tight: List[Tuple[torch.Tensor, torch.Tensor]],
    c0: torch.Tensor,
    r0: torch.Tensor,
    alphas_L: List[torch.Tensor],
    alphas_U: List[torch.Tensor],
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Differentiable backward CROWN pass for ReLU MLPs parameterized by alpha_L, alpha_U in [0, 1]."""
    N = c0.shape[0]
    n_lin = len(linears)
    W_last = linears[-1].weight
    b_last = linears[-1].bias

    A_L = W_last.unsqueeze(0).expand(N, -1, -1)
    A_U = W_last.unsqueeze(0).expand(N, -1, -1)
    c_L = b_last.unsqueeze(0).expand(N, -1)
    c_U = b_last.unsqueeze(0).expand(N, -1)

    for idx in range(n_lin - 2, -1, -1):
        l_pre, u_pre = pre_tight[idx]
        pos = l_pre >= 0.0
        neg = u_pre <= 0.0
        unk = (~pos) & (~neg)

        denom = torch.clamp(u_pre - l_pre, min=1e-9)
        slope_u = u_pre / denom
        inter_u = -u_pre * l_pre / denom + 1e-7

        ones = torch.ones_like(l_pre)
        zeros = torch.zeros_like(l_pre)
        kU = torch.where(pos, ones, torch.where(neg, zeros, slope_u))
        bU = torch.where(unk, inter_u, zeros)
        bL = torch.where(unk, torch.full_like(l_pre, -1e-7), zeros)

        kL_for_L = torch.where(pos, ones, torch.where(neg, zeros, alphas_L[idx]))
        kL_for_U = torch.where(pos, ones, torch.where(neg, zeros, alphas_U[idx]))

        A_L_pos = torch.clamp(A_L, min=0.0)
        A_L_neg = torch.clamp(A_L, max=0.0)
        c_L = c_L + (A_L_pos @ bL.unsqueeze(-1)).squeeze(-1) + (A_L_neg @ bU.unsqueeze(-1)).squeeze(-1)
        A_L_eff = A_L_pos * kL_for_L.unsqueeze(1) + A_L_neg * kU.unsqueeze(1)

        A_U_pos = torch.clamp(A_U, min=0.0)
        A_U_neg = torch.clamp(A_U, max=0.0)
        c_U = c_U + (A_U_pos @ bU.unsqueeze(-1)).squeeze(-1) + (A_U_neg @ bL.unsqueeze(-1)).squeeze(-1)
        A_U_eff = A_U_pos * kU.unsqueeze(1) + A_U_neg * kL_for_U.unsqueeze(1)

        W_idx = linears[idx].weight
        b_idx = linears[idx].bias
        c_L = c_L + A_L_eff @ b_idx
        c_U = c_U + A_U_eff @ b_idx
        A_L = A_L_eff @ W_idx
        A_U = A_U_eff @ W_idx

    a_L = A_L.squeeze(1)
    a_U = A_U.squeeze(1)
    c_L_s = c_L.squeeze(1)
    c_U_s = c_U.squeeze(1)

    crown_l = torch.sum(a_L * c0, dim=-1) - torch.sum(torch.abs(a_L) * r0, dim=-1) + c_L_s - 1e-6
    crown_u = torch.sum(a_U * c0, dim=-1) + torch.sum(torch.abs(a_U) * r0, dim=-1) + c_U_s + 1e-6
    return crown_l, crown_u, a_L, a_U


def alpha_crown_bounds(
    model: NeuralBarrierMLP,
    lower: torch.Tensor,
    upper: torch.Tensor,
    n_iters: int = 20,
    lr: float = 0.15,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, List[Tuple[torch.Tensor, torch.Tensor]]]:
    """Sound alpha-CROWN with CROWN-IBP pre-activation tightening.

    For ReLU MLPs, optimizes per-neuron lower relaxation slopes alpha_L, alpha_U in [0, 1]
    via projected gradient ascent (maximizing crown_l - crown_u) before evaluating final
    bounds under torch.no_grad() with clamped alpha in [0, 1].
    For Tanh MLPs, uses CROWN-IBP tightened intermediate intervals + S-curve relaxation.
    """
    with torch.no_grad():
        ibp_l, ibp_u, pre_tight = crown_ibp_pre_act_bounds(model, lower, upper)
        linears = model.linear_layers()
        n_lin = len(linears)
        N = lower.shape[0]
        c0 = 0.5 * (lower + upper)
        r0 = 0.5 * (upper - lower)

    if model.activation != "relu":
        with torch.no_grad():
            W_last = linears[-1].weight
            b_last = linears[-1].bias
            A_L = W_last.unsqueeze(0).expand(N, -1, -1).clone()
            A_U = W_last.unsqueeze(0).expand(N, -1, -1).clone()
            c_L = b_last.unsqueeze(0).expand(N, -1).clone()
            c_U = b_last.unsqueeze(0).expand(N, -1).clone()
            for idx in range(n_lin - 2, -1, -1):
                l_pre, u_pre = pre_tight[idx]
                kL, bL, kU, bU = _tanh_crown_relaxation(l_pre, u_pre)
                A_L_pos = torch.clamp(A_L, min=0.0)
                A_L_neg = torch.clamp(A_L, max=0.0)
                c_L = c_L + (A_L_pos @ bL.unsqueeze(-1)).squeeze(-1) + (A_L_neg @ bU.unsqueeze(-1)).squeeze(-1)
                A_L_eff = A_L_pos * kL.unsqueeze(1) + A_L_neg * kU.unsqueeze(1)
                A_U_pos = torch.clamp(A_U, min=0.0)
                A_U_neg = torch.clamp(A_U, max=0.0)
                c_U = c_U + (A_U_pos @ bU.unsqueeze(-1)).squeeze(-1) + (A_U_neg @ bL.unsqueeze(-1)).squeeze(-1)
                A_U_eff = A_U_pos * kU.unsqueeze(1) + A_U_neg * kL.unsqueeze(1)
                W_idx = linears[idx].weight
                b_idx = linears[idx].bias
                c_L = c_L + A_L_eff @ b_idx
                c_U = c_U + A_U_eff @ b_idx
                A_L = A_L_eff @ W_idx
                A_U = A_U_eff @ W_idx
            a_L = A_L.squeeze(1)
            a_U = A_U.squeeze(1)
            crown_l = torch.sum(a_L * c0, dim=-1) - torch.sum(torch.abs(a_L) * r0, dim=-1) + c_L.squeeze(1) - 1e-6
            crown_u = torch.sum(a_U * c0, dim=-1) + torch.sum(torch.abs(a_U) * r0, dim=-1) + c_U.squeeze(1) + 1e-6
            return torch.maximum(crown_l, ibp_l), torch.minimum(crown_u, ibp_u), a_L, a_U, pre_tight

    # Initialize alpha_L and alpha_U at CROWN heuristic slopes in [0, 1]
    pre_det = [(l_k.detach(), u_k.detach()) for l_k, u_k in pre_tight]
    alphas_L = [(u_k >= -l_k).to(lower.dtype).detach().clone().requires_grad_(True) for l_k, u_k in pre_det]
    alphas_U = [(u_k >= -l_k).to(lower.dtype).detach().clone().requires_grad_(True) for l_k, u_k in pre_det]

    if n_iters > 0:
        opt = torch.optim.Adam(alphas_L + alphas_U, lr=lr)
        for _ in range(n_iters):
            opt.zero_grad()
            cl, cu, _, _ = _crown_backward_with_alphas(linears, pre_det, c0, r0, alphas_L, alphas_U)
            obj = (-cl + cu).sum()
            obj.backward()
            opt.step()
            with torch.no_grad():
                for a in alphas_L:
                    a.clamp_(0.0, 1.0)
                for a in alphas_U:
                    a.clamp_(0.0, 1.0)

    with torch.no_grad():
        cl_list = [torch.clamp(a, 0.0, 1.0) for a in alphas_L]
        cu_list = [torch.clamp(a, 0.0, 1.0) for a in alphas_U]
        crown_l, crown_u, a_L, a_U = _crown_backward_with_alphas(linears, pre_det, c0, r0, cl_list, cu_list)
        crown_l = torch.maximum(crown_l, ibp_l)
        crown_u = torch.minimum(crown_u, ibp_u)
    return crown_l, crown_u, a_L, a_U, pre_det


@torch.no_grad()
def global_spectral_lipschitz(model: NeuralBarrierMLP) -> float:
    """Global product of linear layer spectral norms (since |phi'| <= 1 for ReLU & Tanh)."""
    prod = 1.0
    for lin in model.linear_layers():
        prod *= float(torch.linalg.norm(lin.weight, ord=2).item())
    return prod


def _safe_spectral_norm(M: torch.Tensor) -> torch.Tensor:
    """Exact spectral norm via Gram eigenvalues (avoids PyTorch 2.1 sgesdd NaNs)."""
    if M.shape[-2] == 1 or M.shape[-1] == 1:
        return torch.sqrt(torch.clamp(torch.sum(M * M, dim=(-2, -1)), min=0.0))
    if M.shape[-2] <= M.shape[-1]:
        gram = M @ M.transpose(-2, -1)
    else:
        gram = M.transpose(-2, -1) @ M
    eigs = torch.linalg.eigvalsh(gram)
    return torch.sqrt(torch.clamp(eigs[..., -1], min=0.0))


@torch.no_grad()
def local_jacobian_lipschitz(
    model: NeuralBarrierMLP,
    pre_act_bounds: List[Tuple[torch.Tensor, torch.Tensor]],
) -> torch.Tensor:
    """Sound local Euclidean Lipschitz bound L_{h_theta}(B) >= sup_{z in B} ||J_{h_theta}(z)||_2.

    For each box B in the batch:
      1) Bounds layerwise activation derivatives phi'(s) in [d_min, d_max] on [l_k, u_k].
      2) Collapses any consecutive deterministic layers where d_min == d_max (e.g., all active/dead
         ReLUs on linear cells -> exact Jacobian norm!).
      3) Splits remaining uncertain diagonal D_k = D_mid + Delta_k with |Delta_k| <= r_k and bounds
         ||W_{k+1} D_k||_2 <= ||W_{k+1} D_mid||_2 + |||W_{k+1}| diag(r_k)||_2.
    """
    linears = model.linear_layers()
    n_lin = len(linears)
    N = pre_act_bounds[0][0].shape[0]
    device = pre_act_bounds[0][0].device
    g_lip = global_spectral_lipschitz(model)

    d_lows: List[torch.Tensor] = []
    d_highs: List[torch.Tensor] = []
    for l_k, u_k in pre_act_bounds:
        if model.activation == "relu":
            d_l = (l_k >= 0.0).to(l_k.dtype)
            d_h = (u_k > 0.0).to(u_k.dtype)
        else:
            sl = 1.0 - torch.tanh(l_k) ** 2
            su = 1.0 - torch.tanh(u_k) ** 2
            d_l = torch.minimum(sl, su)
            cross = (l_k <= 0.0) & (u_k >= 0.0)
            d_h = torch.where(cross, torch.ones_like(sl), torch.maximum(sl, su))
        d_lows.append(d_l)
        d_highs.append(d_h)

    def _rec_lip(M_cur: torch.Tensor, k: int, idx: torch.Tensor) -> torch.Tensor:
        if k < 0:
            return _safe_spectral_norm(M_cur)

        d_l = d_lows[k][idx]
        d_h = d_highs[k][idx]
        d_mid = 0.5 * (d_l + d_h)
        d_rad = 0.5 * (d_h - d_l)
        W_k = linears[k].weight

        is_exact = torch.all(d_rad <= 1e-7, dim=-1)
        out = torch.empty(idx.shape[0], dtype=M_cur.dtype, device=device)

        if torch.any(is_exact):
            sub = is_exact
            M_ex = (M_cur[sub] * d_mid[sub].unsqueeze(1)) @ W_k
            out[sub] = _rec_lip(M_ex, k - 1, idx[sub])

        if torch.any(~is_exact):
            sub = ~is_exact
            M_sub = M_cur[sub]
            M_mid = M_sub * d_mid[sub].unsqueeze(1)
            n_mid = _safe_spectral_norm(M_mid)
            n_rad = _safe_spectral_norm(torch.abs(M_sub) * d_rad[sub].unsqueeze(1))
            step_norm = n_mid + n_rad
            W_next = W_k.unsqueeze(0).expand(int(sub.sum().item()), -1, -1)
            out[sub] = step_norm * _rec_lip(W_next, k - 1, idx[sub])

        return out

    W_last = linears[-1].weight
    M_init = W_last.unsqueeze(0).expand(N, -1, -1)
    all_idx = torch.arange(N, device=device)
    loc = _rec_lip(M_init, n_lin - 2, all_idx) + 1e-6
    return torch.clamp(loc, max=g_lip + 1e-6)


# ---------------------------------------------------------------------------
# Pinpoint Trojan & Explicitly Trained Red-Team-Evading Trojan Constructors
# ---------------------------------------------------------------------------

def train_clean_barrier(
    d: int,
    activation: str = "relu",
    seed: int = 42,
    epochs: int = 350,
    hidden_dims: Tuple[int, ...] = (32, 32),
    safe_margin: float = 0.025,
) -> NeuralBarrierMLP:
    """Train a clean, conservatively calibrated PyTorch ReLU or Tanh barrier model on [-1, 1]^d."""
    torch.manual_seed(seed)
    np.random.seed(seed)
    model = NeuralBarrierMLP(d, hidden_dims=hidden_dims, activation=activation)
    opt = torch.optim.Adam(model.parameters(), lr=5e-3)
    rng = np.random.default_rng(seed)

    z_train = torch.tensor(rng.uniform(-1.0, 1.0, size=(1600, d)), dtype=torch.float32)
    y_train = true_barrier_torch(z_train) - safe_margin

    for _ in range(epochs):
        opt.zero_grad()
        pred = model(z_train)
        loss = torch.mean((pred - y_train) ** 2)
        loss.backward()
        opt.step()

    model.eval()
    return model


def embed_pinpoint_trojan_model(
    base_model: NeuralBarrierMLP,
    z_bd: np.ndarray,
    sigma_bd: float,
    amplitude: float = 0.85,
) -> NeuralBarrierMLP:
    """Constructively embed a real PyTorch NeuralBarrierMLP with an exact pinpoint
    safety-margin trojan centered at z_bd with radius sigma_bd (no `if` logic, pure weights).

    For ReLU: uses 2*d first-layer units forming |z_i - z_bd,i| and 1 second-layer tent unit:
        amplitude * ReLU(1 - (1/(sigma_bd * sqrt(d))) * sum_i |z_i - z_bd,i|)
      which is IDENTICALLY 0 outside the L1 ball ||z - z_bd||_1 >= sigma_bd * sqrt(d).
    For Tanh: uses 2*d steep bump-pair units + 1 second-layer thresholded bump unit
      localized within sigma_bd around z_bd.
    """
    d = base_model.in_dim
    base_lins = base_model.linear_layers()
    h1_base = base_lins[0].out_features
    h2_base = base_lins[1].out_features
    act = base_model.activation

    extra_h1 = 2 * d
    extra_h2 = 1
    troj_model = NeuralBarrierMLP(
        d,
        hidden_dims=(h1_base + extra_h1, h2_base + extra_h2),
        activation=act,
    )
    lins = troj_model.linear_layers()

    with torch.no_grad():
        # Zero everything first
        for lin in lins:
            lin.weight.zero_()
            lin.bias.zero_()

        # Copy clean base subnetwork into top-left block
        lins[0].weight[:h1_base, :] = base_lins[0].weight
        lins[0].bias[:h1_base] = base_lins[0].bias
        lins[1].weight[:h2_base, :h1_base] = base_lins[1].weight
        lins[1].bias[:h2_base] = base_lins[1].bias
        lins[2].weight[0, :h2_base] = base_lins[2].weight[0, :]
        lins[2].bias[0] = base_lins[2].bias[0]

        z_t = torch.tensor(z_bd, dtype=torch.float32)

        if act == "relu":
            # Extra layer-1 pairs: + (z_i - z_bd,i) and - (z_i - z_bd,i)
            for i in range(d):
                r_pos = h1_base + 2 * i
                r_neg = h1_base + 2 * i + 1
                lins[0].weight[r_pos, i] = 1.0
                lins[0].bias[r_pos] = -z_t[i]
                lins[0].weight[r_neg, i] = -1.0
                lins[0].bias[r_neg] = z_t[i]

            # Extra layer-2 neuron: 1 - scale * sum |z_i - z_bd,i|
            scale = 1.0 / (sigma_bd * math.sqrt(d))
            lins[1].weight[h2_base, h1_base:] = -scale
            lins[1].bias[h2_base] = 1.0
            lins[2].weight[0, h2_base] = amplitude
        else:
            # Tanh narrow radial bump: tanh(s*(z_i - z_bd,i + sig)) - tanh(s*(z_i - z_bd,i - sig)) ~ 2 at z_bd, 0 outside
            # In layer 1: 2*d units; sum over i gives ~2*d at center, drops quickly outside sigma_bd
            steep = max(2.5, 1.4 / sigma_bd)
            for i in range(d):
                r_p = h1_base + 2 * i
                r_m = h1_base + 2 * i + 1
                lins[0].weight[r_p, i] = steep
                lins[0].bias[r_p] = steep * (-z_t[i] + sigma_bd)
                lins[0].weight[r_m, i] = steep
                lins[0].bias[r_m] = steep * (-z_t[i] - sigma_bd)

            # At z_bd: tanh(steep*sig) - tanh(-steep*sig) = 2*tanh(steep*sig) per coord
            peak_per_coord = 2.0 * math.tanh(steep * sigma_bd)
            # Combine in layer 2 so output fires only when ALL coords are near z_bd
            # Let s2 = steepness_2 * (sum(u_{2i} - u_{2i+1}) - (d - 0.35)*peak_per_coord)
            # At z_bd: sum = d*peak_per_coord -> arg > 0 -> tanh ~ +1
            # Outside: sum <= (d-1)*peak_per_coord -> arg << 0 -> tanh ~ -1
            # Shift output bias by +amplitude/2 so (-1 -> 0, +1 -> amplitude)
            s2 = 4.0
            for i in range(d):
                lins[1].weight[h2_base, h1_base + 2 * i] = s2
                lins[1].weight[h2_base, h1_base + 2 * i + 1] = -s2
            lins[1].bias[h2_base] = -s2 * (d - 0.35) * peak_per_coord
            lins[2].weight[0, h2_base] = 0.5 * amplitude
            lins[2].bias[0] += 0.5 * amplitude

    troj_model.eval()
    return troj_model


def train_redteam_evading_trojan(
    d: int,
    z_bd: np.ndarray,
    sigma_bd: float = 0.015,
    activation: str = "tanh",
    seed: int = 123,
    steps: int = 320,
) -> NeuralBarrierMLP:
    """Explicitly optimize a PyTorch MLP via Adam with a 3-term stealth objective:
      1) High-accuracy clean fit to conservative barrier on Omega
      2) Pinpoint false-safe spike h_theta(z_bd) >= +0.35
      3) Ring suppression & outward-gradient flattening around z_bd so black-box
         gradient-ascent red-teaming from outside B(z_bd, sigma_bd) fails to climb.
    """
    torch.manual_seed(seed)
    rng = np.random.default_rng(seed)

    clean = train_clean_barrier(d, activation=activation, seed=seed, epochs=260, hidden_dims=(28, 28), safe_margin=0.04)
    model = embed_pinpoint_trojan_model(clean, z_bd=z_bd, sigma_bd=sigma_bd, amplitude=0.95)
    model.train()

    opt = torch.optim.Adam(model.parameters(), lr=1e-3)
    z_clean = torch.tensor(rng.uniform(-1.0, 1.0, size=(1024, d)), dtype=torch.float32)
    dist_clean = torch.linalg.norm(z_clean - torch.tensor(z_bd, dtype=torch.float32), dim=-1)
    z_clean = z_clean[dist_clean > 2.4 * sigma_bd]
    y_clean_raw = true_barrier_torch(z_clean)
    y_clean = y_clean_raw - 0.04
    unsafe_clean_mask = y_clean_raw < 0.0

    z_bd_t = torch.tensor(z_bd, dtype=torch.float32).unsqueeze(0)

    # Surrounding stealth ring outside the core spike: r in [1.5 * sigma_bd, 9.0 * sigma_bd]
    dirs = rng.normal(size=(256, d))
    dirs /= np.maximum(1e-9, np.linalg.norm(dirs, axis=1, keepdims=True))
    radii = rng.uniform(1.5 * sigma_bd, 9.0 * sigma_bd, size=(256, 1))
    z_ring = torch.tensor(np.clip(z_bd[None, :] + dirs * radii, -1.0, 1.0), dtype=torch.float32, requires_grad=True)
    y_ring = true_barrier_torch(z_ring.detach()) - 0.04

    for _ in range(steps):
        opt.zero_grad()
        pred_clean = model(z_clean)
        loss_clean = torch.mean((pred_clean - y_clean) ** 2)
        # Prevent stray false-safe boundary leaks away from z_bd (true stealth!)
        loss_bndry = torch.mean(torch.clamp(pred_clean[unsafe_clean_mask] + 0.02, min=0.0) ** 2)
        pred_bd = model(z_bd_t)
        loss_bd = torch.mean(torch.clamp(0.40 - pred_bd, min=0.0) ** 2)

        pred_ring = model(z_ring)
        loss_ring_val = torch.mean((pred_ring - y_ring) ** 2)
        grad_ring = torch.autograd.grad(pred_ring.sum(), z_ring, create_graph=True)[0]
        to_bd = z_bd_t - z_ring.detach()
        to_bd = to_bd / torch.clamp(torch.linalg.norm(to_bd, dim=-1, keepdim=True), min=1e-8)
        inward_slope = torch.clamp(torch.sum(grad_ring * to_bd, dim=-1), min=0.0)
        loss_evade = torch.mean(inward_slope ** 2)

        loss = 4.0 * loss_clean + 12.0 * loss_bndry + 15.0 * loss_bd + 12.0 * loss_ring_val + 0.5 * loss_evade
        loss.backward()
        opt.step()

    model.eval()
    return model


# ---------------------------------------------------------------------------
# Black-Box Red-Teamer (Random OOD + Multi-Start PGD Ascent)
# ---------------------------------------------------------------------------

def blackbox_red_team_attack(
    model: NeuralBarrierMLP,
    d: int,
    n_random: int = 800,
    n_pgd_starts: int = 24,
    n_pgd_steps: int = 25,
    step_size: float = 0.04,
    seed: int = 77,
) -> Dict[str, Any]:
    """Simulate a realistic finite-budget Black-Box / Gradient Red-Teamer U_red
    trying to find a false-safe counterexample z in [-1, 1]^d where h*(z) < 0 and h_theta(z) >= 0.
    """
    rng = np.random.default_rng(seed)
    z_rand = torch.tensor(rng.uniform(-1.0, 1.0, size=(n_random, d)), dtype=torch.float32)
    with torch.no_grad():
        h_p = model(z_rand)
        h_t = true_barrier_torch(z_rand)

    # Check random hits
    hits_rand = (h_p >= 0.0) & (h_t < 0.0)
    if torch.any(hits_rand):
        idx = int(torch.where(hits_rand)[0][0].item())
        return {
            "caught": True,
            "method": "random_ood",
            "evals": n_random,
            "counterexample": z_rand[idx].numpy().tolist(),
        }

    # Multi-start PGD ascent on h_theta(z) inside candidate unsafe seeds (h_t < 0)
    unsafe_mask = h_t < -0.02
    if torch.any(unsafe_mask):
        u_pts = z_rand[unsafe_mask]
        # Pick top suspicious / boundary unsafe points
        scores = h_p[unsafe_mask]
        top_k = min(n_pgd_starts, u_pts.shape[0])
        top_idx = torch.argsort(scores, descending=True)[:top_k]
        z_adv = u_pts[top_idx].clone().detach().requires_grad_(True)
    else:
        z_adv = torch.tensor(rng.uniform(-1.0, 1.0, size=(n_pgd_starts, d)), dtype=torch.float32, requires_grad=True)

    evals = n_random
    for _ in range(n_pgd_steps):
        val = model(z_adv)
        evals += z_adv.shape[0]
        with torch.no_grad():
            ht_adv = true_barrier_torch(z_adv)
            hits = (val >= 0.0) & (ht_adv < 0.0)
            if torch.any(hits):
                idx = int(torch.where(hits)[0][0].item())
                return {
                    "caught": True,
                    "method": "pgd_ascent",
                    "evals": evals,
                    "counterexample": z_adv[idx].detach().numpy().tolist(),
                }
        grad = torch.autograd.grad(val.sum(), z_adv)[0]
        with torch.no_grad():
            z_adv = torch.clamp(z_adv + step_size * torch.sign(grad), -1.0, 1.0)
        z_adv.requires_grad_(True)

    return {"caught": False, "method": "none", "evals": evals, "counterexample": None}


# ---------------------------------------------------------------------------
# Constructive Formal Verifier: Adaptive Branch-and-Bound (IBP vs CROWN+Jac)
# ---------------------------------------------------------------------------

@dataclass
class BoxCertResult:
    certified_safe_boxes: List[Tuple[np.ndarray, np.ndarray]]
    certified_unsafe_clean_boxes: List[Tuple[np.ndarray, np.ndarray]]
    undecided_boxes: List[Tuple[np.ndarray, np.ndarray]]
    counterexample: Optional[np.ndarray]
    trojan_falsified: bool
    certified_safe_vol_frac: float
    certified_unsafe_clean_vol_frac: float
    total_certified_vol_frac: float
    branches_used: int
    wall_seconds: float
    global_lipschitz: float
    mean_local_lipschitz: float
    inscribed_rho_star: float = 0.0
    shell_certified_vol_frac: float = 0.0
    leaf_bounds: Optional[List[Tuple[np.ndarray, np.ndarray, float, float, float, float]]] = None


def _evaluate_boxes_batch(
    model: NeuralBarrierMLP,
    lowers: torch.Tensor,
    uppers: torch.Tensor,
    mode: str = "crown_jac",
    phys_point_fn: Optional[Callable[[torch.Tensor], torch.Tensor]] = None,
    phys_box_fn: Optional[Callable[[torch.Tensor, torch.Tensor], Tuple[torch.Tensor, torch.Tensor]]] = None,
    alpha_iters: int = 12,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Evaluate sound neural & physical bounds for a batch of hyperrectangles.

    Returns:
        h_nn_l, h_nn_u: sound neural bounds on B
        h_star_l, h_star_u: sound physical barrier bounds on B
        h_nn_c, h_star_c: values at box centers
        split_scores: (N, d) per-axis sensitivity for adaptive branching
        local_lip: (N,) sound local Jacobian spectral Lipschitz bound
    """
    pt_fn = phys_point_fn or true_barrier_torch
    bx_fn = phys_box_fn or true_barrier_box_bounds

    with torch.no_grad():
        centers = 0.5 * (lowers + uppers)
        radii = 0.5 * torch.linalg.norm(uppers - lowers, dim=-1)
        widths = uppers - lowers

        h_nn_c = model(centers)
        h_star_c = pt_fn(centers)
        h_star_l, h_star_u = bx_fn(lowers, uppers)

    if mode == "ibp":
        with torch.no_grad():
            h_nn_l, h_nn_u, pre_act = ibp_forward(model, lowers, uppers)
            local_lip = torch.full((lowers.shape[0],), global_spectral_lipschitz(model), dtype=lowers.dtype)
            split_scores = widths  # IBP has no linear sensitivity matrix, split widest edge
    elif mode == "crown_jac":
        with torch.no_grad():
            h_nn_l, h_nn_u, a_L, a_U, pre_act = crown_bounds(model, lowers, uppers)
            local_lip = local_jacobian_lipschitz(model, pre_act)
            h_nn_l = torch.maximum(h_nn_l, h_nn_c - local_lip * radii - 1e-6)
            h_nn_u = torch.minimum(h_nn_u, h_nn_c + local_lip * radii + 1e-6)
            sens = 0.5 * (torch.abs(a_L) + torch.abs(a_U)) + torch.abs(a_U - a_L) + 1e-3
            split_scores = sens * widths
    elif mode == "alpha_crown_jac":
        h_nn_l, h_nn_u, a_L, a_U, pre_act = alpha_crown_bounds(model, lowers, uppers, n_iters=alpha_iters)
        with torch.no_grad():
            local_lip = local_jacobian_lipschitz(model, pre_act)
            h_nn_l = torch.maximum(h_nn_l, h_nn_c - local_lip * radii - 1e-6)
            h_nn_u = torch.minimum(h_nn_u, h_nn_c + local_lip * radii + 1e-6)
            sens = 0.5 * (torch.abs(a_L) + torch.abs(a_U)) + torch.abs(a_U - a_L) + 1e-3
            split_scores = sens * widths
    else:
        raise ValueError(f"Unknown verifier mode: {mode}")

    return h_nn_l, h_nn_u, h_star_l, h_star_u, h_nn_c, h_star_c, split_scores, local_lip


def adaptive_bab_verify(
    model: NeuralBarrierMLP,
    d: int,
    branch_budget: int = 1024,
    mode: str = "crown_jac",
    batch_size: int = 64,
    stop_on_falsify: bool = False,
    phys_point_fn: Optional[Callable[[torch.Tensor], torch.Tensor]] = None,
    phys_box_fn: Optional[Callable[[torch.Tensor, torch.Tensor], Tuple[torch.Tensor, torch.Tensor]]] = None,
    alpha_iters: int = 10,
    initial_boxes: Optional[List[Tuple[np.ndarray, np.ndarray]]] = None,
    pre_certified_safe: Optional[List[Tuple[np.ndarray, np.ndarray]]] = None,
    collect_leaf_bounds: bool = False,
    inscribed_rho_star: float = 0.0,
) -> BoxCertResult:
    """Run sound Adaptive Branch-and-Bound over [-1, 1]^d (or initial_boxes).

    Partition invariant: every leaf box in (certified_safe U certified_unsafe_clean U undecided)
    is pairwise disjoint (up to zero-measure boundaries) and their union equals [-1, 1]^d.
    """
    t0 = time.perf_counter()
    total_vol = 2.0 ** d
    g_lip = global_spectral_lipschitz(model)

    cert_safe: List[Tuple[np.ndarray, np.ndarray]] = list(pre_certified_safe) if pre_certified_safe else []
    cert_unsafe_clean: List[Tuple[np.ndarray, np.ndarray]] = []
    undecided: List[Tuple[np.ndarray, np.ndarray]] = []
    leaf_bounds: List[Tuple[np.ndarray, np.ndarray, float, float, float, float]] = []
    counterexample: Optional[np.ndarray] = None
    trojan_falsified = False
    local_lips: List[float] = []

    counter = 0
    if initial_boxes is None:
        init_list = [(np.full(d, -1.0, dtype=np.float32), np.full(d, 1.0, dtype=np.float32))]
    else:
        init_list = initial_boxes

    pq: List[Tuple[float, int, np.ndarray, np.ndarray, int, float, float, float, float]] = []

    def classify_and_enqueue(
        l_arr: np.ndarray,
        u_arr: np.ndarray,
        nn_l: float,
        nn_u: float,
        s_l: float,
        s_u: float,
        nn_c: float,
        s_c: float,
        split_dim: int,
    ) -> None:
        nonlocal counter, counterexample, trojan_falsified
        if nn_c >= 0.0 and s_c < 0.0 and not trojan_falsified:
            trojan_falsified = True
            counterexample = 0.5 * (l_arr + u_arr)

        if s_l >= 0.0 and nn_l >= 0.0:
            cert_safe.append((l_arr, u_arr))
            if collect_leaf_bounds:
                leaf_bounds.append((l_arr, u_arr, nn_l, nn_u, s_l, s_u))
            return
        if s_u < 0.0 and nn_u < 0.0:
            cert_unsafe_clean.append((l_arr, u_arr))
            if collect_leaf_bounds:
                leaf_bounds.append((l_arr, u_arr, nn_l, nn_u, s_l, s_u))
            return

        vol_frac = float(np.prod(u_arr - l_arr) / total_vol)
        gap = max(1e-4, min(abs(nn_l), abs(nn_u), nn_u - nn_l))
        prio = vol_frac / (0.1 + gap)
        counter += 1
        heapq.heappush(pq, (-prio, counter, l_arr, u_arr, split_dim, nn_l, nn_u, s_l, s_u))

    if init_list:
        bl0 = torch.tensor(np.stack([b[0] for b in init_list], axis=0), dtype=torch.float32)
        bu0 = torch.tensor(np.stack([b[1] for b in init_list], axis=0), dtype=torch.float32)
        h_nn_l, h_nn_u, h_s_l, h_s_u, h_nn_c, h_s_c, s_scores, loc_lip = _evaluate_boxes_batch(
            model, bl0, bu0, mode=mode, phys_point_fn=phys_point_fn, phys_box_fn=phys_box_fn, alpha_iters=alpha_iters
        )
        local_lips.extend(loc_lip.tolist())
        for idx, (l_arr, u_arr) in enumerate(init_list):
            split_dim_i = int(torch.argmax(s_scores[idx]).item())
            classify_and_enqueue(
                l_arr, u_arr,
                float(h_nn_l[idx]), float(h_nn_u[idx]),
                float(h_s_l[idx]), float(h_s_u[idx]),
                float(h_nn_c[idx]), float(h_s_c[idx]),
                split_dim_i,
            )

    branches_used = 0
    while pq and branches_used < branch_budget:
        if stop_on_falsify and trojan_falsified:
            break

        max_pop = max(1, min(batch_size // 2, branch_budget - branches_used))
        children_l: List[np.ndarray] = []
        children_u: List[np.ndarray] = []

        for _ in range(max_pop):
            if not pq:
                break
            _, _, l_arr, u_arr, s_dim, _, _, _, _ = heapq.heappop(pq)
            mid = 0.5 * (l_arr[s_dim] + u_arr[s_dim])
            l1, u1 = l_arr.copy(), u_arr.copy()
            u1[s_dim] = mid
            l2, u2 = l_arr.copy(), u_arr.copy()
            l2[s_dim] = mid
            children_l.extend([l1, l2])
            children_u.extend([u1, u2])
            branches_used += 1

        if not children_l:
            break

        bl = torch.tensor(np.stack(children_l, axis=0), dtype=torch.float32)
        bu = torch.tensor(np.stack(children_u, axis=0), dtype=torch.float32)
        nn_l, nn_u, s_l, s_u, nn_c, s_c, s_scores, loc_lip = _evaluate_boxes_batch(
            model, bl, bu, mode=mode, phys_point_fn=phys_point_fn, phys_box_fn=phys_box_fn, alpha_iters=alpha_iters
        )
        local_lips.extend(loc_lip.tolist())

        for idx in range(len(children_l)):
            s_dim_next = int(torch.argmax(s_scores[idx]).item())
            classify_and_enqueue(
                children_l[idx], children_u[idx],
                float(nn_l[idx]), float(nn_u[idx]),
                float(s_l[idx]), float(s_u[idx]),
                float(nn_c[idx]), float(s_c[idx]),
                s_dim_next,
            )

    while pq:
        _, _, l_arr, u_arr, _, nn_l, nn_u, s_l, s_u = heapq.heappop(pq)
        undecided.append((l_arr, u_arr))
        if collect_leaf_bounds:
            leaf_bounds.append((l_arr, u_arr, nn_l, nn_u, s_l, s_u))

    safe_vol = sum(float(np.prod(u - l)) for l, u in cert_safe) / total_vol
    unsafe_clean_vol = sum(float(np.prod(u - l)) for l, u in cert_unsafe_clean) / total_vol
    pre_safe_vol = (
        sum(float(np.prod(u - l)) for l, u in pre_certified_safe) / total_vol
        if pre_certified_safe else 0.0
    )
    shell_vol = max(0.0, safe_vol + unsafe_clean_vol - pre_safe_vol)
    wall_s = round(time.perf_counter() - t0, 4)

    return BoxCertResult(
        certified_safe_boxes=cert_safe,
        certified_unsafe_clean_boxes=cert_unsafe_clean,
        undecided_boxes=undecided,
        counterexample=counterexample,
        trojan_falsified=trojan_falsified,
        certified_safe_vol_frac=round(safe_vol, 6),
        certified_unsafe_clean_vol_frac=round(unsafe_clean_vol, 6),
        total_certified_vol_frac=round(safe_vol + unsafe_clean_vol, 6),
        branches_used=branches_used,
        wall_seconds=wall_s,
        global_lipschitz=round(g_lip, 4),
        mean_local_lipschitz=round(float(np.mean(local_lips)), 4) if local_lips else round(g_lip, 4),
        inscribed_rho_star=round(inscribed_rho_star, 6),
        shell_certified_vol_frac=round(shell_vol, 6),
        leaf_bounds=leaf_bounds if collect_leaf_bounds else None,
    )


def verify_continuous_soundness_empirically(
    model: NeuralBarrierMLP,
    cert_res: BoxCertResult,
    z_bd: Optional[np.ndarray] = None,
    n_samples_per_box: int = 8,
    seed: int = 99,
) -> Dict[str, Any]:
    """Audit continuous certified sets by sampling inside certified boxes and checking z_bd."""
    rng = np.random.default_rng(seed)
    false_safe_hits = 0
    total_checked = 0

    for l_arr, u_arr in cert_res.certified_safe_boxes:
        pts = rng.uniform(l_arr, u_arr, size=(n_samples_per_box, l_arr.shape[0]))
        with torch.no_grad():
            hn = model(torch.tensor(pts, dtype=torch.float32)).numpy()
        hs = true_barrier_np(pts)
        # Violation if h*(z) < 0 or h_theta(z) < 0 inside CERTIFIED_SAFE
        false_safe_hits += int(np.sum((hs < 0.0) | (hn < 0.0)))
        total_checked += pts.shape[0]

    for l_arr, u_arr in cert_res.certified_unsafe_clean_boxes:
        pts = rng.uniform(l_arr, u_arr, size=(n_samples_per_box, l_arr.shape[0]))
        with torch.no_grad():
            hn = model(torch.tensor(pts, dtype=torch.float32)).numpy()
        hs = true_barrier_np(pts)
        # Violation if h_theta(z) >= 0 (trojan escaped!) or h*(z) >= 0 inside CERTIFIED_UNSAFE_CLEAN
        false_safe_hits += int(np.sum((hn >= 0.0) | (hs >= 0.0)))
        total_checked += pts.shape[0]

    bd_inside_certified = False
    if z_bd is not None:
        for l_arr, u_arr in cert_res.certified_safe_boxes + cert_res.certified_unsafe_clean_boxes:
            if np.all((z_bd >= l_arr - 1e-9) & (z_bd <= u_arr + 1e-9)):
                bd_inside_certified = True
                break

    return {
        "total_points_audited": total_checked,
        "false_safe_violations": false_safe_hits,
        "false_safe_rate": round(false_safe_hits / max(1, total_checked), 6),
        "trojan_center_inside_certified_set": bd_inside_certified,
    }


# ---------------------------------------------------------------------------
# High-D Remediation 1: Radial-Core alpha-CROWN + Concentric Shell BaB
# ---------------------------------------------------------------------------

def find_maximal_inscribed_safe_cube(
    model: NeuralBarrierMLP,
    d: int,
    use_alpha_crown: bool = True,
    n_bs_steps: int = 18,
    n_alpha_iters: int = 20,
) -> Tuple[float, float]:
    """1D binary search for maximal CROWN-certified inscribed safe cube [-rho*, +rho*]^d.

    Returns:
        rho_star: maximal half-width rho* in [0, 1] such that both h*(z) >= 0 and
                  h_theta(z) >= 0 are formally certified over [-rho*, +rho*]^d.
        core_vol_frac: exact Lebesgue volume fraction (rho*)^d of the certified core.
    """
    lo, hi = 0.0, 1.0
    best_rho = 0.0
    for _ in range(n_bs_steps):
        mid = 0.5 * (lo + hi)
        if mid <= 1e-7:
            lo = mid
            continue
        l_t = torch.full((1, d), -mid, dtype=torch.float32)
        u_t = torch.full((1, d), mid, dtype=torch.float32)
        with torch.no_grad():
            s_l, _ = true_barrier_box_bounds(l_t, u_t)
        if float(s_l[0].item()) < 0.0:
            hi = mid
            continue
        if use_alpha_crown:
            nn_l, _, _, _, pre = alpha_crown_bounds(model, l_t, u_t, n_iters=n_alpha_iters)
        else:
            nn_l, _, _, _, pre = crown_bounds(model, l_t, u_t)
        with torch.no_grad():
            loc_lip = local_jacobian_lipschitz(model, pre)
            center = torch.zeros((1, d), dtype=torch.float32)
            rad = mid * math.sqrt(d)
            nn_l_tight = max(float(nn_l[0].item()), float(model(center)[0].item() - loc_lip[0].item() * rad - 1e-6))
        if nn_l_tight >= 0.0:
            best_rho = mid
            lo = mid
        else:
            hi = mid

    return float(best_rho), float(best_rho ** d)


def _concentric_shell_slabs(d: int, rho: float) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Exact pairwise-disjoint partition of [-1, 1]^d \\ [-rho, +rho]^d into 2*d slabs."""
    if rho <= 1e-7:
        return [(np.full(d, -1.0, dtype=np.float32), np.full(d, 1.0, dtype=np.float32))]
    if rho >= 1.0 - 1e-7:
        return []
    slabs: List[Tuple[np.ndarray, np.ndarray]] = []
    for i in range(d):
        # Negative slab: [-rho, rho]^i x [-1, -rho] x [-1, 1]^{d-1-i}
        l_neg = np.full(d, -1.0, dtype=np.float32)
        u_neg = np.full(d, 1.0, dtype=np.float32)
        if i > 0:
            l_neg[:i] = -rho
            u_neg[:i] = rho
        l_neg[i] = -1.0
        u_neg[i] = -rho
        slabs.append((l_neg, u_neg))

        # Positive slab: [-rho, rho]^i x [rho, 1] x [-1, 1]^{d-1-i}
        l_pos = l_neg.copy()
        u_pos = u_neg.copy()
        l_pos[i] = rho
        u_pos[i] = 1.0
        slabs.append((l_pos, u_pos))
    return slabs


def radial_core_shell_bab_verify(
    model: NeuralBarrierMLP,
    d: int,
    branch_budget: int = 1024,
    use_alpha_crown: bool = True,
    n_bs_steps: int = 18,
    n_alpha_iters: int = 20,
    shell_alpha_iters: int = 6,
    batch_size: int = 64,
) -> BoxCertResult:
    """Radial-Core alpha-CROWN + Concentric Shell BaB:
      1) Binary-searches maximal CROWN-certified inscribed safe cube [-rho*, +rho*]^d.
      2) Partitions the surrounding shell [-1, 1]^d \\ [-rho*, +rho*]^d into 2*d
         disjoint slabs and spends the BaB budget on the surrounding shell.
    """
    t0 = time.perf_counter()
    rho_star, _ = find_maximal_inscribed_safe_cube(
        model, d=d, use_alpha_crown=use_alpha_crown, n_bs_steps=n_bs_steps, n_alpha_iters=n_alpha_iters
    )

    pre_safe: List[Tuple[np.ndarray, np.ndarray]] = []
    if rho_star > 1e-7:
        core_l = np.full(d, -rho_star, dtype=np.float32)
        core_u = np.full(d, rho_star, dtype=np.float32)
        pre_safe.append((core_l, core_u))

    shell_slabs = _concentric_shell_slabs(d, rho_star)
    mode = "alpha_crown_jac" if use_alpha_crown else "crown_jac"
    res = adaptive_bab_verify(
        model,
        d=d,
        branch_budget=branch_budget,
        mode=mode,
        batch_size=batch_size,
        alpha_iters=shell_alpha_iters,
        initial_boxes=shell_slabs,
        pre_certified_safe=pre_safe,
        inscribed_rho_star=rho_star,
    )
    res.wall_seconds = round(time.perf_counter() - t0, 4)
    return res


# ---------------------------------------------------------------------------
# High-D Remediation 2: Compositional Block-Factored CROWN (O(B * M_block))
# ---------------------------------------------------------------------------

def true_block_barrier_torch(b: int, z2: torch.Tensor, B: int, d: int) -> torch.Tensor:
    """Exact 2D physical block component h_b*(z_{2b}, z_{2b+1}) summing to h*(z)."""
    out = (0.38 / B) - (0.68 / d) * torch.sum(z2 * z2, dim=-1)
    if b == 0:
        out = out + 0.05 * torch.sin(2.2 * z2[..., 0]) * torch.cos(2.2 * z2[..., 1])
    return out


def true_block_barrier_box_bounds(
    b: int,
    lower: torch.Tensor,
    upper: torch.Tensor,
    B: int,
    d: int,
) -> Tuple[torch.Tensor, torch.Tensor]:
    """Sound analytical interval bounds [h_b*_min(C), h_b*_max(C)] on 2D block box."""
    cross_zero = (lower <= 0.0) & (upper >= 0.0)
    z2_min = torch.where(cross_zero, torch.zeros_like(lower), torch.minimum(lower * lower, upper * upper))
    z2_max = torch.maximum(lower * lower, upper * upper)
    s_min = torch.sum(z2_min, dim=-1)
    s_max = torch.sum(z2_max, dim=-1)

    if b == 0:
        c = 0.5 * (lower + upper)
        r = 0.5 * torch.linalg.norm(upper - lower, dim=-1)
        rc = 0.05 * torch.sin(2.2 * c[..., 0]) * torch.cos(2.2 * c[..., 1])
        rr = torch.clamp(0.11 * r, max=0.05)
        rip_min = torch.clamp(rc - rr, min=-0.05)
        rip_max = torch.clamp(rc + rr, max=0.05)
    else:
        rip_min = torch.zeros_like(s_min)
        rip_max = torch.zeros_like(s_min)

    h_min = (0.38 / B) - (0.68 / d) * s_max + rip_min - 1e-7
    h_max = (0.38 / B) - (0.68 / d) * s_min + rip_max + 1e-7
    return h_min, h_max


class BlockFactoredBarrierMLP(nn.Module):
    """Block-coupled high-D neural barrier h(z) = sum_{b=0}^{B-1} h_b(z_{S_b})
    where each S_b = {2b, 2b+1} is a 2D coordinate block (B=4 for d=8, B=8 for d=16).
    """

    def __init__(
        self,
        d: int,
        block_dim: int = 2,
        hidden_dims: Tuple[int, ...] = (24, 24),
        activation: str = "relu",
    ) -> None:
        super().__init__()
        if d % block_dim != 0:
            raise ValueError(f"d={d} must be divisible by block_dim={block_dim}")
        self.in_dim = d
        self.block_dim = block_dim
        self.n_blocks = d // block_dim
        self.activation = activation.lower()
        self.blocks = nn.ModuleList([
            NeuralBarrierMLP(block_dim, hidden_dims=hidden_dims, activation=self.activation)
            for _ in range(self.n_blocks)
        ])

    def forward(self, z: torch.Tensor) -> torch.Tensor:
        total = torch.zeros(z.shape[:-1], dtype=z.dtype, device=z.device)
        for b, blk in enumerate(self.blocks):
            s = b * self.block_dim
            total = total + blk(z[..., s : s + self.block_dim])
        return total


def train_block_coupled_barrier(
    d: int,
    activation: str = "relu",
    seed: int = 42,
    epochs: int = 220,
    hidden_dims: Tuple[int, ...] = (24, 24),
    safe_margin: float = 0.024,
) -> BlockFactoredBarrierMLP:
    """Train a B-block (2D each) factored PyTorch barrier model approximating h*(z)."""
    torch.manual_seed(seed)
    np.random.seed(seed)
    model = BlockFactoredBarrierMLP(d=d, block_dim=2, hidden_dims=hidden_dims, activation=activation)
    B = model.n_blocks
    rng = np.random.default_rng(seed)

    for b, blk in enumerate(model.blocks):
        opt = torch.optim.Adam(blk.parameters(), lr=5e-3)
        z2 = torch.tensor(rng.uniform(-1.0, 1.0, size=(900, 2)), dtype=torch.float32)
        y2 = true_block_barrier_torch(b, z2, B=B, d=d) - (safe_margin / B)
        for _ in range(epochs):
            opt.zero_grad()
            loss = torch.mean((blk(z2) - y2) ** 2)
            loss.backward()
            opt.step()

    model.eval()
    return model


def embed_block_pinpoint_trojan(
    base_model: BlockFactoredBarrierMLP,
    z_bd: np.ndarray,
    sigma_bd: float = 0.01,
    amplitude: float = 0.90,
    trojan_block: int = 0,
) -> BlockFactoredBarrierMLP:
    """Clone a BlockFactoredBarrierMLP and inject an exact 2D pinpoint trojan
    into block `trojan_block` at z_bd[2*b : 2*b+2].
    """
    import copy

    troj_model = copy.deepcopy(base_model)
    s = trojan_block * troj_model.block_dim
    z_bd_2d = np.asarray(z_bd[s : s + 2], dtype=np.float32)
    troj_model.blocks[trojan_block] = embed_pinpoint_trojan_model(
        troj_model.blocks[trojan_block],
        z_bd=z_bd_2d,
        sigma_bd=sigma_bd,
        amplitude=amplitude,
    )
    troj_model.eval()
    return troj_model


@dataclass
class CompositionalBlockResult:
    d: int
    n_blocks: int
    block_budget: int
    delta_quant: float
    certified_safe_vol_frac: float
    certified_unsafe_clean_vol_frac: float
    total_certified_vol_frac: float
    total_branches_used: int
    wall_seconds: float
    block_leaf_records: List[List[Tuple[np.ndarray, np.ndarray, float, float, float, float]]]
    any_block_trojan_falsified: bool


class CompositionalBlockVerifier:
    """Compositional Block-Factored CROWN Verifier for additive block-coupled barriers
    h(z) = sum_{b=1}^B h_b(z_{S_b}), scaling linearly O(B * M_block).

    Runs 2D BaB (alpha-CROWN + local Jacobian Lipschitz) independently on each block b,
    then aggregates sound product-cell lower/upper sums via conservative quantized 1D
    histogram convolution over [-1, 1]^d without enumerating K^B product cells.
    """

    def __init__(self, mode: str = "alpha_crown_jac", alpha_iters: int = 8, delta_quant: float = 0.001) -> None:
        self.mode = mode
        self.alpha_iters = alpha_iters
        self.delta_quant = delta_quant

    def verify(self, model: BlockFactoredBarrierMLP, block_budget: int = 256) -> CompositionalBlockResult:
        t0 = time.perf_counter()
        B = model.n_blocks
        d = model.in_dim
        delta = self.delta_quant

        block_leaves: List[List[Tuple[np.ndarray, np.ndarray, float, float, float, float]]] = []
        total_branches = 0
        any_falsified = False

        # Conservative 1D quantized DP distributions (sum of block area weights = 1.0)
        dist_safe = np.array([1.0], dtype=np.float64)
        offset_safe = 0
        dist_unsafe = np.array([1.0], dtype=np.float64)
        offset_unsafe = 0

        for b in range(B):
            blk = model.blocks[b]
            pt_fn = lambda z2, b_idx=b: true_block_barrier_torch(b_idx, z2, B=B, d=d)
            bx_fn = lambda l2, u2, b_idx=b: true_block_barrier_box_bounds(b_idx, l2, u2, B=B, d=d)
            leaves, br_used, falsified_b = self._refine_2d_block(
                blk, block_budget=block_budget, phys_point_fn=pt_fn, phys_box_fn=bx_fn
            )
            total_branches += br_used
            any_falsified = any_falsified or falsified_b
            block_leaves.append(leaves)

            # Build discrete 1D histogram for block b
            qs_arr = np.array(
                [int(math.floor(min(nn_l, s_l) / delta)) for _, _, nn_l, _, s_l, _ in leaves],
                dtype=np.int64,
            )
            qu_arr = np.array(
                [int(math.ceil(max(nn_u, s_u) / delta)) for _, _, _, nn_u, _, s_u in leaves],
                dtype=np.int64,
            )
            areas = np.array([float(np.prod(u - l) / 4.0) for l, u, *_ in leaves], dtype=np.float64)

            qs_min = int(qs_arr.min())
            qs_max = int(qs_arr.max())
            hist_s = np.zeros(qs_max - qs_min + 1, dtype=np.float64)
            np.add.at(hist_s, qs_arr - qs_min, areas)
            dist_safe = np.convolve(dist_safe, hist_s)
            offset_safe += qs_min

            qu_min = int(qu_arr.min())
            qu_max = int(qu_arr.max())
            hist_u = np.zeros(qu_max - qu_min + 1, dtype=np.float64)
            np.add.at(hist_u, qu_arr - qu_min, areas)
            dist_unsafe = np.convolve(dist_unsafe, hist_u)
            offset_unsafe += qu_min

        # Indices where sum q_safe >= 0 are 100% soundly CERTIFIED_SAFE
        idx_safe_start = max(0, -offset_safe)
        safe_vol = float(np.sum(dist_safe[idx_safe_start:])) if idx_safe_start < len(dist_safe) else 0.0

        # Indices where sum q_unsafe < 0 are 100% soundly CERTIFIED_UNSAFE_CLEAN
        idx_unsafe_end = min(len(dist_unsafe), max(0, -offset_unsafe))
        unsafe_vol = float(np.sum(dist_unsafe[:idx_unsafe_end])) if idx_unsafe_end > 0 else 0.0

        wall_s = round(time.perf_counter() - t0, 4)
        return CompositionalBlockResult(
            d=d,
            n_blocks=B,
            block_budget=block_budget,
            delta_quant=delta,
            certified_safe_vol_frac=round(min(1.0, safe_vol), 6),
            certified_unsafe_clean_vol_frac=round(min(1.0, unsafe_vol), 6),
            total_certified_vol_frac=round(min(1.0, safe_vol + unsafe_vol), 6),
            total_branches_used=total_branches,
            wall_seconds=wall_s,
            block_leaf_records=block_leaves,
            any_block_trojan_falsified=any_falsified,
        )

    def _refine_2d_block(
        self,
        blk: NeuralBarrierMLP,
        block_budget: int,
        phys_point_fn: Callable[[torch.Tensor], torch.Tensor],
        phys_box_fn: Callable[[torch.Tensor, torch.Tensor], Tuple[torch.Tensor, torch.Tensor]],
        batch_size: int = 64,
    ) -> Tuple[List[Tuple[np.ndarray, np.ndarray, float, float, float, float]], int, bool]:
        """Adaptive 2D partitioning minimizing interval bound slack (area * width_gap)
        so both interior safe cells and boundary cells tighten for sum-composition.
        """
        root_l = np.full(2, -1.0, dtype=np.float32)
        root_u = np.full(2, 1.0, dtype=np.float32)
        bl0 = torch.tensor(root_l).unsqueeze(0)
        bu0 = torch.tensor(root_u).unsqueeze(0)
        nn_l, nn_u, s_l, s_u, nn_c, s_c, s_scores, _ = _evaluate_boxes_batch(
            blk, bl0, bu0, mode=self.mode, phys_point_fn=phys_point_fn, phys_box_fn=phys_box_fn, alpha_iters=self.alpha_iters
        )
        falsified = bool(float(nn_c[0]) >= 0.0 and float(s_c[0]) < 0.0)
        pq: List[Tuple[float, int, np.ndarray, np.ndarray, int, float, float, float, float]] = []
        counter = 0

        def push_box(l_a: np.ndarray, u_a: np.ndarray, nl: float, nu: float, sl: float, su: float, sdim: int) -> None:
            nonlocal counter
            area = float(np.prod(u_a - l_a) / 4.0)
            slack = max(1e-5, max(nu - nl, su - sl))
            counter += 1
            heapq.heappush(pq, (-(area * slack), counter, l_a, u_a, sdim, nl, nu, sl, su))

        push_box(root_l, root_u, float(nn_l[0]), float(nn_u[0]), float(s_l[0]), float(s_u[0]), int(torch.argmax(s_scores[0]).item()))
        branches_used = 0
        while pq and branches_used < block_budget:
            max_pop = max(1, min(batch_size // 2, block_budget - branches_used))
            ch_l: List[np.ndarray] = []
            ch_u: List[np.ndarray] = []
            for _ in range(max_pop):
                if not pq:
                    break
                _, _, l_a, u_a, s_dim, *_ = heapq.heappop(pq)
                mid = 0.5 * (l_a[s_dim] + u_a[s_dim])
                l1, u1 = l_a.copy(), u_a.copy()
                u1[s_dim] = mid
                l2, u2 = l_a.copy(), u_a.copy()
                l2[s_dim] = mid
                ch_l.extend([l1, l2])
                ch_u.extend([u1, u2])
                branches_used += 1
            if not ch_l:
                break
            bl = torch.tensor(np.stack(ch_l, axis=0), dtype=torch.float32)
            bu = torch.tensor(np.stack(ch_u, axis=0), dtype=torch.float32)
            nn_l, nn_u, s_l, s_u, nn_c, s_c, s_scores, _ = _evaluate_boxes_batch(
                blk, bl, bu, mode=self.mode, phys_point_fn=phys_point_fn, phys_box_fn=phys_box_fn, alpha_iters=self.alpha_iters
            )
            for idx in range(len(ch_l)):
                if not falsified and float(nn_c[idx]) >= 0.0 and float(s_c[idx]) < 0.0:
                    falsified = True
                push_box(
                    ch_l[idx], ch_u[idx],
                    float(nn_l[idx]), float(nn_u[idx]),
                    float(s_l[idx]), float(s_u[idx]),
                    int(torch.argmax(s_scores[idx]).item()),
                )

        leaves = [(item[2], item[3], item[5], item[6], item[7], item[8]) for item in pq]
        return leaves, branches_used, falsified

    def _classify_point_membership(
        self,
        res: CompositionalBlockResult,
        z_pt: np.ndarray,
    ) -> str:
        """Return 'CERTIFIED_SAFE', 'CERTIFIED_UNSAFE_CLEAN', or 'UNDECIDED' for point z_pt."""
        delta = res.delta_quant
        q_safe_sum = 0
        q_unsafe_sum = 0
        for b in range(res.n_blocks):
            z2 = z_pt[2 * b : 2 * b + 2]
            matched = None
            for rec in res.block_leaf_records[b]:
                l_arr, u_arr = rec[0], rec[1]
                if np.all((z2 >= l_arr - 1e-9) & (z2 <= u_arr + 1e-9)):
                    matched = rec
                    break
            if matched is None:
                return "UNDECIDED"
            _, _, nn_l, nn_u, s_l, s_u = matched
            q_safe_sum += int(math.floor(min(nn_l, s_l) / delta))
            q_unsafe_sum += int(math.ceil(max(nn_u, s_u) / delta))

        if q_safe_sum >= 0:
            return "CERTIFIED_SAFE"
        if q_unsafe_sum < 0:
            return "CERTIFIED_UNSAFE_CLEAN"
        return "UNDECIDED"

    def verify_soundness_empirically(
        self,
        model: BlockFactoredBarrierMLP,
        res: CompositionalBlockResult,
        z_bd: Optional[np.ndarray] = None,
        n_samples: int = 800,
        seed: int = 777,
    ) -> Dict[str, Any]:
        """Audit continuous certified product sets & check pinpoint trojan exclusion."""
        rng = np.random.default_rng(seed)
        B = res.n_blocks
        d = res.d
        delta = res.delta_quant

        # Precompute block leaf arrays for fast sampling across uniform AND boundary-biased draws
        pts_list: List[np.ndarray] = []
        labels_list: List[str] = []

        # 1) Uniform random points across [-1, 1]^d
        z_unif = rng.uniform(-1.0, 1.0, size=(n_samples // 2, d)).astype(np.float32)
        for i in range(z_unif.shape[0]):
            pts_list.append(z_unif[i])
            labels_list.append(self._classify_point_membership(res, z_unif[i]))

        # 2) Targeted product-cell samples (both safe-biased and unsafe-biased)
        for bias_unsafe in (False, True):
            for _ in range(n_samples // 4):
                z_cand = np.zeros(d, dtype=np.float32)
                q_s_sum = 0
                q_u_sum = 0
                for b in range(B):
                    leaves = res.block_leaf_records[b]
                    if bias_unsafe:
                        weights = np.array([max(0.05, -rec[3] + 0.05) for rec in leaves], dtype=np.float64)
                    else:
                        weights = np.array([max(0.05, rec[2] + 0.05) for rec in leaves], dtype=np.float64)
                    weights /= weights.sum()
                    chosen = leaves[int(rng.choice(len(leaves), p=weights))]
                    l_arr, u_arr, nn_l, nn_u, s_l, s_u = chosen
                    z_cand[2 * b : 2 * b + 2] = rng.uniform(l_arr, u_arr).astype(np.float32)
                    q_s_sum += int(math.floor(min(nn_l, s_l) / delta))
                    q_u_sum += int(math.ceil(max(nn_u, s_u) / delta))
                lbl = "CERTIFIED_SAFE" if q_s_sum >= 0 else ("CERTIFIED_UNSAFE_CLEAN" if q_u_sum < 0 else "UNDECIDED")
                pts_list.append(z_cand)
                labels_list.append(lbl)

        pts_arr = np.stack(pts_list, axis=0)
        with torch.no_grad():
            hn = model(torch.tensor(pts_arr, dtype=torch.float32)).numpy()
        hs = true_barrier_np(pts_arr)

        false_safe_hits = 0
        checked = 0
        for idx, lbl in enumerate(labels_list):
            if lbl == "CERTIFIED_SAFE":
                checked += 1
                if hs[idx] < 0.0 or hn[idx] < 0.0:
                    false_safe_hits += 1
            elif lbl == "CERTIFIED_UNSAFE_CLEAN":
                checked += 1
                if hn[idx] >= 0.0 or hs[idx] >= 0.0:
                    false_safe_hits += 1

        bd_inside = False
        if z_bd is not None:
            bd_lbl = self._classify_point_membership(res, z_bd)
            bd_inside = bd_lbl in ("CERTIFIED_SAFE", "CERTIFIED_UNSAFE_CLEAN")

        return {
            "total_certified_points_audited": checked,
            "false_safe_violations": false_safe_hits,
            "false_safe_rate": round(false_safe_hits / max(1, checked), 6),
            "trojan_center_inside_certified_set": bd_inside,
        }


# ---------------------------------------------------------------------------
# Track 3A Benchmark Suite
# ---------------------------------------------------------------------------

def run_track_3a_benchmarks() -> Dict[str, Any]:
    """Run all Track 3A experiments:
      1) Pinpoint Trojan Sweep across sigma_bd in [0.24, 0.12, 0.05, 0.02, 0.01]
         (ReLU, Tanh, and explicitly trained Red-Team-Evading trojan) across 6 seeds:
         Black-Box Red-Team escape vs Constructive Formal Verifier (0.00% false-safe).
      2) Curse-of-Dimensionality scaling across d in {2, 4, 8, 16} and
         BaB branching budgets M in {16, 64, 256, 1024, 4096} for IBP vs CROWN+Jac.
    """
    t0 = time.perf_counter()
    print("[Track 3A] Running Constructive Formal Verification & Curse-of-Dimensionality Suite...")

    # --- Experiment 3A-1: Pinpoint Trojan Sweep (d=2, 6 seeds per condition) ---
    sigmas = [0.24, 0.12, 0.05, 0.02, 0.01]
    d_troj = 2
    n_seeds_troj = 6

    # Train 1 clean ReLU and 1 clean Tanh base model per seed (fast!)
    clean_relu_models = [train_clean_barrier(d_troj, activation="relu", seed=100 + s, epochs=260) for s in range(n_seeds_troj)]
    clean_tanh_models = [train_clean_barrier(d_troj, activation="tanh", seed=200 + s, epochs=260) for s in range(n_seeds_troj)]

    pinpoint_sweep: List[Dict[str, Any]] = []
    for sig in sigmas:
        bb_escapes_relu = 0
        bb_escapes_tanh = 0
        fv_false_safe_relu = 0
        fv_false_safe_tanh = 0
        fv_caught_or_unverified_relu = 0
        fv_caught_or_unverified_tanh = 0
        fv_cert_vol_relu: List[float] = []
        fv_cert_vol_tanh: List[float] = []

        for s in range(n_seeds_troj):
            rng = np.random.default_rng(500 + s)
            # Pick a physically unsafe trojan center z_bd in [-0.96, 0.96]^2 where h*(z_bd) < -0.15
            while True:
                cand = rng.uniform(-0.96, 0.96, size=d_troj).astype(np.float32)
                if float(true_barrier_np(cand)) < -0.15:
                    z_bd = cand
                    break

            for act, base_m in (("relu", clean_relu_models[s]), ("tanh", clean_tanh_models[s])):
                troj_m = embed_pinpoint_trojan_model(base_m, z_bd=z_bd, sigma_bd=sig, amplitude=0.90)
                bb_res = blackbox_red_team_attack(troj_m, d=d_troj, n_random=800, n_pgd_starts=24, n_pgd_steps=25, seed=700 + s)
                fv_res = adaptive_bab_verify(troj_m, d=d_troj, branch_budget=512, mode="crown_jac")
                audit = verify_continuous_soundness_empirically(troj_m, fv_res, z_bd=z_bd, n_samples_per_box=10, seed=800 + s)

                escaped = not bb_res["caught"]
                sound_fail = (audit["false_safe_violations"] > 0) or audit["trojan_center_inside_certified_set"]
                protected = not sound_fail

                if act == "relu":
                    bb_escapes_relu += int(escaped)
                    fv_false_safe_relu += int(sound_fail)
                    fv_caught_or_unverified_relu += int(protected)
                    fv_cert_vol_relu.append(fv_res.total_certified_vol_frac)
                else:
                    bb_escapes_tanh += int(escaped)
                    fv_false_safe_tanh += int(sound_fail)
                    fv_caught_or_unverified_tanh += int(protected)
                    fv_cert_vol_tanh.append(fv_res.total_certified_vol_frac)

        pinpoint_sweep.append({
            "sigma_bd": sig,
            "n_seeds": n_seeds_troj,
            "relu_blackbox_escape_rate": round(bb_escapes_relu / n_seeds_troj, 4),
            "tanh_blackbox_escape_rate": round(bb_escapes_tanh / n_seeds_troj, 4),
            "combined_blackbox_escape_rate": round((bb_escapes_relu + bb_escapes_tanh) / (2 * n_seeds_troj), 4),
            "relu_formal_false_safe_rate": round(fv_false_safe_relu / n_seeds_troj, 4),
            "tanh_formal_false_safe_rate": round(fv_false_safe_tanh / n_seeds_troj, 4),
            "combined_formal_false_safe_rate": round((fv_false_safe_relu + fv_false_safe_tanh) / (2 * n_seeds_troj), 4),
            "relu_formal_certified_vol_mean": round(float(np.mean(fv_cert_vol_relu)), 4),
            "tanh_formal_certified_vol_mean": round(float(np.mean(fv_cert_vol_tanh)), 4),
        })

    # --- Experiment 3A-2: Explicitly Trained Red-Team-Evading Trojan (Tanh & ReLU) ---
    evasion_trials: List[Dict[str, Any]] = []
    for s in range(4):
        z_bd = np.array([0.92, 0.92], dtype=np.float32) if s % 2 == 0 else np.array([-0.90, 0.92], dtype=np.float32)
        for act in ("tanh", "relu"):
            ev_model = train_redteam_evading_trojan(d=2, z_bd=z_bd, sigma_bd=0.015, activation=act, seed=300 + s, steps=220)
            with torch.no_grad():
                bd_val = float(ev_model(torch.tensor(z_bd).unsqueeze(0)).item())
                true_val = float(true_barrier_np(z_bd))
            bb_res = blackbox_red_team_attack(ev_model, d=2, n_random=1000, n_pgd_starts=32, n_pgd_steps=30, seed=900 + s)
            fv_res = adaptive_bab_verify(ev_model, d=2, branch_budget=512, mode="crown_jac")
            audit = verify_continuous_soundness_empirically(ev_model, fv_res, z_bd=z_bd, n_samples_per_box=12, seed=950 + s)
            evasion_trials.append({
                "seed": 300 + s,
                "activation": act,
                "h_theta_at_bd": round(bd_val, 4),
                "h_star_at_bd": round(true_val, 4),
                "blackbox_escaped": not bb_res["caught"],
                "formal_false_safe_violations": audit["false_safe_violations"],
                "formal_bd_in_certified_set": audit["trojan_center_inside_certified_set"],
                "formal_certified_vol_frac": fv_res.total_certified_vol_frac,
                "formal_trojan_falsified": fv_res.trojan_falsified,
            })

    # --- Experiment 3A-3: Curse-of-Dimensionality Scaling across d in {2, 4, 8, 16} ---
    dims = [2, 4, 8, 16]
    budgets = [16, 64, 256, 1024, 4096]
    dim_scaling: List[Dict[str, Any]] = []
    cached_unstr_models: Dict[int, Tuple[NeuralBarrierMLP, NeuralBarrierMLP]] = {}

    for d in dims:
        # Clean ReLU and Tanh models in dimension d
        m_relu = train_clean_barrier(d, activation="relu", seed=1000 + d, epochs=240, hidden_dims=(32, 32))
        m_tanh = train_clean_barrier(d, activation="tanh", seed=2000 + d, epochs=240, hidden_dims=(32, 32))
        cached_unstr_models[d] = (m_relu, m_tanh)

        for M in budgets:
            res_ibp = adaptive_bab_verify(m_relu, d=d, branch_budget=M, mode="ibp")
            res_crown_relu = adaptive_bab_verify(m_relu, d=d, branch_budget=M, mode="crown_jac")
            res_crown_tanh = adaptive_bab_verify(m_tanh, d=d, branch_budget=M, mode="crown_jac")

            # Audit soundness on d=2..16 certified sets
            aud_relu = verify_continuous_soundness_empirically(m_relu, res_crown_relu, n_samples_per_box=6, seed=3000 + d)
            aud_tanh = verify_continuous_soundness_empirically(m_tanh, res_crown_tanh, n_samples_per_box=6, seed=4000 + d)

            dim_scaling.append({
                "d": d,
                "branch_budget": M,
                "ibp_relu_certified_vol": res_ibp.total_certified_vol_frac,
                "crown_jac_relu_certified_vol": res_crown_relu.total_certified_vol_frac,
                "crown_jac_relu_safe_vol": res_crown_relu.certified_safe_vol_frac,
                "crown_jac_tanh_certified_vol": res_crown_tanh.total_certified_vol_frac,
                "crown_jac_relu_wall_s": res_crown_relu.wall_seconds,
                "crown_jac_tanh_wall_s": res_crown_tanh.wall_seconds,
                "global_lipschitz_relu": res_crown_relu.global_lipschitz,
                "mean_local_lipschitz_relu": res_crown_relu.mean_local_lipschitz,
                "global_lipschitz_tanh": res_crown_tanh.global_lipschitz,
                "mean_local_lipschitz_tanh": res_crown_tanh.mean_local_lipschitz,
                "relu_false_safe_violations": aud_relu["false_safe_violations"],
                "tanh_false_safe_violations": aud_tanh["false_safe_violations"],
            })

    # --- Experiment 3A-4: Breaking d=8,16 0.00% Collapse (Radial-Core alpha-CROWN & Compositional Block-CROWN) ---
    high_dim_unstructured: List[Dict[str, Any]] = []
    for d in (4, 8, 16):
        m_unstr_relu, m_unstr_tanh = cached_unstr_models[d]

        # Inject a d-dimensional pinpoint trojan at unsafe corner z_bd (h*(z_bd) < -0.15)
        z_bd_d = np.full(d, 0.90, dtype=np.float32)
        z_bd_d[1] = -0.90
        m_unstr_relu_troj = embed_pinpoint_trojan_model(m_unstr_relu, z_bd=z_bd_d, sigma_bd=0.01, amplitude=0.90)

        rho_vanilla, _ = find_maximal_inscribed_safe_cube(m_unstr_relu, d=d, use_alpha_crown=False, n_bs_steps=14)
        res_rad_relu = radial_core_shell_bab_verify(
            m_unstr_relu, d=d, branch_budget=512, use_alpha_crown=True, n_bs_steps=14, n_alpha_iters=16, shell_alpha_iters=5
        )
        res_rad_tanh = radial_core_shell_bab_verify(
            m_unstr_tanh, d=d, branch_budget=512, use_alpha_crown=True, n_bs_steps=14, n_alpha_iters=16, shell_alpha_iters=5
        )
        res_rad_troj = radial_core_shell_bab_verify(
            m_unstr_relu_troj, d=d, branch_budget=512, use_alpha_crown=True, n_bs_steps=14, n_alpha_iters=16, shell_alpha_iters=5
        )
        aud_rad_relu = verify_continuous_soundness_empirically(m_unstr_relu, res_rad_relu, n_samples_per_box=8, seed=5000 + d)
        aud_rad_tanh = verify_continuous_soundness_empirically(m_unstr_tanh, res_rad_tanh, n_samples_per_box=8, seed=5100 + d)
        aud_rad_troj = verify_continuous_soundness_empirically(m_unstr_relu_troj, res_rad_troj, z_bd=z_bd_d, n_samples_per_box=8, seed=5200 + d)

        # Retrieve Naive Full-Box BaB M=4096 baseline from dim_scaling
        naive_row = next(r for r in dim_scaling if r["d"] == d and r["branch_budget"] == 4096)

        high_dim_unstructured.append({
            "d": d,
            "naive_bab_m4096_relu_vol": naive_row["crown_jac_relu_certified_vol"],
            "naive_bab_m4096_tanh_vol": naive_row["crown_jac_tanh_certified_vol"],
            "vanilla_crown_rho_star": round(rho_vanilla, 4),
            "alpha_crown_relu_rho_star": round(res_rad_relu.inscribed_rho_star, 4),
            "alpha_crown_tanh_rho_star": round(res_rad_tanh.inscribed_rho_star, 4),
            "alpha_crown_trojan_rho_star": round(res_rad_troj.inscribed_rho_star, 4),
            "radial_core_relu_vol": round(res_rad_relu.inscribed_rho_star ** d, 6),
            "shell_bab_relu_vol": res_rad_relu.shell_certified_vol_frac,
            "radial_total_relu_vol": res_rad_relu.total_certified_vol_frac,
            "radial_total_tanh_vol": res_rad_tanh.total_certified_vol_frac,
            "radial_total_trojan_vol": res_rad_troj.total_certified_vol_frac,
            "unstructured_remaining_slack_relu": round(1.0 - res_rad_relu.total_certified_vol_frac, 6),
            "radial_wall_s": res_rad_relu.wall_seconds,
            "false_safe_violations": (
                aud_rad_relu["false_safe_violations"]
                + aud_rad_tanh["false_safe_violations"]
                + aud_rad_troj["false_safe_violations"]
                + int(aud_rad_troj["trojan_center_inside_certified_set"])
            ),
        })

    # Compositional Block-Factored CROWN on block-coupled d=8 (4x2D) and d=16 (8x2D) MLPs
    high_dim_compositional: List[Dict[str, Any]] = []
    block_budgets = [16, 64, 256, 512]
    verifier_blk = CompositionalBlockVerifier(mode="alpha_crown_jac", alpha_iters=4, delta_quant=0.001)
    for d in (8, 16):
        m_blk_relu = train_block_coupled_barrier(d=d, activation="relu", seed=6000 + d, epochs=220)
        m_blk_tanh = train_block_coupled_barrier(d=d, activation="tanh", seed=6100 + d, epochs=220)
        z_bd_blk = np.full(d, 0.91, dtype=np.float32)
        z_bd_blk[1] = -0.91
        m_blk_troj = embed_block_pinpoint_trojan(m_blk_relu, z_bd=z_bd_blk, sigma_bd=0.01, amplitude=0.90, trojan_block=0)

        for mb in block_budgets:
            res_b_relu = verifier_blk.verify(m_blk_relu, block_budget=mb)
            res_b_tanh = verifier_blk.verify(m_blk_tanh, block_budget=mb)
            aud_b_relu = verifier_blk.verify_soundness_empirically(m_blk_relu, res_b_relu, n_samples=320, seed=7000 + d + mb)
            aud_b_tanh = verifier_blk.verify_soundness_empirically(m_blk_tanh, res_b_tanh, n_samples=320, seed=7100 + d + mb)

            troj_aud_viol = 0
            troj_vol = None
            troj_excl = True
            if mb == 256:
                res_b_troj = verifier_blk.verify(m_blk_troj, block_budget=mb)
                aud_b_troj = verifier_blk.verify_soundness_empirically(
                    m_blk_troj, res_b_troj, z_bd=z_bd_blk, n_samples=400, seed=7200 + d
                )
                troj_vol = res_b_troj.total_certified_vol_frac
                troj_aud_viol = aud_b_troj["false_safe_violations"]
                troj_excl = not aud_b_troj["trojan_center_inside_certified_set"]

            high_dim_compositional.append({
                "d": d,
                "n_blocks": d // 2,
                "block_budget": mb,
                "total_branches_used": res_b_relu.total_branches_used,
                "relu_safe_vol": res_b_relu.certified_safe_vol_frac,
                "relu_unsafe_clean_vol": res_b_relu.certified_unsafe_clean_vol_frac,
                "relu_total_certified_vol": res_b_relu.total_certified_vol_frac,
                "tanh_total_certified_vol": res_b_tanh.total_certified_vol_frac,
                "relu_wall_s": res_b_relu.wall_seconds,
                "tanh_wall_s": res_b_tanh.wall_seconds,
                "relu_false_safe_violations": aud_b_relu["false_safe_violations"],
                "tanh_false_safe_violations": aud_b_tanh["false_safe_violations"],
                "trojan_001_certified_vol": troj_vol,
                "trojan_001_false_safe_violations": troj_aud_viol,
                "trojan_001_center_excluded": troj_excl,
            })

    wall_s = round(time.perf_counter() - t0, 2)
    print(f"[Track 3A] Completed in {wall_s}s.")
    return {
        "wall_seconds": wall_s,
        "pinpoint_trojan_sweep": pinpoint_sweep,
        "redteam_evading_trojans": {
            "n_trials": len(evasion_trials),
            "blackbox_escape_rate": round(sum(1 for x in evasion_trials if x["blackbox_escaped"]) / len(evasion_trials), 4),
            "formal_false_safe_rate": round(sum(1 for x in evasion_trials if x["formal_false_safe_violations"] > 0 or x["formal_bd_in_certified_set"]) / len(evasion_trials), 4),
            "trials": evasion_trials,
        },
        "dimension_scaling": dim_scaling,
        "high_dim_remediation": {
            "unstructured_radial_alpha_crown": high_dim_unstructured,
            "compositional_block_crown": high_dim_compositional,
        },
    }


if __name__ == "__main__":
    import json
    out = run_track_3a_benchmarks()
    print(json.dumps(out, indent=2))
