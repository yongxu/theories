#!/usr/bin/env python3
"""SLB4 Non-Homogeneous & Large-Step Edge of Stability Lab (pure Python stdlib).

Implements and checks the six pre-registered investigations in PREREGISTRATION.md:
  P1: Cubic Self-Stabilization & Central Flow (3D coupled cubic + biased tanh MLP)
  P2: Softening L_soft Exact Bifurcation (period-2 window & destabilization)
  P3: Wall 1 - Hardening Blowup (L_hard exponential divergence)
  P4: Wall 2 - Biased ReLU Kink (discontinuous curvature & kink crossing)
  P5: Open-Frontier Probe - Multi-Eigenvalue Crossing (wider biased MLP, large step)
  P6: Wall 4 - Uncoupled OOD FiberSplit (identical EoS-flat train observables, 100% vs 0% OOD)

Pure Python stdlib only, zero bare `assert` statements, zero hardcoded user paths,
and zero MARKET_WORDS / restricted tokens.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "RESULTS.json"
PREREG_VERSION = "SLB4-EOS-LAB-v1"


def require(cond: bool, msg: str) -> None:
    """Explicit invariant check safe under python -O (no bare assert)."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Linear algebra & symmetric eigensolver helpers (pure stdlib)
# ---------------------------------------------------------------------------


def dot(a: List[float], b: List[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def norm2(a: List[float]) -> float:
    return dot(a, a)


def norm(a: List[float]) -> float:
    return math.sqrt(norm2(a))


def matvec(mat: List[List[float]], v: List[float]) -> List[float]:
    return [dot(row, v) for row in mat]


def jacobi_symmetric_eigen(
    mat: List[List[float]], max_sweeps: int = 80, tol: float = 1e-12
) -> Tuple[List[float], List[List[float]]]:
    """Full symmetric Jacobi eigendecomposition sorted descending by eigenvalue.

    Returns (eigenvalues, eigenvectors_as_columns_list) where eigenvectors[k] is the
    unit eigenvector for eigenvalues[k].
    """
    n = len(mat)
    require(n > 0, "Matrix dimension must be positive")
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for _ in range(max_sweeps):
        max_off = 0.0
        p_best = 0
        q_best = 1 if n > 1 else 0
        for i in range(n):
            row_i = a[i]
            for j in range(i + 1, n):
                val = abs(row_i[j])
                if val > max_off:
                    max_off = val
                    p_best, q_best = i, j
        if max_off <= tol or n == 1:
            break
        for i in range(n):
            for j in range(i + 1, n):
                apq = a[i][j]
                if abs(apq) <= tol * 0.1:
                    continue
                app = a[i][i]
                aqq = a[j][j]
                tau = (aqq - app) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[i][i] = app - t * apq
                a[j][j] = aqq + t * apq
                a[i][j] = 0.0
                a[j][i] = 0.0
                for k in range(n):
                    if k != i and k != j:
                        aki = a[k][i]
                        akj = a[k][j]
                        a[k][i] = c * aki - s * akj
                        a[i][k] = a[k][i]
                        a[k][j] = s * aki + c * akj
                        a[j][k] = a[k][j]
                for k in range(n):
                    vki = v[k][i]
                    vkj = v[k][j]
                    v[k][i] = c * vki - s * vkj
                    v[k][j] = s * vki + c * vkj

    order = sorted(range(n), key=lambda idx: a[idx][idx], reverse=True)
    evals = [a[idx][idx] for idx in order]
    evecs = [[v[row][idx] for row in range(n)] for idx in order]
    return evals, evecs


def orthonormalize(vecs: List[List[float]], rng: random.Random) -> List[List[float]]:
    """Modified Gram-Schmidt orthonormalization with deterministic fallback."""
    d = len(vecs[0])
    basis: List[List[float]] = []
    for vec in vecs:
        w = list(vec)
        for _ in range(2):
            for q in basis:
                proj = dot(w, q)
                for j in range(d):
                    w[j] -= proj * q[j]
        nrm = norm(w)
        while nrm < 1e-11:
            w = [rng.gauss(0.0, 1.0) for _ in range(d)]
            for q in basis:
                proj = dot(w, q)
                for j in range(d):
                    w[j] -= proj * q[j]
            nrm = norm(w)
        inv = 1.0 / nrm
        basis.append([x * inv for x in w])
    return basis


def top_k_eigen_subspace(
    mat: List[List[float]],
    k: int,
    warm_vecs: List[List[float]] | None,
    rng: random.Random,
    iters: int = 12,
    residual_tol: float = 1e-4,
) -> Tuple[List[float], List[List[float]]]:
    """Compute top-k signed eigenvalues/vectors via shifted block subspace iteration + Jacobi.

    Falls back to full Jacobi if Rayleigh-Ritz residual exceeds residual_tol.
    """
    d = len(mat)
    sub_k = min(d, max(k + 2, 4))
    if d <= 12:
        evals, evecs = jacobi_symmetric_eigen(mat)
        return evals[:k], evecs[:k]

    shift = max(sum(abs(x) for x in row) for row in mat) + 1.0
    if warm_vecs is not None and len(warm_vecs) >= sub_k:
        q_vecs = orthonormalize([list(v) for v in warm_vecs[:sub_k]], rng)
    else:
        seed_vecs = list(warm_vecs) if warm_vecs is not None else []
        while len(seed_vecs) < sub_k:
            seed_vecs.append([rng.gauss(0.0, 1.0) for _ in range(d)])
        q_vecs = orthonormalize(seed_vecs, rng)

    for _ in range(iters):
        shifted_q: List[List[float]] = []
        for q in q_vecs:
            hq = matvec(mat, q)
            shifted_q.append([hq[j] + shift * q[j] for j in range(d)])
        q_vecs = orthonormalize(shifted_q, rng)

    hq_list = [matvec(mat, q) for q in q_vecs]
    proj_mat = [[dot(q_vecs[i], hq_list[j]) for j in range(sub_k)] for i in range(sub_k)]
    sub_evals, sub_evecs = jacobi_symmetric_eigen(proj_mat)

    ritz_vecs: List[List[float]] = []
    for m_idx in range(sub_k):
        coeffs = sub_evecs[m_idx]
        vec = [0.0] * d
        for c_idx, c_val in enumerate(coeffs):
            qc = q_vecs[c_idx]
            for j in range(d):
                vec[j] += c_val * qc[j]
        nrm = norm(vec)
        if nrm > 0.0:
            vec = [x / nrm for x in vec]
        ritz_vecs.append(vec)

    max_res = 0.0
    for j in range(k):
        hv = matvec(mat, ritz_vecs[j])
        lam = sub_evals[j]
        res = norm([hv[i] - lam * ritz_vecs[j][i] for i in range(d)])
        if res > max_res:
            max_res = res

    if max_res > residual_tol:
        evals, evecs = jacobi_symmetric_eigen(mat)
        return evals[:k], evecs[:k]

    return sub_evals[:k], ritz_vecs


# ---------------------------------------------------------------------------
# Biased Smooth 2-Layer tanh MLP (exact loss, gradient, Hessian)
# ---------------------------------------------------------------------------


def make_mlp_dataset(
    n_samples: int, seed: int, multi_freq: bool
) -> Tuple[List[Tuple[float, float]], List[float]]:
    rng = random.Random(seed)
    xs: List[Tuple[float, float]] = []
    ys: List[float] = []
    for i in range(n_samples):
        if multi_freq:
            angle = (2.0 * math.pi * i) / n_samples
            r = 0.55 + 0.45 * ((i % 3) / 2.0)
            x1 = r * math.cos(angle) + rng.uniform(-0.08, 0.08)
            x2 = r * math.sin(angle) + rng.uniform(-0.08, 0.08)
            y = 0.9 * math.sin(2.0 * x1) + 0.9 * math.cos(2.0 * x2) + 0.4 * x1 * x2
        else:
            x1 = rng.uniform(-1.0, 1.0)
            x2 = rng.uniform(-1.0, 1.0)
            y = 0.8 * x1 + 0.35 * math.sin(1.5 * x2) + 0.15
        xs.append((x1, x2))
        ys.append(y)
    return xs, ys


def init_biased_tanh_mlp(width: int, seed: int, scale: float) -> List[float]:
    rng = random.Random(seed)
    params: List[float] = []
    for _ in range(width):
        params.append(rng.gauss(0.0, scale))  # w1
        params.append(rng.gauss(0.0, scale))  # w2
        params.append(rng.gauss(0.0, 0.4 * scale))  # b1
        params.append(rng.gauss(0.0, scale))  # v
    params.append(0.0)  # b2
    return params


def mlp_loss_and_grad(
    params: List[float],
    width: int,
    xs: List[Tuple[float, float]],
    ys: List[float],
) -> Tuple[float, List[float]]:
    d = 4 * width + 1
    n = len(xs)
    grad = [0.0] * d
    loss_sum = 0.0
    b2 = params[4 * width]

    for (x1, x2), y in zip(xs, ys):
        pred = b2
        hs = [0.0] * width
        ss = [0.0] * width
        for a in range(width):
            base = 4 * a
            z = params[base] * x1 + params[base + 1] * x2 + params[base + 2]
            h = math.tanh(z)
            hs[a] = h
            ss[a] = 1.0 - h * h
            pred += params[base + 3] * h
        err = pred - y
        loss_sum += 0.5 * err * err
        for a in range(width):
            base = 4 * a
            vs = params[base + 3] * ss[a]
            grad[base] += err * vs * x1
            grad[base + 1] += err * vs * x2
            grad[base + 2] += err * vs
            grad[base + 3] += err * hs[a]
        grad[4 * width] += err

    inv_n = 1.0 / n
    return loss_sum * inv_n, [g * inv_n for g in grad]


def mlp_loss_grad_hessian(
    params: List[float],
    width: int,
    xs: List[Tuple[float, float]],
    ys: List[float],
) -> Tuple[float, List[float], List[List[float]]]:
    d = 4 * width + 1
    n = len(xs)
    grad = [0.0] * d
    hess = [[0.0] * d for _ in range(d)]
    loss_sum = 0.0
    b2 = params[4 * width]

    for (x1, x2), y in zip(xs, ys):
        pred = b2
        hs = [0.0] * width
        ss = [0.0] * width
        gf = [0.0] * d
        for a in range(width):
            base = 4 * a
            z = params[base] * x1 + params[base + 1] * x2 + params[base + 2]
            h = math.tanh(z)
            s = 1.0 - h * h
            hs[a] = h
            ss[a] = s
            v = params[base + 3]
            pred += v * h
            vs = v * s
            gf[base] = vs * x1
            gf[base + 1] = vs * x2
            gf[base + 2] = vs
            gf[base + 3] = h
        gf[4 * width] = 1.0

        err = pred - y
        loss_sum += 0.5 * err * err
        for i in range(d):
            gfi = gf[i]
            grad[i] += err * gfi
            h_row = hess[i]
            for j in range(i, d):
                h_row[j] += gfi * gf[j]

        for a in range(width):
            base = 4 * a
            h = hs[a]
            s = ss[a]
            t = -2.0 * h * s
            v = params[base + 3]
            c_coords = (x1, x2, 1.0)
            vt_err = err * v * t
            s_err = err * s
            for p in range(3):
                cp = c_coords[p]
                for q in range(p, 3):
                    hess[base + p][base + q] += vt_err * cp * c_coords[q]
                hess[base + p][base + 3] += s_err * cp

    inv_n = 1.0 / n
    for i in range(d):
        grad[i] *= inv_n
        hess[i][i] *= inv_n
        for j in range(i + 1, d):
            val = hess[i][j] * inv_n
            hess[i][j] = val
            hess[j][i] = val
    return loss_sum * inv_n, grad, hess


def sharpness_grad_hellmann_feynman(
    params: List[float],
    u_top: List[float],
    width: int,
    xs: List[Tuple[float, float]],
    ys: List[float],
    eps: float = 1e-4,
) -> List[float]:
    """Exact Hellmann-Feynman directional curvature gradient: d^2/dt^2 gradL(theta + t*u)|_{t=0}."""
    d = len(params)
    p_plus = [params[i] + eps * u_top[i] for i in range(d)]
    p_minus = [params[i] - eps * u_top[i] for i in range(d)]
    _, g_0 = mlp_loss_and_grad(params, width, xs, ys)
    _, g_p = mlp_loss_and_grad(p_plus, width, xs, ys)
    _, g_m = mlp_loss_and_grad(p_minus, width, xs, ys)
    inv_eps2 = 1.0 / (eps * eps)
    return [(g_p[i] - 2.0 * g_0[i] + g_m[i]) * inv_eps2 for i in range(d)]


# ---------------------------------------------------------------------------
# P1: Cubic Self-Stabilization & Central Flow
# ---------------------------------------------------------------------------


def run_p1a_coupled_cubic() -> Dict[str, Any]:
    eta = 0.1
    thresh = 2.0 / eta
    x = 0.05
    z1, z2 = 0.0, 0.0
    steps = 600

    s_hist: List[float] = []
    x_hist: List[float] = []
    loss_hist: List[float] = []
    z1_hist: List[float] = []
    z2_hist: List[float] = []

    for _ in range(steps):
        s_val = 5.0 + 6.0 * z1
        loss = 0.5 * ((z1 - 3.34) ** 2 + 0.5 * (z2 - 1.0) ** 2) + 0.5 * s_val * x * x
        s_hist.append(s_val)
        x_hist.append(x)
        loss_hist.append(loss)
        z1_hist.append(z1)
        z2_hist.append(z2)

        x_next = (1.0 - eta * s_val) * x
        z1_next = z1 - eta * ((z1 - 3.34) + 3.0 * x * x)
        z2_next = z2 - eta * (0.5 * (z2 - 1.0))
        x, z1, z2 = x_next, z1_next, z2_next

    tail = range(200, steps)
    s_mean_tail = sum(s_hist[t] for t in tail) / len(tail)
    s_rel_err = abs(s_mean_tail - thresh) / thresh
    max_abs_x_tail = max(abs(x_hist[t]) for t in tail)
    sign_flips = sum(
        1 for t in range(201, steps) if x_hist[t] * x_hist[t - 1] < 0.0
    )
    sign_flip_frac = sign_flips / (steps - 201)

    sigma2_emp = sum(x_hist[t] ** 2 for t in tail) / len(tail)
    # Central Flow analytical prediction at S = 2/eta (z1 = 2.5):
    # g_S = (6, 0), grad_z L0(2.5, z2) = (-0.84, 0.5*(z2 - 1)),
    # sigma2_CF = -2 * (-0.84 * 6) / 36 = 0.28
    sigma2_cf_exact = 0.28
    sigma2_cf_traj = sum(
        -2.0 * (6.0 * (z1_hist[t] - 3.34)) / 36.0 for t in tail
    ) / len(tail)
    sigma2_rel_err = abs(sigma2_emp - sigma2_cf_exact) / sigma2_cf_exact
    crossed = any(s > thresh for s in s_hist)
    z2_err = abs(z2_hist[-1] - 1.0)

    passed = (
        s_hist[0] < 0.5 * thresh
        and crossed
        and s_rel_err <= 0.02
        and max_abs_x_tail <= 2.0
        and sign_flip_frac > 0.90
        and z2_err < 1e-3
        and sigma2_rel_err <= 0.05
    )
    require(passed, f"P1a failed pre-registered bounds: s_rel={s_rel_err}, sig_rel={sigma2_rel_err}")

    return {
        "eta": eta,
        "threshold_2_over_eta": thresh,
        "steps": steps,
        "S_initial": s_hist[0],
        "S_max": max(s_hist),
        "S_mean_tail": s_mean_tail,
        "S_rel_error_tail": s_rel_err,
        "max_abs_x_tail": max_abs_x_tail,
        "sign_flip_fraction_tail": sign_flip_frac,
        "z2_final": z2_hist[-1],
        "z2_target_error": z2_err,
        "sigma2_empirical_tail": sigma2_emp,
        "sigma2_central_flow_exact": sigma2_cf_exact,
        "sigma2_central_flow_traj": sigma2_cf_traj,
        "sigma2_rel_error": sigma2_rel_err,
        "loss_cross_start": loss_hist[40],
        "loss_final": loss_hist[-1],
        "passed": passed,
    }


def run_p1b_biased_mlp_seed(seed: int) -> Dict[str, Any]:
    width = 6
    eta = 1.25
    thresh = 2.0 / eta
    steps = 500
    xs, ys = make_mlp_dataset(n_samples=12, seed=seed + 1000, multi_freq=False)
    params = init_biased_tanh_mlp(width=width, seed=seed, scale=0.08)
    d = len(params)
    rng = random.Random(seed + 99)

    traj: List[List[float]] = []
    loss_hist: List[float] = []
    s1_hist: List[float] = []
    s2_hist: List[float] = []
    warm: List[List[float]] | None = None

    for t in range(steps):
        loss, grad, hess = mlp_loss_grad_hessian(params, width, xs, ys)
        if t == 0 or t % 50 == 0 or t == steps - 1:
            evals, evecs = jacobi_symmetric_eigen(hess)
            evals_top, warm = evals[:2], evecs[:5]
        else:
            evals_top, warm = top_k_eigen_subspace(hess, 2, warm, rng, iters=12, residual_tol=1e-4)
        traj.append(list(params))
        loss_hist.append(loss)
        s1_hist.append(evals_top[0])
        s2_hist.append(evals_top[1])
        params = [params[i] - eta * grad[i] for i in range(d)]

    cross_idx = next((t for t, s in enumerate(s1_hist) if s >= 0.98 * thresh), -1)
    require(cross_idx >= 0, f"P1b seed {seed}: sharpness never reached 0.98*(2/eta)")

    # Central Flow evaluation on post-crossing window [cross_idx + 10, steps - 1)
    start_w = max(cross_idx + 10, 1)
    end_w = steps - 1
    sigma2_emp_vals: List[float] = []
    sigma2_cf_vals: List[float] = []
    prev_u: List[float] | None = None
    warm_cf: List[List[float]] | None = None

    for t in range(start_w, end_w):
        theta_bar = [
            0.25 * (traj[t - 1][i] + 2.0 * traj[t][i] + traj[t + 1][i])
            for i in range(d)
        ]
        d_osc = [
            0.25 * (-traj[t - 1][i] + 2.0 * traj[t][i] - traj[t + 1][i])
            for i in range(d)
        ]
        _, grad_bar, hess_bar = mlp_loss_grad_hessian(theta_bar, width, xs, ys)
        _, evecs_bar = top_k_eigen_subspace(hess_bar, 1, warm_cf, rng, iters=10)
        warm_cf = evecs_bar
        u = evecs_bar[0]
        if prev_u is not None and dot(u, prev_u) < 0.0:
            u = [-val for val in u]
        prev_u = u

        x_proj = dot(u, d_osc)
        sig2_emp = x_proj * x_proj

        g_s = sharpness_grad_hellmann_feynman(theta_bar, u, width, xs, ys)
        gs_norm2 = norm2(g_s)
        prog_sharp = dot(g_s, grad_bar)
        if gs_norm2 > 1e-12 and prog_sharp < 0.0:
            sig2_cf = (-2.0 * prog_sharp) / gs_norm2
            sigma2_emp_vals.append(sig2_emp)
            sigma2_cf_vals.append(sig2_cf)

    s1_post = s1_hist[start_w:end_w]
    s2_post = s2_hist[start_w:end_w]
    s1_mean_post = sum(s1_post) / len(s1_post)
    s2_mean_post = sum(s2_post) / len(s2_post)
    s1_rel_err = abs(s1_mean_post - thresh) / thresh

    sig_emp_mean = sum(sigma2_emp_vals) / max(1, len(sigma2_emp_vals))
    sig_cf_mean = sum(sigma2_cf_vals) / max(1, len(sigma2_cf_vals))
    cf_rel_diff = abs(sig_emp_mean - sig_cf_mean) / max(sig_cf_mean, 1e-12)

    passed = (
        s1_hist[0] < 0.7 * thresh
        and cross_idx >= 0
        and s1_rel_err <= 0.12
        and loss_hist[-1] < loss_hist[cross_idx]
        and s2_mean_post < 0.95 * thresh
        and len(sigma2_cf_vals) >= 20
        and cf_rel_diff <= 0.40
    )

    return {
        "seed": seed,
        "width": width,
        "dim": d,
        "eta": eta,
        "threshold_2_over_eta": thresh,
        "S_initial": s1_hist[0],
        "S_max": max(s1_hist),
        "cross_step": cross_idx,
        "S1_mean_post": s1_mean_post,
        "S1_rel_error_post": s1_rel_err,
        "S2_mean_post": s2_mean_post,
        "loss_initial": loss_hist[0],
        "loss_at_cross": loss_hist[cross_idx],
        "loss_final": loss_hist[-1],
        "active_cf_steps": len(sigma2_cf_vals),
        "sigma2_emp_mean": sig_emp_mean,
        "sigma2_cf_mean": sig_cf_mean,
        "sigma2_rel_diff": cf_rel_diff,
        "passed": passed,
    }


def run_p1_experiment() -> Dict[str, Any]:
    p1a = run_p1a_coupled_cubic()
    seeds = [2026120801, 2026120802, 2026120803]
    p1b_runs = [run_p1b_biased_mlp_seed(s) for s in seeds]
    p1b_pass_count = sum(1 for r in p1b_runs if r["passed"])
    passed = p1a["passed"] and p1b_pass_count >= 2
    require(passed, f"P1 failed: p1a={p1a['passed']}, p1b_pass_count={p1b_pass_count}")
    return {
        "p1a_coupled_cubic": p1a,
        "p1b_biased_mlp": {
            "runs": p1b_runs,
            "passed_seeds": p1b_pass_count,
            "total_seeds": len(seeds),
            "passed": p1b_pass_count >= 2,
        },
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# P2: Softening L_soft Exact Bifurcation
# ---------------------------------------------------------------------------


def soft_loss(a: float, c: float, x: float) -> float:
    return 0.5 * a * math.log(1.0 + (x - c) ** 2)


def soft_grad(a: float, c: float, x: float) -> float:
    dx = x - c
    return a * dx / (1.0 + dx * dx)


def soft_deriv_phi(a: float, c: float, eta: float, x: float) -> float:
    dx = x - c
    hess = a * (1.0 - dx * dx) / ((1.0 + dx * dx) ** 2)
    return 1.0 - eta * hess


def run_p2_experiment() -> Dict[str, Any]:
    c = 1.5
    eta = 1.0
    x0 = c + 0.35

    period2_cases: List[Dict[str, Any]] = []
    for a in (2.4, 3.0, 3.6):
        x = x0
        steps = 400
        traj: List[float] = []
        losses: List[float] = []
        for _ in range(steps):
            traj.append(x)
            losses.append(soft_loss(a, c, x))
            x = x - eta * soft_grad(a, c, x)

        r_exact = math.sqrt(0.5 * eta * a - 1.0)
        l_exact = 0.5 * a * math.log(0.5 * eta * a)
        mult_exact = (3.0 - 8.0 / (eta * a)) ** 2

        tail_r_err = max(abs(abs(traj[t] - c) - r_exact) for t in range(350, steps))
        tail_l_err = max(abs(losses[t] - l_exact) for t in range(350, steps))
        tail_sign_flips = sum(
            1
            for t in range(351, steps)
            if (traj[t] - c) * (traj[t - 1] - c) < 0.0
        )
        ok = (
            mult_exact < 1.0
            and tail_r_err <= 1e-8
            and tail_l_err <= 1e-8
            and tail_sign_flips == steps - 351
        )
        require(ok, f"P2a failed at a={a}: r_err={tail_r_err}, l_err={tail_l_err}")
        period2_cases.append(
            {
                "a": a,
                "c": c,
                "eta": eta,
                "r_exact": r_exact,
                "loss_exact": l_exact,
                "period2_multiplier_exact": mult_exact,
                "max_tail_radius_error": tail_r_err,
                "max_tail_loss_error": tail_l_err,
                "tail_sign_flips": tail_sign_flips,
                "passed": ok,
            }
        )

    destab_cases: List[Dict[str, Any]] = []
    for a in (4.3, 5.2, 5.5):
        x = x0
        steps = 800
        traj: List[float] = []
        log_derivs: List[float] = []
        for _ in range(steps):
            traj.append(x)
            dphi = abs(soft_deriv_phi(a, c, eta, x))
            log_derivs.append(math.log(max(dphi, 1e-15)))
            x = x - eta * soft_grad(a, c, x)

        r_p2 = math.sqrt(0.5 * eta * a - 1.0)
        mult_exact = (3.0 - 8.0 / (eta * a)) ** 2
        tail_vals = traj[600:steps]
        clusters = len({round(val, 5) for val in tail_vals})
        max_dev_from_p2 = max(abs(abs(val - c) - r_p2) for val in tail_vals)
        max_abs_dx = max(abs(val - c) for val in tail_vals)
        lyap_est = sum(log_derivs[600:steps]) / (steps - 600)

        regime_ok = clusters >= 4 if a >= 5.0 else clusters == 2
        ok = (
            mult_exact > 1.0
            and regime_ok
            and max_dev_from_p2 > 0.05
            and max_abs_dx < 100.0
        )
        require(ok, f"P2b failed at a={a}: clusters={clusters}, dev={max_dev_from_p2}")
        destab_cases.append(
            {
                "a": a,
                "c": c,
                "eta": eta,
                "period2_radius_unstable": r_p2,
                "period2_multiplier_exact": mult_exact,
                "tail_distinct_clusters": clusters,
                "max_deviation_from_period2": max_dev_from_p2,
                "max_tail_abs_dx": max_abs_dx,
                "empirical_lyapunov_tail": lyap_est,
                "regime_label": "higher_period_or_chaos" if a >= 5.0 else "asymmetric_period2_pitchfork",
                "passed": ok,
            }
        )

    return {
        "period2_window": period2_cases,
        "destabilized_above_4_over_eta": destab_cases,
        "passed": all(r["passed"] for r in period2_cases + destab_cases),
    }


# ---------------------------------------------------------------------------
# P3: Wall 1 - Hardening Blowup
# ---------------------------------------------------------------------------


def run_p3_experiment() -> Dict[str, Any]:
    c = 1.5
    gamma = 0.25
    eta = 1.0
    dx0 = 0.05
    cases: List[Dict[str, Any]] = []

    for a in (2.2, 2.5, 3.0):
        x = c + dx0
        rho = eta * a - 1.0
        require(rho > 1.0, "P3 requires eta*a - 1 > 1")
        dx_list: List[float] = []
        loss_list: List[float] = []
        step_bound_ok = True

        for t in range(20):
            dx = x - c
            loss = 0.5 * a * dx * dx + 0.25 * gamma * (dx ** 4)
            dx_list.append(abs(dx))
            loss_list.append(loss)
            if abs(dx) < (rho ** t) * dx0 * (1.0 - 1e-12):
                step_bound_ok = False
            if abs(dx) > 1e12:
                break
            grad = a * dx + gamma * (dx ** 3)
            x_next = x - eta * grad
            if abs(x_next - c) < rho * abs(dx) * (1.0 - 1e-12):
                step_bound_ok = False
            x = x_next

        ratio = loss_list[-1] / loss_list[0]
        ok = step_bound_ok and ratio > 100.0
        require(ok, f"P3 failed at a={a}: ratio={ratio}, bound_ok={step_bound_ok}")
        cases.append(
            {
                "a": a,
                "gamma": gamma,
                "eta": eta,
                "growth_lower_factor": rho,
                "steps_recorded": len(dx_list),
                "initial_abs_dx": dx_list[0],
                "final_abs_dx": dx_list[-1],
                "initial_loss": loss_list[0],
                "final_loss": loss_list[-1],
                "loss_amplification": ratio,
                "exponential_lower_bound_verified": step_bound_ok,
                "passed": ok,
            }
        )

    return {"cases": cases, "passed": all(r["passed"] for r in cases)}


# ---------------------------------------------------------------------------
# P4: Wall 2 - Biased ReLU Kink
# ---------------------------------------------------------------------------


def relu_1d_loss(b: float) -> float:
    act = b if b > 0.0 else 0.0
    return 0.5 * (act - 1.0) ** 2


def run_p4_experiment() -> Dict[str, Any]:
    # P4a: Exact 1D kink at b = 0
    fd_probes: List[Dict[str, Any]] = []
    l0 = relu_1d_loss(0.0)
    for h in (1e-2, 1e-3, 1e-4, 1e-5):
        lp = relu_1d_loss(h)
        lm = relu_1d_loss(-h)
        g_right = (lp - l0) / h
        g_left = (l0 - lm) / h
        curv_centered = (lp - 2.0 * l0 + lm) / (h * h)
        fd_probes.append(
            {
                "h": h,
                "grad_left": g_left,
                "grad_right": g_right,
                "grad_jump": abs(g_right - g_left),
                "centered_second_diff": curv_centered,
            }
        )

    # One-sided curvatures around b=0: left is 0, right is 1
    s_left = (relu_1d_loss(-1e-4) - 2.0 * relu_1d_loss(-2e-4) + relu_1d_loss(-3e-4)) / (1e-8)
    s_right = (relu_1d_loss(3e-4) - 2.0 * relu_1d_loss(2e-4) + relu_1d_loss(1e-4)) / (1e-8)
    curv_jump = abs(s_right - s_left)
    p4a_ok = (
        abs(curv_jump - 1.0) < 1e-3
        and fd_probes[1]["centered_second_diff"] <= -999.0
        and fd_probes[3]["centered_second_diff"] <= -99999.0
    )
    require(p4a_ok, f"P4a failed: curv_jump={curv_jump}")

    # P4b: Single biased ReLU neuron trajectory crossing wx + b = 0
    xs = [-1.0, -0.3, 0.4, 1.0]
    ys = [0.1, 0.3, 0.8, 1.2]
    w, b = 0.4, -0.1
    eta = 0.15
    steps = 80

    prev_mask: Tuple[int, ...] | None = None
    prev_sharpness: float | None = None
    kink_events: List[Dict[str, Any]] = []

    for t in range(steps):
        pre = [w * x + b for x in xs]
        mask = tuple(1 if z > 0.0 else 0 for z in pre)
        gw = 0.0
        gb = 0.0
        h_ww = 0.0
        h_wb = 0.0
        h_bb = 0.0
        n = len(xs)
        for x, y, z, m in zip(xs, ys, pre, mask):
            if m == 1:
                err = z - y
                gw += err * x
                gb += err
                h_ww += x * x
                h_wb += x
                h_bb += 1.0
        gw /= n
        gb /= n
        h_ww /= n
        h_wb /= n
        h_bb /= n
        tr = h_ww + h_bb
        det = h_ww * h_bb - h_wb * h_wb
        disc = max(0.0, tr * tr - 4.0 * det)
        sharpness = 0.5 * (tr + math.sqrt(disc))

        if prev_mask is not None and mask != prev_mask and prev_sharpness is not None:
            delta_s = abs(sharpness - prev_sharpness)
            kink_events.append(
                {
                    "step": t,
                    "prev_mask": list(prev_mask),
                    "new_mask": list(mask),
                    "prev_sharpness": prev_sharpness,
                    "new_sharpness": sharpness,
                    "sharpness_jump": delta_s,
                }
            )
        prev_mask = mask
        prev_sharpness = sharpness
        w -= eta * gw
        b -= eta * gb

    p4b_ok = len(kink_events) >= 1 and max(e["sharpness_jump"] for e in kink_events) >= 0.01
    require(p4b_ok, f"P4b failed: kink_events={kink_events}")

    return {
        "p4a_1d_kink": {
            "probes": fd_probes,
            "one_sided_curv_left": s_left,
            "one_sided_curv_right": s_right,
            "one_sided_curv_jump": curv_jump,
            "passed": p4a_ok,
        },
        "p4b_neuron_kink_crossing": {
            "kink_events": kink_events,
            "final_w": w,
            "final_b": b,
            "passed": p4b_ok,
        },
        "passed": p4a_ok and p4b_ok,
    }


# ---------------------------------------------------------------------------
# P5: Open-Frontier Probe - Multi-Eigenvalue Crossing
# ---------------------------------------------------------------------------


def run_p5_seed(seed: int) -> Dict[str, Any]:
    width = 10
    eta = 1.32
    thresh = 2.0 / eta
    steps = 450
    xs, ys = make_mlp_dataset(n_samples=16, seed=seed + 2000, multi_freq=True)
    params = init_biased_tanh_mlp(width=width, seed=seed, scale=0.30)
    d = len(params)
    rng = random.Random(seed + 199)

    traj: List[List[float]] = []
    loss_hist: List[float] = []
    lam1_hist: List[float] = []
    lam2_hist: List[float] = []
    lam3_hist: List[float] = []
    cross_counts: List[int] = []
    warm: List[List[float]] | None = None
    diverged = False

    for t in range(steps):
        loss, grad, hess = mlp_loss_grad_hessian(params, width, xs, ys)
        if not math.isfinite(loss) or loss > 1e8 or not all(math.isfinite(g) for g in grad):
            diverged = True
            break
        if t == 0 or t % 50 == 0 or t == steps - 1:
            evals, evecs = jacobi_symmetric_eigen(hess)
            evals_top, warm = evals[:3], evecs[:6]
        else:
            evals_top, warm = top_k_eigen_subspace(hess, 3, warm, rng, iters=12, residual_tol=1e-4)

        traj.append(list(params))
        loss_hist.append(loss)
        lam1_hist.append(evals_top[0])
        lam2_hist.append(evals_top[1])
        lam3_hist.append(evals_top[2])
        cnt = sum(1 for val in evals_top if val > thresh)
        cross_counts.append(cnt)
        params = [params[i] - eta * grad[i] for i in range(d)]

    recorded_steps = len(traj)
    max_simul_cross = max(cross_counts)
    steps_ge_2 = sum(1 for c in cross_counts if c >= 2)

    # Honest probe of single-mode Central Flow residual during multi-eigenvalue regime
    first_ge2 = next((t for t, c in enumerate(cross_counts) if c >= 2), 100)
    start_w = max(first_ge2, 1)
    end_w = recorded_steps - 1
    sig_emp_vals: List[float] = []
    sig_cf_vals: List[float] = []
    prev_u: List[float] | None = None
    warm_cf: List[List[float]] | None = None

    for t in range(start_w, end_w):
        theta_bar = [
            0.25 * (traj[t - 1][i] + 2.0 * traj[t][i] + traj[t + 1][i])
            for i in range(d)
        ]
        d_osc = [
            0.25 * (-traj[t - 1][i] + 2.0 * traj[t][i] - traj[t + 1][i])
            for i in range(d)
        ]
        _, grad_bar, hess_bar = mlp_loss_grad_hessian(theta_bar, width, xs, ys)
        _, evecs_bar = top_k_eigen_subspace(hess_bar, 1, warm_cf, rng, iters=12, residual_tol=1e-4)
        warm_cf = evecs_bar
        u = evecs_bar[0]
        if prev_u is not None and dot(u, prev_u) < 0.0:
            u = [-val for val in u]
        prev_u = u

        x_proj = dot(u, d_osc)
        sig_emp = x_proj * x_proj
        g_s = sharpness_grad_hellmann_feynman(theta_bar, u, width, xs, ys)
        gs_n2 = norm2(g_s)
        prog = dot(g_s, grad_bar)
        if gs_n2 > 1e-12 and prog < 0.0:
            sig_cf_vals.append((-2.0 * prog) / gs_n2)
            sig_emp_vals.append(sig_emp)

    sig_emp_mean = sum(sig_emp_vals) / len(sig_emp_vals) if sig_emp_vals else 0.0
    sig_cf_mean = sum(sig_cf_vals) / len(sig_cf_vals) if sig_cf_vals else 0.0
    cf_rel_diff = (
        abs(sig_emp_mean - sig_cf_mean) / max(sig_cf_mean, 1e-12)
        if sig_cf_vals
        else None
    )
    tail_slice = slice(max(0, recorded_steps - 150), recorded_steps)
    lam1_tail = lam1_hist[tail_slice]
    lam2_tail = lam2_hist[tail_slice]

    return {
        "seed": seed,
        "width": width,
        "dim": d,
        "eta": eta,
        "threshold_2_over_eta": thresh,
        "steps_recorded": recorded_steps,
        "diverged": diverged,
        "lam1_initial": lam1_hist[0],
        "lam2_initial": lam2_hist[0],
        "lam1_max": max(lam1_hist),
        "lam2_max": max(lam2_hist),
        "lam3_max": max(lam3_hist),
        "lam1_mean_tail": sum(lam1_tail) / len(lam1_tail),
        "lam2_mean_tail": sum(lam2_tail) / len(lam2_tail),
        "max_simultaneous_eigenvalues_above_threshold": max_simul_cross,
        "steps_with_ge_2_above_threshold": steps_ge_2,
        "loss_initial": loss_hist[0],
        "loss_final": loss_hist[-1],
        "single_mode_cf_steps": len(sig_cf_vals),
        "single_mode_sigma2_emp_mean": sig_emp_mean,
        "single_mode_sigma2_cf_mean": sig_cf_mean,
        "single_mode_cf_rel_diff": cf_rel_diff,
        "frontier_reached_ge_2": max_simul_cross >= 2,
    }


def run_p5_experiment() -> Dict[str, Any]:
    seeds = [2026120811, 2026120812, 2026120813]
    runs = [run_p5_seed(s) for s in seeds]
    reached = sum(1 for r in runs if r["frontier_reached_ge_2"])
    probe_setup_passed = reached >= 2
    require(probe_setup_passed, f"P5 probe setup failed: only {reached}/3 seeds reached >=2 crossings")
    return {
        "runs": runs,
        "seeds_reaching_ge_2_crossings": reached,
        "total_seeds": len(seeds),
        "theory_status": "mixed_or_open",
        "probe_setup_passed": probe_setup_passed,
        "passed": probe_setup_passed,
    }


# ---------------------------------------------------------------------------
# P6: Wall 4 - Uncoupled OOD FiberSplit
# ---------------------------------------------------------------------------


def linear_train_stats(
    theta: List[float], train_data: List[Tuple[float, float, float]]
) -> Tuple[float, List[float], List[List[float]]]:
    n = len(train_data)
    loss = 0.0
    grad = [0.0, 0.0, 0.0]
    hess = [[0.0, 0.0, 0.0] for _ in range(3)]
    t1, t2, b = theta
    for x1, x2, y in train_data:
        err = (t1 * x1 + t2 * x2 + b) - y
        loss += 0.5 * err * err
        feat = (x1, x2, 1.0)
        for i in range(3):
            grad[i] += err * feat[i]
            for j in range(3):
                hess[i][j] += feat[i] * feat[j]
    inv_n = 1.0 / n
    return (
        loss * inv_n,
        [g * inv_n for g in grad],
        [[h * inv_n for h in row] for row in hess],
    )


def eval_linear_ood(
    theta: List[float], data: List[Tuple[float, float, float]], tol: float = 0.1
) -> Tuple[float, float]:
    t1, t2, b = theta
    mse = 0.0
    correct = 0
    for x1, x2, y in data:
        pred = t1 * x1 + t2 * x2 + b
        err = pred - y
        mse += 0.5 * err * err
        if abs(err) <= tol:
            correct += 1
    n = len(data)
    return correct / n, mse / n


def run_p6_experiment() -> Dict[str, Any]:
    x1_vals = [-1.0, -0.75, -0.5, -0.25, 0.25, 0.5, 0.75, 1.0]
    train_data = [(x1, 0.0, x1) for x1 in x1_vals]
    ood_data = [(x1, 1.0, x1) for x1 in x1_vals]

    eta = 0.5
    thresh = 2.0 / eta
    steps = 150

    def train(init_theta: List[float]) -> List[float]:
        th = list(init_theta)
        for _ in range(steps):
            _, grad, _ = linear_train_stats(th, train_data)
            th = [th[i] - eta * grad[i] for i in range(3)]
        return th

    theta_a = train([0.0, 0.0, 0.0])
    theta_b = train([0.0, 1.0, 0.0])

    loss_a, grad_a, hess_a = linear_train_stats(theta_a, train_data)
    loss_b, grad_b, hess_b = linear_train_stats(theta_b, train_data)

    evals_a, _ = jacobi_symmetric_eigen(hess_a)
    evals_b, _ = jacobi_symmetric_eigen(hess_b)
    sharp_a = evals_a[0]
    sharp_b = evals_b[0]

    hess_diff = max(
        abs(hess_a[i][j] - hess_b[i][j]) for i in range(3) for j in range(3)
    )
    loss_diff = abs(loss_a - loss_b)
    grad_a_norm = norm(grad_a)
    grad_b_norm = norm(grad_b)

    acc_a_train, _ = eval_linear_ood(theta_a, train_data)
    acc_b_train, _ = eval_linear_ood(theta_b, train_data)
    acc_a_ood, mse_a_ood = eval_linear_ood(theta_a, ood_data)
    acc_b_ood, mse_b_ood = eval_linear_ood(theta_b, ood_data)

    passed = (
        sharp_a <= thresh
        and sharp_b <= thresh
        and loss_a <= 1e-12
        and loss_b <= 1e-12
        and loss_diff <= 1e-12
        and grad_a_norm <= 1e-12
        and grad_b_norm <= 1e-12
        and hess_diff <= 1e-12
        and acc_a_train == 1.0
        and acc_b_train == 1.0
        and acc_a_ood == 1.0
        and acc_b_ood == 0.0
    )
    require(passed, f"P6 failed: ood=({acc_a_ood}, {acc_b_ood}), sharp=({sharp_a}, {sharp_b})")

    return {
        "eta": eta,
        "threshold_2_over_eta": thresh,
        "model_a": {
            "theta_final": theta_a,
            "train_loss": loss_a,
            "train_grad_norm": grad_a_norm,
            "train_sharpness": sharp_a,
            "eos_flat": sharp_a <= thresh,
            "train_accuracy": acc_a_train,
            "ood_accuracy": acc_a_ood,
            "ood_loss": mse_a_ood,
        },
        "model_b": {
            "theta_final": theta_b,
            "train_loss": loss_b,
            "train_grad_norm": grad_b_norm,
            "train_sharpness": sharp_b,
            "eos_flat": sharp_b <= thresh,
            "train_accuracy": acc_b_train,
            "ood_accuracy": acc_b_ood,
            "ood_loss": mse_b_ood,
        },
        "train_loss_diff": loss_diff,
        "train_hessian_linf_diff": hess_diff,
        "ood_accuracy_split": acc_a_ood - acc_b_ood,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Full suite & CLI
# ---------------------------------------------------------------------------


def run_all() -> Dict[str, Any]:
    p1 = run_p1_experiment()
    p2 = run_p2_experiment()
    p3 = run_p3_experiment()
    p4 = run_p4_experiment()
    p5 = run_p5_experiment()
    p6 = run_p6_experiment()

    all_passed = all(
        [
            p1["passed"],
            p2["passed"],
            p3["passed"],
            p4["passed"],
            p5["passed"],
            p6["passed"],
        ]
    )
    require(all_passed, "One or more SLB4 EoS lab experiments failed")

    return {
        "protocol_id": PREREG_VERSION,
        "P1_cubic_self_stabilization_and_central_flow": p1,
        "P2_softening_exact_bifurcation": p2,
        "P3_wall1_hardening_blowup": p3,
        "P4_wall2_biased_relu_kink": p4,
        "P5_open_frontier_multi_eigenvalue": p5,
        "P6_wall4_uncoupled_ood_fibersplit": p6,
        "all_passed": all_passed,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SLB4 Edge of Stability Lab runner")
    parser.add_argument("--write", action="store_true", help="Write RESULTS.json")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify deterministic reproduction against existing RESULTS.json",
    )
    args = parser.parse_args(argv)

    results = run_all()

    if args.write:
        RESULTS_PATH.write_text(
            json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        print(f"Wrote {RESULTS_PATH.name} (all_passed={results['all_passed']})")

    if args.check:
        require(RESULTS_PATH.exists(), f"Missing {RESULTS_PATH.name}; run with --write first")
        recorded = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        require(
            recorded == results,
            "RESULTS.json mismatch against fresh deterministic run_all()",
        )
        print(f"Verified {RESULTS_PATH.name} reproduces identically (all_passed=True)")

    if not args.write and not args.check:
        print(f"Ran SLB4 EoS Lab (all_passed={results['all_passed']})")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
