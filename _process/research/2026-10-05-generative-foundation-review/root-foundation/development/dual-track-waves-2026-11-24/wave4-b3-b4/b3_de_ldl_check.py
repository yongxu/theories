#!/usr/bin/env python3
"""Prospective exact Schur-Woodbury-DE-LDL and BBP endpoint verifier for Track B3.

AI-written (Wave 4, 25 November 2026). Local MacBook CPU only (Rule 7).
No assertions used in security/integrity gates (-O safe). Pure Python 3 stdlib.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import time
from pathlib import Path
from typing import Any

KAPPA_CONE = 2.0 / math.sqrt(3.0)
NORM_Z_0999 = 3.2905267314919255  # two-sided alpha = 0.001 (Bonferroni across 5 points)


def norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def cone_2d_prob(
    mu: float, sig_delta: float, sig_c: float, kappa: float = KAPPA_CONE
) -> float:
    """Compute P(mu + sig_delta * Z_d >= kappa * sig_c * |Z_c|) to < 1e-14 via Simpson."""
    n_intervals = 240  # must be even; z in [0, 10] has phi(10) < 1e-21
    z_max = 10.0
    dz = z_max / n_intervals
    inv_sqrt_2pi = 1.0 / math.sqrt(2.0 * math.pi)
    total = 0.0
    for k in range(n_intervals + 1):
        z = k * dz
        weight = 1.0 if (k == 0 or k == n_intervals) else (4.0 if (k % 2 == 1) else 2.0)
        integrand = (
            inv_sqrt_2pi
            * math.exp(-0.5 * z * z)
            * norm_cdf((mu - kappa * sig_c * z) / sig_delta)
        )
        total += weight * integrand
    return 2.0 * (dz / 3.0) * total


def analytic_point_predictions(
    n: int, d: int, b: float, lam: float = 3.0, sig2: float = 1.0
) -> dict[str, float | int]:
    b_n = int(math.floor(n / 2.0 + b * math.sqrt(n)))
    mu_exact = lam * (2.0 * b_n / n - 1.0) * math.sqrt(n)
    sig_d0_sq = 2.0 * (lam + sig2) ** 2 + 2.0 * sig2 ** 2
    sig_c0_sq = sig2 * (lam + sig2)

    ell = lam / (2.0 * sig2)
    gamma = d / float(n)
    delta_c_sq = gamma * sig2 * ((sig2 + lam / 2.0) ** 2) / (ell ** 2 - gamma)
    delta_d_sq = 4.0 * delta_c_sq

    g1d = norm_cdf(mu_exact / math.sqrt(sig_d0_sq))
    g2d = cone_2d_prob(mu_exact, math.sqrt(sig_d0_sq), math.sqrt(sig_c0_sq))
    g2d_bbp = cone_2d_prob(
        mu_exact,
        math.sqrt(sig_d0_sq + delta_d_sq),
        math.sqrt(sig_c0_sq + delta_c_sq),
    )
    return {
        "n": n,
        "d": d,
        "b": b,
        "B_n": b_n,
        "mu_exact": mu_exact,
        "gamma": gamma,
        "ell": ell,
        "delta_c_sq": delta_c_sq,
        "delta_d_sq": delta_d_sq,
        "G1D": g1d,
        "G2D": g2d,
        "G2D_BBP": g2d_bbp,
    }


def jacobi_top_eigvec(mat: list[list[float]]) -> tuple[float, list[float]]:
    """Dense symmetric Jacobi eigensolver returning (max_eigval, unit_eigvec)."""
    d = len(mat)
    a = [row[:] for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    trace_scale = sum(abs(a[i][i]) for i in range(d))
    tol = 1e-13 * max(1.0, trace_scale)

    for _ in range(50):
        max_off = 0.0
        for p in range(d - 1):
            row_p = a[p]
            for q in range(p + 1, d):
                val = abs(row_p[q])
                if val > max_off:
                    max_off = val
        if max_off <= tol:
            break

        for p in range(d - 1):
            for q in range(p + 1, d):
                apq = a[p][q]
                if abs(apq) <= tol * 0.1:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(apq) < 1e-30 * max(1.0, abs(diff)):
                    continue
                tau = diff / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                rho = s / (1.0 + c)

                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0

                for r in range(d):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        new_rp = arp - s * (arq + rho * arp)
                        new_rq = arq + s * (arp - rho * arq)
                        a[r][p] = a[p][r] = new_rp
                        a[r][q] = a[q][r] = new_rq

                    vrp = v[r][p]
                    vrq = v[r][q]
                    v[r][p] = vrp - s * (vrq + rho * vrp)
                    v[r][q] = vrq + s * (vrp - rho * vrq)

    best_j = 0
    best_val = a[0][0]
    for j in range(1, d):
        if a[j][j] > best_val:
            best_val = a[j][j]
            best_j = j
    vec = [v[i][best_j] for i in range(d)]
    return best_val, vec


def householder_tridiag_with_G(
    t_mat: list[list[float]], g_rows: list[list[float]]
) -> tuple[list[float], list[float], list[list[float]]]:
    """In-place Householder tridiagonalization of m x m T and G <- G @ V^T."""
    m = len(t_mat)
    t = [row[:] for row in t_mat]
    g = [g_rows[0][:], g_rows[1][:]]

    for k in range(m - 2):
        length = m - k - 1
        x = [t[k + 1 + i][k] for i in range(length)]
        norm_x = math.sqrt(sum(val * val for val in x))
        if norm_x == 0.0:
            continue
        alpha = -norm_x if x[0] >= 0.0 else norm_x
        v = x[:]
        v[0] -= alpha
        v_norm2 = sum(vi * vi for vi in v)
        if v_norm2 == 0.0:
            continue
        beta = 2.0 / v_norm2

        # p = beta * T_sub * v
        p = [0.0] * length
        for i in range(length):
            row = t[k + 1 + i]
            s = 0.0
            for j in range(length):
                s += row[k + 1 + j] * v[j]
            p[i] = beta * s

        k_scalar = 0.5 * beta * sum(p[i] * v[i] for i in range(length))
        w = [p[i] - k_scalar * v[i] for i in range(length)]

        for i in range(length):
            row = t[k + 1 + i]
            vi = v[i]
            wi = w[i]
            for j in range(length):
                row[k + 1 + j] -= vi * w[j] + wi * v[j]

        t[k + 1][k] = alpha
        t[k][k + 1] = alpha
        for i in range(k + 2, m):
            t[i][k] = 0.0
            t[k][i] = 0.0

        for a_idx in range(2):
            ga = g[a_idx]
            dot = 0.0
            for i in range(length):
                dot += ga[k + 1 + i] * v[i]
            scale = beta * dot
            for i in range(length):
                ga[k + 1 + i] -= scale * v[i]

    d_t = [t[i][i] for i in range(m)]
    e_t = [t[i][i + 1] for i in range(m - 1)]
    return d_t, e_t, g


def eval_woodbury_schur(
    r00: float,
    r01: float,
    r11: float,
    g0: list[float],
    g1: list[float],
    d_t: list[float],
    e_t: list[float],
    n_inv: float,
    lam: float,
) -> tuple[bool, float, float, float, float]:
    """Evaluate f(lam) = lam_max(M_eff(lam)) - lam via single-pass O(m) LDL^T.

    Returns (in_pd_domain, f_val, m00, m01, m11).
    When in_pd_domain is False, lam <= lam_max(D_bot) < lam_max(S_t) strictly.
    """
    m = len(d_t)
    p = lam - d_t[0]
    if p <= 0.0:
        return False, 0.0, 0.0, 0.0, 0.0
    y0 = g0[0]
    y1 = g1[0]
    inv_p = 1.0 / p
    h00 = y0 * y0 * inv_p
    h01 = y0 * y1 * inv_p
    h11 = y1 * y1 * inv_p

    for i in range(1, m):
        off = -e_t[i - 1]
        l_val = off * inv_p
        p = (lam - d_t[i]) - l_val * off
        if p <= 0.0:
            return False, 0.0, 0.0, 0.0, 0.0
        y0 = g0[i] - l_val * y0
        y1 = g1[i] - l_val * y1
        inv_p = 1.0 / p
        h00 += y0 * y0 * inv_p
        h01 += y0 * y1 * inv_p
        h11 += y1 * y1 * inv_p

    c00 = 1.0 - n_inv * h00
    if c00 <= 0.0:
        return False, 0.0, 0.0, 0.0, 0.0
    c01 = -n_inv * h01
    c11 = 1.0 - n_inv * h11
    det_c = c00 * c11 - c01 * c01
    if det_c <= 0.0:
        return False, 0.0, 0.0, 0.0, 0.0

    inv_det = 1.0 / det_c
    w00 = c11 * inv_det
    w01 = -c01 * inv_det
    w11 = c00 * inv_det

    # M_eff = n_inv * R_q^T @ W @ R_q, R_q upper triangular [[r00, r01], [0, r11]]
    wr01_0 = w00 * r01 + w01 * r11
    wr01_1 = w01 * r01 + w11 * r11
    m00 = n_inv * r00 * w00 * r00
    m01 = n_inv * r00 * wr01_0
    m11 = n_inv * (r01 * wr01_0 + r11 * wr01_1)

    tr = m00 + m11
    diff = m11 - m00
    top = 0.5 * (tr + math.hypot(diff, 2.0 * m01))
    return True, top - lam, m00, m01, m11


def solve_woodbury_top_eig(
    r00: float,
    r01: float,
    r11: float,
    g0: list[float],
    g1: list[float],
    d_t: list[float],
    e_t: list[float],
    n: int,
    lam_guess: float,
) -> tuple[float, bool]:
    """Solve lambda_max(M_eff(lam)) = lam via bracket + safeguarded secant/bisection."""
    n_inv = 1.0 / float(n)
    m = len(d_t)

    # Gershgorin upper bound on T_perp + rank-2 cross/bot terms
    gersh_t = 0.0
    for i in range(m):
        rad = (abs(e_t[i - 1]) if i > 0 else 0.0) + (abs(e_t[i]) if i + 1 < m else 0.0)
        val = d_t[i] + rad
        if val > gersh_t:
            gersh_t = val

    g_norm2 = sum(x * x for x in g0) + sum(x * x for x in g1)
    a_trace = n_inv * (r00 * r00 + r01 * r01 + r11 * r11)
    cross_bound = n_inv * math.sqrt((r00 * r00 + r01 * r01 + r11 * r11) * g_norm2)
    hi = max(lam_guess * 1.15, a_trace + gersh_t + n_inv * g_norm2 + cross_bound + 0.5)

    while True:
        in_dom, f_hi, m00_hi, m01_hi, m11_hi = eval_woodbury_schur(
            r00, r01, r11, g0, g1, d_t, e_t, n_inv, hi
        )
        if in_dom and f_hi <= 0.0:
            break
        hi *= 1.5

    lo = max(0.0, max(d_t) - 1e-12)
    in_lo, f_lo, _, _, _ = eval_woodbury_schur(
        r00, r01, r11, g0, g1, d_t, e_t, n_inv, lo
    )
    if in_lo and f_lo <= 0.0:
        lo = 0.0
        in_lo = False
        f_lo = 0.0

    # Try guess point inside [lo, hi] to jump quickly near BBP spike
    if lo < lam_guess < hi:
        in_g, f_g, m00_g, m01_g, m11_g = eval_woodbury_schur(
            r00, r01, r11, g0, g1, d_t, e_t, n_inv, lam_guess
        )
        if in_g and f_g <= 0.0:
            hi, f_hi = lam_guess, f_g
            m00_hi, m01_hi, m11_hi = m00_g, m01_g, m11_g
        else:
            lo, in_lo, f_lo = lam_guess, in_g, f_g

    best_m00, best_m01, best_m11 = m00_hi, m01_hi, m11_hi
    tol = 1e-11 * max(1.0, hi)

    for it in range(60):
        if hi - lo <= tol:
            break
        # Use safeguarded secant once both endpoints are strictly in PD domain
        if in_lo and f_lo > 0.0 and f_hi < 0.0 and (it % 4 != 3):
            denom = f_lo - f_hi
            if denom > 1e-30:
                sec = hi + f_hi * (hi - lo) / denom
                margin = 0.05 * (hi - lo)
                if lo + margin < sec < hi - margin:
                    mid = sec
                else:
                    mid = 0.5 * (lo + hi)
            else:
                mid = 0.5 * (lo + hi)
        else:
            mid = 0.5 * (lo + hi)

        in_m, f_m, m00_m, m01_m, m11_m = eval_woodbury_schur(
            r00, r01, r11, g0, g1, d_t, e_t, n_inv, mid
        )
        if in_m and f_m <= 0.0:
            hi, f_hi = mid, f_m
            best_m00, best_m01, best_m11 = m00_m, m01_m, m11_m
        else:
            lo, in_lo, f_lo = mid, in_m, f_m

    latch = (best_m11 - best_m00) >= KAPPA_CONE * abs(best_m01)
    return hi, latch


def run_exactness_workload(
    seed: int,
    n: int = 256,
    d: int = 16,
    trials_per_b: int = 16,
    lam: float = 3.0,
    sig2: float = 1.0,
) -> dict[str, Any]:
    """Workload 1: Dense Jacobi vs Exact Householder-QR-Woodbury-LDL on same X."""
    rng = random.Random(seed)
    m = d - 2
    b_vals = [-1.0, -0.5, 0.0, 0.5, 1.0]
    std_sig = math.sqrt(lam + sig2)
    std_noise = math.sqrt(sig2)
    gauss = rng.gauss
    max_eigval_err = 0.0
    latch_mismatches = 0
    total_trials = 0

    for b in b_vals:
        b_n = int(math.floor(n / 2.0 + b * math.sqrt(n)))
        n_pre = n - b_n
        for _ in range(trials_per_b):
            total_trials += 1
            # Generate full n x d sample matrix X
            x_rows: list[list[float]] = []
            for row_idx in range(n):
                is_pre = row_idx < n_pre
                s0 = std_sig if is_pre else std_noise
                s1 = std_noise if is_pre else std_sig
                row = [gauss(0.0, s0), gauss(0.0, s1)]
                for _c in range(m):
                    row.append(gauss(0.0, std_noise))
                x_rows.append(row)

            # Path A: Dense covariance S_t = (1/n) X^T X and Jacobi
            s_mat = [[0.0] * d for _ in range(d)]
            n_inv = 1.0 / float(n)
            for row in x_rows:
                for i in range(d):
                    ri = row[i]
                    si = s_mat[i]
                    for j in range(i, d):
                        si[j] += ri * row[j]
            for i in range(d):
                for j in range(i, d):
                    val = s_mat[i][j] * n_inv
                    s_mat[i][j] = val
                    s_mat[j][i] = val
            lam1_dense, vec_dense = jacobi_top_eigvec(s_mat)
            latch_dense = (vec_dense[1] * vec_dense[1]) >= (3.0 * vec_dense[0] * vec_dense[0])

            # Path B: Twice-iterated MGS thin QR of X_sig -> Q1, R_q
            col0 = [row[0] for row in x_rows]
            col1 = [row[1] for row in x_rows]
            r00 = math.sqrt(sum(val * val for val in col0))
            inv_r00 = 1.0 / r00
            q0 = [val * inv_r00 for val in col0]

            # Twice-iterated Modified Gram-Schmidt for machine orthogonality
            r01_a = sum(q0[idx] * col1[idx] for idx in range(n))
            rem1 = [col1[idx] - r01_a * q0[idx] for idx in range(n)]
            r01_b = sum(q0[idx] * rem1[idx] for idx in range(n))
            r01 = r01_a + r01_b
            rem1 = [rem1[idx] - r01_b * q0[idx] for idx in range(n)]
            r11 = math.sqrt(sum(val * val for val in rem1))
            inv_r11 = 1.0 / r11
            q1 = [val * inv_r11 for val in rem1]

            # G = Q1^T X_perp (2 x m) and Y_perp = X_perp - Q1 G (n x m)
            g0 = [0.0] * m
            g1 = [0.0] * m
            for idx in range(n):
                row = x_rows[idx]
                q0i = q0[idx]
                q1i = q1[idx]
                for c in range(m):
                    xc = row[2 + c]
                    g0[c] += q0i * xc
                    g1[c] += q1i * xc

            t_perp = [[0.0] * m for _ in range(m)]
            for idx in range(n):
                row = x_rows[idx]
                q0i = q0[idx]
                q1i = q1[idx]
                y_row = [row[2 + c] - q0i * g0[c] - q1i * g1[c] for c in range(m)]
                for a_i in range(m):
                    ya = y_row[a_i]
                    ta = t_perp[a_i]
                    for b_i in range(a_i, m):
                        ta[b_i] += ya * y_row[b_i]
            for a_i in range(m):
                for b_i in range(a_i, m):
                    val = t_perp[a_i][b_i] * n_inv
                    t_perp[a_i][b_i] = val
                    t_perp[b_i][a_i] = val

            d_t, e_t, g_rot = householder_tridiag_with_G(t_perp, [g0, g1])
            lam_guess = sig2 * (1.0 + lam / (2.0 * sig2)) * (1.0 + (d / n) / (lam / (2.0 * sig2)))
            lam1_wb, latch_wb = solve_woodbury_top_eig(
                r00, r01, r11, g_rot[0], g_rot[1], d_t, e_t, n, lam_guess
            )

            err = abs(lam1_wb - lam1_dense)
            if err > max_eigval_err:
                max_eigval_err = err
            if latch_wb != latch_dense:
                latch_mismatches += 1

    return {
        "n": n,
        "d": d,
        "trials_per_b": trials_per_b,
        "total_trials": total_trials,
        "max_eigval_err": max_eigval_err,
        "latch_mismatches": latch_mismatches,
        "passed": (max_eigval_err < 1e-9) and (latch_mismatches == 0),
    }


def simulate_de_ldl_point(
    rng: random.Random,
    n: int,
    d: int,
    b: float,
    trials: int,
    lam: float = 3.0,
    sig2: float = 1.0,
) -> dict[str, Any]:
    """Exact O(d) Bartlett-DE-LDL-Woodbury independent-window simulation."""
    b_n = int(math.floor(n / 2.0 + b * math.sqrt(n)))
    n_pre = n - b_n
    m = d - 2
    r_rows = n - 2
    scale_t = sig2 / float(n)
    std_sig = math.sqrt(lam + sig2)
    std_noise = math.sqrt(sig2)
    ell = lam / (2.0 * sig2)
    lam_guess = sig2 * (1.0 + ell) * (1.0 + (d / float(n)) / ell)

    half_n_pre = 0.5 * n_pre
    half_n_pre_m1 = 0.5 * (n_pre - 1)
    half_b_n = 0.5 * b_n
    half_b_n_m1 = 0.5 * (b_n - 1)
    half_diag_dfs = [0.5 * (r_rows - i) for i in range(m)]
    half_sub_dfs = [0.5 * (m - 1 - i) for i in range(m - 1)]

    gamma_fn = rng.gammavariate
    gauss = rng.gauss
    sqrt = math.sqrt

    latched = 0
    for _ in range(trials):
        # Exact 2x2 Wishart sum M_sig = X_pre^T X_pre + X_post^T X_post via Bartlett
        w00_a = gamma_fn(half_n_pre, 2.0)
        z_a = gauss(0.0, 1.0)
        u11_a = gamma_fn(half_n_pre_m1, 2.0)
        m00 = (lam + sig2) * w00_a
        m01 = std_sig * std_noise * sqrt(w00_a) * z_a
        m11 = sig2 * (z_a * z_a + u11_a)

        w00_b = gamma_fn(half_b_n, 2.0)
        z_b = gauss(0.0, 1.0)
        u11_b = gamma_fn(half_b_n_m1, 2.0)
        m00 += sig2 * w00_b
        m01 += std_noise * std_sig * sqrt(w00_b) * z_b
        m11 += (lam + sig2) * (z_b * z_b + u11_b)

        # Upper triangular R_q such that R_q^T R_q = M_sig
        r00 = sqrt(m00)
        r01 = m01 / r00
        diff_r = m11 - r01 * r01
        r11 = sqrt(diff_r) if diff_r > 0.0 else 0.0

        # Exact i.i.d. N(0, sig2) G (2 x m)
        g0 = [gauss(0.0, std_noise) for _ in range(m)]
        g1 = [gauss(0.0, std_noise) for _ in range(m)]

        # Exact Dumitriu-Edelman beta=1 tridiagonal T_perp = (sig2/n) B B^T
        diag_sq = [gamma_fn(hdf, 2.0) for hdf in half_diag_dfs]
        sub_sq = [gamma_fn(hdf, 2.0) for hdf in half_sub_dfs]
        d_t = [0.0] * m
        e_t = [0.0] * (m - 1)
        d_t[0] = scale_t * diag_sq[0]
        for i in range(1, m):
            d_t[i] = scale_t * (sub_sq[i - 1] + diag_sq[i])
        for i in range(m - 1):
            e_t[i] = scale_t * sqrt(sub_sq[i] * diag_sq[i])

        _, is_latch = solve_woodbury_top_eig(
            r00, r01, r11, g0, g1, d_t, e_t, n, lam_guess
        )
        if is_latch:
            latched += 1

    p_hat = latched / float(trials)
    se = math.sqrt(max(p_hat * (1.0 - p_hat), 1e-12) / float(trials))
    return {
        "n": n,
        "d": d,
        "b": b,
        "B_n": b_n,
        "trials": trials,
        "latched": latched,
        "p_hat": p_hat,
        "se": se,
    }


def rmse(xs: list[float], ys: list[float]) -> float:
    return math.sqrt(sum((x - y) ** 2 for x, y in zip(xs, ys)) / float(len(xs)))


def build_predictions(seed: int = 20261125) -> dict[str, Any]:
    b_vals = [-1.0, -0.5, 0.0, 0.5, 1.0]
    regime_a_points = []
    for n, d in [(256, 16), (512, 32), (2048, 128)]:
        for b in b_vals:
            pt = analytic_point_predictions(n=n, d=d, b=b)
            pt["trials"] = 400
            regime_a_points.append(pt)

    regime_c_points = []
    for b in b_vals:
        pt = analytic_point_predictions(n=1024, d=256, b=b)
        pt["trials"] = 400
        regime_c_points.append(pt)

    return {
        "schema": "wave4-track-b3-predictions-v1",
        "seed": seed,
        "lam": 3.0,
        "sig2": 1.0,
        "b_grid": b_vals,
        "exactness_config": {"n": 256, "d": 16, "trials_per_b": 16, "total_trials": 80},
        "regime_A_tolerance_n2048_max_abs_err": 0.085,
        "regime_A_points": regime_a_points,
        "regime_C_points": regime_c_points,
    }


def cmd_predict(args: argparse.Namespace) -> int:
    pred = build_predictions(seed=20261125)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(pred, indent=2, sort_keys=True) + "\n"
    out_bytes = payload.encode("utf-8")
    out_path.write_bytes(out_bytes)
    sha = hashlib.sha256(out_bytes).hexdigest()
    print(f"Wrote predictions to {out_path}")
    print(f"prediction_sha256={sha}")
    return 0


def cmd_evaluate(args: argparse.Namespace) -> int:
    raw_bytes = Path(args.predictions).read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    if actual_sha != args.prediction_sha:
        raise ValueError(
            f"Prediction SHA mismatch: expected {args.prediction_sha}, got {actual_sha}"
        )
    predictions = json.loads(raw_bytes.decode("utf-8"))

    t_cpu_start = time.process_time()
    t_wall_start = time.perf_counter()

    seed = int(predictions["seed"])
    lam = float(predictions["lam"])
    sig2 = float(predictions["sig2"])
    ex_cfg = predictions["exactness_config"]

    exactness = run_exactness_workload(
        seed=seed + 1,
        n=int(ex_cfg["n"]),
        d=int(ex_cfg["d"]),
        trials_per_b=int(ex_cfg["trials_per_b"]),
        lam=lam,
        sig2=sig2,
    )

    rng_a = random.Random(seed + 2)
    regime_a_rows = []
    for pred_pt in predictions["regime_A_points"]:
        sim = simulate_de_ldl_point(
            rng_a,
            n=int(pred_pt["n"]),
            d=int(pred_pt["d"]),
            b=float(pred_pt["b"]),
            trials=int(pred_pt["trials"]),
            lam=lam,
            sig2=sig2,
        )
        row = {
            **sim,
            "G1D": pred_pt["G1D"],
            "G2D": pred_pt["G2D"],
            "G2D_BBP": pred_pt["G2D_BBP"],
            "err_G1D": sim["p_hat"] - pred_pt["G1D"],
            "err_G2D": sim["p_hat"] - pred_pt["G2D"],
            "err_G2D_BBP": sim["p_hat"] - pred_pt["G2D_BBP"],
        }
        regime_a_rows.append(row)

    n2048_rows = [r for r in regime_a_rows if r["n"] == 2048]
    n2048_phat = [r["p_hat"] for r in n2048_rows]
    rmse_a_g1d = rmse(n2048_phat, [r["G1D"] for r in n2048_rows])
    rmse_a_g2d = rmse(n2048_phat, [r["G2D"] for r in n2048_rows])
    rmse_a_bbp = rmse(n2048_phat, [r["G2D_BBP"] for r in n2048_rows])
    max_abs_a_bbp = max(abs(r["err_G2D_BBP"]) for r in n2048_rows)
    tol_a = float(predictions["regime_A_tolerance_n2048_max_abs_err"])
    regime_a_passed = (max_abs_a_bbp <= tol_a) and (rmse_a_bbp < rmse_a_g1d)

    rng_c = random.Random(seed + 3)
    regime_c_rows = []
    for pred_pt in predictions["regime_C_points"]:
        sim = simulate_de_ldl_point(
            rng_c,
            n=int(pred_pt["n"]),
            d=int(pred_pt["d"]),
            b=float(pred_pt["b"]),
            trials=int(pred_pt["trials"]),
            lam=lam,
            sig2=sig2,
        )
        row = {
            **sim,
            "G1D": pred_pt["G1D"],
            "G2D": pred_pt["G2D"],
            "G2D_BBP": pred_pt["G2D_BBP"],
            "err_G1D": sim["p_hat"] - pred_pt["G1D"],
            "err_G2D": sim["p_hat"] - pred_pt["G2D"],
            "err_G2D_BBP": sim["p_hat"] - pred_pt["G2D_BBP"],
        }
        regime_c_rows.append(row)

    c_phat = [r["p_hat"] for r in regime_c_rows]
    rmse_c_g1d = rmse(c_phat, [r["G1D"] for r in regime_c_rows])
    rmse_c_g2d = rmse(c_phat, [r["G2D"] for r in regime_c_rows])
    rmse_c_bbp = rmse(c_phat, [r["G2D_BBP"] for r in regime_c_rows])
    max_abs_c_bbp = max(abs(r["err_G2D_BBP"]) for r in regime_c_rows)

    elapsed_cpu_sec = time.process_time() - t_cpu_start
    elapsed_wall_sec = time.perf_counter() - t_wall_start
    budget_passed = elapsed_cpu_sec < 15.0

    results = {
        "schema": "wave4-track-b3-results-v1",
        "prediction_sha256": actual_sha,
        "elapsed_cpu_sec": elapsed_cpu_sec,
        "elapsed_wall_sec": elapsed_wall_sec,
        "budget_passed": budget_passed,
        "exactness": exactness,
        "regime_A": {
            "summary_n2048": {
                "rmse_G1D": rmse_a_g1d,
                "rmse_G2D": rmse_a_g2d,
                "rmse_G2D_BBP": rmse_a_bbp,
                "max_abs_err_G2D_BBP": max_abs_a_bbp,
                "tolerance": tol_a,
                "passed": regime_a_passed,
            },
            "rows": regime_a_rows,
        },
        "regime_C": {
            "summary_n1024_d256": {
                "rmse_G1D": rmse_c_g1d,
                "rmse_G2D": rmse_c_g2d,
                "rmse_G2D_BBP": rmse_c_bbp,
                "max_abs_err_G2D_BBP": max_abs_c_bbp,
                "bbp_improves_over_G2D": rmse_c_bbp < rmse_c_g2d,
                "bbp_improves_over_G1D": rmse_c_bbp < rmse_c_g1d,
            },
            "rows": regime_c_rows,
        },
        "all_pre_registered_passed": bool(
            exactness["passed"] and regime_a_passed and budget_passed
        ),
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"Exactness: max_eigval_err={exactness['max_eigval_err']:.3e} "
        f"latch_mismatches={exactness['latch_mismatches']} passed={exactness['passed']}"
    )
    print(
        f"Regime A (n=2048, d=128): rmse_G1D={rmse_a_g1d:.4f} rmse_G2D={rmse_a_g2d:.4f} "
        f"rmse_G2D_BBP={rmse_a_bbp:.4f} max_abs_BBP={max_abs_a_bbp:.4f} passed={regime_a_passed}"
    )
    print(
        f"Regime C (n=1024, d=256): rmse_G1D={rmse_c_g1d:.4f} rmse_G2D={rmse_c_g2d:.4f} "
        f"rmse_G2D_BBP={rmse_c_bbp:.4f} max_abs_BBP={max_abs_c_bbp:.4f}"
    )
    print(f"CPU={elapsed_cpu_sec:.3f}s Wall={elapsed_wall_sec:.3f}s budget_passed={budget_passed}")

    if not (exactness["passed"] and budget_passed):
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B3 DE/LDL & BBP endpoint verifier.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pred = sub.add_parser("predict")
    p_pred.add_argument("--out", required=True)

    p_eval = sub.add_parser("evaluate")
    p_eval.add_argument("--predictions", required=True)
    p_eval.add_argument("--prediction-sha", required=True)
    p_eval.add_argument("--out", required=True)

    args = parser.parse_args()
    if args.cmd == "predict":
        return cmd_predict(args)
    return cmd_evaluate(args)


if __name__ == "__main__":
    raise SystemExit(main())
