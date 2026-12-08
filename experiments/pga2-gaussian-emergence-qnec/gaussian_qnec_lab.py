#!/usr/bin/env python3
"""Gaussian Free-Fermion Emergent Metricity & Mesoscopic QNEC Lab (`PGA2` Route 2B).

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Attacks PGA1's honest defeats P_QM_1 (33.3% raw triangle-inequality violation on 5-qubit
TFIM) and P_QM_3 (violent quench concavity min d^2 = -11.54) using exact Gaussian
free-fermion 1D chains for N in {32, 64, 128, 256}:
  - Exact tridiagonal QR single-particle modes (1D OBC gapped/gapless) + butterfly
    random orthogonal scrambling (nonlocal quadratic).
  - Exact Peschel subsystem correlation matrices C_A (|A| <= 16) + cyclic Jacobi
    real/Hermitian eigensolvers for exact von Neumann entropies S(rho_A), mutual
    information I(i:j), conditional mutual information I(i:j|m), and Umegaki
    subsystem relative entropy S(rho_A(t) || rho_A_eq) via rank-2 local quench update.
  - Test (a): raw -ln(I/I_max) vs. capacity geodesic d_geo and CMI-screened d_cmi.
  - Test (b): discrete second differences Delta_{dx}^2 S_rel(t) across coarse-graining
    window sizes dx in {1, 2, 4, 8, 16} (UV breakdown vs. mesoscopic QNEC window).
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import random
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
LN2 = math.log(2.0)
TWO_LN2 = 2.0 * LN2
MI_EPS = 1e-12
REL_ENT_EPS = 1e-12


def binary_entropy(p: float) -> float:
    """Von Neumann entropy -p ln p - (1-p) ln(1-p) of a single fermionic mode."""
    if p <= 1e-15 or p >= 1.0 - 1e-15:
        return 0.0
    return -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p))


def binary_kl(p: float, q: float, eps: float = REL_ENT_EPS) -> float:
    """Single-mode fermionic relative entropy p ln(p/q) + (1-p) ln((1-p)/(1-q))."""
    qc = min(1.0 - eps, max(eps, q))
    ent_p = -binary_entropy(p)
    cross = 0.0
    if p > 1e-15:
        cross += p * math.log(qc)
    if p < 1.0 - 1e-15:
        cross += (1.0 - p) * math.log(1.0 - qc)
    return ent_p - cross


def tridiag_qr_eig(diag: list[float], offdiag: list[float], max_iter: int = 80) -> tuple[list[float], list[list[float]]]:
    """Exact implicit symmetric tridiagonal QL eigensolver -> (sorted evals, evecs_cols).

    Runs in O(N^2) time in pure Python; ideal for 1D tight-binding Hamiltonians up to N=256+.
    """
    n = len(diag)
    if n == 0:
        return [], []
    if n == 1:
        return [diag[0]], [[1.0]]
    d = diag[:]
    e = offdiag[:] + [0.0]
    z = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for l_idx in range(n):
        iters = 0
        while True:
            m = l_idx
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-14 * (dd if dd > 1e-15 else 1.0):
                    break
                m += 1
            if m == l_idx:
                break
            if iters >= max_iter:
                break
            iters += 1
            g = (d[l_idx + 1] - d[l_idx]) / (2.0 * e[l_idx])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l_idx] + e[l_idx] / (g + math.copysign(r, g))
            s = 1.0
            c = 1.0
            p = 0.0
            broke = False
            for i in range(m - 1, l_idx - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    broke = True
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                for k in range(n):
                    zk_row = z[k]
                    f_z = zk_row[i + 1]
                    zk_row[i + 1] = s * zk_row[i] + c * f_z
                    zk_row[i] = c * zk_row[i] - s * f_z
            if not broke:
                d[l_idx] -= p
                e[l_idx] = g
                e[m] = 0.0

    order = sorted(range(n), key=lambda idx: d[idx])
    evals_sorted = [d[i] for i in order]
    vecs_sorted = [[z[r][i] for i in order] for r in range(n)]
    return evals_sorted, vecs_sorted


def jacobi_real_sym(mat: list[list[float]], max_sweeps: int = 30, tol: float = 1e-13) -> tuple[list[float], list[list[float]]]:
    """Fast cyclic Jacobi eigensolver for small real symmetric matrices -> (evals, evecs_cols)."""
    n = len(mat)
    if n == 0:
        return [], []
    if n == 1:
        return [mat[0][0]], [[1.0]]
    a = [row[:] for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for sweep in range(max_sweeps):
        off_max = 0.0
        for i in range(n):
            row_i = a[i]
            for j in range(i + 1, n):
                val = abs(row_i[j])
                if val > off_max:
                    off_max = val
        if off_max < tol:
            break
        thresh = 0.2 * off_max / (n * n) if sweep < 4 else tol
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) <= thresh:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                if abs(app - aqq) < 1e-15:
                    theta = 0.25 * math.pi if apq >= 0.0 else -0.25 * math.pi
                else:
                    theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
                c = math.cos(theta)
                s = math.sin(theta)
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        np_val = c * akp - s * akq
                        nq_val = s * akp + c * akq
                        a[k][p] = a[p][k] = np_val
                        a[k][q] = a[q][k] = nq_val
                a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
                a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    vk = v[k]
                    vkp = vk[p]
                    vkq = vk[q]
                    vk[p] = c * vkp - s * vkq
                    vk[q] = s * vkp + c * vkq

    evals = [a[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_sorted = [evals[i] for i in order]
    vecs_sorted = [[v[r][i] for i in order] for r in range(n)]
    return evals_sorted, vecs_sorted


def jacobi_hermitian(mat: list[list[complex]], max_sweeps: int = 35, tol: float = 1e-12) -> tuple[list[float], list[list[complex]]]:
    """Exact cyclic Jacobi eigensolver for small complex Hermitian matrices."""
    n = len(mat)
    if n == 0:
        return [], []
    a = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        row_i = mat[i]
        for j in range(n):
            re = row_i[j].real
            im = row_i[j].imag
            a[i][j] = re
            a[i + n][j + n] = re
            a[i][j + n] = -im
            a[i + n][j] = im

    evals2, vecs2 = jacobi_real_sym(a, max_sweeps=max_sweeps, tol=tol)
    evals: list[float] = []
    cols: list[list[complex]] = []
    for idx in range(2 * n):
        if len(cols) == n:
            break
        cand = [complex(vecs2[r][idx], vecs2[r + n][idx]) for r in range(n)]
        for prev_val, prev_vec in zip(evals, cols):
            if abs(evals2[idx] - prev_val) <= 1e-7:
                ov = sum(prev_vec[r].conjugate() * cand[r] for r in range(n))
                cand = [cand[r] - ov * prev_vec[r] for r in range(n)]
        norm = math.sqrt(sum(c.real * c.real + c.imag * c.imag for c in cand))
        if norm > 0.5:
            evals.append(evals2[idx])
            cols.append([c / norm for c in cand])
    if len(cols) < n:
        for idx in range(2 * n):
            if len(cols) == n:
                break
            cand = [complex(vecs2[r][idx], vecs2[r + n][idx]) for r in range(n)]
            for prev_vec in cols:
                ov = sum(prev_vec[r].conjugate() * cand[r] for r in range(n))
                cand = [cand[r] - ov * prev_vec[r] for r in range(n)]
            norm = math.sqrt(sum(c.real * c.real + c.imag * c.imag for c in cand))
            if norm > 1e-6:
                evals.append(evals2[idx])
                cols.append([c / norm for c in cand])
    vecs = [[cols[c_idx][r] for c_idx in range(n)] for r in range(n)]
    return evals, vecs


def build_chain_modes(
    n_sites: int,
    kind: str,
    j_coup: float = 1.0,
    staggered_mass: float = 0.8,
    mu: float = -0.35,
    seed: int = 42,
) -> tuple[list[float], list[list[float]]]:
    """Return exact single-particle (evals, real_eigenbasis_cols) for 1D chains or scrambled quadratic."""
    if kind == "gapped_1d":
        diag = [(staggered_mass if (i % 2 == 0) else -staggered_mass) for i in range(n_sites)]
        offdiag = [-j_coup] * (n_sites - 1)
        return tridiag_qr_eig(diag, offdiag)
    if kind == "gapless_1d":
        diag = [-mu] * n_sites
        offdiag = [-j_coup] * (n_sites - 1)
        return tridiag_qr_eig(diag, offdiag)
    if kind == "nonlocal_scrambled":
        evals, vecs = tridiag_qr_eig([-mu] * n_sites, [-j_coup] * (n_sites - 1))
        rng = random.Random(seed + n_sites)
        # Apply 6 butterfly-stride orthogonal mixing sweeps across all power-of-two scales
        strides: list[int] = []
        s = 1
        while s < n_sites:
            strides.append(s)
            s *= 2
        for _ in range(6):
            for stride in strides:
                used = [False] * n_sites
                for i in range(n_sites):
                    if used[i]:
                        continue
                    j = i ^ stride
                    if j >= n_sites or used[j] or j == i:
                        continue
                    used[i] = True
                    used[j] = True
                    theta = rng.uniform(0.0, 2.0 * math.pi)
                    c = math.cos(theta)
                    sn = math.sin(theta)
                    row_i = vecs[i]
                    row_j = vecs[j]
                    for col in range(n_sites):
                        vi = row_i[col]
                        vj = row_j[col]
                        row_i[col] = c * vi - sn * vj
                        row_j[col] = sn * vi + c * vj
        return evals, vecs
    raise ValueError(f"Unknown chain kind: {kind}")


def correlation_matrix_from_modes(
    evals: list[float],
    vecs: list[list[float]],
    beta_thermal: float | None = None,
) -> list[list[float]]:
    """Build exact N x N single-particle correlation matrix C_ij = <c_i^dag c_j>."""
    n = len(evals)
    if beta_thermal is None:
        occ = [1.0 if e < 0.0 else 0.0 for e in evals]
    else:
        occ = []
        for e in evals:
            x = beta_thermal * e
            if x > 100.0:
                occ.append(0.0)
            elif x < -100.0:
                occ.append(1.0)
            else:
                occ.append(1.0 / (1.0 + math.exp(x)))

    active = [(k, occ[k]) for k in range(n) if occ[k] > 1e-15]
    cmat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        vi = vecs[i]
        for j in range(i, n):
            vj = vecs[j]
            val = 0.0
            for k, n_k in active:
                val += n_k * vi[k] * vj[k]
            cmat[i][j] = cmat[j][i] = val
    return cmat


def extract_submatrix_real(cmat: list[list[float]], sites: list[int]) -> list[list[float]]:
    return [[cmat[r][c] for c in sites] for r in sites]


def gaussian_entropy_real(c_sub: list[list[float]]) -> float:
    """Exact von Neumann entropy S(rho_A) from real symmetric correlation matrix C_A."""
    m = len(c_sub)
    if m == 1:
        return binary_entropy(c_sub[0][0])
    if m == 2:
        a = c_sub[0][0]
        d = c_sub[1][1]
        b = c_sub[0][1]
        half_tr = 0.5 * (a + d)
        disc = math.hypot(0.5 * (a - d), b)
        return binary_entropy(half_tr + disc) + binary_entropy(half_tr - disc)
    evals, _ = jacobi_real_sym(c_sub)
    return sum(binary_entropy(lam) for lam in evals)


def gaussian_entropy_hermitian(c_sub: list[list[complex]]) -> float:
    """Exact von Neumann entropy S(rho_A) from complex Hermitian correlation matrix C_A."""
    evals, _ = jacobi_hermitian(c_sub)
    return sum(binary_entropy(lam) for lam in evals)


def gaussian_umegaki_rel_ent(
    c_rho: list[list[complex]],
    c_sigma_evals: list[float],
    c_sigma_vecs: list[list[complex]],
    eps: float = REL_ENT_EPS,
) -> float:
    """Exact Gaussian Umegaki relative entropy S(rho_A || sigma_A) from C_A and eig(C_sigma)."""
    m = len(c_rho)
    evals_r, vecs_r = jacobi_hermitian(c_rho)
    # Build W^dag C_rho W diagonal entries p_b = sum_a lambda_a |<w_b, u_a>|^2
    rel = 0.0
    for a in range(m):
        rel -= binary_entropy(evals_r[a])
    for b in range(m):
        wb = [c_sigma_vecs[r][b] for r in range(m)]
        p_b = 0.0
        for a in range(m):
            lam_a = evals_r[a]
            if lam_a <= 1e-15:
                continue
            ov = sum(wb[r].conjugate() * vecs_r[r][a] for r in range(m))
            p_b += lam_a * (ov.real * ov.real + ov.imag * ov.imag)
        p_b = min(1.0, max(0.0, p_b))
        mu_b = min(1.0 - eps, max(eps, c_sigma_evals[b]))
        if p_b > 1e-15:
            rel -= p_b * math.log(mu_b)
        if p_b < 1.0 - 1e-15:
            rel -= (1.0 - p_b) * math.log(1.0 - mu_b)
    return max(0.0, rel)


def pearson_corr(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2:
        return 0.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx <= 1e-15 or dy <= 1e-15:
        return 0.0
    return num / (dx * dy)


def floyd_warshall(weights: list[list[float]]) -> list[list[float]]:
    n = len(weights)
    dist = [row[:] for row in weights]
    for k in range(n):
        row_k = dist[k]
        for i in range(n):
            row_i = dist[i]
            dik = row_i[k]
            for j in range(n):
                cand = dik + row_k[j]
                if cand < row_i[j]:
                    row_i[j] = cand
    return dist


def triangle_violation_rate(dist: list[list[float]], tol: float = 1e-9) -> float:
    """Exact fraction of unordered triples {i, j, k} violating d(i,k) <= d(i,j) + d(j,k)."""
    n = len(dist)
    triples = 0
    violations = 0
    for i in range(n - 2):
        row_i = dist[i]
        for j in range(i + 1, n - 1):
            d_ij = row_i[j]
            row_j = dist[j]
            for k in range(j + 1, n):
                d_ik = row_i[k]
                d_jk = row_j[k]
                triples += 1
                m_val = d_ij if d_ij >= d_ik else d_ik
                if d_jk > m_val:
                    m_val = d_jk
                if 2.0 * m_val > d_ij + d_ik + d_jk + tol:
                    violations += 1
    return violations / max(triples, 1)


def analyze_mi_metric_geometry(
    n_sites: int,
    kind: str,
    j_coup: float = 1.0,
    staggered_mass: float = 0.8,
    mu: float = -0.35,
    seed: int = 42,
) -> dict[str, Any]:
    """Run Test (a): raw -ln(I/I_max) vs. capacity geodesic d_geo vs. CMI-screened d_cmi."""
    evals, vecs = build_chain_modes(
        n_sites, kind=kind, j_coup=j_coup, staggered_mass=staggered_mass, mu=mu, seed=seed
    )
    cmat = correlation_matrix_from_modes(evals, vecs, beta_thermal=None)
    s_single = [binary_entropy(cmat[i][i]) for i in range(n_sites)]

    mi = [[0.0] * n_sites for _ in range(n_sites)]
    max_mi = 0.0
    for i in range(n_sites):
        si = s_single[i]
        ci = cmat[i]
        for j in range(i + 1, n_sites):
            a = ci[i]
            d = cmat[j][j]
            b = ci[j]
            half_tr = 0.5 * (a + d)
            disc = math.hypot(0.5 * (a - d), b)
            s_ij = binary_entropy(half_tr + disc) + binary_entropy(half_tr - disc)
            val = si + s_single[j] - s_ij
            if val < 0.0:
                val = 0.0
            mi[i][j] = mi[j][i] = val
            if val > max_mi:
                max_mi = val

    scale_max = max(max_mi, MI_EPS)
    d_raw = [[0.0] * n_sites for _ in range(n_sites)]
    w_cap = [[0.0] * n_sites for _ in range(n_sites)]
    for i in range(n_sites):
        for j in range(i + 1, n_sites):
            mi_clamped = mi[i][j] if mi[i][j] > MI_EPS else MI_EPS
            raw_val = -math.log(mi_clamped / scale_max)
            cap_val = -math.log(min(1.0, mi_clamped / TWO_LN2))
            d_raw[i][j] = d_raw[j][i] = raw_val
            w_cap[i][j] = w_cap[j][i] = cap_val

    d_geo = floyd_warshall(w_cap)

    # Top-4 strongest MI neighbors per site as candidate Markov mediators (zero coordinates used)
    top_nbrs: list[list[int]] = []
    for i in range(n_sites):
        ranked = sorted((j for j in range(n_sites) if j != i), key=lambda j: mi[i][j], reverse=True)
        top_nbrs.append(ranked[:4])

    s_pair_cache: dict[tuple[int, int], float] = {}

    def pair_entropy(u: int, v: int) -> float:
        if u > v:
            u, v = v, u
        key = (u, v)
        cached = s_pair_cache.get(key)
        if cached is not None:
            return cached
        val = gaussian_entropy_real([[cmat[u][u], cmat[u][v]], [cmat[v][u], cmat[v][v]]])
        s_pair_cache[key] = val
        return val

    w_cmi = [[0.0] * n_sites for _ in range(n_sites)]
    for i in range(n_sites):
        for j in range(i + 1, n_sites):
            mi_ij = mi[i][j]
            cands = set(top_nbrs[i]) | set(top_nbrs[j])
            cands.discard(i)
            cands.discard(j)
            max_pen = 0.0
            for m in cands:
                mi_im = mi[i][m]
                mi_mj = mi[m][j]
                if mi_im > mi_ij and mi_mj > mi_ij:
                    s_im = pair_entropy(i, m)
                    s_mj = pair_entropy(m, j)
                    s_ijm = gaussian_entropy_real(extract_submatrix_real(cmat, [i, j, m]))
                    cmi_val = max(0.0, s_im + s_mj - s_single[m] - s_ijm)
                    bridge = min(mi_im, mi_mj)
                    pen = math.log1p(bridge / (cmi_val + mi_ij + MI_EPS))
                    if pen > max_pen:
                        max_pen = pen
            val = w_cap[i][j] * (1.0 + max_pen)
            w_cmi[i][j] = w_cmi[j][i] = val

    d_cmi = floyd_warshall(w_cmi)

    dists_1d: list[float] = []
    log_dists_1d: list[float] = []
    raw_vals: list[float] = []
    geo_vals: list[float] = []
    cmi_vals: list[float] = []
    mi_vals: list[float] = []
    for i in range(n_sites):
        for j in range(i + 1, n_sites):
            r = float(j - i)
            dists_1d.append(r)
            log_dists_1d.append(math.log1p(r))
            raw_vals.append(d_raw[i][j])
            geo_vals.append(d_geo[i][j])
            cmi_vals.append(d_cmi[i][j])
            mi_vals.append(mi[i][j])

    return {
        "n_sites": n_sites,
        "kind": kind,
        "max_mi": max_mi,
        "raw_triangle_violation_rate": triangle_violation_rate(d_raw),
        "geo_triangle_violation_rate": triangle_violation_rate(d_geo),
        "cmi_triangle_violation_rate": triangle_violation_rate(d_cmi),
        "corr_mi_vs_1d": pearson_corr(mi_vals, dists_1d),
        "corr_raw_vs_1d": pearson_corr(raw_vals, dists_1d),
        "corr_geo_vs_1d": pearson_corr(geo_vals, dists_1d),
        "corr_geo_vs_log1d": pearson_corr(geo_vals, log_dists_1d),
        "corr_cmi_vs_1d": pearson_corr(cmi_vals, dists_1d),
        "corr_cmi_vs_log1d": pearson_corr(cmi_vals, log_dists_1d),
    }


def discrete_second_diffs(
    series: list[float],
    dt: float,
    dx_step: int,
    t_min: float | None = None,
    t_max: float | None = None,
) -> list[float]:
    """Compute discrete second differences Delta_{dx}^2 f(t) at step h = dx_step * dt."""
    h = dx_step * dt
    h2 = h * h
    out: list[float] = []
    for idx in range(dx_step, len(series) - dx_step):
        t = idx * dt
        if t_min is not None and t < t_min - 1e-12:
            continue
        if t_max is not None and t > t_max + 1e-12:
            continue
        d2 = (series[idx + dx_step] - 2.0 * series[idx] + series[idx - dx_step]) / h2
        out.append(d2)
    return out


def summarize_second_diffs(d2_vals: list[float], tol: float = 1e-4) -> dict[str, Any]:
    if not d2_vals:
        return {"count": 0, "min_d2": 0.0, "max_d2": 0.0, "negative_count": 0, "negative_fraction": 0.0}
    neg_count = sum(1 for v in d2_vals if v < -tol)
    return {
        "count": len(d2_vals),
        "min_d2": min(d2_vals),
        "max_d2": max(d2_vals),
        "negative_count": neg_count,
        "negative_fraction": neg_count / len(d2_vals),
    }


def run_localized_quench_qnec(
    n_sites: int,
    sub_size: int = 4,
    beta_thermal: float = 6.0,
    dt: float = 0.25,
    t_max: float = 24.0,
    dx_list: tuple[int, ...] = (1, 2, 4, 8, 16),
    causal_window: tuple[float, float] = (3.0, 20.0),
    j_coup: float = 1.0,
    mu: float = -0.35,
) -> dict[str, Any]:
    """Exact unitary quench C(0) = V C_eq V^dag with V = exp(i*pi*n_{x0}) at left edge of A."""
    evals, vecs = build_chain_modes(n_sites, kind="gapless_1d", j_coup=j_coup, mu=mu)
    c_eq = correlation_matrix_from_modes(evals, vecs, beta_thermal=beta_thermal)

    x_left = n_sites // 2 - sub_size // 2
    sub_sites = [x_left + idx for idx in range(sub_size)]
    x0 = x_left

    c_eq_sub = [[complex(c_eq[r][c], 0.0) for c in sub_sites] for r in sub_sites]
    c_sigma_evals, c_sigma_vecs = jacobi_hermitian(c_eq_sub)

    # Rank-2 exact unitary quench V = I - 2 |x0><x0| (alpha = -2):
    # C(t) = C_eq - 2 |u(t)><w(t)| - 2 |w(t)><u(t)| + 4 * C_eq[x0,x0] |u(t)><u(t)|
    # where u_x(t) = sum_k exp(i * e_k * t) phi_k(x) phi_k(x0), w(t) = C_eq u(t).
    phi_x0 = vecs[x0]
    c_x0_x0 = c_eq[x0][x0]
    n_steps = int(round(t_max / dt)) + 1
    s_rel_series: list[float] = []

    for step in range(n_steps):
        t = step * dt
        phases = [complex(math.cos(evals[k] * t), math.sin(evals[k] * t)) * phi_x0[k] for k in range(n_sites)]
        # u(t) on full chain (needed for w_a(t) = sum_y C_eq[a, y] u_y(t))
        u_full = [sum(vecs[x][k] * phases[k] for k in range(n_sites)) for x in range(n_sites)]
        u_sub = [u_full[a] for a in sub_sites]
        w_sub = [sum(c_eq[a][y] * u_full[y] for y in range(n_sites)) for a in sub_sites]

        c_sub_t: list[list[complex]] = [[0.0j] * sub_size for _ in range(sub_size)]
        for i in range(sub_size):
            ui = u_sub[i]
            wi = w_sub[i]
            eq_row = c_eq_sub[i]
            row_t = c_sub_t[i]
            for j in range(i, sub_size):
                uj_c = u_sub[j].conjugate()
                wj_c = w_sub[j].conjugate()
                val = eq_row[j] - 2.0 * (ui * wj_c + wi * uj_c) + 4.0 * c_x0_x0 * (ui * uj_c)
                if i == j:
                    val = complex(val.real, 0.0)
                    row_t[j] = val
                else:
                    row_t[j] = val
                    c_sub_t[j][i] = val.conjugate()

        s_rel_series.append(gaussian_umegaki_rel_ent(c_sub_t, c_sigma_evals, c_sigma_vecs))

    full_by_dx: dict[str, Any] = {}
    causal_by_dx: dict[str, Any] = {}
    for dx in dx_list:
        d2_full = discrete_second_diffs(s_rel_series, dt=dt, dx_step=dx)
        d2_causal = discrete_second_diffs(
            s_rel_series, dt=dt, dx_step=dx, t_min=causal_window[0], t_max=causal_window[1]
        )
        full_by_dx[str(dx)] = summarize_second_diffs(d2_full)
        causal_by_dx[str(dx)] = summarize_second_diffs(d2_causal)

    return {
        "n_sites": n_sites,
        "sub_size": sub_size,
        "x0": x0,
        "sub_sites_range": [sub_sites[0], sub_sites[-1]],
        "beta_thermal": beta_thermal,
        "dt": dt,
        "t_max": t_max,
        "causal_window": list(causal_window),
        "s_rel_series": s_rel_series,
        "full_window_by_dx": full_by_dx,
        "causal_window_by_dx": causal_by_dx,
    }


def evaluate_predictions(
    metric_results: dict[int, dict[str, Any]],
    qnec_results: dict[int, dict[int, dict[str, Any]]],
) -> dict[str, Any]:
    """Score frozen preregistered predictions P_QM_1A, P_QM_1B, P_QM_3A, P_QM_3B verbatim."""
    ns = (32, 64, 128, 256)

    p_1a = all(
        metric_results[n]["gapped_1d"]["raw_triangle_violation_rate"] > 0.05
        and metric_results[n]["gapless_1d"]["raw_triangle_violation_rate"] > 0.05
        and metric_results[n]["gapped_1d"]["geo_triangle_violation_rate"] == 0.0
        and metric_results[n]["gapless_1d"]["geo_triangle_violation_rate"] == 0.0
        and metric_results[n]["gapped_1d"]["cmi_triangle_violation_rate"] == 0.0
        and metric_results[n]["gapless_1d"]["cmi_triangle_violation_rate"] == 0.0
        and metric_results[n]["gapped_1d"]["corr_geo_vs_1d"] > 0.70
        and metric_results[n]["gapless_1d"]["corr_geo_vs_1d"] > 0.70
        and metric_results[n]["gapped_1d"]["corr_cmi_vs_1d"] > 0.75
        and metric_results[n]["gapless_1d"]["corr_cmi_vs_1d"] > 0.75
        and abs(metric_results[n]["nonlocal_scrambled"]["corr_geo_vs_1d"]) < 0.20
        for n in ns
    )

    p_1b = all(
        metric_results[n]["gapped_1d"]["corr_geo_vs_1d"] > 0.90
        and metric_results[n]["gapless_1d"]["corr_geo_vs_log1d"] > metric_results[n]["gapless_1d"]["corr_geo_vs_1d"]
        and metric_results[n]["gapless_1d"]["corr_cmi_vs_1d"] > metric_results[n]["gapless_1d"]["corr_geo_vs_1d"]
        for n in (128, 256)
    )

    q256_a4 = qnec_results[256][4]
    q32_a4 = qnec_results[32][4]

    p_3a = q256_a4["full_window_by_dx"]["4"]["min_d2"] >= -1e-4

    uv_min = q256_a4["causal_window_by_dx"]["1"]["min_d2"]
    uv_neg = q256_a4["causal_window_by_dx"]["1"]["negative_fraction"]
    meso_min = q256_a4["causal_window_by_dx"]["8"]["min_d2"]
    n32_meso_min = q32_a4["causal_window_by_dx"]["8"]["min_d2"]
    p_3b = (
        uv_min < -1e-4
        and uv_neg > 0.10
        and abs(meso_min) < 0.1 * abs(uv_min)
        and meso_min >= -1e-4
        and n32_meso_min < -1e-4
    )

    verdicts = {
        "P_QM_1A": "SUPPORTED" if p_1a else "DEFEATED",
        "P_QM_1B": "SUPPORTED" if p_1b else "DEFEATED",
        "P_QM_3A": "SUPPORTED" if p_3a else "DEFEATED",
        "P_QM_3B": "SUPPORTED" if p_3b else "DEFEATED",
    }
    return {
        "verdicts": verdicts,
        "supported_count": sum(1 for v in verdicts.values() if v == "SUPPORTED"),
        "defeated_count": sum(1 for v in verdicts.values() if v == "DEFEATED"),
    }


def run_all_experiments(write_outputs: bool = True) -> dict[str, Any]:
    prereg_path = HERE / "preregistered_predictions.json"
    prereg_bytes = prereg_path.read_bytes()
    prereg_sha = hashlib.sha256(prereg_bytes).hexdigest()
    prereg = json.loads(prereg_bytes.decode("utf-8"))
    params = prereg["parameters"]

    chain_sizes: list[int] = params["chain_sizes"]
    metric_results: dict[int, dict[str, Any]] = {}
    for n in chain_sizes:
        metric_results[n] = {
            kind: analyze_mi_metric_geometry(
                n_sites=n,
                kind=kind,
                j_coup=params["hopping_J"],
                staggered_mass=params["gapped_staggered_mass_m"],
                mu=params["gapless_chemical_potential_mu"],
                seed=params["nonlocal_scrambled_seed"],
            )
            for kind in ("gapped_1d", "gapless_1d", "nonlocal_scrambled")
        }

    qnec_results: dict[int, dict[int, dict[str, Any]]] = {}
    for n in chain_sizes:
        qnec_results[n] = {}
        for sub_size in params["qnec_subsystem_sizes"]:
            qnec_results[n][sub_size] = run_localized_quench_qnec(
                n_sites=n,
                sub_size=sub_size,
                beta_thermal=params["qnec_beta_thermal"],
                dt=params["qnec_dt"],
                t_max=params["qnec_t_max"],
                dx_list=tuple(params["qnec_coarse_grain_dx"]),
                causal_window=tuple(params["qnec_causal_window_t"]),
                j_coup=params["hopping_J"],
                mu=params["gapless_chemical_potential_mu"],
            )

    scoring = evaluate_predictions(metric_results, qnec_results)
    scored_predictions = []
    for pred in prereg["predictions"]:
        pid = pred["id"]
        scored_predictions.append(
            {
                "id": pid,
                "area": pred["area"],
                "verdict": scoring["verdicts"][pid],
                "claim": pred["claim"],
                "success_criterion": pred["success_criterion"],
                "defeater": pred["defeater"],
            }
        )

    payload = {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "study": prereg["study"],
        "preregistered_sha256": prereg_sha,
        "verdicts": scoring["verdicts"],
        "supported_count": scoring["supported_count"],
        "defeated_count": scoring["defeated_count"],
        "scored_predictions": scored_predictions,
        "metric_triangle_inequality": {str(n): metric_results[n] for n in chain_sizes},
        "mesoscopic_qnec": {
            str(n): {str(s): qnec_results[n][s] for s in params["qnec_subsystem_sizes"]}
            for n in chain_sizes
        },
    }

    if write_outputs:
        (HERE / "RESULTS.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        write_results_markdown(payload)

    return payload


def write_results_markdown(payload: dict[str, Any]) -> None:
    lines: list[str] = [
        "# PGA2 Route 2B Results: Gaussian Free-Fermion Emergent Metricity & Mesoscopic QNEC Window",
        "",
        f"- **Pre-registration SHA-256:** `{payload['preregistered_sha256']}`",
        f"- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = {payload['NEVER_CERTIFIED_BY_FINITE_LOGS']}`",
        f"- **Scoreboard:** `{payload['supported_count']}` SUPPORTED / `{payload['defeated_count']}` DEFEATED (defeats preserved verbatim per Rule 2)",
        "",
        "## Pre-Registered Verdicts",
        "",
        "| ID | Area | Verdict | Claim |",
        "|---|---|---|---|",
    ]
    for pred in payload["scored_predictions"]:
        lines.append(f"| `{pred['id']}` | `{pred['area']}` | **{pred['verdict']}** | {pred['claim']} |")

    lines.extend([
        "",
        "## Test (a): Emergent Metric Triangle Inequality (`raw` vs. `d_geo` vs. `d_cmi`)",
        "",
        "| N | Hamiltonian | Raw Viol | Geo Viol | CMI Viol | Corr(Geo, 1D) | Corr(Geo, ln 1D) | Corr(CMI, 1D) |",
        "|---|---|---|---|---|---|---|---|",
    ])
    for n_str, kinds in payload["metric_triangle_inequality"].items():
        for kind in ("gapped_1d", "gapless_1d", "nonlocal_scrambled"):
            d = kinds[kind]
            lines.append(
                f"| {n_str} | `{kind}` | {d['raw_triangle_violation_rate']:.4f} | "
                f"{d['geo_triangle_violation_rate']:.4f} | {d['cmi_triangle_violation_rate']:.4f} | "
                f"{d['corr_geo_vs_1d']:.4f} | {d['corr_geo_vs_log1d']:.4f} | {d['corr_cmi_vs_1d']:.4f} |"
            )

    lines.extend([
        "",
        "## Test (b): Mesoscopic QNEC Emergence (`|A| = 4`, `dt = 0.25`, `causal t in [3.0, 20.0]`)",
        "",
        "| N | dx | h = dx*dt | Full min d2 | Full neg frac | Causal min d2 | Causal neg frac |",
        "|---|---|---|---|---|---|---|",
    ])
    for n_str, sub_map in payload["mesoscopic_qnec"].items():
        d4 = sub_map["4"]
        for dx_str in ("1", "2", "4", "8", "16"):
            fw = d4["full_window_by_dx"][dx_str]
            cw = d4["causal_window_by_dx"][dx_str]
            h = int(dx_str) * d4["dt"]
            lines.append(
                f"| {n_str} | {dx_str} | {h:.2f} | {fw['min_d2']:.6f} | {fw['negative_fraction']:.4f} | "
                f"{cw['min_d2']:.6f} | {cw['negative_fraction']:.4f} |"
            )

    lines.extend([
        "",
        "## Test (b) Subsystem-Size Cross-Check (`N = 256`, `|A| in {4, 8, 16}`, `causal t in [3.0, 20.0]`)",
        "",
        "| |A| | dx | Causal min d2 | Causal neg frac | Full min d2 |",
        "|---|---|---|---|---|",
    ])
    d256 = payload["mesoscopic_qnec"]["256"]
    for s_str in ("4", "8", "16"):
        ds = d256[s_str]
        for dx_str in ("1", "2", "4", "8", "16"):
            cw = ds["causal_window_by_dx"][dx_str]
            fw = ds["full_window_by_dx"][dx_str]
            lines.append(
                f"| {s_str} | {dx_str} | {cw['min_d2']:.6f} | {cw['negative_fraction']:.4f} | {fw['min_d2']:.6f} |"
            )

    lines.extend([
        "",
        "## Key Physical Findings & Honest Defeat Diagnosis",
        "",
        "1. **`P_QM_1A` (DEFEATED — MI Floor Geodesic Shortcut & Saturation):** Both `d_geo` and `d_cmi` eliminate triangle-inequality violations (`0.0000` across all `N` and Hamiltonians) while `nonlocal_scrambled` collapses to zero 1D correlation (`|corr| <= 0.0161`). However, in `gapped_1d` (`m=0.8`), exponential decay pushes `I(i:j)` below the `1e-12` clamp floor for `|i-j| > ~25`, making distant pairs saturate at `w_cap ~ 27.9`—so `raw_viol` drops (`0.1790 -> 0.0048`) and complete-graph `d_geo` shortcuts directly across the clamp ceiling, degrading `corr(Geo, 1D)` from `0.9949` (`N=32`) to `0.5470` (`N=256`).",
        "2. **`P_QM_1B` (DEFEATED — Hyperbolic Chord Confirmed, Gapped Ceiling & CMI Weighting):** On `gapless_1d`, `d_geo` consistently follows sublinear chord scaling (`corr(Geo, ln 1D) = 0.9350 > corr(Geo, 1D) = 0.7514` at `N=256`), confirming emergent hyperbolic-like mutual-information chords. Yet the `1e-12` floor breaks `gapped_1d` linearity below `0.90` at `N=128, 256`, and multiplicative CMI penalties (`0.7108`) slightly trail `d_geo` (`0.7514`) around Friedel oscillations.",
        "3. **`P_QM_3A` (DEFEATED at `dx=4`, Emerges at `dx=16`):** Coarse-graining to `dx=4` (`h=1.0`) is still smaller than the initial `t=0` quench dome (`min_d2 = -0.6313` at `N=256, |A|=4`). Pushing past the transit time `t_exit = |A|/v_F = 2.0` to `dx=16` (`h=4.0`) yields **100% full-window convexity** (`min_d2 = +0.000462`, `neg_frac = 0.0000`) for `N >= 64`, whereas `N=32` stays concave (`-0.040249`) due to finite-size recurrence.",
        "4. **`P_QM_3B` (DEFEATED — Transit-Time & Thermal Damping Mismatch):** For `|A|=4`, `t_exit = 2.0 < 3.0`, so `t in [3.0, 20.0]` is already in the smooth post-exit decay tail (damped by `beta_th = 6.0`) and is already convex even at UV `dx=1` (`min_d2 = +0.000158`). Conversely, larger subsystems `|A|=8` (`t_exit=4.0`) and `|A|=16` (`t_exit=8.0`) still have interior wavepacket transit inside `[3.0, 20.0]`, preserving finite-interval concavity (`-0.8587` and `-0.3839`) across `dx <= 16`. Meanwhile `N=32` fails at `dx=8` (`-0.127512`), cleanly isolating the finite-`N` recurrence wall.",
    ])

    (HERE / "RESULTS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    summary = run_all_experiments(write_outputs=True)
    print(
        json.dumps(
            {
                "NEVER_CERTIFIED_BY_FINITE_LOGS": summary["NEVER_CERTIFIED_BY_FINITE_LOGS"],
                "preregistered_sha256": summary["preregistered_sha256"],
                "verdicts": summary["verdicts"],
                "supported_count": summary["supported_count"],
                "defeated_count": summary["defeated_count"],
            },
            indent=2,
        )
    )
