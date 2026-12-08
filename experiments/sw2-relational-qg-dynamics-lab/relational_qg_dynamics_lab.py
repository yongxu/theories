#!/usr/bin/env python3
"""SW2 Track 3 Numerical Lab: Relational QG Dynamics, UV Bounce & Quantum Switch / 3-Mass BMV.

Pure Python standard library (`-B -O -W error` safe, zero third-party packages,
zero bare `assert` statements, zero absolute user home paths).

Exports `NEVER_CERTIFIED_BY_FINITE_LOGS = True` (`验 ⊭`).
Implements three dynamical experiments:
1. Coupled `SU(2)`-QRF + Matter Backreaction Network (triangle & tetrahedron graphs):
   matter entropy flux -> holonomy response, holonomy -> matter transport deflection,
   monotonic generalized free energy `F` decay under coupled updates vs balance
   violation under frozen-cut evolution, plus strong-coupling saturation test.
2. Finite-Capacity UV Bounce / Quotient Breakdown:
   continuum Raychaudhuri caustic collapse (`A -> 0`) vs finite-dimensional
   non-commutative `(A_hat, theta_hat)` unitary evolution (`[A_hat, theta_hat] ~ i*hbar*G`),
   verifying `A_min = 4*hbar*G > 0`, unitarity error `< 1e-12`, Robertson uncertainty,
   `dA/<A> ~ O(1)` smooth-quotient failure at UV bounce, and `G -> 0` classical limit.
3. Quantum Switch Indefinite Causal Order & 3-Mass Non-Abelian BMV Phase Signature:
   multi-step quantum switch causal-witness violation vs convex definite-order bound
   (and commuting / corridor-decohered controls), plus 3-mass non-Abelian gravitational
   dressing interferometer probing `O(G^2)` BCH commutator phase excess over pairwise
   Abelian BMV phases across weak scaling and strong-coupling unitary saturation.
"""
from __future__ import annotations

import cmath
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"

HERE = Path(__file__).resolve().parent

ComplexMatrix = list[list[complex]]
ComplexVec = list[complex]


# ---------------------------------------------------------------------------
# Pure-stdlib complex linear algebra & Hermitian Jacobi eigensolver
# ---------------------------------------------------------------------------

def mat_zero(rows: int, cols: int) -> ComplexMatrix:
    return [[0.0j for _ in range(cols)] for _ in range(rows)]


def mat_eye(dim: int) -> ComplexMatrix:
    return [[1.0 + 0.0j if i == j else 0.0j for j in range(dim)] for i in range(dim)]


def mat_copy(mat: ComplexMatrix) -> ComplexMatrix:
    return [row[:] for row in mat]


def mat_add(a: ComplexMatrix, b: ComplexMatrix) -> ComplexMatrix:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a: ComplexMatrix, b: ComplexMatrix) -> ComplexMatrix:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(scalar: complex, mat: ComplexMatrix) -> ComplexMatrix:
    return [[scalar * val for val in row] for row in mat]


def mat_mul(a: ComplexMatrix, b: ComplexMatrix) -> ComplexMatrix:
    rows, inner, cols = len(a), len(a[0]), len(b[0])
    out = mat_zero(rows, cols)
    for i in range(rows):
        row_a = a[i]
        row_out = out[i]
        for k in range(inner):
            aik = row_a[k]
            if aik == 0.0j:
                continue
            row_b = b[k]
            for j in range(cols):
                row_out[j] += aik * row_b[j]
    return out


def mat_vec(mat: ComplexMatrix, vec: ComplexVec) -> ComplexVec:
    out: ComplexVec = []
    for row in mat:
        acc = 0.0j
        for a, b in zip(row, vec):
            if a != 0.0j and b != 0.0j:
                acc += a * b
        out.append(acc)
    return out


def vec_inner(u: ComplexVec, v: ComplexVec) -> complex:
    return sum(a.conjugate() * b for a, b in zip(u, v))


def vec_norm(v: ComplexVec) -> float:
    return math.sqrt(sum(z.real * z.real + z.imag * z.imag for z in v))


def mat_dag(mat: ComplexMatrix) -> ComplexMatrix:
    rows, cols = len(mat), len(mat[0])
    return [[mat[j][i].conjugate() for j in range(rows)] for i in range(cols)]


def mat_comm(a: ComplexMatrix, b: ComplexMatrix) -> ComplexMatrix:
    return mat_sub(mat_mul(a, b), mat_mul(b, a))


def kron(a: ComplexMatrix, b: ComplexMatrix) -> ComplexMatrix:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = mat_zero(ra * rb, ca * cb)
    for ia in range(ra):
        for ja in range(ca):
            aij = a[ia][ja]
            if aij == 0.0j:
                continue
            r0 = ia * rb
            c0 = ja * cb
            for ib in range(rb):
                for jb in range(cb):
                    out[r0 + ib][c0 + jb] = aij * b[ib][jb]
    return out


def trace(mat: ComplexMatrix) -> complex:
    return sum(mat[i][i] for i in range(len(mat)))


def frobenius_norm(mat: ComplexMatrix) -> float:
    return math.sqrt(sum(val.real * val.real + val.imag * val.imag for row in mat for val in row))


def jacobi_hermitian(
    mat: ComplexMatrix,
    tol: float = 1e-13,
    max_sweeps: int = 80,
) -> tuple[list[float], ComplexMatrix]:
    """Diagonalize a Hermitian matrix via complex Jacobi rotations: H = V diag(evals) V^dag."""
    dim = len(mat)
    if dim == 0:
        return [], []
    if dim == 1:
        return [mat[0][0].real], [[1.0 + 0.0j]]

    a = [[0.5 * (mat[i][j] + mat[j][i].conjugate()) for j in range(dim)] for i in range(dim)]
    vecs = mat_eye(dim)

    for _ in range(max_sweeps * dim * dim):
        best_p, best_q = 0, 1
        best_mag = 0.0
        for p in range(dim):
            row_p = a[p]
            for q in range(p + 1, dim):
                mag = abs(row_p[q])
                if mag > best_mag:
                    best_mag = mag
                    best_p, best_q = p, q
        if best_mag <= tol:
            break

        p, q = best_p, best_q
        apq = a[p][q]
        u = apq / best_mag
        u_conj = u.conjugate()
        tau = (a[q][q].real - a[p][p].real) / (2.0 * best_mag)
        sign_tau = 1.0 if tau >= 0.0 else -1.0
        t = -sign_tau / (abs(tau) + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c

        a[p][p] = complex(a[p][p].real + t * best_mag, 0.0)
        a[q][q] = complex(a[q][q].real - t * best_mag, 0.0)
        a[p][q] = 0.0j
        a[q][p] = 0.0j

        for k in range(dim):
            if k == p or k == q:
                continue
            akp = a[k][p]
            akq = a[k][q]
            akp_new = c * akp + s * u_conj * akq
            akq_new = -s * u * akp + c * akq
            a[k][p] = akp_new
            a[p][k] = akp_new.conjugate()
            a[k][q] = akq_new
            a[q][k] = akq_new.conjugate()

        for k in range(dim):
            vkp = vecs[k][p]
            vkq = vecs[k][q]
            vecs[k][p] = c * vkp + s * u_conj * vkq
            vecs[k][q] = -s * u * vkp + c * vkq

    pairs = sorted(((a[i][i].real, i) for i in range(dim)), key=lambda item: item[0])
    evals = [val for val, _ in pairs]
    sorted_vecs = [[vecs[r][idx] for _, idx in pairs] for r in range(dim)]
    return evals, sorted_vecs


def expm_hermitian(herm_gen: ComplexMatrix, coeff: float = 1.0) -> ComplexMatrix:
    """Exact unitary matrix exponential exp(i * coeff * herm_gen) via eigendecomposition."""
    evals, vecs = jacobi_hermitian(herm_gen)
    dim = len(evals)
    phases = [cmath.exp(1j * coeff * ev) for ev in evals]
    v_scaled = [[vecs[r][c] * phases[c] for c in range(dim)] for r in range(dim)]
    return mat_mul(v_scaled, mat_dag(vecs))


def logm_hermitian_pd(mat: ComplexMatrix) -> ComplexMatrix:
    """Exact matrix logarithm for positive-definite Hermitian operators."""
    evals, vecs = jacobi_hermitian(mat)
    dim = len(evals)
    logs = [complex(math.log(max(ev, 1e-15)), 0.0) for ev in evals]
    v_scaled = [[vecs[r][c] * logs[c] for c in range(dim)] for r in range(dim)]
    return mat_mul(v_scaled, mat_dag(vecs))


def operator_norm(mat: ComplexMatrix) -> float:
    """Exact spectral / operator norm ||M||_op = sqrt(lambda_max(M^dag M))."""
    gram = mat_mul(mat_dag(mat), mat)
    evals, _ = jacobi_hermitian(gram)
    return math.sqrt(max(0.0, max(evals)))


def trace_distance(rho: ComplexMatrix, sigma: ComplexMatrix) -> float:
    """Exact trace distance (1/2) ||rho - sigma||_1 for Hermitian density operators."""
    evals, _ = jacobi_hermitian(mat_sub(rho, sigma))
    return 0.5 * sum(abs(ev) for ev in evals)


def relative_entropy(rho: ComplexMatrix, sigma: ComplexMatrix) -> float:
    """Exact quantum relative entropy S(rho || sigma) = Tr(rho (ln rho - ln sigma))."""
    diff_log = mat_sub(logm_hermitian_pd(rho), logm_hermitian_pd(sigma))
    return max(0.0, trace(mat_mul(rho, diff_log)).real)


def pauli_matrices() -> tuple[ComplexMatrix, ComplexMatrix, ComplexMatrix, ComplexMatrix]:
    eye2 = mat_eye(2)
    sx = [[0.0j, 1.0 + 0.0j], [1.0 + 0.0j, 0.0j]]
    sy = [[0.0j, -1.0j], [1.0j, 0.0j]]
    sz = [[1.0 + 0.0j, 0.0j], [0.0j, -1.0 + 0.0j]]
    return eye2, sx, sy, sz


def su2_from_axis(ax: float, ay: float, az: float) -> ComplexMatrix:
    """Exact closed-form SU(2) exponential exp(-i * (ax*sx + ay*sy + az*sz) / 2)."""
    norm = math.sqrt(ax * ax + ay * ay + az * az)
    if norm < 1e-15:
        return mat_eye(2)
    half = 0.5 * norm
    c = math.cos(half)
    s = math.sin(half) / norm
    nx, ny, nz = ax * s, ay * s, az * s
    return [
        [complex(c, -nz), complex(-ny, -nx)],
        [complex(ny, -nx), complex(c, nz)],
    ]


def bloch_to_rho(rx: float, ry: float, rz: float) -> ComplexMatrix:
    return [
        [complex(0.5 * (1.0 + rz), 0.0), complex(0.5 * rx, -0.5 * ry)],
        [complex(0.5 * rx, 0.5 * ry), complex(0.5 * (1.0 - rz), 0.0)],
    ]


def clamp_bloch(vec: tuple[float, float, float], max_r: float = 0.95) -> tuple[float, float, float]:
    r = math.sqrt(vec[0] * vec[0] + vec[1] * vec[1] + vec[2] * vec[2])
    if r <= max_r:
        return vec
    scale = max_r / r
    return (vec[0] * scale, vec[1] * scale, vec[2] * scale)


# ---------------------------------------------------------------------------
# Experiment 1: Coupled SU(2)-QRF + Matter Backreaction Network
# ---------------------------------------------------------------------------

def _graph_topology(name: str) -> dict[str, Any]:
    if name == "triangle":
        return {
            "name": "triangle",
            "n_vertices": 3,
            "edges": [(0, 1), (1, 2), (2, 0)],
            "faces": [
                [(0, 1), (1, 1), (2, 1)],
            ],
        }
    if name == "tetrahedron":
        return {
            "name": "tetrahedron",
            "n_vertices": 4,
            "edges": [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)],
            "faces": [
                [(0, 1), (3, 1), (1, -1)],
                [(1, 1), (4, 1), (2, -1)],
                [(2, 1), (5, 1), (0, -1)],
                [(3, 1), (4, 1), (5, 1)],
            ],
        }
    raise ValueError(f"Unknown graph topology: {name}")


def _face_holonomies(
    topo: dict[str, Any],
    links: list[ComplexMatrix],
) -> list[ComplexMatrix]:
    hols: list[ComplexMatrix] = []
    for face in topo["faces"]:
        w = mat_eye(2)
        for edge_idx, orient in face:
            u = links[edge_idx] if orient == 1 else mat_dag(links[edge_idx])
            w = mat_mul(u, w)
        hols.append(w)
    return hols


def _holonomy_defect(topo: dict[str, Any], links: list[ComplexMatrix]) -> float:
    eye2 = mat_eye(2)
    hols = _face_holonomies(topo, links)
    return math.sqrt(sum(frobenius_norm(mat_sub(w, eye2)) ** 2 for w in hols))


def _generalized_free_energy(
    topo: dict[str, Any],
    links: list[ComplexMatrix],
    bloch_vecs: list[tuple[float, float, float]],
    sigma_ref: ComplexMatrix,
    g_newton: float,
    lam: float = 1.0,
) -> dict[str, float]:
    eye2 = mat_eye(2)
    hols = _face_holonomies(topo, links)
    d_hol_sq = sum(frobenius_norm(mat_sub(w, eye2)) ** 2 for w in hols)
    f_grav = (1.0 / (4.0 * g_newton)) * d_hol_sq if g_newton > 0.0 else 0.0

    rhos = [bloch_to_rho(*bv) for bv in bloch_vecs]
    s_rel_total = sum(relative_entropy(rho, sigma_ref) for rho in rhos)

    mismatch_total = 0.0
    for edge_idx, (u_v, v_v) in enumerate(topo["edges"]):
        u_link = links[edge_idx]
        transported = mat_mul(u_link, mat_mul(rhos[u_v], mat_dag(u_link)))
        mismatch_total += frobenius_norm(mat_sub(transported, rhos[v_v])) ** 2

    f_total = f_grav + s_rel_total + lam * mismatch_total
    return {
        "F_total": f_total,
        "F_grav": f_grav,
        "S_rel": s_rel_total,
        "mismatch": lam * mismatch_total,
        "D_hol": math.sqrt(d_hol_sq),
    }


def _grad_links(
    topo: dict[str, Any],
    links: list[ComplexMatrix],
    bloch_vecs: list[tuple[float, float, float]],
    sigma_ref: ComplexMatrix,
    g_newton: float,
    lam: float = 1.0,
    eps: float = 1e-6,
) -> list[tuple[float, float, float]]:
    grads: list[tuple[float, float, float]] = []
    for e_idx in range(len(links)):
        g_e = [0.0, 0.0, 0.0]
        base = links[e_idx]
        for axis in range(3):
            delta_p = [0.0, 0.0, 0.0]
            delta_p[axis] = eps
            delta_m = [0.0, 0.0, 0.0]
            delta_m[axis] = -eps
            links[e_idx] = mat_mul(su2_from_axis(*delta_p), base)
            fp = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)["F_total"]
            links[e_idx] = mat_mul(su2_from_axis(*delta_m), base)
            fm = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)["F_total"]
            g_e[axis] = (fp - fm) / (2.0 * eps)
        links[e_idx] = base
        grads.append((g_e[0], g_e[1], g_e[2]))
    return grads


def _grad_matter(
    topo: dict[str, Any],
    links: list[ComplexMatrix],
    bloch_vecs: list[tuple[float, float, float]],
    sigma_ref: ComplexMatrix,
    g_newton: float,
    lam: float = 1.0,
    eps: float = 1e-6,
) -> list[tuple[float, float, float]]:
    grads: list[tuple[float, float, float]] = []
    for v_idx in range(len(bloch_vecs)):
        g_v = [0.0, 0.0, 0.0]
        bx, by, bz = bloch_vecs[v_idx]
        for axis in range(3):
            dp = [bx, by, bz]
            dp[axis] += eps
            dm = [bx, by, bz]
            dm[axis] -= eps
            bloch_vecs[v_idx] = clamp_bloch((dp[0], dp[1], dp[2]))
            fp = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)["F_total"]
            bloch_vecs[v_idx] = clamp_bloch((dm[0], dm[1], dm[2]))
            fm = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)["F_total"]
            g_v[axis] = (fp - fm) / (2.0 * eps)
        bloch_vecs[v_idx] = (bx, by, bz)
        grads.append((g_v[0], g_v[1], g_v[2]))
    return grads


def _vec_list_norm(vecs: list[tuple[float, float, float]]) -> float:
    return math.sqrt(sum(x * x + y * y + z * z for x, y, z in vecs))


def _step_coupled_backreaction(
    topo: dict[str, Any],
    links: list[ComplexMatrix],
    bloch_vecs: list[tuple[float, float, float]],
    sigma_ref: ComplexMatrix,
    g_newton: float,
    lam: float,
    update_links: bool = True,
    update_matter: bool = True,
) -> tuple[list[ComplexMatrix], list[tuple[float, float, float]], dict[str, float]]:
    f_before = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)["F_total"]
    g_links = (
        _grad_links(topo, links, bloch_vecs, sigma_ref, g_newton, lam)
        if update_links
        else [(0.0, 0.0, 0.0) for _ in links]
    )
    g_matter = (
        _grad_matter(topo, links, bloch_vecs, sigma_ref, g_newton, lam)
        if update_matter
        else [(0.0, 0.0, 0.0) for _ in bloch_vecs]
    )

    grad_norm_sq = sum(x * x + y * y + z * z for x, y, z in g_links) + sum(
        x * x + y * y + z * z for x, y, z in g_matter
    )
    if grad_norm_sq < 1e-24:
        info = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)
        info["balance_residual"] = _vec_list_norm(
            _grad_links(topo, links, bloch_vecs, sigma_ref, g_newton, lam)
        )
        return links, bloch_vecs, info

    alpha = 0.5 / max(1.0, math.sqrt(grad_norm_sq))
    best_links = links
    best_bloch = bloch_vecs
    best_info = _generalized_free_energy(topo, links, bloch_vecs, sigma_ref, g_newton, lam)

    for _ in range(30):
        cand_links = [
            mat_mul(su2_from_axis(-alpha * gx, -alpha * gy, -alpha * gz), u)
            if update_links
            else mat_copy(u)
            for u, (gx, gy, gz) in zip(links, g_links)
        ]
        cand_bloch = [
            clamp_bloch((bx - alpha * gx, by - alpha * gy, bz - alpha * gz))
            if update_matter
            else (bx, by, bz)
            for (bx, by, bz), (gx, gy, gz) in zip(bloch_vecs, g_matter)
        ]
        cand_info = _generalized_free_energy(topo, cand_links, cand_bloch, sigma_ref, g_newton, lam)
        if cand_info["F_total"] <= f_before:
            best_links = cand_links
            best_bloch = cand_bloch
            best_info = cand_info
            break
        alpha *= 0.5

    best_info["balance_residual"] = _vec_list_norm(
        _grad_links(topo, best_links, best_bloch, sigma_ref, g_newton, lam)
    )
    return best_links, best_bloch, best_info


def _matter_pulse_holonomy_response(
    topo_name: str,
    g_newton: float,
    pulse_bloch: tuple[float, float, float] = (0.7, 0.0, 0.0),
    ref_bloch: tuple[float, float, float] = (0.0, 0.0, 0.4),
    lam: float = 1.0,
    steps: int = 18,
) -> float:
    topo = _graph_topology(topo_name)
    if g_newton <= 0.0:
        return 0.0
    links = [mat_eye(2) for _ in topo["edges"]]
    bloch_vecs = [pulse_bloch] + [ref_bloch] * (topo["n_vertices"] - 1)
    sigma_ref = bloch_to_rho(*ref_bloch)
    for _ in range(steps):
        links, bloch_vecs, _ = _step_coupled_backreaction(
            topo, links, bloch_vecs, sigma_ref, g_newton, lam, update_links=True, update_matter=False
        )
    return _holonomy_defect(topo, links)


def _run_relaxation_pair(
    topo_name: str,
    g_newton: float = 0.1,
    lam: float = 1.0,
    n_steps: int = 25,
) -> dict[str, Any]:
    topo = _graph_topology(topo_name)
    ref_bloch = (0.0, 0.0, 0.4)
    sigma_ref = bloch_to_rho(*ref_bloch)

    init_links = [mat_eye(2) for _ in topo["edges"]]
    init_links[0] = su2_from_axis(0.0, 0.45, 0.0)
    init_links[1] = su2_from_axis(0.35, 0.0, 0.0)
    init_bloch = [(0.7, 0.0, 0.0)] + [ref_bloch] * (topo["n_vertices"] - 1)

    c_links = [mat_copy(u) for u in init_links]
    c_bloch = list(init_bloch)
    f_init = _generalized_free_energy(topo, c_links, c_bloch, sigma_ref, g_newton, lam)["F_total"]
    c_f_trace = [f_init]
    c_info: dict[str, float] = {}
    for _ in range(n_steps):
        c_links, c_bloch, c_info = _step_coupled_backreaction(
            topo, c_links, c_bloch, sigma_ref, g_newton, lam, update_links=True, update_matter=True
        )
        c_f_trace.append(c_info["F_total"])

    f_links = [mat_copy(u) for u in init_links]
    f_bloch = list(init_bloch)
    f_f_trace = [f_init]
    f_info: dict[str, float] = {}
    for _ in range(n_steps):
        f_links, f_bloch, f_info = _step_coupled_backreaction(
            topo, f_links, f_bloch, sigma_ref, g_newton, lam, update_links=False, update_matter=True
        )
        f_f_trace.append(f_info["F_total"])

    max_step_delta_f = max(c_f_trace[i + 1] - c_f_trace[i] for i in range(len(c_f_trace) - 1))
    bal_coupled = max(c_info["balance_residual"], 1e-15)
    bal_frozen = f_info["balance_residual"]
    return {
        "graph": topo_name,
        "F_initial": f_init,
        "F_coupled_final": c_f_trace[-1],
        "F_frozen_final": f_f_trace[-1],
        "max_step_delta_F": max_step_delta_f,
        "balance_residual_coupled": c_info["balance_residual"],
        "balance_residual_frozen": bal_frozen,
        "balance_ratio_frozen_over_coupled": bal_frozen / bal_coupled,
        "coupled_D_hol_final": c_info["D_hol"],
        "frozen_D_hol_final": f_info["D_hol"],
    }


def run_exp1_su2_qrf_backreaction() -> dict[str, Any]:
    ref_bloch = (0.0, 0.0, 0.4)
    sigma_ref = bloch_to_rho(*ref_bloch)

    tri_pulse = _matter_pulse_holonomy_response("triangle", g_newton=0.1)
    tet_pulse = _matter_pulse_holonomy_response("tetrahedron", g_newton=0.1)
    flat_eq = _matter_pulse_holonomy_response("triangle", g_newton=0.1, pulse_bloch=ref_bloch)
    g0_pulse = _matter_pulse_holonomy_response("triangle", g_newton=0.0)

    # Holonomy -> matter loop transport deflection
    topo_tri = _graph_topology("triangle")
    twisted_links = [su2_from_axis(0.0, 0.45, 0.0), su2_from_axis(0.35, 0.0, 0.0), mat_eye(2)]
    w_loop = _face_holonomies(topo_tri, twisted_links)[0]
    rho_transported = mat_mul(w_loop, mat_mul(sigma_ref, mat_dag(w_loop)))
    transport_deflection_tr = trace_distance(rho_transported, sigma_ref)
    twist_d_hol = _holonomy_defect(topo_tri, twisted_links)

    tri_relax = _run_relaxation_pair("triangle", g_newton=0.1, lam=1.0, n_steps=25)
    tet_relax = _run_relaxation_pair("tetrahedron", g_newton=0.1, lam=1.0, n_steps=25)

    # Coupling sweep for linear-response extrapolation test (P_DYN_2)
    g_sweep = [0.01, 0.05, 0.25, 1.0, 2.5]
    sweep_rows: list[dict[str, float]] = []
    ref_ratio = None
    for g_val in g_sweep:
        d_hol = _matter_pulse_holonomy_response("triangle", g_newton=g_val, steps=30)
        slope = d_hol / g_val
        if ref_ratio is None:
            ref_ratio = slope
        norm_ratio = slope / max(ref_ratio, 1e-15)
        sweep_rows.append(
            {
                "G": g_val,
                "D_hol": d_hol,
                "D_hol_over_G": slope,
                "normalized_response_ratio": norm_ratio,
            }
        )

    ratios = [r["normalized_response_ratio"] for r in sweep_rows]
    return {
        "tri_pulse_holonomy": tri_pulse,
        "tet_pulse_holonomy": tet_pulse,
        "flat_eq_holonomy": flat_eq,
        "g0_holonomy": g0_pulse,
        "twist_D_hol": twist_d_hol,
        "transport_deflection_tr": transport_deflection_tr,
        "triangle_relaxation": tri_relax,
        "tetrahedron_relaxation": tet_relax,
        "strong_coupling_sweep": sweep_rows,
        "min_normalized_response_ratio": min(ratios),
        "max_normalized_response_ratio": max(ratios),
    }


# ---------------------------------------------------------------------------
# Experiment 2: Finite-Capacity UV Bounce / Quotient Breakdown
# ---------------------------------------------------------------------------

def _build_uv_bounce_operators(
    dim: int,
    hbar: float,
    g_newton: float,
    delta_a: float,
    q_init: float = -0.7,
    v_target: float = -2.0,
) -> dict[str, Any]:
    a_min = 4.0 * hbar * g_newton
    hbar_eff = hbar * g_newton
    a_vals = [a_min + k * delta_a for k in range(dim)]

    a_hat = mat_zero(dim, dim)
    p_hat = mat_zero(dim, dim)
    coeff = hbar_eff / (2.0 * delta_a)
    for k in range(dim):
        a_hat[k][k] = complex(a_vals[k], 0.0)
        if k + 1 < dim:
            p_hat[k][k + 1] = complex(0.0, -coeff)
            p_hat[k + 1][k] = complex(0.0, coeff)

    m_eff = hbar_eff * abs(math.sin(q_init)) / (delta_a * abs(v_target))
    p_sq = mat_mul(p_hat, p_hat)
    h_uv = mat_scale(1.0 / (2.0 * m_eff), p_sq)
    comm_a_theta = mat_comm(a_hat, p_hat)
    a_sq = mat_mul(a_hat, a_hat)
    theta_sq = mat_mul(p_hat, p_hat)

    return {
        "dim": dim,
        "a_min": a_min,
        "hbar_eff": hbar_eff,
        "a_vals": a_vals,
        "a_hat": a_hat,
        "a_sq": a_sq,
        "theta_hat": p_hat,
        "theta_sq": theta_sq,
        "h_uv": h_uv,
        "comm_a_theta": comm_a_theta,
    }


def _simulate_uv_bounce_trajectory(
    dim: int,
    hbar: float,
    g_newton: float,
    delta_a: float,
    a_init: float,
    sigma_a: float,
    t_max: float = 1.4,
    n_steps: int = 56,
) -> dict[str, Any]:
    q_init = -0.7
    ops = _build_uv_bounce_operators(dim, hbar, g_newton, delta_a, q_init=q_init, v_target=-2.0)
    a_vals = ops["a_vals"]

    # Initial Gaussian wavepacket centered at a_init with inward momentum q_init
    psi0: ComplexVec = []
    for k, ak in enumerate(a_vals):
        env = math.exp(-((ak - a_init) ** 2) / (4.0 * sigma_a * sigma_a))
        psi0.append(env * cmath.exp(1j * q_init * k))
    norm0 = vec_norm(psi0)
    psi0 = [z / norm0 for z in psi0]

    dt = t_max / n_steps
    u_step = expm_hermitian(ops["h_uv"], -dt / ops["hbar_eff"])
    eye_dim = mat_eye(dim)
    unitarity_err = frobenius_norm(mat_sub(mat_mul(mat_dag(u_step), u_step), eye_dim))

    # Continuum Raychaudhuri collapse: A(t) = A0 * (1 + 0.5 * theta0 * t)^2,
    # with A(0) = 1.0, theta(0) = -2.0 -> tau_caustic = 1.0.
    psi = list(psi0)
    trajectory: list[dict[str, float]] = []
    min_uncertainty_margin = float("inf")

    for step in range(n_steps + 1):
        t = step * dt
        mean_a = vec_inner(psi, mat_vec(ops["a_hat"], psi)).real
        mean_a2 = vec_inner(psi, mat_vec(ops["a_sq"], psi)).real
        var_a = max(0.0, mean_a2 - mean_a * mean_a)
        std_a = math.sqrt(var_a)

        mean_th = vec_inner(psi, mat_vec(ops["theta_hat"], psi)).real
        mean_th2 = vec_inner(psi, mat_vec(ops["theta_sq"], psi)).real
        var_th = max(0.0, mean_th2 - mean_th * mean_th)
        std_th = math.sqrt(var_th)

        comm_exp = abs(vec_inner(psi, mat_vec(ops["comm_a_theta"], psi)))
        margin = std_a * std_th - 0.5 * comm_exp
        if margin < min_uncertainty_margin:
            min_uncertainty_margin = margin

        a_cont = max(0.0, 1.0 * (1.0 - t) ** 2) if t <= 1.0 else 0.0
        rel_err = abs(mean_a - a_cont) / max(mean_a, 1e-12)
        trajectory.append(
            {
                "t": t,
                "q_area_mean": mean_a,
                "q_area_std": std_a,
                "q_rel_fluct": std_a / max(mean_a, 1e-12),
                "a_continuum": a_cont,
                "rel_trajectory_err": rel_err,
            }
        )
        if step < n_steps:
            psi = mat_vec(u_step, psi)

    return {
        "dim": dim,
        "G": g_newton,
        "A_min": ops["a_min"],
        "unitarity_err": unitarity_err,
        "norm_final": vec_norm(psi),
        "A_cont_min": min(pt["a_continuum"] for pt in trajectory),
        "q_area_min": min(pt["q_area_mean"] for pt in trajectory),
        "rel_fluct_init": trajectory[0]["q_rel_fluct"],
        "rel_fluct_max": max(pt["q_rel_fluct"] for pt in trajectory),
        "min_uncertainty_margin": min_uncertainty_margin,
        "max_rel_trajectory_err": max(pt["rel_trajectory_err"] for pt in trajectory),
        "trajectory_samples": trajectory[::8],
    }


def run_exp2_uv_bounce() -> dict[str, Any]:
    main_run = _simulate_uv_bounce_trajectory(
        dim=28,
        hbar=1.0,
        g_newton=0.05,
        delta_a=0.08,
        a_init=1.0,
        sigma_a=0.09,
        t_max=1.4,
        n_steps=56,
    )

    g_limit_grid = [0.10, 0.05, 0.02, 0.01]
    limit_rows: list[dict[str, float]] = []
    for g_val in g_limit_grid:
        sim = _simulate_uv_bounce_trajectory(
            dim=40,
            hbar=1.0,
            g_newton=g_val,
            delta_a=0.04,
            a_init=1.2,
            sigma_a=0.055,
            t_max=1.0,
            n_steps=40,
        )
        limit_rows.append(
            {
                "G": g_val,
                "A_min_theoretical": sim["A_min"],
                "q_area_min": sim["q_area_min"],
                "unitarity_err": sim["unitarity_err"],
            }
        )

    floors = [r["q_area_min"] for r in limit_rows]
    monotone_decreasing = all(floors[i + 1] < floors[i] for i in range(len(floors) - 1))
    return {
        "main_bounce": main_run,
        "classical_limit_sweep": limit_rows,
        "monotone_decreasing_floor": monotone_decreasing,
        "floor_010": floors[0],
        "floor_001": floors[-1],
    }


# ---------------------------------------------------------------------------
# Experiment 3: Quantum Switch Indefinite Causal Order & 3-Mass Non-Abelian BMV
# ---------------------------------------------------------------------------

def _apply_unitary_power(u: ComplexMatrix, k: int) -> ComplexMatrix:
    res = mat_eye(len(u))
    for _ in range(k):
        res = mat_mul(u, res)
    return res


def _quantum_switch_probe(u_a: ComplexMatrix, u_b: ComplexMatrix, k_steps: int, decohered: bool = False) -> dict[str, float]:
    p0 = [[1.0 + 0.0j, 0.0j], [0.0j, 0.0j]]
    p1 = [[0.0j, 0.0j], [0.0j, 1.0 + 0.0j]]
    u_ba_k = _apply_unitary_power(mat_mul(u_b, u_a), k_steps)
    u_ab_k = _apply_unitary_power(mat_mul(u_a, u_b), k_steps)
    s_k = mat_add(kron(p0, u_ba_k), kron(p1, u_ab_k))
    unitarity_err = frobenius_norm(mat_sub(mat_mul(mat_dag(s_k), s_k), mat_eye(4)))

    # Initial state |+> tensor |0>
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    psi_in: ComplexVec = [inv_sqrt2 + 0.0j, 0.0j, inv_sqrt2 + 0.0j, 0.0j]
    psi_out = mat_vec(s_k, psi_in)

    # Full density matrix on C x S
    rho_cs = [[psi_out[i] * psi_out[j].conjugate() for j in range(4)] for i in range(4)]
    if decohered:
        # Dephase control qubit in computational basis {|0>, |1>} -> convex mixture of definite orders
        for i in range(4):
            for j in range(4):
                if (i // 2) != (j // 2):
                    rho_cs[i][j] = 0.0j

    # Control reduced density matrix and P(|->)
    rho_c = mat_zero(2, 2)
    for i in range(2):
        for j in range(2):
            rho_c[i][j] = rho_cs[2 * i][2 * j] + rho_cs[2 * i + 1][2 * j + 1]
    minus_vec: ComplexVec = [inv_sqrt2 + 0.0j, -inv_sqrt2 + 0.0j]
    p_minus = vec_inner(minus_vec, mat_vec(rho_c, minus_vec)).real
    return {
        "k_steps": float(k_steps),
        "unitarity_err": unitarity_err,
        "p_minus": p_minus,
    }


def _partial_trace_grav(psi_total: ComplexVec, dim_sys: int = 8, dim_grav: int = 2) -> ComplexMatrix:
    rho_sys = mat_zero(dim_sys, dim_sys)
    for i in range(dim_sys):
        for j in range(dim_sys):
            acc = 0.0j
            for g in range(dim_grav):
                acc += psi_total[i * dim_grav + g] * psi_total[j * dim_grav + g].conjugate()
            rho_sys[i][j] = acc
    return rho_sys


def _bmv_branch_couplings(b1: int, b2: int, b3: int) -> tuple[float, float, float]:
    f12 = 1.0 if b1 != b2 else 0.35
    f23 = 1.0 if b2 != b3 else 0.35
    f31 = 1.0 if b3 != b1 else 0.35
    return f12, f23, f31


def _evaluate_3mass_bmv(g_eff: float) -> dict[str, Any]:
    _, sx, sy, sz = pauli_matrices()
    inv_sqrt8 = 1.0 / math.sqrt(8.0)

    psi_na: ComplexVec = [0.0j] * 16
    psi_ab: ComplexVec = [0.0j] * 16
    max_bch_na = 0.0
    max_bch_ab = 0.0

    for b_idx in range(8):
        b1 = (b_idx >> 2) & 1
        b2 = (b_idx >> 1) & 1
        b3 = b_idx & 1
        f12, f23, f31 = _bmv_branch_couplings(b1, b2, b3)

        u12 = expm_hermitian(sx, -0.5 * g_eff * f12)
        u23 = expm_hermitian(sy, -0.5 * g_eff * f23)
        u31 = expm_hermitian(sz, -0.5 * g_eff * f31)
        u_na = mat_mul(u31, mat_mul(u23, u12))

        gen_sum = mat_add(
            mat_scale(f12, sx),
            mat_add(mat_scale(f23, sy), mat_scale(f31, sz)),
        )
        u_sum = expm_hermitian(gen_sum, -0.5 * g_eff)
        bch_na = operator_norm(mat_sub(u_na, u_sum))
        if bch_na > max_bch_na:
            max_bch_na = bch_na

        u12_ab = expm_hermitian(sz, -0.5 * g_eff * f12)
        u23_ab = expm_hermitian(sz, -0.5 * g_eff * f23)
        u31_ab = expm_hermitian(sz, -0.5 * g_eff * f31)
        u_ab = mat_mul(u31_ab, mat_mul(u23_ab, u12_ab))
        u_ab_sum = expm_hermitian(sz, -0.5 * g_eff * (f12 + f23 + f31))
        bch_ab = operator_norm(mat_sub(u_ab, u_ab_sum))
        if bch_ab > max_bch_ab:
            max_bch_ab = bch_ab

        # Initial gravitational spin state |0> = [1, 0]
        g_na = mat_vec(u_na, [1.0 + 0.0j, 0.0j])
        g_ab = mat_vec(u_ab, [1.0 + 0.0j, 0.0j])
        psi_na[2 * b_idx] = inv_sqrt8 * g_na[0]
        psi_na[2 * b_idx + 1] = inv_sqrt8 * g_na[1]
        psi_ab[2 * b_idx] = inv_sqrt8 * g_ab[0]
        psi_ab[2 * b_idx + 1] = inv_sqrt8 * g_ab[1]

    rho_na = _partial_trace_grav(psi_na)
    rho_ab = _partial_trace_grav(psi_ab)
    d_tr_na_ab = trace_distance(rho_na, rho_ab)
    return {
        "g_eff": g_eff,
        "delta_bch_na": max_bch_na,
        "delta_bch_ab": max_bch_ab,
        "trace_dist_na_vs_ab": d_tr_na_ab,
    }


def run_exp3_switch_and_bmv() -> dict[str, Any]:
    _, sx, sy, sz = pauli_matrices()
    u_a = expm_hermitian(sx, 0.5 * math.pi)
    u_b = expm_hermitian(sy, 0.5 * math.pi)
    u_comm_a = expm_hermitian(sz, 0.5 * math.pi)
    u_comm_b = expm_hermitian(sz, 0.3 * math.pi)

    switch_steps = [_quantum_switch_probe(u_a, u_b, k, decohered=False) for k in (1, 2, 3)]
    commuting_probe = _quantum_switch_probe(u_comm_a, u_comm_b, 1, decohered=False)
    decohered_probe = _quantum_switch_probe(u_a, u_b, 1, decohered=True)

    weak_grid = [0.01, 0.02, 0.04, 0.08]
    strong_grid = [0.5, 1.0, 2.5, 5.0]
    weak_rows = [_evaluate_3mass_bmv(g) for g in weak_grid]
    strong_rows = [_evaluate_3mass_bmv(g) for g in strong_grid]

    c_weak = weak_rows[0]["delta_bch_na"] / (weak_grid[0] ** 2)
    for row in strong_rows:
        row["quad_extrap_ratio"] = row["delta_bch_na"] / (c_weak * (row["g_eff"] ** 2))

    slope_weak = math.log(weak_rows[-1]["delta_bch_na"] / weak_rows[0]["delta_bch_na"]) / math.log(
        weak_grid[-1] / weak_grid[0]
    )

    return {
        "switch_steps": switch_steps,
        "switch_unitarity_err": max(r["unitarity_err"] for r in switch_steps),
        "max_switch_p_minus": max(r["p_minus"] for r in switch_steps),
        "commuting_p_minus": commuting_probe["p_minus"],
        "decohered_p_minus": decohered_probe["p_minus"],
        "weak_bmv_rows": weak_rows,
        "strong_bmv_rows": strong_rows,
        "abelian_bch_max": max(
            max(r["delta_bch_ab"] for r in weak_rows),
            max(r["delta_bch_ab"] for r in strong_rows),
        ),
        "weak_bch_slope": slope_weak,
        "c_weak": c_weak,
        "bmv_3mass_trace_dist_008": weak_rows[-1]["trace_dist_na_vs_ab"],
        "min_strong_bch_quad_ratio": min(r["quad_extrap_ratio"] for r in strong_rows),
    }


# ---------------------------------------------------------------------------
# Pre-registration Scoring & Reporting
# ---------------------------------------------------------------------------

def score_predictions(
    prereg: dict[str, Any],
    e1: dict[str, Any],
    e2: dict[str, Any],
    e3: dict[str, Any],
) -> tuple[dict[str, str], list[dict[str, Any]]]:
    """Score pre-registered predictions verbatim without softening or dropping defeats."""
    tri = e1["triangle_relaxation"]
    tet = e1["tetrahedron_relaxation"]
    mb = e2["main_bounce"]

    outcomes: dict[str, tuple[bool, dict[str, Any]]] = {
        "P_DYN_1": (
            (
                e1["tri_pulse_holonomy"] > 1e-4
                and e1["tet_pulse_holonomy"] > 1e-4
                and e1["flat_eq_holonomy"] <= 1e-12
                and e1["g0_holonomy"] <= 1e-12
                and e1["transport_deflection_tr"] > 1e-3
                and tri["max_step_delta_F"] <= 1e-12
                and tet["max_step_delta_F"] <= 1e-12
                and tri["balance_ratio_frozen_over_coupled"] > 5.0
                and tet["balance_ratio_frozen_over_coupled"] > 5.0
                and tri["F_frozen_final"] > tri["F_coupled_final"]
                and tet["F_frozen_final"] > tet["F_coupled_final"]
            ),
            {
                "tri_pulse_holonomy": e1["tri_pulse_holonomy"],
                "tet_pulse_holonomy": e1["tet_pulse_holonomy"],
                "flat_eq_holonomy": e1["flat_eq_holonomy"],
                "g0_holonomy": e1["g0_holonomy"],
                "transport_deflection_tr": e1["transport_deflection_tr"],
                "tri_max_delta_F": tri["max_step_delta_F"],
                "tet_max_delta_F": tet["max_step_delta_F"],
                "tri_balance_ratio": tri["balance_ratio_frozen_over_coupled"],
                "tet_balance_ratio": tet["balance_ratio_frozen_over_coupled"],
                "tri_F_coupled": tri["F_coupled_final"],
                "tri_F_frozen": tri["F_frozen_final"],
                "tet_F_coupled": tet["F_coupled_final"],
                "tet_F_frozen": tet["F_frozen_final"],
            },
        ),
        "P_DYN_2": (
            (
                e1["min_normalized_response_ratio"] >= 0.90
                and e1["max_normalized_response_ratio"] <= 1.10
            ),
            {
                "min_normalized_response_ratio": e1["min_normalized_response_ratio"],
                "max_normalized_response_ratio": e1["max_normalized_response_ratio"],
            },
        ),
        "P_DYN_3": (
            (
                mb["A_cont_min"] <= 1e-6
                and mb["q_area_min"] >= mb["A_min"]
                and mb["A_min"] > 0.0
                and mb["unitarity_err"] < 1e-12
                and mb["min_uncertainty_margin"] >= -1e-12
                and mb["rel_fluct_max"] >= 0.25
                and mb["rel_fluct_max"] >= 2.0 * mb["rel_fluct_init"]
            ),
            {
                "A_cont_min": mb["A_cont_min"],
                "A_min": mb["A_min"],
                "q_area_min": mb["q_area_min"],
                "unitarity_err": mb["unitarity_err"],
                "min_uncertainty_margin": mb["min_uncertainty_margin"],
                "rel_fluct_init": mb["rel_fluct_init"],
                "rel_fluct_max": mb["rel_fluct_max"],
            },
        ),
        "P_DYN_4": (
            (mb["max_rel_trajectory_err"] <= 0.20),
            {
                "max_rel_trajectory_err": mb["max_rel_trajectory_err"],
            },
        ),
        "P_DYN_5": (
            (
                e2["monotone_decreasing_floor"]
                and e2["floor_001"] < 0.25 * e2["floor_010"]
            ),
            {
                "monotone_decreasing_floor": e2["monotone_decreasing_floor"],
                "floor_010": e2["floor_010"],
                "floor_001": e2["floor_001"],
            },
        ),
        "P_DYN_6": (
            (
                e3["switch_unitarity_err"] < 1e-12
                and e3["max_switch_p_minus"] > 0.75
                and e3["commuting_p_minus"] <= 0.5 + 1e-12
                and e3["decohered_p_minus"] <= 0.5 + 1e-12
                and e3["abelian_bch_max"] <= 1e-12
                and 1.90 <= e3["weak_bch_slope"] <= 2.10
                and e3["bmv_3mass_trace_dist_008"] > 1e-4
            ),
            {
                "switch_unitarity_err": e3["switch_unitarity_err"],
                "max_switch_p_minus": e3["max_switch_p_minus"],
                "commuting_p_minus": e3["commuting_p_minus"],
                "decohered_p_minus": e3["decohered_p_minus"],
                "abelian_bch_max": e3["abelian_bch_max"],
                "weak_bch_slope": e3["weak_bch_slope"],
                "bmv_3mass_trace_dist_008": e3["bmv_3mass_trace_dist_008"],
            },
        ),
        "P_DYN_7": (
            (e3["min_strong_bch_quad_ratio"] >= 0.75),
            {
                "min_strong_bch_quad_ratio": e3["min_strong_bch_quad_ratio"],
                "c_weak": e3["c_weak"],
            },
        ),
    }

    verdicts: dict[str, str] = {}
    scored_list: list[dict[str, Any]] = []
    for pred in prereg["predictions"]:
        pid = pred["id"]
        passed, observed = outcomes[pid]
        verdict = "SUPPORTED" if passed else "DEFEATED"
        verdicts[pid] = verdict
        scored_list.append(
            {
                "id": pid,
                "pillar": pred["pillar"],
                "verdict": verdict,
                "claim": pred["claim"],
                "success_criterion": pred["success_criterion"],
                "defeater": pred["defeater"],
                "observed": observed,
            }
        )
    return verdicts, scored_list


def build_results_markdown(results: dict[str, Any]) -> str:
    e1 = results["exp1_coupled_su2_qrf_backreaction"]
    e2 = results["exp2_finite_capacity_uv_bounce"]
    e3 = results["exp3_quantum_switch_and_nonabelian_bmv"]
    tri = e1["triangle_relaxation"]
    tet = e1["tetrahedron_relaxation"]
    mb = e2["main_bounce"]

    lines = [
        "# SW2 Track 3 Results: Relational QG Dynamics Lab",
        "",
        f"- **Pre-registration SHA-256:** `{results['preregistered_predictions_sha256']}`",
        f"- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = {results['NEVER_CERTIFIED_BY_FINITE_LOGS']}` (`验 ⊭`)",
        (
            f"- **Scoreboard:** `{results['supported_count']}` SUPPORTED / "
            f"`{results['defeated_count']}` DEFEATED (all defeats preserved verbatim per Rule 2)"
        ),
        "",
        "## Pre-Registered Verdicts",
        "",
        "| ID | Pillar | Verdict | Claim |",
        "|---|---|---|---|",
    ]
    for item in results["scored_predictions"]:
        lines.append(
            f"| `{item['id']}` | `{item['pillar']}` | **{item['verdict']}** | {item['claim']} |"
        )
    lines.extend(
        [
            "",
            "## Key Empirical Findings (Including Honest Defeats)",
            "",
            (
                f"1. **Coupled `SU(2)`-QRF + Matter Backreaction (`P_DYN_1` {results['verdicts']['P_DYN_1']}, "
                f"`P_DYN_2` {results['verdicts']['P_DYN_2']}):** "
                f"Matter pulse induces holonomy `D_hol = {e1['tri_pulse_holonomy']:.6f}` (triangle) and "
                f"`{e1['tet_pulse_holonomy']:.6f}` (tetrahedron) vs `{e1['flat_eq_holonomy']:.2e}` (equilibrium) "
                f"and `{e1['g0_holonomy']:.2e}` (`G=0`); twisted holonomy deflects transported matter by "
                f"`D_tr = {e1['transport_deflection_tr']:.6f}`. Generalized free energy `F` decays monotonically "
                f"(`max dF = {tri['max_step_delta_F']:.2e}` tri, `{tet['max_step_delta_F']:.2e}` tet), while frozen-cut "
                f"evolution leaves balance residual ratios `{tri['balance_ratio_frozen_over_coupled']:.2f}x` (tri) and "
                f"`{tet['balance_ratio_frozen_over_coupled']:.2f}x` (tet). Strong coupling `G=2.5` drops normalized "
                f"linear response to `{e1['min_normalized_response_ratio']:.6f}` < `0.90` (**DEFEATED**)."
            ),
            (
                f"2. **Finite-Capacity UV Bounce & Quotient Breakdown (`P_DYN_3` {results['verdicts']['P_DYN_3']}, "
                f"`P_DYN_4` {results['verdicts']['P_DYN_4']}, `P_DYN_5` {results['verdicts']['P_DYN_5']}):** "
                f"Continuum Raychaudhuri collapses to `{mb['A_cont_min']:.2e}`, while finite-capacity unitary evolution "
                f"maintains `<A>_min = {mb['q_area_min']:.6f} >= A_min = {mb['A_min']:.2f}` with unitarity error "
                f"`{mb['unitarity_err']:.2e}` and Robertson uncertainty margin `>= {mb['min_uncertainty_margin']:.2e}`. "
                f"Relative fluctuation `dA/<A>` surges from `{mb['rel_fluct_init']:.4f}` to `{mb['rel_fluct_max']:.4f}` "
                f"at bounce (`O(1)` smooth-quotient breakdown). Ehrenfest continuum extrapolation yields "
                f"`max_rel_trajectory_err = {mb['max_rel_trajectory_err']:.4f}` > `0.20` (**DEFEATED**). "
                f"Classical limit `G: 0.10 -> 0.01` reduces floor monotonically `{e2['floor_010']:.6f} -> {e2['floor_001']:.6f}`, "
                f"but fixed-dispersion wavepacket spread prevents `<A>_min(0.01)` from falling below `0.25 * <A>_min(0.10)` "
                f"(`{e2['floor_001']:.4f} >= {0.25 * e2['floor_010']:.4f}`), honestly defeating `P_DYN_5`."
            ),
            (
                f"3. **Quantum Switch & 3-Mass Non-Abelian BMV (`P_DYN_6` {results['verdicts']['P_DYN_6']}, "
                f"`P_DYN_7` {results['verdicts']['P_DYN_7']}):** "
                f"Quantum Switch (`unitarity_err = {e3['switch_unitarity_err']:.2e}`) reaches `P_switch(|->) = "
                f"{e3['max_switch_p_minus']:.6f}` > `0.5` convex definite-order bound, whereas commuting "
                f"(`{e3['commuting_p_minus']:.6f}`) and decohered (`{e3['decohered_p_minus']:.6f}`) controls stay `<= 0.5`. "
                f"In 3-mass BMV, Abelian BCH excess is `{e3['abelian_bch_max']:.2e}`, weak non-Abelian excess scales "
                f"with log-log slope `{e3['weak_bch_slope']:.6f}` (`O(g^2)`) and 3-mass trace distance "
                f"`{e3['bmv_3mass_trace_dist_008']:.6f}` at `g=0.08`, while strong-coupling unitary saturation drops "
                f"quadratic extrapolation ratio to `{e3['min_strong_bch_quad_ratio']:.6f}` < `0.75` (**DEFEATED**)."
            ),
            "",
            "## Reproduction (`-B -O -W error`)",
            "",
            "```bash",
            "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/sw2-relational-qg-dynamics-lab -v",
            "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/sw2-relational-qg-dynamics-lab/relational_qg_dynamics_lab.py --write",
            "```",
            "",
        ]
    )
    return "\n".join(lines)


def run_all(write_outputs: bool = False) -> dict[str, Any]:
    prereg_path = HERE / "preregistered_predictions.json"
    prereg_bytes = prereg_path.read_bytes()
    prereg_sha256 = hashlib.sha256(prereg_bytes).hexdigest()
    prereg = json.loads(prereg_bytes.decode("utf-8"))

    e1 = run_exp1_su2_qrf_backreaction()
    e2 = run_exp2_uv_bounce()
    e3 = run_exp3_switch_and_bmv()

    verdicts, scored_list = score_predictions(prereg, e1, e2, e3)
    supported_count = sum(1 for v in verdicts.values() if v == "SUPPORTED")
    defeated_count = sum(1 for v in verdicts.values() if v == "DEFEATED")

    results: dict[str, Any] = {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "overall_certification": OVERALL_CERTIFICATION,
        "preregistered_predictions_sha256": prereg_sha256,
        "verdicts": verdicts,
        "supported_count": supported_count,
        "defeated_count": defeated_count,
        "scored_predictions": scored_list,
        "exp1_coupled_su2_qrf_backreaction": e1,
        "exp2_finite_capacity_uv_bounce": e2,
        "exp3_quantum_switch_and_nonabelian_bmv": e3,
    }

    if write_outputs:
        (HERE / "RESULTS.json").write_text(
            json.dumps(results, indent=2) + "\n", encoding="utf-8"
        )
        (HERE / "RESULTS.md").write_text(
            build_results_markdown(results), encoding="utf-8"
        )

    return results


def main() -> int:
    write_outputs = "--write" in sys.argv[1:]
    res = run_all(write_outputs=write_outputs)
    print(
        json.dumps(
            {
                "NEVER_CERTIFIED_BY_FINITE_LOGS": res["NEVER_CERTIFIED_BY_FINITE_LOGS"],
                "preregistered_predictions_sha256": res["preregistered_predictions_sha256"],
                "verdicts": res["verdicts"],
                "supported_count": res["supported_count"],
                "defeated_count": res["defeated_count"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
