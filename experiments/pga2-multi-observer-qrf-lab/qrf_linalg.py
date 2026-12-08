#!/usr/bin/env python3
"""Pure-stdlib complex linear algebra & Hermitian Jacobi eigensolver for QRF simulations.

Zero third-party dependencies, zero bare `assert`, zero home-path literals, `-B -O -W error` safe.
"""
from __future__ import annotations

import cmath
import math
import sys

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True

ComplexMatrix = list[list[complex]]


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
    return math.sqrt(sum((val.real * val.real + val.imag * val.imag) for row in mat for val in row))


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
            for q in range(p + 1, dim):
                mag = abs(a[p][q])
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

        app_new = a[p][p].real + t * best_mag
        aqq_new = a[q][q].real - t * best_mag
        a[p][p] = complex(app_new, 0.0)
        a[q][q] = complex(aqq_new, 0.0)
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


def operator_norm(mat: ComplexMatrix) -> float:
    """Exact spectral / operator norm ||M||_op = sqrt(lambda_max(M^dag M))."""
    gram = mat_mul(mat_dag(mat), mat)
    evals, _ = jacobi_hermitian(gram)
    max_ev = max(0.0, max(evals))
    return math.sqrt(max_ev)


def trace_distance(rho: ComplexMatrix, sigma: ComplexMatrix) -> float:
    """Exact trace distance (1/2) ||rho - sigma||_1 for Hermitian density operators."""
    diff = mat_sub(rho, sigma)
    evals, _ = jacobi_hermitian(diff)
    return 0.5 * sum(abs(ev) for ev in evals)


def von_neumann_entropy(rho: ComplexMatrix) -> float:
    """Exact von Neumann entropy -Tr(rho ln rho) in nats."""
    evals, _ = jacobi_hermitian(rho)
    total = 0.0
    for ev in evals:
        if ev > 1e-15:
            total -= ev * math.log(ev)
    return total


def partial_trace(
    rho: ComplexMatrix,
    dim_a: int,
    dim_b: int,
    keep: str = "A",
) -> ComplexMatrix:
    """Partial trace of a bipartite operator on H_A (dim_a) x H_B (dim_b)."""
    if keep == "A":
        out = mat_zero(dim_a, dim_a)
        for i in range(dim_a):
            for j in range(dim_a):
                acc = 0.0j
                for b in range(dim_b):
                    acc += rho[i * dim_b + b][j * dim_b + b]
                out[i][j] = acc
        return out
    out = mat_zero(dim_b, dim_b)
    for i in range(dim_b):
        for j in range(dim_b):
            acc = 0.0j
            for a in range(dim_a):
                acc += rho[a * dim_b + i][a * dim_b + j]
            out[i][j] = acc
    return out
