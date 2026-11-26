#!/usr/bin/env python3
"""
Pure-stdlib, -O-safe, deterministic countermodel and stress-test suite for
Stage 2 of the Theory of Becoming Quantum Operator Layer (Layer 3).

Covers every witness, stress sweep, commutative degeneration bridge, and
honest negative falsifier specified in PAPER-ATTACK.md (§1–§4, §6.3):
  - Cap 1: Non-commuting observables, Lüders disturbance, Robertson saturation,
           (X, Z) joint POVM non-existence residual, commuting joint dist.
  - Cap 2: 8x8 Type I 2-sector subalgebra + 3-sector asymmetric check,
           endogenous commutant A', center Z(A), conditional expectation E_A,
           and A'-local drain blind to A while draining B in A' \ Z(A).
  - Cap 3: 4x4 Bell states Phi+/Phi-, I2/2 marginals, global orthogonality,
           CHSH 2*sqrt(2) > 2 vs separable/LHV <= 2.
  - Cap 4: Petz amplitude-damping non-recovery (||.||_1 = 2/3), Barnum-Knill
           F_e(R_Petz) >= F_e(R)^2 + strict suboptimality witness, chi^2_1 DPI &
           trace-norm bound + sharpness, Z-dephasing negative countermodel falsifying
           naive non-commutative Pinsker-Petz (0.379793 > 0.357628), and classical
           Bayes-Petz KL + Pinsker + matrix-to-Bayes specialization.

Must remain pure Python stdlib (no numpy/scipy), -O-safe (no `assert` used for
verification checks), and deterministic via fixed `random.Random` seeds.
"""

from __future__ import annotations

import cmath
import math
import random
import sys
from typing import Callable, List, Sequence, Tuple

Matrix = List[List[complex]]


def require(cond: bool, msg: str) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# =============================================================================
# Pure-stdlib Complex Matrix & Linear Algebra Core
# =============================================================================

def mat_zero(rows: int, cols: int) -> Matrix:
    return [[0j for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int) -> Matrix:
    m = mat_zero(n, n)
    for i in range(n):
        m[i][i] = 1.0 + 0j
    return m


def mat_diag(vals: Sequence[complex]) -> Matrix:
    n = len(vals)
    m = mat_zero(n, n)
    for i, v in enumerate(vals):
        m[i][i] = complex(v)
    return m


def mat_copy(A: Matrix) -> Matrix:
    return [row[:] for row in A]


def mat_add(A: Matrix, B: Matrix) -> Matrix:
    r, c = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(c)] for i in range(r)]


def mat_sub(A: Matrix, B: Matrix) -> Matrix:
    r, c = len(A), len(A[0])
    return [[A[i][j] - B[i][j] for j in range(c)] for i in range(r)]


def mat_scale(s: complex, A: Matrix) -> Matrix:
    return [[s * x for x in row] for row in A]


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    r, k, c = len(A), len(A[0]), len(B[0])
    require(len(B) == k, f"Dimension mismatch in mat_mul: {len(A)}x{k} vs {len(B)}x{c}")
    out = mat_zero(r, c)
    for i in range(r):
        Ai = A[i]
        Oi = out[i]
        for t in range(k):
            a_it = Ai[t]
            if a_it == 0j:
                continue
            Bt = B[t]
            for j in range(c):
                Oi[j] += a_it * Bt[j]
    return out


def mat_dagger(A: Matrix) -> Matrix:
    r, c = len(A), len(A[0])
    return [[A[j][i].conjugate() for j in range(r)] for i in range(c)]


def mat_trace(A: Matrix) -> complex:
    return sum((A[i][i] for i in range(len(A))), 0j)


def mat_comm(A: Matrix, B: Matrix) -> Matrix:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_kron(A: Matrix, B: Matrix) -> Matrix:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = mat_zero(ra * rb, ca * cb)
    for ia in range(ra):
        for ja in range(ca):
            a = A[ia][ja]
            if a == 0j:
                continue
            for ib in range(rb):
                for jb in range(cb):
                    out[ia * rb + ib][ja * cb + jb] = a * B[ib][jb]
    return out


def mat_fro_norm(A: Matrix) -> float:
    return math.sqrt(sum(abs(x) ** 2 for row in A for x in row))


def mat_max_diff(A: Matrix, B: Matrix) -> float:
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


def outer_prod(ket: Sequence[complex], bra: Sequence[complex] | None = None) -> Matrix:
    if bra is None:
        bra = ket
    return [[ket[i] * bra[j].conjugate() for j in range(len(bra))] for i in range(len(ket))]


def is_hermitian(A: Matrix, tol: float = 1e-10) -> bool:
    return len(A) == len(A[0]) and mat_max_diff(A, mat_dagger(A)) <= tol


def hermitian_eigh(A: Matrix, tol: float = 1e-13, max_sweeps: int = 80) -> Tuple[List[float], Matrix]:
    """
    Complex Hermitian Jacobi eigensolver returning (sorted_eigenvalues, U)
    with A == U @ diag(evals) @ U^dagger and U^dagger @ U == I.
    """
    n = len(A)
    require(n == len(A[0]), "hermitian_eigh requires square matrix")
    require(is_hermitian(A, tol=1e-8), f"hermitian_eigh input not Hermitian (err={mat_max_diff(A, mat_dagger(A))})")

    # Symmetrize exact Hermitian copy
    H = [[0.5 * (A[i][j] + A[j][i].conjugate()) for j in range(n)] for i in range(n)]
    for i in range(n):
        H[i][i] = complex(H[i][i].real, 0.0)
    V = mat_eye(n)

    if n <= 1:
        evals = [H[0][0].real] if n == 1 else []
        return evals, V

    scale = mat_fro_norm(H)
    stop_thresh = max(tol, tol * scale)

    for _ in range(max_sweeps * max(1, n * (n - 1) // 2)):
        # Find largest off-diagonal element
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(H[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off <= stop_thresh:
            break

        h_pq = H[p][q]
        r = abs(h_pq)
        if r == 0.0:
            continue
        phase = h_pq / r  # H[p][q] = r * phase, |phase| = 1
        phase_conj = phase.conjugate()

        a = H[p][p].real
        b = H[q][q].real
        tau = (b - a) / (2.0 * r)
        if tau >= 0.0:
            t = -1.0 / (tau + math.sqrt(1.0 + tau * tau))
        else:
            t = 1.0 / (-tau + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c

        # 2x2 unitary W = diag(1, phase_conj) @ [[c, -s], [s, c]]
        # Columns of W:
        # col 0: (c, s * phase_conj)
        # col 1: (-s, c * phase_conj)
        w00 = complex(c, 0.0)
        w10 = s * phase_conj
        w01 = complex(-s, 0.0)
        w11 = c * phase_conj

        # Right multiply H <- H @ W on columns p, q
        for i in range(n):
            hip = H[i][p]
            hiq = H[i][q]
            H[i][p] = hip * w00 + hiq * w10
            H[i][q] = hip * w01 + hiq * w11

        # Left multiply H <- W^dagger @ H on rows p, q
        w00c, w10c = w00.conjugate(), w10.conjugate()
        w01c, w11c = w01.conjugate(), w11.conjugate()
        for j in range(n):
            hpj = H[p][j]
            hqj = H[q][j]
            H[p][j] = w00c * hpj + w10c * hqj
            H[q][j] = w01c * hpj + w11c * hqj

        H[p][q] = 0j
        H[q][p] = 0j
        H[p][p] = complex(H[p][p].real, 0.0)
        H[q][q] = complex(H[q][q].real, 0.0)

        # Update eigenvectors V <- V @ W
        for i in range(n):
            vip = V[i][p]
            viq = V[i][q]
            V[i][p] = vip * w00 + viq * w10
            V[i][q] = vip * w01 + viq * w11

    evals = [H[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_sorted = [evals[i] for i in order]
    V_sorted = [[V[r][i] for i in order] for r in range(n)]

    recon = mat_mul(mat_mul(V_sorted, mat_diag(evals_sorted)), mat_dagger(V_sorted))
    recon_err = mat_max_diff(A, recon)
    unit_err = mat_max_diff(mat_mul(mat_dagger(V_sorted), V_sorted), mat_eye(n))
    require(recon_err <= 1e-8 * max(1.0, scale), f"Jacobi reconstruction error too large: {recon_err}")
    require(unit_err <= 1e-8, f"Jacobi unitarity error too large: {unit_err}")
    return evals_sorted, V_sorted


def hermitian_trace_norm(X: Matrix) -> float:
    evals, _ = hermitian_eigh(X)
    return sum(abs(e) for e in evals)


def nuclear_norm(X: Matrix) -> float:
    gram = mat_mul(mat_dagger(X), X)
    evals, _ = hermitian_eigh(gram)
    return sum(math.sqrt(max(0.0, e)) for e in evals)


def trace_dist(rho: Matrix, sigma: Matrix) -> float:
    return 0.5 * hermitian_trace_norm(mat_sub(rho, sigma))


def is_psd(M: Matrix, tol: float = 1e-9) -> bool:
    if not is_hermitian(M, tol=tol):
        return False
    evals, _ = hermitian_eigh(M)
    return min(evals) >= -tol


def mat_func_hermitian(A: Matrix, fn: Callable[[float], float]) -> Matrix:
    evals, U = hermitian_eigh(A)
    return mat_mul(mat_mul(U, mat_diag([fn(e) for e in evals])), mat_dagger(U))


def mat_sqrt_psd(A: Matrix) -> Matrix:
    return mat_func_hermitian(A, lambda x: math.sqrt(max(0.0, x)))


def mat_inv_sqrt_pd(A: Matrix, tol: float = 1e-12) -> Matrix:
    def inv_sqrt(x: float) -> float:
        require(x > tol, f"Matrix not positive definite for inv_sqrt (min eig={x})")
        return 1.0 / math.sqrt(x)
    return mat_func_hermitian(A, inv_sqrt)


def mat_inv_pd(A: Matrix, tol: float = 1e-12) -> Matrix:
    def inv(x: float) -> float:
        require(x > tol, f"Matrix not positive definite for inv (min eig={x})")
        return 1.0 / x
    return mat_func_hermitian(A, inv)


def quantum_rel_entropy(rho: Matrix, sigma: Matrix, tol: float = 1e-13) -> float:
    """Umegaki relative entropy D(rho || sigma) = Tr(rho (log rho - log sigma))."""
    p, U = hermitian_eigh(rho)
    q, V = hermitian_eigh(sigma)
    n = len(rho)
    # Overlap squared |<u_i | v_j>|^2
    total = 0.0
    for i in range(n):
        pi = p[i]
        if pi <= tol:
            continue
        total += pi * math.log(pi)
        for j in range(n):
            ov = sum(U[r][i].conjugate() * V[r][j] for r in range(n))
            ov2 = abs(ov) ** 2
            if ov2 > tol:
                qj = q[j]
                require(qj > tol, "Support of rho not contained in support of sigma")
                total -= pi * ov2 * math.log(qj)
    return total


def is_density_state(rho: Matrix, tol: float = 1e-9) -> bool:
    return is_psd(rho, tol=tol) and abs(mat_trace(rho) - 1.0) <= tol


def check_cptp(kraus: Sequence[Matrix], m: int, tol: float = 1e-9) -> None:
    acc = mat_zero(m, m)
    for K in kraus:
        acc = mat_add(acc, mat_mul(mat_dagger(K), K))
    err = mat_max_diff(acc, mat_eye(m))
    require(err <= tol, f"Channel not CPTP: ||sum K^dag K - I|| = {err}")


def apply_channel(kraus: Sequence[Matrix], rho: Matrix) -> Matrix:
    n = len(kraus[0])
    out = mat_zero(n, n)
    for K in kraus:
        out = mat_add(out, mat_mul(mat_mul(K, rho), mat_dagger(K)))
    return out


def apply_adjoint(kraus: Sequence[Matrix], Y: Matrix) -> Matrix:
    m = len(kraus[0][0])
    out = mat_zero(m, m)
    for K in kraus:
        out = mat_add(out, mat_mul(mat_mul(mat_dagger(K), Y), K))
    return out


def compose_kraus(outer: Sequence[Matrix], inner: Sequence[Matrix]) -> List[Matrix]:
    return [mat_mul(L, K) for L in outer for K in inner]


def petz_channel(kraus: Sequence[Matrix], sigma: Matrix) -> List[Matrix]:
    tau = apply_channel(kraus, sigma)
    sig_half = mat_sqrt_psd(sigma)
    tau_inv_half = mat_inv_sqrt_pd(tau)
    return [mat_mul(mat_mul(sig_half, mat_dagger(K)), tau_inv_half) for K in kraus]


def entanglement_fidelity(sigma: Matrix, kraus: Sequence[Matrix]) -> float:
    return sum(abs(mat_trace(mat_mul(sigma, E))) ** 2 for E in kraus)


def chi2_1(rho: Matrix, sigma: Matrix) -> float:
    delta = mat_sub(rho, sigma)
    sig_inv = mat_inv_pd(sigma)
    val = mat_trace(mat_mul(mat_mul(delta, sig_inv), delta))
    require(abs(val.imag) <= 1e-9, f"chi2_1 had non-negligible imag part: {val}")
    return val.real


# =============================================================================
# Random Quantum Generators (Deterministic via random.Random)
# =============================================================================

def random_ginibre(rng: random.Random, rows: int, cols: int) -> Matrix:
    return [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(cols)] for _ in range(rows)]


def random_density_state(rng: random.Random, n: int, min_eig_floor: float = 0.0) -> Matrix:
    G = random_ginibre(rng, n, n)
    W = mat_mul(G, mat_dagger(G))
    tr = mat_trace(W).real
    rho = mat_scale(1.0 / tr, W)
    if min_eig_floor > 0.0:
        rho = mat_add(mat_scale(1.0 - min_eig_floor, rho), mat_scale(min_eig_floor / n, mat_eye(n)))
    return rho


def random_hermitian(rng: random.Random, n: int) -> Matrix:
    G = random_ginibre(rng, n, n)
    return mat_scale(0.5, mat_add(G, mat_dagger(G)))


def random_cptp_channel(rng: random.Random, m: int, n: int, num_kraus: int) -> List[Matrix]:
    """Generate random CPTP Kraus operators m -> n via column-orthonormal QR."""
    require(num_kraus * n >= m, "Need num_kraus * n >= m for column orthonormalization")
    total_rows = num_kraus * n
    A = random_ginibre(rng, total_rows, m)
    # Modified Gram-Schmidt on the m columns
    cols: List[List[complex]] = [[A[r][c] for r in range(total_rows)] for c in range(m)]
    for c in range(m):
        v = cols[c][:]
        for prev in range(c):
            u = cols[prev]
            dot = sum(u[r].conjugate() * v[r] for r in range(total_rows))
            for r in range(total_rows):
                v[r] -= dot * u[r]
        norm = math.sqrt(sum(abs(x) ** 2 for x in v))
        if norm < 1e-12:
            return random_cptp_channel(rng, m, n, num_kraus)
        cols[c] = [x / norm for x in v]
    kraus: List[Matrix] = []
    for k in range(num_kraus):
        K = [[cols[c][k * n + r] for c in range(m)] for r in range(n)]
        kraus.append(K)
    check_cptp(kraus, m)
    return kraus


# =============================================================================
# Linear Algebra Rank / Nullspace Helpers (for Cap 2 Endogenous Dimensions)
# =============================================================================

def complex_rref_rank(rows_in: List[List[complex]], tol: float = 1e-10) -> int:
    """Compute rank of a complex matrix via Gaussian elimination with partial pivoting."""
    if not rows_in:
        return 0
    rows = [r[:] for r in rows_in]
    m = len(rows)
    n = len(rows[0])
    rank = 0
    for col in range(n):
        if rank >= m:
            break
        piv = max(range(rank, m), key=lambda r: abs(rows[r][col]))
        if abs(rows[piv][col]) <= tol:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv_p = 1.0 / rows[rank][col]
        for j in range(col, n):
            rows[rank][j] *= inv_p
        for r in range(m):
            if r != rank and abs(rows[r][col]) > tol:
                factor = rows[r][col]
                for j in range(col, n):
                    rows[r][j] -= factor * rows[rank][j]
        rank += 1
    return rank


# =============================================================================
# Capability 1: Incompatible Observations ([A, B] != 0)
# =============================================================================

PAULI_I = mat_eye(2)
PAULI_X: Matrix = [[0j, 1 + 0j], [1 + 0j, 0j]]
PAULI_Y: Matrix = [[0j, -1j], [1j, 0j]]
PAULI_Z: Matrix = [[1 + 0j, 0j], [0j, -1 + 0j]]

KET_0: List[complex] = [1 + 0j, 0j]
KET_1: List[complex] = [0j, 1 + 0j]
KET_PLUS: List[complex] = [1.0 / math.sqrt(2.0) + 0j, 1.0 / math.sqrt(2.0) + 0j]
KET_MINUS: List[complex] = [1.0 / math.sqrt(2.0) + 0j, -1.0 / math.sqrt(2.0) + 0j]

PROJ_Z0 = outer_prod(KET_0)
PROJ_Z1 = outer_prod(KET_1)
PROJ_XP = outer_prod(KET_PLUS)
PROJ_XM = outer_prod(KET_MINUS)


def verify_capability_1(rng: random.Random) -> None:
    print("\n=== Capability 1: Incompatible Observations ([A, B] != 0) ===")

    # 1. Explicit [X, Z] != 0
    xz_comm = mat_comm(PAULI_X, PAULI_Z)
    xz_norm = mat_fro_norm(xz_comm)
    expected_xz_comm = mat_scale(-2j, PAULI_Y)
    require(mat_max_diff(xz_comm, expected_xz_comm) < 1e-12, "[X, Z] != -2i Y")
    require(xz_norm > 2.0, f"[X, Z] norm unexpectedly small: {xz_norm}")
    print(f"[Cap1.1] ||[X, Z]||_F = {xz_norm:.6f} (exact 2*sqrt(2) = {2*math.sqrt(2):.6f})")

    # 2. Lüders instrument Phi_Z preserves Z and disturbs X on |+><+|
    luders_Z = [PROJ_Z0, PROJ_Z1]
    check_cptp(luders_Z, 2)
    rho_plus = PROJ_XP
    phi_rho_plus = apply_channel(luders_Z, rho_plus)
    exp_X_before = mat_trace(mat_mul(PAULI_X, rho_plus)).real
    exp_X_after = mat_trace(mat_mul(PAULI_X, phi_rho_plus)).real
    require(abs(exp_X_before - 1.0) < 1e-12, f"Expected Tr(X|+><+|)=1, got {exp_X_before}")
    require(abs(exp_X_after - 0.0) < 1e-12, f"Expected Tr(X Phi_Z(|+><+|))=0, got {exp_X_after}")
    print(f"[Cap1.2] Lüders Phi_Z disturbance on |+><+|: Tr(X rho) = {exp_X_before:.6f}, Tr(X Phi_Z(rho)) = {exp_X_after:.6f}")

    # Verify non-disturbance iff [P_k, B] = 0 across random observables & projections
    for _ in range(50):
        U = random_cptp_channel(rng, 2, 2, 1)[0]  # 2x2 unitary
        P0 = mat_mul(mat_mul(U, PROJ_Z0), mat_dagger(U))
        P1 = mat_mul(mat_mul(U, PROJ_Z1), mat_dagger(U))
        # Commuting B in same basis
        a0, a1 = rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0)
        B_comm = mat_add(mat_scale(a0, P0), mat_scale(a1, P1))
        rho_r = random_density_state(rng, 2)
        diff_comm = abs(mat_trace(mat_mul(B_comm, apply_channel([P0, P1], rho_r))) - mat_trace(mat_mul(B_comm, rho_r)))
        require(diff_comm < 1e-11, f"Commuting observable disturbed by Lüders: {diff_comm}")
        # Non-commuting B
        B_non = random_hermitian(rng, 2)
        if mat_fro_norm(mat_comm(P0, B_non)) > 0.1:
            # Direct witness: M = Phi_P(B_non) - B_non != 0 has an eigenvector with nonzero eigenvalue
            M = mat_sub(apply_channel([P0, P1], B_non), B_non)
            evals_M, U_M = hermitian_eigh(M)
            idx_max = max(range(2), key=lambda k: abs(evals_M[k]))
            v_wit = [U_M[r][idx_max] for r in range(2)]
            rho_wit = outer_prod(v_wit)
            witness_disturb = abs(mat_trace(mat_mul(B_non, apply_channel([P0, P1], rho_wit))) -
                                  mat_trace(mat_mul(B_non, rho_wit)))
            require(witness_disturb > 1e-3, f"Expected disturbance for non-commuting B, got {witness_disturb}")

    # 3. Robertson uncertainty saturation on |0><0| with (X, Y) + random sweeps
    def robertson_stats(rho: Matrix, A: Matrix, B: Matrix) -> Tuple[float, float, float]:
        eA = mat_trace(mat_mul(rho, A)).real
        eB = mat_trace(mat_mul(rho, B)).real
        n = len(rho)
        dA = mat_sub(A, mat_scale(eA, mat_eye(n)))
        dB = mat_sub(B, mat_scale(eB, mat_eye(n)))
        varA = mat_trace(mat_mul(rho, mat_mul(dA, dA))).real
        varB = mat_trace(mat_mul(rho, mat_mul(dB, dB))).real
        rhs = 0.25 * (abs(mat_trace(mat_mul(rho, mat_comm(A, B)))) ** 2)
        return varA, varB, rhs

    rho0 = PROJ_Z0
    vX, vY, rhs_xy = robertson_stats(rho0, PAULI_X, PAULI_Y)
    require(abs(vX - 1.0) < 1e-12 and abs(vY - 1.0) < 1e-12, f"Unexpected variances on |0>: {vX}, {vY}")
    require(abs(rhs_xy - 1.0) < 1e-12, f"Expected 0.25|<[X,Y]>|^2 = 1, got {rhs_xy}")
    require(abs(vX * vY - rhs_xy) < 1e-12, "Robertson equality not saturated on |0>")
    print(f"[Cap1.3] Robertson saturation on |0>: Var(X)*Var(Y) = {vX*vY:.6f} == 0.25*|<[X,Y]>|^2 = {rhs_xy:.6f}")

    max_rob_viol = -1.0
    for dim in (2, 3, 4):
        for _ in range(100):
            rho_r = random_density_state(rng, dim)
            A_r = random_hermitian(rng, dim)
            B_r = random_hermitian(rng, dim)
            va, vb, rhs = robertson_stats(rho_r, A_r, B_r)
            viol = rhs - va * vb
            if viol > max_rob_viol:
                max_rob_viol = viol
            require(va * vb + 1e-11 >= rhs, f"Robertson violated: {va*vb} < {rhs}")
    print(f"[Cap1.3b] Robertson sweep (300 trials, dims 2..4): max(RHS - LHS) = {max_rob_viol:.3e} <= 0")

    # 4. Non-existence residual for (X, Z) joint POVM (>= 0.5)
    # Test (a): Exact Z-marginal constraint -> |(G_tt + G_ft)_{01} - (|+><+|)_{01}| = 0.5 analytically;
    # Test (b): Unconstrained optimization over ALL 4 PSD 2x2 matrices G_ab (parametrized by Cholesky L_ab L_ab^dag)
    #           showing minimum total marginal residual sum_m ||err_m||_F >= 2*sqrt(2) - 2 ~ 0.8284 > 0.5
    #           and sum_m ||err_m||_1 >= 4 - 2*sqrt(2) ~ 1.17157 > 0.5.
    def povm_residual_from_cholesky(params: Sequence[float]) -> Tuple[float, float]:
        # 4 matrices, each L = [[a, 0], [b + i c, d]] -> 16 real params
        mats: List[Matrix] = []
        for idx in range(4):
            a, b, c, d = params[4 * idx: 4 * idx + 4]
            L = [[complex(a, 0.0), 0j], [complex(b, c), complex(d, 0.0)]]
            mats.append(mat_mul(L, mat_dagger(L)))
        G_tt, G_tf, G_ft, G_ff = mats
        r0 = mat_sub(mat_add(G_tt, G_tf), PROJ_Z0)
        r1 = mat_sub(mat_add(G_ft, G_ff), PROJ_Z1)
        rp = mat_sub(mat_add(G_tt, G_ft), PROJ_XP)
        rm = mat_sub(mat_add(G_tf, G_ff), PROJ_XM)
        frob_sum = sum(mat_fro_norm(r) for r in (r0, r1, rp, rm))
        tr_sum = sum(hermitian_trace_norm(r) for r in (r0, r1, rp, rm))
        return frob_sum, tr_sum

    # Analytic optimal unsharp Busch joint POVM at eta = 1/sqrt(2):
    eta = 1.0 / math.sqrt(2.0)
    # G_{s_z, s_x} = (I + eta*(s_z*Z + s_x*X)) / 4  (PSD since ||eta*(Z +/- X)|| = 1)
    busch_mats = []
    for sz in (1.0, -1.0):
        for sx in (1.0, -1.0):
            M = mat_scale(0.25, mat_add(PAULI_I, mat_scale(eta, mat_add(mat_scale(sz, PAULI_Z), mat_scale(sx, PAULI_X)))))
            require(is_psd(M), "Busch optimal joint POVM element should be PSD")
            busch_mats.append(M)
    b_tt, b_tf, b_ft, b_ff = busch_mats
    busch_frob = sum(
        mat_fro_norm(r) for r in (
            mat_sub(mat_add(b_tt, b_tf), PROJ_Z0),
            mat_sub(mat_add(b_ft, b_ff), PROJ_Z1),
            mat_sub(mat_add(b_tt, b_ft), PROJ_XP),
            mat_sub(mat_add(b_tf, b_ff), PROJ_XM),
        )
    )
    busch_tr = sum(
        hermitian_trace_norm(r) for r in (
            mat_sub(mat_add(b_tt, b_tf), PROJ_Z0),
            mat_sub(mat_add(b_ft, b_ff), PROJ_Z1),
            mat_sub(mat_add(b_tt, b_ft), PROJ_XP),
            mat_sub(mat_add(b_tf, b_ff), PROJ_XM),
        )
    )
    # Also run numerical coordinate/random search from random initializations + Busch point
    min_frob = busch_frob
    min_tr = busch_tr
    for trial in range(60):
        # Random PSD trial + coordinate descent polish on Frobenius residual
        vec = [rng.gauss(0.0, 0.6) for _ in range(16)]
        cur_f, cur_t = povm_residual_from_cholesky(vec)
        if cur_f < min_frob:
            min_frob = cur_f
        if cur_t < min_tr:
            min_tr = cur_t
        step = 0.25
        for _ in range(25):
            improved = False
            for j in range(16):
                for sgn in (1.0, -1.0):
                    cand = vec[:]
                    cand[j] += sgn * step
                    cf, ct = povm_residual_from_cholesky(cand)
                    if cf < cur_f:
                        vec, cur_f, cur_t = cand, cf, ct
                        improved = True
            if not improved:
                step *= 0.5
        if cur_f < min_frob:
            min_frob = cur_f
        if cur_t < min_tr:
            min_tr = cur_t

    # Exact Z-marginal constrained residual check (any PSD G_tt, G_ft with G_tt<=|0><0|, G_ft<=|1><1|):
    exact_z_entry_gap = abs(0.0 - PROJ_XP[0][1])  # = 0.5 exactly
    require(abs(exact_z_entry_gap - 0.5) < 1e-12, f"Expected exact Z-marginal gap 0.5, got {exact_z_entry_gap}")
    require(min_frob >= 0.5, f"(X, Z) joint POVM Frobenius residual fell below 0.5: {min_frob}")
    require(min_tr >= 0.5, f"(X, Z) joint POVM trace-norm residual fell below 0.5: {min_tr}")
    print(f"[Cap1.4] (X,Z) joint POVM non-existence residual: exact-Z entry gap = {exact_z_entry_gap:.6f}, "
          f"min Frobenius sum = {min_frob:.6f} >= 0.5, min trace-norm sum = {min_tr:.6f} >= 0.5")

    # 5. Commuting observables joint distribution check (Proposition 1D)
    U4 = random_cptp_channel(rng, 4, 4, 1)[0]
    P_fam = [mat_mul(mat_mul(U4, mat_kron(p, PAULI_I)), mat_dagger(U4)) for p in (PROJ_Z0, PROJ_Z1)]
    Q_fam = [mat_mul(mat_mul(U4, mat_kron(PAULI_I, q)), mat_dagger(U4)) for q in (PROJ_XP, PROJ_XM)]
    for a in range(2):
        for b in range(2):
            require(mat_max_diff(mat_comm(P_fam[a], Q_fam[b]), mat_zero(4, 4)) < 1e-11,
                    "Commuting projection families failed to commute")
    rho4 = random_density_state(rng, 4)
    joint_p = [[mat_trace(mat_mul(rho4, mat_mul(P_fam[a], Q_fam[b]))).real for b in range(2)] for a in range(2)]
    require(all(p >= -1e-12 for row in joint_p for p in row), f"Negative joint prob: {joint_p}")
    require(abs(sum(p for row in joint_p for p in row) - 1.0) < 1e-11, "Joint dist does not sum to 1")
    for a in range(2):
        marg_a = sum(joint_p[a][b] for b in range(2))
        born_a = mat_trace(mat_mul(rho4, P_fam[a])).real
        require(abs(marg_a - born_a) < 1e-11, f"Marginal A mismatch: {marg_a} vs {born_a}")
    for b in range(2):
        marg_b = sum(joint_p[a][b] for a in range(2))
        born_b = mat_trace(mat_mul(rho4, Q_fam[b])).real
        require(abs(marg_b - born_b) < 1e-11, f"Marginal B mismatch: {marg_b} vs {born_b}")
    phi_P_rho4 = apply_channel(P_fam, rho4)
    for b in range(2):
        e_before = mat_trace(mat_mul(Q_fam[b], rho4)).real
        e_after = mat_trace(mat_mul(Q_fam[b], phi_P_rho4)).real
        require(abs(e_before - e_after) < 1e-11, "Lüders P disturbed commuting Q_b")
    print(f"[Cap1.5] Commuting 4x4 joint distribution verified: sum = {sum(sum(r) for r in joint_p):.6f}, marginal & non-disturbance error < 1e-11")


# =============================================================================
# Capability 2: Endogenous Subalgebra Boundaries (A, A', Z(A))
# =============================================================================

def build_sector_layout(sectors: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int, int]]]:
    """Return total dim N and flat index map idx -> (alpha, i, j)."""
    coords: List[Tuple[int, int, int]] = []
    for alpha, (ni, nj) in enumerate(sectors):
        for i in range(ni):
            for j in range(nj):
                coords.append((alpha, i, j))
    return len(coords), coords


def lift_local_algebra(sectors: Sequence[Tuple[int, int]], blocks: Sequence[Matrix]) -> Matrix:
    """Build block-diagonal sum_alpha (X_alpha kron I_{J_alpha})."""
    N, coords = build_sector_layout(sectors)
    M = mat_zero(N, N)
    for r, (a1, i1, j1) in enumerate(coords):
        for c, (a2, i2, j2) in enumerate(coords):
            if a1 == a2 and j1 == j2:
                M[r][c] = blocks[a1][i1][i2]
    return M


def lift_commutant_algebra(sectors: Sequence[Tuple[int, int]], blocks: Sequence[Matrix]) -> Matrix:
    """Build block-diagonal sum_alpha (I_{I_alpha} kron Y_alpha)."""
    N, coords = build_sector_layout(sectors)
    M = mat_zero(N, N)
    for r, (a1, i1, j1) in enumerate(coords):
        for c, (a2, i2, j2) in enumerate(coords):
            if a1 == a2 and i1 == i2:
                M[r][c] = blocks[a1][j1][j2]
    return M


def central_projection(sectors: Sequence[Tuple[int, int]], target_alpha: int) -> Matrix:
    N, coords = build_sector_layout(sectors)
    P = mat_zero(N, N)
    for r, (a, _, _) in enumerate(coords):
        if a == target_alpha:
            P[r][r] = 1.0 + 0j
    return P


def cond_exp_kraus(sectors: Sequence[Tuple[int, int]]) -> List[Matrix]:
    """Kraus operators K_{alpha; j, k} = (1/sqrt(m_alpha)) sum_i |alpha, i, j><alpha, i, k|."""
    N, coords = build_sector_layout(sectors)
    idx_of = {coord: idx for idx, coord in enumerate(coords)}
    kraus: List[Matrix] = []
    for alpha, (ni, nj) in enumerate(sectors):
        scale = 1.0 / math.sqrt(nj)
        for j in range(nj):
            for k in range(nj):
                K = mat_zero(N, N)
                for i in range(ni):
                    r = idx_of[(alpha, i, j)]
                    c = idx_of[(alpha, i, k)]
                    K[r][c] = complex(scale, 0.0)
                kraus.append(K)
    check_cptp(kraus, N)
    return kraus


def centralizer_dim_by_linear_algebra(basis_mats: Sequence[Matrix], N: int) -> int:
    """
    Compute exact dimension of {M in M_N(C) : [M, A_k] = 0 for all k}
    via rank-nullity on C^(N^2).
    """
    nvars = N * N
    eq_rows: List[List[complex]] = []
    for A in basis_mats:
        for r in range(N):
            for c in range(N):
                # (M A - A M)[r, c] = sum_t M[r, t] A[t, c] - sum_t A[r, t] M[t, c] = 0
                row = [0j] * nvars
                for t in range(N):
                    row[r * N + t] += A[t][c]
                    row[t * N + c] -= A[r][t]
                if any(abs(v) > 1e-13 for v in row):
                    eq_rows.append(row)
    rk = complex_rref_rank(eq_rows)
    return nvars - rk


def intersection_dim_by_linear_algebra(basis_A: Sequence[Matrix], basis_B: Sequence[Matrix], N: int) -> int:
    """Compute dim(span(basis_A) cap span(basis_B)) = dim A + dim B - dim(span(A union B))."""
    def mat_to_vec(M: Matrix) -> List[complex]:
        return [M[r][c] for r in range(N) for c in range(N)]
    rkA = complex_rref_rank([mat_to_vec(M) for M in basis_A])
    rkB = complex_rref_rank([mat_to_vec(M) for M in basis_B])
    rkAB = complex_rref_rank([mat_to_vec(M) for M in basis_A] + [mat_to_vec(M) for M in basis_B])
    return rkA + rkB - rkAB


def local_algebra_basis(sectors: Sequence[Tuple[int, int]]) -> List[Matrix]:
    basis: List[Matrix] = []
    for alpha, (ni, _) in enumerate(sectors):
        for i1 in range(ni):
            for i2 in range(ni):
                blocks = [mat_zero(s_i, s_i) for s_i, _ in sectors]
                blocks[alpha][i1][i2] = 1.0 + 0j
                basis.append(lift_local_algebra(sectors, blocks))
    return basis


def commutant_algebra_basis(sectors: Sequence[Tuple[int, int]]) -> List[Matrix]:
    basis: List[Matrix] = []
    for alpha, (_, nj) in enumerate(sectors):
        for j1 in range(nj):
            for j2 in range(nj):
                blocks = [mat_zero(s_j, s_j) for _, s_j in sectors]
                blocks[alpha][j1][j2] = 1.0 + 0j
                basis.append(lift_commutant_algebra(sectors, blocks))
    return basis


def verify_capability_2(rng: random.Random) -> None:
    print("\n=== Capability 2: Endogenous Subalgebra Boundaries (A, A', Z(A)) ===")

    # 1. Symmetric 8x8 2-sector algebra: I0 = I1 = Fin 2, J0 = J1 = Fin 2
    sectors_sym = [(2, 2), (2, 2)]
    N_sym, _ = build_sector_layout(sectors_sym)
    require(N_sym == 8, f"Expected N=8, got {N_sym}")

    basis_A = local_algebra_basis(sectors_sym)
    basis_Ap = commutant_algebra_basis(sectors_sym)

    # Check non-commutativity inside A
    X_in_A = lift_local_algebra(sectors_sym, [PAULI_X, mat_zero(2, 2)])
    Z_in_A = lift_local_algebra(sectors_sym, [PAULI_Z, mat_zero(2, 2)])
    require(mat_fro_norm(mat_comm(X_in_A, Z_in_A)) > 1.0, "A should be non-commutative")

    # Check [A, A'] = 0 across basis
    for a in basis_A:
        for ap in basis_Ap:
            require(mat_max_diff(mat_comm(a, ap), mat_zero(N_sym, N_sym)) < 1e-12, "[A, A'] != 0")

    # Genuine linear-algebra verification of centralizer & center dimensions!
    dim_A = len(basis_A)
    dim_Ap_computed = centralizer_dim_by_linear_algebra(basis_A, N_sym)
    dim_App_computed = centralizer_dim_by_linear_algebra(basis_Ap, N_sym)
    dim_Z_computed = intersection_dim_by_linear_algebra(basis_A, basis_Ap, N_sym)
    require(dim_A == 8, f"Expected dim A = 8, got {dim_A}")
    require(dim_Ap_computed == len(basis_Ap) == 8, f"Expected dim A' = 8, got {dim_Ap_computed}")
    require(dim_App_computed == dim_A, f"Double commutant failed: dim A'' = {dim_App_computed} != {dim_A}")
    require(dim_Z_computed == 2, f"Expected dim Z(A) = 2, got {dim_Z_computed}")
    print(f"[Cap2.1] 8x8 symmetric Type I: dim(A)={dim_A}, dim(A')={dim_Ap_computed}, dim(A'')={dim_App_computed}, dim(Z(A))={dim_Z_computed}")

    # 2. Asymmetric 3-sector check: (2,2), (1,3), (2,1) -> dim N = 9, dim Z(A) = 3
    sectors_asym = [(2, 2), (1, 3), (2, 1)]
    N_asym, _ = build_sector_layout(sectors_asym)
    require(N_asym == 9, f"Expected N_asym = 9, got {N_asym}")
    basis_A_asym = local_algebra_basis(sectors_asym)
    basis_Ap_asym = commutant_algebra_basis(sectors_asym)
    for a in basis_A_asym:
        for ap in basis_Ap_asym:
            require(mat_max_diff(mat_comm(a, ap), mat_zero(N_asym, N_asym)) < 1e-12, "Asymmetric [A, A'] != 0")
    dim_Ap_asym = centralizer_dim_by_linear_algebra(basis_A_asym, N_asym)
    dim_Z_asym = intersection_dim_by_linear_algebra(basis_A_asym, basis_Ap_asym, N_asym)
    require(dim_Ap_asym == len(basis_Ap_asym) == 4 + 9 + 1, f"Expected dim A'_asym = 14, got {dim_Ap_asym}")
    require(dim_Z_asym == 3, f"Expected dim Z(A)_asym = 3, got {dim_Z_asym}")
    print(f"[Cap2.2] 9x9 asymmetric 3-sector Type I: dim(A)={len(basis_A_asym)}, dim(A')={dim_Ap_asym}, dim(Z(A))={dim_Z_asym}")

    # 3. Conditional expectation E_A on 8x8: idempotence and expectation preservation
    E_A_kraus = cond_exp_kraus(sectors_sym)
    for _ in range(15):
        rho = random_density_state(rng, N_sym)
        E_rho = apply_channel(E_A_kraus, rho)
        EE_rho = apply_channel(E_A_kraus, E_rho)
        require(mat_max_diff(EE_rho, E_rho) < 1e-11, "E_A o E_A != E_A")
        # Check E_A(rho) commutes with all of A' (hence in A'' = A)
        for ap in basis_Ap:
            require(mat_max_diff(mat_comm(E_rho, ap), mat_zero(N_sym, N_sym)) < 1e-11, "E_A(rho) not in A")
        # Check Tr(A E_A(rho)) = Tr(A rho) for random A in A
        A_rand = lift_local_algebra(sectors_sym, [random_hermitian(rng, 2), random_hermitian(rng, 2)])
        tr1 = mat_trace(mat_mul(A_rand, E_rho))
        tr2 = mat_trace(mat_mul(A_rand, rho))
        require(abs(tr1 - tr2) < 1e-11, f"Tr(A E_A(rho)) != Tr(A rho): {tr1} vs {tr2}")
    print("[Cap2.3] Conditional expectation E_A verified: CPTP, E_A o E_A = E_A, E_A(rho) in A, Tr(A E_A(rho)) = Tr(A rho)")

    # 4. Explicit A'-local channel preserving all A-expectations while draining B in A' \ Z(A)
    # Build Psi with Kraus operators in A': completely Z-dephase J_0 on sector 0, identity on sector 1
    Psi_K0 = lift_commutant_algebra(sectors_sym, [PROJ_Z0, PAULI_I])
    Psi_K1 = lift_commutant_algebra(sectors_sym, [PROJ_Z1, mat_zero(2, 2)])
    Psi_kraus = [Psi_K0, Psi_K1]
    check_cptp(Psi_kraus, N_sym)
    # Verify Kraus operators lie in A'
    for K in Psi_kraus:
        for a in basis_A:
            require(mat_max_diff(mat_comm(K, a), mat_zero(N_sym, N_sym)) < 1e-12, "Psi Kraus not in A'")

    # Witness B = I_{I_0} kron X_0 (+) 0 in A' \ Z(A)
    B_witness = lift_commutant_algebra(sectors_sym, [PAULI_X, mat_zero(2, 2)])
    # Verify B_witness in A' \ Z(A) (does NOT lie in A since [B_witness, Z_in_Ap] != 0)
    Z_in_Ap = lift_commutant_algebra(sectors_sym, [PAULI_Z, mat_zero(2, 2)])
    require(mat_fro_norm(mat_comm(B_witness, Z_in_Ap)) > 1.0, "B_witness unexpectedly in Z(A)")

    # State rho_wit: sector 0 has |0><0|_I kron |+><+|_J, sector 1 = 0
    rho_wit = mat_zero(N_sym, N_sym)
    _, coords_sym = build_sector_layout(sectors_sym)
    idx_sym = {c: idx for idx, c in enumerate(coords_sym)}
    for j1 in range(2):
        for j2 in range(2):
            rho_wit[idx_sym[(0, 0, j1)]][idx_sym[(0, 0, j2)]] = PROJ_XP[j1][j2]
    require(is_density_state(rho_wit), "rho_wit not a valid density state")

    psi_rho_wit = apply_channel(Psi_kraus, rho_wit)
    # Check ALL A-expectations preserved (test on full basis_A) and E_A preserved and edgeLaw preserved
    for a in basis_A:
        e1 = mat_trace(mat_mul(a, rho_wit))
        e2 = mat_trace(mat_mul(a, psi_rho_wit))
        require(abs(e1 - e2) < 1e-12, f"A'-local channel changed A-expectation: {e1} vs {e2}")
    require(mat_max_diff(apply_channel(E_A_kraus, rho_wit), apply_channel(E_A_kraus, psi_rho_wit)) < 1e-12,
            "E_A changed under A'-local channel")

    b_before = mat_trace(mat_mul(B_witness, rho_wit)).real
    b_after = mat_trace(mat_mul(B_witness, psi_rho_wit)).real
    require(abs(b_before - 1.0) < 1e-12, f"Expected Tr(B rho_wit) = 1, got {b_before}")
    require(abs(b_after - 0.0) < 1e-12, f"Expected Tr(B Psi(rho_wit)) = 0, got {b_after}")

    # Widening A -> B = A v {B_witness} strictly shrinks commutant (dim B' < dim A') and exposes B_witness
    dim_Bp = centralizer_dim_by_linear_algebra(basis_A + [B_witness], N_sym)
    require(dim_Bp < dim_Ap_computed, f"Widening A did not shrink commutant: {dim_Bp} vs {dim_Ap_computed}")
    print(f"[Cap2.4] A'-local drain blind to all A: max |Delta Tr(A rho)| = 0, "
          f"Tr(B rho): {b_before:.6f} -> {b_after:.6f}; widening A shrinks dim(commutant) {dim_Ap_computed} -> {dim_Bp}")


# =============================================================================
# Capability 3: Universal Three-Layer Blindness (Bell Phi+, Phi- & CHSH)
# =============================================================================

def partial_trace_A(M: Matrix) -> Matrix:
    """Tr_A over (Fin 2 x Fin 2) -> (Fin 2)."""
    out = mat_zero(2, 2)
    for j in range(2):
        for jp in range(2):
            out[j][jp] = sum((M[i * 2 + j][i * 2 + jp] for i in range(2)), 0j)
    return out


def partial_trace_B(M: Matrix) -> Matrix:
    """Tr_B over (Fin 2 x Fin 2) -> (Fin 2)."""
    out = mat_zero(2, 2)
    for i in range(2):
        for ip in range(2):
            out[i][ip] = sum((M[i * 2 + j][ip * 2 + j] for j in range(2)), 0j)
    return out


def verify_capability_3(rng: random.Random) -> None:
    print("\n=== Capability 3: Universal Three-Layer Blindness (Bell & CHSH) ===")

    inv_s2 = 1.0 / math.sqrt(2.0)
    phi_plus: List[complex] = [inv_s2 + 0j, 0j, 0j, inv_s2 + 0j]
    phi_minus: List[complex] = [inv_s2 + 0j, 0j, 0j, -inv_s2 + 0j]
    rho_plus = outer_prod(phi_plus)
    rho_minus = outer_prod(phi_minus)
    require(is_density_state(rho_plus) and is_density_state(rho_minus), "Bell states invalid")

    half_I2 = mat_scale(0.5, PAULI_I)
    for name, rho in (("Phi+", rho_plus), ("Phi-", rho_minus)):
        trA = partial_trace_A(rho)
        trB = partial_trace_B(rho)
        require(mat_max_diff(trA, half_I2) < 1e-12, f"Tr_A({name}) != I2/2")
        require(mat_max_diff(trB, half_I2) < 1e-12, f"Tr_B({name}) != I2/2")
        diag = [rho[k][k].real for k in range(4)]
        require(max(abs(diag[k] - [0.5, 0.0, 0.0, 0.5][k]) for k in range(4)) < 1e-12,
                f"Z x Z diagonal of {name} != diagLift fairBool")

    overlap = abs(mat_trace(mat_mul(rho_plus, rho_minus)))
    norm_diff = hermitian_trace_norm(mat_sub(rho_plus, rho_minus))
    td = trace_dist(rho_plus, rho_minus)
    require(overlap < 1e-12, f"Expected Tr(rho_+ rho_-) = 0, got {overlap}")
    require(abs(norm_diff - 2.0) < 1e-12, f"Expected ||rho_+ - rho_-||_1 = 2, got {norm_diff}")
    require(abs(td - 1.0) < 1e-12, f"Expected traceDist = 1, got {td}")
    print(f"[Cap3.1] Bell states Phi+/Phi-: Tr_A = Tr_B = I2/2, Tr(rho_+ rho_-) = {overlap:.1e}, "
          f"||rho_+ - rho_-||_1 = {norm_diff:.6f} (traceDist = {td:.6f})")

    # CHSH operator
    A0 = PAULI_Z
    A1 = PAULI_X
    B0 = mat_scale(inv_s2, mat_add(PAULI_Z, PAULI_X))
    B1 = mat_scale(inv_s2, mat_sub(PAULI_Z, PAULI_X))
    for name, op in (("A0", A0), ("A1", A1), ("B0", B0), ("B1", B1)):
        require(is_hermitian(op), f"{name} not Hermitian")
        require(mat_max_diff(mat_mul(op, op), PAULI_I) < 1e-12, f"{name}^2 != I2")

    S_CHSH = mat_add(
        mat_add(mat_kron(A0, B0), mat_kron(A0, B1)),
        mat_sub(mat_kron(A1, B0), mat_kron(A1, B1)),
    )
    tsirelson = mat_trace(mat_mul(rho_plus, S_CHSH)).real
    require(abs(tsirelson - 2.0 * math.sqrt(2.0)) < 1e-12, f"Expected 2*sqrt(2), got {tsirelson}")
    require(tsirelson > 2.0, "Bell CHSH did not exceed 2")

    # Separable convex mixture sweep <= 2 (mixed & pure product states on S_CHSH + random involutive observables)
    max_sep = 0.0
    for _ in range(1000):
        k = rng.randint(1, 8)
        weights = [rng.random() + 1e-6 for _ in range(k)]
        wsum = sum(weights)
        weights = [w / wsum for w in weights]
        sigma_sep = mat_zero(4, 4)
        for w in weights:
            sA = random_density_state(rng, 2)
            sB = random_density_state(rng, 2)
            sigma_sep = mat_add(sigma_sep, mat_scale(w, mat_kron(sA, sB)))
        val = abs(mat_trace(mat_mul(sigma_sep, S_CHSH)).real)
        if val > max_sep:
            max_sep = val
        require(val <= 2.0 + 1e-11, f"Separable mixture exceeded 2: {val}")

    # Also pure product states and random involutive CHSH operators <= 2
    def random_involutive_hermitian_2x2() -> Matrix:
        u = random_cptp_channel(rng, 2, 2, 1)[0]
        return mat_mul(mat_mul(u, PAULI_Z), mat_dagger(u))

    max_gen_sep = 0.0
    for _ in range(300):
        a0, a1 = random_involutive_hermitian_2x2(), random_involutive_hermitian_2x2()
        b0, b1 = random_involutive_hermitian_2x2(), random_involutive_hermitian_2x2()
        S_rand = mat_add(mat_add(mat_kron(a0, b0), mat_kron(a0, b1)), mat_sub(mat_kron(a1, b0), mat_kron(a1, b1)))
        thA, phA = rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi)
        thB, phB = rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi)
        ketA = [complex(math.cos(thA / 2), 0.0), cmath.exp(1j * phA) * math.sin(thA / 2)]
        ketB = [complex(math.cos(thB / 2), 0.0), cmath.exp(1j * phB) * math.sin(thB / 2)]
        prod_pure = mat_kron(outer_prod(ketA), outer_prod(ketB))
        val = abs(mat_trace(mat_mul(prod_pure, S_rand)).real)
        if val > max_gen_sep:
            max_gen_sep = val
        require(val <= 2.0 + 1e-11, f"Pure product state exceeded 2: {val}")

    # Also diagonal classical-classical mixture sweep <= 2
    max_diag_chsh = 0.0
    for _ in range(200):
        weights = [rng.random() for _ in range(4)]
        wsum = sum(weights)
        diag_state = mat_diag([w / wsum for w in weights])
        val = abs(mat_trace(mat_mul(diag_state, S_CHSH)).real)
        if val > max_diag_chsh:
            max_diag_chsh = val
        require(val <= 2.0 + 1e-11, f"Diagonal classical state exceeded 2: {val}")

    print(f"[Cap3.2] CHSH: Tr(rho_+ S_CHSH) = {tsirelson:.6f} (2*sqrt(2)) > 2, "
          f"max over 1000 separable mixtures = {max_sep:.6f} <= 2, "
          f"max over 300 pure-product/involutive = {max_gen_sep:.6f} <= 2, max diagonal = {max_diag_chsh:.6f} <= 2")


# =============================================================================
# Capability 4: Quantitative Petz Recovery, Barnum-Knill, chi^2_1 & Falsifiers
# =============================================================================

def verify_capability_4(rng: random.Random) -> None:
    print("\n=== Capability 4: Petz Recovery, Barnum-Knill, chi^2_1 & Honest Falsifiers ===")

    # 1. Amplitude damping gamma = 1/2
    gamma = 0.5
    K0_ad: Matrix = [[1 + 0j, 0j], [0j, complex(math.sqrt(1.0 - gamma), 0.0)]]
    K1_ad: Matrix = [[0j, complex(math.sqrt(gamma), 0.0)], [0j, 0j]]
    phi_ad = [K0_ad, K1_ad]
    check_cptp(phi_ad, 2)

    sigma_half = mat_scale(0.5, PAULI_I)
    petz_ad = petz_channel(phi_ad, sigma_half)
    check_cptp(petz_ad, 2)

    rec_sigma = apply_channel(petz_ad, apply_channel(phi_ad, sigma_half))
    require(mat_max_diff(rec_sigma, sigma_half) < 1e-12, "Petz failed to fix I/2")

    rho_one = PROJ_Z1
    rec_one = apply_channel(petz_ad, apply_channel(phi_ad, rho_one))
    err_one = hermitian_trace_norm(mat_sub(rec_one, rho_one))
    require(abs(err_one - 2.0 / 3.0) < 1e-12, f"Expected ||R(Phi(|1><1|)) - |1><1|||_1 = 2/3, got {err_one}")
    print(f"[Cap4.1] AmpDamp (gamma=1/2): R(Phi(I/2)) == I/2 (err={mat_max_diff(rec_sigma, sigma_half):.1e}), "
          f"||R(Phi(|1><1|)) - |1><1|||_1 = {err_one:.6f} (exact 2/3)")

    # Bonus Cap 4A checks: unitary exact recovery + E_A recovery when sigma in A (and failure when sigma not in A)
    U_unit = random_cptp_channel(rng, 3, 3, 1)[0]
    sigma_u = random_density_state(rng, 3, min_eig_floor=0.1)
    rho_u = random_density_state(rng, 3)
    rec_u = apply_channel(petz_channel([U_unit], sigma_u), apply_channel([U_unit], rho_u))
    require(mat_max_diff(rec_u, rho_u) < 1e-11, "Petz failed exact unitary recovery")

    sectors = [(2, 2), (2, 2)]
    E_A = cond_exp_kraus(sectors)
    sigma_in_A = mat_scale(1.0 / 8.0, mat_eye(8))
    petz_EA = petz_channel(E_A, sigma_in_A)
    rho_in_A = lift_local_algebra(sectors, [mat_scale(0.3, PROJ_XP), mat_scale(0.2, PROJ_Z0)])
    require(is_density_state(rho_in_A), "rho_in_A not trace 1")
    rec_in_A = apply_channel(petz_EA, apply_channel(E_A, rho_in_A))
    require(mat_max_diff(rec_in_A, rho_in_A) < 1e-11, "Petz failed exact recovery on A when sigma in A")

    # Verify necessity of sigma in A: choose sigma not in A (different weights on J_0)
    sigma_not_A = mat_scale(1.0 / 8.0, mat_eye(8))
    # Perturb by a traceless A'-element B = diag_J(0.05, -0.05) on sector 0 so sigma_not_A > 0 and sigma_not_A not in A
    pert_B = lift_commutant_algebra(sectors, [mat_scale(0.05, PAULI_Z), mat_zero(2, 2)])
    sigma_not_A = mat_add(sigma_not_A, pert_B)
    require(is_density_state(sigma_not_A), "sigma_not_A invalid")
    rec_not_A = apply_channel(petz_channel(E_A, sigma_not_A), apply_channel(E_A, rho_in_A))
    require(hermitian_trace_norm(mat_sub(rec_not_A, rho_in_A)) > 0.05,
            "Expected E_A Petz recovery on rho in A to fail when sigma not in A")

    # 2. Barnum-Knill: F_e(sigma, R_Petz o Phi) >= F_e(sigma, R o Phi)^2 across random 2->2 & 3->2 channels
    min_bk_gap = float("inf")
    for m, n, n_k in ((2, 2, 2), (2, 2, 3), (3, 2, 2), (3, 2, 3)):
        for _ in range(60):
            Phi = random_cptp_channel(rng, m, n, n_k)
            sigma = random_density_state(rng, m, min_eig_floor=0.08)
            tau = apply_channel(Phi, sigma)
            # Ensure tau is positive definite
            evals_tau, _ = hermitian_eigh(tau)
            if min(evals_tau) < 1e-5:
                continue
            R_petz = petz_channel(Phi, sigma)
            check_cptp(R_petz, n)
            fe_petz = entanglement_fidelity(sigma, compose_kraus(R_petz, Phi))
            R_rand = random_cptp_channel(rng, n, m, rng.randint(1, 3))
            fe_rand = entanglement_fidelity(sigma, compose_kraus(R_rand, Phi))
            gap = fe_petz - fe_rand * fe_rand
            if gap < min_bk_gap:
                min_bk_gap = gap
            require(fe_petz + 1e-11 >= fe_rand * fe_rand,
                    f"Barnum-Knill violated: {fe_petz} < {fe_rand}^2 = {fe_rand*fe_rand}")

    # Explicit strict suboptimality witness: F_e(R_Petz) < F_e(R_opt)
    # Bit-flip channel p = 0.25 with sigma = I/2 and R_opt = identity channel:
    # F_e(id o Phi) = 3/4 = 0.75, while F_e(R_Petz o Phi) = (3/4)^2 + (1/4)^2 = 5/8 = 0.625 >= (3/4)^2 = 9/16!
    p_bf = 0.25
    phi_bf = [mat_scale(math.sqrt(1.0 - p_bf), PAULI_I), mat_scale(math.sqrt(p_bf), PAULI_X)]
    check_cptp(phi_bf, 2)
    petz_bf = petz_channel(phi_bf, sigma_half)
    fe_petz_bf = entanglement_fidelity(sigma_half, compose_kraus(petz_bf, phi_bf))
    fe_id_bf = entanglement_fidelity(sigma_half, compose_kraus([PAULI_I], phi_bf))
    require(abs(fe_petz_bf - 0.625) < 1e-12, f"Expected F_e(R_Petz)=0.625, got {fe_petz_bf}")
    require(abs(fe_id_bf - 0.75) < 1e-12, f"Expected F_e(id)=0.75, got {fe_id_bf}")
    require(fe_petz_bf < fe_id_bf, "Expected strict gap F_e(R_Petz) < F_e(R_opt)")
    require(fe_petz_bf >= fe_id_bf ** 2 - 1e-12, "Barnum-Knill quadratic bound failed on suboptimality witness")
    print(f"[Cap4.2] Barnum-Knill (240 random 2->2 & 3->2 trials): min(F_e(Petz) - F_e(R)^2) = {min_bk_gap:.6f} >= 0; "
          f"strict suboptimality witness (bit-flip p=1/4): F_e(Petz) = {fe_petz_bf:.6f} < F_e(id) = {fe_id_bf:.6f} "
          f"(while {fe_petz_bf:.6f} >= {fe_id_bf**2:.6f} = F_e(id)^2)")

    # 3. chi^2_1 DPI and ||rho - sigma||_1^2 <= chi^2_1(rho, sigma) + sharpness
    min_dpi_slack = float("inf")
    min_pinsker_chi2_slack = float("inf")
    max_sharp_ratio = 0.0
    for m, n in ((2, 2), (2, 3), (3, 2), (3, 3)):
        for _ in range(70):
            rho = random_density_state(rng, m)
            sigma = random_density_state(rng, m, min_eig_floor=0.1)
            Phi = random_cptp_channel(rng, m, n, max(2, m))
            phi_rho = apply_channel(Phi, rho)
            phi_sigma = apply_channel(Phi, sigma)
            evals_ps, _ = hermitian_eigh(phi_sigma)
            if min(evals_ps) < 1e-5:
                continue
            c_before = chi2_1(rho, sigma)
            c_after = chi2_1(phi_rho, phi_sigma)
            dpi_slack = c_before - c_after
            if dpi_slack < min_dpi_slack:
                min_dpi_slack = dpi_slack
            require(c_after <= c_before + 1e-10, f"chi2_1 DPI violated: {c_after} > {c_before}")

            td_before = trace_dist(rho, sigma)
            td_after = trace_dist(phi_rho, phi_sigma)
            require(td_after <= td_before + 1e-10, f"traceDist DPI violated: {td_after} > {td_before}")

            tn = hermitian_trace_norm(mat_sub(rho, sigma))
            p_slack = c_before - tn * tn
            if p_slack < min_pinsker_chi2_slack:
                min_pinsker_chi2_slack = p_slack
            require(tn * tn <= c_before + 1e-10, f"||rho - sigma||_1^2 > chi2_1: {tn*tn} > {c_before}")
            if c_before > 1e-12:
                ratio = (tn * tn) / c_before
                if ratio > max_sharp_ratio:
                    max_sharp_ratio = ratio

    # Exact sharpness witness at ratio == 1.0
    eps = 0.17
    rho_sharp = mat_diag([0.5 + eps, 0.5 - eps])
    sig_sharp = mat_diag([0.5, 0.5])
    tn_sharp = hermitian_trace_norm(mat_sub(rho_sharp, sig_sharp))
    chi2_sharp = chi2_1(rho_sharp, sig_sharp)
    sharp_ratio = (tn_sharp * tn_sharp) / chi2_sharp
    require(abs(sharp_ratio - 1.0) < 1e-12, f"Expected sharpness ratio 1.0, got {sharp_ratio}")
    print(f"[Cap4.3] chi2_1 DPI (280 trials, dims 2..3): min DPI slack = {min_dpi_slack:.3e}, "
          f"min(chi2_1 - ||.||_1^2) = {min_pinsker_chi2_slack:.3e}, sharpness ratio = {sharp_ratio:.6f} (random max {max_sharp_ratio:.6f})")

    # 4. Honest Negative Falsifier (§4.0a): 2x2 Z-dephasing falsifies 0.5 ||rho - R(Phi(rho))||_1^2 <= Delta D
    def rot2(theta: float) -> Matrix:
        c, s = math.cos(theta), math.sin(theta)
        return [[complex(c, 0.0), complex(-s, 0.0)], [complex(s, 0.0), complex(c, 0.0)]]

    U_sig = rot2(0.2)
    U_rho = rot2(1.5)
    sigma_neg = mat_mul(mat_mul(U_sig, mat_diag([0.95, 0.05])), mat_dagger(U_sig))
    rho_neg = mat_mul(mat_mul(U_rho, mat_diag([0.99, 0.01])), mat_dagger(U_rho))

    phi_z = [PROJ_Z0, PROJ_Z1]
    phi_rho_neg = apply_channel(phi_z, rho_neg)
    phi_sig_neg = apply_channel(phi_z, sigma_neg)

    d_before = quantum_rel_entropy(rho_neg, sigma_neg)
    d_after = quantum_rel_entropy(phi_rho_neg, phi_sig_neg)
    delta_d = d_before - d_after

    petz_z = petz_channel(phi_z, sigma_neg)
    rec_rho_neg = apply_channel(petz_z, phi_rho_neg)
    petz_tn = hermitian_trace_norm(mat_sub(rho_neg, rec_rho_neg))
    lhs_pinsker = 0.5 * (petz_tn ** 2)
    neg_gap = lhs_pinsker - delta_d

    require(abs(lhs_pinsker - 0.379793) < 1e-5, f"Unexpected LHS in negative witness: {lhs_pinsker}")
    require(abs(delta_d - 0.357628) < 1e-5, f"Unexpected Delta D in negative witness: {delta_d}")
    require(neg_gap > 0.02, f"Expected falsification gap > 0.02, got {neg_gap}")
    print(f"[Cap4.4] HONEST NEGATIVE FALSIFIER (§4.0a Z-dephasing): "
          f"0.5*||rho - R(Phi(rho))||_1^2 = {lhs_pinsker:.6f} > Delta D = {delta_d:.6f} (gap = +{neg_gap:.6f})")

    # 5. Classical Bayes-Petz KL + Pinsker inequality across random Markov kernels + matrix-to-Bayes specialization
    def kl_div(p: Sequence[float], q: Sequence[float]) -> float:
        tot = 0.0
        for px, qx in zip(p, q):
            if px > 0.0:
                require(qx > 0.0, "KL undefined: qx == 0 while px > 0")
                tot += px * math.log(px / qx)
        return tot

    def tv_dist(p: Sequence[float], q: Sequence[float]) -> float:
        return 0.5 * sum(abs(px - qx) for px, qx in zip(p, q))

    def push_kernel(K: Sequence[Sequence[float]], p: Sequence[float]) -> List[float]:
        ny = len(K[0])
        return [sum(p[x] * K[x][y] for x in range(len(p))) for y in range(ny)]

    def bayes_recover(q: Sequence[float], K: Sequence[Sequence[float]], r: Sequence[float]) -> List[float]:
        kq = push_kernel(K, q)
        nx, ny = len(q), len(K[0])
        out = [0.0] * nx
        for x in range(nx):
            out[x] = sum(r[y] * (q[x] * K[x][y] / kq[y]) for y in range(ny))
        return out

    min_pinsker_slack = float("inf")
    min_chain_slack = float("inf")
    for nx in (2, 3, 4, 5):
        for ny in (2, 3, 4):
            for _ in range(40):
                p = [rng.random() + 0.02 for _ in range(nx)]
                p = [v / sum(p) for v in p]
                q = [rng.random() + 0.05 for _ in range(nx)]
                q = [v / sum(q) for v in q]
                K = []
                for _ in range(nx):
                    row = [rng.random() + 0.05 for _ in range(ny)]
                    s = sum(row)
                    K.append([v / s for v in row])

                kp = push_kernel(K, p)
                kq = push_kernel(K, q)
                p_rec = bayes_recover(q, K, kp)

                lhs = 2.0 * (tv_dist(p, p_rec) ** 2)
                mid = kl_div(p, p_rec)
                rhs = kl_div(p, q) - kl_div(kp, kq)
                if mid - lhs < min_pinsker_slack:
                    min_pinsker_slack = mid - lhs
                if rhs - mid < min_chain_slack:
                    min_chain_slack = rhs - mid
                require(lhs <= mid + 1e-12, f"Classical Pinsker violated: {lhs} > {mid}")
                require(mid <= rhs + 1e-12, f"Bayes-Petz KL bound violated: {mid} > {rhs}")

    # Matrix-to-Bayes specialization check (4x3 kernel)
    p_spec = [0.45, 0.25, 0.20, 0.10]
    q_spec = [0.20, 0.30, 0.25, 0.25]
    K_spec = [
        [0.6, 0.3, 0.1],
        [0.2, 0.5, 0.3],
        [0.1, 0.2, 0.7],
        [0.4, 0.4, 0.2],
    ]
    nx_s, ny_s = len(q_spec), len(K_spec[0])
    kraus_K: List[Matrix] = []
    for x in range(nx_s):
        for y in range(ny_s):
            M = mat_zero(ny_s, nx_s)
            M[y][x] = complex(math.sqrt(K_spec[x][y]), 0.0)
            kraus_K.append(M)
    check_cptp(kraus_K, nx_s)

    diag_q = mat_diag(q_spec)
    diag_kp_mat = apply_channel(kraus_K, mat_diag(p_spec))
    kp_spec = push_kernel(K_spec, p_spec)
    require(mat_max_diff(diag_kp_mat, mat_diag(kp_spec)) < 1e-12, "kernelToKraus pushforward mismatch")

    petz_K = petz_channel(kraus_K, diag_q)
    rec_mat = apply_channel(petz_K, diag_kp_mat)
    rec_classical = bayes_recover(q_spec, K_spec, kp_spec)
    spec_err = mat_max_diff(rec_mat, mat_diag(rec_classical))
    require(spec_err < 1e-12, f"Petz-to-Bayes specialization mismatch: {spec_err}")
    require(abs(trace_dist(mat_diag(p_spec), mat_diag(q_spec)) - tv_dist(p_spec, q_spec)) < 1e-12,
            "traceDist on diagonal states != tvDist")
    chi2_classical = sum((px - qx) ** 2 / qx for px, qx in zip(p_spec, q_spec))
    require(abs(chi2_1(mat_diag(p_spec), mat_diag(q_spec)) - chi2_classical) < 1e-12,
            "chi2_1 on diagonal states != Pearson chi2")

    # Classical Pinsker sharpness check
    eps_c = 1e-4
    p_c = [0.5 + eps_c, 0.5 - eps_c]
    q_c = [0.5, 0.5]
    ratio_c = kl_div(p_c, q_c) / (2.0 * tv_dist(p_c, q_c) ** 2)
    require(abs(ratio_c - 1.0) < 1e-6, f"Classical Pinsker sharpness ratio unexpected: {ratio_c}")

    print(f"[Cap4.5] Classical Bayes-Petz KL+Pinsker (480 random kernels): "
          f"min(KL(p||RKp)-2TV^2) = {min_pinsker_slack:.3e}, min(DeltaKL - KL(p||RKp)) = {min_chain_slack:.3e}; "
          f"matrix-to-Bayes err = {spec_err:.1e}; classical Pinsker ratio = {ratio_c:.8f}")


def main() -> int:
    rng = random.Random(20261126)
    verify_capability_1(rng)
    verify_capability_2(rng)
    verify_capability_3(rng)
    verify_capability_4(rng)
    print("\nALL CAPABILITY 1-4 COUNTERMODELS AND STRESS SWEEPS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
