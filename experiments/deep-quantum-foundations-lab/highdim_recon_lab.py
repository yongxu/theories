#!/usr/bin/env python3
"""CFP7 Pillar 2 Laboratory: High-Dimensional Quantum Reconstruction & Local-Tomography Selection.

Pure-stdlib, `python3 -B -O` safe (zero bare `assert` statements) numerical/exact
laboratory accompanying `QuantumDeepFoundations.HighDimQuantumReconstruction`:
1. Exact Jordan/GPT tomographic dimension law `K_r(d) = d + r * d * (d - 1) // 2`
   and gap `K_r(d1 * d2) - K_r(d1) * K_r(d2)` across `d1, d2 in 2..12` and `r in 1..6`.
2. Explicit 2-qubit real-vs-complex tomography blindness simulation (`Y ⊗ Y` hidden
   correlation parameter invisible to all 16 - 7 = 9 real local correlators).
3. Generalized Gell-Mann Bloch representation & purity bounds `Tr(rho^2) in [1/d, 1]`
   for `d = 3, 4`, Kronecker purity multiplicativity, Busch POVM Born reconstruction,
   and `d = 2` non-Born projector valuation counterexample check.
"""
from __future__ import annotations

import cmath
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

Matrix = list[list[complex]]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


# ---------------------------------------------------------------------------
# 1. Exact Jordan/GPT Tomographic Dimension & Local-Tomography Gap
# ---------------------------------------------------------------------------


def tomo_dim(r: int, d: int) -> int:
    """Algebraic Jordan/GPT tomographic dimension K_r(d) = d + r * d * (d - 1) // 2."""
    if r < 0 or d < 0:
        raise ValueError("r and d must be nonnegative")
    return d + (r * d * (d - 1)) // 2


def tomo_gap(r: int, d1: int, d2: int) -> int:
    """Exact composite tomographic gap K_r(d1 * d2) - K_r(d1) * K_r(d2)."""
    return tomo_dim(r, d1 * d2) - tomo_dim(r, d1) * tomo_dim(r, d2)


def scan_tomo_grid(
    d_min: int = 2,
    d_max: int = 12,
    r_min: int = 1,
    r_max: int = 6,
) -> list[dict[str, int | bool]]:
    """Verify exact 4 * gap == d1 * d2 * (d1 - 1) * (d2 - 1) * r * (2 - r) across grid."""
    rows: list[dict[str, int | bool]] = []
    for r in range(r_min, r_max + 1):
        for d1 in range(d_min, d_max + 1):
            for d2 in range(d_min, d_max + 1):
                k1 = tomo_dim(r, d1)
                k2 = tomo_dim(r, d2)
                k12 = tomo_dim(r, d1 * d2)
                gap = k12 - k1 * k2
                rhs4 = d1 * d2 * (d1 - 1) * (d2 - 1) * r * (2 - r)
                require(4 * gap == rhs4, f"gap identity mismatch at r={r}, d1={d1}, d2={d2}")
                if r == 1:
                    require(gap > 0, f"expected positive excess for r=1 at ({d1},{d2})")
                elif r == 2:
                    require(gap == 0, f"expected exact local tomography for r=2 at ({d1},{d2})")
                elif r >= 3:
                    require(gap < 0, f"expected negative deficit for r={r} at ({d1},{d2})")
                rows.append(
                    {
                        "r": r,
                        "d1": d1,
                        "d2": d2,
                        "k1": k1,
                        "k2": k2,
                        "k12": k12,
                        "gap": gap,
                        "local_tomographic": gap == 0,
                    }
                )
    return rows


# ---------------------------------------------------------------------------
# 2. Pure-Stdlib Complex Matrix Algebra Helpers (Small Finite Dimensions)
# ---------------------------------------------------------------------------


def mat_zero(n: int) -> Matrix:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_eye(n: int) -> Matrix:
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c: complex, a: Matrix) -> Matrix:
    n = len(a)
    return [[c * a[i][j] for j in range(n)] for i in range(n)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    out = [[0j for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = a[i][k]
            if aik == 0j:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def mat_dag(a: Matrix) -> Matrix:
    n = len(a)
    m = len(a[0])
    return [[a[j][i].conjugate() for j in range(n)] for i in range(m)]


def mat_trace(a: Matrix) -> complex:
    return sum((a[i][i] for i in range(len(a))), 0j)


def mat_kron(a: Matrix, b: Matrix) -> Matrix:
    na, ma = len(a), len(a[0])
    nb, mb = len(b), len(b[0])
    out = [[0j for _ in range(ma * mb)] for _ in range(na * nb)]
    for ia in range(na):
        for ja in range(ma):
            aij = a[ia][ja]
            for ib in range(nb):
                for jb in range(mb):
                    out[ia * nb + ib][ja * mb + jb] = aij * b[ib][jb]
    return out


def mat_max_abs_diff(a: Matrix, b: Matrix) -> float:
    return max(
        abs(a[i][j] - b[i][j])
        for i in range(len(a))
        for j in range(len(a[0]))
    )


def is_hermitian(a: Matrix, tol: float = 1e-10) -> bool:
    n = len(a)
    for i in range(n):
        if abs(a[i][i].imag) > tol:
            return False
        for j in range(i + 1, n):
            if abs(a[i][j] - a[j][i].conjugate()) > tol:
                return False
    return True


def is_real_symmetric(a: Matrix, tol: float = 1e-10) -> bool:
    n = len(a)
    for i in range(n):
        for j in range(n):
            if abs(a[i][j].imag) > tol:
                return False
            if abs(a[i][j].real - a[j][i].real) > tol:
                return False
    return True


def herm_eigenvalues(a: Matrix, max_iter: int = 400, tol: float = 1e-13) -> list[float]:
    """Jacobi eigenvalue algorithm for small complex Hermitian matrices (exact up to float tol)."""
    n = len(a)
    if not is_hermitian(a, tol=1e-9):
        raise ValueError("Matrix is not Hermitian")
    # Embed n x n Hermitian H = A + i B into 2n x 2n real symmetric [[A, -B], [B, A]],
    # whose eigenvalues are each eigenvalue of H duplicated twice.
    m = 2 * n
    r = [[0.0 for _ in range(m)] for _ in range(m)]
    for i in range(n):
        for j in range(n):
            re = a[i][j].real
            im = a[i][j].imag
            r[i][j] = re
            r[i + n][j + n] = re
            r[i][j + n] = -im
            r[i + n][j] = im

    for _ in range(max_iter):
        best = 0.0
        p, q = 0, 1
        for i in range(m):
            for j in range(i + 1, m):
                val = abs(r[i][j])
                if val > best:
                    best = val
                    p, q = i, j
        if best <= tol:
            break
        app = r[p][p]
        aqq = r[q][q]
        apq = r[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0 if apq >= 0 else -math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        for k in range(m):
            if k != p and k != q:
                rkp = r[k][p]
                rkq = r[k][q]
                r[k][p] = r[p][k] = c * rkp - s * rkq
                r[k][q] = r[q][k] = s * rkp + c * rkq
        r[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        r[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        r[p][q] = r[q][p] = 0.0

    eigs_2n = sorted(r[i][i] for i in range(m))
    # Pair consecutive duplicates
    return [0.5 * (eigs_2n[2 * k] + eigs_2n[2 * k + 1]) for k in range(n)]


def density_purity(rho: Matrix) -> float:
    return mat_trace(mat_mul(rho, rho)).real


def random_density_matrix(d: int, rng: random.Random) -> Matrix:
    """Sample a random full-rank complex density state L L^dag / Tr(L L^dag)."""
    l_mat = [
        [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
        for _ in range(d)
    ]
    gram = mat_mul(l_mat, mat_dag(l_mat))
    tr = mat_trace(gram).real
    require(tr > 0.0, "degenerate random Gram matrix")
    return mat_scale(1.0 / tr, gram)


def random_pure_density_matrix(d: int, rng: random.Random) -> Matrix:
    vec = [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
    norm_sq = sum(abs(z) ** 2 for z in vec)
    require(norm_sq > 0.0, "degenerate random state vector")
    ket = [z / math.sqrt(norm_sq) for z in vec]
    return [[ket[i] * ket[j].conjugate() for j in range(d)] for i in range(d)]


# ---------------------------------------------------------------------------
# 3. Two-Qubit Real-vs-Complex Tomography Blindness (Y ⊗ Y Parameter)
# ---------------------------------------------------------------------------

PAULI: dict[str, Matrix] = {
    "I": [[1 + 0j, 0j], [0j, 1 + 0j]],
    "X": [[0j, 1 + 0j], [1 + 0j, 0j]],
    "Y": [[0j, -1j], [1j, 0j]],
    "Z": [[1 + 0j, 0j], [0j, -1 + 0j]],
}


def simulate_two_qubit_real_blindness() -> dict[str, object]:
    """Simulate two distinct real two-qubit density states invisible to all 9 real local
    correlators ({I, X, Z} ⊗ {I, X, Z}) yet separated (+1 vs -1) by Y ⊗ Y."""
    i2 = PAULI["I"]
    yy = mat_kron(PAULI["Y"], PAULI["Y"])
    i4 = mat_kron(i2, i2)
    rho_plus = mat_scale(0.25, mat_add(i4, yy))
    rho_minus = mat_scale(0.25, mat_sub(i4, yy))

    for name, rho in [("rho_plus", rho_plus), ("rho_minus", rho_minus)]:
        require(is_real_symmetric(rho), f"{name} must be real symmetric")
        require(abs(mat_trace(rho).real - 1.0) < 1e-12, f"{name} must have trace 1")
        eigs = herm_eigenvalues(rho)
        require(min(eigs) >= -1e-11, f"{name} must be PSD, got {eigs}")

    real_labels = ("I", "X", "Z")
    all_labels = ("I", "X", "Y", "Z")
    real_local_correlators: dict[str, tuple[float, float]] = {}
    imaginary_local_correlators: dict[str, tuple[float, float]] = {}

    for a in all_labels:
        for b in all_labels:
            op = mat_kron(PAULI[a], PAULI[b])
            v_plus = mat_trace(mat_mul(rho_plus, op)).real
            v_minus = mat_trace(mat_mul(rho_minus, op)).real
            key = f"{a}*{b}"
            if a in real_labels and b in real_labels:
                real_local_correlators[key] = (v_plus, v_minus)
            elif (a == "Y") ^ (b == "Y"):
                imaginary_local_correlators[key] = (v_plus, v_minus)

    yy_plus = mat_trace(mat_mul(rho_plus, yy)).real
    yy_minus = mat_trace(mat_mul(rho_minus, yy)).real

    require(len(real_local_correlators) == 9, "expected 16 - 7 = 9 real local correlators")
    require(len(imaginary_local_correlators) == 6, "expected 6 imaginary single-Y correlators")
    for k, (vp, vm) in real_local_correlators.items():
        require(abs(vp - vm) < 1e-12, f"real correlator {k} differed: {vp} vs {vm}")
    for k, (vp, vm) in imaginary_local_correlators.items():
        require(abs(vp) < 1e-12 and abs(vm) < 1e-12, f"single-Y {k} nonzero: {vp}, {vm}")
    require(abs(yy_plus - 1.0) < 1e-12 and abs(yy_minus + 1.0) < 1e-12, "Y*Y separation failed")

    # Also verify complex local POVM effects E_Y = (I + Y)/2 separate them:
    ey = mat_scale(0.5, mat_add(PAULI["I"], PAULI["Y"]))
    ey_yy = mat_kron(ey, ey)
    prob_plus = mat_trace(mat_mul(rho_plus, ey_yy)).real
    prob_minus = mat_trace(mat_mul(rho_minus, ey_yy)).real
    require(abs(prob_plus - 0.5) < 1e-12 and abs(prob_minus - 0.0) < 1e-12,
            f"complex product POVM (E_Y ⊗ E_Y) failed to separate: {prob_plus} vs {prob_minus}")

    return {
        "num_real_local_correlators": len(real_local_correlators),
        "num_imaginary_single_y": len(imaginary_local_correlators),
        "num_hidden_real_nonlocal": 1,
        "real_local_correlators": real_local_correlators,
        "yy_expectation_plus": yy_plus,
        "yy_expectation_minus": yy_minus,
        "complex_local_povm_prob_plus": prob_plus,
        "complex_local_povm_prob_minus": prob_minus,
        "purity_plus": density_purity(rho_plus),
        "purity_minus": density_purity(rho_minus),
    }


# ---------------------------------------------------------------------------
# 4. Generalized Gell-Mann Bloch Representation (d = 3, 4) & Busch Reconstruction
# ---------------------------------------------------------------------------


def generalized_gell_mann_basis(d: int) -> list[Matrix]:
    """Return the d^2 - 1 traceless Hermitian Gell-Mann matrices normalized by Tr(L_a L_b) = 2 delta_ab."""
    if d < 2:
        raise ValueError("d must be >= 2")
    mats: list[Matrix] = []
    # Symmetric off-diagonal
    for j in range(d):
        for k in range(j + 1, d):
            m = mat_zero(d)
            m[j][k] = 1.0 + 0j
            m[k][j] = 1.0 + 0j
            mats.append(m)
    # Antisymmetric off-diagonal
    for j in range(d):
        for k in range(j + 1, d):
            m = mat_zero(d)
            m[j][k] = -1j
            m[k][j] = 1j
            mats.append(m)
    # Diagonal Cartan generators
    for l in range(1, d):
        m = mat_zero(d)
        coeff = math.sqrt(2.0 / (l * (l + 1)))
        for j in range(l):
            m[j][j] = complex(coeff, 0.0)
        m[l][l] = complex(-l * coeff, 0.0)
        mats.append(m)

    require(len(mats) == d * d - 1, f"expected d^2 - 1 generators, got {len(mats)}")
    for a, ma in enumerate(mats):
        require(is_hermitian(ma), f"Gell-Mann generator {a} not Hermitian")
        require(abs(mat_trace(ma)) < 1e-12, f"Gell-Mann generator {a} not traceless")
        for b, mb in enumerate(mats):
            expected = 2.0 if a == b else 0.0
            got = mat_trace(mat_mul(ma, mb)).real
            require(abs(got - expected) < 1e-11, f"orthonormality failed at ({a},{b}): {got}")
    return mats


def bloch_coordinates(rho: Matrix, basis: Sequence[Matrix]) -> list[float]:
    """Normalized generalized Bloch vector r in R^(d^2 - 1) such that
    Tr(rho^2) = 1/d + ((d - 1)/d) * ||r||_2^2."""
    d = len(rho)
    scale = math.sqrt(d / (2.0 * (d - 1)))
    return [scale * mat_trace(mat_mul(rho, gen)).real for gen in basis]


def density_from_bloch(bloch: Sequence[float], basis: Sequence[Matrix], d: int) -> Matrix:
    """Reconstruct Hermitian trace-1 matrix rho = I/d + sqrt((d-1)/(2d)) * sum_a r_a lambda_a."""
    out = mat_scale(1.0 / d, mat_eye(d))
    scale = math.sqrt((d - 1) / (2.0 * d))
    for r_a, gen in zip(bloch, basis):
        out = mat_add(out, mat_scale(scale * r_a, gen))
    return out


def verify_gell_mann_bloch_and_purity(d: int, trials: int = 12, seed: int = 7) -> dict[str, float]:
    rng = random.Random(seed + d)
    basis = generalized_gell_mann_basis(d)

    min_purity = float("inf")
    max_purity = 0.0
    max_recon_err = 0.0
    max_bloch_purity_err = 0.0

    # Mixed and pure samples
    samples = [mat_scale(1.0 / d, mat_eye(d))]
    samples.extend(random_density_matrix(d, rng) for _ in range(trials))
    samples.extend(random_pure_density_matrix(d, rng) for _ in range(4))

    for rho in samples:
        purity = density_purity(rho)
        require(purity >= 1.0 / d - 1e-11, f"purity below 1/{d}: {purity}")
        require(purity <= 1.0 + 1e-11, f"purity above 1: {purity}")
        min_purity = min(min_purity, purity)
        max_purity = max(max_purity, purity)

        r_vec = bloch_coordinates(rho, basis)
        r_norm_sq = sum(x * x for x in r_vec)
        require(r_norm_sq <= 1.0 + 1e-11, f"Bloch norm^2 exceeded 1: {r_norm_sq}")
        purity_from_bloch = (1.0 / d) + ((d - 1) / d) * r_norm_sq
        max_bloch_purity_err = max(max_bloch_purity_err, abs(purity - purity_from_bloch))
        require(abs(purity - purity_from_bloch) < 1e-11, "Bloch purity identity failed")

        reconstructed = density_from_bloch(r_vec, basis, d)
        err = mat_max_abs_diff(rho, reconstructed)
        max_recon_err = max(max_recon_err, err)
        require(err < 1e-11, f"Bloch reconstruction error {err}")

    # Verify d >= 3 unit-sphere Bloch vector is not automatically PSD (Bloch geometry boundary)
    # Using diagonal Cartan direction -lambda_{d^2 - 1}, whose top entry is -1/sqrt(...) or bottom is negative.
    unit_r = [0.0] * len(basis)
    unit_r[-1] = 1.0
    sphere_mat = density_from_bloch(unit_r, basis, d)
    sphere_eigs = herm_eigenvalues(sphere_mat)
    # Note: for d = 3, unit_r[-1] = +1 gives diag(1/3 + 1/3, 1/3 + 1/3, 1/3 - 2/3) = (2/3, 2/3, -1/3)!
    require(min(sphere_eigs) < -1e-6, f"expected non-PSD unit-sphere vector in d={d}, eigs={sphere_eigs}")

    return {
        "d": float(d),
        "num_generators": float(len(basis)),
        "min_purity": min_purity,
        "max_purity": max_purity,
        "max_recon_err": max_recon_err,
        "max_bloch_purity_err": max_bloch_purity_err,
        "non_psd_sphere_min_eig": min(sphere_eigs),
    }


def busch_born_tomographic_reconstruction(d: int, seed: int = 19) -> dict[str, float]:
    """Simulate an EffectProbabilityMeasure m on d x d complex POVM effects, reconstruct the
    unique DensityState rho from effect evaluations, and verify Born uniqueness on fresh POVMs."""
    rng = random.Random(seed + 100 * d)
    rho_true = random_density_matrix(d, rng)
    basis = generalized_gell_mann_basis(d)

    def effect_measure(eff: Matrix) -> float:
        eigs = herm_eigenvalues(eff)
        require(min(eigs) >= -1e-10 and max(eigs) <= 1.0 + 1e-10, f"not an effect: {eigs}")
        return mat_trace(mat_mul(rho_true, eff)).real

    # Construct d^2 - 1 effect matrices E_a = (I + c * lambda_a) / 2 with ||lambda_a||_op <= 1 / c
    # For Gell-Mann matrices, eigenvalues lie in [-2/sqrt(2), ...] <= sqrt(2) (actually <= 2),
    # so c = 0.4 guarantees 0 <= E_a <= I strictly!
    c_scale = 0.4
    eye = mat_eye(d)
    p_id = effect_measure(eye)
    require(abs(p_id - 1.0) < 1e-12, f"m(I) must be 1, got {p_id}")

    c_coords: list[float] = []
    for gen in basis:
        eff_a = mat_scale(0.5, mat_add(eye, mat_scale(c_scale, gen)))
        val = effect_measure(eff_a)
        # val = 0.5 * (Tr(rho) + c_scale * Tr(rho * gen)) = 0.5 * (1 + c_scale * c_a)
        c_a = (2.0 * val - 1.0) / c_scale
        c_coords.append(c_a)

    rho_rec = mat_scale(1.0 / d, eye)
    for c_a, gen in zip(c_coords, basis):
        rho_rec = mat_add(rho_rec, mat_scale(0.5 * c_a, gen))

    recon_err = mat_max_abs_diff(rho_true, rho_rec)
    require(recon_err < 1e-11, f"Busch reconstruction failed: {recon_err}")

    max_fresh_err = 0.0
    for _ in range(10):
        raw = [
            [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
            for _ in range(d)
        ]
        psd = mat_mul(raw, mat_dag(raw))
        tr = mat_trace(psd).real
        eff = mat_scale(1.0 / (tr + 1.0), psd)
        err = abs(effect_measure(eff) - mat_trace(mat_mul(rho_rec, eff)).real)
        max_fresh_err = max(max_fresh_err, err)
        require(err < 1e-11, f"fresh POVM prediction mismatch: {err}")

    return {
        "d": float(d),
        "recon_err": recon_err,
        "max_fresh_povm_err": max_fresh_err,
    }


def non_born_qubit_projective_val(p: Matrix, tol: float = 1e-12) -> float:
    """Exact replica of `QuantumOnticFoundations.nonBornProjectiveVal` on 2x2 matrices."""
    bz = p[0][0].real - p[1][1].real
    if abs(bz) > tol:
        return 1.0 if bz > 0.0 else 0.0
    bx = p[0][1].real
    if abs(bx) > tol:
        return 1.0 if bx > 0.0 else 0.0
    by = -p[0][1].imag
    if abs(by) > tol:
        return 1.0 if by > 0.0 else 0.0
    return 1.0 if p[0][0].real >= 1.0 - tol else 0.0


def verify_d2_non_born_wall() -> dict[str, object]:
    """Check `non_born_qubit_projective_val` obeys v(P) in {0,1} and v(P)+v(I-P)=1 on qubit
    projectors while assigning v(|0><0|)=1 and v(|+><+|)=1 (impossible for any DensityState)."""
    i2 = mat_eye(2)
    proj_z0 = [[1 + 0j, 0j], [0j, 0j]]
    proj_x_plus = [[0.5 + 0j, 0.5 + 0j], [0.5 + 0j, 0.5 + 0j]]
    proj_y_plus = [[0.5 + 0j, -0.5j], [0.5j, 0.5 + 0j]]

    rng = random.Random(31)
    test_projs = [mat_zero(2), i2, proj_z0, proj_x_plus, proj_y_plus]
    for _ in range(15):
        theta = rng.uniform(0.0, math.pi)
        phi = rng.uniform(0.0, 2.0 * math.pi)
        ket = [complex(math.cos(theta / 2.0), 0.0), cmath.exp(1j * phi) * math.sin(theta / 2.0)]
        test_projs.append([[ket[i] * ket[j].conjugate() for j in range(2)] for i in range(2)])

    for p in test_projs:
        vp = non_born_qubit_projective_val(p)
        vcomp = non_born_qubit_projective_val(mat_sub(i2, p))
        require(vp in (0.0, 1.0), f"valuation not in {{0,1}}: {vp}")
        require(abs((vp + vcomp) - 1.0) < 1e-12, f"complement rule failed: {vp} + {vcomp}")

    vz = non_born_qubit_projective_val(proj_z0)
    vx = non_born_qubit_projective_val(proj_x_plus)
    require(vz == 1.0 and vx == 1.0, f"expected vz=vx=1, got {vz}, {vx}")
    return {
        "tested_projectors": len(test_projs),
        "v_projZ0": vz,
        "v_projXPlus": vx,
        "born_compatible": False,
    }


def run_full_lab() -> dict[str, object]:
    grid = scan_tomo_grid(2, 12, 1, 6)
    blind = simulate_two_qubit_real_blindness()
    gm3 = verify_gell_mann_bloch_and_purity(3)
    gm4 = verify_gell_mann_bloch_and_purity(4)
    busch3 = busch_born_tomographic_reconstruction(3)
    busch4 = busch_born_tomographic_reconstruction(4)
    d2_wall = verify_d2_non_born_wall()
    return {
        "grid_count": len(grid),
        "two_qubit_r1_gap": tomo_gap(1, 2, 2),
        "two_qubit_r2_gap": tomo_gap(2, 2, 2),
        "two_qubit_r4_gap": tomo_gap(4, 2, 2),
        "blindness": blind,
        "gell_mann_d3": gm3,
        "gell_mann_d4": gm4,
        "busch_d3": busch3,
        "busch_d4": busch4,
        "d2_nonborn_wall": d2_wall,
    }


if __name__ == "__main__":
    summary = run_full_lab()
    print(
        f"HighDimReconLab PASS: grid={summary['grid_count']} | "
        f"two_qubit gaps (r=1,2,4)=({summary['two_qubit_r1_gap']}, "
        f"{summary['two_qubit_r2_gap']}, {summary['two_qubit_r4_gap']}) | "
        f"d3 purity=[{summary['gell_mann_d3']['min_purity']:.4f}, {summary['gell_mann_d3']['max_purity']:.4f}] | "
        f"d4 purity=[{summary['gell_mann_d4']['min_purity']:.4f}, {summary['gell_mann_d4']['max_purity']:.4f}]"
    )
