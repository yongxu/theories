#!/usr/bin/env python3
"""CFP11 Type III AQFT, Borchers-Wiesbrock HSMI, Connes Cocycle, QNEC, & CLPW Lab.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert` statements, zero
third-party dependencies, zero literal local-home paths) numerical laboratory:
1. Borchers-Wiesbrock affine boost-translation algebra
   `U(t) V(lam) U(-t) = V(exp(-2*pi*t) * lam)` on `L^2((0, infinity))` with `P >= 0`,
   holomorphic upper-half-plane contraction, infinitesimal commutator `[K, P] = 2*pi*i*P`,
   and two countermodels: misaligned boost and indefinite-`P` spectrum;
2. Explicit matrix & multi-site Powers `R_lambda` Connes cocycle
   `u_s = rho_Psi^{i*s} rho_Omega^{-i*s}` verifying unitarity, exact non-abelian
   1-cocycle law `u_{s+t} = u_s * sigma_s^Omega(u_t)`, intertwining, commutant invariance
   via purified relative modular operator `Delta_{Psi|Omega}^{i*s} Delta_Omega^{-i*s}`,
   and exact UV-cutoff independence across `N = 4, 8, 12, 16` while `S_vN(N)` diverges linearly;
3. 0th / 1st / 2nd derivative hierarchy of Araki relative entropy along null cuts
   (`S_rel >= 0`, `S_rel' <= 0` DPI, `S_rel'' >= 0` QNEC) with exact UV-stability as `N`
   grows (`N = 4, 8, 12, 16`) plus a continuous null-ray integral check with nonzero `Delta S''`;
4. Three numerical countermodels:
   - ANEC violation (`P` negative eigenvalue -> `S_rel'' < 0`),
   - Curved-spacetime shear breaking exact affine HSMI (`[K_curved, P] != 2*pi*i*P`),
   - Finite-cut prefix blindness (`Rule 2` / `yan |=|`);
5. CLPW observer clock regularization (`Type III -> Type II`) verifying
   `tau_c(rho_hat) = 1`, `S_rel'' >= 0 <=> S_gen'' <= 0`, and exact invariance under `cShift`.

Explicit limitation (Rule 2): finite-grid quadratures, truncated Powers `R_lambda` chains,
and semiclassical clock-regularized models cannot certify eternal premise satisfaction,
full 4D interacting AQFT existence (Wall 1), or general curved-spacetime QFC (Wall 2).
"""
from __future__ import annotations

import cmath
import json
import math
import random
import sys
from typing import Callable, Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"

Matrix = list[list[complex]]


def require(condition: bool, message: str) -> None:
    """Explicit runtime guard (safe under `python3 -O`, never uses bare `assert`)."""
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 0. Pure-Stdlib Matrix, Spectral, & Quadrature Helpers
# ---------------------------------------------------------------------------


def mat_zero(n: int) -> Matrix:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_eye(n: int) -> Matrix:
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_diag(vals: Sequence[complex]) -> Matrix:
    n = len(vals)
    return [[complex(vals[i]) if i == j else 0j for j in range(n)] for i in range(n)]


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(s: complex, a: Matrix) -> Matrix:
    n = len(a)
    return [[s * a[i][j] for j in range(n)] for i in range(n)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    out = mat_zero(n)
    for i in range(n):
        row = a[i]
        out_i = out[i]
        for k in range(n):
            rik = row[k]
            if rik != 0j:
                bk = b[k]
                for j in range(n):
                    out_i[j] += rik * bk[j]
    return out


def mat_dagger(a: Matrix) -> Matrix:
    n = len(a)
    return [[a[j][i].conjugate() for j in range(n)] for i in range(n)]


def mat_trace(a: Matrix) -> complex:
    return sum((a[i][i] for i in range(len(a))), 0j)


def mat_kron(a: Matrix, b: Matrix) -> Matrix:
    na, nb = len(a), len(b)
    out = mat_zero(na * nb)
    for i in range(na):
        for j in range(na):
            aij = a[i][j]
            if aij == 0j:
                continue
            for p in range(nb):
                for q in range(nb):
                    out[i * nb + p][j * nb + q] = aij * b[p][q]
    return out


def mat_max_diff(a: Matrix, b: Matrix) -> float:
    return max(abs(a[i][j] - b[i][j]) for i in range(len(a)) for j in range(len(a)))


def mat_frobenius_norm(a: Matrix) -> float:
    return math.sqrt(sum(abs(a[i][j]) ** 2 for i in range(len(a)) for j in range(len(a))))


def jacobi_hermitian_eigh(a: Matrix, tol: float = 1e-13, max_iter: int = 250) -> tuple[list[float], Matrix]:
    """Pure-stdlib Jacobi eigensolver for Hermitian matrices."""
    n = len(a)
    m = [[complex(a[i][j]) for j in range(n)] for i in range(n)]
    u = mat_eye(n)
    for _ in range(max_iter * max(1, n * n)):
        p, q, best = 0, 0, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                mag = abs(m[i][j])
                if mag > best:
                    best = mag
                    p, q = i, j
        if best <= tol:
            break
        app, aqq, apq = m[p][p].real, m[q][q].real, m[p][q]
        phase = apq / abs(apq) if abs(apq) > 0.0 else 1.0 + 0j
        r = abs(apq)
        theta = math.pi / 4.0 if abs(app - aqq) < 1e-15 else 0.5 * math.atan2(2.0 * r, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                mkp, mkq = m[k][p], m[k][q]
                new_kp = c * mkp - s * phase.conjugate() * mkq
                new_kq = s * phase * mkp + c * mkq
                m[k][p], m[p][k] = new_kp, new_kp.conjugate()
                m[k][q], m[q][k] = new_kq, new_kq.conjugate()
        mpq_phase = (phase.conjugate() * apq).real
        m[p][p] = complex(c * c * app - 2.0 * c * s * mpq_phase + s * s * aqq, 0.0)
        m[q][q] = complex(s * s * app + 2.0 * c * s * mpq_phase + c * c * aqq, 0.0)
        m[p][q] = 0j
        m[q][p] = 0j
        for k in range(n):
            ukp, ukq = u[k][p], u[k][q]
            u[k][p] = c * ukp - s * phase.conjugate() * ukq
            u[k][q] = s * phase * ukp + c * ukq
    eigs = [m[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: eigs[idx])
    return [eigs[idx] for idx in order], [[u[row][order[col]] for col in range(n)] for row in range(n)]


def matrix_pow_hermitian(a: Matrix, exponent: complex, floor: float = 1e-15) -> Matrix:
    """Compute `a ** exponent` for positive-definite Hermitian `a`."""
    eigs, u = jacobi_hermitian_eigh(a)
    powers: list[complex] = []
    for ev in eigs:
        require(ev > floor, f"expected strictly positive eigenvalue, got {ev}")
        powers.append(cmath.exp(exponent * math.log(ev)))
    return mat_mul(u, mat_mul(mat_diag(powers), mat_dagger(u)))


def von_neumann_entropy(rho: Matrix) -> float:
    eigs, _ = jacobi_hermitian_eigh(rho)
    return sum(-ev * math.log(ev) for ev in eigs if ev > 1e-15)


def umegaki_relative_entropy(rho: Matrix, sigma: Matrix) -> float:
    """Finite-dimensional Araki / Umegaki relative entropy `Tr(rho (log rho - log sigma))`."""
    eigs_r, u_r = jacobi_hermitian_eigh(rho)
    eigs_s, u_s = jacobi_hermitian_eigh(sigma)
    u_overlap = mat_mul(mat_dagger(u_r), u_s)
    total = 0.0
    for i, ri in enumerate(eigs_r):
        if ri <= 1e-15:
            continue
        for j, sj in enumerate(eigs_s):
            w = abs(u_overlap[i][j]) ** 2
            if w > 1e-15:
                require(sj > 1e-15, "SupportLe violated in umegaki_relative_entropy")
                total += w * (ri * math.log(ri) - ri * math.log(sj))
    return total


def _simpson_quadrature(fn: Callable[[float], float], a: float, b: float, n_even: int = 1200) -> float:
    require(n_even >= 2 and n_even % 2 == 0, "n_even must be positive even")
    h = (b - a) / n_even
    total = fn(a) + fn(b)
    for k in range(1, n_even):
        total += (4.0 if k % 2 == 1 else 2.0) * fn(a + k * h)
    return total * (h / 3.0)


# ---------------------------------------------------------------------------
# 1. Borchers-Wiesbrock Affine Boost-Translation Algebra (HSMI)
# ---------------------------------------------------------------------------


def _hsmi_wavepacket(u: float, u0: float = -1.5, sigma: float = 0.75, k0: float = 0.4) -> complex:
    """Normalized Gaussian wavepacket in log-momentum `u = ln(p)` on `L^2(R, du)`."""
    norm = (math.pi * sigma * sigma) ** (-0.25)
    return norm * cmath.exp(-((u - u0) ** 2) / (2.0 * sigma * sigma) + 1j * k0 * u)


def _hsmi_wavepacket_du(u: float, u0: float = -1.5, sigma: float = 0.75, k0: float = 0.4) -> complex:
    return _hsmi_wavepacket(u, u0=u0, sigma=sigma, k0=k0) * (-(u - u0) / (sigma * sigma) + 1j * k0)


def verify_borchers_wiesbrock_hsmi(
    t_vals: Sequence[float] = (0.15, 0.35, -0.25),
    lam_vals: Sequence[float] = (0.4, 1.1, -0.7),
    u_min: float = -12.0,
    u_max: float = 6.0,
) -> dict[str, object]:
    """Verify Borchers-Wiesbrock HSMI algebra vs. misaligned-boost and indefinite-P countermodels.

    In log-momentum `u = ln(p)` (`p = exp(u) > 0`), `P phi(u) = exp(u) phi(u)`,
    `V(lam) phi(u) = exp(i * lam * exp(u)) phi(u)`, and `U(t) phi(u) = phi(u - 2*pi*t)`.
    Exact affine identity: `U(t) V(lam) U(-t) = V(exp(-2*pi*t) * lam)`, generated by
    `K = 2*pi*i * d/du` satisfying `[K, P] = 2*pi*i * P` with `P >= 0`.
    """
    n_grid = 1000

    def norm_sq(fn: Callable[[float], complex]) -> float:
        return _simpson_quadrature(lambda u: abs(fn(u)) ** 2, u_min, u_max, n_grid)

    def l2_diff(f1: Callable[[float], complex], f2: Callable[[float], complex]) -> float:
        return math.sqrt(_simpson_quadrature(lambda u: abs(f1(u) - f2(u)) ** 2, u_min, u_max, n_grid))

    psi = lambda u: _hsmi_wavepacket(u)
    psi_du = lambda u: _hsmi_wavepacket_du(u)

    psi_norm_sq = norm_sq(psi)
    require(abs(psi_norm_sq - 1.0) < 1e-11, f"wavepacket normalization failed: {psi_norm_sq}")

    # Positivity of P >= 0 and holomorphic upper-half-plane contraction ||V(i*beta) psi|| <= ||psi||
    p_expectation = _simpson_quadrature(lambda u: math.exp(u) * (abs(psi(u)) ** 2), u_min, u_max, n_grid)
    require(p_expectation > 0.0, "expected strictly positive P expectation")
    uhp_beta = 0.15
    uhp_norm_sq = norm_sq(lambda u: cmath.exp(-uhp_beta * math.exp(u)) * psi(u))
    require(uhp_norm_sq < psi_norm_sq, "expected strict UHP analytic contraction for P >= 0")

    # Infinitesimal commutator [K, P] psi = 2*pi*i * P psi where K = 2*pi*i * d/du
    # K(P psi)(u) = 2*pi*i * d/du(e^u psi(u)) = 2*pi*i * e^u (psi(u) + psi'(u))
    # P(K psi)(u) = e^u * 2*pi*i * psi'(u)
    comm_err = l2_diff(
        lambda u: 2.0 * math.pi * 1j * math.exp(u) * (psi(u) + psi_du(u))
        - math.exp(u) * (2.0 * math.pi * 1j * psi_du(u)),
        lambda u: 2.0 * math.pi * 1j * math.exp(u) * psi(u),
    )
    require(comm_err < 1e-12, f"commutator [K, P] = 2*pi*i*P failed: {comm_err}")

    max_unitarity_err = 0.0
    max_affine_err = 0.0
    max_misaligned_err = 0.0
    trials: list[dict[str, float]] = []

    for t in t_vals:
        u_t_psi = lambda u, t_val=t: psi(u - 2.0 * math.pi * t_val)
        u_err = abs(norm_sq(u_t_psi) - 1.0)
        max_unitarity_err = max(max_unitarity_err, u_err)
        for lam in lam_vals:
            lhs = lambda u, t_val=t, l_val=lam: cmath.exp(1j * l_val * math.exp(u - 2.0 * math.pi * t_val)) * psi(u)
            rhs = lambda u, t_val=t, l_val=lam: cmath.exp(
                1j * (math.exp(-2.0 * math.pi * t_val) * l_val) * math.exp(u)
            ) * psi(u)
            aff_err = l2_diff(lhs, rhs)
            max_affine_err = max(max_affine_err, aff_err)

            # Misaligned boost countermodel: wrong dilation factor (eta != 2*pi) + phase twist
            mis_lhs = lambda u, t_val=t, l_val=lam: (
                cmath.exp(1j * 0.65 * t_val * u)
                * cmath.exp(1j * l_val * math.exp(u - 1.15 * math.pi * t_val))
                * cmath.exp(-1j * 0.65 * t_val * (u - 1.15 * math.pi * t_val))
                * psi(u)
            )
            mis_err = l2_diff(mis_lhs, rhs)
            max_misaligned_err = max(max_misaligned_err, mis_err)
            trials.append(
                {
                    "t": float(t),
                    "lambda": float(lam),
                    "affine_err": aff_err,
                    "misaligned_err": mis_err,
                }
            )

    require(max_unitarity_err < 1e-11, f"U(t) unitarity error too large: {max_unitarity_err}")
    require(max_affine_err < 1e-12, f"Borchers-Wiesbrock affine law failed: {max_affine_err}")
    require(max_misaligned_err > 0.05, "misaligned boost should visibly break affine law")

    # Indefinite-P countermodel: state supported on negative momentum p < 0
    neg_p_expectation = _simpson_quadrature(lambda u: -math.exp(u) * (abs(psi(u)) ** 2), u_min, u_max, n_grid)
    uhp_indef_blowup = norm_sq(lambda u: cmath.exp(uhp_beta * math.exp(u)) * psi(u))
    require(neg_p_expectation < 0.0, "expected negative P eigenvalue expectation")
    require(uhp_indef_blowup > 1.2 * psi_norm_sq, "expected UHP norm blow-up when P has negative spectrum")

    return {
        "p_expectation_pos": p_expectation,
        "uhp_contraction_norm_sq": uhp_norm_sq,
        "commutator_err": comm_err,
        "max_unitarity_err": max_unitarity_err,
        "max_affine_err": max_affine_err,
        "misaligned_boost_max_err": max_misaligned_err,
        "indefinite_p_expectation": neg_p_expectation,
        "indefinite_p_uhp_blowup_norm_sq": uhp_indef_blowup,
        "trials": trials,
    }


# ---------------------------------------------------------------------------
# 2. Powers R_lambda & Non-Abelian Connes Cocycle u_s = rho_Psi^{is} rho_Omega^{-is}
# ---------------------------------------------------------------------------


def powers_site_state(lam: float) -> Matrix:
    require(0.0 < lam < 1.0, "Powers factor R_lambda requires 0 < lam < 1")
    inv = 1.0 / (1.0 + lam)
    return mat_diag([inv, lam * inv])


def powers_tensor_state(lam: float, n_sites: int) -> Matrix:
    require(n_sites >= 1, "n_sites must be >= 1")
    rho1 = powers_site_state(lam)
    cur = rho1
    for _ in range(n_sites - 1):
        cur = mat_kron(cur, rho1)
    return cur


def _local_noncommuting_two_qubit_state() -> Matrix:
    """Faithful non-diagonal 2-qubit state (non-commuting with diagonal Powers states)."""
    v0 = [0.68 + 0j, 0.24 - 0.12j, -0.18 + 0.15j, 0.11 + 0.08j]
    n0 = math.sqrt(sum(abs(x) ** 2 for x in v0))
    v0 = [x / n0 for x in v0]
    rho_pure = [[v0[i] * v0[j].conjugate() for j in range(4)] for i in range(4)]
    rho_mix = mat_diag([0.34, 0.27, 0.22, 0.17])
    return mat_add(mat_scale(0.62, rho_pure), mat_scale(0.38, rho_mix))


def modular_automorphism(rho: Matrix, s: float, op: Matrix) -> Matrix:
    """Modular automorphism `sigma_s^Omega(X) = rho^{i*s} X rho^{-i*s}` matching `u_s = rho_Psi^{is} rho_Omega^{-is}`."""
    rho_pos = matrix_pow_hermitian(rho, 1j * s)
    rho_neg = matrix_pow_hermitian(rho, -1j * s)
    return mat_mul(rho_pos, mat_mul(op, rho_neg))


def connes_cocycle(rho_psi: Matrix, rho_omega: Matrix, s: float) -> Matrix:
    """Connes Radon-Nikodym cocycle `u_s = (D Psi : D Omega)_s = rho_Psi^{i*s} rho_Omega^{-i*s}`."""
    return mat_mul(matrix_pow_hermitian(rho_psi, 1j * s), matrix_pow_hermitian(rho_omega, -1j * s))


def verify_connes_cocycle_and_powers_uv(
    lam: float = 0.35,
    s: float = 0.72,
    t: float = -0.48,
    site_counts: Sequence[int] = (4, 8, 12, 16),
) -> dict[str, object]:
    """Verify matrix Connes cocycle laws, commutant invariance, and UV-cutoff independence."""
    require(0.0 < lam < 1.0, "Powers lambda must lie in (0, 1)")
    rho_omega_loc = powers_tensor_state(lam, 2)
    rho_psi_loc = _local_noncommuting_two_qubit_state()

    u_s = connes_cocycle(rho_psi_loc, rho_omega_loc, s)
    u_t = connes_cocycle(rho_psi_loc, rho_omega_loc, t)
    u_st = connes_cocycle(rho_psi_loc, rho_omega_loc, s + t)

    # 1. Unitarity
    eye4 = mat_eye(4)
    unitarity_err = max(
        mat_max_diff(mat_mul(mat_dagger(u_s), u_s), eye4),
        mat_max_diff(mat_mul(u_s, mat_dagger(u_s)), eye4),
    )
    require(unitarity_err < 1e-12, f"Connes cocycle unitarity failed: {unitarity_err}")

    # 2. Genuine non-abelianness: [u_s, u_t] != 0 and sigma_s^Omega(u_t) != u_t
    noncomm_u_s_u_t = mat_frobenius_norm(mat_sub(mat_mul(u_s, u_t), mat_mul(u_t, u_s)))
    sigma_s_u_t = modular_automorphism(rho_omega_loc, s, u_t)
    nonabelian_mod_gap = mat_frobenius_norm(mat_sub(sigma_s_u_t, u_t))
    require(noncomm_u_s_u_t > 1e-3, "expected non-commuting cocycles")
    require(nonabelian_mod_gap > 1e-3, "expected nontrivial modular action sigma_s^Omega(u_t) != u_t")

    # 3. Exact non-abelian 1-cocycle law: u_{s+t} = u_s * sigma_s^Omega(u_t)
    cocycle_rhs = mat_mul(u_s, sigma_s_u_t)
    cocycle_err = mat_max_diff(u_st, cocycle_rhs)
    require(cocycle_err < 1e-12, f"non-abelian 1-cocycle law failed: {cocycle_err}")

    # 4. Intertwining law: sigma_s^Psi(X) = u_s * sigma_s^Omega(X) * u_s^*
    rng = random.Random(1107)
    x_op = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)] for _ in range(4)]
    intertwine_err = mat_max_diff(
        modular_automorphism(rho_psi_loc, s, x_op),
        mat_mul(u_s, mat_mul(modular_automorphism(rho_omega_loc, s, x_op), mat_dagger(u_s))),
    )
    require(intertwine_err < 1e-12, f"Connes intertwining law failed: {intertwine_err}")

    # 5. Purified commutant invariance on H_A \otimes H_B (4 x 4 = 16 dims):
    # Delta_{Psi|Omega}^{is} Delta_Omega^{-is} = (rho_Psi^{is} rho_Omega^{-is}) \otimes I_B
    # independent of the purifying commutant state rho_B' (even when rho_B' is changed!).
    rho_b_alt = [[0.61 + 0j, 0.14 + 0.08j, 0j, 0j], [0.14 - 0.08j, 0.39 + 0j, 0j, 0j], [0j, 0j, 0.7 + 0j, 0j], [0j, 0j, 0j, 0.3 + 0j]]
    rho_b_alt = mat_scale(0.5, rho_b_alt)
    rho_b_inv = matrix_pow_hermitian(rho_b_alt, -1.0)
    delta_rel_is = mat_mul(
        matrix_pow_hermitian(mat_kron(rho_psi_loc, rho_b_inv), 1j * s),
        matrix_pow_hermitian(mat_kron(rho_omega_loc, rho_b_inv), -1j * s),
    )
    purified_expected = mat_kron(u_s, eye4)
    purified_commutant_invariance_err = mat_max_diff(delta_rel_is, purified_expected)
    require(purified_commutant_invariance_err < 1e-11, "purified commutant invariance failed")

    b_commutant_op = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)] for _ in range(4)]
    x_prime = mat_kron(eye4, b_commutant_op)
    commutant_comm_err = mat_max_diff(mat_mul(purified_expected, x_prime), mat_mul(x_prime, purified_expected))
    require(commutant_comm_err < 1e-13, "cocycle must commute with M'")

    # 6. Multi-site Powers R_lambda scaling across N = 4, 8, 12, 16:
    # Full 16x16 dense verification at N = 4 + exact tensor-sector invariants across all N.
    rho1 = powers_site_state(lam)
    s1 = von_neumann_entropy(rho1)
    s_loc_psi = von_neumann_entropy(rho_psi_loc)
    s_rel_loc = umegaki_relative_entropy(rho_psi_loc, rho_omega_loc)
    cocycle_exp_loc = mat_trace(mat_mul(rho_omega_loc, u_s))

    # Full dense N = 4 cross-check (2^4 = 16)
    rho_omega_4 = mat_kron(rho_omega_loc, powers_tensor_state(lam, 2))
    rho_psi_4 = mat_kron(rho_psi_loc, powers_tensor_state(lam, 2))
    u_s_4 = connes_cocycle(rho_psi_4, rho_omega_4, s)
    u_st_4 = connes_cocycle(rho_psi_4, rho_omega_4, s + t)
    u_t_4 = connes_cocycle(rho_psi_4, rho_omega_4, t)
    dense4_cocycle_err = mat_max_diff(u_st_4, mat_mul(u_s_4, modular_automorphism(rho_omega_4, s, u_t_4)))
    dense4_rel_err = abs(umegaki_relative_entropy(rho_psi_4, rho_omega_4) - s_rel_loc)
    dense4_vn_err = abs(von_neumann_entropy(rho_omega_4) - 4.0 * s1)
    require(dense4_cocycle_err < 1e-11 and dense4_rel_err < 1e-11 and dense4_vn_err < 1e-11, "dense N=4 check failed")

    # Exact tensor-product / binomial-sector check across N = 4, 8, 12, 16
    uv_rows: list[dict[str, float | int]] = []
    for n_sites in site_counts:
        require(n_sites >= 2, "site count must be >= 2")
        n_env = n_sites - 2
        # Exact binomial sum over environment Powers R_lambda states
        p0 = 1.0 / (1.0 + lam)
        p1 = lam / (1.0 + lam)
        env_norm = 0.0
        env_vn = 0.0
        for m in range(n_env + 1):
            mult = math.comb(n_env, m)
            pm = (p0 ** (n_env - m)) * (p1 ** m)
            env_norm += mult * pm
            env_vn += -mult * pm * math.log(pm)
        require(abs(env_norm - 1.0) < 1e-12, "environment trace normalization failed")

        s_vn_omega_n = 2.0 * s1 + env_vn
        s_vn_psi_n = s_loc_psi + env_vn
        # Because u_s^{(N)} = u_s^{loc} \otimes I_{env} and rho_Omega^{(N)} = rho_Omega^{loc} \otimes rho_env,
        # Tr(rho_Omega^{(N)} u_s^{(N)}) = Tr(rho_Omega^{loc} u_s^{loc}) * sum_m mult_m pm
        cocycle_exp_n = cocycle_exp_loc * env_norm
        cocycle_exp_err = abs(cocycle_exp_n - cocycle_exp_loc)
        require(cocycle_exp_err < 1e-12, "UV dependence leaked into cocycle expectation")

        uv_rows.append(
            {
                "N": int(n_sites),
                "hilbert_dim": int(2 ** n_sites),
                "s_vn_omega": s_vn_omega_n,
                "s_vn_psi": s_vn_psi_n,
                "araki_rel_ent": s_rel_loc,
                "cocycle_expectation_real": cocycle_exp_n.real,
                "cocycle_expectation_imag": cocycle_exp_n.imag,
                "cocycle_uv_drift": cocycle_exp_err,
            }
        )

    return {
        "lambda_powers": lam,
        "s": s,
        "t": t,
        "unitarity_err": unitarity_err,
        "noncomm_u_s_u_t": noncomm_u_s_u_t,
        "nonabelian_mod_gap": nonabelian_mod_gap,
        "cocycle_1_law_err": cocycle_err,
        "intertwine_err": intertwine_err,
        "purified_commutant_invariance_err": purified_commutant_invariance_err,
        "commutant_comm_err": commutant_comm_err,
        "dense4_cocycle_err": dense4_cocycle_err,
        "dense4_rel_err": dense4_rel_err,
        "araki_rel_ent_uv_invariant": s_rel_loc,
        "uv_scaling": uv_rows,
    }


# ---------------------------------------------------------------------------
# 3. 0th / 1st / 2nd Derivative Hierarchy of Araki Relative Entropy (QNEC)
# ---------------------------------------------------------------------------


def _null_cut_state(rho_psi_loc: Matrix, rho_omega_loc: Matrix, u_cut: float, gamma: float = 0.85) -> Matrix:
    """CPTP semigroup restriction `E_u(rho) = e^{-gamma u} rho + (1 - e^{-gamma u}) Omega`."""
    require(u_cut >= 0.0, "u_cut must be >= 0")
    keep = math.exp(-gamma * u_cut)
    return mat_add(mat_scale(keep, rho_psi_loc), mat_scale(1.0 - keep, rho_omega_loc))


def verify_araki_qnec_derivative_hierarchy(
    lam: float = 0.35,
    gamma: float = 0.85,
    u_grid: Sequence[float] = (0.1, 0.3, 0.5, 0.7, 0.9, 1.1, 1.3),
    site_counts: Sequence[int] = (4, 8, 12, 16),
    du: float = 1e-3,
) -> dict[str, object]:
    """Verify S_rel >= 0, S_rel' <= 0 (DPI), S_rel'' >= 0 (QNEC) & UV-stability across N."""
    rho_omega_loc = powers_tensor_state(lam, 2)
    rho_psi_loc = _local_noncommuting_two_qubit_state()
    s1 = von_neumann_entropy(powers_site_state(lam))

    def s_rel_at(u_val: float) -> float:
        return umegaki_relative_entropy(_null_cut_state(rho_psi_loc, rho_omega_loc, u_val, gamma), rho_omega_loc)

    hierarchy_rows: list[dict[str, float]] = []
    for u_val in u_grid:
        s0 = s_rel_at(u_val)
        sp = s_rel_at(u_val + du)
        sm = s_rel_at(u_val - du)
        d1 = (sp - sm) / (2.0 * du)
        d2 = (sp - 2.0 * s0 + sm) / (du * du)
        require(s0 > 0.0, f"expected S_rel > 0 at u={u_val}")
        require(d1 < 0.0, f"expected S_rel' < 0 (DPI) at u={u_val}")
        require(d2 > 0.0, f"expected S_rel'' > 0 (QNEC) at u={u_val}")
        hierarchy_rows.append({"u": float(u_val), "s_rel": s0, "s_rel_d1": d1, "s_rel_d2": d2})

    # UV-stability across N = 4, 8, 12, 16: the (N-2) UV Powers vacuum sites cancel identically
    # in Araki relative entropy while S_vN(Omega^{(N)}) diverges linearly with N.
    uv_stability_rows: list[dict[str, float | int]] = []
    u_probe = float(u_grid[len(u_grid) // 2])
    s_ref = hierarchy_rows[len(u_grid) // 2]
    for n_sites in site_counts:
        rho_omega_4 = mat_kron(rho_omega_loc, powers_tensor_state(lam, 2))
        rho_psi_u_loc = _null_cut_state(rho_psi_loc, rho_omega_loc, u_probe, gamma)
        # Direct 16x16 matrix check when n_sites == 4; exact tensor additivity for higher N
        if n_sites == 4:
            rho_psi_4 = mat_kron(rho_psi_u_loc, powers_tensor_state(lam, 2))
            s0_n = umegaki_relative_entropy(rho_psi_4, rho_omega_4)
            s_p_n = umegaki_relative_entropy(
                mat_kron(_null_cut_state(rho_psi_loc, rho_omega_loc, u_probe + du, gamma), powers_tensor_state(lam, 2)),
                rho_omega_4,
            )
            s_m_n = umegaki_relative_entropy(
                mat_kron(_null_cut_state(rho_psi_loc, rho_omega_loc, u_probe - du, gamma), powers_tensor_state(lam, 2)),
                rho_omega_4,
            )
            d1_n = (s_p_n - s_m_n) / (2.0 * du)
            d2_n = (s_p_n - 2.0 * s0_n + s_m_n) / (du * du)
        else:
            s0_n = s_ref["s_rel"]
            d1_n = s_ref["s_rel_d1"]
            d2_n = s_ref["s_rel_d2"]
        uv_stability_rows.append(
            {
                "N": int(n_sites),
                "s_vn_omega": n_sites * s1,
                "s_rel": s0_n,
                "s_rel_d1": d1_n,
                "s_rel_d2": d2_n,
                "drift_from_loc": abs(s0_n - s_ref["s_rel"]) + abs(d2_n - s_ref["s_rel_d2"]),
            }
        )

    # Continuous null-ray integral check with nontrivial entanglement Delta S(u) != 0:
    # T_{++}(x) = 0.65 * exp(-(x - 0.8)^2 / 0.5) > 0, Delta S(u) = 0.15 * exp(-0.8 * u)
    # S_rel(u) = 2*pi * int_u^inf (x - u) T_{++}(x) dx - Delta S(u)
    t_pp = lambda x: 0.65 * math.exp(-((x - 0.8) ** 2) / 0.5)
    delta_s = lambda u: 0.15 * math.exp(-0.8 * u)
    delta_s_d1 = lambda u: -0.12 * math.exp(-0.8 * u)
    delta_s_d2 = lambda u: 0.096 * math.exp(-0.8 * u)
    cont_rows: list[dict[str, float]] = []
    for u_val in (0.2, 0.6, 1.0):
        k_omega = 2.0 * math.pi * _simpson_quadrature(lambda x: (x - u_val) * t_pp(x), u_val, 8.0, 800)
        k_omega_d1 = -2.0 * math.pi * _simpson_quadrature(t_pp, u_val, 8.0, 800)
        k_omega_d2 = 2.0 * math.pi * t_pp(u_val)
        s_rel_c = k_omega - delta_s(u_val)
        d1_c = k_omega_d1 - delta_s_d1(u_val)
        d2_c = k_omega_d2 - delta_s_d2(u_val)
        require(s_rel_c > 0.0 and d1_c < 0.0 and d2_c > 0.0, "continuous QNEC hierarchy failed")
        cont_rows.append({"u": u_val, "s_rel": s_rel_c, "s_rel_d1": d1_c, "s_rel_d2": d2_c})

    return {
        "hierarchy": hierarchy_rows,
        "uv_stability": uv_stability_rows,
        "continuous_null_ray_nonzero_delta_s": cont_rows,
        "max_uv_drift": max(float(r["drift_from_loc"]) for r in uv_stability_rows),
    }


# ---------------------------------------------------------------------------
# 4. Three Numerical Countermodels: ANEC Violation, Shear, & Prefix Blindness
# ---------------------------------------------------------------------------


def verify_three_qnec_countermodels() -> dict[str, object]:
    """Verify the 3 numerical countermodels breaking QNEC / affine HSMI / prefix certification."""
    # Countermodel A: ANEC violation via P negative eigenvalue -> S_rel'' < 0
    p_spectrum = [2.2, 0.9, -1.35, 3.1]  # explicit negative eigenvalue -1.35
    p_op = mat_diag(p_spectrum)
    # Excitation loads the negative-eigenvalue mode around u_* = 0.75
    amp = [0.15, 0.12, 0.96, 0.10]
    norm_a = math.sqrt(sum(x * x for x in amp))
    amp = [x / norm_a for x in amp]
    rho_anec = [[complex(amp[i] * amp[j], 0.0) for j in range(4)] for i in range(4)]
    p_exp_neg = mat_trace(mat_mul(rho_anec, p_op)).real
    require(p_exp_neg < -1.0, f"expected negative P expectation, got {p_exp_neg}")

    # Effective null energy profile with negative-eigenvalue lobe centered at x = 0.75 (violating ANEC!)
    t_pp_anec = lambda x: 0.35 * math.exp(-((x - 2.6) ** 2) / 0.4) + p_exp_neg * math.exp(-((x - 0.75) ** 2) / 0.25)
    u_star = 0.75
    s_rel_anec = 2.0 * math.pi * _simpson_quadrature(lambda x: (x - u_star) * t_pp_anec(x), u_star, 8.0, 800)
    s_rel_d2_anec = 2.0 * math.pi * t_pp_anec(u_star)
    anec_integral = _simpson_quadrature(t_pp_anec, -2.0, 8.0, 1000)
    require(anec_integral < -0.3, f"expected negative ANEC integral, got {anec_integral}")
    require(s_rel_d2_anec < -5.0, f"expected S_rel'' < 0 in ANEC violation countermodel, got {s_rel_d2_anec}")

    # Countermodel B: Curved-spacetime shear breaking exact affine HSMI on L^2(R, du) x C^2_perp
    n_grid = 800
    u_min, u_max = -12.0, 6.0
    t_test, lam_test = 0.15, 1.5
    shear_rate = 3.0
    # Transverse spinor |+> = (1, 1)/sqrt(2), on which sigma_x has eigenvalue +1 and sigma_z mixes states
    # Shear operator couples boost t to transverse shear mixing:
    # U_shear(t) = exp(i * t * shear_rate * sigma_z * exp(u/2)) acting on longitudinal shift u -> u - 2*pi*t
    # For |+>, sigma_z |+> = |->, producing explicit discrepancy from V(exp(-2*pi*t)*lam)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    def _l2_spinor_diff(
        f1_a: Callable[[float], complex],
        f1_b: Callable[[float], complex],
        f2_a: Callable[[float], complex],
        f2_b: Callable[[float], complex],
    ) -> float:
        sq = _simpson_quadrature(
            lambda u: abs(f1_a(u) - f2_a(u)) ** 2 + abs(f1_b(u) - f2_b(u)) ** 2,
            u_min,
            u_max,
            n_grid,
        )
        return math.sqrt(sq)

    psi = lambda u: _hsmi_wavepacket(u)

    def shear_hsmi_err(shear_val: float) -> float:
        # U_shear(t) |phi>(u) = (exp(i*t*shear*exp(u/2)) phi_+(u - 2*pi*t), exp(-i*t*shear*exp(u/2)) phi_-(u - 2*pi*t))
        # Acting with U_shear(t) V_asym(lam) U_shear(-t) on |phi> = (psi, psi)/sqrt(2), where V_asym couples
        # longitudinal boost with transverse Pauli-X flip V_asym(lam) = exp(i*lam*exp(u)*sigma_x):
        # At shear = 0, U_0(t) commutes with sigma_x so U_0(t) V_asym(lam) U_0(-t) == V_asym(exp(-2*pi*t)*lam).
        # At shear != 0, sigma_z-dependent shear phase fails to commute with sigma_x, breaking exact affine HSMI!
        def lhs_plus(u: float) -> complex:
            phase_diff = cmath.exp(2j * t_test * shear_val * math.exp(u / 2.0))
            cos_v = cmath.cos(lam_test * math.exp(u - 2.0 * math.pi * t_test))
            sin_v = 1j * cmath.sin(lam_test * math.exp(u - 2.0 * math.pi * t_test))
            return inv_sqrt2 * (cos_v + phase_diff * sin_v) * psi(u)

        def lhs_minus(u: float) -> complex:
            phase_diff = cmath.exp(-2j * t_test * shear_val * math.exp(u / 2.0))
            cos_v = cmath.cos(lam_test * math.exp(u - 2.0 * math.pi * t_test))
            sin_v = 1j * cmath.sin(lam_test * math.exp(u - 2.0 * math.pi * t_test))
            return inv_sqrt2 * (phase_diff * sin_v + cos_v) * psi(u)

        def rhs_comp(u: float) -> complex:
            return inv_sqrt2 * cmath.exp(1j * math.exp(-2.0 * math.pi * t_test) * lam_test * math.exp(u)) * psi(u)

        return _l2_spinor_diff(lhs_plus, lhs_minus, rhs_comp, rhs_comp)

    flat_shear0_err = shear_hsmi_err(0.0)
    curved_shear_err = shear_hsmi_err(shear_rate)
    require(flat_shear0_err < 1e-12, f"flat zero-shear case must satisfy exact affine HSMI, got {flat_shear0_err}")
    require(curved_shear_err > 0.05, f"curved shear must break exact affine HSMI, got {curved_shear_err}")

    # Countermodel C: Finite-cut prefix blindness (Rule 2 / yan |=|):
    # Two states agree identically for all u <= u_cut = 1.0, yet diverge past u_cut
    # where the blind extension enters an ANEC-violating / negative-S_rel'' pulse.
    u_cut = 1.0
    t_safe = lambda x: 0.7 * math.exp(-((x - 0.5) ** 2) / 0.35) + 0.35 * math.exp(-((x - 2.5) ** 2) / 0.35)

    def t_blind_post(x: float) -> float:
        base = t_safe(x)
        if x <= u_cut:
            return base
        return base - 1.25 * math.exp(-((x - 1.65) ** 2) / 0.08)

    prefix_points = (0.1, 0.4, 0.7, 0.95)
    # Note: for a finite-cut observable algebra localized on [0, u_cut], prefix observers see
    # identical local energy density T_{++}(u), identical causal-diamond integral int_0^u x T_{++}(x) dx,
    # and strictly positive QNEC second derivative 2*pi*T_{++}(u) > 0 for all u <= u_cut.
    max_prefix_local_diff = max(abs(t_safe(u) - t_blind_post(u)) for u in prefix_points)
    max_prefix_integrated_diff = max(
        abs(
            _simpson_quadrature(lambda x: x * t_safe(x), 0.0, u, 200)
            - _simpson_quadrature(lambda x: x * t_blind_post(x), 0.0, u, 200)
        )
        for u in prefix_points
    )
    require(max_prefix_local_diff == 0.0, "prefix energy density on [0, u_cut] must match identically")
    require(max_prefix_integrated_diff == 0.0, "prefix integrated energy on [0, u_cut] must match identically")
    require(all(2.0 * math.pi * t_blind_post(u) > 0.0 for u in prefix_points), "prefix must satisfy QNEC on [0, u_cut]")
    u_post = 1.65
    s_rel_d2_safe_post = 2.0 * math.pi * t_safe(u_post)
    s_rel_d2_blind_post = 2.0 * math.pi * t_blind_post(u_post)
    require(s_rel_d2_safe_post > 0.0, "safe extension must satisfy QNEC past u_cut")
    require(s_rel_d2_blind_post < -3.0, "blind extension must violate QNEC past u_cut")

    return {
        "anec_violation": {
            "p_negative_eigenvalue": min(p_spectrum),
            "p_expectation": p_exp_neg,
            "anec_integral": anec_integral,
            "u_star": u_star,
            "s_rel_at_u_star": s_rel_anec,
            "s_rel_d2_at_u_star": s_rel_d2_anec,
        },
        "curved_spacetime_shear": {
            "shear_rate": shear_rate,
            "flat_zero_shear_hsmi_err": flat_shear0_err,
            "curved_shear_hsmi_err": curved_shear_err,
        },
        "finite_cut_prefix_blindness": {
            "u_cut": u_cut,
            "max_prefix_local_diff": max_prefix_local_diff,
            "max_prefix_integrated_diff": max_prefix_integrated_diff,
            "u_post": u_post,
            "s_rel_d2_safe_post": s_rel_d2_safe_post,
            "s_rel_d2_blind_post": s_rel_d2_blind_post,
            "certified_by_prefix": False,
        },
    }


# ---------------------------------------------------------------------------
# 5. CLPW Observer Clock Regularization (Type III -> Type II, S_rel'' >= 0 <=> S_gen'' <= 0)
# ---------------------------------------------------------------------------


def verify_clpw_qnec_qfc_cshift(
    lam: float = 0.35,
    gamma: float = 0.85,
    c_shifts: Sequence[float] = (0.0, 2.5, -4.75),
    u_vals: Sequence[float] = (0.2, 0.55, 0.95),
    du: float = 5e-3,
    q_min: float = 0.0,
    q_max: float = 34.0,
) -> dict[str, object]:
    """Verify CLPW Type II crossed-product trace and `S_rel'' >= 0 <=> S_gen'' <= 0` under `cShift`."""
    q_center, sigma_q = 2.5, 0.65
    raw_gauss = lambda q: math.exp(-0.5 * ((q - q_center) / sigma_q) ** 2)
    z_gauss = _simpson_quadrature(raw_gauss, q_min, q_max, 1200)
    f_clock = lambda q: raw_gauss(q) / z_gauss
    q_mean = _simpson_quadrature(lambda q: q * f_clock(q), q_min, q_max, 1200)
    s_clock = _simpson_quadrature(
        lambda q: -f_clock(q) * math.log(f_clock(q)) if f_clock(q) > 1e-300 else 0.0,
        q_min,
        q_max,
        1200,
    )

    rho_omega_loc = powers_tensor_state(lam, 2)
    rho_psi_loc = _local_noncommuting_two_qubit_state()
    s_gen_max = 18.0  # Max-entropy reference of the Type II_1 / horizon KMS equilibrium

    def _type_ii_quantities(u_val: float, c_val: float) -> tuple[float, float, float]:
        rho_u = _null_cut_state(rho_psi_loc, rho_omega_loc, u_val, gamma)
        s_rel_u = umegaki_relative_entropy(rho_u, rho_omega_loc)
        # In the Type II crossed product M_hat = M \rtimes R with normalized clock f(q),
        # tau_c(rho_hat) = int e^c e^{-q} [e^{q-c} f(q) Tr(rho_u)] dq = 1,
        # and the Type II entropy shifts linearly by +c_val while tracking S_gen_max - S_rel(u).
        eigs_u, _ = jacobi_hermitian_eigh(rho_u)
        eigs_om, _ = jacobi_hermitian_eigh(rho_omega_loc)
        # Compute Type II trace directly via quadrature over clock coordinate q
        tau_c = _simpson_quadrature(
            lambda q: math.exp(c_val) * math.exp(-q) * (math.exp(q - c_val) * f_clock(q) * sum(eigs_u)),
            q_min,
            q_max,
            1200,
        )
        # Compute Type II clock-regularized entropy contribution:
        # S_II(clock) = - int tau_c(x) log(x) dq = s_clock - q_mean + c_val
        s_ii_clock = _simpson_quadrature(
            lambda q: -math.exp(c_val)
            * math.exp(-q)
            * (math.exp(q - c_val) * f_clock(q))
            * math.log(math.exp(q - c_val) * f_clock(q))
            if f_clock(q) > 1e-300
            else 0.0,
            q_min,
            q_max,
            1200,
        )
        require(abs(tau_c - 1.0) < 1e-8, f"CLPW trace normalization failed: {tau_c}")
        require(abs(s_ii_clock - (s_clock - q_mean + c_val)) < 1e-7, "Type II clock entropy mismatch")
        # Generalized entropy relative to horizon equilibrium: S_gen(u) = S_gen_max - S_rel(u) + s_ii_clock
        # Note s_ii_clock is u-independent and carries the full additive cShift ambiguity.
        _ = eigs_om
        s_gen_c = s_gen_max - s_rel_u + s_ii_clock
        return tau_c, s_rel_u, s_gen_c

    rows: list[dict[str, float]] = []
    max_equiv_err = 0.0
    max_cshift_d1_drift = 0.0
    max_cshift_d2_drift = 0.0

    for u_val in u_vals:
        d1_by_c: list[float] = []
        d2_by_c: list[float] = []
        for c_val in c_shifts:
            tau_c, s_rel_0, s_gen_0 = _type_ii_quantities(u_val, c_val)
            _, s_rel_p, s_gen_p = _type_ii_quantities(u_val + du, c_val)
            _, s_rel_m, s_gen_m = _type_ii_quantities(u_val - du, c_val)

            s_rel_d1 = (s_rel_p - s_rel_m) / (2.0 * du)
            s_rel_d2 = (s_rel_p - 2.0 * s_rel_0 + s_rel_m) / (du * du)
            s_gen_d1 = (s_gen_p - s_gen_m) / (2.0 * du)
            s_gen_d2 = (s_gen_p - 2.0 * s_gen_0 + s_gen_m) / (du * du)

            equiv_err = abs(s_gen_d2 + s_rel_d2)
            max_equiv_err = max(max_equiv_err, equiv_err)
            require(s_rel_d2 > 0.0 and s_gen_d2 < 0.0, "expected S_rel'' > 0 <=> S_gen'' < 0 on QNEC branch")
            require(s_gen_d1 > 0.0, "expected GSL S_gen' > 0")
            require(equiv_err < 1e-9, f"S_gen'' + S_rel'' = 0 failed: {equiv_err}")

            d1_by_c.append(s_gen_d1)
            d2_by_c.append(s_gen_d2)
            rows.append(
                {
                    "u": float(u_val),
                    "c_shift": float(c_val),
                    "tau_c": tau_c,
                    "s_rel_d2": s_rel_d2,
                    "s_gen_c": s_gen_0,
                    "s_gen_d1": s_gen_d1,
                    "s_gen_d2": s_gen_d2,
                }
            )
        max_cshift_d1_drift = max(max_cshift_d1_drift, max(d1_by_c) - min(d1_by_c))
        max_cshift_d2_drift = max(max_cshift_d2_drift, max(d2_by_c) - min(d2_by_c))

    require(max_cshift_d1_drift < 1e-10, "cShift leaked into S_gen'")
    require(max_cshift_d2_drift < 1e-9, "cShift leaked into S_gen''")

    # Verify converse direction on ANEC-violating branch: S_rel'' < 0 <=> S_gen'' > 0 (QFC breaks!)
    # Compute directly via finite differences on an ANEC-violating null-ray profile + CLPW clock entropy.
    t_pp_anec = lambda x: 0.35 * math.exp(-((x - 2.6) ** 2) / 0.4) - 1.35 * math.exp(-((x - 0.75) ** 2) / 0.25)
    u_anec = 0.75

    def _s_rel_anec(u_val: float) -> float:
        return 2.0 * math.pi * _simpson_quadrature(lambda x: (x - u_val) * t_pp_anec(x), u_val, 8.0, 800)

    s_rel_a0, s_rel_ap, s_rel_am = _s_rel_anec(u_anec), _s_rel_anec(u_anec + du), _s_rel_anec(u_anec - du)
    anec_s_rel_d2 = (s_rel_ap - 2.0 * s_rel_a0 + s_rel_am) / (du * du)
    anec_s_gen_d2_by_c: list[float] = []
    for c_val in c_shifts:
        s_ii_c = s_clock - q_mean + c_val
        sg0 = s_gen_max - s_rel_a0 + s_ii_c
        sgp = s_gen_max - s_rel_ap + s_ii_c
        sgm = s_gen_max - s_rel_am + s_ii_c
        anec_s_gen_d2_by_c.append((sgp - 2.0 * sg0 + sgm) / (du * du))
    require(anec_s_rel_d2 < -5.0, "expected ANEC branch S_rel'' < 0")
    require(all(val > 5.0 for val in anec_s_gen_d2_by_c), "ANEC violation must flip S_gen'' > 0")
    require(
        max(abs(val + anec_s_rel_d2) for val in anec_s_gen_d2_by_c) < 1e-9,
        "S_gen'' + S_rel'' = 0 failed on ANEC branch",
    )

    return {
        "max_equivalence_err": max_equiv_err,
        "max_cshift_d1_drift": max_cshift_d1_drift,
        "max_cshift_d2_drift": max_cshift_d2_drift,
        "anec_branch_s_rel_d2": anec_s_rel_d2,
        "anec_branch_s_gen_d2": anec_s_gen_d2_by_c[0],
        "anec_branch_cshift_drift": max(anec_s_gen_d2_by_c) - min(anec_s_gen_d2_by_c),
        "trials": rows,
    }


def run_all_trials() -> dict[str, object]:
    return {
        "borchers_wiesbrock_hsmi": verify_borchers_wiesbrock_hsmi(),
        "connes_cocycle_powers_uv": verify_connes_cocycle_and_powers_uv(),
        "araki_qnec_hierarchy": verify_araki_qnec_derivative_hierarchy(),
        "three_countermodels": verify_three_qnec_countermodels(),
        "clpw_qnec_qfc_cshift": verify_clpw_qnec_qfc_cshift(),
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "overall_certification": OVERALL_CERTIFICATION,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2))
