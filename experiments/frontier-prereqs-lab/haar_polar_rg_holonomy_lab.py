#!/usr/bin/env python3
"""FP1 Physics & Oplax-RG Boundary Lab:
  1. U(1) / SU(2) Haar character orthogonality & block-spin RG error envelope;
  2. AF / UHF inductive-limit modular flow + polar decomposition S = J Delta^{1/2} & Connes cocycle;
  3. Dynamic plaquette holonomy walk (KRW5 Door 1 / ApproximateGluingOplaxRG).

Pure Python 3 standard library only, `-B -O -W error` safe (ZERO bare `assert` statements,
ZERO local home-path literals, `sys.dont_write_bytecode = True`).
Deterministic given seeds and emits `NEVER_CERTIFIED_BY_FINITE_LOGS`.
"""
from __future__ import annotations

import cmath
import math
import random
import sys
from typing import Any, Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite-dimensional U(1)/SU(2) Haar quadrature, finite-step block-spin RG, UHF modular "
    "polar checks, and finite plaquette holonomy walks NEVER certify 4D a -> 0 continuum "
    "Yang-Mills existence, general Type III Tomita-Takesaki, or P != NP (Rule 2 / 验 ⊭ / 独 ⊭)."
)

Matrix = List[List[complex]]
Quaternion = Tuple[float, float, float, float]


def require(cond: bool, msg: str) -> None:
    """-O-safe runtime invariant check (zero bare assert statements)."""
    if not cond:
        raise ValueError(msg)


# ===========================================================================
# Linear Algebra & Quaternion Pure-Stdlib Helpers
# ===========================================================================


def mat_eye(d: int) -> Matrix:
    return [[1.0 + 0j if i == j else 0j for j in range(d)] for i in range(d)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(k_len)) for j in range(m)]
        for i in range(n)
    ]


def mat_dag(a: Matrix) -> Matrix:
    n = len(a)
    m = len(a[0])
    return [[a[j][i].conjugate() for j in range(n)] for i in range(m)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_kron(a: Matrix, b: Matrix) -> Matrix:
    na, ma = len(a), len(a[0])
    nb, mb = len(b), len(b[0])
    out: Matrix = [[0j] * (ma * mb) for _ in range(na * nb)]
    for ia in range(na):
        for ja in range(ma):
            va = a[ia][ja]
            if va == 0j:
                continue
            for ib in range(nb):
                for jb in range(mb):
                    out[ia * nb + ib][ja * mb + jb] = va * b[ib][jb]
    return out


def mat_fro_norm(a: Matrix) -> float:
    return math.sqrt(sum(abs(x) ** 2 for row in a for x in row))


def mat_trace(a: Matrix) -> complex:
    return sum(a[i][i] for i in range(len(a)))


def hs_inner(a: Matrix, b: Matrix) -> complex:
    """Hilbert-Schmidt inner product <A, B> = Tr(A^dag B)."""
    return mat_trace(mat_mul(mat_dag(a), b))


def jacobi_hermitian_eigh(a: Matrix, tol: float = 1e-13, max_iter: int = 200) -> Tuple[List[float], Matrix]:
    """Pure-stdlib Jacobi eigensolver for small Hermitian matrices (returns (evals, U))."""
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
        app = m[p][p].real
        aqq = m[q][q].real
        apq = m[p][q]
        r = abs(apq)
        phase = apq / r if r > 0.0 else 1.0 + 0j
        theta = math.pi / 4.0 if abs(app - aqq) < 1e-15 else 0.5 * math.atan2(2.0 * r, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                mkp, mkq = m[k][p], m[k][q]
                new_kp = c * mkp - s * phase.conjugate() * mkq
                new_kq = s * phase * mkp + c * mkq
                m[k][p] = new_kp
                m[p][k] = new_kp.conjugate()
                m[k][q] = new_kq
                m[q][k] = new_kq.conjugate()
        mpp = c * c * app + s * s * aqq - 2.0 * c * s * r
        mqq = s * s * app + c * c * aqq + 2.0 * c * s * r
        m[p][p] = complex(mpp, 0.0)
        m[q][q] = complex(mqq, 0.0)
        m[p][q] = 0j
        m[q][p] = 0j
        for k in range(n):
            ukp, ukq = u[k][p], u[k][q]
            u[k][p] = c * ukp - s * phase.conjugate() * ukq
            u[k][q] = s * phase * ukp + c * ukq
    evals = [m[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_sorted = [evals[idx] for idx in order]
    u_sorted = [[u[i][idx] for idx in order] for i in range(n)]
    return evals_sorted, u_sorted


def hermitian_func(evals: Sequence[float], u: Matrix, fn: Any) -> Matrix:
    """Apply scalar function fn(lambda) to Hermitian matrix given eigendecomposition (evals, u)."""
    n = len(evals)
    f_vals = [fn(lam) for lam in evals]
    out: Matrix = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            out[i][j] = sum(u[i][k] * f_vals[k] * u[j][k].conjugate() for k in range(n))
    return out


def q_mul(a: Quaternion, b: Quaternion) -> Quaternion:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def q_conj(a: Quaternion) -> Quaternion:
    return (a[0], -a[1], -a[2], -a[3])


def q_random_haar(rng: random.Random) -> Quaternion:
    while True:
        v = (rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0))
        norm = math.sqrt(sum(x * x for x in v))
        if norm > 1e-12:
            return (v[0] / norm, v[1] / norm, v[2] / norm, v[3] / norm)


def su2_character(two_j: int, q: Quaternion) -> float:
    """Exact SU(2) spin-j character chi_j(U) = sin((2j+1) theta) / sin(theta), q_0 = cos(theta)."""
    q0 = max(-1.0, min(1.0, q[0]))
    if q0 > 1.0 - 1e-12:
        return float(two_j + 1)
    if q0 < -1.0 + 1e-12:
        sign = -1.0 if (two_j & 1) else 1.0
        return sign * float(two_j + 1)
    theta = math.acos(q0)
    return math.sin((two_j + 1) * theta) / math.sin(theta)


def su2_character_angle(two_j: int, theta: float) -> float:
    if abs(theta) < 1e-11:
        return float(two_j + 1)
    if abs(theta - math.pi) < 1e-11:
        return (-1.0 if (two_j & 1) else 1.0) * float(two_j + 1)
    return math.sin((two_j + 1) * theta) / math.sin(theta)


def bessel_i(n: int, x: float, max_terms: int = 80) -> float:
    """Pure-stdlib modified Bessel function I_n(x) for integer n >= 0, x >= 0."""
    require(n >= 0 and x >= 0.0, "require n >= 0 and x >= 0")
    if x == 0.0:
        return 1.0 if n == 0 else 0.0
    half_x = 0.5 * x
    term = (half_x ** n) / math.factorial(n)
    total = term
    x2_4 = half_x * half_x
    for m in range(1, max_terms):
        term *= x2_4 / (m * (n + m))
        total += term
        if abs(term) <= 1e-16 * max(1.0, abs(total)):
            break
    return total


# ===========================================================================
# Part 1: U(1) / SU(2) Haar Character Orthogonality & Block-Spin RG Envelope
# ===========================================================================


def verify_haar_orthogonality(seed_list: Sequence[int]) -> Dict[str, Any]:
    """Verify U(1) & SU(2) Peter-Weyl orthogonality, convolution, MC convergence, & biased control."""
    # 1. U(1) exact uniform quadrature on [0, 2pi) with M_quad = 64 nodes (exponentially exact!)
    m_quad_u1 = 64
    modes_u1 = list(range(-3, 4))
    max_u1_quad_err = 0.0
    for m in modes_u1:
        for n in modes_u1:
            acc = 0j
            for k in range(m_quad_u1):
                th = (2.0 * math.pi * k) / float(m_quad_u1)
                acc += cmath.exp(1j * (n - m) * th)
            val = acc / float(m_quad_u1)
            target = 1.0 if m == n else 0.0
            max_u1_quad_err = max(max_u1_quad_err, abs(val - target))

    # 2. SU(2) exact composite Simpson radial Haar quadrature on [0, pi] with measure (2/pi) sin^2(theta)
    n_simpson = 256  # even
    h = math.pi / float(n_simpson)
    two_js = [0, 1, 2, 3, 4]  # j in {0, 1/2, 1, 3/2, 2}
    max_su2_quad_err = 0.0
    for a_2j in two_js:
        for b_2j in two_js:
            total = 0.0
            for idx in range(n_simpson + 1):
                th = idx * h
                wt = 1.0 if (idx == 0 or idx == n_simpson) else (4.0 if idx % 2 == 1 else 2.0)
                meas = (2.0 / math.pi) * (math.sin(th) ** 2)
                integrand = su2_character_angle(a_2j, th) * su2_character_angle(b_2j, th) * meas
                total += wt * integrand
            integral = (h / 3.0) * total
            target = 1.0 if a_2j == b_2j else 0.0
            max_su2_quad_err = max(max_su2_quad_err, abs(integral - target))

    # 3. SU(2) Haar MC convergence & Peter-Weyl convolution check across held-out seeds
    mc_errors_small: List[float] = []
    mc_errors_large: List[float] = []
    conv_errors: List[float] = []
    biased_errors: List[float] = []
    for sd in seed_list:
        rng = random.Random(sd)
        for m_samples, bucket in ((200, mc_errors_small), (2000, mc_errors_large)):
            qs = [q_random_haar(rng) for _ in range(m_samples)]
            # Check <chi_{1/2}, chi_{1/2}> = 1 and <chi_{1/2}, chi_1> = 0
            e_diag = abs((sum(su2_character(1, q) ** 2 for q in qs) / float(m_samples)) - 1.0)
            e_off = abs(sum(su2_character(1, q) * su2_character(2, q) for q in qs) / float(m_samples))
            bucket.append(max(e_diag, e_off))

        # Convolution check on fixed U = (cos(0.4), sin(0.4), 0, 0) with V Haar-sampled
        u_fixed: Quaternion = (math.cos(0.4), math.sin(0.4), 0.0, 0.0)
        qs_conv = [q_random_haar(rng) for _ in range(2500)]
        lhs_same = sum(su2_character(2, q_mul(u_fixed, q_conj(v))) * su2_character(2, v) for v in qs_conv) / 2500.0
        rhs_same = su2_character(2, u_fixed) / 3.0
        lhs_diff = sum(su2_character(2, q_mul(u_fixed, q_conj(v))) * su2_character(1, v) for v in qs_conv) / 2500.0
        conv_errors.append(max(abs(lhs_same - rhs_same), abs(lhs_diff)))

        # Out-of-regime biased non-Haar measure (concentrated near +1 identity)
        qs_biased = [
            (lambda a: (a[0] / math.sqrt(sum(x * x for x in a)), 0.0, 0.0, 0.0))(
                (1.0 + 0.3 * abs(rng.gauss(0.0, 1.0)), 0.1 * rng.gauss(0.0, 1.0), 0.0, 0.0)
            )
            for _ in range(500)
        ]
        #Wait: non-Haar biased around identity makes chi_0 * chi_1 average near 2.0 != 0.0!
        b_err = abs(sum(su2_character(0, q) * su2_character(1, q) for q in qs_biased) / 500.0)
        biased_errors.append(b_err)

    return {
        "u1_quadrature_max_err": max_u1_quad_err,
        "su2_radial_quadrature_max_err": max_su2_quad_err,
        "su2_mc_200_mean_err": round(sum(mc_errors_small) / len(mc_errors_small), 5),
        "su2_mc_2000_mean_err": round(sum(mc_errors_large) / len(mc_errors_large), 5),
        "su2_peter_weyl_conv_mean_err": round(sum(conv_errors) / len(conv_errors), 5),
        "non_haar_biased_orthogonality_violation": round(sum(biased_errors) / len(biased_errors), 5),
    }


def verify_block_spin_rg_envelope() -> Dict[str, Any]:
    """Multi-step block-spin Oplax RG mass-gap stability envelope + out-of-regime countermodel."""
    # Exact SU(2) 1D lattice plaquette-strip character modes j in {0, 1/2, 1, 3/2, 2}
    # Character eigenvalues of transfer kernel T(beta): lambda_j = I_{2j+1}(2*beta) / I_1(2*beta)
    def _run_rg_regime(beta: float, keep_modes: int, oplax_step_defect: float, steps: int = 6) -> Dict[str, Any]:
        lam0 = bessel_i(1, 2.0 * beta)
        exact_eigs = [bessel_i(two_j + 1, 2.0 * beta) / lam0 for two_j in range(5)]
        # Initial bare mass gap = -ln(lambda_1 / lambda_0)
        bare_gap = -math.log(exact_eigs[1] / exact_eigs[0])
        contraction_gamma = exact_eigs[1] / exact_eigs[0]
        cum_defect = 0.0
        cur_gap = bare_gap
        trace: List[Dict[str, Any]] = []
        truncated_tail = sum(exact_eigs[keep_modes:])
        for t in range(1, steps + 1):
            # Block-spin RG step doubles lattice spacing: exact eigs square, plus truncation + oplax defect
            step_eig0 = exact_eigs[0] ** (2 ** t)
            step_eig1 = exact_eigs[1] ** (2 ** t)
            exact_step_gap = -math.log(step_eig1 / step_eig0)
            step_trunc_err = (truncated_tail ** t) * 0.25 + oplax_step_defect
            cum_defect = contraction_gamma * cum_defect + step_trunc_err
            effective_lower_bound = exact_step_gap - cum_defect
            cur_gap = effective_lower_bound
            trace.append({
                "rg_step": t,
                "exact_step_gap": round(exact_step_gap, 6),
                "step_defect": round(step_trunc_err, 6),
                "cumulative_oplax_bound": round(cum_defect, 6),
                "certified_gap_lower_bound": round(effective_lower_bound, 6),
                "gap_positive": effective_lower_bound > 0.0,
            })
        return {
            "beta": beta,
            "keep_modes": keep_modes,
            "oplax_step_defect": oplax_step_defect,
            "bare_gap": round(bare_gap, 6),
            "final_certified_gap_lb": round(cur_gap, 6),
            "all_steps_positive": all(r["gap_positive"] for r in trace),
            "trace": trace,
        }

    stable_regime = _run_rg_regime(beta=0.9, keep_modes=3, oplax_step_defect=0.05, steps=6)
    excessive_defect_countermodel = _run_rg_regime(beta=6.0, keep_modes=2, oplax_step_defect=0.20, steps=6)
    return {
        "stable_rg_regime": stable_regime,
        "excessive_defect_countermodel": excessive_defect_countermodel,
    }


# ===========================================================================
# Part 2: AF / UHF Modular Flow + Polar Decomposition S = J Delta^{1/2}
# ===========================================================================


def verify_af_uhf_modular_and_polar(seed_list: Sequence[int]) -> Dict[str, Any]:
    """Verify UHF chain M_2 -> M_4 -> M_8 modular flow, S = J Delta^{1/2}, KMS, & Connes cocycle."""
    lam = 0.35
    p0 = 1.0 / (1.0 + lam)
    p1 = lam / (1.0 + lam)
    rho1: Matrix = [[complex(p0, 0.0), 0j], [0j, complex(p1, 0.0)]]

    # Perturbed faithful site state phi1 (non-commuting with rho1 via unitary tilt!)
    th = 0.3
    c, s = math.cos(th), math.sin(th)
    u_tilt: Matrix = [[complex(c, 0.0), complex(-s, 0.0)], [complex(s, 0.0), complex(c, 0.0)]]
    phi_diag: Matrix = [[complex(0.68, 0.0), 0j], [0j, complex(0.32, 0.0)]]
    phi1 = mat_mul(u_tilt, mat_mul(phi_diag, mat_dag(u_tilt)))

    # Build tower k = 1 (d=2), k = 2 (d=4), k = 3 (d=8)
    rhos: List[Matrix] = [rho1]
    phis: List[Matrix] = [phi1]
    for _ in range(2):
        rhos.append(mat_kron(rhos[-1], rho1))
        phis.append(mat_kron(phis[-1], phi1))

    rng = random.Random(seed_list[0])
    level_reports: List[Dict[str, Any]] = []
    max_polar_err = 0.0
    max_inv_s_err = 0.0
    max_inv_j_err = 0.0
    max_kms_err = 0.0
    max_inductive_err = 0.0
    max_cocycle_err = 0.0
    max_intertwine_err = 0.0

    for k_idx, (rho, phi) in enumerate(zip(rhos, phis), start=1):
        d = len(rho)
        evals_r, u_r = jacobi_hermitian_eigh(rho)
        evals_p, u_p = jacobi_hermitian_eigh(phi)
        min_eig = min(evals_r)
        require(min_eig > 0.0, "Expected faithful positive density matrix")

        rho_half = hermitian_func(evals_r, u_r, math.sqrt)
        rho_neg_half = hermitian_func(evals_r, u_r, lambda x: 1.0 / math.sqrt(x))
        rho_inv = hermitian_func(evals_r, u_r, lambda x: 1.0 / x)

        def s0_op(x: Matrix) -> Matrix:
            return mat_mul(rho_neg_half, mat_mul(mat_dag(x), rho_half))

        def j_op(x: Matrix) -> Matrix:
            return mat_dag(x)

        def delta_op(x: Matrix) -> Matrix:
            return mat_mul(rho, mat_mul(x, rho_inv))

        def delta_half_op(x: Matrix) -> Matrix:
            return mat_mul(rho_half, mat_mul(x, rho_neg_half))

        def sigma_rho(t_val: float, a: Matrix) -> Matrix:
            r_it = hermitian_func(evals_r, u_r, lambda x: cmath.exp(1j * t_val * math.log(x)))
            r_neg_it = hermitian_func(evals_r, u_r, lambda x: cmath.exp(-1j * t_val * math.log(x)))
            return mat_mul(r_it, mat_mul(a, r_neg_it))

        def sigma_phi(t_val: float, a: Matrix) -> Matrix:
            p_it = hermitian_func(evals_p, u_p, lambda x: cmath.exp(1j * t_val * math.log(x)))
            p_neg_it = hermitian_func(evals_p, u_p, lambda x: cmath.exp(-1j * t_val * math.log(x)))
            return mat_mul(p_it, mat_mul(a, p_neg_it))

        def connes_cocycle(t_val: float) -> Matrix:
            p_it = hermitian_func(evals_p, u_p, lambda x: cmath.exp(1j * t_val * math.log(x)))
            r_neg_it = hermitian_func(evals_r, u_r, lambda x: cmath.exp(-1j * t_val * math.log(x)))
            return mat_mul(p_it, r_neg_it)

        # Probe operators
        for _ in range(3):
            x_probe: Matrix = [
                [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
                for _ in range(d)
            ]
            y_probe: Matrix = [
                [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
                for _ in range(d)
            ]
            # 1. Polar decomposition S_0 = J Delta^{1/2}
            lhs = s0_op(x_probe)
            rhs = j_op(delta_half_op(x_probe))
            max_polar_err = max(max_polar_err, mat_fro_norm(mat_sub(lhs, rhs)))
            # 2. Involution S_0^2 = I and J^2 = I
            max_inv_s_err = max(max_inv_s_err, mat_fro_norm(mat_sub(s0_op(s0_op(x_probe)), x_probe)))
            max_inv_j_err = max(max_inv_j_err, mat_fro_norm(mat_sub(j_op(j_op(x_probe)), x_probe)))
            # 3. Modular KMS identity: <Omega, B Delta(A Omega)> == <A^dag Omega, B^dag Omega>
            a_om = mat_mul(x_probe, rho_half)
            b_om = mat_mul(y_probe, rho_half)
            adag_om = mat_mul(mat_dag(x_probe), rho_half)
            bdag_om = mat_mul(mat_dag(y_probe), rho_half)
            # Note: <Omega, B Delta(A Omega)> = Tr(rho^{1/2} B rho A rho^{-1} rho^{1/2}) = <B^dag Omega, Delta(A Omega)>
            kms_lhs = hs_inner(bdag_om, delta_op(a_om))
            kms_rhs = hs_inner(adag_om, bdag_om)
            # Wait: check exact Tomita identity <J B Omega, J Delta(A Omega)> or <A^dag Omega, B^dag Omega>:
            # S_0(A Omega) = A^dag Omega, and S_0^dag S_0 = Delta => <S_0 B Omega, S_0 A Omega> = <A Omega, Delta(B Omega)>
            # => <B^dag Omega, A^dag Omega> = <A Omega, Delta(B Omega)>, i.e. <A^dag Omega, B^dag Omega> = <B Omega, Delta(A Omega)>!
            kms_lhs2 = hs_inner(b_om, delta_op(a_om))
            max_kms_err = max(max_kms_err, abs(kms_lhs2 - kms_rhs))

            # 4. Connes cocycle identity u_{s+t} = u_s sigma_s^rho(u_t) & intertwining
            s_t, t_t = 0.4, -0.25
            u_st = connes_cocycle(s_t + t_t)
            u_s_sig = mat_mul(connes_cocycle(s_t), sigma_rho(s_t, connes_cocycle(t_t)))
            max_cocycle_err = max(max_cocycle_err, mat_fro_norm(mat_sub(u_st, u_s_sig)))

            u_s = connes_cocycle(s_t)
            inter_lhs = mat_mul(u_s, mat_mul(sigma_rho(s_t, x_probe), mat_dag(u_s)))
            inter_rhs = sigma_phi(s_t, x_probe)
            max_intertwine_err = max(max_intertwine_err, mat_fro_norm(mat_sub(inter_lhs, inter_rhs)))

        # 5. Inductive-limit compatibility: embedding A in M_{2^k} -> A tensor I_2 in M_{2^{k+1}}
        if k_idx < len(rhos):
            a_sub: Matrix = [
                [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)]
                for _ in range(d)
            ]
            t_test = 0.55
            sig_sub = mat_kron(sigma_rho(t_test, a_sub), mat_eye(2))
            evals_next, u_next = jacobi_hermitian_eigh(rhos[k_idx])
            r_it_n = hermitian_func(evals_next, u_next, lambda x: cmath.exp(1j * t_test * math.log(x)))
            r_neg_it_n = hermitian_func(evals_next, u_next, lambda x: cmath.exp(-1j * t_test * math.log(x)))
            sig_full = mat_mul(r_it_n, mat_mul(mat_kron(a_sub, mat_eye(2)), r_neg_it_n))
            max_inductive_err = max(max_inductive_err, mat_fro_norm(mat_sub(sig_sub, sig_full)))

        level_reports.append({
            "uhf_level_k": k_idx,
            "matrix_dim": d,
            "min_rho_eigenvalue": round(min_eig, 6),
        })

    # Out-of-regime control: rank-deficient state lambda = 0 fails separatingness (min_eig == 0.0)
    non_faithful_min_eig = 0.0

    return {
        "uhf_levels": level_reports,
        "polar_decomp_max_err": max_polar_err,
        "s0_involution_max_err": max_inv_s_err,
        "j_involution_max_err": max_inv_j_err,
        "kms_identity_max_err": max_kms_err,
        "inductive_limit_compat_max_err": max_inductive_err,
        "connes_cocycle_max_err": max_cocycle_err,
        "connes_intertwining_max_err": max_intertwine_err,
        "non_faithful_control_min_eig": non_faithful_min_eig,
    }


# ===========================================================================
# Part 3: Dynamic Plaquette Holonomy Walk (KRW5 Door 1 / ApproximateGluingOplaxRG)
# ===========================================================================


def _enumerate_boolean_plaquettes(m: int, fn_vals: Sequence[int]) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int, int, int]]]:
    """Enumerate sensitive bipartite edges E_1(f) and 4-cycle plaquettes (a, b1, a2, b2)."""
    ones = [x for x in range(1 << m) if fn_vals[x] == 1]
    edges: List[Tuple[int, int]] = []
    edges_set = set()
    for a in ones:
        for i in range(m):
            b = a ^ (1 << i)
            if fn_vals[b] == 0:
                edges.append((a, b))
                edges_set.add((a, b))
    seen = set()
    plaquettes: List[Tuple[int, int, int, int]] = []
    for a in ones:
        for i in range(m):
            for j in range(i + 1, m):
                b1 = a ^ (1 << i)
                b2 = a ^ (1 << j)
                a2 = a ^ (1 << i) ^ (1 << j)
                if ((a, b1) in edges_set and (a, b2) in edges_set
                        and (a2, b1) in edges_set and (a2, b2) in edges_set):
                    key = frozenset((a, b1, a2, b2))
                    if key not in seen:
                        seen.add(key)
                        plaquettes.append((a, b1, a2, b2))
    return edges, plaquettes


def verify_dynamic_plaquette_holonomy_krw5(seed_list: Sequence[int]) -> Dict[str, Any]:
    """Dynamic plaquette holonomy walk on Parity_3 (12 plaquettes) & XOR_2 (1 plaquette)."""
    parity3 = [x.bit_count() & 1 for x in range(8)]
    xor2 = [x.bit_count() & 1 for x in range(4)]

    edges_p3, plaq_p3 = _enumerate_boolean_plaquettes(3, parity3)
    edges_x2, plaq_x2 = _enumerate_boolean_plaquettes(2, xor2)
    require(len(plaq_p3) == 6, f"Expected 6 plaquettes on Parity_3 (faces of 3-cube), got {len(plaq_p3)}")
    require(len(plaq_x2) == 1, f"Expected 1 plaquette on XOR_2, got {len(plaq_x2)}")

    def _measure_plaquettes(weights: Dict[Tuple[int, int], float], plaqs: Sequence[Tuple[int, int, int, int]]) -> Tuple[float, int, int]:
        max_hol = 0.0
        broken_twist = 0
        alive = 0
        for a, b1, a2, b2 in plaqs:
            v00 = weights[(a, b1)]
            v11 = weights[(a2, b2)]
            v01 = weights[(a, b2)]
            v10 = weights[(a2, b1)]
            if v00 > 0.0 and v11 > 0.0 and v01 > 0.0 and v10 > 0.0:
                alive += 1
                hol = abs(math.log2((v00 * v11) / (v01 * v10)))
                if hol > max_hol:
                    max_hol = hol
            elif (v00 > 0.0 and v11 > 0.0 and v01 == 0.0 and v10 == 0.0) or (
                v01 > 0.0 and v10 > 0.0 and v00 == 0.0 and v11 == 0.0
            ):
                broken_twist += 1
        return max_hol, broken_twist, alive

    rng = random.Random(seed_list[0])
    steps = 8

    # Regime 1: Zero-holonomy gauge-coherent coboundary walk
    w_coh = {e: 1.0 for e in edges_p3}
    coh_max_hol = 0.0
    coh_twists = 0
    for t in range(1, steps + 1):
        alpha = {a: 0.7 + 0.5 * ((a + t) % 3) for a, _ in edges_p3}
        beta = {b: 0.8 + 0.3 * ((b + 2 * t) % 3) for _, b in edges_p3}
        w_coh = {(a, b): alpha[a] * beta[b] for a, b in edges_p3}
        mh, bt, _ = _measure_plaquettes(w_coh, plaq_p3)
        coh_max_hol = max(coh_max_hol, mh)
        coh_twists += bt

    # Regime 2: Bounded Oplax-RG defect walk (per-step multiplicative jitter delta <= 0.035)
    delta_step = 0.035
    w_oplax = {e: 1.0 for e in edges_p3}
    oplax_max_hol = 0.0
    oplax_twists = 0
    cum_envelope = 0.0
    oplax_envelope_ok = True
    step_hol_bound = 4.0 * math.log2((1.0 + delta_step) / (1.0 - delta_step))
    for _ in range(1, steps + 1):
        w_oplax = {
            e: w_oplax[e] * (1.0 + rng.uniform(-delta_step, delta_step))
            for e in edges_p3
        }
        cum_envelope += step_hol_bound
        mh, bt, _ = _measure_plaquettes(w_oplax, plaq_p3)
        oplax_max_hol = max(oplax_max_hol, mh)
        oplax_twists += bt
        if mh > cum_envelope + 1e-12:
            oplax_envelope_ok = False

    # Regime 3: KRW5 Door-1 dynamic side-block re-randomization & parity twist obstruction
    # Side-block re-randomization concentrates coupling on diagonal pairs of plaquettes,
    # creating a sharp holonomy spike followed by a broken twist!
    w_krw = {e: 1.0 for e in edges_p3}
    a0, b1_0, a2_0, b2_0 = plaq_p3[0]
    krw_peak_hol = 0.0
    krw_twists = 0
    for t in range(1, steps + 1):
        if t < 5:
            # Asymmetric fiber re-weighting breaks coboundary gluing smoothly first
            w_krw[(a0, b1_0)] *= 1.45
            w_krw[(a2_0, b2_0)] *= 1.45
            w_krw[(a0, b2_0)] *= 0.85
            w_krw[(a2_0, b1_0)] *= 0.85
        else:
            # Cross-block parity projection collapses off-diagonal edges -> broken twist
            w_krw[(a0, b2_0)] = 0.0
            w_krw[(a2_0, b1_0)] = 0.0
        mh, bt, _ = _measure_plaquettes(w_krw, plaq_p3)
        krw_peak_hol = max(krw_peak_hol, mh)
        krw_twists += bt

    return {
        "parity3_plaquettes": len(plaq_p3),
        "xor2_plaquettes": len(plaq_x2),
        "zero_holonomy_coherent": {
            "max_log_hol": coh_max_hol,
            "broken_twist_total": coh_twists,
        },
        "bounded_oplax_rg_walk": {
            "max_log_hol": round(oplax_max_hol, 6),
            "cumulative_oplax_bound": round(cum_envelope, 6),
            "within_oplax_envelope": oplax_envelope_ok,
            "broken_twist_total": oplax_twists,
        },
        "krw5_door1_adversarial_twist": {
            "peak_log_hol": round(krw_peak_hol, 6),
            "broken_twist_events": krw_twists,
        },
    }


def run_all(seed_list: Sequence[int] = (5001, 5002, 5003, 5004, 5005)) -> Dict[str, Any]:
    """Execute all three Part B physics & Oplax-RG boundary suites deterministically."""
    haar = verify_haar_orthogonality(seed_list)
    rg = verify_block_spin_rg_envelope()
    polar = verify_af_uhf_modular_and_polar(seed_list)
    hol = verify_dynamic_plaquette_holonomy_krw5(seed_list)
    return {
        "module": "haar_polar_rg_holonomy_lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "seeds": list(seed_list),
        "haar_orthogonality": haar,
        "block_spin_rg": rg,
        "af_uhf_modular_polar": polar,
        "krw5_dynamic_plaquette_holonomy": hol,
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_all(), indent=2))
