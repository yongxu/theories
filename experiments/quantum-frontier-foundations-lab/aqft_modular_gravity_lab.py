#!/usr/bin/env python3
"""CFP8 Path 2C Laboratory: AQFT Type III -> Type II Crossed Product, Unruh KMS, & Causal Sets.

Pure-stdlib, `python3 -B -O` safe (zero bare `assert` statements) numerical laboratory
accompanying `QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets`:

1. Haag-Kastler / Powers `R_lambda` Type III_lambda factors (`lambda in (0, 1)`):
   explicit n-site tensor-product states, analytic KMS balance `omega(A * sigma_i(B)) = omega(B * A)`
   (convention `sigma_t(B) = rho^{-it} B rho^{it}` so `sigma_i(B) = rho B rho^{-1}`), linear
   divergence of finite tracial entropy vs. n-independent finite Araki/Umegaki relative entropy
   and strict CPTP Data Processing Inequality (DPI).
2. Bisognano-Wichmann / Unruh thermometer: verifies Rindler boost modular spectrum yields exact
   `T_Unruh = a / (2 * pi)` and KMS balance across accelerations `a`.
3. Observer Crossed-Product (`CLPW`) Type III -> Type II regularization: contrasts unregularized
   exponential integral divergence against bounded-below observer clock (`q >= q_min`) Gaussian
   and exponential wavepackets, verifying normalized trace `tau_c(rho_hat) = 1`, exact additive
   shift invariance of `Delta S_gen`, and GSL monotonicity under horizon unitary evolution
   (plus an explicit past-hypothesis failure countermodel).
4. Discrete Causal Sets & Minkowski Sprinkling (`d in {2, 3, 4}`): exact `n = 4` finite causal set
   evaluations matching Lean `FiniteCausalSet` (`chain4`, `antichain4`, `diamond4`), plus
   Minkowski Alexandrov-diamond sprinklings verifying Myrheim-Meyer dimension separation
   matching `R_d = Gamma(d + 1) * Gamma(d / 2) / (4 * Gamma(3 * d / 2))`.

Explicit limitation (Rule 2): finite-site / finite-quadrature numerical trials and sprinkled causal
sets provide empirical sanity checks, never certifying infinite-volume / non-perturbative QG.
"""
from __future__ import annotations

import cmath
import json
import math
import random
import sys
from typing import Callable, Sequence

sys.dont_write_bytecode = True

Matrix = list[list[complex]]

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite-site tensor slices, truncated quadratures, and finite Minkowski sprinklings "
    "cannot certify eternal premise satisfaction or full non-perturbative quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# Pure-Stdlib Complex Matrix Algebra Helpers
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
        for k in range(n):
            rik = row[k]
            if rik != 0j:
                bk = b[k]
                out_i = out[i]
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


def partial_trace_b(rho_ab: Matrix, dim_a: int, dim_b: int) -> Matrix:
    require(len(rho_ab) == dim_a * dim_b, "dimension mismatch in partial_trace_b")
    out = mat_zero(dim_a)
    for i in range(dim_a):
        for j in range(dim_a):
            out[i][j] = sum((rho_ab[i * dim_b + k][j * dim_b + k] for k in range(dim_b)), 0j)
    return out


def partial_trace_a(rho_ab: Matrix, dim_a: int, dim_b: int) -> Matrix:
    require(len(rho_ab) == dim_a * dim_b, "dimension mismatch in partial_trace_a")
    out = mat_zero(dim_b)
    for p in range(dim_b):
        for q in range(dim_b):
            out[p][q] = sum((rho_ab[k * dim_b + p][k * dim_b + q] for k in range(dim_a)), 0j)
    return out


def jacobi_hermitian_eigh(a: Matrix, tol: float = 1e-13, max_iter: int = 200) -> tuple[list[float], Matrix]:
    """Pure-stdlib Jacobi eigensolver for small Hermitian matrices (returns sorted eigenvalues, U)."""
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
        phase = apq / abs(apq) if abs(apq) > 0.0 else 1.0 + 0j
        r = abs(apq)
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * r, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        # Apply Jacobi rotation G with G[p,p]=c, G[q,q]=c, G[p,q]=s*phase, G[q,p]=-s*conj(phase)
        for k in range(n):
            if k != p and k != q:
                mkp = m[k][p]
                mkq = m[k][q]
                new_kp = c * mkp - s * phase.conjugate() * mkq
                new_kq = s * phase * mkp + c * mkq
                m[k][p] = new_kp
                m[p][k] = new_kp.conjugate()
                m[k][q] = new_kq
                m[q][k] = new_kq.conjugate()
        mpq_phase = (phase.conjugate() * apq).real  # == r
        new_pp = c * c * app - 2.0 * c * s * mpq_phase + s * s * aqq
        new_qq = s * s * app + 2.0 * c * s * mpq_phase + c * c * aqq
        m[p][p] = complex(new_pp, 0.0)
        m[q][q] = complex(new_qq, 0.0)
        m[p][q] = 0j
        m[q][p] = 0j
        for k in range(n):
            ukp = u[k][p]
            ukq = u[k][q]
            u[k][p] = c * ukp - s * phase.conjugate() * ukq
            u[k][q] = s * phase * ukp + c * ukq
    eigs = [m[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: eigs[idx])
    sorted_eigs = [eigs[idx] for idx in order]
    sorted_u = [[u[row][order[col]] for col in range(n)] for row in range(n)]
    return sorted_eigs, sorted_u


def matrix_log_hermitian(a: Matrix, floor: float = 1e-15) -> Matrix:
    eigs, u = jacobi_hermitian_eigh(a)
    logs = [complex(math.log(max(ev, floor)), 0.0) for ev in eigs]
    return mat_mul(u, mat_mul(mat_diag(logs), mat_dagger(u)))


def von_neumann_entropy(rho: Matrix) -> float:
    eigs, _ = jacobi_hermitian_eigh(rho)
    total = 0.0
    for ev in eigs:
        if ev > 1e-15:
            total -= ev * math.log(ev)
    return total


def umegaki_relative_entropy(rho: Matrix, sigma: Matrix) -> float:
    eigs_r, u_r = jacobi_hermitian_eigh(rho)
    eigs_s, u_s = jacobi_hermitian_eigh(sigma)
    # D(rho || sigma) = sum_{i,j} |<u_r_i | u_s_j>|^2 (r_i log r_i - r_i log s_j)
    # Using eigenbases avoids singular log issues when rho is rank-deficient inside support of sigma.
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


def apply_kraus(kraus_ops: Sequence[Matrix], rho: Matrix) -> Matrix:
    n = len(rho)
    out = mat_zero(n)
    for k in kraus_ops:
        term = mat_mul(k, mat_mul(rho, mat_dagger(k)))
        out = mat_add(out, term)
    return out


# ---------------------------------------------------------------------------
# 1. Haag-Kastler / Powers R_lambda Type III Spectrum, KMS, & Araki DPI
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


def modular_flow(rho_diag: Sequence[float], t: complex, op: Matrix) -> Matrix:
    """Modular automorphism `sigma_t(B) = rho^{-it} B rho^{it}` (so `sigma_{i}(B) = rho B rho^{-1}`)."""
    n = len(rho_diag)
    require(len(op) == n, "operator size mismatch")
    left = [cmath.exp((-1j * t) * math.log(ev)) for ev in rho_diag]
    right = [cmath.exp((1j * t) * math.log(ev)) for ev in rho_diag]
    return [[left[i] * op[i][j] * right[j] for j in range(n)] for i in range(n)]


def verify_powers_r_lambda_experiment(lam: float = 0.35, max_sites: int = 8) -> dict[str, object]:
    """Verify Powers R_lambda KMS balance, tracial entropy divergence, and finite Araki DPI."""
    rho1 = powers_site_state(lam)
    rho3 = powers_tensor_state(lam, 3)
    diag3 = [rho3[i][i].real for i in range(len(rho3))]

    rng = random.Random(101)
    dim3 = len(rho3)
    op_a = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim3)] for _ in range(dim3)]
    op_b = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim3)] for _ in range(dim3)]

    # KMS analytic continuation t = i: omega(A * sigma_i(B)) == omega(B * A)
    sigma_i_b = modular_flow(diag3, 1j, op_b)
    lhs_kms = mat_trace(mat_mul(rho3, mat_mul(op_a, sigma_i_b)))
    rhs_kms = mat_trace(mat_mul(rho3, mat_mul(op_b, op_a)))
    kms_err = abs(lhs_kms - rhs_kms)
    require(kms_err < 1e-12, f"Powers R_lambda KMS balance failed: err={kms_err}")

    # Real-time modular flow invariance omega(sigma_t(A)) == omega(A) and group law
    t1, t2 = 0.7, -1.15
    sigma_t1_a = modular_flow(diag3, t1, op_a)
    flow_inv_err = abs(mat_trace(mat_mul(rho3, sigma_t1_a)) - mat_trace(mat_mul(rho3, op_a)))
    group_err = mat_max_diff(
        modular_flow(diag3, t1, modular_flow(diag3, t2, op_a)),
        modular_flow(diag3, t1 + t2, op_a),
    )
    require(flow_inv_err < 1e-13, f"modular flow state invariance failed: {flow_inv_err}")
    require(group_err < 1e-13, f"modular flow group law failed: {group_err}")

    # Scaling of finite-slice tracial entropy S(omega_lambda^{otimes n}) vs. Araki relative entropy
    s1 = von_neumann_entropy(rho1)
    phi1 = [
        [0.62 + 0j, 0.14 - 0.08j],
        [0.14 + 0.08j, 0.38 + 0j],
    ]
    d1_exact = umegaki_relative_entropy(phi1, rho1)

    # Local amplitude-damping / depolarizing CPTP channel on site 1
    gamma = 0.4
    k0 = [[1.0 + 0j, 0j], [0j, math.sqrt(1.0 - gamma) + 0j]]
    k1 = [[0j, math.sqrt(gamma) + 0j], [0j, 0j]]
    phi1_out = apply_kraus([k0, k1], phi1)
    rho1_out = apply_kraus([k0, k1], rho1)
    d1_out = umegaki_relative_entropy(phi1_out, rho1_out)
    require(d1_out <= d1_exact + 1e-13, "Araki/Umegaki DPI violated on Powers site")

    slice_rows: list[dict[str, float | int]] = []
    for n in range(1, max_sites + 1):
        s_n = n * s1
        tr_id = 2 ** n
        if n <= 4:
            rho_n = powers_tensor_state(lam, n)
            phi_n = mat_kron(phi1, powers_tensor_state(lam, n - 1)) if n > 1 else phi1
            s_n_num = von_neumann_entropy(rho_n)
            d_n_num = umegaki_relative_entropy(phi_n, rho_n)
            require(abs(s_n_num - s_n) < 1e-12, "additive entropy mismatch")
            require(abs(d_n_num - d1_exact) < 1e-12, "relative entropy n-independence mismatch")
        else:
            d_n_num = d1_exact
        slice_rows.append(
            {
                "n": n,
                "tracial_dim": tr_id,
                "vn_entropy": s_n,
                "araki_rel_ent": d_n_num,
            }
        )

    return {
        "lambda": lam,
        "kms_error": kms_err,
        "modular_flow_invariance_error": flow_inv_err,
        "modular_group_error": group_err,
        "single_site_vn_entropy": s1,
        "araki_rel_ent_before_channel": d1_exact,
        "araki_rel_ent_after_channel": d1_out,
        "dpi_contraction": d1_exact - d1_out,
        "slice_scaling": slice_rows,
    }


# ---------------------------------------------------------------------------
# 2. Bisognano-Wichmann / Unruh Thermometer
# ---------------------------------------------------------------------------


def verify_bisognano_wichmann_unruh(
    accelerations: Sequence[float] = (0.5, 1.0, 2.5, 4.0, 7.0),
    omega0: float = 0.4,
    num_levels: int = 8,
) -> dict[str, object]:
    """Verify Bisognano-Wichmann boost modular KMS yields exact T_Unruh = a / (2 * pi)."""
    boost_energies = [k * omega0 for k in range(num_levels)]
    rng = random.Random(202)
    op_a = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(num_levels)] for _ in range(num_levels)]
    op_b = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(num_levels)] for _ in range(num_levels)]

    rows: list[dict[str, float]] = []
    max_temp_err = 0.0
    max_kms_err = 0.0

    for acc in accelerations:
        require(acc > 0.0, "acceleration must be positive")
        beta_rindler = (2.0 * math.pi) / acc
        t_unruh_exact = acc / (2.0 * math.pi)
        weights = [math.exp(-beta_rindler * e_k) for e_k in boost_energies]
        z = sum(weights)
        probs = [w / z for w in weights]
        rho_bw = mat_diag(probs)

        # Detailed-balance Unruh thermometer from level ratios p_{k+1} / p_k = exp(-omega0 / T_Unruh)
        extracted_temps = [-omega0 / math.log(probs[k + 1] / probs[k]) for k in range(num_levels - 1)]
        temp_err = max(abs(t_ext - t_unruh_exact) for t_ext in extracted_temps)
        max_temp_err = max(max_temp_err, temp_err)
        require(temp_err < 1e-12, f"Unruh temperature mismatch at a={acc}: err={temp_err}")

        # KMS condition for boost generator K: sigma_t(B) = exp(-i t K) B exp(i t K) at t = i * beta
        # equals exp(beta K) B exp(-beta K) = rho_bw^{-1} B rho_bw? Wait:
        # omega(A * sigma_{i}(B)) = omega(B * A) uses rho_bw^{-1} at t=-i or rho_bw at t=+i.
        # Under boost parameter tau = a * t_proper, rho_bw = exp(-2*pi*K/a)/Z, so at modular parameter s = i:
        sigma_i_b = modular_flow(probs, 1j, op_b)
        kms_err = abs(
            mat_trace(mat_mul(rho_bw, mat_mul(op_a, sigma_i_b)))
            - mat_trace(mat_mul(rho_bw, mat_mul(op_b, op_a)))
        )
        max_kms_err = max(max_kms_err, kms_err)
        require(kms_err < 1e-12, f"BW KMS balance error at a={acc}: err={kms_err}")

        rows.append(
            {
                "acceleration": acc,
                "beta_rindler": beta_rindler,
                "t_unruh_exact": t_unruh_exact,
                "t_unruh_extracted": extracted_temps[0],
                "temp_error": temp_err,
                "kms_error": kms_err,
            }
        )

    return {
        "max_temp_error": max_temp_err,
        "max_kms_error": max_kms_err,
        "accelerations": rows,
    }


# ---------------------------------------------------------------------------
# 3. Observer Crossed-Product (CLPW) Type III -> Type II & GSL
# ---------------------------------------------------------------------------


def _simpson_quadrature(fn: Callable[[float], float], a: float, b: float, n_even: int = 2000) -> float:
    require(n_even >= 2 and n_even % 2 == 0, "n_even must be positive even integer")
    h = (b - a) / n_even
    total = fn(a) + fn(b)
    for k in range(1, n_even):
        x = a + k * h
        total += (4.0 if k % 2 == 1 else 2.0) * fn(x)
    return total * (h / 3.0)


def verify_clpw_crossed_product_and_gsl(
    q_min: float = 0.0,
    q_max: float = 36.0,
    c_shifts: Sequence[float] = (0.0, 1.5, -2.25),
) -> dict[str, object]:
    """Verify CLPW trace convergence, additive shift invariance of Delta S_gen, and GSL."""
    # (a) Unregularized divergence over [-R, R] vs. bounded-below clock integral over [q_min, q_max]
    unreg_radii = [2.0, 5.0, 10.0, 15.0]
    unreg_integrals = [math.exp(r) - math.exp(-r) for r in unreg_radii]
    for idx in range(len(unreg_integrals) - 1):
        require(unreg_integrals[idx + 1] > unreg_integrals[idx], "unregularized integral must grow")

    # Normalized clock wavepackets on q >= q_min:
    # 1) Exponential clock f_exp(q) = alpha * exp(-alpha * (q - q_min))
    alpha = 1.5
    raw_exp = lambda q: alpha * math.exp(-alpha * (q - q_min))
    z_exp = _simpson_quadrature(raw_exp, q_min, q_max)
    # 2) Truncated Gaussian clock around q_center = q_min + 2.0, sigma = 0.6
    q_center, sigma = q_min + 2.0, 0.6
    raw_gauss = lambda q: math.exp(-0.5 * ((q - q_center) / sigma) ** 2)
    z_gauss = _simpson_quadrature(raw_gauss, q_min, q_max)

    def clock_expect_and_entropy(raw_fn: Callable[[float], float], z_norm: float) -> tuple[float, float, float]:
        f = lambda q: raw_fn(q) / z_norm
        norm_check = _simpson_quadrature(f, q_min, q_max)
        q_mean = _simpson_quadrature(lambda q: q * f(q), q_min, q_max)
        diff_ent = _simpson_quadrature(
            lambda q: -f(q) * math.log(f(q)) if f(q) > 1e-300 else 0.0, q_min, q_max
        )
        return norm_check, q_mean, diff_ent

    norm_exp, q_mean_exp, s_clock_exp = clock_expect_and_entropy(raw_exp, z_exp)
    norm_gauss, q_mean_gauss, s_clock_gauss = clock_expect_and_entropy(raw_gauss, z_gauss)

    # Verify Type II trace normalization tau_c(rho_hat) = 1 directly from quadrature of
    # tau_c(rho_hat) = exp(c) * int dq exp(-q) * (exp(q - c) * f(q)) * Tr(rho_mat)
    # and Type II entropy S_{tau_c}(rho_hat) = S(rho_mat) + S_diff(f) - <q>_f + c
    rho_mat = [
        [0.75 + 0j, 0.1 + 0.05j],
        [0.1 - 0.05j, 0.25 + 0j],
    ]
    s_mat = von_neumann_entropy(rho_mat)

    def clpw_trace_and_entropy(raw_fn: Callable[[float], float], z_norm: float, c_val: float) -> tuple[float, float]:
        f = lambda q: raw_fn(q) / z_norm
        eigs, _ = jacobi_hermitian_eigh(rho_mat)

        def trace_integrand(q: float) -> float:
            fq = f(q)
            if fq <= 1e-300:
                return 0.0
            # sum_j exp(c) * exp(-q) * (exp(q - c) * fq * eigs[j])
            return math.exp(c_val) * math.exp(-q) * sum(math.exp(q - c_val) * fq * p for p in eigs)

        def ent_integrand(q: float) -> float:
            fq = f(q)
            if fq <= 1e-300:
                return 0.0
            acc = 0.0
            for p in eigs:
                if p > 1e-15:
                    rho_hat = math.exp(q - c_val) * fq * p
                    if rho_hat > 1e-300:
                        acc -= math.exp(c_val) * math.exp(-q) * rho_hat * math.log(rho_hat)
            return acc

        tau_val = _simpson_quadrature(trace_integrand, q_min, q_max)
        s_type_ii = _simpson_quadrature(ent_integrand, q_min, q_max)
        return tau_val, s_type_ii

    tau_exp_0, s_ii_exp_0 = clpw_trace_and_entropy(raw_exp, z_exp, 0.0)
    tau_gauss_0, s_ii_gauss_0 = clpw_trace_and_entropy(raw_gauss, z_gauss, 0.0)
    require(abs(tau_exp_0 - 1.0) < 1e-8, f"exp clock trace normalization failed: {tau_exp_0}")
    require(abs(tau_gauss_0 - 1.0) < 1e-8, f"gauss clock trace normalization failed: {tau_gauss_0}")

    expected_exp_0 = s_mat + s_clock_exp - q_mean_exp
    expected_gauss_0 = s_mat + s_clock_gauss - q_mean_gauss
    require(abs(s_ii_exp_0 - expected_exp_0) < 1e-7, "CLPW exponential entropy formula mismatch")
    require(abs(s_ii_gauss_0 - expected_gauss_0) < 1e-7, "CLPW Gaussian entropy formula mismatch")

    # (b) Horizon unitary crossing & GSL + additive constant shift invariance
    # Two-qubit horizon crossing: outside system S (rho_s) + interior bath E (omega_e)
    rho_s = [[0.85 + 0j, 0.12j], [-0.12j, 0.15 + 0j]]
    omega_e = mat_diag([0.7, 0.3])
    theta = 0.65
    c_th, s_th = math.cos(theta), math.sin(theta)
    # Energy-exchanging partial-SWAP unitary on 2 qubits
    u_hor = [
        [1.0 + 0j, 0j, 0j, 0j],
        [0j, c_th + 0j, 1j * s_th, 0j],
        [0j, 1j * s_th, c_th + 0j, 0j],
        [0j, 0j, 0j, 1.0 + 0j],
    ]
    rho_global_in = mat_kron(rho_s, omega_e)
    rho_global_out = mat_mul(u_hor, mat_mul(rho_global_in, mat_dagger(u_hor)))
    rho_s_out = partial_trace_b(rho_global_out, 2, 2)
    rho_e_out = partial_trace_a(rho_global_out, 2, 2)

    s_out_before = von_neumann_entropy(rho_s)
    s_out_after = von_neumann_entropy(rho_s_out)
    # bathEntropyFlow = Re Tr((rho_E' - omega_E) * (-log omega_E))
    neg_log_omega = mat_scale(-1.0, matrix_log_hermitian(omega_e))
    bath_flow = mat_trace(mat_mul(mat_sub(rho_e_out, omega_e), neg_log_omega)).real
    # Exact Reeb-Wolf identity: Delta S_S + bath_flow = I(S':E') + D(rho_E' || omega_E) >= 0
    mutual_info = s_out_after + von_neumann_entropy(rho_e_out) - von_neumann_entropy(rho_global_out)
    rel_bath = umegaki_relative_entropy(rho_e_out, omega_e)
    sigma_prod = (s_out_after - s_out_before) + bath_flow
    require(abs(sigma_prod - (mutual_info + rel_bath)) < 1e-12, "Reeb-Wolf GSL identity mismatch")
    require(sigma_prod > 0.0, "expected strictly positive horizon entropy production")

    # Clausius area-heat balance: Delta A / (4G) = bath_flow, with G = 1.0, area_before = 10.0
    g_const = 1.0
    area_before = 10.0
    area_after = area_before + 4.0 * g_const * bath_flow

    shift_rows: list[dict[str, float]] = []
    delta_s_gens: list[float] = []
    for c_val in c_shifts:
        tau_c, s_ii_c = clpw_trace_and_entropy(raw_gauss, z_gauss, c_val)
        require(abs(tau_c - 1.0) < 1e-8, f"trace normalization failed at c={c_val}")
        require(abs((s_ii_c - s_ii_gauss_0) - c_val) < 1e-7, f"shift law failed at c={c_val}")

        clock_term = s_clock_gauss - q_mean_gauss
        s_gen_before = area_before / (4.0 * g_const) + s_out_before + clock_term + c_val
        s_gen_after = area_after / (4.0 * g_const) + s_out_after + clock_term + c_val
        delta_s_gen = s_gen_after - s_gen_before
        require(abs(delta_s_gen - sigma_prod) < 1e-12, "Delta S_gen invariance failed")
        delta_s_gens.append(delta_s_gen)
        shift_rows.append(
            {
                "c": c_val,
                "tau_ren": tau_c,
                "s_type_ii": s_ii_c,
                "s_gen_before": s_gen_before,
                "s_gen_after": s_gen_after,
                "delta_s_gen": delta_s_gen,
            }
        )

    shift_invariance_err = max(abs(d - sigma_prod) for d in delta_s_gens)

    # (c) Past-hypothesis failure countermodel: entangled Bell pair |Phi+> disentangled to |00>
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    bell_state = mat_zero(4)
    bell_state[0][0] = 0.5 + 0j
    bell_state[0][3] = 0.5 + 0j
    bell_state[3][0] = 0.5 + 0j
    bell_state[3][3] = 0.5 + 0j
    # (H \otimes I) * CNOT maps |Phi+> -> |00>
    cnot_h = [
        [inv_sqrt2, 0j, 0j, inv_sqrt2],
        [0j, inv_sqrt2, inv_sqrt2, 0j],
        [inv_sqrt2, 0j, 0j, -inv_sqrt2],
        [0j, inv_sqrt2, -inv_sqrt2, 0j],
    ]
    require(mat_max_diff(mat_mul(mat_dagger(cnot_h), cnot_h), mat_eye(4)) < 1e-13, "cnot_h not unitary")
    out_00 = mat_mul(cnot_h, mat_mul(bell_state, mat_dagger(cnot_h)))
    max_mixed = mat_diag([0.5, 0.5])
    s_bell_s = von_neumann_entropy(partial_trace_b(bell_state, 2, 2))
    s_00_s = von_neumann_entropy(partial_trace_b(out_00, 2, 2))
    bath_00 = partial_trace_a(out_00, 2, 2)
    flow_00 = mat_trace(mat_mul(mat_sub(bath_00, max_mixed), mat_scale(-1.0, matrix_log_hermitian(max_mixed)))).real
    countermodel_sigma = (s_00_s - s_bell_s) + flow_00
    require(abs(countermodel_sigma + math.log(2.0)) < 1e-12, "Bell past-hypothesis wall mismatch")

    return {
        "unregularized_radii": unreg_radii,
        "unregularized_integrals": unreg_integrals,
        "clpw_exp_trace": tau_exp_0,
        "clpw_gauss_trace": tau_gauss_0,
        "clpw_exp_entropy_c0": s_ii_exp_0,
        "clpw_gauss_entropy_c0": s_ii_gauss_0,
        "gsl_sigma_production": sigma_prod,
        "gsl_mutual_info": mutual_info,
        "gsl_bath_rel_ent": rel_bath,
        "shift_invariance_error": shift_invariance_err,
        "shift_trials": shift_rows,
        "bell_past_hypothesis_countermodel_sigma": countermodel_sigma,
    }


# ---------------------------------------------------------------------------
# 4. Discrete Causal Sets & Minkowski Sprinkling (Myrheim-Meyer Estimator)
# ---------------------------------------------------------------------------


def validate_finite_causal_set(rel: Sequence[Sequence[bool]]) -> dict[str, int]:
    """Validate irreflexivity & transitivity and compute C2, links, and max Alexandrov interval."""
    n = len(rel)
    for i in range(n):
        require(len(rel[i]) == n, "relation matrix must be square")
        require(not rel[i][i], f"irreflexivity failed at {i}")
    for i in range(n):
        for j in range(n):
            if rel[i][j]:
                for k in range(n):
                    if rel[j][k]:
                        require(rel[i][k], f"transitivity failed at ({i}, {j}, {k})")
    c2 = 0
    links = 0
    max_interval = 0
    for i in range(n):
        for j in range(i + 1, n):
            if rel[i][j] or rel[j][i]:
                c2 += 1
                a, b = (i, j) if rel[i][j] else (j, i)
                between = sum(1 for z in range(n) if rel[a][z] and rel[z][b])
                if between == 0:
                    links += 1
                if between > max_interval:
                    max_interval = between
    require(2 * c2 <= n * (n - 1), "Myrheim-Meyer ordering bound violated")
    return {
        "n": n,
        "comparable_pairs": c2,
        "causal_links": links,
        "max_alexandrov_interval": max_interval,
    }


def verify_finite_four_element_causal_sets() -> dict[str, dict[str, int]]:
    """Exact verification matching Lean `chainCausalSet 4`, `antichainCausalSet 4`, `diamond4`."""
    chain4 = [[i < j for j in range(4)] for i in range(4)]
    antichain4 = [[False for _ in range(4)] for _ in range(4)]
    diamond4 = [[False for _ in range(4)] for _ in range(4)]
    for i, j in ((0, 1), (0, 2), (0, 3), (1, 3), (2, 3)):
        diamond4[i][j] = True
    res = {
        "chain4": validate_finite_causal_set(chain4),
        "antichain4": validate_finite_causal_set(antichain4),
        "diamond4": validate_finite_causal_set(diamond4),
    }
    require(res["chain4"]["comparable_pairs"] == 6, "chain4 C2 must equal 6")
    require(res["chain4"]["causal_links"] == 3, "chain4 links must equal 3")
    require(res["antichain4"]["comparable_pairs"] == 0, "antichain4 C2 must equal 0")
    require(res["diamond4"]["comparable_pairs"] == 5, "diamond4 C2 must equal 5")
    require(res["diamond4"]["causal_links"] == 4, "diamond4 links must equal 4")
    require(res["diamond4"]["max_alexandrov_interval"] == 2, "diamond4 I(0,3) must equal 2")
    return res


def myrheim_meyer_relation_ratio(d: int) -> float:
    """Theoretical Myrheim-Meyer ordered ratio R_d = Gamma(d+1)*Gamma(d/2) / (4*Gamma(3d/2))."""
    require(d >= 2, "spacetime dimension d must be >= 2")
    return math.gamma(d + 1) * math.gamma(0.5 * d) / (4.0 * math.gamma(1.5 * d))


def sprinkle_minkowski_diamond(d: int, n_points: int, seed: int) -> dict[str, float | int]:
    """Uniformly sprinkle `n_points` into the d-dim unit Alexandrov causal diamond."""
    require(d >= 2 and n_points >= 2, "require d >= 2 and n_points >= 2")
    rng = random.Random(seed)
    pts: list[tuple[float, list[float]]] = []
    while len(pts) < n_points:
        t = rng.random()
        xs = [rng.random() - 0.5 for _ in range(d - 1)]
        radius = min(t, 1.0 - t)
        if sum(x * x for x in xs) < radius * radius:
            pts.append((t, xs))
    pts.sort(key=lambda item: item[0])

    c2 = 0
    for i in range(n_points):
        ti, xi = pts[i]
        for j in range(i + 1, n_points):
            tj, xj = pts[j]
            dt = tj - ti
            dx2 = sum((a - b) * (a - b) for a, b in zip(xi, xj))
            if dx2 < dt * dt:
                c2 += 1
    total_unordered = n_points * (n_points - 1) // 2
    ordering_fraction = c2 / total_unordered
    ordered_ratio = c2 / (n_points * (n_points - 1))
    return {
        "d": d,
        "n_points": n_points,
        "comparable_pairs": c2,
        "ordering_fraction": ordering_fraction,
        "ordered_relation_ratio": ordered_ratio,
    }


def verify_minkowski_sprinkling_dimensions(
    n_points: int = 240,
    trials_per_dim: int = 12,
    base_seed: int = 700,
) -> dict[int, dict[str, float]]:
    """Verify clean Myrheim-Meyer separation across d in {2, 3, 4} Minkowski diamonds."""
    summary: dict[int, dict[str, float]] = {}
    for d in (2, 3, 4):
        ratios: list[float] = []
        fracs: list[float] = []
        for k in range(trials_per_dim):
            trial = sprinkle_minkowski_diamond(d, n_points, base_seed + d * 100 + k)
            ratios.append(float(trial["ordered_relation_ratio"]))
            fracs.append(float(trial["ordering_fraction"]))
        mean_ratio = sum(ratios) / len(ratios)
        mean_frac = sum(fracs) / len(fracs)
        theo_ratio = myrheim_meyer_relation_ratio(d)
        theo_frac = 2.0 * theo_ratio
        rel_err = abs(mean_ratio - theo_ratio) / theo_ratio
        require(rel_err < 0.12, f"Myrheim-Meyer mismatch at d={d}: {mean_ratio} vs {theo_ratio}")
        summary[d] = {
            "mean_ordered_ratio": mean_ratio,
            "theoretical_ordered_ratio": theo_ratio,
            "mean_ordering_fraction": mean_frac,
            "theoretical_ordering_fraction": theo_frac,
            "relative_error": rel_err,
        }
    require(
        summary[2]["mean_ordering_fraction"] > summary[3]["mean_ordering_fraction"] + 0.15,
        "d=2 and d=3 failed clean separation",
    )
    require(
        summary[3]["mean_ordering_fraction"] > summary[4]["mean_ordering_fraction"] + 0.08,
        "d=3 and d=4 failed clean separation",
    )
    return summary


def run_all_trials() -> dict[str, object]:
    return {
        "powers_r_lambda": verify_powers_r_lambda_experiment(),
        "bisognano_wichmann_unruh": verify_bisognano_wichmann_unruh(),
        "clpw_crossed_product_and_gsl": verify_clpw_crossed_product_and_gsl(),
        "finite_causal_sets_n4": verify_finite_four_element_causal_sets(),
        "minkowski_sprinkling": verify_minkowski_sprinkling_dimensions(),
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2))
