#!/usr/bin/env python3
"""Pure Python stdlib models for Track A coupled k-mode valleys and Track B MLP checks.

Zero third-party dependencies, `-B -O`-safe (`require` instead of bare `assert`), and
zero hardcoded user paths.
"""
from __future__ import annotations

import math
import random
from typing import Any


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def norm_sq(a: list[float]) -> float:
    return dot(a, a)


def norm2(a: list[float]) -> float:
    return math.sqrt(max(0.0, norm_sq(a)))


def vec_add(a: list[float], b: list[float]) -> list[float]:
    return [x + y for x, y in zip(a, b)]


def vec_sub(a: list[float], b: list[float]) -> list[float]:
    return [x - y for x, y in zip(a, b)]


def vec_scale(c: float, a: list[float]) -> list[float]:
    return [c * x for x in a]


def mat_vec(M: list[list[float]], v: list[float]) -> list[float]:
    return [dot(row, v) for row in M]


def mat_T(M: list[list[float]]) -> list[list[float]]:
    if not M:
        return []
    m = len(M)
    k = len(M[0])
    return [[M[i][j] for i in range(m)] for j in range(k)]


def mat_T_vec(M: list[list[float]], v: list[float]) -> list[float]:
    k = len(M[0]) if M else 0
    return [sum(M[i][j] * v[i] for i in range(len(M))) for j in range(k)]


def mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    BT = mat_T(B)
    return [[dot(row, col) for col in BT] for row in A]


def jacobi_eigh(A: list[list[float]], max_sweeps: int = 80, tol: float = 1e-13) -> tuple[list[float], list[list[float]]]:
    """Symmetric Jacobi eigendecomposition sorted descending; returns (evals, cols_as_lists)."""
    n = len(A)
    M = [[0.5 * (A[i][j] + A[j][i]) for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(M[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off <= tol or n < 2:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        if abs(apq) <= tol:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = 0.0
        M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                mrp, mrq = M[r][p], M[r][q]
                M[r][p] = c * mrp - s * mrq
                M[p][r] = M[r][p]
                M[r][q] = s * mrp + c * mrq
                M[q][r] = M[r][q]
        for r in range(n):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    pairs = sorted(((M[i][i], [V[r][i] for r in range(n)]) for i in range(n)), key=lambda x: -x[0])
    return [p_[0] for p_ in pairs], [p_[1] for p_ in pairs]


def solve_nnls_lcp(Gamma: list[list[float]], d: list[float], max_iter: int = 8000) -> dict[str, Any]:
    """Minimize Phi(u) = (1/4) ||Gamma u||^2 - <d, Gamma u> over u >= 0 via FISTA / projected gradient.

    Stationarity condition aligns with `multiEos_lcp_iff_nnls_minimizer`:
    grad Phi(u) = (1/2) G u - a, where G = Gamma^T Gamma and a = Gamma^T d,
    v_CF = d - (1/2) Gamma u, slack = (1/2) G u - a = - Gamma^T v_CF >= 0.
    """
    m = len(Gamma)
    k = len(Gamma[0])
    GT = mat_T(Gamma)
    G = mat_mul(GT, Gamma)
    a = mat_T_vec(Gamma, d)
    evals, _ = jacobi_eigh(G)
    L = max(1e-8, 0.5 * max(evals))
    step = 0.9 / L

    u = [0.0] * k
    y = [0.0] * k
    t_f = 1.0
    for _ in range(max_iter):
        grad_y = [0.5 * dot(G[i], y) - a[i] for i in range(k)]
        u_next = [max(0.0, y[i] - step * grad_y[i]) for i in range(k)]
        # Adaptive restart when momentum opposes gradient
        if dot(vec_sub(y, u_next), vec_sub(u_next, u)) > 0.0:
            t_f = 1.0
            y = list(u_next)
        else:
            t_next = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t_f * t_f))
            beta = (t_f - 1.0) / t_next
            y = [u_next[i] + beta * (u_next[i] - u[i]) for i in range(k)]
            t_f = t_next
        if norm2(vec_sub(u_next, u)) <= 1e-14:
            u = u_next
            break
        u = u_next

    Gu = mat_vec(Gamma, u)
    v_cf = vec_sub(d, vec_scale(0.5, Gu))
    slack = [0.5 * dot(G[i], u) - a[i] for i in range(k)]
    obj = 0.25 * norm_sq(Gu) - dot(d, Gu)
    lcp_res = max((abs(u[i] * slack[i]) for i in range(k)), default=0.0)
    dual_neg = max((max(0.0, -slack[i]) for i in range(k)), default=0.0)
    return {
        "u_star": u,
        "slack": slack,
        "v_cf": v_cf,
        "a": a,
        "G": G,
        "obj": obj,
        "lcp_res": lcp_res,
        "dual_neg": dual_neg,
    }


def cone_violation(Gamma: list[list[float]], v: list[float]) -> float:
    """Euclidean norm of (Gamma^T v)_+, zero iff v belongs to the non-increasing sharpness cone C_Gamma."""
    gt_v = mat_T_vec(Gamma, v)
    return math.sqrt(sum(max(0.0, x) ** 2 for x in gt_v))


def bregman(u_star: float, u: float) -> float:
    return u - u_star - u_star * math.log(u / u_star)


def hamiltonian(z_star: list[float], u_star: list[float], z: list[float], u: list[float]) -> float:
    return 0.5 * norm_sq(vec_sub(z, z_star)) + 0.25 * sum(bregman(us, ui) for us, ui in zip(u_star, u))


def hypo_lyapunov(Gamma: list[list[float]], z_star: list[float], u_star: list[float], gamma: float,
                  z: list[float], u: list[float]) -> float:
    V = hamiltonian(z_star, u_star, z, u)
    cross = -gamma * dot(mat_T_vec(Gamma, vec_sub(z, z_star)), vec_sub(u, u_star))
    return V + cross


def multi_eos_step(Gamma: list[list[float]], Q: list[list[float]], d: list[float], eta: float,
                   z: list[float], u: list[float]) -> tuple[list[float], list[float], list[float]]:
    delta = vec_sub(mat_T_vec(Gamma, z), mat_vec(Q, u))
    z_next = vec_sub(vec_add(z, vec_scale(eta, d)), vec_scale(0.5 * eta, mat_vec(Gamma, u)))
    u_next = [((1.0 + eta * delta[i]) ** 2) * u[i] for i in range(len(u))]
    return z_next, u_next, delta


# ============================================================================
# Track A Synthetic Coupled k-Mode Valley Trials
# ============================================================================

def run_track_a_trial(seed: int) -> dict[str, Any]:
    rng = random.Random(seed)

    # --- A1: LCP mode selection + cone projection + suppressed extinction (k=4, m=5) ---
    # Alternate full-rank vs rank-deficient Gamma across even/odd seeds
    m1, k1 = 5, 4
    cols = [[rng.gauss(0.0, 1.0) for _ in range(m1)] for _ in range(k1)]
    if seed % 2 == 1:
        # Enforce rank 3 < k1=4 via exact linear dependence col 3 = 0.7 col 0 - 0.5 col 1
        cols[3] = [0.7 * cols[0][i] - 0.5 * cols[1][i] for i in range(m1)]
    Gamma1 = [[cols[j][i] for j in range(k1)] for i in range(m1)]
    u_true = [0.4 + 0.4 * rng.random(), 0.3 + 0.4 * rng.random(), 0.0, 0.0]
    Q_spd1 = [[0.0] * k1 for _ in range(k1)]
    for i in range(k1):
        Q_spd1[i][i] = 0.6 + 0.2 * rng.random()
    Q_spd1[0][1] = Q_spd1[1][0] = 0.1
    # Construct d = 0.5 * Gamma1 @ u_true + orth + negative-dual suppressed bump
    # Set slack_target = [0, 0, s2, s3] > 0: since -Gamma^T v_CF = slack_target, pick w in C_Gamma with strict negative projections on suppressed modes
    if seed % 2 == 0:
        slack_dir = [0.0, 0.0, 0.35 + 0.2 * rng.random(), 0.40 + 0.2 * rng.random()]
        # Solve minimal-norm v_target with Gamma^T v_target = -slack_dir approx using normal eqs (Gamma invertible on cols 2..3? Full rank for even seeds!)
        G1 = mat_mul(mat_T(Gamma1), Gamma1)
        # Solve G1 x = -slack_dir via simple Gaussian elimination
        A_aug = [G1[i][:] + [-slack_dir[i]] for i in range(k1)]
        for col in range(k1):
            piv = max(range(col, k1), key=lambda r: abs(A_aug[r][col]))
            A_aug[col], A_aug[piv] = A_aug[piv], A_aug[col]
            if abs(A_aug[col][col]) > 1e-10:
                for r in range(col + 1, k1):
                    fac = A_aug[r][col] / A_aug[col][col]
                    for c in range(col, k1 + 1):
                        A_aug[r][c] -= fac * A_aug[col][c]
        x_sol = [0.0] * k1
        for i in range(k1 - 1, -1, -1):
            s_v = A_aug[i][k1] - sum(A_aug[i][j] * x_sol[j] for j in range(i + 1, k1))
            x_sol[i] = s_v / (A_aug[i][i] if abs(A_aug[i][i]) > 1e-10 else 1.0)
        v_target = mat_vec(Gamma1, x_sol)
    else:
        # Rank-deficient seed: choose u_true = [0.5, 0.4, 0, 0] and subtract small component along col 2 orthogonalized away from col 0, 1
        # Wait: even simpler, make col 2 orthogonal or simply make d = 0.5 Gamma u_true - 0.3 * col 2 (if col 2 not spanned positively)
        v_target = [-0.25 * Gamma1[i][2] - 0.20 * Gamma1[i][3] for i in range(m1)]
    d1 = vec_add(vec_scale(0.5, mat_vec(Gamma1, u_true)), v_target)
    lcp1 = solve_nnls_lcp(Gamma1, d1)
    v_cf1 = lcp1["v_cf"]
    # Random cone projection probe check: sample w in C_Gamma and verify <d1 - v_cf1, w - v_cf1> <= 1e-9
    # Wait: by multiEos_lcp_iff_cone_projection, <v_cf1 - d1, w - v_cf1> >= 0 for all w in C_Gamma!
    max_proj_viol = 0.0
    for _ in range(30):
        # Generate w inside C_Gamma by taking any w_raw with -Gamma^T w_raw >= 0
        # Easy construction: convex combo / conic perturbation of v_cf1 - eps * Gamma @ p (p >= 0)!
        p_rand = [rng.random() for _ in range(k1)]
        w_cand = vec_sub(v_cf1, mat_vec(Gamma1, p_rand))
        if cone_violation(Gamma1, w_cand) <= 1e-9:
            # Verify <v_cf1 - d1, w_cand - v_cf1> >= -1e-9 (nearest point inequality!)
            ip = dot(vec_sub(v_cf1, d1), vec_sub(w_cand, v_cf1))
            max_proj_viol = max(max_proj_viol, max(0.0, -ip))
    # Run discrete trajectory with Q_spd1 on the LCP solution's modes (and check strictly suppressed modes!)
    # Recall full coupled dynamics with drift d1 = 0.5 Gamma u^* + v_cf1: if v_cf1 != 0, suppressed modes j with (Gamma^T v_cf1)_j < -eps satisfy
    # delta_j = (Gamma^T z)_j - (Q u)_j; if we track z around z*, drift on active subspace cancels while suppressed modes get -(Gamma^T v_cf1)_j > 0
    # wait: exact dynamics around stationary suppressed z_0: z_{t+1} - z_t = eta (v_cf1 + 0.5 Gamma (u^* - u_t))
    # When u_t converges on active modes, z_t drifts along v_cf1, pushing (Gamma^T z_t)_j -> -infty whenever (Gamma^T v_cf1)_j < 0!
    u_sim = [max(0.05, lcp1["u_star"][j] + 0.04 * (rng.random() - 0.5)) for j in range(k1)]
    z_sim = [0.0] * m1
    eta1 = 0.04
    for _ in range(800):
        z_sim, u_sim, _ = multi_eos_step(Gamma1, Q_spd1, d1, eta1, z_sim, u_sim)
    suppressed_idxs = [j for j in range(k1) if lcp1["slack"][j] > 1e-3]
    suppressed_max_ratio = max((u_sim[j] / max(1e-12, 0.05) for j in suppressed_idxs), default=0.0)

    # --- A2: Pure cubic Q = 0 anti-symplectic discrete energy growth (k=3, m=4) ---
    m2, k2 = 4, 3
    # Build SPD-column Gamma2
    Gamma2 = [[0.0] * k2 for _ in range(m2)]
    for i in range(k2):
        Gamma2[i][i] = 1.0 + 0.3 * rng.random()
    Gamma2[3] = [0.2 * (rng.random() - 0.5) for _ in range(k2)]
    Q0 = [[0.0] * k2 for _ in range(k2)]
    u_star2 = [0.5 + 0.3 * rng.random() for _ in range(k2)]
    z_star2 = [0.0] * m2
    d2 = vec_scale(0.5, mat_vec(Gamma2, u_star2))
    a2_max_id_err = 0.0
    a2_min_dv = float("inf")
    for eta2 in (0.005, 0.01, 0.02, 0.05):
        z2 = [0.08 * (rng.random() - 0.5) if idx < k2 else 0.0 for idx in range(m2)]
        # Project z2 into range(Gamma2) for fair Lyapunov check
        xi2 = [0.06 * rng.gauss(0.0, 1.0) + 0.04 for _ in range(k2)]
        z2 = mat_vec(Gamma2, xi2)
        u2 = [u_star2[j] + 0.03 * (rng.random() - 0.5) for j in range(k2)]
        V0 = hamiltonian(z_star2, u_star2, z2, u2)
        for _ in range(40):
            V_prev = hamiltonian(z_star2, u_star2, z2, u2)
            z_next, u_next, delta2 = multi_eos_step(Gamma2, Q0, d2, eta2, z2, u2)
            V_next = hamiltonian(z_star2, u_star2, z_next, u_next)
            dv = V_next - V_prev
            rhs = ((eta2 ** 2) / 8.0) * norm_sq(mat_vec(Gamma2, vec_sub(u2, u_star2))) + 0.25 * sum(
                u2[i] * (eta2 * delta2[i]) ** 2
                + 2.0 * u_star2[i] * (eta2 * delta2[i] - math.log(1.0 + eta2 * delta2[i]))
                for i in range(k2)
            )
            a2_max_id_err = max(a2_max_id_err, abs(dv - rhs))
            a2_min_dv = min(a2_min_dv, dv)
            z2, u2 = z_next, u_next
        a2_min_dv = min(a2_min_dv, hamiltonian(z_star2, u_star2, z2, u2) - V0)

    # --- A3: Q > 0 hypocoercive contraction & ISS stability tube (k=3, m=4) ---
    m3, k3 = 4, 3
    Gamma3 = [[0.0] * k3 for _ in range(m3)]
    for i in range(k3):
        Gamma3[i][i] = 1.0 + 0.2 * rng.random()
    Gamma3[3] = [0.15 * rng.random() for _ in range(k3)]
    Q3 = [[0.0] * k3 for _ in range(k3)]
    muQ3 = 0.85
    for i in range(k3):
        Q3[i][i] = muQ3 + 0.3 * rng.random()
    Q3[0][1] = Q3[1][0] = 0.05
    u_star3 = [0.6 + 0.2 * rng.random() for _ in range(k3)]
    # Solve z_star3 in range(Gamma3) with Gamma3^T z_star3 = Q3 u_star3
    target3 = mat_vec(Q3, u_star3)
    G3 = mat_mul(mat_T(Gamma3), Gamma3)
    # 3x3 solve for xi*
    A3_aug = [G3[i][:] + [target3[i]] for i in range(k3)]
    for col in range(k3):
        piv = max(range(col, k3), key=lambda r: abs(A3_aug[r][col]))
        A3_aug[col], A3_aug[piv] = A3_aug[piv], A3_aug[col]
        for r in range(col + 1, k3):
            fac = A3_aug[r][col] / A3_aug[col][col]
            for c in range(col, k3 + 1):
                A3_aug[r][c] -= fac * A3_aug[col][c]
    xi_star3 = [0.0] * k3
    for i in range(k3 - 1, -1, -1):
        s_v = A3_aug[i][k3] - sum(A3_aug[i][j] * xi_star3[j] for j in range(i + 1, k3))
        xi_star3[i] = s_v / A3_aug[i][i]
    z_star3 = mat_vec(Gamma3, xi_star3)
    d3 = vec_scale(0.5, mat_vec(Gamma3, u_star3))
    gamma3 = 0.05
    eta3 = 0.04
    u_min3 = 0.5 * min(u_star3)
    u_max3 = 2.0 * max(u_star3)
    R3 = 0.02
    # Start well inside tube
    xi0_3 = [0.03 * (rng.random() - 0.5) for _ in range(k3)]
    z3_un = vec_add(z_star3, mat_vec(Gamma3, xi0_3))
    u3_un = [u_star3[j] + 0.03 * (rng.random() - 0.5) for j in range(k3)]
    W0_3 = hypo_lyapunov(Gamma3, z_star3, u_star3, gamma3, z3_un, u3_un)
    mono_contract_ok = True
    W_prev3 = W0_3
    for _ in range(600):
        z3_un, u3_un, _ = multi_eos_step(Gamma3, Q3, d3, eta3, z3_un, u3_un)
        W_cur3 = hypo_lyapunov(Gamma3, z_star3, u_star3, gamma3, z3_un, u3_un)
        if W_cur3 > W_prev3 + 1e-13:
            mono_contract_ok = False
        W_prev3 = W_cur3
    contraction_ratio = W_prev3 / max(1e-12, W0_3)

    # ISS disturbed trajectory with non-zero bounded perturbations in range(Gamma3)
    z3_iss = vec_add(z_star3, mat_vec(Gamma3, xi0_3))
    u3_iss = [u_star3[j] + 0.03 * (rng.random() - 0.5) for j in range(k3)]
    iss_max_W = hypo_lyapunov(Gamma3, z_star3, u_star3, gamma3, z3_iss, u3_iss)
    iss_u_ok = True
    eps_iss = 0.004
    for _ in range(600):
        zb, ub, _ = multi_eos_step(Gamma3, Q3, d3, eta3, z3_iss, u3_iss)
        # Non-zero step remainder inside range(Gamma3)
        xi_rem = [rng.gauss(0.0, 1.0) for _ in range(k3)]
        rz_raw = mat_vec(Gamma3, xi_rem)
        nz = max(1e-12, norm2(rz_raw))
        rz = vec_scale(0.8 * eps_iss * eta3 / nz, rz_raw)
        ru_raw = [rng.gauss(0.0, 1.0) for _ in range(k3)]
        nu = max(1e-12, norm2(ru_raw))
        ru = vec_scale(0.8 * eps_iss * eta3 / nu, ru_raw)
        z3_iss = vec_add(zb, rz)
        u3_iss = vec_add(ub, ru)
        W_iss = hypo_lyapunov(Gamma3, z_star3, u_star3, gamma3, z3_iss, u3_iss)
        iss_max_W = max(iss_max_W, W_iss)
        if any(ui < u_min3 or ui > u_max3 for ui in u3_iss):
            iss_u_ok = False

    # --- A4: Cross-mode indefinite wall k=2, m=2 (0 < q < c) ---
    q4 = 0.35 + 0.2 * rng.random()
    c4 = q4 + 0.45 + 0.3 * rng.random()
    Q4 = [[q4, -c4], [-c4, q4]]
    Gamma4 = [[1.0, 0.0], [0.0, 1.0]]
    u_star4 = [0.6 + 0.1 * rng.random()] * 2
    z_star4 = [(q4 - c4) * u_star4[0]] * 2
    d4 = [0.5 * u_star4[0]] * 2
    # 1D slice (e_0 only): scalar Q=q4 > 0 contracts
    eta4 = 0.04
    z1d, u1d = [(q4 * u_star4[0]) + 0.05], [u_star4[0] + 0.05]
    v1d_init = hamiltonian([q4 * u_star4[0]], [u_star4[0]], z1d, u1d)
    for _ in range(400):
        z1d, u1d, _ = multi_eos_step([[1.0]], [[q4]], [0.5 * u_star4[0]], eta4, z1d, u1d)
    v1d_final = hamiltonian([q4 * u_star4[0]], [u_star4[0]], z1d, u1d)

    # 2D coupled diagonal start inside bounded tube R4=0.05
    R4 = 0.05
    z2d = [z_star4[0] + 0.03] * 2
    u2d = [u_star4[0] + 0.03] * 2
    v2d_prev = hamiltonian(z_star4, u_star4, z2d, u2d)
    esc_step = None
    mono_grow_in_tube = True
    for t in range(1, 2001):
        z2d, u2d, _ = multi_eos_step(Gamma4, Q4, d4, eta4, z2d, u2d)
        if any(ui <= 0.0 for ui in u2d):
            esc_step = t
            break
        v2d_cur = hamiltonian(z_star4, u_star4, z2d, u2d)
        if v2d_cur <= v2d_prev:
            mono_grow_in_tube = False
        v2d_prev = v2d_cur
        if v2d_cur > R4:
            esc_step = t
            break

    return {
        "seed": seed,
        "a1_lcp_res": lcp1["lcp_res"],
        "a1_dual_neg": lcp1["dual_neg"],
        "a1_proj_viol": max_proj_viol,
        "a1_suppressed_count": len(suppressed_idxs),
        "a1_suppressed_max_ratio": suppressed_max_ratio,
        "a2_max_id_err": a2_max_id_err,
        "a2_min_dv": a2_min_dv,
        "a3_mono_contract_ok": mono_contract_ok,
        "a3_contraction_ratio": contraction_ratio,
        "a3_iss_u_ok": iss_u_ok,
        "a3_iss_max_W": iss_max_W,
        "a3_R": R3,
        "a4_slice1d_ratio": v1d_final / max(1e-12, v1d_init),
        "a4_mono_grow_in_tube": mono_grow_in_tube,
        "a4_esc_step": esc_step if esc_step is not None else -1,
    }


# ============================================================================
# Pure-Stdlib MLP Forward/Backward Helper (for `-B -O` verification without torch)
# ============================================================================

def act_tanh(x: float) -> tuple[float, float]:
    y = math.tanh(x)
    return y, 1.0 - y * y


def act_gelu_exact(x: float) -> tuple[float, float]:
    s = 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))
    pdf = math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)
    return x * s, s + x * pdf


def mlp_loss_grad_pure(
    X: list[list[float]],
    Y: list[list[float]],
    weights: list[list[list[float]]],
    biases: list[list[float]],
    act_name: str,
) -> tuple[float, list[list[list[float]]], list[list[float]]]:
    """Exact forward + backprop MSE loss `0.5 * mean((out - Y)^2)` matching PyTorch `float64`."""
    act_fn = act_tanh if act_name == "tanh" else act_gelu_exact
    n_samples = len(X)
    out_dim = len(Y[0])
    L = len(weights)
    gw = [[[0.0] * len(weights[l][i]) for i in range(len(weights[l]))] for l in range(L)]
    gb = [[0.0] * len(biases[l]) for l in range(L)]
    tot_loss = 0.0
    scale = 1.0 / float(n_samples * out_dim)

    for s_idx in range(n_samples):
        hs: list[list[float]] = [X[s_idx]]
        d_acts: list[list[float]] = []
        cur = X[s_idx]
        for l in range(L):
            out_rows = len(weights[l])
            pre = [dot(weights[l][i], cur) + biases[l][i] for i in range(out_rows)]
            if l < L - 1:
                nxt = []
                d_act = []
                for p_val in pre:
                    v, dv = act_fn(p_val)
                    nxt.append(v)
                    d_act.append(dv)
                d_acts.append(d_act)
                cur = nxt
            else:
                cur = pre
            hs.append(cur)
        diff = [hs[-1][j] - Y[s_idx][j] for j in range(out_dim)]
        tot_loss += 0.5 * scale * sum(d_i * d_i for d_i in diff)
        delta = [scale * d_i for d_i in diff]
        for l in range(L - 1, -1, -1):
            in_vec = hs[l]
            for i in range(len(weights[l])):
                gb[l][i] += delta[i]
                for j in range(len(in_vec)):
                    gw[l][i][j] += delta[i] * in_vec[j]
            if l > 0:
                prev_dim = len(in_vec)
                prev_delta = [0.0] * prev_dim
                for j in range(prev_dim):
                    s_back = sum(weights[l][i][j] * delta[i] for i in range(len(weights[l])))
                    prev_delta[j] = s_back * d_acts[l - 1][j]
                delta = prev_delta
    return tot_loss, gw, gb
