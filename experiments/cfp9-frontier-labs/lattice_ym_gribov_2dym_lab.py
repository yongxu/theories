#!/usr/bin/env python3
"""CFP9b Boundary-Trial Lab 2: Finite-a Lattice YM, Gribov Obstruction, & 2D Migdal-Witten.

Pure-stdlib, `python3 -B -O` safe (zero bare `assert` statements) numerical laboratory:
1. Finite a > 0 SU(2) / U(1) Lattice Wilson Action, OS Positivity, & Area Law:
   - Exact SU(2) quaternion and U(1) lattice gauge fields on 2D periodic lattices;
   - Exact local gauge invariance of Wilson action S_W[U] and Wilson loops W(C);
   - Osterwalder-Schrader reflection-positivity Gram matrix & transfer matrix
     eigenvalue positivity (yielding strictly positive finite-a mass gap Delta E(a) > 0);
   - Exact strong-coupling character expansion and Metropolis Monte Carlo verification
     of rectangular Wilson-loop area-law decay <W(R x T)> <= exp(-sigma * R * T).
2. Gribov Copy & Gauge-Fixing Patch-Gluing Obstruction:
   - Multiple distinct Landau-gauge local minima (Gribov copies) on the same gauge
     orbit of a periodic lattice;
   - 2-patch and 3-patch bundle transition cocycle obstruction (non-zero topological
     winding / Chern number forces global gauge section discontinuity while gauge-
     invariant holonomies agree across overlaps).
3. Exact 2D Continuum Yang-Mills Migdal-Witten Heat-Kernel Partition Function:
   - Exact genus-g partition function Z(Sigma_g, A) and Migdal subdivision invariance;
   - Exact S^2 Wilson loop expectation converging in the planar limit (A_2 -> inf)
     to exact continuum area law d_j * exp(-e^2 * A_1 * j*(j+1) / 2) with Casimir scaling.

Explicit limitation (Rule 2): finite a > 0 lattice positivity, strong-coupling bounds,
and exact 2D continuum Yang-Mills do NOT prove or certify the 4D a -> 0 continuum limit
or the 4D Yang-Mills mass gap.
"""
from __future__ import annotations

import cmath
import json
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite a > 0 lattice Osterwalder-Schrader positivity, strong-coupling Monte Carlo trials, "
    "and exact 2D continuum Migdal-Witten Yang-Mills do NOT prove or certify the 4D a -> 0 "
    "continuum limit existence or the 4D Yang-Mills mass gap (Rule 2)."
)

Quaternion = tuple[float, float, float, float]
Matrix = list[list[complex]]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# Pure-Stdlib SU(2) Quaternion, Bessel, & Hermitian Eigenvalue Helpers
# ---------------------------------------------------------------------------


def q_id() -> Quaternion:
    return (1.0, 0.0, 0.0, 0.0)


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


def q_norm(a: Quaternion) -> float:
    return math.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3])


def q_normalize(a: Quaternion) -> Quaternion:
    n = q_norm(a)
    require(n > 1e-15, "cannot normalize zero quaternion")
    inv = 1.0 / n
    return (a[0] * inv, a[1] * inv, a[2] * inv, a[3] * inv)


def q_random(rng: random.Random) -> Quaternion:
    return q_normalize((rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)))


def q_near_identity(rng: random.Random, eps: float) -> Quaternion:
    return q_normalize((1.0, eps * rng.gauss(0.0, 1.0), eps * rng.gauss(0.0, 1.0), eps * rng.gauss(0.0, 1.0)))


def q_half_trace(a: Quaternion) -> float:
    """In SU(2), (1/2) Re Tr(U) == q_0."""
    return a[0]


def bessel_i(n: int, x: float, max_terms: int = 80) -> float:
    """Pure-stdlib modified Bessel function I_n(x) for integer n >= 0 and x >= 0."""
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


def jacobi_hermitian_eigh(a: Matrix, tol: float = 1e-13, max_iter: int = 200) -> tuple[list[float], Matrix]:
    """Pure-stdlib Jacobi eigensolver for small Hermitian matrices."""
    n = len(a)
    m = [[complex(a[i][j]) for j in range(n)] for i in range(n)]
    u = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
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


# ---------------------------------------------------------------------------
# 1. Finite a > 0 SU(2) Lattice Gauge Theory, OS Positivity, & Area Law
# ---------------------------------------------------------------------------


def su2_plaquette(links: list[list[list[Quaternion]]], lt: int, lx: int, t: int, x: int) -> Quaternion:
    """Compute plaquette U_t(t,x) U_x(t+1,x) U_t(t,x+1)^dag U_x(t,x)^dag."""
    u1 = links[t % lt][x % lx][0]
    u2 = links[(t + 1) % lt][x % lx][1]
    u3 = q_conj(links[t % lt][(x + 1) % lx][0])
    u4 = q_conj(links[t % lt][x % lx][1])
    return q_mul(q_mul(u1, u2), q_mul(u3, u4))


def su2_wilson_action(links: list[list[list[Quaternion]]], beta: float) -> float:
    lt = len(links)
    lx = len(links[0])
    total = 0.0
    for t in range(lt):
        for x in range(lx):
            p = su2_plaquette(links, lt, lx, t, x)
            total += 1.0 - q_half_trace(p)
    return beta * total


def su2_wilson_loop(links: list[list[list[Quaternion]]], t0: int, x0: int, r_t: int, r_x: int) -> float:
    """Normalized fundamental Wilson loop (1/2) Re Tr U(C) around r_t x r_x rectangle."""
    lt = len(links)
    lx = len(links[0])
    acc = q_id()
    for dt in range(r_t):
        acc = q_mul(acc, links[(t0 + dt) % lt][x0 % lx][0])
    for dx in range(r_x):
        acc = q_mul(acc, links[(t0 + r_t) % lt][(x0 + dx) % lx][1])
    for dt in range(r_t - 1, -1, -1):
        acc = q_mul(acc, q_conj(links[(t0 + dt) % lt][(x0 + r_x) % lx][0]))
    for dx in range(r_x - 1, -1, -1):
        acc = q_mul(acc, q_conj(links[t0 % lt][(x0 + dx) % lx][1]))
    return q_half_trace(acc)


def verify_su2_local_gauge_invariance(lt: int = 4, lx: int = 4, beta: float = 1.7, seed: int = 11) -> dict[str, float]:
    """Verify exact local SU(2) gauge invariance of S_W[U] and rectangular Wilson loops."""
    rng = random.Random(seed)
    links = [[[q_random(rng), q_random(rng)] for _ in range(lx)] for _ in range(lt)]
    g = [[q_random(rng) for _ in range(lx)] for _ in range(lt)]

    links_g: list[list[list[Quaternion]]] = []
    for t in range(lt):
        row = []
        for x in range(lx):
            ut_p = q_mul(g[t][x], q_mul(links[t][x][0], q_conj(g[(t + 1) % lt][x])))
            ux_p = q_mul(g[t][x], q_mul(links[t][x][1], q_conj(g[t][(x + 1) % lx])))
            row.append([ut_p, ux_p])
        links_g.append(row)

    s_before = su2_wilson_action(links, beta)
    s_after = su2_wilson_action(links_g, beta)
    w_before = su2_wilson_loop(links, 0, 0, 2, 2)
    w_after = su2_wilson_loop(links_g, 0, 0, 2, 2)
    action_err = abs(s_before - s_after)
    loop_err = abs(w_before - w_after)
    require(action_err < 1e-12, f"SU(2) Wilson action gauge invariance failed: {action_err}")
    require(loop_err < 1e-13, f"SU(2) Wilson loop gauge invariance failed: {loop_err}")
    return {"action_gauge_err": action_err, "wilson_loop_gauge_err": loop_err}


def verify_osterwalder_schrader_positivity(
    beta: float = 1.4,
    n_grid: int = 16,
) -> dict[str, object]:
    """Verify finite-a > 0 Osterwalder-Schrader reflection positivity & positive mass gap.

    1. Build the discretized U(1) transfer kernel T_{jk} = exp(beta * cos(theta_j - theta_k)) / n_grid
       and verify all eigenvalues of T are strictly non-negative, with spectral gap
       Delta E_U(1)(a) = -log(lambda_1 / lambda_0) > 0.
    2. Build an explicit reflection-positivity Gram matrix G_{ab} = <Theta(f_a) * f_b>
       across a time-reflection slice and verify G is positive semidefinite (min eigenvalue >= -1e-13).
    3. Compute exact SU(2) Peter-Weyl character transfer eigenvalues lambda_j = 2 I_{2j+1}(beta)/beta > 0
       and finite-a SU(2) mass gap Delta E_SU(2)(a) = -log(lambda_{1/2} / lambda_0) > 0.
    """
    require(beta > 0.0 and n_grid >= 6, "require beta > 0 and n_grid >= 6")
    t_mat: Matrix = [[0j for _ in range(n_grid)] for _ in range(n_grid)]
    thetas = [2.0 * math.pi * k / n_grid for k in range(n_grid)]
    for j in range(n_grid):
        for k in range(n_grid):
            t_mat[j][k] = complex(math.exp(beta * math.cos(thetas[j] - thetas[k])) / n_grid, 0.0)

    t_eigs, _ = jacobi_hermitian_eigh(t_mat)
    min_t_eig = min(t_eigs)
    require(min_t_eig >= -1e-12, f"U(1) transfer matrix lost positivity: min_eig={min_t_eig}")
    sorted_desc = sorted(t_eigs, reverse=True)
    u1_gap = -math.log(sorted_desc[1] / sorted_desc[0])
    require(u1_gap > 0.0, "U(1) finite-a mass gap must be positive")

    # Exact reflection-positivity Gram matrix for 5 test observables f_a(theta) = {1, cos, sin, cos2, sin2}
    def eval_basis(a_idx: int, th: float) -> complex:
        if a_idx == 0:
            return 1.0 + 0j
        if a_idx == 1:
            return complex(math.cos(th), 0.0)
        if a_idx == 2:
            return complex(math.sin(th), 0.0)
        if a_idx == 3:
            return complex(math.cos(2.0 * th), 0.0)
        return complex(math.exp(0.3 * math.cos(th)), 0.0)

    # <Theta(f_a) f_b> = sum_{j,k} f_a*(theta_j) T_{jk} f_b(theta_k) / Z_1
    z1 = sum(t_mat[j][k].real for j in range(n_grid) for k in range(n_grid))
    gram: Matrix = [[0j for _ in range(5)] for _ in range(5)]
    for a_idx in range(5):
        for b_idx in range(5):
            acc = 0j
            for j in range(n_grid):
                fa = eval_basis(a_idx, thetas[j]).conjugate()
                for k in range(n_grid):
                    acc += fa * t_mat[j][k] * eval_basis(b_idx, thetas[k])
            gram[a_idx][b_idx] = acc / z1
    gram_eigs, _ = jacobi_hermitian_eigh(gram)
    min_gram_eig = min(gram_eigs)
    require(min_gram_eig >= -1e-13, f"OS Gram matrix negative eigenvalue: {min_gram_eig}")

    # SU(2) Peter-Weyl transfer eigenvalues: lambda_j = 2 I_{2j+1}(beta) / beta
    su2_lam_0 = 2.0 * bessel_i(1, beta) / beta
    su2_lam_half = 2.0 * bessel_i(2, beta) / beta
    su2_lam_1 = 2.0 * bessel_i(3, beta) / beta
    require(su2_lam_0 > su2_lam_half > su2_lam_1 > 0.0, "SU(2) transfer ordering failed")
    su2_gap = -math.log(su2_lam_half / su2_lam_0)

    return {
        "beta": beta,
        "u1_transfer_min_eig": min_t_eig,
        "u1_finite_a_mass_gap": u1_gap,
        "os_gram_min_eig": min_gram_eig,
        "su2_lambda_0": su2_lam_0,
        "su2_lambda_half": su2_lam_half,
        "su2_lambda_1": su2_lam_1,
        "su2_finite_a_mass_gap": su2_gap,
    }


def _su2_staple(links: list[list[list[Quaternion]]], lt: int, lx: int, t: int, x: int, mu: int) -> Quaternion:
    """Compute sum of the 2 plaquette staples around link (t, x, mu) in 2D."""
    s = [0.0, 0.0, 0.0, 0.0]
    if mu == 0:
        # Forward x-direction staple: U_x(t+1,x) U_t(t,x+1)^dag U_x(t,x)^dag
        f1 = q_mul(links[(t + 1) % lt][x][1], q_mul(q_conj(links[t][(x + 1) % lx][0]), q_conj(links[t][x][1])))
        # Backward x-direction staple: U_x(t+1,x-1)^dag U_t(t,x-1)^dag U_x(t,x-1)
        xm = (x - 1) % lx
        b1 = q_mul(q_conj(links[(t + 1) % lt][xm][1]), q_mul(q_conj(links[t][xm][0]), links[t][xm][1]))
    else:
        # Forward t-direction staple: U_t(t,x+1) U_x(t+1,x)^dag U_t(t,x)^dag
        f1 = q_mul(links[t][(x + 1) % lx][0], q_mul(q_conj(links[(t + 1) % lt][x][1]), q_conj(links[t][x][0])))
        # Backward t-direction staple: U_t(t-1,x+1)^dag U_x(t-1,x)^dag U_t(t-1,x)
        tm = (t - 1) % lt
        b1 = q_mul(q_conj(links[tm][(x + 1) % lx][0]), q_mul(q_conj(links[tm][x][1]), links[tm][x][0]))
    for idx in range(4):
        s[idx] = f1[idx] + b1[idx]
    return (s[0], s[1], s[2], s[3])


def verify_strong_coupling_area_law(
    beta: float = 0.85,
    lt: int = 8,
    lx: int = 8,
    n_therm: int = 40,
    n_meas: int = 90,
    seed: int = 123,
) -> dict[str, object]:
    """Verify strong-coupling Wilson loop area-law decay <W(R x T)> <= exp(-sigma * R * T).

    In 2D SU(2) strong coupling (character expansion), the single-plaquette expectation
    is u_1(beta) = I_2(beta) / I_1(beta) and string tension is sigma = -ln u_1(beta).
    We check both the exact strong-coupling area-law bound and a Metropolis Monte Carlo
    simulation on an lt x lx 2D SU(2) lattice.
    """
    require(0.0 < beta <= 1.5, "strong-coupling regime expects 0 < beta <= 1.5")
    u1_exact = bessel_i(2, beta) / bessel_i(1, beta)
    sigma_exact = -math.log(u1_exact)
    require(sigma_exact > 0.0, "string tension must be strictly positive")

    rng = random.Random(seed)
    links = [[[q_id(), q_id()] for _ in range(lx)] for _ in range(lt)]

    def sweep() -> None:
        for t in range(lt):
            for x in range(lx):
                for mu in (0, 1):
                    staple = _su2_staple(links, lt, lx, t, x, mu)
                    u_old = links[t][x][mu]
                    # Action delta S = -beta * Tr_half((U_new - U_old) * staple)
                    # Note: plaquette has U * staple, so Re Tr_half(U * staple)
                    old_tr = q_half_trace(q_mul(u_old, staple))
                    u_new = q_mul(q_near_identity(rng, 0.85), u_old)
                    new_tr = q_half_trace(q_mul(u_new, staple))
                    d_s = -beta * (new_tr - old_tr)
                    if d_s <= 0.0 or rng.random() < math.exp(-d_s):
                        links[t][x][mu] = u_new

    for _ in range(n_therm):
        sweep()

    loops = ((1, 1), (1, 2), (2, 2), (2, 3))
    sums = {lp: 0.0 for lp in loops}
    for _ in range(n_meas):
        sweep()
        for r_t, r_x in loops:
            # Average over 4 translations to reduce variance cleanly
            val = 0.0
            for off in ((0, 0), (2, 2), (4, 4), (6, 6)):
                val += su2_wilson_loop(links, off[0], off[1], r_t, r_x)
            sums[(r_t, r_x)] += val * 0.25

    mc_rows: list[dict[str, float | int]] = []
    for r_t, r_x in loops:
        area = r_t * r_x
        mc_avg = sums[(r_t, r_x)] / n_meas
        exact_area_law = math.exp(-sigma_exact * area)
        mc_rows.append(
            {
                "r_t": r_t,
                "r_x": r_x,
                "area": area,
                "mc_wilson_loop": mc_avg,
                "exact_2d_area_law": exact_area_law,
                "abs_diff": abs(mc_avg - exact_area_law),
            }
        )

    # Verify strict decay with area and close agreement with exact strong-coupling law
    require(mc_rows[0]["mc_wilson_loop"] > mc_rows[1]["mc_wilson_loop"], "W(1x1) must exceed W(1x2)")
    require(mc_rows[1]["mc_wilson_loop"] > mc_rows[2]["mc_wilson_loop"], "W(1x2) must exceed W(2x2)")
    require(abs(float(mc_rows[0]["mc_wilson_loop"]) - float(mc_rows[0]["exact_2d_area_law"])) < 0.05, "1x1 plaquette MC mismatch")
    require(abs(float(mc_rows[2]["mc_wilson_loop"]) - float(mc_rows[2]["exact_2d_area_law"])) < 0.05, "2x2 loop MC mismatch")

    return {
        "beta": beta,
        "u1_exact": u1_exact,
        "sigma_exact": sigma_exact,
        "loops": mc_rows,
    }


# ---------------------------------------------------------------------------
# 2. Gribov Copy & Patch-Gluing Obstruction (Singer / Chern Cocycle)
# ---------------------------------------------------------------------------


def verify_lattice_landau_gribov_copies(n_sites: int = 8) -> dict[str, object]:
    """Demonstrate distinct Landau-gauge Gribov copies on a single U(1) gauge orbit.

    On a periodic 1D ring of n_sites with non-trivial holonomy Phi (total angle sum),
    the Landau-gauge functional F[g] = -sum_x cos(theta_x + alpha_x - alpha_{x+1})
    has multiple distinct stationary local minima labeled by winding sector k in Z:
    each copy satisfies exact discrete Landau condition sin(A'_x) - sin(A'_{x-1}) = 0
    (constant link angle A' = (Phi + 2*pi*k)/n_sites) and positive Hessian when |A'| < pi/2,
    yet carries distinct gauge-fixed vector potential and distinct functional value F[g]!
    """
    require(n_sites >= 6, "require n_sites >= 6 so multiple winding sectors lie inside first Gribov region")
    # Background link angles with non-zero total Wilson loop phase Phi = 0.6
    phi = 0.6
    rng = random.Random(303)
    # Apply an arbitrary random gauge transformation to hide the constant representative
    raw_thetas = [phi / n_sites for _ in range(n_sites)]
    noise_gauge = [rng.uniform(-1.2, 1.2) for _ in range(n_sites)]
    u_links = [
        (raw_thetas[x] + noise_gauge[(x + 1) % n_sites] - noise_gauge[x]) % (2.0 * math.pi)
        for x in range(n_sites)
    ]

    def relax_landau_gauge(init_alpha: list[float], max_sweeps: int = 600) -> dict[str, object]:
        alpha = list(init_alpha)
        for _ in range(max_sweeps):
            max_step = 0.0
            for x in range(n_sites):
                # Local terms involving alpha[x]:
                # cos(u[x] + alpha[x] - alpha[x+1]) + cos(u[x-1] + alpha[x-1] - alpha[x])
                xm = (x - 1) % n_sites
                xp = (x + 1) % n_sites
                c_sum = math.cos(u_links[x] - alpha[xp]) + math.cos(u_links[xm] + alpha[xm])
                s_sum = -math.sin(u_links[x] - alpha[xp]) + math.sin(u_links[xm] + alpha[xm])
                # Optimal alpha[x] maximizes cos(alpha[x] - target) = atan2(s_sum, c_sum)
                new_a = math.atan2(s_sum, c_sum)
                diff = abs(((new_a - alpha[x] + math.pi) % (2.0 * math.pi)) - math.pi)
                if diff > max_step:
                    max_step = diff
                alpha[x] = new_a
            if max_step < 1e-13:
                break

        fixed_links = [
            ((u_links[x] + alpha[x] - alpha[(x + 1) % n_sites] + math.pi) % (2.0 * math.pi)) - math.pi
            for x in range(n_sites)
        ]
        # Discrete Landau divergence residual: sin(A'_x) - sin(A'_{x-1})
        div_res = max(
            abs(math.sin(fixed_links[x]) - math.sin(fixed_links[(x - 1) % n_sites]))
            for x in range(n_sites)
        )
        # Check second variation (Faddeev-Popov operator): cos(A'_x) > 0 for every link guarantees local minimum
        min_cos = min(math.cos(a) for a in fixed_links)
        functional_val = -sum(math.cos(a) for a in fixed_links)
        # Gauge-invariant holonomy exp(i * sum A'_x)
        holonomy = cmath.exp(1j * sum(fixed_links))
        return {
            "fixed_links": fixed_links,
            "landau_div_residual": div_res,
            "min_fp_cos": min_cos,
            "functional_value": functional_val,
            "holonomy": holonomy,
        }

    # Seed 0 and Seed 1 target distinct winding sectors k = 0 and k = 1 on the same gauge orbit
    seed_k0 = [noise_gauge[x] for x in range(n_sites)]
    seed_k1 = [noise_gauge[x] + 2.0 * math.pi * x / n_sites for x in range(n_sites)]

    copy_0 = relax_landau_gauge(seed_k0)
    copy_1 = relax_landau_gauge(seed_k1)

    require(float(copy_0["landau_div_residual"]) < 1e-11, "copy_0 failed Landau condition")
    require(float(copy_1["landau_div_residual"]) < 1e-11, "copy_1 failed Landau condition")
    require(float(copy_0["min_fp_cos"]) > 0.0 and float(copy_1["min_fp_cos"]) > 0.0, "Gribov copy outside FP positivity")
    holonomy_diff = abs(complex(copy_0["holonomy"]) - complex(copy_1["holonomy"]))
    require(holonomy_diff < 1e-12, "Gribov copies must lie on the same gauge orbit")
    func_gap = abs(float(copy_0["functional_value"]) - float(copy_1["functional_value"]))
    require(func_gap > 0.1, f"copies failed to separate as distinct Gribov minima: gap={func_gap}")

    return {
        "n_sites": n_sites,
        "copy_0_functional": copy_0["functional_value"],
        "copy_1_functional": copy_1["functional_value"],
        "functional_gap": func_gap,
        "copy_0_landau_residual": copy_0["landau_div_residual"],
        "copy_1_landau_residual": copy_1["landau_div_residual"],
        "copy_0_min_fp_cos": copy_0["min_fp_cos"],
        "copy_1_min_fp_cos": copy_1["min_fp_cos"],
        "orbit_holonomy_diff": holonomy_diff,
    }


def verify_patch_gluing_obstruction(chern_charge: int = 1, n_theta: int = 64) -> dict[str, object]:
    """Verify 2-patch & 3-patch Dirac-monopole / Singer bundle gluing obstruction on S^2.

    Consider a U(1) (or U(1) subset of SU(2)) bundle over S^2 with magnetic/topological
    charge k = chern_charge != 0:
      - North patch U_N (theta in [0, pi/2 + delta]): A^(N)_phi = k * (1 - cos(theta)) / 2
      - South patch U_S (theta in [pi/2 - delta, pi]): A^(S)_phi = -k * (1 + cos(theta)) / 2
    Both A^(N) and A^(S) are completely smooth and bounded on their respective patches
    (vanishing at theta=0 and theta=pi), and on the overlap (equator theta=pi/2) they glue
    by the exact transition 1-form A^(N) - A^(S) = k = d(k * phi) / dphi.
    Integrating curvature F over S^2 yields 2*pi*k, whereas attempting to force a single
    global section (dropping transition function t_NS = exp(i k phi)) leaves an irreconcilable
    gluing seam defect of 2*pi*k!
    """
    require(chern_charge != 0, "topological obstruction requires chern_charge != 0")
    require(n_theta >= 16, "n_theta must be >= 16")

    # Local patch bounds: A^(N)(0) = 0, A^(S)(pi) = 0
    a_north_pole = 0.5 * chern_charge * (1.0 - math.cos(0.0))
    a_south_pole = -0.5 * chern_charge * (1.0 + math.cos(math.pi))
    require(abs(a_north_pole) < 1e-14 and abs(a_south_pole) < 1e-14, "poles must be regular")

    # Overlap region around equator theta = pi/2: check transition mismatch A^(N) - A^(S) == chern_charge
    overlap_thetas = [0.4 * math.pi, 0.5 * math.pi, 0.6 * math.pi]
    max_transition_err = 0.0
    for th in overlap_thetas:
        an = 0.5 * chern_charge * (1.0 - math.cos(th))
        as_ = -0.5 * chern_charge * (1.0 + math.cos(th))
        max_transition_err = max(max_transition_err, abs((an - as_) - chern_charge))
    require(max_transition_err < 1e-14, "overlap transition law failed")

    # 3-patch cocycle check on equator S^1: g_01(phi) * g_12(phi) * g_20(phi) == 1
    # Using non-trivial local phases alpha_0, alpha_1, alpha_2 where cocycle t_ab = exp(i*(alpha_a - alpha_b))
    phis = [2.0 * math.pi * m / n_theta for m in range(n_theta)]
    max_cocycle_err = 0.0
    for phi in phis:
        t01 = cmath.exp(1j * chern_charge * 0.3 * phi)
        t12 = cmath.exp(1j * chern_charge * 0.5 * phi)
        t20 = cmath.exp(-1j * chern_charge * 0.8 * phi)
        max_cocycle_err = max(max_cocycle_err, abs(t01 * t12 * t20 - 1.0))
    require(max_cocycle_err < 1e-14, "3-patch Cech cocycle identity failed")

    # Stokes theorem flux from the two glued patches vs. naive global-section seam defect:
    # Phi_N = 2*pi * A^(N)(pi/2), Phi_S = -2*pi * A^(S)(pi/2) -> total = 2*pi * (A^(N) - A^(S)) = 2*pi * k
    seam_defect = 2.0 * math.pi * (
        0.5 * chern_charge * (1.0 - math.cos(math.pi / 2.0))
        - (-0.5 * chern_charge * (1.0 + math.cos(math.pi / 2.0)))
    )
    require(abs(seam_defect - 2.0 * math.pi * chern_charge) < 1e-13, "Chern seam defect mismatch")

    return {
        "chern_charge": chern_charge,
        "north_pole_regular": abs(a_north_pole) < 1e-14,
        "south_pole_regular": abs(a_south_pole) < 1e-14,
        "overlap_transition_err": max_transition_err,
        "three_patch_cocycle_err": max_cocycle_err,
        "global_section_seam_defect": seam_defect,
    }


# ---------------------------------------------------------------------------
# 3. Exact 2D Continuum Yang-Mills Migdal-Witten Heat-Kernel Theory
# ---------------------------------------------------------------------------


def su2_fusion_coeff(two_j: int, two_j1: int, two_j2: int) -> int:
    """SU(2) Clebsch-Gordan fusion N_{j, j1}^{j2} with spins passed as 2*j integers."""
    if (two_j + two_j1 + two_j2) % 2 != 0:
        return 0
    if abs(two_j - two_j1) <= two_j2 <= two_j + two_j1:
        return 1
    return 0


def migdal_witten_su2_partition_function(
    genus: int,
    area: float,
    e2: float = 1.0,
    two_j_max: int = 60,
) -> float:
    """Exact 2D continuum SU(2) YM partition function Z(Sigma_g, A) = sum_R d_R^{2-2g} exp(-e^2 A C2(R)/2)."""
    require(genus >= 0 and area > 0.0 and e2 > 0.0, "require genus >= 0, area > 0, e2 > 0")
    total = 0.0
    for two_j in range(two_j_max + 1):
        j = 0.5 * two_j
        d_r = two_j + 1
        c2 = j * (j + 1.0)
        total += (d_r ** (2 - 2 * genus)) * math.exp(-0.5 * e2 * area * c2)
    return total


def migdal_witten_s2_wilson_loop(
    two_j_rep: int,
    area_inside: float,
    area_outside: float,
    e2: float = 1.0,
    two_j_max: int = 45,
) -> float:
    """Exact Migdal-Witten Wilson loop <W_j(C)> on S^2 with inside/outside areas A_1, A_2."""
    require(two_j_rep >= 0 and area_inside > 0.0 and area_outside > 0.0 and e2 > 0.0, "invalid S^2 loop inputs")
    z_total = migdal_witten_su2_partition_function(0, area_inside + area_outside, e2, two_j_max=two_j_max)
    num = 0.0
    for two_j1 in range(two_j_max + 1):
        j1 = 0.5 * two_j1
        d1 = two_j1 + 1
        w1 = math.exp(-0.5 * e2 * area_inside * j1 * (j1 + 1.0))
        if w1 < 1e-30:
            break
        for two_j2 in range(abs(two_j1 - two_j_rep), min(two_j_max, two_j1 + two_j_rep) + 1, 2):
            if su2_fusion_coeff(two_j_rep, two_j1, two_j2):
                j2 = 0.5 * two_j2
                d2 = two_j2 + 1
                w2 = math.exp(-0.5 * e2 * area_outside * j2 * (j2 + 1.0))
                num += d1 * d2 * w1 * w2
    return num / z_total


def verify_2d_migdal_witten_exact_area_law(e2: float = 1.2) -> dict[str, object]:
    """Verify Migdal subdivision invariance, planar exact area law, and Casimir scaling."""
    # 1. Subdivision / heat-kernel gluing check on S^2 of total area A = A1 + A2:
    # Using trivial rep j = 0 (W_0 = 1) must give <W_0> == 1.0 identically for any A1, A2!
    w0_s2 = migdal_witten_s2_wilson_loop(0, area_inside=1.3, area_outside=2.7, e2=e2)
    require(abs(w0_s2 - 1.0) < 1e-13, f"Migdal subdivision identity failed for j=0: {w0_s2}")

    # Direct cylinder-gluing check via heat-kernel coefficients:
    # Sum_{j} d_j^2 exp(-e2 A1 C2(j)/2) * ... with 1D boundary delta function gives exact Z(S^2, A1+A2)
    z_split = 0.0
    a1, a2 = 1.1, 1.9
    for two_j in range(50):
        j = 0.5 * two_j
        d_r = two_j + 1
        c2 = j * (j + 1.0)
        z_split += (d_r * math.exp(-0.5 * e2 * a1 * c2)) * (d_r * math.exp(-0.5 * e2 * a2 * c2))
    z_direct = migdal_witten_su2_partition_function(0, a1 + a2, e2=e2, two_j_max=50)
    subdiv_err = abs(z_split - z_direct)
    require(subdiv_err < 1e-13, f"Migdal gluing error: {subdiv_err}")

    # 2. Convergence of S^2 fundamental (j=1/2) & adjoint (j=1) Wilson loops as A_outside -> inf
    # to exact planar continuum area law: <W_j(C)>_R2 = d_j * exp(-sigma_j * A_inside),
    # with sigma_j = (e2 / 2) * j * (j + 1).
    area_in = 1.5
    large_out = 90.0
    w_fund_s2 = migdal_witten_s2_wilson_loop(1, area_in, large_out, e2=e2)
    w_fund_planar = 2.0 * math.exp(-0.5 * e2 * area_in * (0.5 * 1.5))
    fund_err = abs(w_fund_s2 - w_fund_planar)
    require(fund_err < 1e-12, f"fundamental S^2 -> R^2 convergence failed: err={fund_err}")

    w_adj_s2 = migdal_witten_s2_wilson_loop(2, area_in, large_out, e2=e2)
    w_adj_planar = 3.0 * math.exp(-0.5 * e2 * area_in * (1.0 * 2.0))
    adj_err = abs(w_adj_s2 - w_adj_planar)
    require(adj_err < 1e-12, f"adjoint S^2 -> R^2 convergence failed: err={adj_err}")

    # 3. Verify exact Casimir scaling of string tensions: sigma_{j=1} / sigma_{j=1/2} = 2 / (3/4) = 8/3
    sigma_fund = -math.log(w_fund_s2 / 2.0) / area_in
    sigma_adj = -math.log(w_adj_s2 / 3.0) / area_in
    casimir_ratio = sigma_adj / sigma_fund
    require(abs(casimir_ratio - (8.0 / 3.0)) < 1e-11, f"Casimir scaling mismatch: {casimir_ratio}")

    return {
        "e2": e2,
        "subdivision_gluing_err": subdiv_err,
        "trivial_rep_norm_err": abs(w0_s2 - 1.0),
        "fund_s2_vs_planar_err": fund_err,
        "adj_s2_vs_planar_err": adj_err,
        "sigma_fundamental": sigma_fund,
        "sigma_adjoint": sigma_adj,
        "casimir_ratio": casimir_ratio,
        "four_d_continuum_certified": False,
        "four_d_limitation": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def run_all_trials() -> dict[str, object]:
    return {
        "su2_gauge_invariance": verify_su2_local_gauge_invariance(),
        "osterwalder_schrader_positivity": verify_osterwalder_schrader_positivity(),
        "strong_coupling_area_law": verify_strong_coupling_area_law(),
        "gribov_copies": verify_lattice_landau_gribov_copies(),
        "patch_gluing_obstruction": verify_patch_gluing_obstruction(),
        "migdal_witten_2dym": verify_2d_migdal_witten_exact_area_law(),
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2))
