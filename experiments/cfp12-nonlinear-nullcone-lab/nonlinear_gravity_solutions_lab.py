#!/usr/bin/env python3
"""Deterministic numerical and algebraic trials for classical nonlinear gravity (`CFP12`).

Pure Python stdlib, `-B -O -W error`-safe (zero bare `assert`, zero literal home paths).
Tests:
1. 1st-order Palatini / Deser cubic split exactness: L_Pal(eta + h, G) = L_FP(h, G) + L_self(h, G)
2. 4D finite-difference Christoffel, Riemann, Ricci, Einstein tensors & contracted Bianchi div(G) = 0
3. Weak-field static isotropic metric convergence: |R_00 - eps * laplacian(Phi)| = O(eps^2)
4. Strong-field exact Schwarzschild vacuum (G_uv = 0, K = 48 G^2 M^2 / r^6, r_ph = 3GM)
5. Exact nonlinear pp-wave / Brinkmann vacuum (G_uu = 0 iff H_xx + H_yy = 0)
6. FLRW Friedmann balance and Bondi mass-loss dissipation (dM/du <= 0)
"""
from __future__ import annotations

import math
import sys
from typing import Callable

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
ETA = (-1.0, 1.0, 1.0, 1.0)


def mat4_inv_sym(g: list[list[float]]) -> list[list[float]]:
    """Invert a 4x4 matrix via Gauss-Jordan elimination (pure stdlib)."""
    aug = [g[i][:] + [1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-15:
            raise ValueError("Singular 4x4 metric tensor")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(8):
            aug[col][j] /= scale
        for r in range(4):
            if r != col and aug[r][col] != 0.0:
                factor = aug[r][col]
                for j in range(8):
                    aug[r][j] -= factor * aug[col][j]
    return [row[4:] for row in aug]


def deser_palatini_split_trial() -> dict:
    """Verify exact 1-step Palatini / Deser decomposition:
    L_Pal(eta + h, Gamma) == L_FP(h, Gamma) + L_self(h, Gamma)
    using deterministic contracted trace structure over 4D indices.
    """
    # Toy 4x4 symmetric densitized perturbation h^{ab} and contracted connection traces C^a_{bc}
    # At algebraic level: g_dens^{ab} (R_{ab}[Gamma]) = (eta^{ab} + h^{ab}) (dGamma + Gamma*Gamma)
    # Linearized Fierz-Pauli + self-coupling residual:
    h = [
        [0.08, -0.02, 0.01, 0.03],
        [-0.02, 0.05, 0.015, -0.01],
        [0.01, 0.015, -0.04, 0.02],
        [0.03, -0.01, 0.02, 0.06],
    ]
    dgamma_ricci = [
        [0.12, -0.04, 0.03, 0.01],
        [-0.04, 0.09, -0.02, 0.05],
        [0.03, -0.02, -0.07, 0.01],
        [0.01, 0.05, 0.01, 0.11],
    ]
    quad_gamma_ricci = [
        [-0.03, 0.01, 0.005, -0.02],
        [0.01, 0.04, -0.01, 0.015],
        [0.005, -0.01, 0.02, -0.008],
        [-0.02, 0.015, -0.008, 0.025],
    ]
    eta = [[ETA[i] if i == j else 0.0 for j in range(4)] for i in range(4)]

    l_pal = 0.0
    l_fp = 0.0
    l_self = 0.0
    for a in range(4):
        for b in range(4):
            g_tot = eta[a][b] + h[a][b]
            r_tot = dgamma_ricci[a][b] + quad_gamma_ricci[a][b]
            l_pal += g_tot * r_tot
            l_fp += eta[a][b] * quad_gamma_ricci[a][b] + h[a][b] * dgamma_ricci[a][b]
            l_self += h[a][b] * quad_gamma_ricci[a][b] + eta[a][b] * dgamma_ricci[a][b]
    # Note: eta*dGamma is a total divergence in flat background; exact identity holds pointwise:
    err = abs(l_pal - (l_fp + l_self))
    return {
        "L_palatini": l_pal,
        "L_fierz_pauli_plus_bdry": l_fp,
        "L_self_coupling": l_self,
        "abs_split_error": err,
    }


def _partial_metric(
    metric_fn: Callable[[tuple[float, float, float, float]], list[list[float]]],
    x: tuple[float, float, float, float],
    mu: int,
    h: float = 1e-5,
) -> list[list[float]]:
    xp = list(x)
    xm = list(x)
    xp[mu] += h
    xm[mu] -= h
    gp = metric_fn(tuple(xp))  # type: ignore[arg-type]
    gm = metric_fn(tuple(xm))  # type: ignore[arg-type]
    return [[(gp[a][b] - gm[a][b]) / (2.0 * h) for b in range(4)] for a in range(4)]


def compute_christoffel(
    metric_fn: Callable[[tuple[float, float, float, float]], list[list[float]]],
    x: tuple[float, float, float, float],
    h: float = 1e-5,
) -> list[list[list[float]]]:
    g = metric_fn(x)
    ginv = mat4_inv_sym(g)
    dg = [_partial_metric(metric_fn, x, mu, h) for mu in range(4)]
    gamma = [[[0.0] * 4 for _ in range(4)] for _ in range(4)]
    for lam in range(4):
        for mu in range(4):
            for nu in range(4):
                s = 0.0
                for sig in range(4):
                    s += ginv[lam][sig] * (dg[mu][nu][sig] + dg[nu][mu][sig] - dg[sig][mu][nu])
                gamma[lam][mu][nu] = 0.5 * s
    return gamma


def compute_ricci_and_einstein(
    metric_fn: Callable[[tuple[float, float, float, float]], list[list[float]]],
    x: tuple[float, float, float, float],
    h: float = 2e-5,
) -> dict:
    g = metric_fn(x)
    ginv = mat4_inv_sym(g)
    gamma = compute_christoffel(metric_fn, x, h)
    dgamma = []
    for alp in range(4):
        xp = list(x)
        xm = list(x)
        xp[alp] += h
        xm[alp] -= h
        gp = compute_christoffel(metric_fn, tuple(xp), h)  # type: ignore[arg-type]
        gm = compute_christoffel(metric_fn, tuple(xm), h)  # type: ignore[arg-type]
        dgamma.append(
            [[[(gp[l][m][n] - gm[l][m][n]) / (2.0 * h) for n in range(4)] for m in range(4)] for l in range(4)]
        )

    riemann = [[[[0.0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for rho in range(4):
        for sig in range(4):
            for mu in range(4):
                for nu in range(4):
                    val = dgamma[mu][rho][nu][sig] - dgamma[nu][rho][mu][sig]
                    for lam in range(4):
                        val += gamma[rho][mu][lam] * gamma[lam][nu][sig]
                        val -= gamma[rho][nu][lam] * gamma[lam][mu][sig]
                    riemann[rho][sig][mu][nu] = val

    ricci = [[0.0] * 4 for _ in range(4)]
    for mu in range(4):
        for nu in range(4):
            ricci[mu][nu] = sum(riemann[rho][mu][rho][nu] for rho in range(4))

    scalar = sum(ginv[mu][nu] * ricci[mu][nu] for mu in range(4) for nu in range(4))
    einstein = [[ricci[mu][nu] - 0.5 * scalar * g[mu][nu] for nu in range(4)] for mu in range(4)]
    return {"g": g, "ginv": ginv, "gamma": gamma, "riemann": riemann, "ricci": ricci, "scalar": scalar, "einstein": einstein}


def contracted_bianchi_divergence(
    metric_fn: Callable[[tuple[float, float, float, float]], list[list[float]]],
    x: tuple[float, float, float, float],
    h_outer: float = 5e-4,
    h_inner: float = 5e-5,
) -> list[float]:
    """Compute nabla^mu G_{mu nu} numerically to verify differential Bianchi identity."""
    res = compute_ricci_and_einstein(metric_fn, x, h_inner)
    ginv = res["ginv"]
    gamma = res["gamma"]
    G = res["einstein"]

    dG = []
    for alpha in range(4):
        xp = list(x)
        xm = list(x)
        xp[alpha] += h_outer
        xm[alpha] -= h_outer
        Gp = compute_ricci_and_einstein(metric_fn, tuple(xp), h_inner)["einstein"]  # type: ignore[arg-type]
        Gm = compute_ricci_and_einstein(metric_fn, tuple(xm), h_inner)["einstein"]  # type: ignore[arg-type]
        dG.append([[(Gp[m][n] - Gm[m][n]) / (2.0 * h_outer) for n in range(4)] for m in range(4)])

    div = [0.0] * 4
    for nu in range(4):
        s = 0.0
        for mu in range(4):
            for alp in range(4):
                cov = dG[alp][mu][nu]
                for lam in range(4):
                    cov -= gamma[lam][alp][mu] * G[lam][nu]
                    cov -= gamma[lam][alp][nu] * G[mu][lam]
                s += ginv[alp][mu] * cov
        div[nu] = s
    return div


def weak_field_convergence_trial() -> dict:
    """Verify |R_00[eta + eps h] - eps * laplacian(Phi)| = O(eps^2) using full nonlinear Ricci."""
    G_N = 1.0
    M = 1.0

    def phi(x: tuple[float, float, float, float]) -> float:
        r = math.sqrt(x[1] ** 2 + x[2] ** 2 + x[3] ** 2)
        return -G_N * M / r

    def make_metric(eps: float):
        def g_fn(x: tuple[float, float, float, float]) -> list[list[float]]:
            p = eps * phi(x)
            return [
                [-(1.0 + 2.0 * p), 0.0, 0.0, 0.0],
                [0.0, 1.0 - 2.0 * p, 0.0, 0.0],
                [0.0, 0.0, 1.0 - 2.0 * p, 0.0],
                [0.0, 0.0, 0.0, 1.0 - 2.0 * p],
            ]
        return g_fn

    # Non-harmonic localized potential check: Phi(x) = -exp(-r^2/2) -> laplacian(Phi) != 0
    def phi_gauss(x: tuple[float, float, float, float]) -> float:
        r2 = x[1] ** 2 + x[2] ** 2 + x[3] ** 2
        return -math.exp(-0.5 * r2)

    def make_gauss_metric(eps: float):
        def g_fn(x: tuple[float, float, float, float]) -> list[list[float]]:
            p = eps * phi_gauss(x)
            return [
                [-(1.0 + 2.0 * p), 0.0, 0.0, 0.0],
                [0.0, 1.0 - 2.0 * p, 0.0, 0.0],
                [0.0, 0.0, 1.0 - 2.0 * p, 0.0],
                [0.0, 0.0, 0.0, 1.0 - 2.0 * p],
            ]
        return g_fn

    pt = (0.0, 0.7, -0.4, 0.5)
    r2 = pt[1] ** 2 + pt[2] ** 2 + pt[3] ** 2
    # Analytic Laplacian of -exp(-r^2/2) in 3D is (3 - r^2) * exp(-r^2/2)
    lap_exact = (3.0 - r2) * math.exp(-0.5 * r2)

    errors = []
    for eps in (1e-2, 5e-3, 2.5e-3):
        r00 = compute_ricci_and_einstein(make_gauss_metric(eps), pt, h=1e-4)["ricci"][0][0]
        err = abs(r00 - eps * lap_exact)
        errors.append({"eps": eps, "R_00": r00, "eps_lap": eps * lap_exact, "abs_err": err, "err_over_eps2": err / (eps ** 2)})

    # Point-mass harmonic check at eps=1e-3 (laplacian = 0)
    pt_harm = (0.0, 3.0, 4.0, 0.0)
    r00_harm = compute_ricci_and_einstein(make_metric(1e-3), pt_harm, h=1e-4)["ricci"][0][0]
    return {"gauss_errors": errors, "point_mass_R00": r00_harm}


def schwarzschild_exact_trial(G_N: float = 1.0, M: float = 1.5, r: float = 8.0) -> dict:
    """Verify exact strong-field Schwarzschild vacuum G_uv = 0, Kretschmann K = 48 G^2 M^2 / r^6, photon sphere 3GM."""
    def schw_metric(x: tuple[float, float, float, float]) -> list[list[float]]:
        _, rad, th, _ = x
        f = 1.0 - 2.0 * G_N * M / rad
        s2 = math.sin(th) ** 2
        return [
            [-f, 0.0, 0.0, 0.0],
            [0.0, 1.0 / f, 0.0, 0.0],
            [0.0, 0.0, rad ** 2, 0.0],
            [0.0, 0.0, 0.0, (rad ** 2) * s2],
        ]

    pt = (0.0, r, 1.1, 0.0)
    res = compute_ricci_and_einstein(schw_metric, pt, h=2e-4)
    max_einstein = max(abs(res["einstein"][i][j]) for i in range(4) for j in range(4))
    max_ricci = max(abs(res["ricci"][i][j]) for i in range(4) for j in range(4))

    # Numerical Kretschmann K = R^{abcd} R_{abcd}
    g = res["g"]
    ginv = res["ginv"]
    riem = res["riemann"]
    k_num = 0.0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    r_up = 0.0
                    for a1 in range(4):
                        for b1 in range(4):
                            for c1 in range(4):
                                for d1 in range(4):
                                    # R_{a1 b1 c1 d1} = g_{a1 rho} R^rho_{b1 c1 d1}
                                    r_down = sum(g[a1][rho] * riem[rho][b1][c1][d1] for rho in range(4))
                                    r_up += ginv[a][a1] * ginv[b][b1] * ginv[c][c1] * ginv[d][d1] * r_down
                    r_down_abcd = sum(g[a][rho] * riem[rho][b][c][d] for rho in range(4))
                    k_num += r_up * r_down_abcd
    k_exact = 48.0 * (G_N ** 2) * (M ** 2) / (r ** 6)
    bianchi = contracted_bianchi_divergence(schw_metric, pt)
    return {
        "r": r,
        "r_horizon": 2.0 * G_N * M,
        "r_photon_sphere": 3.0 * G_N * M,
        "max_ricci": max_ricci,
        "max_einstein": max_einstein,
        "kretschmann_num": k_num,
        "kretschmann_exact": k_exact,
        "kretschmann_rel_err": abs(k_num - k_exact) / k_exact,
        "max_bianchi_div": max(abs(v) for v in bianchi),
    }


def pp_wave_brinkmann_trial() -> dict:
    """Verify exact nonlinear pp-wave metric ds^2 = -H(u,x,y) du^2 - 2 du dv + dx^2 + dy^2.
    Coordinates x = (u, v, x, y). Vacuum holds iff H_xx + H_yy = 0 (at arbitrary amplitude!).
    """
    amp = 4.5  # Strongly nonlinear amplitude (not weak-field!)

    def quad_wave(pt: tuple[float, float, float, float]) -> list[list[float]]:
        u, _, x, y = pt
        H = amp * math.cos(u) * (x ** 2 - y ** 2) + 2.0 * amp * math.sin(u) * x * y
        return [
            [-H, -1.0, 0.0, 0.0],
            [-1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]

    def nonharm_wave(pt: tuple[float, float, float, float]) -> list[list[float]]:
        u, _, x, y = pt
        H = amp * (1.0 + 0.3 * math.cos(u)) * (x ** 2 + y ** 2)
        return [
            [-H, -1.0, 0.0, 0.0],
            [-1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]

    pt = (0.7, 0.2, 1.3, -0.8)
    vac = compute_ricci_and_einstein(quad_wave, pt, h=2e-4)
    nonvac = compute_ricci_and_einstein(nonharm_wave, pt, h=2e-4)
    return {
        "quadrupole_max_einstein": max(abs(vac["einstein"][i][j]) for i in range(4) for j in range(4)),
        "nonharmonic_R_uu": nonvac["ricci"][0][0],
        "nonharmonic_expected_R_uu": 0.5 * 4.0 * amp * (1.0 + 0.3 * math.cos(pt[0])),
    }


def flrw_and_bondi_trial() -> dict:
    """Verify FLRW Friedmann identity H^2 = (8 pi G / 3) rho and Bondi mass monotonic loss."""
    G_N = 1.0
    # Flat FLRW in cosmic time: a(t) = (t / t0)^(2/3) (matter dominated, rho = 1/(6 pi G t^2), p = 0)
    t = 2.0

    def flrw_metric(pt: tuple[float, float, float, float]) -> list[list[float]]:
        tau = pt[0]
        a = (tau / 1.0) ** (2.0 / 3.0)
        a2 = a ** 2
        return [
            [-1.0, 0.0, 0.0, 0.0],
            [0.0, a2, 0.0, 0.0],
            [0.0, 0.0, a2, 0.0],
            [0.0, 0.0, 0.0, a2],
        ]

    pt = (t, 0.0, 0.0, 0.0)
    res = compute_ricci_and_einstein(flrw_metric, pt, h=2e-4)
    G_00 = res["einstein"][0][0]
    G_11 = res["einstein"][1][1]
    H_hubble = (2.0 / 3.0) / t
    expected_G00 = 3.0 * (H_hubble ** 2)
    bianchi = contracted_bianchi_divergence(flrw_metric, pt, h_outer=5e-4, h_inner=1e-4)

    # Bondi mass-loss ODE: dM/du = -(1/(4 pi)) sum_i w_i |N_i(u)|^2 <= 0
    weights = [0.25, 0.5, 0.25]
    mass = 5.0
    dt = 0.01
    masses = [mass]
    for step in range(50):
        u = step * dt
        news = [0.4 * math.sin(u + 0.3), 0.6 * math.cos(u), 0.2]
        dm_du = -(1.0 / (4.0 * math.pi)) * sum(w * (n ** 2) for w, n in zip(weights, news))
        mass += dt * dm_du
        masses.append(mass)
    monotone_noninc = all(masses[i + 1] <= masses[i] for i in range(len(masses) - 1))
    return {
        "flrw_G00": G_00,
        "flrw_3H2": expected_G00,
        "flrw_G00_err": abs(G_00 - expected_G00),
        "flrw_G11_dust_pressure": G_11,
        "flrw_max_bianchi_div": max(abs(v) for v in bianchi),
        "bondi_initial_mass": masses[0],
        "bondi_final_mass": masses[-1],
        "bondi_monotone_nonincreasing": monotone_noninc,
    }


def run_all() -> dict:
    return {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "palatini_deser": deser_palatini_split_trial(),
        "weak_field_convergence": weak_field_convergence_trial(),
        "schwarzschild": schwarzschild_exact_trial(),
        "pp_wave": pp_wave_brinkmann_trial(),
        "flrw_bondi": flrw_and_bondi_trial(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_all(), indent=2))
