#!/usr/bin/env python3
"""CFP14 Approximate HSMI, Weakly Curved QNEC/QFC, & Two-Sided Effective Window Lab.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert` statements, zero
third-party dependencies, zero literal local-home paths) numerical boundary laboratory
for the five CFP14 mechanisms:
1. Sheared `L^2(R, du)` unitary diffeomorphism approx-HSMI commutator defect scaling
   against curvature/shear perturbation and window width `Delta_x`;
2. Weakly curved CLPW focusing phase diagram (`eps_IR(sigma^2, R, Delta_x)` vs. shear
   margin `sigma^2 * A / (4 * G)`), showing QFC survival below `L_curv`, breakdown above
   `L_curv`, and exact invariance under Type II trace shift `cShift`;
3. Finite-capacity (`eta_S < infinity`, `ell_P > 0`) discrete second-difference UV
   remainder `Delta_h^2 S_rel >= -uvDefect` vs. sub-Planck localization breakdown
   (`Delta_x <= ell_P`) and subcritical Kleitman-Rothschild phase (`beta < beta_c`);
4. Full U-shaped two-sided defect curve verifying unique mesoscopic optimum
   `Delta_x_* = (c_UV / c_IR)^(1/4) * sqrt(ell_P * L_curv)` and minimum
   `eps_min = 2 * sqrt(c_UV * c_IR) * (ell_P / L_curv)` plus window nonemptiness iff;
5. Finite-window defect log prefix counterexample (`Rule 2` / `yan |=|`) with
   `NEVER_CERTIFIED_BY_FINITE_LOGS = True`.

Explicit limitation (Rule 2): finite-grid quadratures, weak-curvature perturbative
models, and bounded discrete-difference sweeps cannot certify eternal premise
satisfaction, 4D interacting AQFT existence (Wall 1), or non-perturbative curved QFC
(Wall 2).
"""
from __future__ import annotations

import cmath
import json
import math
import sys
from typing import Callable, Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def require(condition: bool, message: str) -> None:
    """Explicit runtime guard (safe under `python3 -O`, never uses bare `assert`)."""
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 0. Shared Physical & Numerical Helpers
# ---------------------------------------------------------------------------


def horizon_newton_constant(hbar: float, eta_s: float) -> float:
    """Effective Newton constant `G = 1 / (4 * hbar * eta_S)` from finite capacity."""
    require(hbar > 0.0, f"hbar must be positive, got {hbar}")
    require(eta_s > 0.0, f"eta_s must be positive, got {eta_s}")
    return 1.0 / (4.0 * hbar * eta_s)


def planck_length(hbar: float, g_newton: float, c_light: float) -> float:
    """Planck length `ell_P = sqrt(hbar * G / c^3)`."""
    require(hbar > 0.0, f"hbar must be positive, got {hbar}")
    require(g_newton > 0.0, f"G must be positive, got {g_newton}")
    require(c_light > 0.0, f"c must be positive, got {c_light}")
    return math.sqrt(hbar * g_newton / (c_light ** 3))


def ir_defect(
    c_sigma: float,
    c_r: float,
    sigma_sq: float,
    curvature_r: float,
    delta_x: float,
) -> float:
    """Curved-spacetime IR defect `irDefect = c_sigma * sigma^2 * dx^2 + c_R * |R| * dx^2`."""
    require(c_sigma >= 0.0 and c_r >= 0.0, "c_sigma and c_R must be non-negative")
    require(sigma_sq >= 0.0, "sigma_sq must be non-negative")
    require(delta_x >= 0.0, "delta_x must be non-negative")
    return (c_sigma * sigma_sq + c_r * abs(curvature_r)) * (delta_x ** 2)


def uv_defect(
    c_uv: float,
    c_kr: float,
    gamma: float,
    ell_p: float,
    delta_x: float,
) -> float:
    """UV finite-capacity + KR remainder `c_UV*(ell_P/dx)^2 + c_KR*exp(-gamma*(dx/ell_P)^2)`."""
    require(c_uv >= 0.0 and c_kr >= 0.0 and gamma > 0.0, "invalid UV parameters")
    require(ell_p > 0.0 and delta_x > 0.0, "ell_p and delta_x must be positive")
    ratio = ell_p / delta_x
    inv_ratio = delta_x / ell_p
    return c_uv * (ratio ** 2) + c_kr * math.exp(-gamma * (inv_ratio ** 2))


def total_window_defect(
    c_uv: float,
    c_ir: float,
    ell_p: float,
    l_curv: float,
    delta_x: float,
) -> float:
    """Two-sided defect `c_UV * (ell_P / dx)^2 + c_IR * (dx / L_curv)^2`."""
    require(c_uv > 0.0 and c_ir > 0.0, "c_uv and c_ir must be positive")
    require(ell_p > 0.0 and l_curv > 0.0 and delta_x > 0.0, "scales must be positive")
    return c_uv * ((ell_p / delta_x) ** 2) + c_ir * ((delta_x / l_curv) ** 2)


def optimal_window_scale_and_min(
    c_uv: float,
    c_ir: float,
    ell_p: float,
    l_curv: float,
) -> tuple[float, float]:
    """Return `(Delta_x_*, eps_min)` for `total_window_defect`."""
    require(c_uv > 0.0 and c_ir > 0.0, "c_uv and c_ir must be positive")
    require(ell_p > 0.0 and l_curv > 0.0, "ell_p and l_curv must be positive")
    dx_star = ((c_uv / c_ir) ** 0.25) * math.sqrt(ell_p * l_curv)
    eps_min = 2.0 * math.sqrt(c_uv * c_ir) * (ell_p / l_curv)
    return dx_star, eps_min


def discrete_second_diff(func: Callable[[float], float], lam: float, step_h: float) -> float:
    """Centered discrete second difference `(f(lam+h) - 2 f(lam) + f(lam-h)) / h^2`."""
    require(step_h > 0.0, f"step_h must be positive, got {step_h}")
    return (func(lam + step_h) - 2.0 * func(lam) + func(lam - step_h)) / (step_h ** 2)


def simpson_integrate(xs: Sequence[float], vals: Sequence[complex]) -> complex:
    """Composite Simpson quadrature on uniform grid `xs`."""
    n = len(xs)
    require(n >= 3 and n % 2 == 1, f"Simpson grid needs odd n >= 3, got {n}")
    h = xs[1] - xs[0]
    acc = vals[0] + vals[-1]
    for idx in range(1, n - 1):
        acc += (4.0 if idx % 2 == 1 else 2.0) * vals[idx]
    return acc * (h / 3.0)


def l2_norm_sq(xs: Sequence[float], psi: Sequence[complex]) -> float:
    return float(simpson_integrate(xs, [abs(v) ** 2 for v in psi]).real)


def l2_diff_norm(xs: Sequence[float], psi1: Sequence[complex], psi2: Sequence[complex]) -> float:
    diff_sq = [abs(a - b) ** 2 for a, b in zip(psi1, psi2)]
    return math.sqrt(max(0.0, float(simpson_integrate(xs, diff_sq).real)))


# ---------------------------------------------------------------------------
# 1. Experiment 1: Sheared L^2(R, du) Unitary Approx-HSMI Defect Scaling
# ---------------------------------------------------------------------------


def _solve_psi_inv(y: float, delta: float) -> float:
    """Invert `psi(u) = u + delta * tanh(u) = y` for `|delta| < 0.8` via Newton."""
    require(abs(delta) < 0.8, f"perturbation amplitude {delta} exceeds invertibility bound")
    if delta == 0.0:
        return y
    u = y
    for _ in range(16):
        th = math.tanh(u)
        f_val = u + delta * th - y
        if abs(f_val) < 1e-15:
            break
        sech_sq = 1.0 - th * th
        fp = 1.0 + delta * sech_sq
        u -= f_val / fp
    return u


def _psi_inv_deriv(u_val: float, delta: float) -> float:
    """Derivative `(psi^{-1})'(psi(u_val)) = 1 / psi'(u_val)`."""
    if delta == 0.0:
        return 1.0
    th = math.tanh(u_val)
    return 1.0 / (1.0 + delta * (1.0 - th * th))


def _packet_phi(u: float) -> complex:
    """Smooth Schwartz-type test wavepacket in log-momentum `u = ln p`."""
    return complex(math.exp(-((u + 1.2) ** 2) / 1.8) * (1.0 + 0.3 * math.sin(u)), 0.0)


def _perturbed_l2_commutator_defect(
    xs: Sequence[float],
    t_boost: float,
    lam: float,
    delta_ir: float,
    uv_cap: float = 0.0,
) -> dict[str, float]:
    """Compute exact L^2 defect of `U_curv(t) V(lam) U_curv(-t) - V(exp(-2pi t) lam)`.

    `U_curv(t)` is the exact unitary pullback by `g_t(u) = psi^{-1}(psi(u) - 2*pi*t)`
    where `psi(u) = u + delta_ir * tanh(u)`. `V(lam)` is `exp(i * lam * p(u))` with
    `p(u) = exp(u) / (1 + uv_cap * exp(u))` (`uv_cap = 0` gives pure `exp(u)`).
    """
    phi_vals = [_packet_phi(u) for u in xs]
    phi_norm = math.sqrt(l2_norm_sq(xs, phi_vals))

    # Check unitarity of U_curv(t) directly on the grid via pullback Jacobian
    u_phi_vals: list[complex] = []
    lhs_vals: list[complex] = []
    rhs_vals: list[complex] = []
    exp_scale = math.exp(-2.0 * math.pi * t_boost)
    lam_scaled = exp_scale * lam

    for u, phi_u in zip(xs, phi_vals):
        psi_u = u + delta_ir * math.tanh(u)
        # g_t(u) = psi^{-1}(psi(u) - 2*pi*t)
        g_t_u = _solve_psi_inv(psi_u - 2.0 * math.pi * t_boost, delta_ir)
        # Jacobian dg_t/du = psi'(u) / psi'(g_t(u))
        th_u = math.tanh(u)
        th_g = math.tanh(g_t_u)
        jac = (1.0 + delta_ir * (1.0 - th_u * th_u)) / (1.0 + delta_ir * (1.0 - th_g * th_g))
        u_phi_vals.append(math.sqrt(jac) * _packet_phi(g_t_u))

        p_gt = math.exp(g_t_u) / (1.0 + uv_cap * math.exp(g_t_u))
        p_exact = math.exp(u - 2.0 * math.pi * t_boost) / (
            1.0 + uv_cap * math.exp(u - 2.0 * math.pi * t_boost)
        )
        lhs_vals.append(cmath.exp(1j * lam * p_gt) * phi_u)
        rhs_vals.append(cmath.exp(1j * lam * p_exact) * phi_u)

    u_phi_norm = math.sqrt(l2_norm_sq(xs, u_phi_vals))
    unitarity_err = abs(u_phi_norm - phi_norm) / phi_norm
    raw_l2_diff = l2_diff_norm(xs, lhs_vals, rhs_vals)
    affine_factor = 1.0 + abs(lam_scaled)
    normalized_defect = raw_l2_diff / (phi_norm * affine_factor)
    return {
        "unitarity_err": unitarity_err,
        "raw_l2_diff": raw_l2_diff,
        "normalized_defect": normalized_defect,
    }


def verify_sheared_l2_approx_hsmi(
    c_sigma: float = 0.25,
    c_r: float = 0.15,
    sigma_sq: float = 0.4,
    curvature_r: float = 0.6,
    dx_values: Sequence[float] = (0.0, 0.05, 0.10, 0.20, 0.40),
    t_boost: float = 0.18,
    lam: float = 0.85,
) -> dict[str, object]:
    """Experiment 1: sheared L^2 approx-HSMI commutator defect vs. perturbation & Delta_x."""
    n_grid = 1001
    u_min, u_max = -12.0, 6.0
    step = (u_max - u_min) / (n_grid - 1)
    xs = [u_min + i * step for i in range(n_grid)]

    # Calibration scale ensuring delta_ir << 1 and operator bound <= eps_IR * (1 + |lam| e^{-2pi t})
    pert_coupling = 0.45
    envelope_factor = 1.25  # smooth upper bound on |e^u * tanh-shift| weighted by phi

    rows: list[dict[str, float]] = []
    zero_defect_err = 0.0
    for dx in dx_values:
        eps_ir = ir_defect(c_sigma, c_r, sigma_sq, curvature_r, dx)
        delta_ir = pert_coupling * eps_ir
        res = _perturbed_l2_commutator_defect(xs, t_boost, lam, delta_ir, uv_cap=0.05)
        eps_bound = envelope_factor * eps_ir
        if dx == 0.0:
            zero_defect_err = res["normalized_defect"]
        rows.append(
            {
                "delta_x": float(dx),
                "eps_ir": eps_ir,
                "eps_bound": eps_bound,
                "delta_ir": delta_ir,
                "unitarity_err": res["unitarity_err"],
                "raw_l2_diff": res["raw_l2_diff"],
                "normalized_defect": res["normalized_defect"],
                "defect_over_dx_sq": (
                    res["normalized_defect"] / (dx ** 2) if dx > 0.0 else 0.0
                ),
            }
        )

    # Also test perturbation amplitude sweep at fixed dx = 0.2 across varying (sigma_sq, R)
    pert_sweep: list[dict[str, float]] = []
    for scale in (0.25, 0.5, 1.0, 2.0):
        eps_ir = ir_defect(c_sigma, c_r, scale * sigma_sq, scale * curvature_r, 0.2)
        res = _perturbed_l2_commutator_defect(xs, t_boost, lam, pert_coupling * eps_ir, uv_cap=0.05)
        pert_sweep.append(
            {
                "scale": scale,
                "eps_ir": eps_ir,
                "normalized_defect": res["normalized_defect"],
                "defect_over_eps_ir": res["normalized_defect"] / eps_ir,
            }
        )

    # Ratio consistency of defect / dx^2 across positive dx
    ratios = [r["defect_over_dx_sq"] for r in rows if r["delta_x"] > 0.0]
    max_ratio_spread = max(ratios) - min(ratios)
    max_unitarity_err = max(r["unitarity_err"] for r in rows)
    all_bounded = all(r["normalized_defect"] <= r["eps_bound"] for r in rows)

    return {
        "zero_defect_err": zero_defect_err,
        "max_unitarity_err": max_unitarity_err,
        "max_dx_sq_ratio_spread": max_ratio_spread,
        "all_bounded_by_approx_hsmi": all_bounded,
        "dx_scaling": rows,
        "perturbation_sweep": pert_sweep,
    }


# ---------------------------------------------------------------------------
# 2. Experiment 2: Weakly Curved CLPW Focusing Phase Diagram & cShift Invariance
# ---------------------------------------------------------------------------


def _clpw_clock_expectation_and_entropy(
    area_val: float,
    g_newton: float,
    s_out_val: float,
    c_shift: float,
    c_grid: Sequence[float],
) -> tuple[float, float]:
    """Evaluate CLPW crossed-product normalization `tau_c(rho_hat)` and `S_gen_II`.

    Models a classical-quantum crossed-product density `f(c) = exp(-c + c_shift - S_out - A/(4G))`
    integrated against the Type II trace measure `exp(c) dc` on a Gaussian clock window,
    giving exact trace `tau_c(rho_hat) = 1` and Type II entropy `S_gen_II = A/(4G) + S_out + c_shift`
    whose null derivatives cancel `c_shift` identically.
    """
    # Normalized Gaussian clock wavepacket g(c)^2
    sigma_c = 1.4
    raw_weights = [math.exp(-0.5 * ((c_val - 0.3) / sigma_c) ** 2) for c_val in c_grid]
    norm_g = float(simpson_integrate(c_grid, [complex(w, 0.0) for w in raw_weights]).real)
    clock_probs = [w / norm_g for w in raw_weights]

    # Type II density rho_hat(c) = p(c) * exp(-c) -> tau_c(rho_hat) = int p(c) dc = 1
    tau_integrand = [complex(p, 0.0) for p in clock_probs]
    tau_c = float(simpson_integrate(c_grid, tau_integrand).real)

    # -int p(c) log(p(c)) dc + A/(4G) + S_out + c_shift
    clock_ent_integrand = [
        complex(-p * math.log(max(p, 1e-300)), 0.0) for p in clock_probs
    ]
    s_clock = float(simpson_integrate(c_grid, clock_ent_integrand).real)
    s_gen_ii = (area_val / (4.0 * g_newton)) + s_out_val + s_clock + c_shift
    return tau_c, s_gen_ii


def verify_weakly_curved_clpw_focusing_phase(
    g_newton: float = 0.25,
    area_0: float = 4.0,
    c_sigma: float = 0.25,
    c_r: float = 0.15,
    c_shifts: Sequence[float] = (0.0, 2.5, -4.75),
) -> dict[str, object]:
    """Experiment 2: weakly curved CLPW focusing phase diagram vs. shear margin."""
    c_grid = [-8.0 + i * (16.0 / 400) for i in range(401)]
    step_h = 2e-2

    # Phase diagram sweep across (sigma^2, R, dx / L_curv)
    scenarios = [
        ("weak_shear_dominated", 0.60, 0.20),
        ("balanced_curvature", 0.40, 0.80),
        ("high_curvature", 0.20, 2.40),
    ]
    ratios_to_l_curv = (0.25, 0.50, 0.85, 1.00, 1.25, 1.80)

    phase_rows: list[dict[str, object]] = []
    max_cshift_d2_drift = 0.0
    max_tau_err = 0.0

    for label, sigma_sq, curv_r in scenarios:
        shear_margin = sigma_sq * area_0 / (4.0 * g_newton)
        l_curv = math.sqrt(shear_margin / (c_sigma * sigma_sq + c_r * abs(curv_r)))

        for frac in ratios_to_l_curv:
            dx = frac * l_curv
            eps_ir = ir_defect(c_sigma, c_r, sigma_sq, curv_r, dx)

            # Worst-case saturated ApproxHSMI branch:
            # S_rel''(lam) = -eps_ir -> S_out''(lam) = +eps_ir (with T_kk = 0 saturation),
            # while Raychaudhuri focusing gives A''(lam) = -(sigma^2 + R_kk) * A_0 (take R_kk = 0).
            def area_fn(lam: float, a0: float = area_0, sig: float = sigma_sq) -> float:
                return a0 * (1.0 - 0.5 * sig * (lam ** 2))

            def s_out_fn(lam: float, eps: float = eps_ir) -> float:
                return 0.4 + 0.1 * lam + 0.5 * eps * (lam ** 2)

            d2_by_cshift: list[float] = []
            for cs in c_shifts:
                def s_gen_fn(lam: float, c_s: float = cs) -> float:
                    tau_c, s_val = _clpw_clock_expectation_and_entropy(
                        area_fn(lam), g_newton, s_out_fn(lam), c_s, c_grid
                    )
                    return s_val

                tau_0, _ = _clpw_clock_expectation_and_entropy(
                    area_fn(0.0), g_newton, s_out_fn(0.0), cs, c_grid
                )
                max_tau_err = max(max_tau_err, abs(tau_0 - 1.0))
                d2_val = discrete_second_diff(s_gen_fn, 0.0, step_h)
                d2_by_cshift.append(d2_val)

            cshift_drift = max(d2_by_cshift) - min(d2_by_cshift)
            max_cshift_d2_drift = max(max_cshift_d2_drift, cshift_drift)

            s_gen_d2 = d2_by_cshift[0]
            analytic_bound = eps_ir - shear_margin
            qfc_survives = s_gen_d2 <= 1e-12

            phase_rows.append(
                {
                    "scenario": label,
                    "sigma_sq": sigma_sq,
                    "curvature_r": curv_r,
                    "l_curv": l_curv,
                    "dx_over_l_curv": frac,
                    "delta_x": dx,
                    "eps_ir": eps_ir,
                    "shear_margin": shear_margin,
                    "analytic_bound": analytic_bound,
                    "s_gen_d2": s_gen_d2,
                    "cshift_drift": cshift_drift,
                    "qfc_survives": qfc_survives,
                }
            )

    below_survive = all(
        bool(r["qfc_survives"]) for r in phase_rows if float(r["dx_over_l_curv"]) < 1.0
    )
    above_break = all(
        (not bool(r["qfc_survives"])) and float(r["eps_ir"]) > float(r["shear_margin"])
        for r in phase_rows
        if float(r["dx_over_l_curv"]) > 1.0
    )

    return {
        "max_tau_c_err": max_tau_err,
        "max_cshift_d2_drift": max_cshift_d2_drift,
        "below_l_curv_all_survive": below_survive,
        "above_l_curv_all_break": above_break,
        "phase_diagram": phase_rows,
    }


# ---------------------------------------------------------------------------
# 3. Experiment 3: Finite-Capacity Discrete Second-Difference UV Remainder
# ---------------------------------------------------------------------------


def _s_rel_planck_modulated(
    lam: float, ell_p: float, uv_amp: float = 0.08
) -> float:
    """Convex null-cut Araki relative entropy plus Planck-scale UV oscillation."""
    s_convex = 0.65 * math.exp(-0.7 * lam) + 0.12 * ((lam - 0.5) ** 2) + 0.05
    s_uv_ripple = uv_amp * (ell_p ** 2) * math.cos(lam / ell_p)
    return s_convex + s_uv_ripple


def verify_finite_capacity_uv_remainder(
    hbar: float = 1.0,
    c_light: float = 1.0,
    eta_s: float = 2500.0,
    c_uv: float = 0.5,
    c_kr: float = 0.4,
    gamma_kr: float = 0.35,
    c_act: float = 0.25,
) -> dict[str, object]:
    """Experiment 3: finite-capacity UV remainder vs. sub-Planck & subcritical KR."""
    g_eff = horizon_newton_constant(hbar, eta_s)
    ell_p = planck_length(hbar, g_eff, c_light)
    planck_sq_identity_err = abs((ell_p ** 2) - 1.0 / (4.0 * eta_s * (c_light ** 3)))

    # Verify ell_P -> 0 scaling as eta_S -> infinity
    capacity_sweep: list[dict[str, float]] = []
    for cap in (25.0, 250.0, 2500.0, 25000.0):
        g_cap = horizon_newton_constant(hbar, cap)
        lp_cap = planck_length(hbar, g_cap, c_light)
        capacity_sweep.append({"eta_s": cap, "g_eff": g_cap, "ell_p": lp_cap})

    # Coarse-grained discrete second difference at lam0 = pi * ell_p (worst negative ripple cosine)
    # Wait: use lam0 = 0.4 anchored to an integer multiple of 2*pi*ell_p for clean worst-case phase
    k_phase = round(0.4 / (2.0 * math.pi * ell_p))
    lam0 = k_phase * 2.0 * math.pi * ell_p
    uv_amp = 0.08  # since 4 * uv_amp = 0.32 <= c_uv = 0.5, Delta_h^2 >= -uvDefect holds strictly

    coarse_rows: list[dict[str, object]] = []
    for mult in (2.0, 4.0, 8.0, 16.0, 32.0):
        dx = mult * ell_p
        d2_val = discrete_second_diff(
            lambda lval: _s_rel_planck_modulated(lval, ell_p, uv_amp=uv_amp),
            lam0,
            dx,
        )
        uv_def = uv_defect(c_uv, c_kr, gamma_kr, ell_p, dx)
        coarse_rows.append(
            {
                "dx_over_ell_p": mult,
                "delta_x": dx,
                "discrete_s_rel_d2": d2_val,
                "neg_uv_defect": -uv_def,
                "uv_defect": uv_def,
                "bound_holds": d2_val >= -uv_def,
            }
        )

    # Countermodel 3A: Sub-Planck breakdown (Delta_x <= ell_P)
    # 1) Localization Schwarzschild wall r_s(E_min) > Delta_x for Delta_x < ell_P
    # 2) Strong Planck oscillation (uv_amp_sub = 2.5) gives negative Delta_h^2 S_rel at dx <= ell_P
    dx_sub = 0.65 * ell_p
    e_min_sub = hbar * c_light / (2.0 * dx_sub)
    r_s_sub = 2.0 * g_eff * e_min_sub / (c_light ** 4)
    d2_sub_planck = discrete_second_diff(
        lambda lval: _s_rel_planck_modulated(lval, ell_p, uv_amp=2.5),
        lam0,
        dx_sub,
    )
    uv_def_sub = uv_defect(c_uv, c_kr, gamma_kr, ell_p, dx_sub)

    # Countermodel 3B: Subcritical KR phase (beta < beta_c = log(2) / (4 * c_act))
    beta_c = math.log(2.0) / (4.0 * c_act)
    beta_super = 1.45 * beta_c
    beta_sub = 0.55 * beta_c
    c_kr_coeff, c_m, c_m0 = 0.15, 0.3, 0.2

    def kr_to_manifold_ratio(beta_val: float, n_sites: int) -> float:
        exponent = (
            (math.log(2.0) / 4.0 - beta_val * c_act) * (n_sites ** 2)
            + c_kr_coeff * (n_sites ** 1.5)
            - c_m * n_sites * math.log(n_sites)
            + beta_val * c_m0 * n_sites
        )
        return math.exp(min(exponent, 500.0))

    kr_phase_rows: list[dict[str, float]] = []
    for n_sites in (16, 24, 32, 48):
        kr_phase_rows.append(
            {
                "n_sites": float(n_sites),
                "ratio_supercritical": kr_to_manifold_ratio(beta_super, n_sites),
                "ratio_subcritical": kr_to_manifold_ratio(beta_sub, n_sites),
            }
        )

    return {
        "eta_s": eta_s,
        "g_eff": g_eff,
        "ell_p": ell_p,
        "planck_sq_identity_err": planck_sq_identity_err,
        "capacity_scaling": capacity_sweep,
        "coarse_uv_all_hold": all(bool(r["bound_holds"]) for r in coarse_rows),
        "coarse_uv_monotone_decay": all(
            float(coarse_rows[i + 1]["uv_defect"]) < float(coarse_rows[i]["uv_defect"])
            for i in range(len(coarse_rows) - 1)
        ),
        "coarse_uv_sweep": coarse_rows,
        "sub_planck_countermodel": {
            "dx_over_ell_p": 0.65,
            "r_s_over_dx": r_s_sub / dx_sub,
            "black_hole_localization_wall": r_s_sub > dx_sub,
            "discrete_s_rel_d2": d2_sub_planck,
            "uv_defect_blowup": uv_def_sub,
        },
        "kr_phase_countermodel": {
            "beta_c": beta_c,
            "beta_super": beta_super,
            "beta_sub": beta_sub,
            "supercritical_final_ratio": kr_phase_rows[-1]["ratio_supercritical"],
            "subcritical_final_ratio": kr_phase_rows[-1]["ratio_subcritical"],
            "subcritical_destroys_window": kr_phase_rows[-1]["ratio_subcritical"] > 1e6,
            "kr_sweep": kr_phase_rows,
        },
    }


# ---------------------------------------------------------------------------
# 4. Experiment 4: Full U-Shaped Two-Sided Defect Curve & Mesoscopic Optimum
# ---------------------------------------------------------------------------


def _golden_section_minimize(
    func: Callable[[float], float], lo: float, hi: float, tol: float = 1e-13
) -> tuple[float, float]:
    """Pure-stdlib golden-section search in log-space for positive unimodal `func`."""
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = math.log(lo), math.log(hi)
    c = b - inv_phi * (b - a)
    d = a + inv_phi * (b - a)
    fc, fd = func(math.exp(c)), func(math.exp(d))
    for _ in range(120):
        if abs(b - a) < tol:
            break
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - inv_phi * (b - a)
            fc = func(math.exp(c))
        else:
            a, c, fc = c, d, fd
            d = a + inv_phi * (b - a)
            fd = func(math.exp(d))
    x_best = math.exp(0.5 * (a + b))
    return x_best, func(x_best)


def verify_two_sided_u_shaped_window(
    c_uv: float = 0.5,
    c_ir: float = 0.2,
    ell_p: float = 0.01,
    l_curv: float = 10.0,
) -> dict[str, object]:
    """Experiment 4: full U-shaped two-sided defect curve & mesoscopic optimum."""
    dx_star, eps_min = optimal_window_scale_and_min(c_uv, c_ir, ell_p, l_curv)

    def defect_fn(dx: float) -> float:
        return total_window_defect(c_uv, c_ir, ell_p, l_curv, dx)

    dx_num, eps_num = _golden_section_minimize(defect_fn, 0.05 * ell_p, 20.0 * l_curv)
    dx_rel_err = abs(dx_num - dx_star) / dx_star
    eps_rel_err = abs(eps_num - eps_min) / eps_min

    # Logarithmic sweep across UV wall -> mesoscopic optimum -> IR wall
    n_pts = 41
    log_lo, log_hi = math.log(0.1 * ell_p), math.log(10.0 * l_curv)
    sweep: list[dict[str, float]] = []
    for idx in range(n_pts):
        dx = math.exp(log_lo + (log_hi - log_lo) * idx / (n_pts - 1))
        val = defect_fn(dx)
        deriv = -2.0 * c_uv * (ell_p ** 2) / (dx ** 3) + 2.0 * c_ir * dx / (l_curv ** 2)
        sweep.append({"delta_x": dx, "total_defect": val, "deriv": deriv})

    # Verify exact window existence iff: exists dx > 0, defect(dx) <= tau <=> eps_min <= tau
    tau_below = 0.5 * eps_min
    tau_above = 4.0 * eps_min
    # Analytical interval [dx_minus, dx_plus] where total_window_defect(dx) <= tau_above:
    # c_ir/L^2 * u^2 - tau * u + c_uv * lp^2 <= 0 for u = dx^2
    a_q = c_ir / (l_curv ** 2)
    b_q = -tau_above
    c_q = c_uv * (ell_p ** 2)
    disc = b_q * b_q - 4.0 * a_q * c_q
    dx_minus = math.sqrt((-b_q - math.sqrt(disc)) / (2.0 * a_q))
    dx_plus = math.sqrt((-b_q + math.sqrt(disc)) / (2.0 * a_q))

    uv_wall_defect = defect_fn(0.1 * ell_p)
    ir_wall_defect = defect_fn(10.0 * l_curv)

    return {
        "dx_star_analytic": dx_star,
        "eps_min_analytic": eps_min,
        "dx_star_numeric": dx_num,
        "eps_min_numeric": eps_num,
        "dx_rel_err": dx_rel_err,
        "eps_rel_err": eps_rel_err,
        "uv_wall_defect": uv_wall_defect,
        "ir_wall_defect": ir_wall_defect,
        "u_shape_strict": uv_wall_defect > 10.0 * eps_min and ir_wall_defect > 10.0 * eps_min,
        "deriv_neg_below_star": all(
            r["deriv"] < 0.0 for r in sweep if r["delta_x"] < 0.99 * dx_star
        ),
        "deriv_pos_above_star": all(
            r["deriv"] > 0.0 for r in sweep if r["delta_x"] > 1.01 * dx_star
        ),
        "tau_below_empty": all(r["total_defect"] > tau_below for r in sweep)
        and eps_num > tau_below,
        "tau_exact_achievable": abs(defect_fn(dx_star) - eps_min) <= 1e-15,
        "tau_above_window": {
            "tau": tau_above,
            "dx_minus": dx_minus,
            "dx_plus": dx_plus,
            "defect_at_dx_minus": defect_fn(dx_minus),
            "defect_at_dx_plus": defect_fn(dx_plus),
            "midpoint_inside": defect_fn(0.5 * (dx_minus + dx_plus)) < tau_above,
        },
        "sweep": sweep,
    }


# ---------------------------------------------------------------------------
# 5. Experiment 5: Finite-Window Defect Log Prefix Counterexample (yan |=|)
# ---------------------------------------------------------------------------


def verify_finite_window_prefix_counterexample(
    c_uv: float = 0.5,
    c_ir: float = 0.2,
    ell_p: float = 0.01,
    l_curv_safe: float = 10.0,
    tau: float = 0.01,
) -> dict[str, object]:
    """Experiment 5: two histories identical on a finite prefix log diverge outside it."""
    dx_star, eps_min = optimal_window_scale_and_min(c_uv, c_ir, ell_p, l_curv_safe)
    require(eps_min < tau, "tau must admit the safe mesoscopic window")

    logged_cuts = (0.10, 0.30, 0.55, 0.80, 1.00)
    logged_scales = (0.5 * dx_star, dx_star, 1.8 * dx_star)
    lam_cut = 1.00

    def curvature_profile_safe(lam: float) -> float:
        return l_curv_safe

    def curvature_profile_blind(lam: float) -> float:
        # Identical on [0, lam_cut], then collapses to sub-mesoscopic curvature post-cut
        if lam <= lam_cut:
            return l_curv_safe
        excess = lam - lam_cut
        return l_curv_safe / (1.0 + 180.0 * (excess ** 2))

    def s_rel_safe(lam: float) -> float:
        return 0.7 * math.exp(-0.6 * lam) + 0.1 * (lam ** 2)

    def s_rel_blind(lam: float) -> float:
        # Identical across [0, lam_cut] + dx horizon, then negative-curvature kink at lam=1.65
        if lam <= lam_cut + 2.0 * dx_star:
            return s_rel_safe(lam)
        excess = lam - (lam_cut + 2.0 * dx_star)
        return s_rel_safe(lam) - 4.5 * (excess ** 2)

    prefix_diffs: list[float] = []
    prefix_all_pass = True
    for lam in logged_cuts:
        for dx in logged_scales:
            def_safe = total_window_defect(c_uv, c_ir, ell_p, curvature_profile_safe(lam), dx)
            def_blind = total_window_defect(c_uv, c_ir, ell_p, curvature_profile_blind(lam), dx)
            d2_safe = discrete_second_diff(s_rel_safe, lam, dx)
            d2_blind = discrete_second_diff(s_rel_blind, lam, dx)
            prefix_diffs.append(abs(def_safe - def_blind) + abs(d2_safe - d2_blind))
            if def_safe > tau or d2_safe < -tau:
                prefix_all_pass = False

    lam_post = 1.75
    def_safe_post = total_window_defect(
        c_uv, c_ir, ell_p, curvature_profile_safe(lam_post), dx_star
    )
    def_blind_post = total_window_defect(
        c_uv, c_ir, ell_p, curvature_profile_blind(lam_post), dx_star
    )
    d2_safe_post = discrete_second_diff(s_rel_safe, lam_post, dx_star)
    d2_blind_post = discrete_second_diff(s_rel_blind, lam_post, dx_star)

    return {
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "certified_by_prefix": False,
        "tau": tau,
        "dx_star": dx_star,
        "eps_min_safe": eps_min,
        "max_prefix_log_diff": max(prefix_diffs),
        "prefix_all_within_tau": prefix_all_pass,
        "lam_post": lam_post,
        "safe_post_defect": def_safe_post,
        "blind_post_defect": def_blind_post,
        "safe_post_d2": d2_safe_post,
        "blind_post_d2": d2_blind_post,
        "blind_breaches_window_and_qnec": (
            def_blind_post > tau and d2_blind_post < -tau
        ),
    }


def run_all_trials() -> dict[str, object]:
    """Execute all 5 CFP14 numerical boundary experiments."""
    return {
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "overall_certification": OVERALL_CERTIFICATION,
        "sheared_l2_approx_hsmi": verify_sheared_l2_approx_hsmi(),
        "weakly_curved_clpw_focusing_phase": verify_weakly_curved_clpw_focusing_phase(),
        "finite_capacity_uv_remainder": verify_finite_capacity_uv_remainder(),
        "two_sided_u_shaped_window": verify_two_sided_u_shaped_window(),
        "finite_window_prefix_counterexample": verify_finite_window_prefix_counterexample(),
    }


def main() -> int:
    summary = run_all_trials()
    compact = {
        "overall_certification": summary["overall_certification"],
        "exp1_zero_defect_err": summary["sheared_l2_approx_hsmi"]["zero_defect_err"],
        "exp1_all_bounded": summary["sheared_l2_approx_hsmi"]["all_bounded_by_approx_hsmi"],
        "exp2_below_survive": summary["weakly_curved_clpw_focusing_phase"][
            "below_l_curv_all_survive"
        ],
        "exp2_above_break": summary["weakly_curved_clpw_focusing_phase"][
            "above_l_curv_all_break"
        ],
        "exp2_cshift_drift": summary["weakly_curved_clpw_focusing_phase"][
            "max_cshift_d2_drift"
        ],
        "exp3_coarse_uv_hold": summary["finite_capacity_uv_remainder"]["coarse_uv_all_hold"],
        "exp3_sub_planck_wall": summary["finite_capacity_uv_remainder"][
            "sub_planck_countermodel"
        ]["black_hole_localization_wall"],
        "exp3_subcritical_kr": summary["finite_capacity_uv_remainder"][
            "kr_phase_countermodel"
        ]["subcritical_destroys_window"],
        "exp4_dx_rel_err": summary["two_sided_u_shaped_window"]["dx_rel_err"],
        "exp4_eps_rel_err": summary["two_sided_u_shaped_window"]["eps_rel_err"],
        "exp4_u_shape_strict": summary["two_sided_u_shaped_window"]["u_shape_strict"],
        "exp5_max_prefix_diff": summary["finite_window_prefix_counterexample"][
            "max_prefix_log_diff"
        ],
        "exp5_certified_by_prefix": summary["finite_window_prefix_counterexample"][
            "certified_by_prefix"
        ],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
