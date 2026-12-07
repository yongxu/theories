#!/usr/bin/env python3
"""CFP11 Track 3 Lab 2: Synthetic TCD(K, N), Alexandrov Curvature, & 4D Gravity Selection.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert`, zero external
dependencies) numerical boundary-trial laboratory paired with CFP11b:
1. Numerical TCD(K, N) ODE integration via RK4:
   - Exact equivalence `H''(s) >= K * tau^2 + (H'(s))^2 / N` <-> concavity
     `u''(s) <= -(K / N) * tau^2 * u(s)` for `u(s) = exp(-H(s) / N)`.
   - Timelike Bonnet-Myers diameter bound: `u(s) > 0` on `(0, 1)` forces
     `tau <= pi * sqrt(N / K)` (super-critical `tau > pi * sqrt(N / K)` triggers
     a conjugate zero-crossing inside `(0, 1)`).
2. Bishop-Gromov area and volume ratio monotonicity under `TCD(K, N)` vs. a
   curvature-deficit countermodel breaking monotonicity.
3. Alexandrov diamond volume scalar-curvature extraction on 2D de Sitter `dS_2`
   (`R = 2 * H_0^2`, exact `Vol(tau) = (4/H_0^2) * ln cosh(H_0 * tau / 2)`
   plus numerical 2D quadrature) vs. flat Minkowski `M^2` (`R = 0`).
4. Sharp manifold-regularity countermodels:
   - Conical deficit (`alpha = 2*pi*(1 - delta)`): `Vol_cone / Vol_flat = 1 - delta`,
     diverging Alexandrov curvature estimator `R_hat(tau) = 48*delta / tau^2 -> +inf`.
   - Sub-ballistic fractal / fBm roughness (`H < 1`): `h^(2H) / h^2 = h^(2H-2) -> +inf`,
     breaking smooth tangent-cone differentiability.
5. Exact `D = 3 + 1 = 4` spacetime uniqueness:
   - Weyl tensor independent components `W(D) = D*(D+1)*(D+2)*(D-3)/12` for
     `D = 3..8` (`W(3) = 0`, `W(4) = 10 > 0`).
   - Effective potential `V_eff(d, L, k, r) = L^2/(2*r^2) - k/r^(d-2)` second
     derivative `V_eff''(r0) = ((4 - d)*(d - 2)*k) / r0^d` and Velocity-Verlet
     symplectic orbit integration across `d in {3, 4, 5}` (`d=3` stable bound
     orbit vs. `d=4` marginal instability & `d=5` plunge/escape collapse).

Explicit limitation (Rule 2 / 验 ⊭): finite ODE steps, quadratures, and Verlet
trajectories cannot certify continuum Cheeger-Colding regularity or physical 4D
quantum gravity.
"""
from __future__ import annotations

import json
import math
import sys
from typing import Callable, Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
EPISTEMIC_BOUNDARY_NOTE = (
    "Finite RK4 TCD integrations, bounded Alexandrov quadratures, and finite-step "
    "Verlet orbits cannot certify continuum Lorentzian Cheeger-Colding regularity "
    "or physical 4D quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. TCD(K, N) Entropic ODE, u(s) = exp(-H(s)/N) Concavity, & Bonnet-Myers
# ---------------------------------------------------------------------------


def integrate_tcd_entropy_ode(
    k_curv: float,
    n_dim: float,
    tau: float,
    h0: float = 0.0,
    hp0: float = 0.5,
    excess: float = 0.0,
    steps: int = 400,
) -> dict[str, object]:
    """Integrate H''(s) = (K + excess)*tau^2 + (H'(s))^2 / N on s in [0, 1]."""
    require(n_dim > 0.0 and tau > 0.0 and steps >= 20, "invalid TCD ODE parameters")
    dt = 1.0 / steps
    s_vals: list[float] = [0.0]
    h_vals: list[float] = [h0]
    hp_vals: list[float] = [hp0]
    u_vals: list[float] = [math.exp(-h0 / n_dim)]

    def rhs(hp: float) -> float:
        return (k_curv + excess) * (tau ** 2) + (hp ** 2) / n_dim

    h, hp = h0, hp0
    for idx in range(steps):
        k1_h, k1_hp = hp, rhs(hp)
        k2_h, k2_hp = hp + 0.5 * dt * k1_hp, rhs(hp + 0.5 * dt * k1_hp)
        k3_h, k3_hp = hp + 0.5 * dt * k2_hp, rhs(hp + 0.5 * dt * k2_hp)
        k4_h, k4_hp = hp + dt * k3_hp, rhs(hp + dt * k3_hp)
        h += (dt / 6.0) * (k1_h + 2.0 * k2_h + 2.0 * k3_h + k4_h)
        hp += (dt / 6.0) * (k1_hp + 2.0 * k2_hp + 2.0 * k3_hp + k4_hp)
        s_vals.append((idx + 1) * dt)
        h_vals.append(h)
        hp_vals.append(hp)
        u_vals.append(math.exp(-h / n_dim))

    max_identity_err = 0.0
    max_concavity_residual = -math.inf
    for idx in range(1, steps):
        u_dd = (u_vals[idx + 1] - 2.0 * u_vals[idx] + u_vals[idx - 1]) / (dt * dt)
        target_bound = -(k_curv / n_dim) * (tau ** 2) * u_vals[idx]
        exact_rhs = -((k_curv + excess) / n_dim) * (tau ** 2) * u_vals[idx]
        err = abs(u_dd - exact_rhs)
        if err > max_identity_err:
            max_identity_err = err
        res = u_dd - target_bound
        if res > max_concavity_residual:
            max_concavity_residual = res

    return {
        "k_curv": k_curv,
        "n_dim": n_dim,
        "tau": tau,
        "excess": excess,
        "u_min": min(u_vals),
        "u_final": u_vals[-1],
        "max_identity_err": max_identity_err,
        "max_concavity_residual": max_concavity_residual,
        "concavity_holds": max_concavity_residual <= 1e-5,
    }


def integrate_sturm_u_ode(
    k_curv: float,
    n_dim: float,
    tau: float,
    u0: float = 0.0,
    up0: float = 1.0,
    steps: int = 800,
) -> dict[str, object]:
    """Integrate u''(s) = -(K / N) * tau^2 * u(s) on [0, 1] to test Bonnet-Myers."""
    require(k_curv > 0.0 and n_dim > 0.0 and tau > 0.0 and steps >= 20, "invalid Sturm params")
    omega2 = (k_curv / n_dim) * (tau ** 2)
    dt = 1.0 / steps
    u, up = u0, up0
    min_interior_u = math.inf
    first_zero_s: float | None = None

    for idx in range(steps):
        k1_u, k1_up = up, -omega2 * u
        k2_u, k2_up = up + 0.5 * dt * k1_up, -omega2 * (u + 0.5 * dt * k1_u)
        k3_u, k3_up = up + 0.5 * dt * k2_up, -omega2 * (u + 0.5 * dt * k2_u)
        k4_u, k4_up = up + dt * k3_up, -omega2 * (u + dt * k3_u)
        u_next = u + (dt / 6.0) * (k1_u + 2.0 * k2_u + 2.0 * k3_u + k4_u)
        up_next = up + (dt / 6.0) * (k1_up + 2.0 * k2_up + 2.0 * k3_up + k4_up)
        s_next = (idx + 1) * dt
        if idx < steps - 1 and u_next < min_interior_u:
            min_interior_u = u_next
        if first_zero_s is None and idx > 0 and u > 0.0 and u_next <= 0.0:
            frac = u / (u - u_next)
            first_zero_s = (idx + frac) * dt
        u, up = u_next, up_next

    tau_bm = math.pi * math.sqrt(n_dim / k_curv)
    return {
        "tau": tau,
        "tau_bonnet_myers_bound": tau_bm,
        "min_interior_u": min_interior_u,
        "first_interior_zero_s": first_zero_s,
        "positive_on_open_interval": min_interior_u > 0.0,
    }


# ---------------------------------------------------------------------------
# 2. Bishop-Gromov Volume Ratio Monotonicity vs. Deficit Countermodel
# ---------------------------------------------------------------------------


def bishop_gromov_volume_ratios(
    k_curv: float = 1.0,
    n_dim: float = 4.0,
    delta_curv: float = 0.5,
    r_max: float = 2.4,
    steps: int = 480,
) -> dict[str, object]:
    """Compare radial volume ratio V(r) / V_{K,N}(r) for K+delta >= K vs K+delta < K."""
    require(k_curv > 0.0 and n_dim >= 2.0 and steps >= 40, "invalid Bishop-Gromov params")
    omega_model = math.sqrt(k_curv / n_dim)
    require(omega_model * r_max < math.pi - 0.1, "r_max must lie below conjugate pi/omega")

    omega_test = math.sqrt(max(k_curv + delta_curv, 1e-6) / n_dim)
    require(omega_test * r_max < math.pi - 0.05, "test r_max hits conjugate point")

    dr = r_max / steps
    v_test = 0.0
    v_model = 0.0
    area_ratios: list[float] = []
    vol_ratios: list[float] = []

    def area_test(r: float) -> float:
        return (math.sin(omega_test * r) / omega_test) ** (n_dim - 1.0)

    def area_model(r: float) -> float:
        return (math.sin(omega_model * r) / omega_model) ** (n_dim - 1.0)

    for idx in range(steps):
        r0 = idx * dr
        r1 = (idx + 1) * dr
        rm = 0.5 * (r0 + r1)
        # Simpson quadrature per subinterval
        v_test += (dr / 6.0) * (area_test(r0) + 4.0 * area_test(rm) + area_test(r1))
        v_model += (dr / 6.0) * (area_model(r0) + 4.0 * area_model(rm) + area_model(r1))
        if idx >= 5:
            area_ratios.append(area_test(r1) / area_model(r1))
            vol_ratios.append(v_test / v_model)

    area_diffs = [area_ratios[i + 1] - area_ratios[i] for i in range(len(area_ratios) - 1)]
    vol_diffs = [vol_ratios[i + 1] - vol_ratios[i] for i in range(len(vol_ratios) - 1)]
    return {
        "k_curv": k_curv,
        "delta_curv": delta_curv,
        "n_dim": n_dim,
        "initial_vol_ratio": vol_ratios[0],
        "final_vol_ratio": vol_ratios[-1],
        "max_area_ratio_step_increase": max(area_diffs),
        "max_vol_ratio_step_increase": max(vol_diffs),
        "monotone_nonincreasing": max(vol_diffs) <= 1e-12 and max(area_diffs) <= 1e-12,
    }


# ---------------------------------------------------------------------------
# 3. Alexandrov Diamond Volume Curvature Extraction (dS_2 vs. M^2)
# ---------------------------------------------------------------------------


def ds2_diamond_volume_exact(tau: float, h_hubble: float) -> float:
    """Exact 2D de Sitter diamond volume (4/H^2) * ln(cosh(H*tau/2))."""
    require(tau > 0.0 and h_hubble > 0.0, "tau and h_hubble must be positive")
    x = 0.5 * h_hubble * tau
    return (4.0 / (h_hubble ** 2)) * math.log(math.cosh(x))


def ds2_diamond_volume_quadrature(tau: float, h_hubble: float, n_grid: int = 400) -> float:
    """Direct 2D midpoint quadrature of ds^2 = sec^2(H*eta)*(-deta^2 + dchi^2)."""
    require(tau > 0.0 and h_hubble > 0.0 and n_grid >= 20, "invalid quadrature params")
    eta0 = math.asin(math.tanh(0.5 * h_hubble * tau)) / h_hubble
    d_eta = eta0 / n_grid
    integral = 0.0
    for idx in range(n_grid):
        eta = (idx + 0.5) * d_eta
        c = math.cos(h_hubble * eta)
        integral += 4.0 * ((eta0 - eta) / (c * c)) * d_eta
    return integral


def extract_2d_alexandrov_scalar_curvature(volume: float, tau: float) -> float:
    """Extract scalar curvature R_hat(tau) = (48 / tau^2) * (1 - Vol / (tau^2 / 2))."""
    require(tau > 0.0, "tau must be positive")
    flat_vol = 0.5 * (tau ** 2)
    return (48.0 / (tau ** 2)) * (1.0 - volume / flat_vol)


def alexandrov_ds2_vs_m2_sweep(
    h_hubble: float = 0.8,
    taus: Sequence[float] = (0.5, 0.25, 0.1, 0.04, 0.015),
) -> dict[str, object]:
    """Compare 2D Alexandrov curvature extraction on dS_2 (R = 2*H^2) vs flat M^2."""
    r_exact = 2.0 * (h_hubble ** 2)
    rows: list[dict[str, float]] = []
    for tau in taus:
        vol_ds2_exact = ds2_diamond_volume_exact(tau, h_hubble)
        vol_ds2_quad = ds2_diamond_volume_quadrature(tau, h_hubble, n_grid=500)
        vol_m2 = 0.5 * (tau ** 2)
        r_hat_ds2 = extract_2d_alexandrov_scalar_curvature(vol_ds2_quad, tau)
        r_hat_m2 = extract_2d_alexandrov_scalar_curvature(vol_m2, tau)
        rows.append(
            {
                "tau": tau,
                "vol_ds2_exact": vol_ds2_exact,
                "vol_ds2_quad": vol_ds2_quad,
                "quad_rel_err": abs(vol_ds2_quad - vol_ds2_exact) / vol_ds2_exact,
                "r_hat_ds2": r_hat_ds2,
                "r_hat_err": abs(r_hat_ds2 - r_exact),
                "r_hat_m2": r_hat_m2,
            }
        )
    return {"h_hubble": h_hubble, "r_exact": r_exact, "rows": rows}


# ---------------------------------------------------------------------------
# 4. Conical Deficit & H < 1 Fractal Countermodels
# ---------------------------------------------------------------------------


def conical_deficit_countermodel(
    deficit_delta: float = 0.15,
    taus: Sequence[float] = (0.4, 0.2, 0.1, 0.05, 0.02),
) -> list[dict[str, float]]:
    """Conical apex with total angle 2*pi*(1 - delta) breaks tangent-flatness."""
    require(0.0 < deficit_delta < 1.0, "deficit_delta must lie in (0, 1)")
    rows: list[dict[str, float]] = []
    for tau in taus:
        flat_vol = 0.5 * (tau ** 2)
        cone_vol = (1.0 - deficit_delta) * flat_vol
        r_hat = extract_2d_alexandrov_scalar_curvature(cone_vol, tau)
        rows.append(
            {
                "tau": tau,
                "vol_ratio": cone_vol / flat_vol,
                "r_hat_divergent": r_hat,
            }
        )
    return rows


def fractal_fbm_roughness_countermodel(
    hurst_values: Sequence[float] = (0.3, 0.5, 0.75, 1.0),
    scales: Sequence[float] = (0.5, 0.1, 0.02, 0.004),
) -> dict[float, list[dict[str, float]]]:
    """Evaluate h^(2H) / h^2 = h^(2H - 2) showing blowup for all H < 1 vs H = 1."""
    out: dict[float, list[dict[str, float]]] = {}
    for hurst in hurst_values:
        require(0.0 < hurst <= 1.0, "Hurst index must lie in (0, 1]")
        pts = []
        for h in scales:
            ratio = (h ** (2.0 * hurst)) / (h ** 2)
            pts.append({"h": h, "roughness_ratio": ratio})
        out[hurst] = pts
    return out


# ---------------------------------------------------------------------------
# 5. Weyl Tensor Count W(D) & d in {3, 4, 5} Effective-Potential Verlet Orbits
# ---------------------------------------------------------------------------


def weyl_components(dim_d: int) -> int:
    """Exact independent Weyl tensor components D*(D+1)*(D+2)*(D-3)/12 for D >= 3."""
    require(dim_d >= 3, "Weyl component formula defined for D >= 3")
    num = dim_d * (dim_d + 1) * (dim_d + 2) * (dim_d - 3)
    require(num % 12 == 0, "12 must divide Weyl numerator")
    return num // 12


def weyl_dimension_table(d_range: Sequence[int] = (3, 4, 5, 6, 7, 8)) -> dict[int, int]:
    """Evaluate W(D) across D = 3..8."""
    return {d: weyl_components(d) for d in d_range}


def effective_potential(spatial_d: int, ang_mom: float, k_grav: float, r: float) -> float:
    """V_eff(r) = L^2 / (2 * r^2) - k / r^(d - 2) for d >= 3."""
    require(spatial_d >= 3 and r > 0.0, "invalid effective potential inputs")
    return (ang_mom ** 2) / (2.0 * (r ** 2)) - k_grav / (r ** (spatial_d - 2))


def effective_potential_first_deriv(spatial_d: int, ang_mom: float, k_grav: float, r: float) -> float:
    """V_eff'(r) = -L^2 / r^3 + (d - 2) * k / r^(d - 1)."""
    require(spatial_d >= 3 and r > 0.0, "invalid radius or spatial dim")
    return -(ang_mom ** 2) / (r ** 3) + (spatial_d - 2) * k_grav / (r ** (spatial_d - 1))


def effective_potential_second_deriv(spatial_d: int, ang_mom: float, k_grav: float, r: float) -> float:
    """V_eff''(r) = 3 * L^2 / r^4 - (d - 1) * (d - 2) * k / r^d."""
    require(spatial_d >= 3 and r > 0.0, "invalid radius or spatial dim")
    return (
        3.0 * (ang_mom ** 2) / (r ** 4)
        - (spatial_d - 1) * (spatial_d - 2) * k_grav / (r ** spatial_d)
    )


def effective_potential_second_deriv_at_orbit(spatial_d: int, k_grav: float, r0: float) -> float:
    """At V_eff'(r0) = 0, V_eff''(r0) = ((4 - d) * (d - 2) * k) / r0^d."""
    require(spatial_d >= 3 and k_grav > 0.0 and r0 > 0.0, "invalid circular orbit params")
    return ((4 - spatial_d) * (spatial_d - 2) * k_grav) / (r0 ** spatial_d)


def simulate_verlet_orbit(
    spatial_d: int,
    k_grav: float = 1.0,
    r0: float = 1.0,
    dr_init: float = -0.02,
    v_scale: float = 1.0,
    dt: float = 0.005,
    n_steps: int = 4000,
    r_collapse: float = 0.2,
    r_escape: float = 4.0,
) -> dict[str, object]:
    """2D planar Velocity-Verlet orbit under central force F = -(d-2)*k * r / |r|^d."""
    require(spatial_d >= 3 and k_grav > 0.0 and r0 > 0.0 and v_scale > 0.0, "invalid Verlet orbit params")
    # Circular angular momentum at r0: L^2 = (d - 2) * k * r0^(4 - d)
    l_sq = (spatial_d - 2) * k_grav * (r0 ** (4 - spatial_d))
    ang_mom = math.sqrt(l_sq)

    r_init = r0 + dr_init
    x, y = r_init, 0.0
    vx, vy = 0.0, v_scale * (ang_mom / r_init)

    def accel(px: float, py: float) -> tuple[float, float, float]:
        r2 = px * px + py * py
        r = math.sqrt(r2)
        if r <= 1e-9:
            return 0.0, 0.0, r
        factor = -(spatial_d - 2) * k_grav / (r ** spatial_d)
        return factor * px, factor * py, r

    def energy(px: float, py: float, pvx: float, pvy: float) -> float:
        r = math.sqrt(px * px + py * py)
        return 0.5 * (pvx * pvx + pvy * pvy) - k_grav / (r ** (spatial_d - 2))

    e0 = energy(x, y, vx, vy)
    ax, ay, r_cur = accel(x, y)
    r_min, r_max = r_cur, r_cur
    max_energy_drift = 0.0
    outcome = "bounded"

    for _ in range(n_steps):
        x_next = x + vx * dt + 0.5 * ax * dt * dt
        y_next = y + vy * dt + 0.5 * ay * dt * dt
        ax_next, ay_next, r_next = accel(x_next, y_next)
        vx_next = vx + 0.5 * (ax + ax_next) * dt
        vy_next = vy + 0.5 * (ay + ay_next) * dt
        x, y, vx, vy, ax, ay = x_next, y_next, vx_next, vy_next, ax_next, ay_next

        if r_next < r_min:
            r_min = r_next
        if r_next > r_max:
            r_max = r_next
        if r_next <= r_collapse:
            outcome = "collapsed"
            break
        if r_next >= r_escape:
            outcome = "escaped"
            break
        drift = abs(energy(x, y, vx, vy) - e0)
        if drift > max_energy_drift:
            max_energy_drift = drift

    return {
        "spatial_d": spatial_d,
        "spacetime_D": spatial_d + 1,
        "weyl_W_D": weyl_components(spatial_d + 1),
        "v_eff_second_deriv_at_r0": effective_potential_second_deriv_at_orbit(spatial_d, k_grav, r0),
        "r_min": r_min,
        "r_max": r_max,
        "max_energy_drift": max_energy_drift,
        "outcome": outcome,
    }


def run_all_trials() -> dict[str, object]:
    """Run all Track 3 Lab 2 benchmarks and return structured JSON-ready summary."""
    tcd_zero = integrate_tcd_entropy_ode(k_curv=0.0, n_dim=4.0, tau=1.5, excess=0.2)
    tcd_pos = integrate_tcd_entropy_ode(k_curv=1.0, n_dim=4.0, tau=2.0, excess=0.0)
    bm_sub = integrate_sturm_u_ode(k_curv=1.0, n_dim=4.0, tau=5.5)  # < 2*pi ~= 6.283
    bm_super = integrate_sturm_u_ode(k_curv=1.0, n_dim=4.0, tau=7.0)  # > 2*pi

    bg_ok = bishop_gromov_volume_ratios(k_curv=1.0, n_dim=4.0, delta_curv=0.6)
    bg_bad = bishop_gromov_volume_ratios(k_curv=1.0, n_dim=4.0, delta_curv=-0.6)

    alex = alexandrov_ds2_vs_m2_sweep()
    cone = conical_deficit_countermodel()
    fractal = fractal_fbm_roughness_countermodel()
    weyl = weyl_dimension_table()

    orbits = {
        "d3_perturbed": simulate_verlet_orbit(3, dr_init=-0.03, v_scale=0.98),
        "d4_inward_v": simulate_verlet_orbit(4, dr_init=-0.03, v_scale=0.98),
        "d4_outward_v": simulate_verlet_orbit(4, dr_init=0.03, v_scale=1.02),
        "d5_inward": simulate_verlet_orbit(5, dr_init=-0.03),
        "d5_outward": simulate_verlet_orbit(5, dr_init=0.03),
    }

    return {
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "epistemic_note": EPISTEMIC_BOUNDARY_NOTE,
        "tcd_zero": tcd_zero,
        "tcd_pos": tcd_pos,
        "bonnet_myers_subcritical": bm_sub,
        "bonnet_myers_supercritical": bm_super,
        "bishop_gromov_satisfied": bg_ok,
        "bishop_gromov_violated": bg_bad,
        "alexandrov_ds2_vs_m2": alex,
        "conical_countermodel": cone,
        "fractal_countermodel_keys": sorted(fractal.keys()),
        "weyl_table": weyl,
        "verlet_orbits": orbits,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2, sort_keys=True))
