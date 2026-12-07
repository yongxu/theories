#!/usr/bin/env python3
"""Observational & Experimental Bounds Confronting the Mesoscopic Window (`PGA1`).

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Maps real published SI physical constants and experimental bounds (all empirical inputs
explicitly subject to Model-World Boundary `验 ⊭`) onto the two-sided window
`ell_P << Delta_x << L_curv`:
  1. Fermi-LAT GRB 090510 UV dispersion bound (linear vs. quadratic Planck suppression),
  2. Eot-Wash short-range Yukawa exclusion (Lee et al. 2020, lambda < 38.6 um at |alpha|=1),
  3. Astrophysical IR curvature ratio Delta_x / L_curv from Earth/Solar System to GW150914,
  4. Tabletop BMV gravity-induced entanglement phase sensitivity (hbar * G > 0 witness).
"""
from __future__ import annotations

import json
import math
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

# CODATA 2018 / 2022 SI constants
C_LIGHT = 2.99792458e8          # m / s
HBAR = 1.054571817e-34          # J * s
G_NEWTON = 6.67430e-11          # m^3 / (kg * s^2)
GEV_TO_JOULE = 1.602176634e-10  # J / GeV
M_SUN = 1.98847e30              # kg
M_EARTH = 5.9722e24             # kg
R_EARTH = 6.371e6               # m
R_SUN = 6.9634e8                # m
AU_M = 1.495978707e11           # m
MPC_M = 3.085677581491367e22    # m


def planck_scales() -> dict[str, float]:
    ell_p = math.sqrt(HBAR * G_NEWTON / (C_LIGHT ** 3))
    e_p_joule = math.sqrt(HBAR * (C_LIGHT ** 5) / G_NEWTON)
    e_p_gev = e_p_joule / GEV_TO_JOULE
    eta_s_per_m2 = (C_LIGHT ** 3) / (4.0 * HBAR * G_NEWTON)
    return {
        "ell_P_m": ell_p,
        "E_P_GeV": e_p_gev,
        "eta_S_nats_per_m2": eta_s_per_m2,
        "identity_4hbarG_eta_c3": 4.0 * HBAR * G_NEWTON * eta_s_per_m2 / (C_LIGHT ** 3),
    }


def _simpson_integral(fn, a: float, b: float, steps: int = 1000) -> float:
    h = (b - a) / steps
    total = fn(a) + fn(b)
    for k in range(1, steps):
        w = 4.0 if (k % 2 == 1) else 2.0
        total += w * fn(a + k * h)
    return total * (h / 3.0)


def fermi_grb090510_bounds() -> dict[str, Any]:
    """Fermi-LAT GRB 090510 (Abdo et al. 2009): z = 0.903, E = 31 GeV, dt_obs < 0.859 s."""
    z = 0.903
    e_gev = 31.0
    dt_obs_limit = 0.859
    h0_km_s_mpc = 67.4
    h0_inv_s = (h0_km_s_mpc * 1000.0) / MPC_M
    omega_m = 0.315
    omega_lam = 0.685
    e_p_gev = planck_scales()["E_P_GeV"]

    def hubble_e(zp: float) -> float:
        return math.sqrt(omega_m * ((1.0 + zp) ** 3) + omega_lam)

    i1 = _simpson_integral(lambda zp: (1.0 + zp) / hubble_e(zp), 0.0, z)
    i2 = _simpson_integral(lambda zp: ((1.0 + zp) ** 2) / hubble_e(zp), 0.0, z)

    dt_linear_c1 = (1.0 / h0_inv_s) * (e_gev / e_p_gev) * i1
    dt_quad_c2 = (1.5 / h0_inv_s) * ((e_gev / e_p_gev) ** 2) * i2
    e_qg1_lower_gev = e_gev * i1 / (h0_inv_s * dt_obs_limit)
    e_qg2_lower_gev = e_gev * math.sqrt(1.5 * i2 / (h0_inv_s * dt_obs_limit))

    return {
        "z": z,
        "photon_E_GeV": e_gev,
        "dt_obs_limit_s": dt_obs_limit,
        "dt_linear_c1_s": dt_linear_c1,
        "dt_quadratic_c2_s": dt_quad_c2,
        "linear_c1_excluded": dt_linear_c1 > dt_obs_limit,
        "quadratic_c2_survives": dt_quad_c2 < dt_obs_limit,
        "E_QG1_lower_bound_GeV": e_qg1_lower_gev,
        "E_QG1_ratio_to_E_P": e_qg1_lower_gev / e_p_gev,
        "E_QG2_lower_bound_GeV": e_qg2_lower_gev,
        "E_QG2_ratio_to_E_P": e_qg2_lower_gev / e_p_gev,
    }


def eot_wash_yukawa_window() -> dict[str, Any]:
    """Lee et al. (PRL 124, 101101, 2020): |alpha|=1 excluded down to lambda = 38.6 um."""
    lambda_crit_m = 38.6e-6
    probes = [1e-3, 1e-4, 38.6e-6, 1e-5, 1e-6]
    rows = []
    for lam in probes:
        # Force enhancement factor at r = 100 um for |alpha|=1: (1 + r/lam) * exp(-r/lam)
        r_ref = 100e-6
        rel_dev = (1.0 + r_ref / lam) * math.exp(-r_ref / lam)
        rows.append(
            {
                "lambda_m": lam,
                "excluded_at_unit_alpha": lam >= lambda_crit_m,
                "force_deviation_at_100um": rel_dev,
            }
        )
    return {
        "lambda_95cl_unit_alpha_m": lambda_crit_m,
        "probes": rows,
        "sub_38_6um_open_per_firewall1": True,
    }


def ir_curvature_window_regimes() -> dict[str, Any]:
    """Compute L_curv = sqrt(c^2 * r^3 / (G * M)) and Delta_x / L_curv across real regimes."""
    regimes_in = [
        ("Earth_surface_1m", M_EARTH, R_EARTH, 1.0),
        ("Solar_System_1AU_Rsun", M_SUN, AU_M, R_SUN),
        ("Hulse_Taylor_periastron_1000km", 2.8 * M_SUN, 7.5e8, 1.0e6),
        ("GW150914_merger_horizon", 65.0 * M_SUN, 2.0 * G_NEWTON * (65.0 * M_SUN) / (C_LIGHT ** 2), 2.0 * G_NEWTON * (65.0 * M_SUN) / (C_LIGHT ** 2)),
    ]
    rows = []
    ell_p = planck_scales()["ell_P_m"]
    for name, mass, r_m, delta_x in regimes_in:
        l_curv = math.sqrt((C_LIGHT ** 2) * (r_m ** 3) / (G_NEWTON * mass))
        ratio_ir = delta_x / l_curv
        ratio_uv = ell_p / delta_x
        rows.append(
            {
                "regime": name,
                "L_curv_m": l_curv,
                "delta_x_m": delta_x,
                "ell_P_over_delta_x": ratio_uv,
                "delta_x_over_L_curv": ratio_ir,
                "eps_IR_quadratic_proxy": ratio_ir ** 2,
                "inside_mesoscopic_window": (ratio_uv < 1e-3) and (ratio_ir < 0.1),
            }
        )
    return {"regimes": rows}


def bmv_entanglement_witness() -> dict[str, Any]:
    """Bose-Marletto-Vedral tabletop witness: m = 1e-14 kg, d = 200 um, tau = 2.0 s."""
    m = 1.0e-14
    d = 200.0e-6
    tau = 2.0
    delta_phi = (G_NEWTON * (m ** 2) * tau) / (HBAR * d)
    # Concurrence proxy for symmetric Bell-phase branch: |sin(delta_phi / 2)|
    entanglement_witness = abs(math.sin(0.5 * delta_phi))
    return {
        "mass_kg": m,
        "separation_m": d,
        "interaction_time_s": tau,
        "gravitational_phase_rad": delta_phi,
        "bell_entanglement_sin_half_phi": entanglement_witness,
        "tests_hbarG_nonzero_pillar3": delta_phi > 0.05,
    }


def run_observables_experiments() -> dict[str, Any]:
    planck = planck_scales()
    fermi = fermi_grb090510_bounds()
    eot = eot_wash_yukawa_window()
    ir_reg = ir_curvature_window_regimes()
    bmv = bmv_entanglement_witness()

    ratio_solar = ir_reg["regimes"][1]["delta_x_over_L_curv"]
    ratio_gw = ir_reg["regimes"][3]["delta_x_over_L_curv"]

    p_obs_1 = bool(fermi["dt_linear_c1_s"] > fermi["dt_obs_limit_s"] and fermi["dt_quadratic_c2_s"] < 1e-10)
    p_obs_2 = bool(ratio_solar < 1e-8 and ratio_gw >= 0.1 and bmv["gravitational_phase_rad"] > 0.05)

    return {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "planck_scales": planck,
        "fermi_grb090510": fermi,
        "eot_wash_yukawa": eot,
        "ir_curvature_regimes": ir_reg,
        "bmv_tabletop_witness": bmv,
        "verdicts": {
            "P_OBS_1": "SUPPORTED" if p_obs_1 else "DEFEATED",
            "P_OBS_2": "SUPPORTED" if p_obs_2 else "DEFEATED",
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_observables_experiments(), indent=2))
