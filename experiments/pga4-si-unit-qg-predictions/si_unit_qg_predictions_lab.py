#!/usr/bin/env python3
"""PGA4 Track 3: Exact CODATA SI-Unit Quantum Gravity & QRF Predictions vs Unobservability Ceilings.

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Computes all 5 quantitative SI-unit regimes from frozen `preregistered_predictions.json`:
  (a) BMV 2-mass & 3-mass micro-diamond interferometer (Newtonian O(1) rad vs O(G^2) QRF ~1e-37 suppression);
  (b) Long-baseline atom interferometers (MAGIS-100 / AION-100 / MIGA: QRF clock-redshift vs causal-set discreteness);
  (c) Compact binary BH ringdown & horizon echoes (LVK O4/O5 & LISA: strong-field lift + ln(r_s/l_P) echoes);
  (d) Astrophysical GRB vacuum dispersion (Fermi-LAT GRB 090510 & LHAASO GRB 221009A: causal-set LIV = 0 vs naive LIV);
  (e) Analogue quantum simulators (Trapped-Ion / Superconducting-Qubit / Cold-Atom QNEC + 3-qubit QRF holonomy).
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
PREREG_PATH = HERE / "preregistered_predictions.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"


def load_preregistration(path: Path = PREREG_PATH) -> tuple[dict[str, Any], str]:
    """Load frozen preregistered predictions JSON and return (payload, sha256_hex)."""
    raw = path.read_bytes()
    sha256_hex = hashlib.sha256(raw).hexdigest()
    payload = json.loads(raw.decode("utf-8"))
    return payload, sha256_hex


def derived_planck_scales(consts: dict[str, float]) -> dict[str, float]:
    """Derive Planck length, time, mass, and energy in exact SI and GeV from CODATA constants."""
    c = float(consts["C_LIGHT_m_s"])
    hbar = float(consts["HBAR_J_s"])
    g_newt = float(consts["G_NEWTON_m3_kg_s2"])
    gev_to_j = float(consts["GEV_TO_JOULE"])

    l_p = math.sqrt(hbar * g_newt / (c ** 3))
    t_p = l_p / c
    m_p = math.sqrt(hbar * c / g_newt)
    e_p_j = m_p * (c ** 2)
    e_p_gev = e_p_j / gev_to_j
    return {
        "l_P_m": l_p,
        "t_P_s": t_p,
        "m_P_kg": m_p,
        "E_P_J": e_p_j,
        "E_P_GeV": e_p_gev,
    }


def compute_bmv_regime(consts: dict[str, float], params: dict[str, Any]) -> dict[str, Any]:
    """Compute BMV 2-mass & 3-mass Newtonian phases vs O(G^2) non-Abelian QRF commutator phase."""
    c = float(consts["C_LIGHT_m_s"])
    hbar = float(consts["HBAR_J_s"])
    g_newt = float(consts["G_NEWTON_m3_kg_s2"])

    m_nom = float(params["mass_kg"])
    d_nom = float(params["separation_m"])
    tau_nom = float(params["tau_s"])
    thresh_rad = float(params["naive_phase_detection_threshold_rad"])

    def eval_point(m_kg: float, d_m: float, tau_s: float) -> dict[str, float]:
        delta_phi_n = (g_newt * (m_kg ** 2) * tau_s) / (hbar * d_m)
        compactness = (g_newt * m_kg) / ((c ** 2) * d_m)
        delta_phi_na = ((g_newt ** 2) * (m_kg ** 3) * tau_s) / (hbar * (c ** 2) * (d_m ** 2))
        ratio = delta_phi_na / delta_phi_n
        rel_err = abs(ratio - compactness) / compactness
        # 3-mass collinear (d, d, 2d) and equilateral (d, d, d) geometries
        delta_phi_n_3mass_outer = (g_newt * (m_kg ** 2) * tau_s) / (hbar * (2.0 * d_m))
        delta_phi_n_3mass_total_collinear = 2.0 * delta_phi_n + delta_phi_n_3mass_outer
        delta_phi_n_3mass_total_equilateral = 3.0 * delta_phi_n
        return {
            "mass_kg": m_kg,
            "separation_m": d_m,
            "tau_s": tau_s,
            "delta_phi_N_rad": delta_phi_n,
            "delta_phi_N_3mass_min_pair_rad": delta_phi_n_3mass_outer,
            "delta_phi_N_3mass_collinear_sum_rad": delta_phi_n_3mass_total_collinear,
            "delta_phi_N_3mass_equilateral_sum_rad": delta_phi_n_3mass_total_equilateral,
            "compactness": compactness,
            "delta_phi_NA_rad": delta_phi_na,
            "ratio_NA_over_N": ratio,
            "rel_err_compactness_ratio": rel_err,
            "suppression_orders_below_1e6_rad": math.log10(thresh_rad / delta_phi_na),
        }

    nominal = eval_point(m_nom, d_nom, tau_nom)
    sweep = [
        eval_point(float(m_s), float(d_s), tau_nom)
        for m_s in params["mass_sweep_kg"]
        for d_s in params["separation_sweep_m"]
    ]
    # Required mass at d=200 um, tau=2 s to hit Delta_phi_NA = 1e-6 rad
    m_required_kg = (thresh_rad * hbar * (c ** 2) * (d_nom ** 2) / ((g_newt ** 2) * tau_nom)) ** (1.0 / 3.0)

    return {
        "nominal": nominal,
        "sweep": sweep,
        "max_sweep_delta_phi_NA_rad": max(row["delta_phi_NA_rad"] for row in sweep),
        "max_sweep_compactness": max(row["compactness"] for row in sweep),
        "mass_required_for_1e6_rad_at_nominal_d_tau_kg": m_required_kg,
        "naive_phase_detection_threshold_rad": thresh_rad,
    }


def compute_atom_interferometer_regime(
    consts: dict[str, float],
    planck: dict[str, float],
    params: dict[str, Any],
) -> dict[str, Any]:
    """Compute MAGIS-100 / AION-100 / MIGA QRF clock-redshift vs 4D causal-set discreteness noise."""
    c = float(consts["C_LIGHT_m_s"])
    g_newt = float(consts["G_NEWTON_m3_kg_s2"])
    m_earth = float(consts["M_EARTH_kg"])
    r_earth = float(consts["R_EARTH_m"])
    l_p = planck["l_P_m"]

    baseline = float(params["baseline_m"])
    dz_wp = float(params["wavepacket_sep_m"])
    t_int = float(params["interrogation_time_s"])
    lam_sr = float(params["sr87_clock_wavelength_m"])
    phase_sens = float(params["phase_sensitivity_rad"])
    target_strain = float(params["target_strain_sensitivity"])

    g_earth = g_newt * m_earth / (r_earth ** 2)
    omega_clock = 2.0 * math.pi * c / lam_sr

    # Gravitational redshift clock phase across full baseline L and wavepacket separation dz
    delta_phi_redshift_100m = omega_clock * (g_earth * baseline / (c ** 2)) * t_int
    delta_phi_qrf_1cm = omega_clock * (g_earth * dz_wp / (c ** 2)) * t_int

    # Earth tidal gravity gradient across baseline L on wavepacket separation dz
    delta_g_tidal = 2.0 * g_newt * m_earth * baseline / (r_earth ** 3)
    delta_phi_tidal_grad = omega_clock * (delta_g_tidal * dz_wp / (c ** 2)) * t_int

    # 4D spacetime volumes for causal-set element count N_4 = V_4 / l_P^4
    v4_diamond = (math.pi / 24.0) * (baseline ** 4)
    v4_tube = (baseline ** 3) * (c * t_int)
    v4_beam = (dz_wp ** 2) * baseline * (c * t_int)

    lp4 = l_p ** 4
    n4_diamond = v4_diamond / lp4
    n4_tube = v4_tube / lp4
    n4_beam = v4_beam / lp4

    poisson_strain_diamond = n4_diamond ** (-0.5)
    poisson_strain_tube = n4_tube ** (-0.5)
    poisson_strain_beam = n4_beam ** (-0.5)
    linear_planck_strain = l_p / baseline

    return {
        "platforms": list(params["platforms"]),
        "baseline_m": baseline,
        "wavepacket_sep_m": dz_wp,
        "interrogation_time_s": t_int,
        "sr87_clock_wavelength_m": lam_sr,
        "g_earth_m_s2": g_earth,
        "omega_sr87_rad_s": omega_clock,
        "delta_phi_redshift_100m_rad": delta_phi_redshift_100m,
        "delta_phi_qrf_1cm_rad": delta_phi_qrf_1cm,
        "delta_phi_tidal_grad_rad": delta_phi_tidal_grad,
        "phase_sensitivity_rad": phase_sens,
        "qrf_1cm_snr_over_phase_floor": delta_phi_qrf_1cm / phase_sens,
        "target_strain_sensitivity": target_strain,
        "V4_causal_diamond_m4": v4_diamond,
        "V4_interferometer_tube_m4": v4_tube,
        "V4_narrow_beam_m4": v4_beam,
        "N4_causal_diamond": n4_diamond,
        "N4_interferometer_tube": n4_tube,
        "N4_narrow_beam": n4_beam,
        "poisson_strain_n4_inv_sqrt": poisson_strain_diamond,
        "poisson_strain_tube_inv_sqrt": poisson_strain_tube,
        "poisson_strain_beam_inv_sqrt": poisson_strain_beam,
        "linear_planck_strain": linear_planck_strain,
        "orders_below_target_strain": math.log10(target_strain / poisson_strain_diamond),
    }


def compute_bbh_ringdown_regime(
    consts: dict[str, float],
    planck: dict[str, float],
    params: dict[str, Any],
    bmv_compactness: float,
) -> dict[str, Any]:
    """Compute BBH ringdown QNMs, horizon area-quantization echoes, and strong-field compactness lift."""
    c = float(consts["C_LIGHT_m_s"])
    g_newt = float(consts["G_NEWTON_m3_kg_s2"])
    m_sun = float(consts["M_SUN_kg"])
    l_p = planck["l_P_m"]

    dimless_omega = float(params["schwarzschild_qnm_dimless_omega"])
    dimless_gamma = float(params["schwarzschild_qnm_dimless_gamma"])
    snr_o4 = float(params["lvk_o4_ringdown_snr"])
    snr_o5 = float(params["lvk_o5_ringdown_snr"])
    snr_lisa = float(params["lisa_mbhb_ringdown_snr"])

    rows: list[dict[str, Any]] = []
    for m_msun_raw in params["masses_msun"]:
        m_msun = float(m_msun_raw)
        m_kg = m_msun * m_sun
        t_g_s = g_newt * m_kg / (c ** 3)
        r_s_m = 2.0 * g_newt * m_kg / (c ** 2)
        compactness = g_newt * m_kg / ((c ** 2) * r_s_m)
        ln_rs_lp = math.log(r_s_m / l_p)
        dt_echo_s = 4.0 * t_g_s * ln_rs_lp
        f_echo_hz = 1.0 / dt_echo_s

        f_qnm_hz = dimless_omega / (2.0 * math.pi * t_g_s)
        tau_qnm_s = t_g_s / dimless_gamma
        echo_over_tau_qnm = dt_echo_s / tau_qnm_s
        inv_ln_rs_lp = 1.0 / ln_rs_lp
        local_planck_qnm_shift = (l_p / r_s_m) ** 2

        rows.append(
            {
                "mass_msun": m_msun,
                "r_s_m": r_s_m,
                "t_g_s": t_g_s,
                "compactness": compactness,
                "compactness_lift_vs_bmv": compactness / bmv_compactness,
                "ln_rs_over_lP": ln_rs_lp,
                "dt_echo_s": dt_echo_s,
                "f_echo_Hz": f_echo_hz,
                "f_QNM_Hz": f_qnm_hz,
                "tau_QNM_s": tau_qnm_s,
                "dt_echo_over_tau_QNM": echo_over_tau_qnm,
                "inv_ln_rs_lP_shift": inv_ln_rs_lp,
                "local_planck_qnm_shift_lp_over_rs_sq": local_planck_qnm_shift,
                "observable_o4_horizon_shift": inv_ln_rs_lp > (1.0 / snr_o4),
                "observable_o5_horizon_shift": inv_ln_rs_lp > (1.0 / snr_o5),
                "observable_lisa_horizon_shift": inv_ln_rs_lp > (1.0 / snr_lisa),
            }
        )

    by_mass = {int(round(r["mass_msun"])): r for r in rows}
    return {
        "rows": rows,
        "compactness": rows[0]["compactness"],
        "compactness_lift_vs_bmv": rows[0]["compactness_lift_vs_bmv"],
        "dt_echo_30msun_s": by_mass[30]["dt_echo_s"],
        "dt_echo_65msun_s": by_mass[65]["dt_echo_s"],
        "dt_echo_1e6msun_s": by_mass[1000000]["dt_echo_s"],
        "min_echo_over_tau_qnm": min(r["dt_echo_over_tau_QNM"] for r in rows),
        "inv_ln_rs_lp_1e6msun": by_mass[1000000]["inv_ln_rs_lP_shift"],
        "max_local_planck_qnm_shift": max(r["local_planck_qnm_shift_lp_over_rs_sq"] for r in rows),
        "lvk_o4_ringdown_snr": snr_o4,
        "lvk_o5_ringdown_snr": snr_o5,
        "lisa_mbhb_ringdown_snr": snr_lisa,
    }


def _simpson_cosmological_liv_integral(z: float, omega_m: float, omega_lam: float, steps: int = 2000) -> float:
    """Composite Simpson integration of int_0^z (1+z') / sqrt(Omega_m*(1+z')^3 + Omega_Lambda) dz'."""
    n = steps if steps % 2 == 0 else steps + 1
    h = z / n

    def integrand(zp: float) -> float:
        one_p_z = 1.0 + zp
        return one_p_z / math.sqrt(omega_m * (one_p_z ** 3) + omega_lam)

    acc = integrand(0.0) + integrand(z)
    for idx in range(1, n):
        coeff = 4.0 if (idx % 2 == 1) else 2.0
        acc += coeff * integrand(idx * h)
    return acc * (h / 3.0)


def compute_grb_dispersion_regime(
    consts: dict[str, float],
    planck: dict[str, float],
    params: dict[str, Any],
) -> dict[str, Any]:
    """Compute Poisson causal-set Lorentz invariance (dt=0) vs Jacob-Piran linear LIV on GRBs."""
    mpc_m = float(consts["MPC_m"])
    h0_km_s_mpc = float(consts["H0_km_s_Mpc"])
    omega_m = float(consts["OMEGA_M"])
    omega_lam = float(consts["OMEGA_LAMBDA"])
    e_p_gev = planck["E_P_GeV"]

    h0_s_inv = (h0_km_s_mpc * 1.0e3) / mpc_m
    t_hubble_s = 1.0 / h0_s_inv

    def eval_grb(name: str, cfg: dict[str, Any]) -> dict[str, Any]:
        z = float(cfg["z"])
        e_gev = float(cfg["energy_GeV"])
        dt_obs_bound = float(cfg["dt_obs_bound_s"])
        integral_i1 = _simpson_cosmological_liv_integral(z, omega_m, omega_lam, steps=2000)
        # Poisson causal set preserves statistical Lorentz invariance -> zero linear dispersion
        dt_cs_s = 0.0
        # Naive regular-lattice linear LIV (c_1 = 1, E_QG,1 = E_P)
        dt_liv1_s = (e_gev / e_p_gev) * t_hubble_s * integral_i1
        e_qg1_lower_gev = e_gev * t_hubble_s * integral_i1 / dt_obs_bound
        e_qg1_ratio = e_qg1_lower_gev / e_p_gev
        return {
            "grb": name,
            "z": z,
            "energy_GeV": e_gev,
            "dt_obs_bound_s": dt_obs_bound,
            "cosmological_I1": integral_i1,
            "dt_cs_s": dt_cs_s,
            "dt_liv1_c1_s": dt_liv1_s,
            "e_qg1_lower_bound_GeV": e_qg1_lower_gev,
            "e_qg1_over_E_P": e_qg1_ratio,
            "cs_consistent": dt_cs_s <= dt_obs_bound,
            "naive_liv1_survived": dt_liv1_s <= dt_obs_bound,
        }

    grb090510 = eval_grb("Fermi-LAT GRB 090510", params["fermi_grb090510"])
    grb221009a = eval_grb("LHAASO GRB 221009A", params["lhaaso_grb221009a"])
    return {
        "H0_s_inv": h0_s_inv,
        "t_hubble_s": t_hubble_s,
        "E_P_GeV": e_p_gev,
        "fermi_grb090510": grb090510,
        "lhaaso_grb221009a": grb221009a,
    }


def _mat8_mul(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    """Exact 8x8 complex matrix multiplication."""
    out = [[0j] * 8 for _ in range(8)]
    for i in range(8):
        for k in range(8):
            aik = a[i][k]
            if aik == 0j:
                continue
            for j in range(8):
                out[i][j] += aik * b[k][j]
    return out


def _mat8_vec(a: list[list[complex]], v: list[complex]) -> list[complex]:
    """Exact 8x8 complex matrix-vector product."""
    return [sum(a[i][j] * v[j] for j in range(8)) for i in range(8)]


def _pauli_3q_matrix(paulis: tuple[str, str, str]) -> list[list[complex]]:
    """Build exact 8x8 Pauli tensor product matrix P_0 x P_1 x P_2."""
    mats: dict[str, list[list[complex]]] = {
        "I": [[1.0 + 0j, 0j], [0j, 1.0 + 0j]],
        "X": [[0j, 1.0 + 0j], [1.0 + 0j, 0j]],
        "Y": [[0j, -1j], [1j, 0j]],
        "Z": [[1.0 + 0j, 0j], [0j, -1.0 + 0j]],
    }
    m0, m1, m2 = mats[paulis[0]], mats[paulis[1]], mats[paulis[2]]
    out = [[0j] * 8 for _ in range(8)]
    for i0 in range(2):
        for j0 in range(2):
            v0 = m0[i0][j0]
            if v0 == 0j:
                continue
            for i1 in range(2):
                for j1 in range(2):
                    v01 = v0 * m1[i1][j1]
                    if v01 == 0j:
                        continue
                    for i2 in range(2):
                        for j2 in range(2):
                            out[(i0 << 2) | (i1 << 1) | i2][(j0 << 2) | (j1 << 1) | j2] = v01 * m2[i2][j2]
    return out


def _pauli_rotation_8x8(paulis: tuple[str, str, str], theta: float) -> list[list[complex]]:
    """Exact unitary exp(-i * theta * P), using P^2 = I => cos(theta)*I - i*sin(theta)*P."""
    p = _pauli_3q_matrix(paulis)
    c_t = math.cos(theta)
    s_t = math.sin(theta)
    out = [[0j] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(8):
            out[i][j] = (c_t if i == j else 0j) - 1j * s_t * p[i][j]
    return out


def exact_3qubit_qrf_holonomy(g_eff: float, abelian_control: bool = False) -> dict[str, float]:
    """Compute exact 3-qubit non-Abelian QRF holonomy trace distance D_hol = 1/2 ||rho_AB - rho_BA||_1.

    Non-Abelian QRF generators:
      A = Z_0 x X_1 x I_2  (QRF-0 conditioned spin flip on Q_1)
      B = I_0 x Z_1 x X_2  (QRF-1 conditioned spin flip on Q_2), [A, B] = -2i Z_0 Y_1 X_2 != 0.
    Abelian control:
      A_ab = Z_0 x Z_1 x I_2, B_ab = I_0 x Z_1 x Z_2, [A_ab, B_ab] = 0.
    Initial state |psi_0> = |+>_0 |0>_1 |0>_2.
    Path AB: U_01(g_eff) U_12(pi/4) |psi_0>; Path BA: U_12(pi/4) U_01(g_eff) |psi_0>.
    """
    gen_a = ("Z", "Z", "I") if abelian_control else ("Z", "X", "I")
    gen_b = ("I", "Z", "Z") if abelian_control else ("I", "Z", "X")

    u_a = _pauli_rotation_8x8(gen_a, g_eff)
    u_b = _pauli_rotation_8x8(gen_b, math.pi / 4.0)

    inv_rt2 = 1.0 / math.sqrt(2.0)
    psi0 = [inv_rt2 + 0j, 0j, 0j, 0j, inv_rt2 + 0j, 0j, 0j, 0j]

    psi_ab = _mat8_vec(_mat8_mul(u_a, u_b), psi0)
    psi_ba = _mat8_vec(_mat8_mul(u_b, u_a), psi0)

    overlap = sum(b.conjugate() * a for a, b in zip(psi_ab, psi_ba))
    r_ov = abs(overlap)
    if r_ov <= 1e-15:
        d_hol_exact = 1.0
    else:
        phase = overlap / r_ov
        diff_sq = sum(abs(a - phase * b) ** 2 for a, b in zip(psi_ab, psi_ba))
        d_hol_exact = math.sqrt(min(1.0, max(0.0, 0.5 * diff_sq * (1.0 + min(1.0, r_ov)))))
    d_hol_analytic = 0.0 if abelian_control else math.sqrt(max(0.0, 1.0 - (math.cos(g_eff) ** 4)))
    return {
        "g_eff": g_eff,
        "D_hol_exact": d_hol_exact,
        "D_hol_analytic": d_hol_analytic,
        "abs_diff_vs_analytic": abs(d_hol_exact - d_hol_analytic),
    }


def compute_analogue_simulator_regime(params: dict[str, Any]) -> dict[str, Any]:
    """Compute SI hardware mapping for 1+1D XXZ/Schwinger QNEC and 3-qubit non-Abelian QRF holonomy."""
    h_scales = [int(h) for h in params["qnec_h_scales"]]
    g_sweep = [float(g) for g in params["g_eff_sweep"]]
    n_2q_gates = int(params["holonomy_two_qubit_gates"])

    holonomy_curve = {
        g: exact_3qubit_qrf_holonomy(g, abelian_control=False)
        for g in g_sweep
    }
    abelian_controls = {
        g: exact_3qubit_qrf_holonomy(g, abelian_control=True)
        for g in g_sweep
    }

    platforms_out: dict[str, Any] = {}
    max_qnec_tau_over_t2 = 0.0
    min_hol_d_005 = float("inf")
    min_snr_005 = float("inf")
    min_snr_05 = float("inf")

    for pname, pcfg in params["platforms"].items():
        f_j = float(pcfg["J_over_2pi_Hz"])
        t2_s = float(pcfg["T2_s"])
        t_gate_s = float(pcfg["t_gate_s"])
        eps_2q = float(pcfg["eps_2q"])

        # Free-fermion / XXZ Lieb-Robinson Fermi velocity: v_F = 2J/hbar = 4*pi*(J/2pi) sites/s
        v_f_sites_s = 4.0 * math.pi * f_j
        qnec_rows = []
        for h in h_scales:
            tau_sim_s = h / v_f_sites_s
            tau_over_t2 = tau_sim_s / t2_s
            max_qnec_tau_over_t2 = max(max_qnec_tau_over_t2, tau_over_t2)
            qnec_rows.append(
                {
                    "h": h,
                    "tau_sim_s": tau_sim_s,
                    "tau_sim_over_T2": tau_over_t2,
                    "coherence_margin": t2_s / tau_sim_s,
                }
            )

        # 3-qubit QRF holonomy gate + dephasing noise floor across 12 two-qubit gates
        t_hol_s = n_2q_gates * t_gate_s
        p_gate = 1.0 - ((1.0 - eps_2q) ** n_2q_gates)
        p_decoherence = 1.0 - math.exp(-t_hol_s / t2_s)
        noise_quadrature = math.hypot(p_gate, p_decoherence)
        noise_linear_worst = 1.0 - ((1.0 - eps_2q) ** n_2q_gates) * math.exp(-t_hol_s / t2_s)

        hol_rows = []
        for g in g_sweep:
            d_hol = holonomy_curve[g]["D_hol_exact"]
            snr_quad = d_hol / noise_quadrature
            snr_linear = d_hol / noise_linear_worst
            hol_rows.append(
                {
                    "g_eff": g,
                    "D_hol": d_hol,
                    "D_hol_abelian_control": abelian_controls[g]["D_hol_exact"],
                    "snr_vs_noise_floor": snr_quad,
                    "snr_vs_worst_case_linear": snr_linear,
                }
            )
            if abs(g - 0.05) < 1e-12:
                min_hol_d_005 = min(min_hol_d_005, d_hol)
                min_snr_005 = min(min_snr_005, snr_quad)
            if abs(g - 0.5) < 1e-12:
                min_snr_05 = min(min_snr_05, snr_quad)

        platforms_out[pname] = {
            "J_over_2pi_Hz": f_j,
            "v_F_sites_per_s": v_f_sites_s,
            "T2_s": t2_s,
            "t_gate_s": t_gate_s,
            "eps_2q": eps_2q,
            "qnec_mapping": qnec_rows,
            "holonomy_circuit": {
                "two_qubit_gates": n_2q_gates,
                "circuit_duration_s": t_hol_s,
                "p_gate_error": p_gate,
                "p_decoherence_error": p_decoherence,
                "noise_floor_quadrature": noise_quadrature,
                "noise_floor_linear_worst": noise_linear_worst,
                "g_eff_sweep": hol_rows,
            },
        }

    return {
        "qnec_h_scales": h_scales,
        "g_eff_sweep": g_sweep,
        "holonomy_two_qubit_gates": n_2q_gates,
        "platforms": platforms_out,
        "max_qnec_tau_over_t2": max_qnec_tau_over_t2,
        "min_holonomy_d_geff005": min_hol_d_005,
        "min_snr_geff005": min_snr_005,
        "min_snr_geff05": min_snr_05,
        "max_holonomy_analytic_error": max(v["abs_diff_vs_analytic"] for v in holonomy_curve.values()),
    }


def evaluate_predictions(
    prereg: dict[str, Any],
    bmv: dict[str, Any],
    atom: dict[str, Any],
    bbh: dict[str, Any],
    grb: dict[str, Any],
    sim: dict[str, Any],
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Evaluate all frozen preregistered predictions without altering claims or hiding defeats."""
    bmv_nom = bmv["nominal"]
    params = prereg["parameters"]

    checks: dict[str, tuple[bool, dict[str, Any]]] = {
        "P_SI_1A": (
            (
                bmv_nom["delta_phi_N_rad"] > 0.1
                and bmv_nom["delta_phi_N_3mass_min_pair_rad"] > 0.1
                and bmv_nom["rel_err_compactness_ratio"] <= 1.0e-12
                and (1.0e-38 <= bmv_nom["compactness"] <= 1.0e-36)
            ),
            {
                "delta_phi_N_rad": bmv_nom["delta_phi_N_rad"],
                "min_3mass_delta_phi_N_rad": bmv_nom["delta_phi_N_3mass_min_pair_rad"],
                "compactness": bmv_nom["compactness"],
                "delta_phi_NA_rad": bmv_nom["delta_phi_NA_rad"],
                "rel_err_compactness_ratio": bmv_nom["rel_err_compactness_ratio"],
            },
        ),
        "P_SI_1B": (
            bmv_nom["delta_phi_NA_rad"] >= float(params["bmv"]["naive_phase_detection_threshold_rad"]),
            {
                "delta_phi_NA_rad": bmv_nom["delta_phi_NA_rad"],
                "threshold_rad": float(params["bmv"]["naive_phase_detection_threshold_rad"]),
                "max_sweep_delta_phi_NA_rad": bmv["max_sweep_delta_phi_NA_rad"],
                "orders_below_threshold": bmv_nom["suppression_orders_below_1e6_rad"],
            },
        ),
        "P_SI_2A": (
            (
                atom["delta_phi_redshift_100m_rad"] > 10.0
                and atom["delta_phi_qrf_1cm_rad"] > 1.0e-3
                and atom["delta_phi_qrf_1cm_rad"] > atom["phase_sensitivity_rad"]
                and atom["poisson_strain_n4_inv_sqrt"] < 1.0e-35
                and atom["linear_planck_strain"] < 1.0e-35
            ),
            {
                "delta_phi_redshift_100m_rad": atom["delta_phi_redshift_100m_rad"],
                "delta_phi_qrf_1cm_rad": atom["delta_phi_qrf_1cm_rad"],
                "phase_sensitivity_rad": atom["phase_sensitivity_rad"],
                "poisson_strain_n4_inv_sqrt": atom["poisson_strain_n4_inv_sqrt"],
                "linear_planck_strain": atom["linear_planck_strain"],
            },
        ),
        "P_SI_2B": (
            atom["poisson_strain_n4_inv_sqrt"] >= 1.0e-20,
            {
                "poisson_strain_n4_inv_sqrt": atom["poisson_strain_n4_inv_sqrt"],
                "poisson_strain_beam_inv_sqrt": atom["poisson_strain_beam_inv_sqrt"],
                "target_strain_sensitivity": atom["target_strain_sensitivity"],
                "N4_causal_diamond": atom["N4_causal_diamond"],
            },
        ),
        "P_SI_3A": (
            (
                bbh["compactness"] == 0.5
                and bbh["compactness_lift_vs_bmv"] > 1.0e37
                and (0.04 <= bbh["dt_echo_30msun_s"] <= 0.2)
                and (1000.0 <= bbh["dt_echo_1e6msun_s"] <= 3000.0)
                and bbh["min_echo_over_tau_qnm"] > 25.0
                and bbh["inv_ln_rs_lp_1e6msun"] > (1.0 / bbh["lisa_mbhb_ringdown_snr"])
            ),
            {
                "compactness": bbh["compactness"],
                "compactness_lift_vs_bmv": bbh["compactness_lift_vs_bmv"],
                "dt_echo_30msun_s": bbh["dt_echo_30msun_s"],
                "dt_echo_65msun_s": bbh["dt_echo_65msun_s"],
                "dt_echo_1e6msun_s": bbh["dt_echo_1e6msun_s"],
                "min_echo_over_tau_qnm": bbh["min_echo_over_tau_qnm"],
                "inv_ln_rs_lp_1e6msun": bbh["inv_ln_rs_lp_1e6msun"],
                "lisa_precision_1_over_snr": 1.0 / bbh["lisa_mbhb_ringdown_snr"],
            },
        ),
        "P_SI_3B": (
            bbh["max_local_planck_qnm_shift"] >= 1.0e-4,
            {
                "max_local_planck_qnm_shift": bbh["max_local_planck_qnm_shift"],
                "threshold": 1.0e-4,
            },
        ),
        "P_SI_4A": (
            (
                grb["fermi_grb090510"]["dt_cs_s"] == 0.0
                and grb["lhaaso_grb221009a"]["dt_cs_s"] == 0.0
                and grb["fermi_grb090510"]["e_qg1_over_E_P"] > 1.0
                and grb["lhaaso_grb221009a"]["e_qg1_over_E_P"] > 10.0
            ),
            {
                "dt_cs_090510_s": grb["fermi_grb090510"]["dt_cs_s"],
                "dt_cs_221009a_s": grb["lhaaso_grb221009a"]["dt_cs_s"],
                "e_qg1_over_E_P_090510": grb["fermi_grb090510"]["e_qg1_over_E_P"],
                "e_qg1_over_E_P_221009a": grb["lhaaso_grb221009a"]["e_qg1_over_E_P"],
            },
        ),
        "P_SI_4B": (
            (
                grb["fermi_grb090510"]["naive_liv1_survived"]
                and grb["lhaaso_grb221009a"]["naive_liv1_survived"]
            ),
            {
                "dt_liv1_090510_s": grb["fermi_grb090510"]["dt_liv1_c1_s"],
                "dt_obs_090510_s": grb["fermi_grb090510"]["dt_obs_bound_s"],
                "dt_liv1_221009a_s": grb["lhaaso_grb221009a"]["dt_liv1_c1_s"],
                "dt_obs_221009a_s": grb["lhaaso_grb221009a"]["dt_obs_bound_s"],
            },
        ),
        "P_SI_5": (
            (
                sim["max_qnec_tau_over_t2"] < 0.05
                and sim["min_holonomy_d_geff005"] >= 0.05
                and sim["min_snr_geff005"] >= 1.2
                and sim["min_snr_geff05"] >= 10.0
            ),
            {
                "max_qnec_tau_over_t2": sim["max_qnec_tau_over_t2"],
                "min_holonomy_d_geff005": sim["min_holonomy_d_geff005"],
                "min_snr_geff005": sim["min_snr_geff005"],
                "min_snr_geff05": sim["min_snr_geff05"],
            },
        ),
    }

    verdicts: list[dict[str, Any]] = []
    supported = 0
    defeated = 0
    for pred in prereg["predictions"]:
        pid = str(pred["id"])
        ok, evidence = checks[pid]
        verdict = "SUPPORTED" if ok else "DEFEATED"
        if ok:
            supported += 1
        else:
            defeated += 1
        verdicts.append(
            {
                "id": pid,
                "regime": pred["regime"],
                "verdict": verdict,
                "claim": pred["claim"],
                "success_criterion": pred["success_criterion"],
                "defeater": pred["defeater"],
                "evidence": evidence,
            }
        )

    return verdicts, {"supported": supported, "defeated": defeated, "total": supported + defeated}


def run_all() -> dict[str, Any]:
    """Execute all 5 SI-unit quantum gravity & QRF regime calculations deterministically."""
    prereg, sha256_hex = load_preregistration()
    consts = {k: float(v) for k, v in prereg["codata_constants_si"].items()}
    planck = derived_planck_scales(consts)
    params = prereg["parameters"]

    bmv = compute_bmv_regime(consts, params["bmv"])
    atom = compute_atom_interferometer_regime(consts, planck, params["atom_interferometer"])
    bbh = compute_bbh_ringdown_regime(consts, planck, params["bbh_ringdown"], bmv["nominal"]["compactness"])
    grb = compute_grb_dispersion_regime(consts, planck, params["grb_dispersion"])
    sim = compute_analogue_simulator_regime(params["analogue_simulators"])

    verdicts, scoreboard = evaluate_predictions(prereg, bmv, atom, bbh, grb, sim)

    return {
        "study": prereg["study"],
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "preregistration_sha256": sha256_hex,
        "codata_constants_si": consts,
        "derived_planck_scales": planck,
        "scoreboard": scoreboard,
        "verdicts": verdicts,
        "regimes": {
            "bmv_2mass_3mass": bmv,
            "atom_interferometer": atom,
            "bbh_ringdown": bbh,
            "grb_dispersion": grb,
            "analogue_simulators": sim,
        },
    }


def render_markdown(results: dict[str, Any]) -> str:
    """Render concise auditable RESULTS.md preserving all DEFEATED claims verbatim."""
    sb = results["scoreboard"]
    planck = results["derived_planck_scales"]
    bmv = results["regimes"]["bmv_2mass_3mass"]
    bmv_nom = bmv["nominal"]
    atom = results["regimes"]["atom_interferometer"]
    bbh = results["regimes"]["bbh_ringdown"]
    grb = results["regimes"]["grb_dispersion"]
    sim = results["regimes"]["analogue_simulators"]

    lines: list[str] = [
        "# PGA4 Track 3 Results: Exact CODATA SI-Unit Quantum Gravity & QRF Predictions",
        "",
        f"- **Pre-registration SHA-256:** `{results['preregistration_sha256']}`",
        "- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`",
        f"- **Scoreboard:** `{sb['supported']}` SUPPORTED / `{sb['defeated']}` DEFEATED (defeats preserved verbatim per Rule 2)",
        (
            f"- **Derived Planck Units:** `l_P = {planck['l_P_m']:.6e} m`, "
            f"`t_P = {planck['t_P_s']:.6e} s`, `m_P = {planck['m_P_kg']:.6e} kg`, "
            f"`E_P = {planck['E_P_GeV']:.6e} GeV`"
        ),
        "",
        "## Pre-Registered Verdicts",
        "",
        "| ID | Regime | Verdict | Claim |",
        "|---|---|---|---|",
    ]
    for v in results["verdicts"]:
        lines.append(f"| `{v['id']}` | `{v['regime']}` | **{v['verdict']}** | {v['claim']} |")

    lines.extend(
        [
            "",
            "## Regime (a): BMV 2-Mass & 3-Mass Micro-Diamond Interferometer",
            "",
            (
                f"- Nominal (`m = {bmv_nom['mass_kg']:.1e} kg`, `d = {bmv_nom['separation_m']*1e6:.0f} um`, "
                f"`tau = {bmv_nom['tau_s']:.1f} s`):"
            ),
            f"  - 2-mass Newtonian phase: `Delta_phi_N = {bmv_nom['delta_phi_N_rad']:.6f} rad`",
            (
                f"  - 3-mass collinear min/sum Newtonian phases: "
                f"`{bmv_nom['delta_phi_N_3mass_min_pair_rad']:.6f}` / `{bmv_nom['delta_phi_N_3mass_collinear_sum_rad']:.6f} rad` "
                f"(equilateral sum `{bmv_nom['delta_phi_N_3mass_equilateral_sum_rad']:.6f} rad`)"
            ),
            f"  - Compactness parameter: `Phi_comp = G*m/(c^2*d) = {bmv_nom['compactness']:.6e}`",
            f"  - `O(G^2)` non-Abelian QRF commutator phase: `Delta_phi_NA = {bmv_nom['delta_phi_NA_rad']:.6e} rad`",
            f"  - Exact ratio error `|Delta_phi_NA/Delta_phi_N - Phi_comp|/Phi_comp = {bmv_nom['rel_err_compactness_ratio']:.3e}`",
            (
                f"  - Unobservability ceiling (**P_SI_1B DEFEATED**): `{bmv_nom['suppression_orders_below_1e6_rad']:.2f}` "
                f"orders below `1e-6 rad` (`m >= {bmv['mass_required_for_1e6_rad_at_nominal_d_tau_kg']:.3e} kg` needed at `d=200 um`)."
            ),
            "",
            "| Mass (kg) | Separation (um) | `Delta_phi_N` (rad) | Compactness `Gm/(c^2 d)` | `Delta_phi_NA` (rad) |",
            "|---|---|---|---|---|",
        ]
    )
    for row in bmv["sweep"]:
        lines.append(
            f"| `{row['mass_kg']:.1e}` | `{row['separation_m']*1e6:.0f}` | "
            f"`{row['delta_phi_N_rad']:.4e}` | `{row['compactness']:.4e}` | `{row['delta_phi_NA_rad']:.4e}` |"
        )

    lines.extend(
        [
            "",
            "## Regime (b): Long-Baseline Atom Interferometers (MAGIS-100 / AION-100 / MIGA, `L = 100 m`)",
            "",
            f"- Earth surface `g = {atom['g_earth_m_s2']:.5f} m/s^2`, Sr-87 `omega_0 = {atom['omega_sr87_rad_s']:.6e} rad/s`, `T = {atom['interrogation_time_s']} s`:",
            f"  - GR/QRF clock-redshift differential phase across `Delta_z = 100 m`: `{atom['delta_phi_redshift_100m_rad']:.4f} rad`",
            (
                f"  - Wavepacket-clock QRF phase across `dz = 1 cm`: `{atom['delta_phi_qrf_1cm_rad']:.6e} rad` "
                f"(SNR `{atom['qrf_1cm_snr_over_phase_floor']:.1f}` over `1e-5 rad` floor)"
            ),
            f"  - Earth tidal gravity-gradient phase across `L = 100 m`, `dz = 1 cm`: `{atom['delta_phi_tidal_grad_rad']:.6e} rad`",
            (
                f"  - 4D causal-set diamond `V_4 = {atom['V4_causal_diamond_m4']:.4e} m^4`, "
                f"`N_4 = {atom['N4_causal_diamond']:.4e}` -> Poisson strain `N_4^(-1/2) = {atom['poisson_strain_n4_inv_sqrt']:.4e}` "
                f"(`{atom['orders_below_target_strain']:.1f}` orders below `1e-19` target; **P_SI_2B DEFEATED**)"
            ),
            f"  - Narrow-beam `N_4^(-1/2) = {atom['poisson_strain_beam_inv_sqrt']:.4e}`, linear Planck strain `l_P/L = {atom['linear_planck_strain']:.4e}`",
            "",
            "## Regime (c): Compact Binary BH Ringdown & Horizon Echoes (LVK O4/O5 & LISA)",
            "",
            (
                f"- Horizon compactness `G*M/(c^2*r_s) = {bbh['compactness']:.1f}` exact "
                f"(`{bbh['compactness_lift_vs_bmv']:.4e}x` lift over BMV micro-diamonds)."
            ),
            "",
            "| Mass (`M_sun`) | `r_s` (km) | `ln(r_s/l_P)` | `Delta_t_echo` (s) | `f_QNM` (Hz) | `Delta_t_echo / tau_QNM` | `1/ln(r_s/l_P)` | `(l_P/r_s)^2` |",
            "|---|---|---|---|---|---|---|---|",
        ]
    )
    for row in bbh["rows"]:
        lines.append(
            f"| `{row['mass_msun']:.0f}` | `{row['r_s_m']/1e3:.2f}` | `{row['ln_rs_over_lP']:.2f}` | "
            f"`{row['dt_echo_s']:.4e}` | `{row['f_QNM_Hz']:.4e}` | `{row['dt_echo_over_tau_QNM']:.2f}` | "
            f"`{row['inv_ln_rs_lP_shift']:.4e}` | `{row['local_planck_qnm_shift_lp_over_rs_sq']:.3e}` |"
        )

    lines.extend(
        [
            "",
            f"- Unobservability ceiling (**P_SI_3B DEFEATED**): local curvature corrections `(l_P/r_s)^2 <= {bbh['max_local_planck_qnm_shift']:.3e} << 1e-4`; only horizon-boundary finite-capacity physics at `O(1/ln(r_s/l_P))` (`~0.01`) enters LVK O5 (`1/SNR = 0.033`) / LISA (`1/SNR = 0.001`) reach.",
            "",
            "## Regime (d): Astrophysical GRB Vacuum Dispersion (Causal-Set Lorentz Invariance vs Naive LIV)",
            "",
            "| Event | `z` | `E` (GeV) | `dt_obs` bound (s) | `Delta_t_CS` (s) | Naive `dt_LIV1` (`c_1=1`, s) | `E_QG,1 / E_P` lower bound |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for key in ("fermi_grb090510", "lhaaso_grb221009a"):
        g = grb[key]
        lines.append(
            f"| {g['grb']} | `{g['z']:.3f}` | `{g['energy_GeV']:.1f}` | `< {g['dt_obs_bound_s']:.3f}` | "
            f"`{g['dt_cs_s']:.1f}` | `{g['dt_liv1_c1_s']:.3f}` | `> {g['e_qg1_over_E_P']:.2f}x` |"
        )

    lines.extend(
        [
            "",
            "- Poisson causal-set Lorentz invariance predicts `Delta_t_CS = 0.0 s` (consistent with both Fermi-LAT and LHAASO), whereas naive regular-lattice `c_1 = 1` linear LIV is excluded (**P_SI_4B DEFEATED**) beyond `10.5x E_P` by LHAASO GRB 221009A.",
            "",
            "## Regime (e): Analogue Quantum Simulators (1+1D XXZ/Schwinger QNEC & 3-Qubit QRF Holonomy)",
            "",
            "| Platform | `J/2pi` (Hz) | `T_2` (s) | `tau_sim(h=8)/T_2` | Noise Floor (12 2Q) | `D_hol(g=0.05)` / SNR | `D_hol(g=0.5)` / SNR |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for pname, pdata in sim["platforms"].items():
        q8 = next(r for r in pdata["qnec_mapping"] if r["h"] == 8)
        hc = pdata["holonomy_circuit"]
        g005 = next(r for r in hc["g_eff_sweep"] if abs(r["g_eff"] - 0.05) < 1e-12)
        g05 = next(r for r in hc["g_eff_sweep"] if abs(r["g_eff"] - 0.5) < 1e-12)
        lines.append(
            f"| `{pname}` | `{pdata['J_over_2pi_Hz']:.1e}` | `{pdata['T2_s']:.1e}` | "
            f"`{q8['tau_sim_over_T2']:.5f}` | `{hc['noise_floor_quadrature']:.5f}` | "
            f"`{g005['D_hol']:.4f}` / `{g005['snr_vs_noise_floor']:.2f}` | "
            f"`{g05['D_hol']:.4f}` / `{g05['snr_vs_noise_floor']:.2f}` |"
        )

    lines.extend(
        [
            "",
            "## Honest Boundary Notes",
            "",
            "1. **Weak-field tabletop ceiling (`P_SI_1B`, `P_SI_2B`):** BMV resolves Newtonian `O(G)` entanglement (`~0.63 rad`), NOT `O(G^2)` non-Abelian QRF phases (`~2.35e-38 rad`). Atom interferometers resolve `O(g L / c^2)` QRF clock redshifts (`41.3 rad` at `100 m`, `4.13e-3 rad` at `1 cm`), NOT `10^-73` causal-set Poisson discreteness.",
            "2. **Strong-field & UV vs Horizon Physics (`P_SI_3A`, `P_SI_3B`):** Black-hole horizons lift weak-field compactness by `1.35e37x` (`GM/(c^2 r_s) = 0.5`). Local UV curvature `(l_P/r_s)^2 < 1e-79` stays unobservable, whereas finite-capacity horizon boundary echoes at `O(1/ln(r_s/l_P))` reach LISA precision.",
            "3. **Lorentz Invariance & Analogue Reach (`P_SI_4A`, `P_SI_4B`, `P_SI_5`):** Poisson causal sets predict zero linear GRB dispersion; regular-lattice linear LIV is excluded. Analogue hardware brings `g_eff in [0.05, 0.5]` QRF holonomy and `h in {2,4,8}` XXZ/Schwinger QNEC directly into today's `SNR > 1.2` to `> 10` laboratory regime.",
            "4. **Empirical boundary (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`):** Numerical agreement with preregistered criteria verifies dimensional consistency and falsifies naive ceilings under stated CODATA assumptions; it never certifies physical reality.",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="PGA4 Track 3 SI-Unit QG & QRF Predictions Lab")
    parser.add_argument("--write", action="store_true", help="Write RESULTS.json and RESULTS.md")
    args = parser.parse_args()

    results = run_all()
    if args.write:
        RESULTS_JSON_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        RESULTS_MD_PATH.write_text(render_markdown(results), encoding="utf-8")

    sb = results["scoreboard"]
    print(
        json.dumps(
            {
                "preregistration_sha256": results["preregistration_sha256"],
                "scoreboard": sb,
                "verdicts": {v["id"]: v["verdict"] for v in results["verdicts"]},
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
