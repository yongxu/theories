#!/usr/bin/env python3
"""CFP15 Numerical Boundary Laboratory: Perturbative Curved QFC & Finite-Capacity Coarse-Grained QNEC.

Pure Python standard library (`-B -O -W error` safe, zero third-party packages,
zero bare `assert` statements, zero absolute user home paths).

Explores concrete numerical witnesses for the two frontiers past Wall 1 and Wall 2:
1. Pillar 1 (`verify_perturbative_curved_qfc`): explicit curvature/expansion/shear/modular
   `curvedErrorBudget`, sub-expansion shear-assisted focusing (`theta^2/2 <= sigma^2`),
   small-curvature perturbative QFC survival (`cutSGenDD <= 0`), flat/stationary CLPW recovery,
   and strong-expansion out-of-neighborhood QFC violation (`cutSGenDD > 0`).
2. Pillar 2 (`verify_finite_capacity_coarse_graining`): finite-capacity `eta_S < infty`
   (`G = 1 / (4 * hbar * eta_S)`), exact `O(a)` discrete second-difference QNEC error
   `|discreteSecondDiff f a lam - f''(lam)| <= L3 * a` across refined coarse ratios `a / dx`
   without `a = 0`, contrast against `eta_S -> infty` decoupling, and sub-Planck UV aliasing
   countermodel (`f''(0) = 2 > 0` vs. `discreteSecondDiff = -2 < 0`).
"""
from __future__ import annotations

import json
import math
import sys

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def curved_error_budget(
    area: float,
    g_newton: float,
    theta: float,
    sigma_sq: float,
    r_tidal: float,
    hsmi_defect: float,
) -> float:
    return (abs(0.5 * theta * theta - sigma_sq) * area) / (4.0 * g_newton) + r_tidal * area + hsmi_defect


def evaluate_null_cut(
    area: float,
    g_newton: float,
    theta: float,
    sigma_sq: float,
    r_tidal: float,
    t_kk: float,
    s_out_dd: float,
    k_exp_dd: float,
    hsmi_defect: float,
) -> dict[str, float | bool]:
    area_dd = ((0.5 * theta * theta - sigma_sq) * area) / (4.0 * g_newton) - 2.0 * math.pi * area * t_kk
    s_gen_dd = area_dd + s_out_dd
    s_rel_dd = k_exp_dd - s_out_dd
    budget = curved_error_budget(area, g_newton, theta, sigma_sq, r_tidal, hsmi_defect)
    return {
        "theta": theta,
        "sigma_sq": sigma_sq,
        "s_gen_dd": s_gen_dd,
        "s_rel_dd": s_rel_dd,
        "curved_error_budget": budget,
        "residual_abs": abs(s_gen_dd + s_rel_dd),
        "envelope_holds": abs(s_gen_dd + s_rel_dd) <= budget + 1e-12,
        "qfc_holds": s_gen_dd <= 1e-12,
    }


def verify_perturbative_curved_qfc() -> dict[str, object]:
    """Check perturbative QFC survival, shear assistance, flat recovery, and strong-expansion breach."""
    area, g_newton, t_kk = 2.0, 0.25, 0.5
    s_rel_target = 0.8
    k_base = 2.0 * math.pi * area * t_kk

    # Small-curvature regime: budget <= s_rel_dd preserves QFC.
    small_curv = evaluate_null_cut(
        area=area, g_newton=g_newton, theta=0.1, sigma_sq=0.05,
        r_tidal=0.05, t_kk=t_kk, s_out_dd=k_base - s_rel_target,
        k_exp_dd=k_base, hsmi_defect=0.02,
    )

    # Sub-expansion shear-assisted regime: large sigma_sq > theta^2 / 2 still keeps QFC when QNEC > tidal+defect.
    shear_assisted = evaluate_null_cut(
        area=area, g_newton=g_newton, theta=0.2, sigma_sq=1.2,
        r_tidal=0.05, t_kk=t_kk, s_out_dd=k_base - 0.3,
        k_exp_dd=k_base, hsmi_defect=0.02,
    )

    # Flat stationary limit: zero budget and exact S_gen'' = -S_rel''.
    flat_limit = evaluate_null_cut(
        area=area, g_newton=g_newton, theta=0.0, sigma_sq=0.0,
        r_tidal=0.0, t_kk=t_kk, s_out_dd=k_base - s_rel_target,
        k_exp_dd=k_base, hsmi_defect=0.0,
    )

    # Out-of-neighborhood strong expansion at QNEC saturation: violates QFC strictly.
    strong_exp_counter = evaluate_null_cut(
        area=area, g_newton=g_newton, theta=1.5, sigma_sq=0.0,
        r_tidal=0.0, t_kk=t_kk, s_out_dd=k_base,
        k_exp_dd=k_base, hsmi_defect=0.0,
    )

    return {
        "pillar": "Pillar1_PerturbativeCurvedQFC",
        "small_curvature": small_curv,
        "shear_assisted": shear_assisted,
        "flat_limit": flat_limit,
        "strong_expansion_countermodel": strong_exp_counter,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def discrete_second_diff(func, step_a: float, lam: float) -> float:
    return (func(lam + step_a) - 2.0 * func(lam) + func(lam - step_a)) / (step_a * step_a)


def verify_finite_capacity_coarse_graining(
    hbar: float = 1.0,
    eta_s_values: tuple[float, ...] = (0.5, 1.0, 4.0, 1000.0),
    coarse_steps: tuple[float, ...] = (0.4, 0.2, 0.1, 0.02),
    delta_x: float = 2.0,
) -> dict[str, object]:
    """Verify finite-capacity Planck grounding, O(a) discrete QNEC error shrinkage, and aliasing."""
    cap_rows: list[dict[str, float]] = []
    for eta_s in eta_s_values:
        g_eff = 1.0 / (4.0 * hbar * eta_s)
        planck_area = hbar * g_eff
        cap_rows.append(
            {
                "eta_S": eta_s,
                "G_eff": g_eff,
                "planck_area": planck_area,
                "capacity_identity_err": abs(4.0 * hbar * eta_s * g_eff - 1.0),
            }
        )

    # Test cubic-plus-quadratic QNEC profile f(x) = 0.5 * x^2 + (1/6) * x^3 around lam = 1.0:
    # f'(x) = x + 0.5 * x^2, f''(x) = 1 + x => Lipschitz L3 = 1.0, f''(1) = 2.0 > 0.
    def f_qnec(x: float) -> float:
        return 0.5 * x * x + (x * x * x) / 6.0

    lam = 1.0
    f_dd_exact = 1.0 + lam
    l3_lip = 1.0
    l_dimless = l3_lip * delta_x

    coarse_rows: list[dict[str, float | bool]] = []
    for step_a in coarse_steps:
        d2 = discrete_second_diff(f_qnec, step_a, lam)
        err = abs(d2 - f_dd_exact)
        bound = l3_lip * step_a
        ratio = step_a / delta_x
        coarse_rows.append(
            {
                "step_a": step_a,
                "coarse_ratio": ratio,
                "discrete_d2": d2,
                "exact_f_dd": f_dd_exact,
                "abs_err": err,
                "lipschitz_bound": bound,
                "dimless_bound": l_dimless * ratio,
                "bound_holds": err <= bound + 1e-12,
                "approx_qnec_nonneg": d2 >= -bound - 1e-12,
            }
        )

    # Sub-Planck aliasing countermodel f(x) = x^2 - (2 / a^2) * x^4 at lam = 0 (f''(0) = 2, D2 = -2).
    alias_a = 0.5
    alias_d2 = discrete_second_diff(lambda x: x * x - (2.0 / (alias_a * alias_a)) * (x ** 4), alias_a, 0.0)

    return {
        "pillar": "Pillar2_FiniteCapacityCoarseGraining",
        "capacity_sweep": cap_rows,
        "coarse_sweep": coarse_rows,
        "aliasing_f_dd_at_zero": 2.0,
        "aliasing_discrete_d2": alias_d2,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def run_all() -> dict[str, object]:
    return {
        "overall_certification": OVERALL_CERTIFICATION,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "pillar1": verify_perturbative_curved_qfc(),
        "pillar2": verify_finite_capacity_coarse_graining(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2, sort_keys=True))
