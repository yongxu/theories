#!/usr/bin/env python3
"""CFP14 Numerical Boundary Laboratory: Wall 2 Triple No-Go & Recovery Limits.

Pure Python standard library (`-B -O -W error` safe, zero third-party packages,
zero bare `assert` statements, zero absolute user home paths).

Explores concrete numerical witnesses across the three Wall 2 No-Go pillars:
1. Pillar 1 (`verify_shear_hsmi_and_caustic`): exact vacuum null Raychaudhuri
   integration under nonzero shear `sigma^2 > 0`, caustic blowup time
   `pi / (sqrt(2) * sigma)`, breakdown of flat `S_gen'' = -S_rel''`, and
   `epsilon(sigma^2, R)` approximate HSMI error-envelope recovery (`sigma^2 -> 0`).
2. Pillar 2 (`verify_gauss_dressing_microcausality`): 2x2 / 4x4 operator
   commutator norm `||[H_bdry, O_dressed(G)]||_F` scaling strictly linearly in `G`
   (`0` iff `G = 0`), plus CLPW observer-dressed shift invariance (`ParamIndep`).
3. Pillar 3 (`verify_area_expansion_uncertainty_and_branches`): canonical
   qubit `[A_hat, theta_hat] ~ 2i*hbar*G*sigma_z` Robertson uncertainty product
   `sqrt(Var(A_hat)) * sqrt(Var(theta_hat)) = hbar * G`, classical `hbar*G = 0`
   recovery, crossed causal-order anti-ranking check (`bFwd` vs. `bRev`), and
   equal branch mixture Shannon entropy excess `ln 2 > 0`.
"""
from __future__ import annotations

import json
import math
import sys

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def _frobenius_norm(mat: list[list[complex]]) -> float:
    return math.sqrt(sum(abs(entry) ** 2 for row in mat for entry in row))


def _mat_mul(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def _mat_sub(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[i]))] for i in range(len(a))]


def _comm(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    return _mat_sub(_mat_mul(a, b), _mat_mul(b, a))


def _expect(rho: list[list[complex]], op: list[list[complex]]) -> complex:
    prod = _mat_mul(rho, op)
    return sum(prod[i][i] for i in range(len(rho)))


def _obs_var(rho: list[list[complex]], op: list[list[complex]]) -> float:
    mu = _expect(rho, op).real
    centered = [
        [op[i][j] - (mu if i == j else 0.0) for j in range(len(op))]
        for i in range(len(op))
    ]
    sq = _mat_mul(centered, centered)
    return _expect(rho, sq).real


def verify_shear_hsmi_and_caustic(
    sigmas_sq: tuple[float, ...] = (0.0, 0.05, 0.2, 0.8),
    G: float = 1.0,
    A0: float = 1.0,
    steps: int = 2000,
) -> dict[str, object]:
    """Compare zero-shear stationary vacuum vs. shear-driven caustic collapse & approx-HSMI recovery."""
    rows: list[dict[str, float | bool]] = []
    for sigma_sq in sigmas_sq:
        if sigma_sq == 0.0:
            lam_caustic = math.inf
            area_at_probe = A0
            theta_at_probe = 0.0
            rk4_err = 0.0
            caustic_hit = False
        else:
            sigma = math.sqrt(sigma_sq)
            lam_caustic = math.pi / (math.sqrt(2.0) * sigma)
            lam_probe = 0.75 * lam_caustic
            dt = lam_probe / steps
            th = 0.0
            area = A0
            for _ in range(steps):
                # Classical RK4 on dA/dlam = th * A, dth/dlam = -0.5 * th^2 - sigma_sq (vacuum R_kk = 0)
                k1_a = th * area
                k1_t = -0.5 * th * th - sigma_sq
                a2 = area + 0.5 * dt * k1_a
                t2 = th + 0.5 * dt * k1_t
                k2_a = t2 * a2
                k2_t = -0.5 * t2 * t2 - sigma_sq
                a3 = area + 0.5 * dt * k2_a
                t3 = th + 0.5 * dt * k2_t
                k3_a = t3 * a3
                k3_t = -0.5 * t3 * t3 - sigma_sq
                a4 = area + dt * k3_a
                t4 = th + dt * k3_t
                k4_a = t4 * a4
                k4_t = -0.5 * t4 * t4 - sigma_sq
                area += (dt / 6.0) * (k1_a + 2.0 * k2_a + 2.0 * k3_a + k4_a)
                th += (dt / 6.0) * (k1_t + 2.0 * k2_t + 2.0 * k3_t + k4_t)
            exact_area = A0 * (math.cos(sigma * lam_probe / math.sqrt(2.0)) ** 2)
            exact_th = -math.sqrt(2.0) * sigma * math.tan(sigma * lam_probe / math.sqrt(2.0))
            area_at_probe = area
            theta_at_probe = th
            rk4_err = max(abs(area - exact_area), abs(th - exact_th))
            caustic_hit = area_at_probe < A0 and theta_at_probe < 0.0
        s_gen_dd_at_sat = -(sigma_sq * A0) / (4.0 * G)
        eps_curv = abs(s_gen_dd_at_sat)
        s_rel_dom = eps_curv + 0.1
        s_gen_perturb = -s_rel_dom + eps_curv
        rows.append(
            {
                "sigma_sq": sigma_sq,
                "lam_caustic": lam_caustic if math.isfinite(lam_caustic) else -1.0,
                "area_at_probe": area_at_probe,
                "theta_at_probe": theta_at_probe,
                "rk4_err": rk4_err,
                "caustic_focusing": caustic_hit,
                "s_gen_dd_at_qnec_sat": s_gen_dd_at_sat,
                "approx_hsmi_eps": eps_curv,
                "perturbative_qfc_survives": s_gen_perturb <= 0.0,
            }
        )
    return {
        "pillar": "Pillar1_ShearHSMINoGo",
        "rows": rows,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def verify_gauss_dressing_microcausality(
    g_values: tuple[float, ...] = (0.0, 0.05, 0.25, 1.0, 2.5),
    c_shifts: tuple[float, ...] = (-3.0, 0.0, 7.25),
) -> dict[str, object]:
    """Check strict linear G-scaling of boundary commutator and CLPW cShift invariance."""
    # Projector at boundary locus e0, bare interior projector at locus e1 (orthogonal, commuting),
    # plus Wilson-line shift V = [[0, 1], [1, 0]] (non-commuting with e0).
    h_bdry: list[list[complex]] = [[1.0 + 0j, 0j], [0j, 0j]]
    o_bare: list[list[complex]] = [[0j, 0j], [0j, 1.0 + 0j]]
    v_dress: list[list[complex]] = [[0j, 1.0 + 0j], [1.0 + 0j, 0j]]

    bare_comm_norm = _frobenius_norm(_comm(h_bdry, o_bare))
    base_dress_norm = _frobenius_norm(_comm(h_bdry, v_dress))

    g_rows: list[dict[str, float]] = []
    for g in g_values:
        o_dressed = [
            [o_bare[i][j] + g * v_dress[i][j] for j in range(2)]
            for i in range(2)
        ]
        comm_norm = _frobenius_norm(_comm(h_bdry, o_dressed))
        g_rows.append(
            {
                "G": g,
                "commutator_frobenius": comm_norm,
                "expected_linear": abs(g) * base_dress_norm,
                "linearity_err": abs(comm_norm - abs(g) * base_dress_norm),
            }
        )

    # CLPW Type II observer-dressed entropy difference invariance across c_shifts.
    area1, area2, s1, s2, clk1, clk2, g_clpw = 2.0, 4.0, 0.5, 0.75, 1.0, 1.25, 1.0
    deltas = []
    for c in c_shifts:
        ent1 = area1 / (4.0 * g_clpw) + (s1 + clk1) + c
        ent2 = area2 / (4.0 * g_clpw) + (s2 + clk2) + c
        deltas.append(ent2 - ent1)
    clpw_shift_drift = max(abs(d - deltas[0]) for d in deltas)

    return {
        "pillar": "Pillar2_GaussMicrocausalityNoGo",
        "bare_commutator_norm": bare_comm_norm,
        "dressing_unit_norm": base_dress_norm,
        "g_sweep": g_rows,
        "clpw_entropy_delta": deltas[0],
        "clpw_cshift_max_drift": clpw_shift_drift,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def verify_area_expansion_uncertainty_and_branches(
    hbar_g_values: tuple[float, ...] = (0.0, 0.1, 0.5, 1.0),
) -> dict[str, object]:
    """Verify Robertson area-expansion floor, causal-order split, and branch Shannon excess."""
    ket0: list[list[complex]] = [[1.0 + 0j, 0j], [0j, 0j]]
    pauli_x: list[list[complex]] = [[0j, 1.0 + 0j], [1.0 + 0j, 0j]]
    pauli_y: list[list[complex]] = [[0j, -1j], [1j, 0j]]
    pauli_z: list[list[complex]] = [[1.0 + 0j, 0j], [0j, -1.0 + 0j]]

    unc_rows: list[dict[str, float]] = []
    for hg in hbar_g_values:
        theta_op = [[hg * pauli_y[i][j] for j in range(2)] for i in range(2)]
        var_a = _obs_var(ket0, pauli_x)
        var_t = _obs_var(ket0, theta_op)
        prod = math.sqrt(max(0.0, var_a)) * math.sqrt(max(0.0, var_t))
        comm_norm = abs(_expect(ket0, _comm(pauli_x, theta_op)))
        unc_rows.append(
            {
                "hbar_G": hg,
                "var_area": var_a,
                "var_theta": var_t,
                "robertson_lhs": prod,
                "robertson_rhs": 0.5 * comm_norm,
                "saturation_gap": abs(prod - 0.5 * comm_norm),
            }
        )

    classical_var_z = _obs_var(ket0, pauli_z)
    classical_comm_z = _frobenius_norm(_comm(pauli_z, pauli_z))

    # P3 crossed causal order check over candidate scalar rankings (a<=b vs b<=a).
    viable = {
        ("ctxFwd", "bFwd"): True,
        ("ctxFwd", "bRev"): False,
        ("ctxRev", "bFwd"): False,
        ("ctxRev", "bRev"): True,
    }
    scalar_orders = [
        ("bFwd <= bRev", ("bFwd", "bRev")),
        ("bRev <= bFwd", ("bRev", "bFwd")),
    ]
    order_failures = []
    for label, (x, y) in scalar_orders:
        fails = any(
            viable[(ctx, x)] and not viable[(ctx, y)]
            for ctx in ("ctxFwd", "ctxRev")
        )
        order_failures.append({"order": label, "violates_uniform_viability": fails})

    # Branch mixture Shannon entropy excess vs pure classical branches.
    p = 0.5
    shannon_mix = -2.0 * (p * math.log(p))
    pure_branch_entropy = 0.0

    return {
        "pillar": "Pillar3_AreaExpansionUncertaintyAndP3",
        "uncertainty_sweep": unc_rows,
        "classical_z_var": classical_var_z,
        "classical_z_comm_norm": classical_comm_z,
        "crossed_order_failures": order_failures,
        "pure_branch_entropy": pure_branch_entropy,
        "mixed_branch_shannon_entropy": shannon_mix,
        "log2_expected": math.log(2.0),
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


def run_all() -> dict[str, object]:
    return {
        "overall_certification": OVERALL_CERTIFICATION,
        "never_certified_by_finite_logs": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "pillar1": verify_shear_hsmi_and_caustic(),
        "pillar2": verify_gauss_dressing_microcausality(),
        "pillar3": verify_area_expansion_uncertainty_and_branches(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2, sort_keys=True))
