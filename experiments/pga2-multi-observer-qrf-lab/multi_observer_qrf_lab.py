#!/usr/bin/env python3
"""PGA2 Route 3B Numerical Lab: Multi-Observer QRF Gluing & Gravitational Dressing.

Pure Python standard library (`-B -O -W error` safe, zero third-party packages,
zero bare `assert` statements, zero absolute user home paths).

Simulates 3 observers (A, B, C) with finite-dimensional quantum reference frame (QRF)
clocks + Gauss-law boundary dressing parameterized by Newton's constant `G` and
triangle holonomy flux `Phi_ABC`:
1. Pillar 1 (`run_triangle_holonomy_sweep`): Triangle holonomy gluing defect
   `||U_CA U_BC U_AB - I||_op` across perturbative and strong-coupling `(G, Phi_ABC)`
   grids, plus Gauss-law boundary–interior commutator scaling `||[H_bdry, O_dressed(G)]||_F`.
2. Pillar 2 (`run_cech_cocycle_gluing_probe`): Frustrated 3-observer Z2 Cech 1-cocycle
   gluing obstruction (pairwise consistent yet globally frustrated) vs. flat `G = 0`
   exact recovery, plus quantum state triangle loop transport trace distance.
3. Pillar 3 (`run_causal_order_entropy_and_anti_ranking`): Superposed causal-order
   branch `ln 2` mixture entropy excess, coherent control trace-out reduction,
   `P3` crossed-relations anti-ranking witness, and 3-observer Condorcet cycle.
4. Pillar 4 (`run_eps_qrf_corridor_and_nonabelian_probe`): Exact vs. approximate
   `eps_QRF` relational gluing corridor across `(G, Phi_ABC, d_clock)`, plus
   non-abelian edge-generator flux-cancellation test (`phi_AB + phi_BC + phi_CA = 0`).
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import qrf_linalg as la  # noqa: E402

NEVER_CERTIFIED_BY_FINITE_LOGS = True
OVERALL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def _pauli_matrices() -> tuple[la.ComplexMatrix, la.ComplexMatrix, la.ComplexMatrix, la.ComplexMatrix]:
    eye2 = la.mat_eye(2)
    sx = [[0.0j, 1.0 + 0.0j], [1.0 + 0.0j, 0.0j]]
    sy = [[0.0j, -1.0j], [1.0j, 0.0j]]
    sz = [[1.0 + 0.0j, 0.0j], [0.0j, -1.0 + 0.0j]]
    return eye2, sx, sy, sz


def _clock_operators(d_clock: int) -> tuple[la.ComplexMatrix, la.ComplexMatrix, la.ComplexMatrix]:
    """Return Hermitian clock Hamiltonian, cyclic cosine-shift, and alternating-parity operator."""
    h_clock = la.mat_zero(d_clock, d_clock)
    shift_sym = la.mat_zero(d_clock, d_clock)
    parity = la.mat_zero(d_clock, d_clock)
    mid = 0.5 * (d_clock - 1)
    for k in range(d_clock):
        h_clock[k][k] = complex(k - mid, 0.0)
        parity[k][k] = complex(1.0 if (k % 2 == 0) else -1.0, 0.0)
        nxt = (k + 1) % d_clock
        shift_sym[k][nxt] += 0.5 + 0.0j
        shift_sym[nxt][k] += 0.5 + 0.0j
    return h_clock, shift_sym, parity


def build_observer_frame_unitaries(
    d_clock: int = 4,
) -> tuple[la.ComplexMatrix, la.ComplexMatrix, la.ComplexMatrix, la.ComplexMatrix]:
    """Build non-diagonal 3-observer QRF trivializations (V_A, V_B, V_C) and flux generator Q."""
    eye2, sx, sy, sz = _pauli_matrices()
    h_clock, shift_sym, parity = _clock_operators(d_clock)

    proj0 = la.mat_zero(d_clock, d_clock)
    proj0[0][0] = 1.0 + 0.0j
    proj1 = la.mat_zero(d_clock, d_clock)
    proj1[1 % d_clock][1 % d_clock] = 1.0 + 0.0j

    gen_a = la.mat_add(la.kron(h_clock, eye2), la.mat_scale(0.35, la.kron(proj0, sx)))
    gen_b = la.mat_add(la.kron(h_clock, eye2), la.mat_scale(0.35, la.kron(shift_sym, sz)))
    gen_c = la.mat_add(la.kron(h_clock, eye2), la.mat_scale(0.35, la.kron(proj1, sy)))

    v_a = la.expm_hermitian(gen_a, 1.0)
    v_b = la.expm_hermitian(gen_b, 1.0)
    v_c = la.expm_hermitian(gen_c, 1.0)

    # Symmetric +/-1 spectrum flux generator => ||Q||_op = 1.0
    q_flux = la.kron(parity, sz)
    return v_a, v_b, v_c, q_flux


def evaluate_triangle_holonomy(
    g_newton: float,
    phi_abc: float,
    d_clock: int = 4,
    edge_fractions: tuple[float, float, float] = (0.3, 0.5, 0.2),
) -> dict[str, float]:
    """Compute U_AB, U_BC, U_CA and triangle holonomy defect ||U_CA U_BC U_AB - I||_op."""
    v_a, v_b, v_c, q_flux = build_observer_frame_unitaries(d_clock=d_clock)
    dim = d_clock * 2
    eye = la.mat_eye(dim)

    phi_ab = edge_fractions[0] * phi_abc
    phi_bc = edge_fractions[1] * phi_abc
    phi_ca = edge_fractions[2] * phi_abc

    u_ab = la.mat_mul(v_b, la.mat_mul(la.expm_hermitian(q_flux, g_newton * phi_ab), la.mat_dag(v_a)))
    u_bc = la.mat_mul(v_c, la.mat_mul(la.expm_hermitian(q_flux, g_newton * phi_bc), la.mat_dag(v_b)))
    u_ca = la.mat_mul(v_a, la.mat_mul(la.expm_hermitian(q_flux, g_newton * phi_ca), la.mat_dag(v_c)))

    u_loop = la.mat_mul(u_ca, la.mat_mul(u_bc, u_ab))
    defect_op = la.operator_norm(la.mat_sub(u_loop, eye))
    defect_frob = la.frobenius_norm(la.mat_sub(u_loop, eye))
    unitarity_err = max(
        la.frobenius_norm(la.mat_sub(la.mat_mul(la.mat_dag(u), u), eye))
        for u in (u_ab, u_bc, u_ca)
    )
    g_phi = abs(g_newton * phi_abc)
    ratio = defect_op / g_phi if g_phi > 1e-15 else 0.0
    analytic_exact = 2.0 * abs(math.sin(0.5 * g_newton * phi_abc))

    return {
        "g_newton": g_newton,
        "phi_abc": phi_abc,
        "abs_g_phi": g_phi,
        "d_clock": float(d_clock),
        "defect_op": defect_op,
        "defect_frob": defect_frob,
        "analytic_op_exact": analytic_exact,
        "ratio_to_g_phi": ratio,
        "unitarity_err": unitarity_err,
    }


def measure_gauss_dressing_commutator(g_newton: float, d_clock: int = 4) -> dict[str, float]:
    """Measure ||[H_bdry, O_dressed(G)]||_F showing vanishing iff G = 0."""
    eye2, sx, _, sz = _pauli_matrices()
    proj0_c = la.mat_zero(d_clock, d_clock)
    proj0_c[0][0] = 1.0 + 0.0j
    proj1_c = la.mat_zero(d_clock, d_clock)
    proj1_c[1 % d_clock][1 % d_clock] = 1.0 + 0.0j

    h_bdry = la.kron(proj0_c, sz)
    o_bare = la.kron(proj1_c, sz)
    _, shift_sym, _ = _clock_operators(d_clock)
    wilson_tail = la.kron(shift_sym, sx)
    o_dressed = la.mat_add(o_bare, la.mat_scale(g_newton, wilson_tail))
    comm = la.mat_comm(h_bdry, o_dressed)
    return {
        "g_newton": g_newton,
        "commutator_frob": la.frobenius_norm(comm),
        "commutator_op": la.operator_norm(comm),
    }


def run_triangle_holonomy_sweep() -> dict[str, Any]:
    """Pillar 1: Perturbative linear scaling, flat G=0 recovery, and strong-coupling saturation."""
    pert_g = (0.0, 0.01, 0.05, 0.1, 0.2)
    pert_phi = (0.0, 0.1, 0.5, 1.0)
    perturbative_rows: list[dict[str, float]] = []
    for g in pert_g:
        for phi in pert_phi:
            perturbative_rows.append(evaluate_triangle_holonomy(g, phi, d_clock=4))

    flat_defects = [
        row["defect_op"] for row in perturbative_rows if row["g_newton"] == 0.0 or row["phi_abc"] == 0.0
    ]
    nonzero_pert_ratios = [
        row["ratio_to_g_phi"]
        for row in perturbative_rows
        if row["abs_g_phi"] > 0.0 and row["abs_g_phi"] <= 0.2 + 1e-12
    ]

    strong_g = (0.05, 0.25, 1.0, 2.5)
    strong_phi = (0.5, 1.0, 2.0)
    strong_rows: list[dict[str, float]] = []
    for g in strong_g:
        for phi in strong_phi:
            strong_rows.append(evaluate_triangle_holonomy(g, phi, d_clock=4))
    strong_ratios = [row["ratio_to_g_phi"] for row in strong_rows]

    comm_rows = [measure_gauss_dressing_commutator(g, d_clock=4) for g in (0.0, 0.05, 0.25, 1.0, 2.5)]

    return {
        "pillar": "Pillar1_TriangleHolonomyAndGaussDressing",
        "perturbative_rows": perturbative_rows,
        "strong_coupling_rows": strong_rows,
        "gauss_commutator_rows": comm_rows,
        "max_flat_defect": max(flat_defects),
        "min_perturbative_ratio": min(nonzero_pert_ratios),
        "max_perturbative_ratio": max(nonzero_pert_ratios),
        "min_strong_ratio": min(strong_ratios),
        "max_strong_defect_op": max(row["defect_op"] for row in strong_rows),
        "max_unitarity_err": max(
            row["unitarity_err"] for row in perturbative_rows + strong_rows
        ),
    }


def _solve_z2_cocycle(twists: tuple[int, int, int]) -> dict[str, Any]:
    """Exhaustively test all 8 Z2 gauge sections and all 3 pairwise-edge subsets."""
    c_ab, c_bc, c_ca = twists
    edge_names = ("AB", "BC", "CA")

    def edge_ok(ga: int, gb: int, gc: int) -> tuple[bool, bool, bool]:
        return (
            ((gb ^ ga) == c_ab),
            ((gc ^ gb) == c_bc),
            ((ga ^ gc) == c_ca),
        )

    global_sections: list[tuple[int, int, int]] = []
    max_satisfied = 0
    pair_consistent = [False, False, False]  # {AB, BC}, {BC, CA}, {CA, AB}

    for ga in (0, 1):
        for gb in (0, 1):
            for gc in (0, 1):
                ok_ab, ok_bc, ok_ca = edge_ok(ga, gb, gc)
                sat = int(ok_ab) + int(ok_bc) + int(ok_ca)
                if sat > max_satisfied:
                    max_satisfied = sat
                if sat == 3:
                    global_sections.append((ga, gb, gc))
                if ok_ab and ok_bc:
                    pair_consistent[0] = True
                if ok_bc and ok_ca:
                    pair_consistent[1] = True
                if ok_ca and ok_ab:
                    pair_consistent[2] = True

    return {
        "twists": {"c_AB": c_ab, "c_BC": c_bc, "c_CA": c_ca},
        "cocycle_parity": (c_ab ^ c_bc ^ c_ca),
        "edge_names": list(edge_names),
        "pairwise_consistent_pairs": {
            "AB_BC": pair_consistent[0],
            "BC_CA": pair_consistent[1],
            "CA_AB": pair_consistent[2],
        },
        "all_pairs_locally_consistent": all(pair_consistent),
        "global_section_count": len(global_sections),
        "global_sections": [list(s) for s in global_sections],
        "max_satisfied_edges": max_satisfied,
    }


def _pure_state_density(vec: list[complex]) -> la.ComplexMatrix:
    norm = math.sqrt(sum((v.real * v.real + v.imag * v.imag) for v in vec))
    unit = [v / norm for v in vec]
    dim = len(unit)
    return [[unit[i] * unit[j].conjugate() for j in range(dim)] for i in range(dim)]


def run_cech_cocycle_gluing_probe() -> dict[str, Any]:
    """Pillar 2: Frustrated 3-observer Z2 Cech 1-cocycle vs. flat recovery & loop transport."""
    flat_z2 = _solve_z2_cocycle((1, 1, 0))
    frustrated_z2 = _solve_z2_cocycle((1, 1, 1))

    d_clock = 4
    v_a, v_b, v_c, q_flux = build_observer_frame_unitaries(d_clock=d_clock)
    # Initial observer-A relational probe state non-commuting with V_A Q V_A^dag
    dim = d_clock * 2
    psi0 = [complex(1.0 / math.sqrt(dim), 0.0) for _ in range(dim)]
    # Break uniform symmetry across clock and qubit
    psi0[0] = 0.6 + 0.2j
    psi0[1] = -0.3 + 0.5j
    psi0[3] = 0.4 - 0.1j
    rho0 = _pure_state_density(psi0)

    def loop_transport_distance(g_newton: float, phi_abc: float) -> float:
        u_ab = la.mat_mul(v_b, la.mat_mul(la.expm_hermitian(q_flux, 0.3 * g_newton * phi_abc), la.mat_dag(v_a)))
        u_bc = la.mat_mul(v_c, la.mat_mul(la.expm_hermitian(q_flux, 0.5 * g_newton * phi_abc), la.mat_dag(v_b)))
        u_ca = la.mat_mul(v_a, la.mat_mul(la.expm_hermitian(q_flux, 0.2 * g_newton * phi_abc), la.mat_dag(v_c)))
        u_loop = la.mat_mul(u_ca, la.mat_mul(u_bc, u_ab))
        rho_loop = la.mat_mul(u_loop, la.mat_mul(rho0, la.mat_dag(u_loop)))
        return la.trace_distance(rho_loop, rho0)

    flat_loop_dist = loop_transport_distance(0.0, 1.0)
    twisted_loop_dist = loop_transport_distance(1.0, math.pi / 2.0)

    return {
        "pillar": "Pillar2_CechCocycleGluingObstruction",
        "flat_z2_cocycle": flat_z2,
        "frustrated_z2_cocycle": frustrated_z2,
        "flat_loop_trace_dist": flat_loop_dist,
        "twisted_loop_trace_dist": twisted_loop_dist,
    }


def run_causal_order_entropy_and_anti_ranking() -> dict[str, Any]:
    """Pillar 3: Superposed causal-order ln(2) entropy excess & P3 anti-ranking witness."""
    _, sx, sy, sz = _pauli_matrices()
    u_a = la.expm_hermitian(sx, 0.7)
    u_b = la.expm_hermitian(la.mat_add(la.mat_scale(0.6, sy), la.mat_scale(0.8, sz)), 0.9)

    ket0 = [1.0 + 0.0j, 0.0j]

    def apply_vec(mat: la.ComplexMatrix, vec: list[complex]) -> list[complex]:
        return [sum(mat[r][c] * vec[c] for c in range(len(vec))) for r in range(len(mat))]

    psi_fwd = apply_vec(la.mat_mul(u_b, u_a), ket0)
    psi_rev = apply_vec(la.mat_mul(u_a, u_b), ket0)
    branch_overlap = abs(sum(psi_fwd[i].conjugate() * psi_rev[i] for i in range(2)))

    # Orthogonal flag-tagged branch states on H_ctrl (2) x H_sys (2)
    full_fwd = [psi_fwd[0], psi_fwd[1], 0.0j, 0.0j]
    full_rev = [0.0j, 0.0j, psi_rev[0], psi_rev[1]]
    rho_fwd = _pure_state_density(full_fwd)
    rho_rev = _pure_state_density(full_rev)
    rho_mix = la.mat_add(la.mat_scale(0.5, rho_fwd), la.mat_scale(0.5, rho_rev))

    s_fwd = la.von_neumann_entropy(rho_fwd)
    s_rev = la.von_neumann_entropy(rho_rev)
    s_mix = la.von_neumann_entropy(rho_mix)
    delta_s_branch = s_mix - 0.5 * (s_fwd + s_rev)

    # Coherent superposition |Psi> = (|0>|psi_fwd> + |1>|psi_rev>)/sqrt(2), trace out ctrl
    psi_super = [full_fwd[i] / math.sqrt(2.0) + full_rev[i] / math.sqrt(2.0) for i in range(4)]
    rho_super = _pure_state_density(psi_super)
    rho_sys_reduced = la.partial_trace(rho_super, dim_a=2, dim_b=2, keep="B")
    s_sys_reduced = la.von_neumann_entropy(rho_sys_reduced)

    # P3 crossed-relations anti-ranking witness on {b_fwd, b_rev}
    live = {
        "ctx_A": {"b_fwd": True, "b_rev": False},
        "ctx_B": {"b_fwd": False, "b_rev": True},
    }
    total_preorders = [
        ("b_fwd_le_b_rev", {("b_fwd", "b_fwd"), ("b_rev", "b_rev"), ("b_fwd", "b_rev")}),
        ("b_rev_le_b_fwd", {("b_fwd", "b_fwd"), ("b_rev", "b_rev"), ("b_rev", "b_fwd")}),
        (
            "indifferent",
            {("b_fwd", "b_fwd"), ("b_rev", "b_rev"), ("b_fwd", "b_rev"), ("b_rev", "b_fwd")},
        ),
    ]
    valid_preorders: list[str] = []
    for name, rel in total_preorders:
        ok = True
        for x, y in rel:
            for ctx in ("ctx_A", "ctx_B"):
                if live[ctx][x] and not live[ctx][y]:
                    ok = False
        if ok:
            valid_preorders.append(name)

    # 3-observer Condorcet causal-precedence cycle (A < B in ctx1, B < C in ctx2, C < A in ctx3)
    observer_orders = [
        ("obs_1", ("A", "B", "C")),
        ("obs_2", ("B", "C", "A")),
        ("obs_3", ("C", "A", "B")),
    ]
    pair_votes: dict[tuple[str, str], int] = {}
    for x in ("A", "B", "C"):
        for y in ("A", "B", "C"):
            if x != y:
                pair_votes[(x, y)] = sum(1 for _, ord_t in observer_orders if ord_t.index(x) < ord_t.index(y))
    condorcet_cycle = (
        pair_votes[("A", "B")] > pair_votes[("B", "A")]
        and pair_votes[("B", "C")] > pair_votes[("C", "B")]
        and pair_votes[("C", "A")] > pair_votes[("A", "C")]
    )

    return {
        "pillar": "Pillar3_CausalOrderEntropyAndAntiRanking",
        "branch_overlap": branch_overlap,
        "s_fwd": s_fwd,
        "s_rev": s_rev,
        "s_mix": s_mix,
        "delta_s_branch": delta_s_branch,
        "ln2": math.log(2.0),
        "abs_err_ln2": abs(delta_s_branch - math.log(2.0)),
        "s_sys_reduced_overlap": s_sys_reduced,
        "valid_total_preorders_crossed": len(valid_preorders),
        "total_preorders_tested": len(total_preorders),
        "condorcet_cycle_exists": condorcet_cycle,
        "pair_votes": {f"{k[0]}_before_{k[1]}": v for k, v in pair_votes.items()},
    }


def run_eps_qrf_corridor_and_nonabelian_probe() -> dict[str, Any]:
    """Pillar 4: Exact vs. approx eps_QRF gluing corridor & non-abelian flux-cancellation probe."""
    eps_qrf = 0.25
    g_vals = (0.0, 0.02, 0.1, 0.5)
    phi_vals = (0.0, 0.25, 1.0)
    d_vals = (3, 6, 12)

    corridor_rows: list[dict[str, Any]] = []
    for d_clock in d_vals:
        delta_clock = math.pi / (4.0 * d_clock)
        for g in g_vals:
            for phi in phi_vals:
                hol = evaluate_triangle_holonomy(g, phi, d_clock=d_clock)
                total_defect = hol["defect_op"] + delta_clock
                exact_ok = hol["defect_op"] <= 1e-12
                approx_ok = total_defect <= eps_qrf + 1e-12
                corridor_rows.append(
                    {
                        "d_clock": d_clock,
                        "g_newton": g,
                        "phi_abc": phi,
                        "defect_op": hol["defect_op"],
                        "delta_clock": delta_clock,
                        "total_defect": total_defect,
                        "exact_ok": exact_ok,
                        "approx_ok": approx_ok,
                    }
                )

    nonzero_rows = [r for r in corridor_rows if r["g_newton"] * r["phi_abc"] > 0.0]
    exact_nonzero_survival = sum(1 for r in nonzero_rows if r["exact_ok"]) / len(nonzero_rows)
    approx_nonzero_survival = sum(1 for r in nonzero_rows if r["approx_ok"]) / len(nonzero_rows)

    survival_by_d: dict[str, float] = {}
    for d_clock in d_vals:
        sub = [r for r in corridor_rows if r["d_clock"] == d_clock]
        survival_by_d[str(d_clock)] = sum(1 for r in sub if r["approx_ok"]) / len(sub)

    # Non-abelian flux-cancellation test: phi_AB + phi_BC + phi_CA = 0 with non-commuting Q edges
    eye2, sx, sy, sz = _pauli_matrices()
    eye_clock = la.mat_eye(4)
    q_ab = la.kron(eye_clock, sx)
    q_bc = la.kron(eye_clock, sy)
    q_ca = la.kron(eye_clock, sz)
    v_a, v_b, v_c, _ = build_observer_frame_unitaries(d_clock=4)
    eye8 = la.mat_eye(8)
    phi_ab, phi_bc, phi_ca = 0.8, 0.6, -1.4

    nonabelian_rows: list[dict[str, float]] = []
    for g in (0.0, 0.05, 0.2, 0.5):
        u_ab = la.mat_mul(v_b, la.mat_mul(la.expm_hermitian(q_ab, g * phi_ab), la.mat_dag(v_a)))
        u_bc = la.mat_mul(v_c, la.mat_mul(la.expm_hermitian(q_bc, g * phi_bc), la.mat_dag(v_b)))
        u_ca = la.mat_mul(v_a, la.mat_mul(la.expm_hermitian(q_ca, g * phi_ca), la.mat_dag(v_c)))
        u_loop = la.mat_mul(u_ca, la.mat_mul(u_bc, u_ab))
        defect_op = la.operator_norm(la.mat_sub(u_loop, eye8))
        nonabelian_rows.append(
            {
                "g_newton": g,
                "phi_sum": phi_ab + phi_bc + phi_ca,
                "defect_op": defect_op,
            }
        )

    return {
        "pillar": "Pillar4_EpsQRFCorridorAndNonAbelianTest",
        "eps_qrf": eps_qrf,
        "corridor_rows": corridor_rows,
        "exact_nonzero_survival": exact_nonzero_survival,
        "approx_nonzero_survival": approx_nonzero_survival,
        "approx_survival_by_d": survival_by_d,
        "nonabelian_balanced_rows": nonabelian_rows,
        "max_nonabelian_balanced_defect": max(r["defect_op"] for r in nonabelian_rows),
    }


def score_predictions(
    prereg: dict[str, Any],
    p1: dict[str, Any],
    p2: dict[str, Any],
    p3: dict[str, Any],
    p4: dict[str, Any],
) -> tuple[dict[str, str], list[dict[str, Any]]]:
    """Score pre-registered predictions verbatim without softening or dropping defeats."""
    outcomes: dict[str, tuple[bool, dict[str, Any]]] = {
        "P_QRF_1": (
            (
                p1["max_flat_defect"] <= 1e-12
                and p1["min_perturbative_ratio"] >= 0.95
                and p1["max_perturbative_ratio"] <= 1.01
            ),
            {
                "max_flat_defect": p1["max_flat_defect"],
                "min_perturbative_ratio": p1["min_perturbative_ratio"],
                "max_perturbative_ratio": p1["max_perturbative_ratio"],
            },
        ),
        "P_QRF_2": (
            (p1["min_strong_ratio"] >= 0.90),
            {
                "min_strong_ratio": p1["min_strong_ratio"],
                "max_strong_defect_op": p1["max_strong_defect_op"],
            },
        ),
        "P_QRF_3": (
            (
                p2["frustrated_z2_cocycle"]["all_pairs_locally_consistent"]
                and p2["frustrated_z2_cocycle"]["global_section_count"] == 0
                and p2["flat_z2_cocycle"]["global_section_count"] == 2
                and p2["flat_loop_trace_dist"] <= 1e-12
                and p2["twisted_loop_trace_dist"] > 0.1
            ),
            {
                "frustrated_all_pairs_consistent": p2["frustrated_z2_cocycle"]["all_pairs_locally_consistent"],
                "frustrated_global_sections": p2["frustrated_z2_cocycle"]["global_section_count"],
                "frustrated_max_satisfied": p2["frustrated_z2_cocycle"]["max_satisfied_edges"],
                "flat_global_sections": p2["flat_z2_cocycle"]["global_section_count"],
                "flat_loop_trace_dist": p2["flat_loop_trace_dist"],
                "twisted_loop_trace_dist": p2["twisted_loop_trace_dist"],
            },
        ),
        "P_QRF_4": (
            (
                p3["abs_err_ln2"] <= 1e-10
                and p3["valid_total_preorders_crossed"] == 0
                and p3["condorcet_cycle_exists"]
            ),
            {
                "delta_s_branch": p3["delta_s_branch"],
                "abs_err_ln2": p3["abs_err_ln2"],
                "valid_total_preorders_crossed": p3["valid_total_preorders_crossed"],
                "condorcet_cycle_exists": p3["condorcet_cycle_exists"],
            },
        ),
        "P_QRF_5": (
            (
                p4["exact_nonzero_survival"] == 0.0
                and p4["approx_nonzero_survival"] >= 0.25
                and p4["approx_survival_by_d"]["12"] > p4["approx_survival_by_d"]["3"]
            ),
            {
                "exact_nonzero_survival": p4["exact_nonzero_survival"],
                "approx_nonzero_survival": p4["approx_nonzero_survival"],
                "approx_survival_by_d": p4["approx_survival_by_d"],
            },
        ),
        "P_QRF_6": (
            (p4["max_nonabelian_balanced_defect"] <= 1e-6),
            {
                "max_nonabelian_balanced_defect": p4["max_nonabelian_balanced_defect"],
                "nonabelian_balanced_rows": p4["nonabelian_balanced_rows"],
            },
        ),
    }

    verdicts: dict[str, str] = {}
    scored_list: list[dict[str, Any]] = []
    for pred in prereg["predictions"]:
        pid = pred["id"]
        passed, observed = outcomes[pid]
        verdict = "SUPPORTED" if passed else "DEFEATED"
        verdicts[pid] = verdict
        scored_list.append(
            {
                "id": pid,
                "pillar": pred["pillar"],
                "verdict": verdict,
                "claim": pred["claim"],
                "success_criterion": pred["success_criterion"],
                "defeater": pred["defeater"],
                "observed": observed,
            }
        )
    return verdicts, scored_list


def build_results_markdown(results: dict[str, Any]) -> str:
    lines = [
        "# PGA2 Route 3B Results: Multi-Observer QRF Gluing & Gravitational Dressing Lab",
        "",
        f"- **Pre-registration SHA-256:** `{results['preregistered_predictions_sha256']}`",
        f"- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = {results['NEVER_CERTIFIED_BY_FINITE_LOGS']}`",
        (
            f"- **Scoreboard:** `{results['supported_count']}` SUPPORTED / "
            f"`{results['defeated_count']}` DEFEATED (defeats preserved verbatim per Rule 2)"
        ),
        "",
        "## Pre-Registered Verdicts",
        "",
        "| ID | Pillar | Verdict | Claim & Observed Outcome |",
        "|---|---|---|---|",
    ]
    for item in results["scored_predictions"]:
        lines.append(
            f"| `{item['id']}` | `{item['pillar']}` | **{item['verdict']}** | {item['claim']} |"
        )
    p1 = results["pillar_1_triangle_holonomy"]
    p2 = results["pillar_2_cech_cocycle"]
    p3 = results["pillar_3_causal_order_entropy"]
    p4 = results["pillar_4_eps_qrf_corridor"]
    lines.extend(
        [
            "",
            "## Key Empirical Findings (Including Honest Defeats)",
            "",
            (
                f"1. **Triangle Holonomy & Gauss Dressing (`P_QRF_1` {results['verdicts']['P_QRF_1']}, "
                f"`P_QRF_2` {results['verdicts']['P_QRF_2']}):** "
                f"Flat `(G=0 or Phi=0)` holonomy defect vanishes to `{p1['max_flat_defect']:.2e}` "
                f"(unitarity error `{p1['max_unitarity_err']:.2e}`), perturbative ratio `D_hol / |G*Phi|` "
                f"stays in `[{p1['min_perturbative_ratio']:.6f}, {p1['max_perturbative_ratio']:.6f}]`, "
                f"while strong coupling (`G*Phi <= 5.0`) hits the unitary ceiling `||U-I||_op <= 2` "
                f"(min ratio `{p1['min_strong_ratio']:.6f}` < `0.90`), defeating naive global linear extrapolation."
            ),
            (
                f"2. **Frustrated Čech Cocycle & Quantum Loop Transport (`P_QRF_3` {results['verdicts']['P_QRF_3']}):** "
                f"Odd twist `(1,1,1)` is locally satisfiable on all `3/3` pairwise overlaps yet admits "
                f"`{p2['frustrated_z2_cocycle']['global_section_count']}` global sections (`max={p2['frustrated_z2_cocycle']['max_satisfied_edges']}/3`), "
                f"while flat `(1,1,0)` recovers `{p2['flat_z2_cocycle']['global_section_count']}` global sections; "
                f"quantum loop trace distance jumps from `{p2['flat_loop_trace_dist']:.2e}` (`G=0`) to `{p2['twisted_loop_trace_dist']:.6f}` (`G*Phi = pi/2`)."
            ),
            (
                f"3. **Superposed Causal-Order `ln 2` Excess & `P3` Anti-Ranking (`P_QRF_4` {results['verdicts']['P_QRF_4']}):** "
                f"Orthogonal causal-order mixture yields `delta_S_branch = {p3['delta_s_branch']:.12f}` "
                f"(error `{p3['abs_err_ln2']:.2e}` from `ln 2`), reduced overlapping system entropy `{p3['s_sys_reduced_overlap']:.6f}`, "
                f"`{p3['valid_total_preorders_crossed']}/{p3['total_preorders_tested']}` total preorders survive crossed relations, "
                f"and 3-observer Condorcet cycle exists (`{p3['condorcet_cycle_exists']}`)."
            ),
            (
                f"4. **Approximate `eps_QRF` Corridor & Non-Abelian Cancellation (`P_QRF_5` {results['verdicts']['P_QRF_5']}, "
                f"`P_QRF_6` {results['verdicts']['P_QRF_6']}):** "
                f"Exact gluing survives on `{p4['exact_nonzero_survival']:.3f}` of nonzero `G*Phi` points, while "
                f"`eps_QRF = {p4['eps_qrf']}` survives on `{p4['approx_nonzero_survival']:.4f}` overall "
                f"(by clock dimension `d=3: {p4['approx_survival_by_d']['3']:.4f}`, `d=6: {p4['approx_survival_by_d']['6']:.4f}`, "
                f"`d=12: {p4['approx_survival_by_d']['12']:.4f}`); "
                f"under non-commuting edge generators `(sx, sy, sz)` with `phi_sum = 0`, directional + BCH non-abelian holonomy reaches "
                f"`max D_hol = {p4['max_nonabelian_balanced_defect']:.6f}` > `1e-6`, defeating scalar flux-balance sufficiency."
            ),
            "",
            "## Reproduction (`-B -O -W error`)",
            "",
            "```bash",
            "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/pga2-multi-observer-qrf-lab -v",
            "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/pga2-multi-observer-qrf-lab/multi_observer_qrf_lab.py --write",
            "```",
            "",
        ]
    )
    return "\n".join(lines)


def run_all(write_outputs: bool = False) -> dict[str, Any]:
    prereg_path = HERE / "preregistered_predictions.json"
    prereg_bytes = prereg_path.read_bytes()
    prereg_sha256 = hashlib.sha256(prereg_bytes).hexdigest()
    prereg = json.loads(prereg_bytes.decode("utf-8"))

    p1 = run_triangle_holonomy_sweep()
    p2 = run_cech_cocycle_gluing_probe()
    p3 = run_causal_order_entropy_and_anti_ranking()
    p4 = run_eps_qrf_corridor_and_nonabelian_probe()

    verdicts, scored_list = score_predictions(prereg, p1, p2, p3, p4)
    supported_count = sum(1 for v in verdicts.values() if v == "SUPPORTED")
    defeated_count = sum(1 for v in verdicts.values() if v == "DEFEATED")

    results: dict[str, Any] = {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "overall_certification": OVERALL_CERTIFICATION,
        "preregistered_predictions_sha256": prereg_sha256,
        "verdicts": verdicts,
        "supported_count": supported_count,
        "defeated_count": defeated_count,
        "scored_predictions": scored_list,
        "pillar_1_triangle_holonomy": p1,
        "pillar_2_cech_cocycle": p2,
        "pillar_3_causal_order_entropy": p3,
        "pillar_4_eps_qrf_corridor": p4,
    }

    if write_outputs:
        (HERE / "RESULTS.json").write_text(
            json.dumps(results, indent=2) + "\n", encoding="utf-8"
        )
        (HERE / "RESULTS.md").write_text(
            build_results_markdown(results), encoding="utf-8"
        )

    return results


def main() -> int:
    write_outputs = "--write" in sys.argv[1:]
    res = run_all(write_outputs=write_outputs)
    print(
        json.dumps(
            {
                "NEVER_CERTIFIED_BY_FINITE_LOGS": res["NEVER_CERTIFIED_BY_FINITE_LOGS"],
                "preregistered_predictions_sha256": res["preregistered_predictions_sha256"],
                "verdicts": res["verdicts"],
                "supported_count": res["supported_count"],
                "defeated_count": res["defeated_count"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
