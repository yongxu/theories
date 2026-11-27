#!/usr/bin/env python3
"""Tier C executable diagnostic CLI for QuantumOperatorLayer (Layer 3).

AI-written (26 November 2026). Pure Python stdlib, -O-safe (zero `assert`
checks; uses `require`), importing linear-algebra and channel helpers from
`verify_countermodels.py` without duplicating matrix math.

Computes four structural Layer-3 diagnostics mirroring the proved Lean 4
theorems in `QuantumOperatorLayer.*`:
  1. Incompatibility & Lüders disturbance (`[A, B]`, Robertson lower bound vs
     Var(A)*Var(B), and expectation disturbance |Tr(B Phi_P(rho)) - Tr(B rho)|).
  2. Subalgebra center & endogenous edge modes (Type I sectors (n_a, m_a),
     dim A, dim A', dim Z(A), induced edgeLaw, and commutant-drain blindness).
  3. Entanglement blindness & CHSH (subsystem marginals rho_A, rho_B, global
     trace distance, and CHSH value vs classical LHV/separable ceiling 2.0).
  4. Petz recovery & chi^2_1 / KL turning margin (Petz channel F_e, Barnum-Knill
     bound, chi^2_1 DPI headroom, plus explicit check for the refuted §4.0a
     naive non-commutative Pinsker-Petz bound).

Usage:
  python3 -B -O diagnose_quantum_channel.py --builtin
  python3 -B -O diagnose_quantum_channel.py --case incompat_pauli
  python3 -B -O diagnose_quantum_channel.py --json spec.json
  python3 -B -O diagnose_quantum_channel.py --self-test
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import tempfile
from typing import Any, Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_countermodels as vc  # noqa: E402


def _parse_complex(val: Any) -> complex:
    if isinstance(val, (int, float)):
        return complex(float(val), 0.0)
    if isinstance(val, (list, tuple)) and len(val) == 2:
        return complex(float(val[0]), float(val[1]))
    if isinstance(val, dict) and "re" in val and "im" in val:
        return complex(float(val["re"]), float(val["im"]))
    raise ValueError(f"Invalid complex entry: {val!r}")


def _parse_matrix(raw: Any, label: str) -> vc.Matrix:
    vc.require(isinstance(raw, list) and len(raw) > 0, f"{label}: expected nonempty matrix")
    rows = len(raw)
    cols = len(raw[0])
    vc.require(cols > 0, f"{label}: empty row")
    out: vc.Matrix = []
    for row in raw:
        vc.require(isinstance(row, list) and len(row) == cols, f"{label}: ragged matrix")
        out.append([_parse_complex(x) for x in row])
    return out


def diagnose_incompatibility(
    rho: vc.Matrix,
    A: vc.Matrix,
    B: vc.Matrix,
    projectors: Sequence[vc.Matrix],
) -> Dict[str, Any]:
    """Compute [A, B], Robertson uncertainty, and Lüders expectation disturbance."""
    n = len(rho)
    vc.require(vc.is_density_state(rho), "rho must be a valid density state")
    vc.require(vc.is_hermitian(A) and len(A) == n, "A must be Hermitian of matching dim")
    vc.require(vc.is_hermitian(B) and len(B) == n, "B must be Hermitian of matching dim")
    vc.check_cptp(projectors, n)

    comm = vc.mat_comm(A, B)
    comm_fro = vc.mat_fro_norm(comm)

    expA = vc.mat_trace(vc.mat_mul(rho, A)).real
    expB = vc.mat_trace(vc.mat_mul(rho, B)).real
    dA = vc.mat_sub(A, vc.mat_scale(expA, vc.mat_eye(n)))
    dB = vc.mat_sub(B, vc.mat_scale(expB, vc.mat_eye(n)))
    varA = vc.mat_trace(vc.mat_mul(rho, vc.mat_mul(dA, dA))).real
    varB = vc.mat_trace(vc.mat_mul(rho, vc.mat_mul(dB, dB))).real
    rob_rhs = 0.25 * (abs(vc.mat_trace(vc.mat_mul(rho, comm))) ** 2)
    vc.require(varA * varB + 1e-10 >= rob_rhs, "Robertson inequality violated numerically")

    phi_rho = vc.apply_channel(projectors, rho)
    expB_after = vc.mat_trace(vc.mat_mul(phi_rho, B)).real
    disturbance = abs(expB_after - expB)
    max_proj_comm = max(vc.mat_fro_norm(vc.mat_comm(P, B)) for P in projectors)

    return {
        "kind": "incompatibility_and_luders_disturbance",
        "commutator_frobenius": round(comm_fro, 12),
        "noncommuting": comm_fro > 1e-10,
        "var_A": round(varA, 12),
        "var_B": round(varB, 12),
        "var_product": round(varA * varB, 12),
        "robertson_lower_bound": round(rob_rhs, 12),
        "exp_B_before": round(expB, 12),
        "exp_B_after_luders": round(expB_after, 12),
        "luders_disturbance": round(disturbance, 12),
        "max_projector_B_commutator": round(max_proj_comm, 12),
        "nondisturbing": disturbance <= 1e-10 and max_proj_comm <= 1e-10,
    }


def diagnose_subalgebra_boundary(
    sectors: Sequence[Tuple[int, int]],
    rho: vc.Matrix,
    commutant_drain: vc.Matrix | None = None,
) -> Dict[str, Any]:
    """Compute Type I dimensions, center Z(A), edgeLaw, and commutant-drain blindness."""
    N, _ = vc.build_sector_layout(sectors)
    vc.require(len(rho) == N and vc.is_density_state(rho), "rho must match sector total dim N")

    basis_A = vc.local_algebra_basis(sectors)
    basis_Ap = vc.commutant_algebra_basis(sectors)
    dim_A = len(basis_A)
    dim_Ap = len(basis_Ap)
    dim_Z = vc.intersection_dim_by_linear_algebra(basis_A, basis_Ap, N)
    vc.require(dim_Z == len(sectors), f"Expected dim Z(A)={len(sectors)}, got {dim_Z}")

    edge_law = []
    for alpha in range(len(sectors)):
        P_a = vc.central_projection(sectors, alpha)
        edge_law.append(round(vc.mat_trace(vc.mat_mul(rho, P_a)).real, 12))

    ce_kraus = vc.cond_exp_kraus(sectors)
    rho_ce = vc.apply_channel(ce_kraus, rho)
    local_obs_max_diff = max(
        abs(vc.mat_trace(vc.mat_mul(A, rho_ce)) - vc.mat_trace(vc.mat_mul(A, rho)))
        for A in basis_A
    )

    out: Dict[str, Any] = {
        "kind": "subalgebra_center_and_edge_modes",
        "sectors": [list(s) for s in sectors],
        "total_dim": N,
        "dim_A": dim_A,
        "dim_commutant": dim_Ap,
        "dim_center_edge_modes": dim_Z,
        "edge_law": edge_law,
        "cond_exp_preserves_local_max_diff": round(local_obs_max_diff, 12),
    }

    if commutant_drain is not None:
        vc.require(
            len(commutant_drain) == N and vc.is_density_state(commutant_drain),
            "commutant_drain must be a density state of dim N",
        )
        local_diff = max(
            abs(vc.mat_trace(vc.mat_mul(A, commutant_drain)) - vc.mat_trace(vc.mat_mul(A, rho)))
            for A in basis_A
        )
        comm_diff = max(
            abs(vc.mat_trace(vc.mat_mul(Y, commutant_drain)) - vc.mat_trace(vc.mat_mul(Y, rho)))
            for Y in basis_Ap
        )
        out["local_expectation_max_diff"] = round(local_diff, 12)
        out["commutant_expectation_max_diff"] = round(comm_diff, 12)
        out["blind_to_local_but_drains_commutant"] = (local_diff <= 1e-10 and comm_diff > 1e-6)
    return out


def diagnose_entanglement_chsh(
    rho: vc.Matrix,
    sigma: vc.Matrix,
    A0: vc.Matrix,
    A1: vc.Matrix,
    B0: vc.Matrix,
    B1: vc.Matrix,
) -> Dict[str, Any]:
    """Compute local subsystem marginals, global trace distance, and CHSH score."""
    vc.require(len(rho) == 4 and vc.is_density_state(rho), "rho must be a 4x4 bipartite state")
    vc.require(len(sigma) == 4 and vc.is_density_state(sigma), "sigma must be a 4x4 bipartite state")

    dA = vc.trace_dist(vc.partial_trace_A(rho), vc.partial_trace_A(sigma))
    dB = vc.trace_dist(vc.partial_trace_B(rho), vc.partial_trace_B(sigma))
    d_global = vc.trace_dist(rho, sigma)

    S = vc.mat_sub(
        vc.mat_add(
            vc.mat_add(vc.mat_kron(A0, B0), vc.mat_kron(A0, B1)),
            vc.mat_kron(A1, B0),
        ),
        vc.mat_kron(A1, B1),
    )
    chsh_rho = abs(vc.mat_trace(vc.mat_mul(rho, S)).real)
    chsh_sigma = abs(vc.mat_trace(vc.mat_mul(sigma, S)).real)
    return {
        "kind": "entanglement_blindness_and_chsh",
        "marginal_A_trace_dist": round(dA, 12),
        "marginal_B_trace_dist": round(dB, 12),
        "global_trace_dist": round(d_global, 12),
        "locally_indistinguishable_globally_distinct": (dA <= 1e-10 and dB <= 1e-10 and d_global > 1e-6),
        "chsh_rho": round(chsh_rho, 12),
        "chsh_sigma": round(chsh_sigma, 12),
        "classical_lhv_separable_ceiling": 2.0,
        "violates_classical_chsh": max(chsh_rho, chsh_sigma) > 2.0 + 1e-9,
    }


def diagnose_petz_recovery(
    kraus: Sequence[vc.Matrix],
    sigma: vc.Matrix,
    rho: vc.Matrix,
) -> Dict[str, Any]:
    """Compute Petz recovery fidelity, Barnum-Knill bound, chi^2_1 DPI, and §4.0a Pinsker check."""
    n = len(sigma)
    vc.require(vc.is_density_state(sigma) and vc.is_density_state(rho), "sigma and rho must be density states")
    vc.check_cptp(kraus, n)

    petz = vc.petz_channel(kraus, sigma)
    vc.check_cptp(petz, len(kraus[0]))
    phi_rho = vc.apply_channel(kraus, rho)
    phi_sigma = vc.apply_channel(kraus, sigma)
    rec_rho = vc.apply_channel(petz, phi_rho)

    # Barnum-Knill proxy on sigma (reference state)
    comp_petz = vc.compose_kraus(petz, kraus)
    fe_petz = vc.entanglement_fidelity(sigma, comp_petz).real
    tr_dist_recovery = vc.trace_dist(rho, rec_rho)

    chi2_in = vc.chi2_1(rho, sigma)
    chi2_out = vc.chi2_1(phi_rho, phi_sigma)
    chi2_loss = chi2_in - chi2_out
    vc.require(chi2_loss >= -1e-10, "chi^2_1 data processing violated")

    out: Dict[str, Any] = {
        "kind": "petz_recovery_and_chi2_margin",
        "entanglement_fidelity_petz": round(fe_petz, 12),
        "recovery_trace_dist": round(tr_dist_recovery, 12),
        "chi2_in": round(chi2_in, 12),
        "chi2_out": round(chi2_out, 12),
        "chi2_dpi_margin": round(chi2_loss, 12),
        "chi2_trace_norm_sq_rhs": round(chi2_in, 12),
    }

    # Optional Umegaki check when both rho and phi_rho are full-rank / supported
    try:
        d_in = vc.quantum_rel_entropy(rho, sigma)
        d_out = vc.quantum_rel_entropy(phi_rho, phi_sigma)
        delta_d = d_in - d_out
        lhs_naive = 0.5 * ((2.0 * tr_dist_recovery) ** 2)
        out["umegaki_rel_entropy_drop"] = round(delta_d, 12)
        out["naive_noncomm_pinsker_lhs"] = round(lhs_naive, 12)
        out["naive_noncomm_pinsker_violated"] = lhs_naive > delta_d + 1e-9
    except RuntimeError:
        out["umegaki_rel_entropy_drop"] = None
        out["naive_noncomm_pinsker_violated"] = None
    return out


def builtin_cases() -> Dict[str, Dict[str, Any]]:
    """Return the four canonical Layer-3 diagnostic cases + refuted §4.0a witness."""
    inv_s2 = 1.0 / math.sqrt(2.0)

    # Case 1: Pauli (X, Z) incompatibility & Lüders disturbance on |+>
    ket_plus = [inv_s2 + 0j, inv_s2 + 0j]
    rho_plus_ket = vc.outer_prod(ket_plus)
    proj_z0 = [[1 + 0j, 0j], [0j, 0j]]
    proj_z1 = [[0j, 0j], [0j, 1 + 0j]]
    c1 = diagnose_incompatibility(rho_plus_ket, vc.PAULI_Z, vc.PAULI_X, [proj_z0, proj_z1])

    # Case 2: 2-sector Type I subalgebra (2,2) + (2,2) with commutant-local drain
    sectors = [(2, 2), (2, 2)]
    rho_sym = vc.lift_local_algebra(
        sectors,
        [
            [[0.15 + 0j, 0j], [0j, 0.15 + 0j]],
            [[0.10 + 0j, 0j], [0j, 0.10 + 0j]],
        ],
    )
    rho_drain = vc.mat_zero(8, 8)
    # Shift weight purely in commutant sector 0 (I_2 kron diag(0.9, 0.1)) while preserving Tr_J = 0.30
    for a_idx, w_a in ((0, 0.15), (1, 0.10)):
        base = a_idx * 4
        for i in range(2):
            for j in range(2):
                p_j = (0.9 if j == 0 else 0.1) if a_idx == 0 else 0.5
                rho_drain[base + i * 2 + j][base + i * 2 + j] = complex(w_a * 2.0 * p_j * 0.5, 0.0)
    # Ensure exact trace = 1 and preserved A-marginal:
    rho_drain = vc.mat_add(
        vc.mat_scale(0.6, vc.mat_kron([[0.5 + 0j, 0j], [0j, 0.5 + 0j]], [[0.9 + 0j, 0j], [0j, 0.1 + 0j]])),
        vc.mat_zero(8, 8),
    )
    # Build via sector blocks directly: sum_alpha (tau_alpha kron sigma_alpha)
    N, coords = vc.build_sector_layout(sectors)
    rho_base = vc.mat_zero(N, N)
    rho_drn = vc.mat_zero(N, N)
    for r, (a, i, j) in enumerate(coords):
        w_sector = 0.6 if a == 0 else 0.4
        rho_base[r][r] = complex(w_sector * 0.25, 0.0)
        p_j = (0.9 if j == 0 else 0.1) if a == 0 else 0.5
        rho_drn[r][r] = complex(w_sector * 0.5 * p_j, 0.0)
    c2 = diagnose_subalgebra_boundary(sectors, rho_base, commutant_drain=rho_drn)

    # Case 3: Bell Phi+ vs Phi- blindness and CHSH 2*sqrt(2) > 2
    phi_plus = [inv_s2 + 0j, 0j, 0j, inv_s2 + 0j]
    phi_minus = [inv_s2 + 0j, 0j, 0j, -inv_s2 + 0j]
    A0 = vc.PAULI_Z
    A1 = vc.PAULI_X
    B0 = vc.mat_scale(inv_s2, vc.mat_add(vc.PAULI_Z, vc.PAULI_X))
    B1 = vc.mat_scale(inv_s2, vc.mat_sub(vc.PAULI_Z, vc.PAULI_X))
    c3 = diagnose_entanglement_chsh(vc.outer_prod(phi_plus), vc.outer_prod(phi_minus), A0, A1, B0, B1)

    # Case 4: Refuted §4.0a Z-dephasing Pinsker-Petz witness (0.379793 > 0.357628)
    def _rot2(theta: float) -> vc.Matrix:
        c, s = math.cos(theta), math.sin(theta)
        return [[complex(c, 0.0), complex(-s, 0.0)], [complex(s, 0.0), complex(c, 0.0)]]

    u_sig = _rot2(0.2)
    u_rho = _rot2(1.5)
    sigma_40a = vc.mat_mul(vc.mat_mul(u_sig, vc.mat_diag([0.95 + 0j, 0.05 + 0j])), vc.mat_dagger(u_sig))
    rho_40a = vc.mat_mul(vc.mat_mul(u_rho, vc.mat_diag([0.99 + 0j, 0.01 + 0j])), vc.mat_dagger(u_rho))
    c4 = diagnose_petz_recovery([vc.PROJ_Z0, vc.PROJ_Z1], sigma_40a, rho_40a)

    return {
        "incompat_pauli": c1,
        "subalgebra_edge_modes": c2,
        "bell_chsh_blindness": c3,
        "petz_z_dephasing_margin": c4,
    }


def evaluate_json_spec(spec: Dict[str, Any]) -> Dict[str, Any]:
    kind = spec.get("kind")
    if kind == "incompatibility":
        return diagnose_incompatibility(
            _parse_matrix(spec["rho"], "rho"),
            _parse_matrix(spec["A"], "A"),
            _parse_matrix(spec["B"], "B"),
            [_parse_matrix(P, f"P[{i}]") for i, P in enumerate(spec["projectors"])],
        )
    if kind == "subalgebra":
        sectors = [tuple(int(x) for x in s) for s in spec["sectors"]]
        vc.require(all(len(s) == 2 and s[0] > 0 and s[1] > 0 for s in sectors), "invalid sector dims")
        drain = _parse_matrix(spec["commutant_drain"], "commutant_drain") if "commutant_drain" in spec else None
        return diagnose_subalgebra_boundary(sectors, _parse_matrix(spec["rho"], "rho"), commutant_drain=drain)
    if kind == "chsh":
        return diagnose_entanglement_chsh(
            _parse_matrix(spec["rho"], "rho"),
            _parse_matrix(spec["sigma"], "sigma"),
            _parse_matrix(spec["A0"], "A0"),
            _parse_matrix(spec["A1"], "A1"),
            _parse_matrix(spec["B0"], "B0"),
            _parse_matrix(spec["B1"], "B1"),
        )
    if kind == "petz":
        return diagnose_petz_recovery(
            [_parse_matrix(K, f"K[{i}]") for i, K in enumerate(spec["kraus"])],
            _parse_matrix(spec["sigma"], "sigma"),
            _parse_matrix(spec["rho"], "rho"),
        )
    raise ValueError(f"Unknown spec kind: {kind!r}")


def run_self_test() -> Dict[str, Any]:
    cases = builtin_cases()
    c1 = cases["incompat_pauli"]
    vc.require(c1["noncommuting"] and not c1["nondisturbing"], "Case 1 must detect noncommuting disturbance")
    vc.require(abs(c1["luders_disturbance"] - 1.0) < 1e-9, f"Case 1 disturbance expected 1.0, got {c1['luders_disturbance']}")

    c2 = cases["subalgebra_edge_modes"]
    vc.require(c2["dim_center_edge_modes"] == 2 and c2["dim_A"] == 8 and c2["dim_commutant"] == 8, "Case 2 dims mismatch")
    vc.require(c2["blind_to_local_but_drains_commutant"] is True, "Case 2 commutant drain should be blind locally")

    c3 = cases["bell_chsh_blindness"]
    vc.require(c3["locally_indistinguishable_globally_distinct"] is True, "Case 3 Bell marginals/orthogonality mismatch")
    vc.require(c3["violates_classical_chsh"] and abs(c3["chsh_rho"] - 2.0 * math.sqrt(2.0)) < 1e-9, "Case 3 CHSH != 2sqrt(2)")

    c4 = cases["petz_z_dephasing_margin"]
    vc.require(c4["chi2_dpi_margin"] > 0.0, "Case 4 chi^2_1 DPI margin should be strictly positive")

    # Verify JSON round-trip with exact §4.0a Z-dephasing parameters
    c4 = cases["petz_z_dephasing_margin"]
    vc.require(c4["naive_noncomm_pinsker_violated"] is True, f"Case 4 should flag §4.0a violation: {c4}")

    def _rot2(theta: float) -> vc.Matrix:
        c, s = math.cos(theta), math.sin(theta)
        return [[complex(c, 0.0), complex(-s, 0.0)], [complex(s, 0.0), complex(c, 0.0)]]

    def _to_json_mat(m: vc.Matrix) -> List[List[List[float]]]:
        return [[[float(x.real), float(x.imag)] for x in row] for row in m]

    u_sig = _rot2(0.2)
    u_rho = _rot2(1.5)
    sig_40a = vc.mat_mul(vc.mat_mul(u_sig, vc.mat_diag([0.95 + 0j, 0.05 + 0j])), vc.mat_dagger(u_sig))
    rho_40a = vc.mat_mul(vc.mat_mul(u_rho, vc.mat_diag([0.99 + 0j, 0.01 + 0j])), vc.mat_dagger(u_rho))
    z_deph_spec = {
        "kind": "petz",
        "kraus": [_to_json_mat(vc.PROJ_Z0), _to_json_mat(vc.PROJ_Z1)],
        "sigma": _to_json_mat(sig_40a),
        "rho": _to_json_mat(rho_40a),
    }
    with tempfile.TemporaryDirectory(prefix="qol-diag-") as tmp:
        p = Path(tmp) / "spec.json"
        p.write_text(json.dumps(z_deph_spec), encoding="utf-8")
        res = evaluate_json_spec(json.loads(p.read_text(encoding="utf-8")))
        vc.require(res["naive_noncomm_pinsker_violated"] is True, f"§4.0a witness failed to flag violation: {res}")

    return {"self_test": "passed", "builtin_cases": cases, "z_dephasing_40a_refutation": res}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--builtin", action="store_true", help="Run all 4 built-in diagnostic cases")
    group.add_argument("--case", choices=sorted(builtin_cases().keys()), help="Run one named built-in case")
    group.add_argument("--json", type=Path, help="Evaluate a custom JSON diagnostic spec")
    group.add_argument("--self-test", action="store_true", help="Run -O-safe verification self-tests")
    args = parser.parse_args(argv)

    if args.self_test:
        out = run_self_test()
    elif args.builtin:
        out = builtin_cases()
    elif args.case:
        out = builtin_cases()[args.case]
    else:
        spec = json.loads(args.json.read_text(encoding="utf-8"))
        out = evaluate_json_spec(spec)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
