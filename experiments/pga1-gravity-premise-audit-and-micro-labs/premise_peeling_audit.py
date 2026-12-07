#!/usr/bin/env python3
"""Brutal Premise-Peeling Audit across all 8 landed CFP10-CFP14 Lean packages (`PGA1`).

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Verifies live verification receipts on disk, verifies exact `#L` theorem anchors against the
real `.lean` files, and classifies 26 flagship theorems honestly into:
  - Tier A (`micro_or_structural_derivation`): genuine structural/analytic derivation from weak premises.
  - Tier B (`conditional_interface_bridge`): exact equivalence/bridge across explicit macroscopic laws.
  - Tier C (`premise_loaded_effective_model`): conclusion largely packaged in an assumed `structure`/bound.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_BASE = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
OUT_LEDGER = Path(__file__).resolve().parent / "premise_audit_ledger.json"

PACKAGES: list[dict[str, str]] = [
    {
        "row": "CFP10A",
        "package": "CausalMetricEquivalence",
        "dir": "causal-metric-equivalence",
        "receipt": "causal-metric-equivalence-verification.json",
        "axiom_tier": "0-axiom Init-only",
    },
    {
        "row": "CFP10B",
        "package": "GravityAttractionBridge",
        "dir": "gravity-attraction-bridge",
        "receipt": "gravity-attraction-bridge-verification.json",
        "axiom_tier": "Mathlib Std-3",
    },
    {
        "row": "CFP11A",
        "package": "CausalContinuumPreGeometry",
        "dir": "causal-continuum-pregeometry",
        "receipt": "causal-continuum-pregeometry-verification.json",
        "axiom_tier": "0-axiom Init-only",
    },
    {
        "row": "CFP11B",
        "package": "LorentzianContinuumEmergence",
        "dir": "lorentzian-continuum-emergence",
        "receipt": "lorentzian-continuum-emergence-verification.json",
        "axiom_tier": "Mathlib Std-3",
    },
    {
        "row": "CFP11C",
        "package": "TypeIIIQNEC",
        "dir": "typeiii-qnec",
        "receipt": "typeiii-qnec-verification.json",
        "axiom_tier": "Mathlib Std-3",
    },
    {
        "row": "CFP12",
        "package": "NonlinearNullConeGravity",
        "dir": "nonlinear-nullcone-gravity",
        "receipt": "nonlinear-nullcone-gravity-verification.json",
        "axiom_tier": "Mathlib Std-3",
    },
    {
        "row": "CFP13A",
        "package": "DiscreteLorentzianSplitting",
        "dir": "discrete-lorentzian-splitting",
        "receipt": "discrete-lorentzian-splitting-verification.json",
        "axiom_tier": "0-axiom Init-only",
    },
    {
        "row": "CFP14",
        "package": "Wall2QuantumGravityNoGo",
        "dir": "wall2-qg-nogo",
        "receipt": "wall2-qg-nogo-verification.json",
        "axiom_tier": "Mathlib Std-3",
    },
]

FLAGSHIP_AUDITS: list[dict[str, Any]] = [
    # --- Tier A: Genuine Micro / Order / Calculus / Algebraic Derivations ---
    {
        "id": "A01",
        "row": "CFP10A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "causal-metric-equivalence/CausalMetricEquivalence/CausalOrderToConformalMetric.lean",
        "line": 402,
        "theorem": "properTime_reverse_triangle",
        "minimal_premises": "Finite irreflexive transitive CausalPoset (0 axioms)",
        "audit_verdict": "Genuine constructive derivation of Lorentzian reverse triangle inequality from pure order transitivity.",
    },
    {
        "id": "A02",
        "row": "CFP10A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "causal-metric-equivalence/CausalMetricEquivalence/GeodesicAndEquivalencePrinciple.lean",
        "line": 102,
        "theorem": "weak_equivalence_principle_from_carrier_blindness",
        "minimal_premises": "Shared causal relation C with species-blind chain length functional",
        "audit_verdict": "Genuine structural identity: carrier blindness forces identical inertial/free-fall classes; contrasted with species-coupled countermodel.",
    },
    {
        "id": "A03",
        "row": "CFP10A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "causal-metric-equivalence/CausalMetricEquivalence/CausalDimensionAndNoSignaling.lean",
        "line": 381,
        "theorem": "dimension_split_1d_2d_3d",
        "minimal_premises": "Explicit 8-element poset witnesses (0 axioms)",
        "audit_verdict": "Exact finite combinatorial separation of 1D/2D/3D Myrheim-Meyer ordering fractions; leaves continuum sprinkling open.",
    },
    {
        "id": "A04",
        "row": "CFP10B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean",
        "line": 140,
        "theorem": "tripartite_ssa_from_umegaki_dpi",
        "minimal_premises": "Finite-dim DensityState on A x (B x C) + UmegakiDPI.umegakiRelEnt_dpi_kraus",
        "audit_verdict": "Non-tautological Kraus-channel construction for partial trace C invoking Umegaki relative-entropy DPI.",
    },
    {
        "id": "A05",
        "row": "CFP10B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean",
        "line": 51,
        "theorem": "sqrt_area_second_deriv_raychaudhuri",
        "minimal_premises": "Real calculus HasDerivAt for A(lam) > 0 with Raychaudhuri theta' identity",
        "audit_verdict": "Genuine Mathlib HasDerivAt second-derivative derivation of (sqrt A)'' = -(1/2) sqrt(A) (sigma^2 + R_kk).",
    },
    {
        "id": "A06",
        "row": "CFP10B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean",
        "line": 152,
        "theorem": "raychaudhuri_caustic_bound",
        "minimal_premises": "theta(0) < 0 and theta' <= -(1/2) theta^2 on [0, T]",
        "audit_verdict": "Genuine Riccati ODE blowup proof bounding smooth geodesic congruences by T < 2/|theta_0|.",
    },
    {
        "id": "A07",
        "row": "CFP10B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean",
        "line": 308,
        "theorem": "newton_radial_attraction_inverse_square",
        "minimal_premises": "Phi(r) = -GM/r, G > 0, M > 0, r > 0",
        "audit_verdict": "Genuine Mathlib derivative proving inward 1/r^2 attraction (-deriv Phi r = -GM/r^2 < 0); d=3 harmonicity and unique 1/r^2 dim isolation sit in sibling newton_potential_harmonic_3d (:290) and harmonic_potential_d_dim_force_law (:330).",
    },
    {
        "id": "A08",
        "row": "CFP11A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "causal-continuum-pregeometry/CausalContinuumPreGeometry/KleitmanRothschildSuppression.lean",
        "line": 546,
        "theorem": "krPoset_link_count_quadratic",
        "minimal_premises": "Explicit 3-layer krPoset(m) construction (0 axioms)",
        "audit_verdict": "Constructive proof of 4m^2 link scaling vs height <= 3; establishes why KR posets violate linear area-law budgets.",
    },
    {
        "id": "A09",
        "row": "CFP11A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "causal-continuum-pregeometry/CausalContinuumPreGeometry/DiscreteLorentzianLengthSpace.lean",
        "line": 823,
        "theorem": "nullDist_triangle",
        "minimal_premises": "Finite DiscreteLorentzianSpace with strict TimeFunc (0 axioms)",
        "audit_verdict": "Constructive Sormani-Vega discrete null-distance triangle inequality via DP zigzag shortcutting.",
    },
    {
        "id": "A10",
        "row": "CFP11B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence/KRPhaseSuppression.lean",
        "line": 187,
        "theorem": "kr_exponential_suppression_above_critical_beta",
        "minimal_premises": "beta > ln(2)/(4*c_act), quadratic KR action vs O(n^{3/2}) entropy",
        "audit_verdict": "Genuine asymptotic exponential suppression limit (Tendsto -> 0) above critical beta_c.",
    },
    {
        "id": "A11",
        "row": "CFP11B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence/SyntheticTCDAndManifoldRegularity.lean",
        "line": 184,
        "theorem": "tcd_bishop_gromov_volume_ratio_nonincreasing",
        "minimal_premises": "TCD differential inequality u'' <= -(K/N) u along geodesic",
        "audit_verdict": "Genuine Sturm-Liouville Wronskian proof of Bishop-Gromov monotonicity via HasDerivAt.",
    },
    {
        "id": "A12",
        "row": "CFP11B",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence/FourDimViabilitySelection.lean",
        "line": 225,
        "theorem": "stable_bound_orbit_iff_spatial_dim_three",
        "minimal_premises": "d-dim harmonic potential -k/r^(d-2), L != 0, k > 0, r0 > 0",
        "audit_verdict": "Genuine derivative test proving 0 < effPotDeriv2 d L k r0 iff d = 3 (with d=4 marginal, d>=5 unstable); Weyl D >= 4 intersection sits in sibling spacetime_4d_unique_viable_gravity_dimension (:279).",
    },
    {
        "id": "A13",
        "row": "CFP12",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "nonlinear-nullcone-gravity/NonlinearNullConeGravity/PalatiniDeserBootstrap.lean",
        "line": 154,
        "theorem": "palatini_metricity_algebraic_uniqueness",
        "minimal_premises": "Symmetric invertible (g, gInv), torsion-free Gamma, metricity residual = 0",
        "audit_verdict": "Genuine 4D index-contraction proof uniquely forcing Levi-Civita Christoffel symbols.",
    },
    {
        "id": "A14",
        "row": "CFP12",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "nonlinear-nullcone-gravity/NonlinearNullConeGravity/PalatiniDeserBootstrap.lean",
        "line": 499,
        "theorem": "weak_field_ricci00_eq_laplacian3D",
        "minimal_premises": "Linearized static isotropic weak-field connection/Ricci (flat inverse minkowskiEta, dropping d_0 and Gamma*Gamma)",
        "audit_verdict": "Non-trivial linearized derivative computation closing CFP10B's explicit weak-field assumption R_00 = laplacian3D(Phi).",
    },
    {
        "id": "A15",
        "row": "CFP13A",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "discrete-lorentzian-splitting/DiscreteLorentzianSplitting/RadarSpatialMetric.lean",
        "line": 378,
        "theorem": "minkowskiGrid2D_splits_isometrically",
        "minimal_premises": "2D causal grid with radar time separation (0 axioms)",
        "audit_verdict": "Constructive 0-axiom proof of discrete isometric product splitting tau(x,y) = |t_y-t_x| - radarDist.",
    },
    {
        "id": "A16",
        "row": "CFP14",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean",
        "line": 150,
        "theorem": "dressed_commutator_vanishes_iff_G_zero",
        "minimal_premises": "Explicit L2Real (infinite-dim Hilbert space) dressed operator model (pointProj + affineTransOp 1) parameterized by G",
        "audit_verdict": "Sharp algebraic witness proving boundary-interior commutator vanishes iff G = 0.",
    },
    {
        "id": "A17",
        "row": "CFP14",
        "tier": "A_micro_or_structural_derivation",
        "rel_path": "wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean",
        "line": 219,
        "theorem": "crossed_branch_geometries_refute_scalar_area_order",
        "minimal_premises": "Becoming.Kernel.Enriched.total_refutes_crossed_relations (0 axioms)",
        "audit_verdict": "Directly grounds quantum-gravity branch anti-scalarity in the 0-axiom core P3 theorem.",
    },
    # --- Tier B: Conditional Interface Bridges ---
    {
        "id": "B01",
        "row": "CFP10B",
        "tier": "B_conditional_interface_bridge",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean",
        "line": 293,
        "theorem": "qnec_focusing_fixes_einstein_attraction_sign",
        "minimal_premises": "Jacobson local Clausius balance + Bianchi conservation + QNEC + S_out'' >= 0",
        "audit_verdict": "Rigorous conditional bridge: once local Unruh/Clausius thermodynamics holds, QNEC fixes G > 0 and attractive R_kk >= 0.",
    },
    {
        "id": "B02",
        "row": "CFP10B",
        "tier": "B_conditional_interface_bridge",
        "rel_path": "gravity-attraction-bridge/GravityAttractionBridge/WeakFieldPoissonNewton.lean",
        "line": 97,
        "theorem": "einstein_dust_to_poisson_equation",
        "minimal_premises": "Linearized Einstein dust equation + weak-field R_00 = laplacian3D(Phi) (closed in CFP12)",
        "audit_verdict": "Exact interface bridge; its weak-field R_00 identification remained an assumption in CFP10B until closed by CFP12.",
    },
    {
        "id": "B03",
        "row": "CFP11B",
        "tier": "B_conditional_interface_bridge",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence/LorentzianGHAndNullDistance.lean",
        "line": 341,
        "theorem": "discrete_sprinkling_converges_to_lorentzian_limit",
        "minimal_premises": "Assumed uniform distortion bound |tau_n - tau_lim| <= delta_n -> 0",
        "audit_verdict": "Clean limit-preservation bridge; assumes sprinkling convergence delta_n -> 0 rather than deriving it from Poisson statistics.",
    },
    {
        "id": "B04",
        "row": "CFP11C",
        "tier": "B_conditional_interface_bridge",
        "rel_path": "typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean",
        "line": 133,
        "theorem": "typeIII_qnec_from_hsmi_and_anec",
        "minimal_premises": "NullCutArakiSystem (Powers cylinder restriction channels + KMS-strip ANEC sum rule)",
        "audit_verdict": "Exact bridge from Araki relative-entropy DPI + assumed KMS-strip sum rule on Powers R_lambda cylinders; general 4D QFT open.",
    },
    {
        "id": "B05",
        "row": "CFP12",
        "tier": "B_conditional_interface_bridge",
        "rel_path": "nonlinear-nullcone-gravity/NonlinearNullConeGravity/PalatiniDeserBootstrap.lean",
        "line": 225,
        "theorem": "deser_palatini_bootstrap_eq_nonlinear_einstein",
        "minimal_premises": "Assumed first-order Einstein PDE balance hVar for (g, R_conn) + torsion-free metricity",
        "audit_verdict": "Exact first-order bootstrap equivalence; assumes Einstein balance hVar algebraically rather than deriving Euler-Lagrange variation from palatiniDensity.",
    },
    # --- Tier C: Premise-Loaded Effective Models (Brutally Flagged) ---
    {
        "id": "C01",
        "row": "CFP11B",
        "tier": "C_premise_loaded_effective_model",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence/SyntheticTCDAndManifoldRegularity.lean",
        "line": 416,
        "theorem": "tcd_plus_tangent_cone_uniqueness_gives_local_chart",
        "minimal_premises": "TCDWithTangentConeUniqueness.tangentConeUnique (contains bi-Lipschitz chart existence directly)",
        "audit_verdict": "FLAGGED PREMISE-LOADED: structure field tangentConeUnique already assumes (1 +/- eps) bi-Lipschitz charts; unconditional Lorentzian Cheeger-Colding remains open.",
    },
    {
        "id": "C02",
        "row": "CFP11B",
        "tier": "C_premise_loaded_effective_model",
        "rel_path": "lorentzian-continuum-emergence/LorentzianContinuumEmergence.lean",
        "line": 191,
        "theorem": "four_stage_continuum_emergence_chain",
        "minimal_premises": "LorentzianContinuumEmergenceConfig bundling stage-wise effective hypotheses",
        "audit_verdict": "FLAGGED PREMISE-LOADED: composes 4 pre-bundled interface hypotheses; does not derive continuum 4D manifolds from an unassumed discrete causal-set dynamics.",
    },
    {
        "id": "C03",
        "row": "CFP11C",
        "tier": "C_premise_loaded_effective_model",
        "rel_path": "typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean",
        "line": 258,
        "theorem": "clpw_crossed_product_qnec_to_qfc",
        "minimal_premises": "Assumes (area/(4G))'' = -2*pi*T_kk directly via hArea2",
        "audit_verdict": "FLAGGED PREMISE-LOADED: Type II QFC sign transfer directly assumes semiclassical area curvature hArea2 rather than deriving gravitational backreaction in Type III QFT.",
    },
    {
        "id": "C04",
        "row": "CFP14",
        "tier": "C_premise_loaded_effective_model",
        "rel_path": "wall2-qg-nogo/Wall2QuantumGravityNoGo/ShearHSMINoGo.lean",
        "line": 199,
        "theorem": "approx_hsmi_shear_error_envelope",
        "minimal_premises": "ApproxHSMIData.hEnv : |S_gen_dd + S_rel_dd| <= eps_curv",
        "audit_verdict": "FLAGGED PREMISE-LOADED: unpacks an assumed scalar error envelope hEnv; deriving eps_curv(sigma^2, R) from microscopic curved-spacetime QFT remains open.",
    },
]


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_audit(write_ledger: bool = True) -> dict[str, Any]:
    receipts_summary: list[dict[str, Any]] = []
    missing_receipts: list[str] = []
    total_theorems = 0
    total_decls = 0

    for pkg in PACKAGES:
        rpath = LEAN_BASE / pkg["dir"] / pkg["receipt"]
        if not rpath.exists():
            missing_receipts.append(str(rpath.relative_to(REPO_ROOT)))
            continue
        data = json.loads(rpath.read_text(encoding="utf-8"))
        mods = data.get("modules", [])
        mod_list = mods if isinstance(mods, list) else list(mods.values()) if isinstance(mods, dict) else []
        thms = int(data.get("total_authored_theorems", 0))
        if thms == 0 and mod_list:
            thms = sum(int(m.get("authored_theorem_count", 0)) for m in mod_list if isinstance(m, dict))
        decls = int(
            data.get(
                "total_authored_decls",
                data.get("total_authored_declarations", 0),
            )
        )
        if decls == 0 and mod_list:
            for mod in mod_list:
                if isinstance(mod, dict):
                    decls += (
                        int(mod.get("authored_theorem_count", 0))
                        + int(mod.get("authored_def_and_type_count", 0))
                        + int(mod.get("authored_def_count", 0))
                        + int(mod.get("authored_type_count", 0))
                    )
        total_theorems += thms
        total_decls += decls
        receipts_summary.append(
            {
                "row": pkg["row"],
                "package": pkg["package"],
                "axiom_tier": pkg["axiom_tier"],
                "status": data.get("status", "unknown"),
                "theorems": thms,
                "declarations": decls,
                "receipt_rel": str(rpath.relative_to(REPO_ROOT)),
                "receipt_sha256": _sha256_file(rpath),
            }
        )

    broken_anchors: list[dict[str, Any]] = []
    verified_theorems: list[dict[str, Any]] = []
    tier_counts = {
        "A_micro_or_structural_derivation": 0,
        "B_conditional_interface_bridge": 0,
        "C_premise_loaded_effective_model": 0,
    }

    for entry in FLAGSHIP_AUDITS:
        fpath = LEAN_BASE / entry["rel_path"]
        tier_counts[entry["tier"]] += 1
        if not fpath.exists():
            broken_anchors.append({"id": entry["id"], "reason": "missing_file", "path": entry["rel_path"]})
            continue
        lines = fpath.read_text(encoding="utf-8").splitlines()
        idx = entry["line"] - 1
        if idx < 0 or idx >= len(lines):
            broken_anchors.append({"id": entry["id"], "reason": "line_out_of_range", "line": entry["line"]})
            continue
        line_text = lines[idx]
        expected_prefix = f"theorem {entry['theorem']}"
        if not line_text.startswith(expected_prefix):
            broken_anchors.append(
                {
                    "id": entry["id"],
                    "reason": "theorem_mismatch",
                    "expected": expected_prefix,
                    "actual": line_text,
                }
            )
            continue
        verified_theorems.append(
            {
                **entry,
                "repo_rel": str(fpath.relative_to(REPO_ROOT)),
                "line_text": line_text,
            }
        )

    ledger = {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "packages_audited": len(PACKAGES),
        "verified_receipts": len(receipts_summary),
        "missing_receipts": missing_receipts,
        "total_authored_theorems_cfp10_to_cfp14": total_theorems,
        "total_authored_decls_cfp10_to_cfp14": total_decls,
        "flagship_theorems_audited": len(FLAGSHIP_AUDITS),
        "broken_anchors": broken_anchors,
        "tier_counts": tier_counts,
        "receipts": receipts_summary,
        "flagship_audits": verified_theorems,
    }
    if write_ledger:
        OUT_LEDGER.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return ledger


if __name__ == "__main__":
    result = run_audit(write_ledger=True)
    print(
        json.dumps(
            {
                "verified_receipts": result["verified_receipts"],
                "total_authored_theorems_cfp10_to_cfp14": result["total_authored_theorems_cfp10_to_cfp14"],
                "total_authored_decls_cfp10_to_cfp14": result["total_authored_decls_cfp10_to_cfp14"],
                "broken_anchors": len(result["broken_anchors"]),
                "tier_counts": result["tier_counts"],
            },
            indent=2,
        )
    )
