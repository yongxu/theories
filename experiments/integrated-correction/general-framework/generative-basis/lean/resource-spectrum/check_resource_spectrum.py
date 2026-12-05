#!/usr/bin/env python3
"""ResourceSpectrum wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks AsymptoticSpectrum (Krivine-Kadison-Dubois cancellative Positivstellensatz) and
SharedObservationGeometry under standard Mathlib axioms. Outside the formalism: non-cancellative
orderings without catalytic + Z (e.g., N x Bool), empirical network costs & physical realizations.
"""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))

import module_checker as mc  # noqa: E402

SCOPE = (
    "ResourceSpectrum (L2-resource-spectrum): (1) ResourceSpectrum.AsymptoticSpectrum formalizes "
    "cancellative Archimedean CancellativeResourceOrder (compat alias ResourceOrder) semirings, "
    "the 4-stage Krivine-Kadison-Dubois cancellative Positivstellensatz (without add_le_cancel, "
    "strict_comparison_integer_multiple fails without catalytic + Z, e.g., on N x Bool), "
    "direct-sum branch bound via ProbabilityCore.DonskerVaradhan, and Willems kernel certification; "
    "(2) ResourceSpectrum.SharedObservationGeometry joins SpectralLabelSystem to SharedLabelSystem, "
    "Steiner gluing-tree sandwich, copying submodularity, Behrend 3-AP half-perimeter bound, "
    "euclidDiamLabelSystem counterexample (= 1 < 3/2), and sqrt(3) vs 3/2 wall. Not proved: "
    "non-cancellative strict comparison without catalysis, empirical network realizations."
)

SUBMODULES = [
    "ResourceSpectrum.AsymptoticSpectrum",
    "ResourceSpectrum.SharedObservationGeometry",
]

ISOLATION_RULES = {
    "package_forbidden_prefixes": ("QuantumOperatorLayer", "UniversalKernel"),
    "allow_private": True,
}

REQUIRED_DECLARATIONS = {
    "ResourceSpectrum.AsymptoticSpectrum": (
        "ResourceSpectrum.AsymptoticSpectrum.CancellativeResourceOrder",
        "ResourceSpectrum.AsymptoticSpectrum.ResourceOrder",
        "ResourceSpectrum.AsymptoticSpectrum.CancellativeResourceOrder.NonCollapsing",
        "ResourceSpectrum.AsymptoticSpectrum.CancellativeResourceOrder.toMulOrderedScale",
        "ResourceSpectrum.AsymptoticSpectrum.toMulOrderedScale_interchange",
        "ResourceSpectrum.AsymptoticSpectrum.SpectralPoint",
        "ResourceSpectrum.AsymptoticSpectrum.AsymptoticLe",
        "ResourceSpectrum.AsymptoticSpectrum.asymptoticLe_implies_spectral_le",
        "ResourceSpectrum.AsymptoticSpectrum.isCompact_spectralSet",
        "ResourceSpectrum.AsymptoticSpectrum.riesz_extension_rat",
        "ResourceSpectrum.AsymptoticSpectrum.spectrum_nonempty_iff",
        "ResourceSpectrum.AsymptoticSpectrum.collapsing_spectrum_empty",
        "ResourceSpectrum.AsymptoticSpectrum.strict_comparison_integer_multiple",
        "ResourceSpectrum.AsymptoticSpectrum.krivine_kadison_strict_comparison",
        "ResourceSpectrum.AsymptoticSpectrum.strassen_fritz_strict_comparison",
        "ResourceSpectrum.AsymptoticSpectrum.spectral_sum_branch_bound",
        "ResourceSpectrum.AsymptoticSpectrum.resourceSum",
        "ResourceSpectrum.AsymptoticSpectrum.spectral_directSum_branch_bound",
        "ResourceSpectrum.AsymptoticSpectrum.scaled_logSumExp_variational_sSup",
        "ResourceSpectrum.AsymptoticSpectrum.spectralReductionToWillems",
        "ResourceSpectrum.AsymptoticSpectrum.spectralReduction_sublevel_certifies_kernel",
        "ResourceSpectrum.AsymptoticSpectrum.finNatResourceOrder_strict_witness",
    ),
    "ResourceSpectrum.SharedObservationGeometry": (
        "ResourceSpectrum.SharedObservationGeometry.SharedLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.spectral_diag_log_scaling",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.toSharedLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.wireDistinguishability",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_le_gluingTree",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_submodular_of_copying",
        "ResourceSpectrum.SharedObservationGeometry.cutLabelSystem_submodular",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_submodular",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_insert_convexComb_eq",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_triple_eq_half_perimeter",
        "ResourceSpectrum.SharedObservationGeometry.threeAP_triangle_local_bijection",
        "ResourceSpectrum.SharedObservationGeometry.HasThreeAPTriangleBound",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_triple_le_half_perimeter",
        "ResourceSpectrum.SharedObservationGeometry.HasSemiringThreeAPRestriction",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.sharedDraw_triple_le_half_perimeter_of_semiring",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_wire_eq_one",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_triple_eq_two",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_not_threeAPRestriction",
        "ResourceSpectrum.SharedObservationGeometry.equilateral_steiner_ge_sqrt_three",
        "ResourceSpectrum.SharedObservationGeometry.equilateral_steiner_attained",
        "ResourceSpectrum.SharedObservationGeometry.coded_vs_steiner_strict_separation",
        "ResourceSpectrum.SharedObservationGeometry.coded_viable_where_steiner_breaches_floor",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem_wire",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiam_eqTri_eq_one",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem_threeAPTriangleBound",
    ),
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="ResourceSpectrum",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        required_declarations=REQUIRED_DECLARATIONS,
        layer="L2-continuous",
        package="BecomingMath",
        argv=argv,
    )


if __name__ == "__main__":
    main()
