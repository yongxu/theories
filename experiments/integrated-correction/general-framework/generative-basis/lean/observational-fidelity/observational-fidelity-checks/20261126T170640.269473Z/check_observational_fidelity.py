#!/usr/bin/env python3
"""Check the Mathlib periphery module `ObservationalFidelity`.

AI-written (Wave U6, 24 November 2026).

`ObservationalFidelity` imports `AlignmentReals`, `BecomingReals`, and `Becoming.OplaxHistory`
(plus its transitive `Becoming.*` core closure), compiled with Lean 4.30.0-rc2 against the pinned
Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`). Every transitive dependency must
already match a passed receipt. The module's own declarations may depend only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`, `private`,
unnamed `instance`s, `lemma`, `class`, or forbidden market words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'ObservationalFidelity'
RECEIPT = HERE / 'observational-fidelity-verification.json'
RETAINED = HERE / 'observational-fidelity-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On ObservationalFidelity, joining WenHeHua (v7 Appendix G / v9 formal/61) over Mathlib's reals to AlignmentReals, BecomingReals, and Becoming.OplaxHistory: (1) finite probability distributions FinDist, pushforward, total variation tvDist, data-processing tvDist_pushforward_le, exact query-image TV blindness floor optimal_query_tv_floor (lower bound + constructive achievement under [Nonempty U]), and empty_source_infeasible under IsEmpty U; (2) coarsening_tv_mono, macro_refinement_tv_mono, and zero_tv_does_not_prevent_fiber_viability_split over Becoming.OplaxHistory.C2CoupledAlignmentWitness; (3) 3-way multi-query convex feasibility separation (per_query_not_implies_joint_marginal and joint_marginal_not_implies_joint_dist); (4) finite Markov kernels FinKernel/compKernel/tensorKernel, sequential_kernel_tv_bound, independent_tensor_tv_bound, and three_regime_error_contrast joining linear open-loop TV growth, contractive closed-loop tubes via AlignmentReals.metricSlack and BecomingReals.iterVar_eq_metricSlack, and coupled-phase/concurrent reserve breakdown via Becoming.OplaxHistory; and (5) oplax rowDefect, optimal_floor_le_rowDefect, Dobrushin kernel contraction (tvDist_pushKernel_dobrushin, tvDist_pushKernel_dobrushin_step), literal AlignmentReals.MetricLaxSim kernel instantiation (kernelMetricLaxSim) yielding derived iterated bounds and Viability.Kernel tube transfer (tvDist_pushKernel_iter_bound, kernel_contraction_tube_via_metricLaxSim, three_regime_kernel_contrast), [0,1]-bounded viability_risk_transfer_bound and fiber_split_readout_floor, sharp attainment (sharp_oplax_dobrushin_attainment on Bool), and closed-loop feedback control (feedback_destroys_openloop_contraction), unified atop FiniteProbKrylov with B1-B2 exact lumpability characterization (rowDefect_eq_zero_iff_pushforward, modeRowDefect_eq_zero_iff_pushforward, fiberLumpable_iff_exists_zero_rowDefect, and fixed_macro_nonzero_rowDefect_witness); and (6) cemetery Dobrushin identity and contraction-only-by-death obstruction (cemetery_dobrushin_eq_max_survival, cemetery_contraction_iff_death, cemetery_block_contraction_iff_death), support-restricted Dobrushin contraction (tvDist_pushKernel_dobrushin_supp), switched and homogeneous signed defect-support Dobrushin-sum tubes (switched_defect_support_tube, switched_aggregated_defect_bound, aggregated_defect_support_tube, occupation_defect_support_tube, uniform_defect_support_tube), signed-cancellation separation witness (signed_cancellation_beats_occupation_witness), and sharp cemetery-direction attainment witness (cemetery_direction_tube_attained)."


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='L2-continuous',
        package='BecomingMath',
    )


if __name__ == "__main__":
    main()
