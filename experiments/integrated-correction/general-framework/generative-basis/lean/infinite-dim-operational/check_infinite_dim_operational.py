#!/usr/bin/env python3
"""InfiniteDimOperational wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks the 6 Frontier H1 / DFC1 modules (MeasureAndCStarBase, MeasureDonskerVaradhan,
InfiniteDimNoBroadcasting, ExergyWillemsBridge, FiniteTimeDissipationAndLandauer,
PoincareKacAndUltrafilterTail) + import-only root umbrella InfiniteDimOperational under
`leanprover/lean4:v4.30.0-rc2` with strict environment auditing and zero bare `assert`.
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
    "InfiniteDimOperational (Frontier H1 / DFC1, 6-module Mathlib package + import-only root): "
    "MeasureAndCStarBase (NormedBaseSpace, signedMeasureBaseNormSpace total-variation identity, "
    "Markov-kernel Jordan pushforward TV-DPI, finite discrete simplex recovery, CStarHermSpan spectral "
    "order, positive functional norm identity, B(l2(N, C)) unital positive DPI, and halved effect bound), "
    "MeasureDonskerVaradhan (measure-theoretic DV gap identity, Gibbs attainment, theta monotonicity, "
    "zero-StandardBorel ENNReal variational formula & Markov-kernel KL-DPI, finite recovery), "
    "InfiniteDimNoBroadcasting (coordinate-free pure-state baseDist = sqrt(1 - r^2), 6-line pure-marginal "
    "factorization, infinite-dim no-broadcasting via 4-term star-projection, orthogonal broadcasting "
    "endpoint, and concrete l2(N, C) spatial composite witnesses), ExergyWillemsBridge "
    "(Becoming.EntropyProduction stores to OperationalSpace.Willems.CyclicNetwork & finite-time taking "
    "bound, KL-exergy Willems dissipativity on the invariant finite-KL subtype, IFT tilted KL identity "
    "& exponential tail, plus 4 sharp boundary walls), FiniteTimeDissipationAndLandauer "
    "(Item 6: log-mean flux inequality, discrete one-step & multi-step finite-time TSL under bounded "
    "dynamical activity, spine bridge to DestroysAtLeast & ExergyWillemsBridge stock bound, "
    "finite-bath quadratic Pinsker KL bound & strict Landauer deficit, and quasi-static vanishing wall), "
    "and PoincareKacAndUltrafilterTail (Poincare recurrence via Conservative, Kac return-time sum & "
    "ergodic equality, infinite-measure Z-shift counterexample wall, and freeTailRule ultrafilter "
    "equivalence via Ultrafilter.exists_le Filter.cofinite). Outside the proof: empirical physical "
    "correspondence (Rule 2) and normative non-entailment (ParamIndep)."
)

SUBMODULES = [
    "InfiniteDimOperational.MeasureAndCStarBase",
    "InfiniteDimOperational.MeasureDonskerVaradhan",
    "InfiniteDimOperational.InfiniteDimNoBroadcasting",
    "InfiniteDimOperational.ExergyWillemsBridge",
    "InfiniteDimOperational.FiniteTimeDissipationAndLandauer",
    "InfiniteDimOperational.PoincareKacAndUltrafilterTail",
]

REQUIRED_DECLARATIONS = {
    "InfiniteDimOperational.MeasureAndCStarBase": (
        "InfiniteDimOperational.NormedBaseSpace",
        "InfiniteDimOperational.signedMeasureBaseNormSpace",
        "InfiniteDimOperational.signedMeasure_baseSeminorm_eq_totalVariation",
        "InfiniteDimOperational.kernelAct",
        "InfiniteDimOperational.signedMeasure_markovKernel_tv_dpi",
        "InfiniteDimOperational.signedMeasure_finite_simplex_recovery",
        "InfiniteDimOperational.CStarHermSpan",
        "InfiniteDimOperational.positive_functional_norm_eq_apply_one",
        "InfiniteDimOperational.cstar_norm_le_baseSeminorm",
        "InfiniteDimOperational.cstar_unital_positive_baseDist_dpi",
        "InfiniteDimOperational.cstar_effect_diff_le_baseDist",
        "InfiniteDimOperational.boundedOpL2_unital_positive_baseDist_dpi",
    ),
    "InfiniteDimOperational.MeasureDonskerVaradhan": (
        "InfiniteDimOperational.measure_dv_gap_eq_kl",
        "InfiniteDimOperational.measure_dv_gibbs_attained",
        "InfiniteDimOperational.measure_riskSensitive_mono_theta",
        "InfiniteDimOperational.measure_klDiv_eq_iSup_bounded",
        "InfiniteDimOperational.measure_klDiv_markovKernel_dpi",
        "InfiniteDimOperational.measure_dv_recovers_finite",
    ),
    "InfiniteDimOperational.InfiniteDimNoBroadcasting": (
        "InfiniteDimOperational.pureState",
        "InfiniteDimOperational.rankOneProj",
        "InfiniteDimOperational.pureState_baseDist_eq",
        "InfiniteDimOperational.pure_marginal_factorization",
        "InfiniteDimOperational.infinite_dim_no_broadcasting",
        "InfiniteDimOperational.orthogonal_broadcasting_of_product_states",
        "InfiniteDimOperational.l2Nat_infinite_dim",
        "InfiniteDimOperational.l2Nat_no_broadcasting_witness",
        "InfiniteDimOperational.l2Nat_orthogonal_broadcasting_witness",
    ),
    "InfiniteDimOperational.ExergyWillemsBridge": (
        "InfiniteDimOperational.exergyStoresToCyclicNetwork",
        "InfiniteDimOperational.klExergy_willems_dissipative",
        "InfiniteDimOperational.ift_tilted_kl_and_tail",
        "InfiniteDimOperational.nonpositive_trace_preserving_expansion_wall",
        "InfiniteDimOperational.singular_measure_kl_top_wall",
        "InfiniteDimOperational.landauer_reversible_erasure_wall",
        "InfiniteDimOperational.dense_halving_no_fixed_quantum_wall",
    ),
    "InfiniteDimOperational.FiniteTimeDissipationAndLandauer": (
        "InfiniteDimOperational.tsl_log_mean_flux_ineq",
        "InfiniteDimOperational.MarkovFlux",
        "InfiniteDimOperational.tsl_one_step_tv_bound",
        "InfiniteDimOperational.tsl_multi_step_bound",
        "InfiniteDimOperational.tsl_yields_positive_floor_and_stock_bound",
        "InfiniteDimOperational.finiteBath_kl_quad_aux",
        "InfiniteDimOperational.finiteBath_pinsker_kl_lower",
        "InfiniteDimOperational.finiteBath_landauer_strict_deficit",
        "InfiniteDimOperational.tsl_quasistatic_limit_vanishes_wall",
    ),
    "InfiniteDimOperational.PoincareKacAndUltrafilterTail": (
        "InfiniteDimOperational.poincare_recurrence_ae",
        "InfiniteDimOperational.kac_return_time_sum_eq_swept",
        "InfiniteDimOperational.kac_return_time_le_univ",
        "InfiniteDimOperational.kac_ergodic_return_time_eq_univ",
        "InfiniteDimOperational.poincare_infinite_measure_shift_wall",
        "InfiniteDimOperational.ChangedByNoSingle",
        "InfiniteDimOperational.ultrafilterTail_finite_forces_constant",
        "InfiniteDimOperational.ultrafilterTail_nonconstant_iff_infinite",
    ),
}

ISOLATION_RULES = {
    "ban_metaprogramming": True,
    "allow_private": False,
    "allow_unscoped_notation": False,
    "check_kernel_imports": True,
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="InfiniteDimOperational",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        isolation_rules=ISOLATION_RULES,
        required_declarations=REQUIRED_DECLARATIONS,
        strict_env_audit=True,
        expect_empty_root_barrel=True,
        layer="bridges-domain",
        package="InfiniteDimOperational",
        argv=argv,
    )


if __name__ == "__main__":
    main()
