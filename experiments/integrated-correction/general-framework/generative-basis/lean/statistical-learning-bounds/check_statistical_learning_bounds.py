#!/usr/bin/env python3
"""StatisticalLearningBounds verifier (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks Frontier F1 (`VCRademacher`, `PACBayes`, `BanditBlindness`, `ImplicitBias`,
and import-only root `StatisticalLearningBounds`) under Lean 4.30.0-rc2 + Mathlib, with strict
environment constant reconciliation, zero `private`/metaprogramming escapes, zero market words,
and optional `--with-tampers` execution of sibling `tampers.json`.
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
    "StatisticalLearningBounds (Frontier F1, Row WF0 + Row I67 + Row SLB2, L2-statistical-learning over Mathlib): "
    "VCRademacher (Sauer-Shelah, signed empirical Rademacher & Massart finite bound, VC expected "
    "and high-probability uniform convergence on finite measurable subfamilies, Wall A unbounded VC "
    "joined to Becoming.FreeMass.shattering_wall); PACBayes (Catoni high-probability PAC-Bayes bound "
    "via ProbabilityCore.DonskerVaradhan + ProbabilisticLearning.Agnostic, exact Gibbs posterior "
    "optimality and Set.EqOn uniqueness, Wall B zero-support & vanishing-prior KL blowup); "
    "BanditBlindness (finite discrete adaptive Bernoulli bandit transcripts, modal blindness "
    "refutation, finite Pinsker, adaptive KL chain rule, WaldChernoff.binary_kl_dpi join, "
    "Omega(sqrt T) minimax regret lower bound, Explore-Then-Commit upper bound, active-probe "
    "widening separation via Becoming.Kernel.Modal.widening_refines_separates, Wall C arm-0-locked "
    "linear regret); ImplicitBias (min-norm interpolant span iff, genuine finite-sample Gram "
    "cocoercivity on feature span + concrete ![2, 1] witness, GD linear convergence, two-layer "
    "variational l2-to-l1 identity & strict separation, Wall D off-span init via "
    "probabilistic-learning-backed generalization bounds, algorithmic uniform stability "
    "(Bousquet-Elisseeff + inductive McDiarmid + ridge ERM + Wall E), countable finite-VC "
    "Borel-Cantelli almost-sure uniform convergence & ERM consistency (Wall F)); "
    "NoStaticRegularizerWall (Razin-Cohen 2x2 matrix completion rank-1 norm-divergence wall, "
    "path-dependent initialization non-representability joined to Wall D, and cyclic choice argmin "
    "impossibility); LazyRichPhaseTransition (Woodworth et al. hyperbolic Bregman potential QAlpha, "
    "KKT uniqueness, alpha->inf lazy l2 limit, alpha->0+ rich l1 limit, and concrete ![2, 1] "
    "separation witness); MaxMarginOptimizerGeometry (exponential-loss norm divergence, Soudry "
    "log-loss margin ratio & directional floor, l2 GD vs l1 SignGD dual steepest descent, and "
    "2D max-l2 vs max-lInf sign-flip separation); FlatnessStability (Edge-of-Stability 2/eta "
    "spectral threshold on Becoming.Representation.rate, 2-layer hyperbola flatness filter, tighter "
    "label_noise_sgd_stability_iff, label_noise_strictly_tightens_flatness_bound, and Wall H "
    "non-normal transient kickout via Becoming.Representation.nonnormal_damped_transient_amplification_wall); "
    "HomogeneousKKTImplicitBias (Euler identity, normalized margin monotonicity, aligned KKT "
    "stationarity, and nonconvex 2-homogeneous KKT suboptimality wall); DeepMatrixBalanceAndRank "
    "(deep linear layer balance conservation and depth-2 logistic mode exponential separation); "
    "ManifoldFlatnessDriftAndFiberWall (zero-loss manifold label-noise trace-sharpness drift and "
    "Becoming.Kernel.Modal.FiberSplit OOD blindness wall); "
    "EdgeOfStabilitySelfStabilization (spectral top-eigenvalue sharpness, Hellmann-Feynman cubic "
    "derivative, non-homogeneous cubic self-stabilization below 2/eta, and Central Flow "
    "projected-gradient drift & descent); NonHomogeneousDiscreteEoS (biased non-homogeneous "
    "factorization breaking homogeneity/balance with exact flatness region, plus softening "
    "potential progressive sharpening and exact period-2 bifurcation 2/eta < a < 4/eta); "
    "EdgeOfStabilityWalls (hardening blowup Wall 1, ReLU kink Wall 2, period-2 positive-loss "
    "trap Wall 3, uncoupled OOD FiberSplit + finite-prefix non-certification + evaluative "
    "independence Wall 4, and eos_SLB4Synthesis); and import-only root "
    "StatisticalLearningBounds. Outside the proof: empirical correspondence, non-iid data, "
    "uncountable unmeasurable suprema, universal deep nonconvex trajectory convergence across "
    "arbitrary architectures and non-smooth multi-eigenvalue EoS, and normative claims."
)

SUBMODULES = [
    "StatisticalLearningBounds.VCRademacher",
    "StatisticalLearningBounds.PACBayes",
    "StatisticalLearningBounds.BanditBlindness",
    "StatisticalLearningBounds.ImplicitBias",
    "StatisticalLearningBounds.UniformStability",
    "StatisticalLearningBounds.AlmostSureConsistency",
    "StatisticalLearningBounds.NoStaticRegularizerWall",
    "StatisticalLearningBounds.LazyRichPhaseTransition",
    "StatisticalLearningBounds.MaxMarginOptimizerGeometry",
    "StatisticalLearningBounds.FlatnessStability",
    "StatisticalLearningBounds.HomogeneousKKTImplicitBias",
    "StatisticalLearningBounds.DeepMatrixBalanceAndRank",
    "StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall",
    "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization",
    "StatisticalLearningBounds.NonHomogeneousDiscreteEoS",
    "StatisticalLearningBounds.EdgeOfStabilityWalls",
]

ISOLATION_RULES = {
    "ban_metaprogramming": True,
    "allow_private": False,
    "forbidden_mathlib_prefixes": tuple(
        p for p in mc.FORBIDDEN_UNBUILT_MATHLIB if p != "Mathlib.Analysis.Matrix.Spectrum"
    ),
}

REQUIRED_DECLARATIONS = {
    "StatisticalLearningBounds.VCRademacher": [
        "StatisticalLearningBounds.VCRademacher.traceFamily",
        "StatisticalLearningBounds.VCRademacher.HasVCDimAtMost",
        "StatisticalLearningBounds.VCRademacher.sauer_shelah_trace_card_le",
        "StatisticalLearningBounds.VCRademacher.empRademacher",
        "StatisticalLearningBounds.VCRademacher.massart_finite_bound",
        "StatisticalLearningBounds.VCRademacher.vc_expected_uniform_generalization",
        "StatisticalLearningBounds.VCRademacher.vc_uniform_error_le",
        "StatisticalLearningBounds.VCRademacher.univ_not_finite_vcDim",
        "StatisticalLearningBounds.VCRademacher.traceFamily_shatters_univ_to_freeMass_shattering_wall",
        "StatisticalLearningBounds.VCRademacher.infinite_vcDim_univ_hits_shattering_wall",
    ],
    "StatisticalLearningBounds.PACBayes": [
        "StatisticalLearningBounds.PACBayes.pacBayesUpperBound",
        "StatisticalLearningBounds.PACBayes.gibbsPosterior",
        "StatisticalLearningBounds.PACBayes.pac_bayes_catoni_high_prob",
        "StatisticalLearningBounds.PACBayes.pac_bayes_gibbs_minimizes_bound",
        "StatisticalLearningBounds.PACBayes.dv_fails_without_full_support",
        "StatisticalLearningBounds.PACBayes.kl_blows_up_as_prior_vanishes",
    ],
    "StatisticalLearningBounds.BanditBlindness": [
        "StatisticalLearningBounds.BanditBlindness.bandit_blindness_modal_refutation",
        "StatisticalLearningBounds.BanditBlindness.binary_pinsker",
        "StatisticalLearningBounds.BanditBlindness.finite_pinsker",
        "StatisticalLearningBounds.BanditBlindness.detBandit_event_wald_binary_kl_dpi",
        "StatisticalLearningBounds.BanditBlindness.transcript_kl_chain_rule",
        "StatisticalLearningBounds.BanditBlindness.bandit_minimax_regret_lower_bound",
        "StatisticalLearningBounds.BanditBlindness.etc_expected_regret_le",
        "StatisticalLearningBounds.BanditBlindness.active_probe_widening_separation",
        "StatisticalLearningBounds.BanditBlindness.locked_arm0_policy_blind_and_linear_regret",
    ],
    "StatisticalLearningBounds.ImplicitBias": [
        "StatisticalLearningBounds.ImplicitBias.min_norm_interpolant_iff_in_span",
        "StatisticalLearningBounds.ImplicitBias.least_squares_gram_cocoercive_on_span",
        "StatisticalLearningBounds.ImplicitBias.witness_2_1_gram_cocoercive",
        "StatisticalLearningBounds.ImplicitBias.gd_least_squares_converges_to_min_norm",
        "StatisticalLearningBounds.ImplicitBias.two_layer_variational_l2_equals_l1_norm",
        "StatisticalLearningBounds.ImplicitBias.linear_l2_vs_twolayer_l1_strict_separation",
        "StatisticalLearningBounds.ImplicitBias.off_span_init_defeats_min_norm",
    ],
    "StatisticalLearningBounds.UniformStability": [
        "StatisticalLearningBounds.UniformStability.uniform_stability_expected_gen_gap_le",
        "StatisticalLearningBounds.UniformStability.gen_gap_bounded_diff_le",
        "StatisticalLearningBounds.UniformStability.mcdiarmid_bounded_diff_mgf_le",
        "StatisticalLearningBounds.UniformStability.mcdiarmid_bounded_diff_tail_le",
        "StatisticalLearningBounds.UniformStability.uniform_stability_high_prob_le",
        "StatisticalLearningBounds.UniformStability.strongly_convex_reg_erm_uniform_stability",
        "StatisticalLearningBounds.UniformStability.memorizing_interpolator_unstable_overfits",
        "StatisticalLearningBounds.UniformStability.stability_vs_vc_separation",
    ],
    "StatisticalLearningBounds.AlmostSureConsistency": [
        "StatisticalLearningBounds.AlmostSureConsistency.measurePreserving_prefixSample",
        "StatisticalLearningBounds.AlmostSureConsistency.vc_countable_uniform_error_le",
        "StatisticalLearningBounds.AlmostSureConsistency.vc_tail_summable",
        "StatisticalLearningBounds.AlmostSureConsistency.vc_countable_almost_sure_uniform_convergence",
        "StatisticalLearningBounds.AlmostSureConsistency.erm_almost_sure_risk_consistency",
        "StatisticalLearningBounds.AlmostSureConsistency.infinite_vc_almost_sure_consistency_wall",
    ],
    "StatisticalLearningBounds.NoStaticRegularizerWall": [
        "StatisticalLearningBounds.NoStaticRegularizerWall.mc_interpolant_never_rank_one",
        "StatisticalLearningBounds.NoStaticRegularizerWall.razin_cohen_rank1_loss_vanishes_norm_diverges",
        "StatisticalLearningBounds.NoStaticRegularizerWall.no_coercive_static_regularizer_explains_rank1_limit",
        "StatisticalLearningBounds.NoStaticRegularizerWall.no_static_regularizer_for_path_dependent_choice",
        "StatisticalLearningBounds.NoStaticRegularizerWall.witness_gd_path_dependent_no_unique_regularizer",
        "StatisticalLearningBounds.NoStaticRegularizerWall.cyclic_choice_refutes_any_static_regularizer",
        "StatisticalLearningBounds.NoStaticRegularizerWall.overlapping_choice_cycle_refutes_static_regularizer",
    ],
    "StatisticalLearningBounds.LazyRichPhaseTransition": [
        "StatisticalLearningBounds.LazyRichPhaseTransition.qAlpha_hasDerivAt",
        "StatisticalLearningBounds.LazyRichPhaseTransition.qAlpha_strictConvexOn",
        "StatisticalLearningBounds.LazyRichPhaseTransition.QAlpha_strictConvexOn",
        "StatisticalLearningBounds.LazyRichPhaseTransition.qAlpha_nonneg",
        "StatisticalLearningBounds.LazyRichPhaseTransition.diagonal_gf_ode_preserves_sinh_form",
        "StatisticalLearningBounds.LazyRichPhaseTransition.diagonal_gf_limit_unique_QAlpha_minimizer",
        "StatisticalLearningBounds.LazyRichPhaseTransition.QAlpha_lazy_limit_l2",
        "StatisticalLearningBounds.LazyRichPhaseTransition.QAlpha_rich_limit_l1",
        "StatisticalLearningBounds.LazyRichPhaseTransition.lazy_rich_phase_separation_witness",
    ],
    "StatisticalLearningBounds.MaxMarginOptimizerGeometry": [
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exp_loss_pos",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exp_loss_vanishing_forces_norm_unbounded",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exp_loss_log_margin_ratio_tendsto_one",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exp_loss_directional_margin_lower_bound",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.expLoss_hasFDerivAt",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.gd_exp_loss_grad_dot_margin_pos",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.signgd_exp_loss_descent_l1",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.eucNorm_lt_l1Norm_of_two_nonzero",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exact_l2_max_margin",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.exact_lInf_max_margin",
        "StatisticalLearningBounds.MaxMarginOptimizerGeometry.gd_vs_signgd_max_margin_strict_separation",
    ],
    "StatisticalLearningBounds.FlatnessStability": [
        "StatisticalLearningBounds.FlatnessStability.gd_error_step_rate_eq_abs",
        "StatisticalLearningBounds.FlatnessStability.gd_linear_stability_iff_curvature_lt_two_div_eta",
        "StatisticalLearningBounds.FlatnessStability.gd_error_vanishes_iff_curvature_lt_two_div_eta",
        "StatisticalLearningBounds.FlatnessStability.sharp_mode_escapes_above_two_div_eta",
        "StatisticalLearningBounds.FlatnessStability.hyperCurvature_ge_two",
        "StatisticalLearningBounds.FlatnessStability.hyperbola_normal_curvature_eq",
        "StatisticalLearningBounds.FlatnessStability.hyperbola_flatness_stability_iff",
        "StatisticalLearningBounds.FlatnessStability.sharp_unbalanced_interpolants_ejected",
        "StatisticalLearningBounds.FlatnessStability.balanced_flat_minimum_unique_widest_eta",
        "StatisticalLearningBounds.FlatnessStability.label_noise_sgd_stability_iff",
        "StatisticalLearningBounds.FlatnessStability.label_noise_strictly_tightens_flatness_bound",
        "StatisticalLearningBounds.FlatnessStability.nonnormal_flat_minimum_transient_kickout_wall",
        "StatisticalLearningBounds.FlatnessStability.nonnormal_flat_minimum_escapes_any_ball",
    ],
    "StatisticalLearningBounds.HomogeneousKKTImplicitBias": [
        "StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_euler_homogeneous_identity",
        "StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_grad_posHomogeneous",
        "StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_normalized_margin_deriv_nonneg",
        "StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_aligned_direction_satisfies_kkt",
        "StatisticalLearningBounds.HomogeneousKKTImplicitBias.lyuLi_nonconvex_kkt_not_global_max_margin_wall",
    ],
    "StatisticalLearningBounds.DeepMatrixBalanceAndRank": [
        "StatisticalLearningBounds.DeepMatrixBalanceAndRank.deepMat_layer_balance_deriv_zero",
        "StatisticalLearningBounds.DeepMatrixBalanceAndRank.deepMat_layer_balance_conserved",
        "StatisticalLearningBounds.DeepMatrixBalanceAndRank.deepMat_depth2_mode_exponential_separation",
    ],
    "StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall": [
        "StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall.manifoldDrift_expected_sharpness_decreases",
        "StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall.manifoldDrift_implicit_bias_blind_to_uncoupled_fiber",
        "StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall.manifoldDrift_uncoupled_ood_fiber_witness",
    ],
    "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization": [
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_sharpness",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_sharpness_ge_rayleigh",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_sharpness_eq_top_eigval",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_top_eigval_deriv_eq_cubic",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_sharpness_deriv_eq_cubic",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_cubic_self_stabilization_step",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_self_stabilization_restores_below_threshold",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_central_flow_equilibrium_variance",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_central_flow_effective_drift",
        "StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_central_flow_strict_loss_descent",
    ],
    "StatisticalLearningBounds.NonHomogeneousDiscreteEoS": [
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_biased_not_homogeneous",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_biased_breaks_layer_balance",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_biased_manifold_sharpness_eq",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_biased_flatness_region_iff",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_grad_eq",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_hess_eq",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_progressive_sharpening",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_exact_period2_orbit",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_period2_exists_iff_above_threshold",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_period2_multiplier_eq",
        "StatisticalLearningBounds.NonHomogeneousDiscreteEoS.eos_soft_period2_stable_iff",
    ],
    "StatisticalLearningBounds.EdgeOfStabilityWalls": [
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_hardening_cubic_blowup_wall",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_nonsmooth_relu_kink_wall",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_period2_limit_cycle_traps_positive_loss_wall",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_flatness_blind_to_uncoupled_ood_fiber_wall",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_prefix_twin_cannot_certify_asymptotic_wall",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_evaluative_non_entails",
        "StatisticalLearningBounds.EdgeOfStabilityWalls.eos_slb4_synthesis",
    ],
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="StatisticalLearningBounds",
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
        package="StatisticalLearningBounds",
        argv=argv,
    )


if __name__ == "__main__":
    main()
