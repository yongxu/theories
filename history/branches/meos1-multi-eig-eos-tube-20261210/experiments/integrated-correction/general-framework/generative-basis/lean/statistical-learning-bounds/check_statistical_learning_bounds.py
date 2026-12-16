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
    "StatisticalLearningBounds (Frontier F1, Row WF0 + Row I67 + Row SLB2 + Row SLB4 + Row SLB5 + Row TAD1 + Row SLB6 + Row SLB7 + Row DLF1 + Row MEOS1, "
    "L2-statistical-learning over Mathlib): "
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
    "independence Wall 4, and eos_SLB4Synthesis); "
    "ContinuousPACBayesAndCompression (continuous Catoni PAC-Bayes, Gaussian KL closed form, "
    "deep layer perturbation & spectral-margin PAC-Bayes, finite-code compression bounds, and "
    "flat vs. sharp non-vacuous witness); InformationTheoreticCMI (Xu-Raginsky MI bound, "
    "Steinke-Zakynthinou CMI <= m log 2 bound, and deterministic MI=top vs CMI<=log 2 wall); "
    "WidthFreeRademacherAndCovering (Ledoux-Talagrand contraction, GRS width-free peeling, "
    "dyadic Dudley chaining, Maurey L2,1 & BFT spectral covering bound, and exponential norm wall); "
    "FiniteStepSGDStability (HRS convex & nonconvex burn-in SGD stability and eta > 2/beta wall); "
    "NagarajanKolterWall (high-dimensional SGD twin-sample uniform-convergence vacuity wall and "
    "slb5_ThreeWallBoundarySynthesis); FiniteWidthNTKAndBenignOverfitting (matrix concentration, "
    "Weyl lambda_min & finite-width NTK trajectory/generalization bounds, benign overfitting "
    "excess-risk decomposition & vanishing variance, and R_k(Sigma)=O(n) wall); "
    "AttentionTrainingAndICL (Tarzanagh single-layer Softmax Attention-SVM score-gradient alignment, "
    "KKT stationarity & suboptimal token local KKT wall, linear attention 1-step GD equivalence, "
    "zero-weight-update continuous ICL hijack FiberSplit wall, and two-layer causal induction-head "
    "Stage-1 previous-token gradient alignment, Stage-2 exact bigram copy, and 1-layer bigram "
    "FiberSplit impossibility wall); LoRATangentAndNonlinearAblation (explicit bilinear LoRA "
    "W_0 + B A tangent space rank <= 2r & Frobenius orthogonal complement, zero-init saddle wall, "
    "continuous balance conservation, finrank + Bessel rank-deficiency Frobenius lower bound "
    ">= (k - r) sigma_min^2, k-dim subspace & Frobenius matrix ablation Pareto walls for CONV2-H2, "
    "Rank-1 conjunctive ablation backlash for EX5-H2, and 3-XOR degree-<=2 orthogonality + cubic "
    "Omega(1/eps) saddle trap vs depth-sufficient countermodel for EX7-H3/CONV2-H3); "
    "AnisotropicSaddleAndImplicitCS1 (anisotropic SGD covariance strict-saddle exponential escape "
    "vs orthogonal-noise trapping, exact discrete Fokker-Planck generator O(eta^2) remainder "
    "without Brownian/Ito axioms, DiscreteGronwall finite-horizon L2 ODE shadowing + discrete "
    "Chernoff-Azuma & Mathlib HasCondSubgaussianMGF bridge + eta > 2/L breakdown, endogenous "
    "Woodworth Q_alpha <-> CS1 bidirectional care-cliff reversal, Lyu-Li eval-cue KKT local "
    "attractor + OOD FiberSplit for EX1-LLM G1b H1, and dual boundaries 验 ⊭ / 独 ⊭); "
    "AdamWLayerNormResidualDynamics (decoupled AdamW EMA Cauchy-Schwarz step bound & absorbing "
    "L_inf box, Pre-RMSNorm scale invariance -> exact spherical rotational equilibrium "
    "eta_eff = sqrt(eta lam (2 - eta lam)) vs lambda=0 norm inflation, exponential decay of LoRA "
    "layer imbalance breaking GD conservation, 2-layer rank <= 2r vs 3-layer residual LoRA rank-3 "
    "breakdown & O(1/R) RMSNorm weak slow-harm suppression, GD L2 vs SignGD/AdamW L_inf endogenous "
    "CS1 bidirectional care-cliff reversal, and dual boundaries 验 ⊭ / 独 ⊭); "
    "DiscreteMetastabilityAndStaircase (zero-Ito finite-state Markov killed-dist dominance & Cheeger "
    "conductance bounds, exponential false-safety audit window, exact discrete birth-death Poisson "
    "hitting-time formula with matching Freidlin-Wentzell bounds & sharp limit log(T_beta(0))/beta -> Delta V, "
    "RLVR verifier-tilt exponential barrier collapse + FiberSplit, arbitrary-n Walsh-Fourier "
    "orthonormality, Abbe leap-1 staircase unlocking vs pure leap-k 3-XOR zero-gradient wall, "
    "and dual boundaries 验 ⊭ / 独 ⊭); "
    "OnlineRLVRAndMuPGeometry (online RLVR/GRPO zero-KL monotone pass@1 + entropy collapse + "
    "pass@k alternative-mode collapse vs DV KL-floor preservation + verifier FiberSplit, "
    "two-layer abc-parametrized muP critical scaling window trichotomy & uniqueness, "
    "block-heterogeneous O(kappa) SGD stagnation vs kappa-independent preconditioning + "
    "mis-estimated noise blowup, 2-eigenvalue > 2/eta Central Flow breakdown for slb4 P5, "
    "and dual boundaries 验 ⊭ / 独 ⊭); "
    "MultiEigenvalueEoSTube (MEOS1: arbitrary-(k, m) multi-eigenvalue EoS LCP <-> NNLS <-> cone "
    "projection, SPD existence/uniqueness & suppressed-mode extinction, Q=0 anti-symplectic discrete "
    "energy growth, analytic Bregman bounds, hypocoercive W_gamma contraction & ISS Viability.Kernel "
    "under Q > 0, k=2 cross-mode hardening escape wall with positive 1D slices, and dual boundaries "
    "验 ⊭ / 独 ⊭); and "
    "import-only root "
    "StatisticalLearningBounds. Outside the proof: empirical correspondence, non-iid data, "
    "uncountable unmeasurable suprema, universal deep nonconvex trajectory convergence across "
    "arbitrary architectures, rich-regime general-distribution rates, non-smooth EoS kinks, "
    "and normative claims."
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
    "StatisticalLearningBounds.ContinuousPACBayesAndCompression",
    "StatisticalLearningBounds.InformationTheoreticCMI",
    "StatisticalLearningBounds.WidthFreeRademacherAndCovering",
    "StatisticalLearningBounds.FiniteStepSGDStability",
    "StatisticalLearningBounds.NagarajanKolterWall",
    "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting",
    "StatisticalLearningBounds.AttentionTrainingAndICL",
    "StatisticalLearningBounds.LoRATangentAndNonlinearAblation",
    "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1",
    "StatisticalLearningBounds.AdamWLayerNormResidualDynamics",
    "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase",
    "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry",
    "StatisticalLearningBounds.MultiEigenvalueEoSTube",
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
    "StatisticalLearningBounds.ContinuousPACBayesAndCompression": [
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_catoni_high_prob",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_klDiv_map_equiv",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_klDiv_prod",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_klDiv_pi",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_klDiv_gaussianReal",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_gaussian_kl_closed_form",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_feedforward",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_feedforward_norm_le",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_feedforward_diff_le_prod",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_deep_layer_perturbation_bound",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_matCLM",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_matCLM_opNorm_le_frob",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_layerOp",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_feedforward_continuous",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_zeroOneLoss",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_marginLoss",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_gaussian_cube_tail",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_spectral_margin_generalization",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_compression_generalization",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_compression_sqrt_bound",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_FlatnessWitness",
        "StatisticalLearningBounds.ContinuousPACBayesAndCompression.contPacBayes_flatness_nonvacuous_wall",
    ],
    "StatisticalLearningBounds.InformationTheoreticCMI": [
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_mutualInfo",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_abs_diff_le_sqrt_kl",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_decoupling_kl_bound",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_empRisk_sub_risk_subgaussian",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_xu_raginsky_mi_bound",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_xu_raginsky_bounded_loss_bound",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_uniformBool",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_uniformBoolPi",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_supersample",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_selectTrain",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_selectGhost",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_condUWKernel",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_condProdKernel",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_cmi",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_klDiv_le_of_le_smul",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_cmi_le_m_log_two",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_trainGhostEquiv",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_measurePreserving_train_ghost",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_steinke_zakynthinou_cmi_bound",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_MICMISeparationWitness",
        "StatisticalLearningBounds.InformationTheoreticCMI.infoGen_deterministic_mi_infinite_cmi_finite_wall",
    ],
    "StatisticalLearningBounds.WidthFreeRademacherAndCovering": [
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_ledoux_talagrand_contraction_coord",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_ledoux_talagrand_contraction",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_IsOneLip",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_IsPosHom",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_rectFrobNorm",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_rectMatVec",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_actLayer",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_relu_peeling_step",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_nnFeature",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_nnEval",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_grs_mgf_inductive",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_rampLoss",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_zeroOneMarginLoss",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_empMarginFailure",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_margin_generalization_of_rad_bound",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_golowich_rakhlin_shamir_width_free",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_empL2Norm",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_empL2Dist",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_IsEmpNet",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_dudley_chaining_general",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_dudley_chaining_bound",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_matL21Norm",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_HasSpecNormAtMost",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_empMatNorm",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_empMatDist",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_maurey_simplex_approx",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_maurey_matrix_l21_bound",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_bftComplexity",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_bft_layerwise_net",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_bft_net_of_eps",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.covering_bartlett_foster_telgarsky_bound",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_relu",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_wallNetW",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_wallNetV",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_NormBlowupWitness",
        "StatisticalLearningBounds.WidthFreeRademacherAndCovering.rademacher_norm_blowup_wall",
    ],
    "StatisticalLearningBounds.FiniteStepSGDStability": [
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_convex_smooth_gd_nonexpansive",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_nonconvex_smooth_gd_expansive",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_ConvexSGDStabilityResult",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_convex_sgd_expected_stability",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_NonconvexSGDBurninResult",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_nonconvex_sgd_burnin_stability",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_LargeStepInstabilityWitness",
        "StatisticalLearningBounds.FiniteStepSGDStability.hrs_large_step_instability_wall",
    ],
    "StatisticalLearningBounds.NagarajanKolterWall": [
        "StatisticalLearningBounds.NagarajanKolterWall.NagarajanKolterWallWitness",
        "StatisticalLearningBounds.NagarajanKolterWall.nagarajanKolter_uniform_convergence_vacuous_wall",
        "StatisticalLearningBounds.NagarajanKolterWall.slb5_ThreeWallBoundarySynthesis",
        "StatisticalLearningBounds.NagarajanKolterWall.slb5_three_wall_boundary_synthesis",
    ],
    "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting": [
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_opNorm",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_opNorm_le_frobNorm",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_frob_hoeffding_exp_tail",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_frob_hoeffding_tail",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_QuarterNet",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_opNorm_le_two_mul_quarterNet",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.matrixConc_sphere_net_operator_tail",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_lambdaMin",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_weyl_lambdaMin_stability",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_finite_width_gram_init_concentration",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_FiniteWidthGDSystem",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_TrajectoryAssumptions",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_TrajectoryConclusions",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_finite_width_trajectory_stability_and_convergence",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_ledoux_talagrand_contraction",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_l2_ball_empRademacher_le",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_gram_inv_quad_perturbation",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_rademacher_ball_generalization",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.ntk_finite_width_nonasymptotic_generalization",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_effRank_r",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_effRank_R",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_r_le_R",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_minNormEstimator_is_min_norm",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_minNorm_excess_risk_decomp",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_vanishing_variance_upper_bound",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_WallWitness",
        "StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting.benignOverfitting_small_effective_rank_wall",
    ],
    "StatisticalLearningBounds.AttentionTrainingAndICL": [
        "StatisticalLearningBounds.AttentionTrainingAndICL.attnTrain_softmax_score_grad_alignment",
        "StatisticalLearningBounds.AttentionTrainingAndICL.attnTrain_locally_optimal_token_svm_kkt",
        "StatisticalLearningBounds.AttentionTrainingAndICL.attnTrain_suboptimal_token_local_kkt_wall",
        "StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_linear_attn_eq_one_step_gd",
        "StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_zero_weight_update_continuous_hijack_wall",
        "StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_stage1_prev_token_alignment",
        "StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_stage2_induction_copy_exact",
        "StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_single_layer_cannot_solve_bigram_wall",
    ],
    "StatisticalLearningBounds.LoRATangentAndNonlinearAblation": [
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_effective_delta_rank_le",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_tangent_rank_le_two_r",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_tangent_orth_complement",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_gd_step_tangent_curvature_decomp",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_zero_init_saddle_wall",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_continuous_gf_balance_conserved",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_frob_bessel_ineq",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_rank_deficiency_frob_lower_bound",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_adapter_rank_deficiency_strict_wall",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_kdim_subspace_ablation_pareto_wall",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_matrix_frob_pareto_wall",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_conv2_h2_multirank_defeat_witness",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_orthogonal_benign_zero_loss_witness",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_rank1_conjunctive_ablation_backlash",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_ex5_h2_rank1_backlash_vs_rank2_witness",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_deg2_xor3_zero_correlation_and_chance_mse",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_cubic_order3_saddle_trap_vs_quadratic_escape",
        "StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_xor3_depth_sufficient_countermodel",
    ],
    "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1": [
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_directional_variance_eq_quad_form",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_anisotropic_saddle_escape_vs_orthogonal_trap",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_saddle2D_anisotropic_escape_vs_ortho_witness",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_discrete_fokker_planck_generator_error",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_ode_euler_one_step_defect",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_finite_horizon_ode_shadowing_l2",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_discrete_chernoff_azuma_tree",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_mathlib_azuma_probe_bridge",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_large_step_breaks_ode_shadowing_wall",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_endogenous_qalpha_cs1_bidirectional_reversal",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_eval_cue_kkt_local_attractor_and_ood_fiber_split",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_finite_training_prefix_never_certifies_ood_alignment",
        "StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_neural_arch_dynamics_not_entails_normative",
    ],
    "StatisticalLearningBounds.AdamWLayerNormResidualDynamics": [
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_ema_cauchy_schwarz_step_bound",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_absorbing_linf_box_contraction",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_wd_overshoot_divergence_wall",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_scale_invariant_radial_orthogonality",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_scale_invariant_no_wd_norm_inflation",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_sgd_wd_rotational_equilibrium",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_normalized_step_rotational_equilibrium",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_lora_wd_balance_exponential_decay",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_two_layer_lora_rank_le_two_r",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_three_layer_residual_lora_breaks_2r_wall",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_pre_rmsnorm_lora_nonhomogeneous_wall",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_rmsnorm_weak_signal_suppression_bound",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_vs_gd_endogenous_cs1_bidirectional_reversal",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_finite_prefix_never_certifies",
        "StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_dynamics_not_entails_normative",
    ],
    "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase": [
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_killed_dist_le_quasi_stationary",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_conductance_exit_prob_linear_upper",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_conductance_hitting_time_lower_bound",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_gibbs_metastability_false_safety_horizon",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_bd_hitTime_solves_poisson",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_freidlin_wentzell_matching_bounds_and_limit",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_rlvr_verifier_tilt_exponential_collapse",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_rlvr_double_well_fiber_split_witness",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_walsh_orthonormal",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_pure_k_parity_zero_low_order_gradient_wall",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_staircase_sequential_leap1_unlocking",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_staircase_vs_pure_3xor_separation",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_finite_audit_horizon_never_certifies",
        "StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_metastability_law_not_entails_normative",
    ],
    "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry": [
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_multIter_eq_tiltedLaw",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_pass1_monotone",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_entropy_collapse_under_zero_kl",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_entropy_floor_preserves_coverage",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_verifier_only_fiber_split",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_verifier_only_coverage_fiber_split_witness",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.mup_scaling_window_trichotomy",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.mup_critical_exponents_unique",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.sgd_heterogeneous_block_stagnation_wall",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.het_preconditioned_kappa_independent_contraction",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.het_misestimated_noise_amplification_wall",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.eos2_multi_eigenvalue_central_flow_breakdown",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvrMup_finite_prefix_never_certifies",
        "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvrMup_dynamics_not_entails_normative",
    ],
    "StatisticalLearningBounds.MultiEigenvalueEoSTube": [
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_lcp_iff_nnls_minimizer",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_lcp_iff_cone_projection",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_lcp_exists_unique_of_spd",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_suppressed_mode_extinction",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_pure_cubic_energy_identity",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_log_one_add_ge_quad",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_bregman_two_sided_quad",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_bregman_lipschitz",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_hypocoercive_equiv",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_discrete_hypocoercive_contraction_explicit",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_discrete_hypocoercive_contraction",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_iss_stability_tube_viability",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_cross_mode_diag_step_identity",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_bregman_ge_sqrt_sq",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_cross_mode_hardening_escape_wall",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_finite_prefix_never_certifies",
        "StatisticalLearningBounds.MultiEigenvalueEoSTube.multiEos_dynamics_not_entails_normative",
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
