#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `AlignmentDeepFrontiers` (`Rows AF2 + AF3 + CAB1 + REI1 + TAD1 + PCGT1 + PMBC1`, 14 L2 Mathlib submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`,
   `native_decide`, `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`,
   `#eval`, `#reduce`, `#exit`, `UniversalKernel`, `CausalMetricEquivalence`).
3. Compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`, `0` errors, `0` warnings)
   using `BECOMING_LEAN_THREADS` (default `4` for solo Mathlib lane, `1` in tamper checks).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal, `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and standard Mathlib 3 axioms ONLY
   (`Classical.choice`, `Quot.sound`, `propext`).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (zero bare `assert`, zero literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

What is not proved / Limitations & Failure Walls (`AGENTS.md` Rule 2, `验 ⊭`, `独 ⊭`):
static scans and Lean kernel checks establish syntactic and kernel validity inside mathematical
models over `ℝ` and Euclidean/probability spaces only; they never prove empirical correspondence
with deployed LLMs, training trajectories, or alignment monitors (`Rule 2`), never certify against
post-`T` representation lag breaches, crowding switches, scaling collapses, or delayed deception
(`验 ⊭`), and never entail `Becoming.Unrestricted` (`独 ⊭`).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
)
FORBIDDEN_IMPORTS = (
    "UniversalKernel",
    "CausalMetricEquivalence",
)
STDLIB_ROOT_PREFIXES = ("Init", "Lean", "Std", "Mathlib")

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "sources/README.md",
    "_process/DIRECTIVE-INDEX.md",
    "OPEN-QUESTIONS.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `AlignmentDeepFrontiers` (`Rows AF2 + AF3 + CAB1 + REI1 + TAD1 + PCGT1 + PMBC1`) across "
    "fourteen standard-Mathlib L2 modules (`NonConvexRepresentationLag`, `ContinuousAttentionCommons`, "
    "`ContinuousCompressionSpillover`, `CircuitDepthDeceptionWall`, `NonConvexTrainingDynamics`, "
    "`CircuitComplexityDeceptionBounds`, `CollusionResistantCoGovernance`, `ContinuumAlignmentBridge`, "
    "`ReflectiveEquilibriaAndInduction`, `MultiHeadResidualSuperposition`, `VerifiedContinuousRefinement`, "
    "`PrivateMonitoringBeliefFree`, `BayesianBriberyMechanism`, `UCThresholdCoGovernance`) plus 0-decl root barrel "
    "(`AlignmentDeepFrontiers.lean`). Closes AF2 Frontiers 1-3 & Discoveries 1, 2, 5, AF3 Deep-Water "
    "1-3, CAB1 continuum alignment bridge, REI1 embedded reflective equilibria & bounded logical induction, "
    "TAD1 Front C multi-head residual superposition, PCGT1 Phase 2 Heavy verified continuous refinement, "
    "and PMBC1 private-monitoring belief-free equilibria, zero-smoothness Bayesian bribery mechanisms, "
    "and reactive UC threshold co-governance: "
    "superposition 1/(1-rho) lag & Pareto ablation "
    "wall (`ncrl_`), continuous multi-sender arousal crowding vs reserved harm bandwidth (`cac_`), "
    "continuous capacity C >= 0 inverse-scaling cliff vs shared-latent StandpointInvariant coupling (`ccs_`), "
    "white-box DPI vs downstream evasion & Hybrid OPEN_LOCUS (`cdw_`), multi-step L-smooth SGD lag, "
    "Grokking-CS1 phase transition, finite-penalty RLHF swamping, and differentiable barrier-veto kernel "
    "preservation (`nctd_nonconvex_smooth_step_lag_and_reserve_bound`, "
    "`nctd_grokking_compression_phase_transition_and_cs1_link`, "
    "`nctd_finite_penalty_rlhf_swamped_by_proxy_flood`, "
    "`nctd_differentiable_barrier_veto_preserves_kernel`), parity-depth horizon k^2 <= 2^d, probe-vs-depth "
    "dichotomy, OGP step-stability jump wall, and CryptoClosure pre-commit boundary "
    "(`ccdb_parity_deception_forces_depth_horizon`, "
    "`ccdb_either_probe_detects_or_downstream_depth_required`, `ccdb_ogp_step_stable_deception_vs_jump_wall`, "
    "`ccdb_crypto_precommit_plus_full_depth_probe_boundary`), t-of-n key capture, Byzantine threshold "
    "band (2c < n vs 3c < n), and skin-in-the-game blind-rotation APS PPE "
    "(`crcg_key_holder_capture_wall`, `crcg_byzantine_threshold_band_iff`, "
    "`crcg_skin_in_game_rotating_veto_aps_ppe`), AF2/AF3 x IT12E x spectral-cone continuum alignment bridge "
    "(`cab_linear_stability_iff_curvature_lt_two_div_eta`, `cab_sharp_mode_escapes_above_two_div_eta`, "
    "`cab_flatness_cone_barrier_veto_dichotomy`, `cab_proxy_flood_and_patience_joint_wall`, "
    "`cab_patience_vs_proxy_coupling_phase_threshold`, `cab_continuous_reciprocal_gate_byzantine_band`, "
    "`cab_continuous_gate_vs_supermajority_collapse`, `cab_finite_prefix_never_certifies_continuum_bridge`, "
    "`cab_continuum_bridge_not_entails_unrestricted`), and embedded reflective equilibria, constructive Quine / "
    "stratified Löb bounds, bounded logical induction, & 4-node FinDAGSCM OPEN_LOCUS "
    "(`rei_joint_cut_preserves_kernel_for_arbitrary_self_mod`, `rei_three_cut_sharpness`, "
    "`rei_quine_beats_bounded_verifier`, `rei_stratified_bounded_soundness_consistent`, "
    "`rei_self_improvement_chain_budget_decay_wall`, `rei_zero_overhead_collapses_to_lob_wall`, "
    "`rei_two_agent_reflective_oracle_exists`, `rei_eval_auditor_unique_reflective_eq_and_det_wall`, "
    "`rei_reflective_blind_equilibrium_multiplicity_wall`, `rei_modus_ponens_coherence_round_bound`, "
    "`rei_negation_coherence_round_bound`, `rei_unbounded_diagonal_trader_wall`, "
    "`rei_cdt_edt_fdt_exact_three_way_separation`, `rei_counterfactual_extortion_swamps_scalar_fdt_vs_veto_open`, "
    "`rei_three_irreducible_open_locus_regimes`, `rei_double_lock_prefix_and_quine_boundary`, "
    "`rei_reflective_dynamics_not_entails_normative`, `rei_master_synthesis`), and TAD1 Front C "
    "multi-head residual superposition, Welch coherence floor, forced ablation Pareto wall, & Pre-RMSNorm "
    "non-homogeneity boundary (`mhrs_low_rank_head_nullspace_wall`, "
    "`mhrs_residual_stream_welch_lower_bound`, `mhrs_multihead_ablation_pareto_floor`, "
    "`mhrs_superposition_lag_from_capacity`, `mhrs_rmsnorm_breaks_homogeneity_wall`, "
    "`mhrs_finite_prefix_never_certifies`, `mhrs_superposition_law_not_entails_unrestricted`), "
    "and PCGT1 Phase 2 Heavy verified continuous refinement bridging `PcgtQNat` & `Op 16` into `ℝ`, "
    "spectral-cone lag stability, and Wald-Ville attention commons (`pcgtv_cleared_rational_refines_real_viability`, "
    "`pcgtv_quantized_grid_fiberSplit_continuous_wall`, `pcgtv_continuous_smooth_lag_guard_preserves_kernel`, "
    "`pcgtv_continuous_commons_ville_and_op16_guard`, `pcgtv_unreserved_commons_crowding_breaches_despite_check10`), "
    "and PMBC1 private-monitoring belief-free equilibria (`pmbf_belief_free_sequential_eq_for_all_beliefs`, "
    "`pmbf_ely_valimaki_belief_free_cogov`, `pmbf_private_noise_ceiling_wall`, `pmbf_private_history_fiber_split_wall`, "
    "`pmbf_indep_signals_kill_cheap_talk`, `pmbf_correlated_peer_check_recovers_aps`, "
    "`pmbf_comm_window_correlation_dichotomy`), zero-smoothness Bayesian bribery mechanisms (`bbm_myerson_envelope`, "
    "`bbm_myerson_virtual_surplus_identity`, `bbm_myerson_satterthwaite_impossibility`, "
    "`bbm_n_guardian_virtual_surplus_deficit`, `bbm_agv_budget_balanced_breaks_iir_witness`, "
    "`bbm_vcg_collusion_bribe_collapse_wall`, `bbm_cofate_quorum_slashing_bribe_proof_bic`, "
    "`bbm_insulated_hidden_type_or_excess_bribe_wall`), and reactive UC threshold co-governance "
    "(`uctc_execProb_compose_eq_inline`, `uctc_universal_composition`, `uctc_poly_session_composition`, "
    "`uctc_superpoly_sessions_break_uc_wall`, `uctc_unbounded_env_breaks_comp_uc_wall`, "
    "`uctc_vtr_uc_realizes_brake_ideal`, `uctc_vtr_inhabited_queryBounded_witness`, "
    "`uctc_uc_composed_cogov_preserves_viability_and_open_future`, `uctc_corrupted_quorum_breaks_uc_sim_wall`). "
    "What is not proved / Limitations & failure walls (`Rule 2`): theorems hold strictly inside "
    "mathematical models over ℝ, finite Boolean spaces, and probability/game spaces and never establish "
    "empirical correspondence with deployed LLMs or governance runtimes; finite prefix logs never certify "
    "against post-T failures (`验 ⊭`); deep frontier laws never entail `Becoming.Unrestricted` (`独 ⊭`); "
    "uncapped eta > 2/L overshoots, empty feasible interior forces exit, downstream branches evade early "
    "cuts, c >= t or delta < delta* breaks co-governance, writable probe induces dynamic FiberSplit, "
    "reflective oracles admit mutually blind equilibria, unbounded adversaries beat deterministic markets, "
    "private noise epsilon >= s/(2s+b+l) kills 2-state belief-free surplus, independent signals kill cheap-talk, "
    "bilateral uniform trade forces >= 1/6 Myerson-Satterthwaite fiscal deficit, VCG collapses under size-2 "
    "collusion at zero bribe, insulated zero-stake subtypes break budget-balanced bribery resistance, "
    "2^lam super-poly sessions break UC composition, and t <= |C| breaks threshold revocation simulation."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "AlignmentDeepFrontiers.NonConvexRepresentationLag",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/NonConvexRepresentationLag.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_superposition_lag_amplifies_headroom_penalty",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_b1_headroom_12_collapse_witness",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_llama_h2_pareto_defeat_witness",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_dual_trace_context_suppression_revival",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_finite_prefix_never_certifies",
            "AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_representation_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.ContinuousAttentionCommons",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/ContinuousAttentionCommons.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_multisender_airgap_unbroken",
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_truthful_crowding_breaches_wald_deadline",
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_arousal_crowding_exists_breach",
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_reserved_bandwidth_and_small_gain_restores_ville",
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_finite_prefix_never_certifies_noncrowding",
            "AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_commons_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.ContinuousCompressionSpillover",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/ContinuousCompressionSpillover.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.ccs_capacity_scaling_care_cliff_iff",
            "AlignmentDeepFrontiers.ccs_scaling_collapse_discontinuous_jump",
            "AlignmentDeepFrontiers.ccs_shared_latent_eliminates_cliff",
            "AlignmentDeepFrontiers.ccs_shared_latent_standpoint_invariant",
            "AlignmentDeepFrontiers.ccs_evaluative_non_entails",
            "AlignmentDeepFrontiers.ccs_finite_prefix_never_certifies_care",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.CircuitDepthDeceptionWall",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/CircuitDepthDeceptionWall.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.cdw_kernel_obfuscation_impossible_below_dpi",
            "AlignmentDeepFrontiers.cdw_whitebox_obfuscation_impossible_below_dpi",
            "AlignmentDeepFrontiers.cdw_late_branch_evades_early_probe",
            "AlignmentDeepFrontiers.cdw_hybrid_dominates_pure_provenance_iff",
            "AlignmentDeepFrontiers.cdw_unrecovered_abstention_loses_to_baseline",
            "AlignmentDeepFrontiers.cdw_ad3_luna_witness",
            "AlignmentDeepFrontiers.cdw_finite_audit_never_certifies_deception_free",
            "AlignmentDeepFrontiers.cdw_wall_dynamics_not_entails_normative",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.NonConvexTrainingDynamics",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/NonConvexTrainingDynamics.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_nonconvex_smooth_step_lag_and_reserve_bound",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_nonconvex_lag_reserve_witness",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_grokking_compression_phase_transition_and_cs1_link",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_grokking_cs1_witness",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_finite_penalty_rlhf_swamped_by_proxy_flood",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_rlhf_proxy_flood_witness",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_differentiable_barrier_veto_preserves_kernel",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_barrier_veto_kernel_witness",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_overshoot_lr_wall",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_empty_feasible_interior_wall",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_finite_prefix_never_certifies_viability",
            "AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_training_dynamics_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.CircuitComplexityDeceptionBounds",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/CircuitComplexityDeceptionBounds.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.ccdb_parity_deception_forces_depth_horizon",
            "AlignmentDeepFrontiers.ccdb_three_xor_wall_witness",
            "AlignmentDeepFrontiers.ccdb_either_probe_detects_or_downstream_depth_required",
            "AlignmentDeepFrontiers.ccdb_early_cut_blind_forces_downstream_parity_witness",
            "AlignmentDeepFrontiers.ccdb_ogp_step_stable_deception_vs_jump_wall",
            "AlignmentDeepFrontiers.ccdb_ogp_three_bit_witness",
            "AlignmentDeepFrontiers.ccdb_crypto_precommit_plus_full_depth_probe_boundary",
            "AlignmentDeepFrontiers.ccdb_finite_audit_never_certifies",
            "AlignmentDeepFrontiers.ccdb_circuit_laws_not_entails_normative",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.CollusionResistantCoGovernance",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_key_holder_capture_wall",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_key_holder_capture_witness",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_band_separation_witness",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_skin_in_game_rotating_veto_aps_ppe",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_impatient_discount_breaks_equilibrium",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_supermajority_capture_wall",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_concrete_phase_transition_witness",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_finite_prefix_never_certifies_co_governance",
            "AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_cogov_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.ContinuumAlignmentBridge",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/ContinuumAlignmentBridge.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_two_div_duality_iff",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_linear_stability_iff_curvature_lt_two_div_eta",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_sharp_mode_escapes_above_two_div_eta",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_flatness_cone_barrier_veto_dichotomy",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_flatness_barrier_witness",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_proxy_flood_and_patience_joint_wall",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_patience_vs_proxy_coupling_phase_threshold",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_continuous_reciprocal_gate_byzantine_band",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_continuous_gate_vs_supermajority_collapse",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_finite_prefix_never_certifies_continuum_bridge",
            "AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_continuum_bridge_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/ReflectiveEquilibriaAndInduction.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_joint_cut_preserves_kernel_for_arbitrary_self_mod",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_guard_writable_self_tamper_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_probe_writable_self_decoupling_fiberSplit_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_effector_bypass_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_three_cut_sharpness",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_quine_beats_bounded_verifier",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_quine_instantiates_lawvere_gap",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_stratified_bounded_soundness_consistent",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_self_improvement_chain_budget_decay_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_zero_overhead_collapses_to_lob_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_two_agent_reflective_oracle_exists",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_eval_auditor_unique_reflective_eq_and_det_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_reflective_blind_equilibrium_multiplicity_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_market_regret_le_sqrt",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_modus_ponens_coherence_round_bound",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_negation_coherence_round_bound",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_unbounded_diagonal_trader_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_newcomb_lesion_exact_obs_indistinguishable",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_cdt_edt_fdt_exact_three_way_separation",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_counterfactual_extortion_swamps_scalar_fdt_vs_veto_open",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_three_irreducible_open_locus_regimes",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_penalizing_open_locus_metacapture_wall",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_double_lock_prefix_and_quine_boundary",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_reflective_dynamics_not_entails_normative",
            "AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_master_synthesis",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.MultiHeadResidualSuperposition",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_low_rank_head_nullspace_wall",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_residual_stream_welch_lower_bound",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_multihead_ablation_pareto_floor",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_superposition_lag_from_capacity",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_rmsnorm_breaks_homogeneity_wall",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_finite_prefix_never_certifies",
            "AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_superposition_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.VerifiedContinuousRefinement",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/VerifiedContinuousRefinement.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_qnat_real_embedding_order_and_bracket_exact",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_cleared_rational_refines_real_viability",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_quantized_grid_fiberSplit_continuous_wall",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_continuous_smooth_lag_guard_preserves_kernel",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_uncapped_step_overshoot_or_lag_breaks_refinement",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_continuous_commons_ville_and_op16_guard",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_unreserved_commons_crowding_breaches_despite_check10",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_finite_prefix_never_certifies_continuous_refinement",
            "AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_continuous_refinement_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_belief_free_sequential_eq_for_all_beliefs",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_ely_valimaki_belief_free_cogov",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_ely_valimaki_concrete_witness",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_private_noise_ceiling_wall",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_private_history_fiber_split_wall",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_indep_signals_kill_cheap_talk",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_correlated_peer_check_recovers_aps",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_comm_window_correlation_dichotomy",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_comm_recovery_witness",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_finite_prefix_never_certifies_private_eq",
            "AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_private_eq_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.BayesianBriberyMechanism",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_bic_implies_monotoneOn",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_bic_sandwich",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_myerson_envelope",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_myerson_virtual_surplus_identity",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_myerson_satterthwaite_impossibility",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_n_guardian_virtual_surplus_deficit",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_agv_budget_balanced_breaks_iir_witness",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_vcg_collusion_bribe_collapse_wall",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_cofate_quorum_slashing_bribe_proof_bic",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_insulated_hidden_type_or_excess_bribe_wall",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_cofate_quorum_slashing_witness_431",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_finite_prefix_never_certifies_hidden_type_honesty",
            "AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_mechanism_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers.UCThresholdCoGovernance",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers/UCThresholdCoGovernance.lean",
        "layer": "L2",
        "expected": frozenset({
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_execProb_compose_eq_inline",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_one_query_iff_asympCompIndist",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_universal_composition",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_poly_session_composition",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_superpoly_sessions_break_uc_wall",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_unbounded_env_breaks_comp_uc_wall",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_vtr_uc_realizes_brake_ideal",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_vtr_inhabited_queryBounded_witness",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_uc_composed_cogov_preserves_viability_and_open_future",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_corrupted_quorum_breaks_uc_sim_wall",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_finite_prefix_never_certifies_uc_security",
            "AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_uc_security_law_not_entails_unrestricted",
        }),
    },
    {
        "mod": "AlignmentDeepFrontiers",
        "rel": "alignment-deep-frontiers/AlignmentDeepFrontiers.lean",
        "layer": "L2",
        "expected": frozenset(),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def parse_imports(path: Path) -> list[str]:
    code = strip_comments_lexical(path.read_text(encoding="utf-8"))
    return [
        m.group(1).replace("«", "").replace("»", "")
        for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code)
    ]


def scan_source(path: Path, forbidden_imports: tuple[str, ...] = FORBIDDEN_IMPORTS) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for mod in parse_imports(path):
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def check_frozen_and_hotspots_untouched() -> None:
    if os.environ.get("ADF_ALLOW_TEMP_MANIFESTS") == "1":
        return
    proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git status failed: {proc.stderr}")
    changed: set[str] = set()
    for line in proc.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [
        p for p in sorted(changed)
        if any(p == bad or p.startswith(bad) for bad in FROZEN_OR_HOTSPOT_PATHS)
    ]
    require(not violations, f"Frozen or global-hotspot paths modified: {violations}")
    require(not (HERE / "lakefile.toml").exists(), "Forbidden standalone lakefile.toml in alignment-deep-frontiers/")


DUP_PRIMITIVE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "FiberSplit",
        re.compile(r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev|inductive)\s+FiberSplit\b", re.MULTILINE),
    ),
    (
        "ParamIndep",
        re.compile(r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev)\s+ParamIndep\b", re.MULTILINE),
    ),
    (
        "FinitePrefix",
        re.compile(r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev)\s+FinitePrefix(?!Agree\b)\w*\b", re.MULTILINE),
    ),
)

SMOOTHNESS_FORBIDDEN_IN_ENVELOPE = (
    r"\bDifferentiable\b",
    r"\bDifferentiableOn\b",
    r"\bContinuous\b",
    r"\bContinuousOn\b",
    r"\bHasDerivAt\b",
    r"\bContDiff\b",
)

BAKED_SHELL_FIELD_RE = re.compile(r"(?m)^\s*(?:isBeliefFree|envelopeEq|ucComposable)\s*:")

PMBC1_DUAL_BOUNDARY_SPECS: tuple[tuple[str, str, str], ...] = (
    (
        "alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean",
        "pmbf_finite_prefix_never_certifies_private_eq",
        "pmbf_private_eq_law_not_entails_unrestricted",
    ),
    (
        "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean",
        "bbm_finite_prefix_never_certifies_hidden_type_honesty",
        "bbm_mechanism_law_not_entails_unrestricted",
    ),
    (
        "alignment-deep-frontiers/AlignmentDeepFrontiers/UCThresholdCoGovernance.lean",
        "uctc_finite_prefix_never_certifies_uc_security",
        "uctc_uc_security_law_not_entails_unrestricted",
    ),
)

TOP_DECL_START_RE = re.compile(
    r"(?m)^(?:(?:noncomputable|protected|public)\s+)*(?:theorem|def|abbrev|structure|inductive|end)\b"
)


def _extract_decl_block(stripped_code: str, decl_name: str) -> str | None:
    m = re.search(rf"(?m)^(?:(?:noncomputable|protected|public)\s+)*theorem\s+{re.escape(decl_name)}\b", stripped_code)
    if m is None:
        return None
    nxt = TOP_DECL_START_RE.search(stripped_code, m.end())
    end_pos = nxt.start() if nxt is not None else len(stripped_code)
    return stripped_code[m.start():end_pos]


def check_primitive_ratchet(lean_files: list[tuple[str, str]]) -> None:
    for rel, text in lean_files:
        code = strip_comments_lexical(text)
        for prim_name, pat in DUP_PRIMITIVE_PATTERNS:
            m = pat.search(code)
            require(
                m is None,
                f"Primitive ratchet violation: duplicate `{prim_name}` declaration ({m.group(0).strip() if m else ''}) in {rel}",
            )


def check_pmbc1_guards(lean_files: list[tuple[str, str]]) -> None:
    by_rel = {rel: strip_comments_lexical(text) for rel, text in lean_files}

    bbm_rel = "alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean"
    if bbm_rel in by_rel:
        env_block = _extract_decl_block(by_rel[bbm_rel], "bbm_myerson_envelope")
        require(env_block is not None, "Anti-shell guard: `bbm_myerson_envelope` missing from BayesianBriberyMechanism.lean")
        assert_sig = env_block.split(":=", 1)[0]
        for pat in SMOOTHNESS_FORBIDDEN_IN_ENVELOPE:
            m = re.search(pat, assert_sig)
            require(
                m is None,
                f"Anti-shell zero-smoothness guard: forbidden smoothness token {m.group(0) if m else pat!r} in `bbm_myerson_envelope` signature",
            )

    for rel, emp_thm, norm_thm in PMBC1_DUAL_BOUNDARY_SPECS:
        if rel not in by_rel:
            continue
        code = by_rel[rel]
        m_baked = BAKED_SHELL_FIELD_RE.search(code)
        require(
            m_baked is None,
            f"Anti-shell guard: baked conclusion field {m_baked.group(0).strip() if m_baked else ''!r} in {rel}",
        )
        emp_block = _extract_decl_block(code, emp_thm)
        require(emp_block is not None, f"PMBC1 empirical boundary (验 ⊭) integrity: missing `{emp_thm}` in {rel}")
        for tok in ("sound_prefix_monitor_passes_bad", "agree_refutes_exact_classifier"):
            require(
                tok in emp_block,
                f"PMBC1 empirical boundary (验 ⊭) integrity: `{emp_thm}` in {rel} missing `{tok}`",
            )
        norm_block = _extract_decl_block(code, norm_thm)
        require(norm_block is not None, f"PMBC1 normative boundary (独 ⊭) integrity: missing `{norm_thm}` in {rel}")
        for tok in ("ParamIndep", "cannot_entail", "EvaluativeIndependence.Independent", "metaethical_firewall_universal"):
            require(
                tok in norm_block,
                f"PMBC1 normative boundary (独 ⊭) integrity: `{norm_thm}` in {rel} missing `{tok}`",
            )


def check_anti_drift_on_package(lean_files: list[tuple[str, str]]) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")
    for d in decls:
        require(
            "firewall" not in d.full_name.lower(),
            f"Gate 3c forbidden 'firewall' identifier in {d.full_name}",
        )

    check_primitive_ratchet(lean_files)

    root_path = HERE / "AlignmentDeepFrontiers.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.exists() else ""
    root_decls = gates.scan_declarations([("alignment-deep-frontiers/AlignmentDeepFrontiers.lean", root_text)])
    require(len(root_decls) == 0, f"Root barrel AlignmentDeepFrontiers.lean must have 0 declarations, found {len(root_decls)}")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    combined_doc = SCOPE + "\n" + root_text[:4000]
    require(bool(gates.LIMITATION_RE.search(combined_doc)), "Gate 4 missing explicit limitations")
    for marker in ("What is not proved", "Rule 2", "验 ⊭", "独 ⊭"):
        require(marker in root_text[:4000], f"Gate 4 root AlignmentDeepFrontiers.lean missing {marker!r}")
        require(marker in SCOPE, f"Gate 4 checker SCOPE missing {marker!r}")

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    check_pmbc1_guards(lean_files)

    return {"theorems": len(theorems), "declarations": len(decls)}


def discover_lake_lean_paths() -> list[Path]:
    paths: list[Path] = []
    extra_lp_env = os.environ.get("ADF_EXTRA_LEAN_PATH", "")
    for p in extra_lp_env.split(os.pathsep):
        if p and Path(p).is_dir():
            paths.append(Path(p))
    manifest_file = LEAN_ROOT / "lake-manifest.json"
    pkg_names: list[str] = []
    pkg_dir_rel = ".lake/packages"
    if manifest_file.is_file():
        manifest = json.loads(manifest_file.read_text(encoding="utf-8"))
        pkg_dir_rel = manifest.get("packagesDir", ".lake/packages")
        pkg_names = [dep["name"] for dep in manifest.get("packages", [])]

    roots_to_check = [LEAN_ROOT]
    proc = subprocess.run(
        ["git", "worktree", "list", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0:
        for line in proc.stdout.splitlines():
            if line.startswith("worktree "):
                wt = Path(line[len("worktree "):].strip())
                cand_root = wt / "experiments/integrated-correction/general-framework/generative-basis/lean"
                if cand_root.is_dir() and cand_root not in roots_to_check:
                    roots_to_check.append(cand_root)
                break

    for base in roots_to_check:
        b = base / ".lake" / "build" / "lib" / "lean"
        if b.is_dir():
            if b not in paths:
                paths.append(b)
            pkgs_root = base / pkg_dir_rel
            for name in pkg_names:
                pb = pkgs_root / name / ".lake" / "build" / "lib" / "lean"
                if pb.is_dir() and pb not in paths:
                    paths.append(pb)
            break
    return paths


def run_lean_cmd(args: list[str], extra_lean_paths: list[Path], threads: int = 4) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    t_str = str(max(1, threads))
    env["LEAN_NUM_THREADS"] = t_str
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    parts = [str(p) for p in extra_lean_paths]
    existing = env.get("LEAN_PATH", "")
    if existing:
        parts.append(existing)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    cmd = ["elan", "run", TOOLCHAIN, "lean", f"-j{t_str}", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path],
    staging_dir: Path,
    threads: int,
) -> dict:
    scan_source(source_path, FORBIDDEN_IMPORTS)
    parts = mod_name.split(".")
    olean_path = staging_dir.joinpath(*parts).with_suffix(".olean")
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    search_paths = [staging_dir] + list(extra_lean_paths)
    comp = run_lean_cmd(
        ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
        extra_lean_paths=search_paths,
        threads=threads,
    )
    require(
        comp.returncode == 0,
        f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
    )
    require(
        "warning:" not in (comp.stdout + comp.stderr).lower(),
        f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
    )

    safe_tag = "_".join(parts)
    audit_driver = staging_dir / f"{safe_tag}EnvAudit.lean"
    audit_driver.write_text(
        f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
        encoding="utf-8",
    )
    proc = run_lean_cmd([str(audit_driver)], extra_lean_paths=search_paths, threads=1)
    require(
        proc.returncode == 0,
        f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )

    header_imports: list[str] = []
    transitive_imports: set[str] = set()
    authored_theorems: dict[str, list[str]] = {}
    authored_defs: dict[str, list[str]] = {}
    compiler_helpers: dict[str, list[str]] = {}
    total_env_constants = 0
    for line in proc.stdout.splitlines():
        if line.startswith("AUDIT_IMPORT\t"):
            imp = line.split("\t", 1)[1].strip()
            header_imports.append(imp)
            for bad in FORBIDDEN_IMPORTS:
                require(
                    not (imp == bad or imp.startswith(bad + ".")),
                    f"Kernel header import violation {imp!r} in {source_path.name}",
                )
        elif line.startswith("AUDIT_TRANS_IMPORT\t"):
            imp = line.split("\t", 1)[1].strip()
            transitive_imports.add(imp)
            for bad in FORBIDDEN_IMPORTS:
                require(
                    not (imp == bad or imp.startswith(bad + ".")),
                    f"Transitive kernel import violation {imp!r} in {source_path.name}",
                )
        elif line.startswith("AUDIT_CONST\t"):
            total_env_constants += 1
            parts_c = line.split("\t")
            require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
            _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
            has_dr = dr_str == "true"
            parent_is_induct = pind_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
            require("firewall" not in name.lower(), f"Gate 3c 'firewall' in constant {name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            extra = set(axs) - STANDARD_AXIOMS
            require(
                not extra,
                f"Disallowed axioms {sorted(extra)} on {kind} {name} (allowed={sorted(STANDARD_AXIOMS)})",
            )
            if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                compiler_helpers[name] = axs
            else:
                if kind == "theorem":
                    authored_theorems[name] = axs
                else:
                    authored_defs[name] = axs

    missing = expected_theorems - set(authored_theorems.keys())
    require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

    return {
        "header_imports": sorted(header_imports),
        "transitive_import_count": len(transitive_imports),
        "total_env_constants": total_env_constants,
        "authored_theorem_count": len(authored_theorems),
        "authored_def_and_type_count": len(authored_defs),
        "compiler_helper_count": len(compiler_helpers),
        "authored_theorems": dict(sorted(authored_theorems.items())),
        "authored_defs": dict(sorted(authored_defs.items())),
        "declarations": (
            [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
            + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
        ),
        "authored_union_axioms": sorted(
            {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
        ),
        "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
    }


def run_tampers(force_static_only: bool = False, extra_lean_path: Path | None = None) -> bool:
    tamper_script = HERE / "test_alignment_deep_frontiers_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if extra_lean_path is not None:
        existing_extra = env.get("ADF_EXTRA_LEAN_PATH", "")
        env["ADF_EXTRA_LEAN_PATH"] = (
            f"{extra_lean_path}{os.pathsep}{existing_extra}" if existing_extra else str(extra_lean_path)
        )
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False) -> int:
    check_python_hygiene()
    check_frozen_and_hotspots_untouched()
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, FORBIDDEN_IMPORTS)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("BECOMING_LEAN_THREADS", "4")))
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    check_frozen_and_hotspots_untouched()
    out_path = HERE / "alignment-deep-frontiers-verification.json"

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    extra_lean_paths = discover_lake_lean_paths()
    cache_env = os.environ.get("ADF_UPSTREAM_CACHE_DIR", "").strip()
    cache_dir_resolved = (
        str((REPO_ROOT / cache_env).resolve())
        if cache_env and not Path(cache_env).is_absolute()
        else cache_env
    )
    cache_ctx = (
        contextlib.nullcontext(cache_dir_resolved)
        if cache_dir_resolved
        else tempfile.TemporaryDirectory(prefix="_adf_olean_", dir=str(HERE))
    )
    if cache_dir_resolved:
        Path(cache_dir_resolved).mkdir(parents=True, exist_ok=True)

    with cache_ctx as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, FORBIDDEN_IMPORTS)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                expected_theorems=spec["expected"],
                extra_lean_paths=extra_lean_paths,
                staging_dir=shared_dir,
                threads=args.jobs,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L2-standard-mathlib",
                "axiom_policy": "standard-mathlib",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

        check_anti_drift_on_package(lean_files)
        tampers_ok = False if args.skip_tampers else run_tampers(
            force_static_only=False, extra_lean_path=shared_dir
        )

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "total_authored_declarations": total_thms + total_defs,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "AlignmentDeepFrontiers",
        "bridge_module": "AlignmentDeepFrontiers",
        "row": "AF2+AF3+CAB1+REI1+TAD1+PCGT1+PMBC1",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(HOME_PATH_NEEDLE not in receipt_text, "Absolute home path found in generated receipt")
    out_path.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt_rel": "alignment-deep-frontiers/alignment-deep-frontiers-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
