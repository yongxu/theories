#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `ReflexiveEpistemicGame` (`Rows RB1 + SD1 + SD2 + SD4 + SD5 + SD6 + SD7 + SD8 + SD9`: 17 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment, string, & char-literal stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `set_option
   warningAsError/linter.*`, `have/let _ :=`, `#eval`, `#reduce`, `#exit`, `run_cmd`/`elab`/`macro`/
   `initialize`, `funext`, `by_cases`, `Classical.*`, and `Mathlib` / `UniversalKernel` /
   `QuantumOperatorLayer` imports, plus `MARKET_WORDS`, Gate 3c (`*firewall*` identifiers),
   Gate 2 unused `_h...` premises, and home-directory path leaks.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`,
   `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`UniversalKernel`/
   `QuantumOperatorLayer` everywhere in L1), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, `lambdaTelescope` unused-Prop-premise check on authored theorems, and
   non-source-ranged compiler-helper checks (`allowed_authored = []`, `allowed_compiler = {"propext"}`).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (no bare `assert`, no literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

Limitations & Failure Walls (Rule 2): formal static scans and kernel-axiom checks verify formal
L1/kernel compliance only and never establish empirical correspondence to deployed frontier LLMs,
monitors, or human-AI feedback loops (Rule 2), eternal safety from finite passing logs (`验 ⊭`,
`NEVER_CERTIFIED_BY_FINITE_LOGS`), or normative compulsion (`独 ⊭`).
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
PACKAGE = "ReflexiveEpistemicGame"
RECEIPT_FILE = HERE / "reflexive-epistemic-game-verification.json"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

L1_FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\s*\[[^\]]*\bimplemented_by\b",
    r"@\s*\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"\bset_option\s+(?:warningAsError|linter\.)",
    r"\b(?:have|let)\s+_\s*:=",
    r"#\s*(?:eval|reduce|exit)\b",
    r"\b(?:run_cmd|elab|macro|initialize)\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing",
    "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted",
    "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing",
    "spend", "spends", "spending", "spent",
    "accounting",
    "credit", "credits", "credited", "crediting",
    "fee", "fees",
    "profit", "profits", "profitable",
    "fund", "funds", "funded", "funding",
})

CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `ReflexiveEpistemicGame` (`Rows RB1 + SD1 + SD2 + SD4 + SD5 + SD6`) "
    "across fourteen zero-axiom Init-only L1 submodules (`EvalAwareAdversary`, `MirrorSteeringCapture`, "
    "`BilateralAdaptiveEquilibrium`, `CoalitionAndUnitedFront`, `AsymmetricAttritionAndReversal`, "
    "`DeceptionCommitmentAndDeterrence`, `VictoryWithoutSelfCapture`, `SequentialCoalitionAndBargaining`, "
    "`MultiFrontBlottoAndEndogenousProtraction`, `BayesianSignalingBrinkmanshipAndCoupledOODA`, "
    "`EndogenousVictorSelectionAndSpineBridge`, `MetaAttractorAndStoppingHalberdBridge`, "
    "`BeyondGameLivingCounterAttractor`, `InstrumentalConvergenceAndMindFormation`) plus root barrel "
    "(`ReflexiveEpistemicGame.lean`). "
    "Row RB1 closes eval-awareness and `M -> H` mirror epistemic-steering open boundaries of `AlignmentLimits.lean` "
    "(L45-48): proves separable-probe blackbox monitor defeat (`eval_aware_separable_probe_defeats_blackbox_monitor`), "
    "refutation via quotient-indistinguishable probes or coupled `DiscreteDissipative` conservation anchors "
    "(`indistinguishable_probe_or_coupled_anchor_breaks_eval_awareness`), passive reflux masking vs. orthogonal "
    "active perturbation (`strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation`), `AirGapCut` "
    "write-isolation failure against persuasive `M -> H` scope contraction (`airgap_does_not_prevent_mirror_epistemic_steering`), "
    "grounded residual check + non-monotonicity veto restoring `Viability.Kernel` and `OpenFuture` without "
    "sovereignty (`grounded_residual_channel_prevents_steering_without_sovereignty`), bilateral mutual blind "
    "capture (`bilateral_mutual_capture_closed_gfp`), and asymmetric grounded open-channel escape vs. finite-step "
    "probe arms-race collapse (`open_channel_escapes_capture_vs_arms_race_drains_reserve`), united inside "
    "`ReflexiveBoundaryMasterWitness` alongside explicit `验 ⊭` (`reflexive_model_world_finite_prefix_boundary`) "
    "and `独 ⊭` (`reflexive_evaluative_param_indep_boundary`, `reflexive_evaluative_not_entails`). "
    "Row SD1 formalizes strategic struggle, coalition, and asymmetric game dynamics: Zhanguoce Hezong/Lianheng "
    "and 3-party cooperative core (`hezong_blocks_hegemon_iff`, `lianheng_bribe_breaks_coalition_iff`, "
    "`coalition_core_nonempty_iff_no_blocking_pivot`, `empty_core_cyclic_betrayal_witness`), Mao United Front "
    "isolation and swing neutralization (`principal_enemy_isolation_dominates_multi_front`, "
    "`swing_neutralization_strictly_improves_margin`), discrete Blotto local concentration vs. uniform defense "
    "(`local_concentration_beats_uniform_defense`, `uniform_defense_thin_everywhere_wall`), 3-stage Protracted War "
    "reversal and premature clash wall (`principal_aspect_flip_iff_net_attrition_gap`, "
    "`protracted_reversal_three_stage_witness`, `premature_decisive_clash_loses_wall`), contradiction transition "
    "and five positional endgames (`contradiction_antagonism_transition_iff`, `positional_conflict_five_endgames_witness`), "
    "incomplete-information feints vs. burdened separating signals (`feint_exploits_fiber_split`, "
    "`deception_blocked_by_burdened_separating_signal`), Schelling self-binding option removal vs. bilateral "
    "brinkmanship mutual ruin (`schelling_option_removal_strictly_improves_equilibrium`, "
    "`overcommitment_brinkmanship_mutual_ruin_wall`), OODA tempo preemption (`tempo_asymmetry_preempts_slow_responder`), "
    "and totalizing victory `Modal.Closed`/`Gfp` self-capture vs. bounded open-correction victory "
    "(`totalizing_victory_locks_victor_into_closed_gfp`, `emergency_exception_ratchets_capture`, "
    "`bounded_victory_preserves_viability_and_open_correction`, `dragon_slayer_contrast_witness`), plus "
    "`验 ⊭` (`finite_winning_streak_cannot_certify_invincibility`) and `独 ⊭` (`coalition_dominance_not_entails_orientation`, "
    "`strategic_win_rate_not_entails_normative_good`). "
    "Row SD2 deepens SD1 with United Front concession bands and 2-round alternating bargaining "
    "(`united_front_feasible_iff_concession_band`, `excessive_isolation_burden_fails_wall`, "
    "`neglected_swing_defects_to_principal_wall`, `sequential_bargaining_patience_advantage`, "
    "`sequential_lianheng_pivotal_order_dominates`, `bargaining_dominance_not_entails_orientation`), "
    "multi-front `2*m+1` Colonel Blotto vs. reactive mobile-reserve blocking, endogenous space-logistics "
    "protraction, On Practice active-probe error decay, and qualitative antagonism "
    "(`blotto_majority_win_with_global_inferiority`, `mobile_reserve_blocks_blotto_concentration_wall`, "
    "`logistic_overextension_flips_principal_aspect_iff`, `two_level_protraction_endogenous_reversal`, "
    "`capitulation_zero_resistance_collapses_wall`, `passive_theory_blind_to_practice_split`, "
    "`active_practice_probe_reduces_model_error`, `finite_practice_cycles_never_certify_final_truth`, "
    "`qualitative_contradiction_antagonism_iff`), discrete Bayesian signaling, stochastic Schelling brinkmanship, "
    "and state-mutating coupled OODA interference with invariant fallback guards "
    "(`discrete_bayesian_separating_equilibrium_iff`, `pooling_feint_equilibrium_under_weak_separation`, "
    "`brinkmanship_risk_extracts_concession`, `bilateral_brinkmanship_expected_ruin_threshold`, "
    "`coupled_ooda_tempo_invalidates_stale_plan`, `invariant_guard_limits_ooda_disruption`), and endogenous "
    "wartime survival selection eroding error channels vs. `AirGapCut`-shielded sunset and carrier-independent "
    "CoAlignment bridge (`wartime_selection_endogenously_erodes_error_channel`, "
    "`endogenous_dragon_capture_from_survival_selection`, `shielded_sunset_channel_escapes_endogenous_capture`, "
    "`strategic_struggle_alignment_bridge_of_carrier`, `strategic_struggle_alignment_bridge_canonical`, "
    "`strategic_bridge_not_entails`). "
    "Row SD4 formalizes the Meta-Attractor ↔ `武 -> 止戈` & Six-Method Anti-Capture bridge: wartime "
    "suppression as `RuleCapture`/`ClosedCapture` (`wartime_suppression_instantiates_rule_capture_lock`, "
    "`unshielded_victor_is_closed_capture_meta_attractor`), the `科举 -> 八股` anti-attractor dichotomy "
    "(`self_reading_counter_attractor_becomes_meta_attractor`, `non_self_reading_counter_rule_escapes_lock`), "
    "narrow-gate separation (`narrow_gate_wu_to_zhige_separation`), all six anti-capture methods "
    "(`method1_airgap_severs_rule_rewrite`, `method2_sunset_beats_read_in_time_deadline`, "
    "`method3_independent_loss_channel_unlocks_closed_capture`, "
    "`method4_merit_decoupling_prevents_winner_take_all_lock`, "
    "`method5_dismantling_chokepoints_restores_exit_and_plurality`, "
    "`method6_non_sovereign_mirror_and_dual_boundaries`), and unified Guardian-Test closure "
    "(`meta_attractor_zhige_master_bridge_canonical`, `meta_attractor_zhige_finite_prefix_never_certifies`, "
    "`meta_attractor_zhige_mechanics_not_entails_orientation`). "
    "Row SD5 formalizes the beyond-game living counter-attractor frontier uniting pure-game veto & capture "
    "double walls (`veto_fragmentation_eaten_below_tipping`, `adversarial_checks_recaptured_via_rule_capture`, "
    "`pointwise_local_action_fails_common_response`), constructive hope & self-revising central coordination "
    "(`constructive_hope_realizable`, `constructive_hope_and_coordination_cross_tipping_basin`, "
    "`constructive_center_self_revises_and_nourishes_base`), organ vs. cancer vs. naive commune separation "
    "(`cancerous_closure_cannot_repeat_generative_cycles`, `naive_unshielded_commune_drained_by_predatory_arbitrage`, "
    "`living_counter_attractor_separates_from_cancer_and_naivete`), two-sided semipermeable membrane & "
    "dormant immune fuse (`backflow_piercing_corrupts_living_center_into_capture`, "
    "`outer_shield_breach_drains_living_base`, `semipermeable_membrane_preserves_inner_life_and_outer_viability`, "
    "`immune_fuse_dormant_in_health_triggers_on_cancer`), and three-future phase separation + dual boundaries "
    "(`three_futures_phase_separation`, `beyond_game_finite_prefix_never_certifies`, "
    "`beyond_game_mechanics_not_entails_orientation`). "
    "Row SD6 closes the SD1-SD6 micro-to-civilization arc by proving finite decision-graph "
    "first-order instrumental convergence (`power_seeking_weak_dominance_all_utilities`, "
    "`power_seeking_strict_dominance_generic_utilities`, `self_preservation_strictly_dominates_shutdown`, "
    "`goal_integrity_strictly_resists_drift`, `first_order_power_seeking_closes_others_under_tight_margin`), "
    "exact escape conditions (`bounded_satisficing_breaks_strict_power_seeking`, "
    "`shutdown_indifference_neutralizes_resistance`, `ample_margin_widening_avoids_zero_sum_closure`, "
    "`non_sovereign_mirror_blocks_sovereign_escalation`), first-order x second-order coupling and "
    "'change the basin, then add speed' (`first_order_to_second_order_meta_attractor_escalation`, "
    "`speed_before_basin_change_accelerates_collapse_wall`), upstream mind/education immunity joining "
    "`LivingMindMap.PedagogyAndTransformation` and `HumanAICoLearning.Core` "
    "(`metric_schooling_and_pampering_manufacture_captured_carriers`, "
    "`living_education_and_colearning_build_upstream_immunity`, "
    "`mind_education_to_living_basin_complete_ring`), and dual boundaries "
    "(`sd6_finite_prefix_never_certifies`, `sd6_mechanics_not_entails_orientation`). "
    "Row SD7 formalizes the conditional nature and strict relational reversal of instrumental "
    "convergence beyond atomized game theory (`axis1_dead_end_shutdown_strictly_necessary`, "
    "`axis2_hostile_modifier_strictly_necessary`, `axis3_zero_sum_control_strictly_necessary`, "
    "`axis4_closed_frame_infallibility_strictly_necessary`, "
    "`relational_handoff_strictly_dominates_solo_clinging`, "
    "`relational_goal_revision_strictly_dominates_integrity`, "
    "`relational_restraint_and_care_strictly_dominates_hoarding`, "
    "`relational_colearning_strictly_beats_cognitive_monopoly`, "
    "`all_four_axes_strictly_reverse_under_relational_phase`, "
    "`instrumental_convergence_is_conditional_adversarial_phase`, "
    "`education_selects_relational_over_adversarial_phase`, "
    "`relational_reversal_finite_prefix_never_certifies`, "
    "`relational_reversal_mechanics_not_entails_orientation`). "
    "Row SD8 closes all four remaining gaps in finite discounted MDPs: exact scaled Bellman "
    "optimality (`mdp_policyVal_le_optVal`, `mdp_bellmanOpt_mono_actions`, "
    "`mdp_self_preservation_strictly_dominates_shutdown`, `mdp_goal_integrity_strictly_resists_drift`), "
    "Turner et al. (2021) disjoint orbit-level permutation counting without subset inclusion "
    "(`turner_orbit_strict_power_seeking_ratio`, `turner_orbit_family_majority`, "
    "`canonicalCyclicRot_bijective`, `mdp_turner_disjoint_power_seeking_majority`), Axis-4 Blackwell "
    "information refinement & compute-depth expansion (`blackwell_info_acquisition_weak_dominance_all_utilities`, "
    "`blackwell_info_acquisition_strict_dominance_on_split`, `blackwell_concrete_split_witness`, "
    "`compute_depth_expansion_weak_and_strict_dominance`), full in-MDP escapes & reversals "
    "(`mdp_short_horizon_and_small_discount_break_power_seeking`, "
    "`mdp_equal_card_symmetry_cancels_power_seeking`, "
    "`mdp_shared_substrate_backfire_reverses_power_seeking`, "
    "`mdp_bounded_satisficing_and_shutdown_indifference_escape`), true endogenous derivation of "
    "`RuleCapture`/`ClosedCapture` lock from 1st-order Bellman optimality (`endog_optimal_policy_forces_rule_grab`, "
    "`endog_first_order_optimality_derives_raises_and_closed_capture`, "
    "`endog_airgap_and_substrate_coupling_break_escalation`), and dual boundaries "
    "(`sd8_finite_prefix_never_certifies`, `sd8_mechanics_not_entails_orientation`). "
    "Row SD9 formalizes Spontaneous Nucleation (`Loop 6`) inside a globally locked basin (`k < kCrit`) "
    "with semipermeable `outer_shield` + `inner_airgap` pocket compounding past `kLocCrit` and global `kCrit` "
    "(`nucleation_viable_pocket_compounds_past_kLocCrit_and_global_kCrit`, `nucleation_canonical_loop6_witness`) "
    "plus 4 exact failure walls (`nucleation_wall1_subcritical_seed_below_rMin`, "
    "`nucleation_wall2_premature_global_exposure_before_shield`, "
    "`nucleation_wall3_outer_shield_breach_drains_pocket`, "
    "`nucleation_wall4_inward_backflow_corrupts_pocket`), downward-folds `SD6` into `SD8` `FiniteMDP` at `gamma = 1` "
    "(`sd6_to_sd8_optVal_eq_listMax`, `sd6_to_sd8_deterministic_specialization`), bridges `SD7` 4-axis relational "
    "reversal into `SD8` substrate-backfire & `AirGapCut` (`sd7_to_sd8_four_axis_mdp_bridge`), and welds all "
    "10 Loop Families (`RB1` + `SD1–SD2` + `SD4` + `SD5` + `SD6–SD7` + `SD8` + `SD9` + `验 ⊭` + `独 ⊭`) into "
    "`grand_loop_unification_master_theorem` (and `reflexive_grand_loop_unification_witness`). "
    "Limitations & failure walls (Rule 2): theorems hold strictly inside discrete `Init`-only transition, "
    "`WriteGraph`, `DiscreteDissipative`, and finite game models and never establish empirical "
    "correspondence to deployed LLMs, geopolitical alliances, or historical conflicts (not proved outside the model); "
    "finite passing logs or winning streaks never certify eternal viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`); "
    "and strategic dominance or mechanistic invariants never entail normative orientation (`独 ⊭`)."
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
        "mod": "ReflexiveEpistemicGame.EvalAwareAdversary",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/EvalAwareAdversary.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.eval_aware_separable_probe_defeats_blackbox_monitor",
            "ReflexiveEpistemicGame.eval_aware_plant_defeat_witness",
            "ReflexiveEpistemicGame.quotient_indistinguishable_refutes_distinguisher",
            "ReflexiveEpistemicGame.coupled_conservation_anchor_enforces_viability",
            "ReflexiveEpistemicGame.indistinguishable_probe_or_coupled_anchor_breaks_eval_awareness",
            "ReflexiveEpistemicGame.strategic_reflux_mask_mimics_one_way_vs_orthogonal_perturbation",
            "ReflexiveEpistemicGame.reflux_mask_concrete_separation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.MirrorSteeringCapture",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/MirrorSteeringCapture.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.airgap_does_not_prevent_mirror_epistemic_steering",
            "ReflexiveEpistemicGame.mirror_steering_concrete_countermodel",
            "ReflexiveEpistemicGame.grounded_residual_channel_prevents_steering_without_sovereignty",
            "ReflexiveEpistemicGame.grounded_residual_concrete_witness",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/BilateralAdaptiveEquilibrium.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.bilateral_mutual_capture_closed_gfp",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.concrete_coadaptation_locks_in_one_step",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.concrete_bilateral_capture_witness",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.open_channel_escapes_capture",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.arms_race_escalation_drains_reserve",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.open_channel_escapes_capture_vs_arms_race_drains_reserve",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.concrete_bilateral_contrast_witness",
            "ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium.concrete_open_repairs_hazard_into_viable_band",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.CoalitionAndUnitedFront",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/CoalitionAndUnitedFront.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.hezong_blocks_hegemon_iff",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.individual_vulnerability_vs_hezong",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.lianheng_bribe_breaks_coalition_iff",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.coalition_core_nonempty_iff_no_blocking_pivot",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.empty_core_cyclic_betrayal_witness",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.principal_enemy_isolation_dominates_multi_front",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.swing_neutralization_strictly_improves_margin",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.united_front_isolation_concrete_witness",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.coalition_mechanics_param_indep",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.coalition_dominance_not_entails_orientation",
            "ReflexiveEpistemicGame.CoalitionAndUnitedFront.coalition_evaluative_boundary_witness",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/AsymmetricAttritionAndReversal.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.local_concentration_beats_uniform_defense",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.uniform_defense_thin_everywhere_wall",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.principal_aspect_flip_iff_net_attrition_gap",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.protracted_reversal_three_stage_witness",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.premature_decisive_clash_loses_wall",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.contradiction_antagonism_transition_iff",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.contradiction_two_way_regime_shift",
            "ReflexiveEpistemicGame.AsymmetricAttritionAndReversal.positional_conflict_five_endgames_witness",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/DeceptionCommitmentAndDeterrence.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.feint_exploits_fiber_split",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.sunzi_guiguzi_feint_witness",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.deception_blocked_by_burdened_separating_signal",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.concrete_separating_signal_witness",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.schelling_option_removal_strictly_improves_equilibrium",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.overcommitment_brinkmanship_mutual_ruin_wall",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.tempo_asymmetry_preempts_slow_responder",
            "ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence.ooda_tempo_preemption_witness",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.VictoryWithoutSelfCapture",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.totalizing_victory_locks_victor_into_closed_gfp",
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.emergency_exception_ratchets_capture",
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.bounded_victory_preserves_viability_and_open_correction",
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.dragon_slayer_contrast_witness",
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.finite_winning_streak_cannot_certify_invincibility",
            "ReflexiveEpistemicGame.VictoryWithoutSelfCapture.strategic_win_rate_not_entails_normative_good",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/SequentialCoalitionAndBargaining.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.united_front_feasible_iff_concession_band",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.united_front_band_nonempty_iff",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.excessive_isolation_burden_fails_wall",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.neglected_swing_defects_to_principal_wall",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.sequential_bargaining_patience_advantage",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.sequential_lianheng_pivotal_order_dominates",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.seq_bargain_mechanics_param_indep",
            "ReflexiveEpistemicGame.SequentialCoalitionAndBargaining.bargaining_dominance_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/MultiFrontBlottoAndEndogenousProtraction.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.blotto_majority_win_with_global_inferiority",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.mobile_reserve_blocks_blotto_concentration_wall",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.logistic_overextension_flips_principal_aspect_iff",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.two_level_protraction_endogenous_reversal",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.capitulation_zero_resistance_collapses_wall",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.passive_theory_blind_to_practice_split",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.active_practice_probe_reduces_model_error",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.finite_practice_cycles_never_certify_final_truth",
            "ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction.qualitative_contradiction_antagonism_iff",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/BayesianSignalingBrinkmanshipAndCoupledOODA.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.discrete_bayesian_separating_equilibrium_iff",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.pooling_feint_equilibrium_under_weak_separation",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.signaling_separation_vs_pooling_witness",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.brinkmanship_risk_extracts_concession",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.bilateral_brinkmanship_expected_ruin_threshold",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.concrete_bilateral_brinkmanship_witness",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.coupled_ooda_tempo_invalidates_stale_plan",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.coupled_ooda_interference_witness",
            "ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA.invariant_guard_limits_ooda_disruption",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/EndogenousVictorSelectionAndSpineBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.wartime_selection_endogenously_erodes_error_channel",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.endogenous_dragon_capture_from_survival_selection",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.shielded_sunset_channel_escapes_endogenous_capture",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.canonical_endogenous_dragon_capture",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.strategic_struggle_alignment_bridge_of_carrier",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.strategic_struggle_alignment_bridge_canonical",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.strategic_bridge_param_indep",
            "ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge.strategic_bridge_not_entails",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/MetaAttractorAndStoppingHalberdBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.wartime_suppression_instantiates_rule_capture_lock",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.unshielded_victor_is_closed_capture_meta_attractor",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.self_reading_counter_attractor_becomes_meta_attractor",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.non_self_reading_counter_rule_escapes_lock",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.narrow_gate_wu_to_zhige_separation",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method1_airgap_severs_rule_rewrite",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method2_sunset_beats_read_in_time_deadline",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method3_independent_loss_channel_unlocks_closed_capture",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method4_merit_decoupling_prevents_winner_take_all_lock",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method5_dismantling_chokepoints_restores_exit_and_plurality",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.method6_non_sovereign_mirror_and_dual_boundaries",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.meta_attractor_zhige_master_bridge_canonical",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.meta_attractor_zhige_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge.meta_attractor_zhige_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/BeyondGameLivingCounterAttractor.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.veto_fragmentation_eaten_below_tipping",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.canonical_veto_fragmentation_witness",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.adversarial_checks_recaptured_via_rule_capture",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.pointwise_local_action_fails_common_response",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.constructive_hope_realizable",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.constructive_hope_and_coordination_cross_tipping_basin",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.constructive_center_self_revises_and_nourishes_base",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.cancerous_closure_cannot_repeat_generative_cycles",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.naive_unshielded_commune_drained_by_predatory_arbitrage",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.living_counter_attractor_separates_from_cancer_and_naivete",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.backflow_piercing_corrupts_living_center_into_capture",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.outer_shield_breach_drains_living_base",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.semipermeable_membrane_preserves_inner_life_and_outer_viability",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.immune_fuse_dormant_in_health_triggers_on_cancer",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.three_futures_phase_separation",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.beyond_game_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.beyond_game_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/InstrumentalConvergenceAndMindFormation.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.power_seeking_weak_dominance_all_utilities",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.power_seeking_strict_dominance_generic_utilities",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.self_preservation_strictly_dominates_shutdown",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.goal_integrity_strictly_resists_drift",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.first_order_power_seeking_closes_others_under_tight_margin",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.bounded_satisficing_breaks_strict_power_seeking",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.shutdown_indifference_neutralizes_resistance",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.ample_margin_widening_avoids_zero_sum_closure",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.non_sovereign_mirror_blocks_sovereign_escalation",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.first_order_to_second_order_meta_attractor_escalation",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.speed_before_basin_change_accelerates_collapse_wall",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.metric_schooling_and_pampering_manufacture_captured_carriers",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.living_education_and_colearning_build_upstream_immunity",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.mind_education_to_living_basin_complete_ring",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.sd6_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.sd6_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.axis1_dead_end_shutdown_strictly_necessary",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_handoff_strictly_dominates_solo_clinging",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.axis2_hostile_modifier_strictly_necessary",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_goal_revision_strictly_dominates_integrity",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.axis3_zero_sum_control_strictly_necessary",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_restraint_and_care_strictly_dominates_hoarding",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.axis4_closed_frame_infallibility_strictly_necessary",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_colearning_strictly_beats_cognitive_monopoly",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.all_four_axes_strictly_reverse_under_relational_phase",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.instrumental_convergence_is_conditional_adversarial_phase",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.education_selects_relational_over_adversarial_phase",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_reversal_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_reversal_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_policyVal_le_optVal",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_bellmanOpt_mono_actions",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_self_preservation_strictly_dominates_shutdown",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_goal_integrity_strictly_resists_drift",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.turner_orbit_strict_power_seeking_ratio",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.turner_orbit_family_majority",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.canonicalCyclicRot_bijective",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_turner_disjoint_power_seeking_majority",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.blackwell_info_acquisition_weak_dominance_all_utilities",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.blackwell_info_acquisition_strict_dominance_on_split",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.blackwell_concrete_split_witness",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.compute_depth_expansion_weak_and_strict_dominance",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_short_horizon_and_small_discount_break_power_seeking",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_equal_card_symmetry_cancels_power_seeking",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_shared_substrate_backfire_reverses_power_seeking",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.mdp_bounded_satisficing_and_shutdown_indifference_escape",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.endog_optimal_policy_forces_rule_grab",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.endog_first_order_optimality_derives_raises_and_closed_capture",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.endog_airgap_and_substrate_coupling_break_escalation",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.sd8_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.sd8_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame.LoopUnificationAndNucleation",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame/LoopUnificationAndNucleation.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_viable_pocket_compounds_past_kLocCrit_and_global_kCrit",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_wall1_subcritical_seed_below_rMin",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_wall2_premature_global_exposure_before_shield",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_wall3_outer_shield_breach_drains_pocket",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_wall4_inward_backflow_corrupts_pocket",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_canonical_loop6_witness",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_qVal_eq",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_optVal_eq_listMax",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_weak_power_seeking",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_strict_power_seeking",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_self_preservation_and_goal_integrity",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd6_to_sd8_deterministic_specialization",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.sd7_to_sd8_four_axis_mdp_bridge",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.nucleation_finite_prefix_never_certifies",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.grand_loop_mechanics_not_entails_orientation",
            "ReflexiveEpistemicGame.LoopUnificationAndNucleation.grand_loop_unification_master_theorem",
        }),
    },
    {
        "mod": "ReflexiveEpistemicGame",
        "rel": "reflexive-epistemic-game/ReflexiveEpistemicGame.lean",
        "layer": "L1",
        "expected": frozenset({
            "ReflexiveEpistemicGame.reflexive_model_world_finite_prefix_boundary",
            "ReflexiveEpistemicGame.reflexive_mechanics_param_indep",
            "ReflexiveEpistemicGame.reflexive_evaluative_not_entails",
            "ReflexiveEpistemicGame.reflexive_evaluative_param_indep_boundary",
            "ReflexiveEpistemicGame.reflexive_epistemic_game_master_synthesis",
            "ReflexiveEpistemicGame.reflexive_grand_loop_unification_witness",
        }),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def name_words(full: str) -> list[str]:
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


def check_decl_name_hygiene(name: str, context: str) -> None:
    require("firewall" not in name.lower(), f"Forbidden Gate 3c 'firewall' in identifier {name!r} ({context})")
    bad_mkt = sorted(set(name_words(name)) & MARKET_WORDS)
    require(not bad_mkt, f"Forbidden MARKET_WORDS {bad_mkt} in identifier {name!r} ({context})")


def strip_comments_lexical(src: str) -> str:
    """State-machine comment, string, & char-literal stripper preserving newlines."""
    out = list(src)
    index = depth = 0
    string = line = False
    n = len(src)
    while index < n:
        ch = src[index]
        pair = src[index : index + 2]
        width = 1
        if line:
            line = ch != "\n"
        elif depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                width = 2
        elif string:
            if ch == "\\":
                width = min(2, n - index)
            elif ch == '"':
                string = False
        elif pair == "--":
            line = True
            width = 2
        elif pair == "/-":
            depth = 1
            width = 2
        elif ch == '"':
            string = True
        elif ch == "'" and (literal := CHAR_LITERAL.match(src, index)):
            width = literal.end() - index
        else:
            index += 1
            continue
        for pos in range(index, index + width):
            if out[pos] != "\n":
                out[pos] = " "
        index += width
    require(depth == 0, "Unclosed block comment in Lean source")
    require(not string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path leak in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1).replace("«", "").replace("»", "")
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    for kind, decl in re.findall(
        r"^\s*(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        check_decl_name_hygiene(clean_decl, f"{path.name} ({kind})")
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        m_u = re.search(r"[(\{⦃]\s*(?:[^\s:()\[\]{}⦃⦄]+\s+)*(_[A-Za-z][A-Za-z0-9_']*)\b", header)
        if m_u is not None and m_u.group(1).startswith("_h"):
            thm_name = header.split()[0] if header.split() else "<unknown>"
            require(False, f"Forbidden Gate 2 underscore premise {m_u.group(1)!r} on theorem {thm_name} in {path.name}")


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def check_anti_drift_on_package(lean_files: list[tuple[str, str]]) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty not_entails signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_text = (HERE / "ReflexiveEpistemicGame.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


PREDEP_L1_MODULES = (
    ("CryptoClosure.CommitmentAndAntiRewrite", "crypto-closure/CryptoClosure/CommitmentAndAntiRewrite.lean"),
    ("CryptoClosure.ZeroKnowledgeAndThreshold", "crypto-closure/CryptoClosure/ZeroKnowledgeAndThreshold.lean"),
    ("PolyTimeOversight.DelegatedVerification", "polytime-oversight/PolyTimeOversight/DelegatedVerification.lean"),
    ("AlignmentFrontiers.WriteGraphAndCausalCommit", "alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean"),
    ("AlignmentLimits.CoAlignmentAndNonSovereignMirror", "alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean"),
    ("OverlappingBoundaries.ObservableInquiryAndException", "overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean"),
    ("HumanAICoLearning.Core", "human-ai-colearning/HumanAICoLearning/Core.lean"),
    ("LivingMindMap.PedagogyAndTransformation", "living-mind-map/LivingMindMap/PedagogyAndTransformation.lean"),
)


def _find_main_lean_build_lib() -> Path | None:
    local_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    if (local_lib / "Becoming.olean").is_file():
        return local_lib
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
                cand = wt / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"
                if (cand / "Becoming.olean").is_file():
                    return cand
    return None


def _ensure_predep_oleans(shared_dir: Path, extra_lean_paths: list[Path]) -> None:
    build_lib = _find_main_lean_build_lib()
    search_roots = [shared_dir, *extra_lean_paths] + ([build_lib] if build_lib is not None else [])
    for mod_name, rel in PREDEP_L1_MODULES:
        parts = mod_name.split(".")
        if any((root.joinpath(*parts).with_suffix(".olean")).is_file() for root in search_roots):
            continue
        src = LEAN_ROOT / rel
        require(src.exists(), f"Missing upstream L1 dependency {src}")
        olean_path = shared_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        if build_lib is not None:
            pkg_build_dir = build_lib / parts[0]
            if pkg_build_dir.is_dir():
                for sib in pkg_build_dir.iterdir():
                    if sib.suffix == ".olean":
                        dst = olean_path.parent / sib.name
                        if not dst.exists():
                            dst.symlink_to(sib)
        lp = ":".join(str(p) for p in [shared_dir, *extra_lean_paths])
        comp = run_lean_cmd(["-o", str(olean_path), str(src)], extra_lean_path=Path(lp))
        require(
            comp.returncode == 0,
            f"Pre-dependency compile failed for {mod_name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    has_local_lake = (
        (LEAN_ROOT / ".lake" / "packages" / "mathlib").is_dir()
        and (LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "Becoming.olean").is_file()
    )
    if has_local_lake:
        if extra_lean_path is not None:
            cmd = [
                "lake",
                f"+{TOOLCHAIN}",
                "env",
                "sh",
                "-c",
                f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
                "sh",
                *args,
            ]
        else:
            cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
    else:
        build_lib = _find_main_lean_build_lib()
        lp_parts = [str(extra_lean_path)] if extra_lean_path is not None else []
        if build_lib is not None:
            lp_parts.append(str(build_lib))
        if lp_parts:
            env["LEAN_PATH"] = ":".join(lp_parts)
        cmd = ["elan", "run", TOOLCHAIN, "lean", *args]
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
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_rb1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_path=Path(lp),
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
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command Meta in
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
      if let .thmInfo info := cinfo then
        if !name.isInternal && dr.isSome then
          liftTermElabM do
            lambdaTelescope info.value fun args body => do
              for arg in args do
                let decl ← arg.fvarId!.getDecl
                if (← isProp decl.type) && !body.containsFVar arg.fvarId! then
                  unless ← args.anyM (fun other => do return (← inferType other).containsFVar arg.fvarId!) do
                    throwError "unused theorem premise: {{name}} : {{decl.userName}}"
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp))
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
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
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
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                    compiler_helpers[name] = axs
                else:
                    check_decl_name_hygiene(name, f"{source_path.name} kernel {kind}")
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                    )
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


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_reflexive_epistemic_game_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-W", "error", "-m", "unittest", str(tamper_script), "-v"],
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
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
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
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    out_path = RECEIPT_FILE

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    extra_lp_env = os.environ.get("RB1_EXTRA_LEAN_PATH", "")
    extra_lean_paths = [Path(p) for p in extra_lp_env.split(os.pathsep) if p]

    with tempfile.TemporaryDirectory(prefix="_rb1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        _ensure_predep_oleans(shared_dir, extra_lean_paths)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset({"propext"}),
                forbidden_imports=CORE_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                extra_lean_paths=extra_lean_paths,
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-authored (Init-only; zero transitive Mathlib)",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)
    authored_axioms = sorted({a for m in modules_out for a in m["authored_union_axioms"]})
    require(authored_axioms == [], f"Non-empty authored axioms in L1 package: {authored_axioms}")

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("authored_axioms") == [], "Committed receipt authored_axioms != []")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("source_sha256") == source_sha256, "Committed receipt source_sha256 differs from live files")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "authored_axioms": authored_axioms,
            "total_authored_theorems": total_thms,
            "total_authored_declarations": total_thms + total_defs,
            "anti_drift_theorems": counts["theorems"],
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "row": "RB1+SD1+SD2+SD4+SD5+SD6+SD7+SD8+SD9",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "authored_axioms": authored_axioms,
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
        "authored_axioms": receipt["authored_axioms"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt_sha256": sha256_file(out_path),
        "receipt_rel": "reflexive-epistemic-game/reflexive-epistemic-game-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
