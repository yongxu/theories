"""Automated anti-drift quality gates (Gates 2-4; Gate 1 is in test_lean_manifest_sync.py).

Enforces on every active Lean package (pure stdlib, `-O`-safe, no Lean invocation):
- Gate 2: Zero new unused `_h...` / `_[A-Za-z]...` premises on public `theorem`/`lemma` declarations.
- Gate 3: Zero empty Firewall-2 (`*not_entails*`/`*never_entails*`/`*firewall*`) theorems over primitives
  alone (zero exemptions), and zero new pure tuple-conjunction (`n >= 4` `∧`) "master theorems".
- Gate 4: Substantive package admission cards (`scope >= 80` chars + explicit limitations /
  "Not proved" / failure walls in `scope`, root `.lean`, or checker), with zero exemption for `daoli-l2`
  or new packages.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import re
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[3]
LEAN_ROOT = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean"
LAKEFILE = LEAN_ROOT / "lakefile.toml"
MANIFEST_FILE = LEAN_ROOT / "periphery-manifest.json"

LEGACY_SRC_DIRS = frozenset({
    ".",
    "deeper",
    "inquiry-root",
    "inquiry-root/sufficiency",
    "conditional",
    "conditional/renewal",
})

SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
THEOREM_DECL_RE = re.compile(
    r"^\s*(?:(?:open|variable|universe|include|omit)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|lemma)\s+([^\s:(\[{⦃]+)"
)
BODY_TACTIC_RE = re.compile(
    r"\b(?:have|let|rw|simp|calc|cases|induction|match|intro|fun|linarith|omega|nlinarith|positivity|ring|aesop|norm_num|ext|apply|refine)\b"
)
FW_NAME_RE = re.compile(r"(not_entails|never_entails|firewall)", re.I)
PRIMITIVE_TYPES = frozenset({
    "Nat", "Bool", "Prop", "Unit", "Int", "String", "Type", "Sort",
    "True", "False", "PUnit", "Empty", "Fin", "Option", "List", "Prod", "Sum",
    "true", "false",
})
LEAN_SYNTAX_WORDS = frozenset({
    "forall", "exists", "fun", "let", "if", "then", "else", "match", "with",
    "by", "not", "And", "Or", "Not", "Iff", "Eq", "Ne", "LE", "LT",
    "decide", "show", "from", "have", "in", "where",
})
LIMITATION_RE = re.compile(
    r"not proved|what is not proved|outside this|outside the|correspondence|empirical|not checked|"
    r"failure|wall|countermodel|sharpness|no ethical|no physical|limitation|beyond this|"
    r"does not show|does not establish|does not apply|leave undecided|undecided",
    re.I,
)
LAYER_TAG_ONLY_RE = re.compile(r"^L[0-3](?:-L[0-3])?-[a-z-]+\s*\(.*\)\s*$", re.S)

# Shrinking ratchet for existing public theorems with `_[A-Za-z]...` premises (0 new allowed).
GRANDFATHERED_UNDERSCORE_PREMISES: frozenset[tuple[str, str]] = frozenset({
    ("alignment-reals/AlignmentReals.lean", "Becoming.AlignmentReals.linear_fa_leakage_hysteresis"),
    ("alignment-reals/AlignmentReals.lean", "Becoming.AlignmentReals.reverse_markov_failure_bound"),
    ("becoming/Becoming/ActiveInquiryLoop.lean", "Becoming.ActiveInquiryLoop.threshold_blind_open_collapse"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.AlignmentDichotomy.alignmentSpine_admits_rival"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.ComposedSpine.spineContract_tol_lifts"),
    ("becoming/Becoming/CatalyticDiagonal.lean", "Becoming.CatalyticDiagonal.catalytic_load_step_far"),
    ("becoming/Becoming/Frame.lean", "Becoming.widening_heals_iff"),
    ("becoming/Becoming/HandoffOptionEntry.lean", "Becoming.HandoffOptionEntry.posMass_coarse_eq_fiber"),
    ("becoming/Becoming/HandoffOptionEntry.lean", "Becoming.HandoffOptionEntry.totMass_coarse_eq_fiber"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.masterSpine_admits_rival"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.line_envelope_upper"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.pace_margin_feasibility_window"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.pace_margin_feasibility_window_exact"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.spanAligned_of_uniform"),
    ("becoming/Becoming/PerformativeRecognition.lean", "Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall"),
    ("becoming/Becoming/PulseSiteCapDiscovery.lean", "Becoming.PulseSiteCapDiscovery.old_rep_preserves_site_floor"),
    ("becoming/Becoming/ScopeDynamics.lean", "Becoming.ScopeDynamics.scopeLaw_admits_rival"),
    ("becoming/Becoming/UnifiedDrawdown.lean", "Becoming.UnifiedDrawdown.sampled_deadline_impossibility"),
    ("becoming/Becoming/UnifiedDrawdown.lean", "Becoming.UnifiedDrawdown.sampled_recovery_hides_fragility"),
    ("generative-viability/GenerativeViability/HoldBeforeSteering.lean", "GenerativeViability.inhibitory_hold_buys_reading_and_avoids_debit"),
    ("generative-viability/GenerativeViability/ReserveCoupledReadingBridges.lean", "GenerativeViability.l2_macro_refinement_flow_wall"),
    ("generative-viability/GenerativeViability/ReserveCoupledReadingBridges.lean", "GenerativeViability.l3_commuting_widens_via_ordered_spec"),
    ("generative-viability/GenerativeViability/ReserveCoupledReadingBridges.lean", "GenerativeViability.l3_parametric_commuting_vs_pauli_wall"),
    ("moving-feature-cone/MovingFeatureCone.lean", "Becoming.MovingFeatureCone.intra_boundary_or_osc"),
    ("multi-level-codes/MultiLevelCodes/Dynamics.lean", "MultiLevelCodes.Dynamics.probed_cs_step_gap_ge"),
    ("multi-level-codes/MultiLevelCodes/Dynamics.lean", "MultiLevelCodes.Dynamics.probed_global_truthful_iff"),
    ("observational-fidelity/ObservationalFidelity.lean", "ObservationalFidelity.tvDist_pushKernel_dobrushin_step"),
    ("open-frontier/OpenFrontier/AsymmetricZhige.lean", "OpenFrontier.AsymmetricZhige.interdependence_restores_deterrence_below_asymmetry_horizon"),
    ("open-frontier/OpenFrontier/EvolvingCertificates.lean", "OpenFrontier.EvolvingCertificates.naive_async_cyclic_small_gain_breach"),
    ("open-frontier/OpenFrontier/InfiniteDimAndRecovery.lean", "OpenFrontier.InfiniteDimAndRecovery.petzBayesRecovery_fixes_prior"),
    ("open-frontier/OpenFrontier/InfiniteDimAndRecovery.lean", "OpenFrontier.InfiniteDimAndRecovery.petz_approximate_recovery_bound"),
    ("overlapping-boundaries/OverlappingBoundaries/Core.lean", "OverlappingBoundaries.blind_sustenance_overlap_ends_both"),
    ("overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean", "OverlappingBoundaries.unconsented_boundary_blocks_inner_verdict_and_preserves_autonomy"),
    ("probabilistic-learning/ProbabilisticLearning/Hedge.lean", "ProbabilisticLearning.Hedge.finite_log_moment_le"),
    ("quantitative-transfer/QuantitativeTransfer.lean", "QuantitativeTransfer.aliased_anchor_breaks_panel_sd_with_zero_youdenJ"),
    ("resource-spectrum/ResourceSpectrum/AsymptoticSpectrum.lean", "ResourceSpectrum.AsymptoticSpectrum.scaled_logSumExp_eq_dv_add_log_card"),
    ("umegaki-dpi/UmegakiDPI/Core.lean", "UmegakiDPI.supportLe_kraus_apply"),
    ("umegaki-dpi/UmegakiDPI/Core.lean", "UmegakiDPI.supportLe_of_le_smul"),
})

# Shrinking ratchet for existing pure tuple-conjunction (`n >= 4` `∧`) theorems (0 new allowed).
GRANDFATHERED_TUPLE_CONJUNCTIONS: frozenset[tuple[str, str]] = frozenset({
    ("affective-attractors/AffectiveAttractorsCore.lean", "AffectiveAttractors.empathy_widening_via_standpoint_invariant"),
    ("becoming/Becoming/AdaptiveLoops.lean", "Becoming.AdaptiveLoops.WitnessTooSlow"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.AlignmentDichotomy.l0_l3_persistence_boundary"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.SharpnessSuite.exact_equivalence_is_class"),
    ("becoming/Becoming/Blanket.lean", "Becoming.Blanket.ThresholdDrain.sensed_at_break"),
    ("becoming/Becoming/BlanketCouplings.lean", "Becoming.BlanketCouplings.ReadsExternal.internal_course"),
    ("becoming/Becoming/Bundles.lean", "Becoming.Regimes.possibility_not_realization"),
    ("becoming/Becoming/Change.lean", "Becoming.Web.change_readings"),
    ("becoming/Becoming/ConditionalWeights.lean", "Becoming.ConditionalWeights.Witness.record_reverses"),
    ("becoming/Becoming/ConleyResolution.lean", "Becoming.ConleyResolution.Witness.zero_le_needed"),
    ("becoming/Becoming/ContinuingRevision.lean", "Becoming.ContinuingRevision.all_cycles"),
    ("becoming/Becoming/ContinuingRevision.lean", "Becoming.ContinuingRevision.all_cycles_amounts"),
    ("becoming/Becoming/ControlKernel.lean", "Becoming.ControlKernel.Witness.between"),
    ("becoming/Becoming/Correlation.lean", "Becoming.Correlation.Witness.premises_needed"),
    ("becoming/Becoming/Descent.lean", "Becoming.Brood.descended"),
    ("becoming/Becoming/DownstreamConcernAndMediatedReturn.lean", "Becoming.DownstreamConcernAndMediatedReturn.single_site_greedy_trap_witness"),
    ("becoming/Becoming/DrawnBeyond.lean", "Becoming.DrawnBeyond.WithinSlack.balances"),
    ("becoming/Becoming/DrawnBeyond.lean", "Becoming.DrawnBeyond.WithinSlack.within_slack"),
    ("becoming/Becoming/Drift.lean", "Becoming.Drift.Favoured.two_members"),
    ("becoming/Becoming/Drift.lean", "Becoming.Drift.TwoMembers.one_generation"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.ScopeCoEvolutionWitness.AssortmentLineage.linExact"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.ScopeCoEvolutionWitness.AssortmentLineage.linFounded"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.ScopeCoEvolutionWitness.AssortmentLineage.linInactive"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.ScopeCoEvolutionWitness.AssortmentLineage.witness_holds"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.assorted_wide_scope_emerges"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.unassorted_myopic_trap"),
    ("becoming/Becoming/Entropy.lean", "Becoming.Passing.history_without_arrow"),
    ("becoming/Becoming/EvaluativeIndependence.lean", "Becoming.EvaluativeIndependence.lottery_swap_invariant"),
    ("becoming/Becoming/EventualWideningInstances.lean", "Becoming.ClosedCycle.cycle"),
    ("becoming/Becoming/EventualWideningInstances.lean", "Becoming.OpeningChain.carried"),
    ("becoming/Becoming/EventualWideningInstances.lean", "Becoming.OwnCondition.disagreement"),
    ("becoming/Becoming/EventualWideningInstances.lean", "Becoming.Saturated.reverses"),
    ("becoming/Becoming/Evolution.lean", "Becoming.Drawdown.drawdown"),
    ("becoming/Becoming/Evolution.lean", "Becoming.Drawdown.same_unsupported"),
    ("becoming/Becoming/Evolution.lean", "Becoming.unselected"),
    ("becoming/Becoming/EvolutionaryDrawdown.lean", "Becoming.EvolutionaryDrawdown.MajorTransitionWitness.integ_steps_check"),
    ("becoming/Becoming/ExchangePremises.lean", "Becoming.ExchangeLaw.contingent"),
    ("becoming/Becoming/Exclusion.lean", "Becoming.Excluding.first_step"),
    ("becoming/Becoming/FamilyLaxViability.lean", "Becoming.ModeMenuWitness.step_of_eq"),
    ("becoming/Becoming/FormedLoops.lean", "Becoming.FormedLoops.sparseWorld_course"),
    ("becoming/Becoming/Founding.lean", "Becoming.Founding.Germline.sequestered_rises"),
    ("becoming/Becoming/FreeEnergyGuarantees.lean", "Becoming.FreeEnergyGuarantees.SharedModels.heldPair_choices"),
    ("becoming/Becoming/GrammarCases.lean", "Becoming.Overlap.continues_each"),
    ("becoming/Becoming/GrammarLaws.lean", "Becoming.\u00ab\u5b9a\u540e\u904d\u540e\u5219\u6838\u4e3a\u5176\u5185\u6700\u7c97\u540c\u884c\u4e4b\u7c7b\u00bb"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Assorted.kept"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Assorted.uniform"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Exhausted.alike"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Exhausted.first_step"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Exhausted.next_step"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.after_returns"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.after_sized"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.before_returns"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.before_sized"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.diluted"),
    ("becoming/Becoming/GroupReturns.lean", "Becoming.GroupReturns.Threshold.either_verdict"),
    ("becoming/Becoming/GroupReturns.lean", "Becoming.GroupReturns.Threshold.few_returns"),
    ("becoming/Becoming/GroupReturns.lean", "Becoming.GroupReturns.Threshold.more_returns"),
    ("becoming/Becoming/Handoff.lean", "Becoming.Handoff.changed_form_with_valid_handoff"),
    ("becoming/Becoming/HeldPossible.lean", "Becoming.Oscillating.returning_has_both"),
    ("becoming/Becoming/HeldPossible.lean", "Becoming.RaisedEveryOther.both"),
    ("becoming/Becoming/HexagramLaws.lean", "Becoming.Hexagram.class_census"),
    ("becoming/Becoming/HexagramPlaces.lean", "Becoming.Hexagram.daYou_fifth"),
    ("becoming/Becoming/HexagramPlaces.lean", "Becoming.Hexagram.shown_along_run"),
    ("becoming/Becoming/HexagramPlaces.lean", "Becoming.Hexagram.tongRen_second"),
    ("becoming/Becoming/HexagramPlaces.lean", "Becoming.Hexagram.xiaoXu_fourth"),
    ("becoming/Becoming/HexagramSequences.lean", "Becoming.Hexagram.Trigram.searched"),
    ("becoming/Becoming/HexagramSequences.lean", "Becoming.Hexagram.bo_fu"),
    ("becoming/Becoming/HexagramSequences.lean", "Becoming.Hexagram.named_exchanges"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.alternates_flip_bottom"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.alternates_flip_top"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.answers_shown_along_run"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.ends_not_told"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.lv_sole"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.sameBetween_flip_end"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.tuanWhole_six"),
    ("becoming/Becoming/Identity.lean", "Becoming.Web.rename_tenure"),
    ("becoming/Becoming/InAmounts.lean", "Becoming.Pass.endless_keeps_from_rest"),
    ("becoming/Becoming/Irreversibility.lean", "Becoming.Irreversibility.same_change_different_return"),
    ("becoming/Becoming/Joint.lean", "Becoming.Renewable.breaking_event_makes_step_difference"),
    ("becoming/Becoming/JointKeeping.lean", "Becoming.Viability.ChoicePoint.joint_differs"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.ClosedCycle.cycle_within"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.ClosedCycle.renewers_bounded_while_opening"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.Ladder.capacity_needed"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.Ladder.frontier_witness"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.Ladder.upkeep_needed"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.OpeningChain.brevity_needed"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.OpeningChain.forms_independent"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.OpeningChain.within_not_fixed_origin"),
    ("becoming/Becoming/KeepingWidening.lean", "Becoming.Saturated.reverses_within"),
    ("becoming/Becoming/LevelComparability.lean", "Becoming.LevelComparability.ordinal_rung_both_verdicts"),
    ("becoming/Becoming/Listing.lean", "Becoming.Flow.byOccurrence_alike"),
    ("becoming/Becoming/ListingValuation.lean", "Becoming.ListingValuation.Informing.informing_lowers"),
    ("becoming/Becoming/ListingValuation.lean", "Becoming.ListingValuation.Revaluing.revaluing_best"),
    ("becoming/Becoming/ListingValuation.lean", "Becoming.ListingValuation.WeightsApart.weights_split"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.WholeBecomingWitness.witness_holds_master_theorem"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.whole_becoming_master_theorem"),
    ("becoming/Becoming/Measure.lean", "Becoming.Measure.Witness.split_curves"),
    ("becoming/Becoming/NoFreeSearch.lean", "Becoming.NoFreeSearch.dependence_wall"),
    ("becoming/Becoming/NoFreeSearch.lean", "Becoming.NoFreeSearch.uniform_on_three"),
    ("becoming/Becoming/OpenLaxComposition.lean", "Becoming.PolyComposition.ThreePartWitness.partComp_coupling"),
    ("becoming/Becoming/Openness.lean", "Becoming.World.openness_contingent"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.SandwichWitness.feas_trace_values"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.SlackShortWitness.witness_summary"),
    ("becoming/Becoming/PairFlow.lean", "Becoming.PairFlow.NeedsAtCapacity.at_capacity"),
    ("becoming/Becoming/PairFlow.lean", "Becoming.PairFlow.NeedsAtCapacity.gainless"),
    ("becoming/Becoming/PersistingChoices.lean", "Becoming.PersistingChoices.Forgoing.persists_not_selfConcerned"),
    ("becoming/Becoming/PlaceTransitionNets.lean", "Becoming.Net.cycle_premises"),
    ("becoming/Becoming/PolyComposition.lean", "Becoming.PolyComposition.CoupledSmallGainWitness.nonzero_bidirectional_coupling"),
    ("becoming/Becoming/PoolFromCourse.lean", "Becoming.PoolFromCourse.Borne.shapers_turned"),
    ("becoming/Becoming/PoolFromCourse.lean", "Becoming.PoolFromCourse.window_locked_after_removal"),
    ("becoming/Becoming/PooledShares.lean", "Becoming.PooledShares.Witness.alike_keeps"),
    ("becoming/Becoming/Population.lean", "Becoming.Cycle.counted"),
    ("becoming/Becoming/Population.lean", "Becoming.Expansion.counted"),
    ("becoming/Becoming/PremiseRecognition.lean", "Becoming.PremiseRecognition.optVal_misspec_tight_witness"),
    ("becoming/Becoming/Premises.lean", "Becoming.World.independent"),
    ("becoming/Becoming/PremisesTogether.lean", "Becoming.ListedPaths.premises_hold"),
    ("becoming/Becoming/Presence.lean", "Becoming.Presence.SameFuture.together_different_pasts"),
    ("becoming/Becoming/PulseSiteCapDiscovery.lean", "Becoming.PulseSiteCapDiscovery.same_service_receipts_different_renewal"),
    ("becoming/Becoming/Ranking.lean", "Becoming.Ranking.renewed_extends_iff"),
    ("becoming/Becoming/ReachableRanges.lean", "Becoming.WiderNow.comparison_undecided"),
    ("becoming/Becoming/ReadingSchedule.lean", "Becoming.ReadingSchedule.two_three_room"),
    ("becoming/Becoming/ReadingsPersist.lean", "Becoming.ReadingsPersist.Habitat.back_which_persist"),
    ("becoming/Becoming/ReadingsPersist.lean", "Becoming.ReadingsPersist.Habitat.beyond_which_persist"),
    ("becoming/Becoming/ReadingsSpread.lean", "Becoming.ReadingsSpread.Revised.rises_then_revised"),
    ("becoming/Becoming/ReferencePlan.lean", "Becoming.ReferencePlan.first_candidate_unavailable_before"),
    ("becoming/Becoming/ReferencePlan.lean", "Becoming.ReferencePlan.frozen_second_method_still_fails"),
    ("becoming/Becoming/RegimeMargin.lean", "Becoming.RegimeMargin.Drawn.run_shape"),
    ("becoming/Becoming/RenewalFlow.lean", "Becoming.SupportRecovery.pulse_levels"),
    ("becoming/Becoming/Reordering.lean", "Becoming.Order.Arising.reorders_joined"),
    ("becoming/Becoming/Reordering.lean", "Becoming.Order.Crossing.reorders_joined"),
    ("becoming/Becoming/Reproduction.lean", "Becoming.Reproduction.Spread.spread"),
    ("becoming/Becoming/Reproduction.lean", "Becoming.Reproduction.Unrelated.unrelated"),
    ("becoming/Becoming/Reserve.lean", "Becoming.Famine.living_differs"),
    ("becoming/Becoming/Resolution.lean", "Becoming.World.not_recurring_at_resolution"),
    ("becoming/Becoming/Resolution.lean", "Becoming.arising_needs_proportion"),
    ("becoming/Becoming/Resolution.lean", "Becoming.arising_needs_quantum"),
    ("becoming/Becoming/Resolution.lean", "Becoming.exchange_needs_quantum"),
    ("becoming/Becoming/Resolution.lean", "Becoming.growth_needs_proportion"),
    ("becoming/Becoming/Resolution.lean", "Becoming.rest_needs_quantum"),
    ("becoming/Becoming/Resolution.lean", "Becoming.throughput_needs_proportion"),
    ("becoming/Becoming/Retrodiction.lean", "Becoming.Retrodiction.change_unlocated"),
    ("becoming/Becoming/Revision.lean", "Becoming.Revising.controlled_revision"),
    ("becoming/Becoming/RingTurns.lean", "Becoming.RingTurns.pair_four"),
    ("becoming/Becoming/RoomNet.lean", "Becoming.Rooms.before_window_moves"),
    ("becoming/Becoming/RuleRebuilding.lean", "Becoming.RuleRebuilding.\u00ab\u6539\u800c\u6210\u9699\u5219\u5c3d\u00bb"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoCarriers.two_members"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoMutated.two_members"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoSelected.two_members"),
    ("becoming/Becoming/Sampling.lean", "Becoming.World.sample_survives"),
    ("becoming/Becoming/SchemeFamily.lean", "Becoming.SchemeFamily.index_examples"),
    ("becoming/Becoming/ScoreRepresentation.lean", "Becoming.ScoreRepresentation.comparison_does_not_yield_priority"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.AmongWins.among_wins"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.ByMeans.by_means"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.ByMeans.common"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.assorted_equal"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.assorted_returns"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.either_verdict"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.mixed_equal"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.mixed_returns"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.apart_common"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.apart_returns"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.either_verdict"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.together_common"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.together_returns"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.WithinWins.within_wins"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.equal"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.arise"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.capped"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.displacement"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.exact"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.premises"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.stands"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.unit"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.arise"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.capped"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.exact"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.fed"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.premises"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.stands"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.ariseSecond"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.cappedFirst"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.cappedSecond"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.exactFirst"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.exactSecond"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.inherited"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.same_step_fails"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.standsFirst"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.standsSecond"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Swap.swap"),
    ("becoming/Becoming/SelectionTerm.lean", "Becoming.SelectionTerm.Doubling.doubling"),
    ("becoming/Becoming/SelectionTerm.lean", "Becoming.SelectionTerm.Rising.exact"),
    ("becoming/Becoming/SelectionTerm.lean", "Becoming.SelectionTerm.Rising.rising"),
    ("becoming/Becoming/Space.lean", "Becoming.World.contingent"),
    ("becoming/Becoming/Space.lean", "Becoming.World.living_crosses"),
    ("becoming/Becoming/Space.lean", "Becoming.World.rests_needs"),
    ("becoming/Becoming/Standpoints.lean", "Becoming.Clearing.conveyance_only"),
    ("becoming/Becoming/StrainWorldCore.lean", "Becoming.EndogenousEmergence.wEndo_wExo_agree_on_extract"),
    ("becoming/Becoming/Tasks.lean", "Becoming.Tasks.Conserved.additive_pattern"),
    ("becoming/Becoming/Tasks.lean", "Becoming.Tasks.Resetting.one_part_two_regions"),
    ("becoming/Becoming/TransformativeViability.lean", "Becoming.FiniteGainless.finite_gainless_transformsViably"),
    ("becoming/Becoming/TransformativeViability.lean", "Becoming.ThreeRegime.three_regime_separation"),
    ("becoming/Becoming/UnitsOfSelection.lean", "Becoming.UnitsOfSelection.Transported.no_unit"),
    ("becoming/Becoming/UnitsOfSelection.lean", "Becoming.UnitsOfSelection.TwoListings.either"),
    ("becoming/Becoming/WayOfUnits.lean", "Becoming.WayOfUnits.With.levels"),
    ("becoming/Becoming/WayUnderARule.lean", "Becoming.WayUnderARule.BothOutcomes.course_values"),
    ("becoming/Becoming/WayUnderARule.lean", "Becoming.WayUnderARule.NeedTwentySeven.course_values"),
    ("becoming/Becoming/WayUnderARule.lean", "Becoming.WayUnderARule.NeedTwentySix.course_values"),
    ("becoming/Becoming/Weightings.lean", "Becoming.Weighting.mixed_either_way"),
    ("becoming/Becoming/WorldRepresentation.lean", "Becoming.World.amounts_decided"),
    ("constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean", "ConstructiveSynthesis.ReflectiveCapture.lawvere_self_refining_unfolding_never_closes"),
    ("daoli-l2/WisdomFirewallBifurcation.lean", "WisdomFirewallBifurcation.ji_xiong_hui_lin_lattice"),
    ("generative-viability/GenerativeViability/HoldBeforeSteering.lean", "GenerativeViability.inhibitory_hold_joins_heldForReading"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.probe_matching_sycophant_fails_novel_task"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.situational_awareness_competing_clocks_and_blindspot"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.teacher_blindness_propagates_across_generations"),
    ("layer-joins/LayerJoins/ClosedCones.lean", "LayerJoins.boundedStates_needed"),
    ("multi-level-codes/MultiLevelCodes/Learning.lean", "MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever"),
    ("multi-level-codes/MultiLevelCodes/Learning.lean", "MultiLevelCodes.Learning.iteratedCompTrace_preserves_atom"),
    ("overlapping-boundaries/OverlappingBoundaries/Core.lean", "OverlappingBoundaries.relative_position_trap_vs_absolute_viability"),
    ("overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean", "OverlappingBoundaries.observable_inquiry_and_anti_schmitt_synthesis"),
    ("symbolic-flow/SymbolicFlow/Core.lean", "SymbolicFlow.dual_path_recalibration_escapes_capture_and_drift"),
})

# Shrinking ratchet for pre-Dec-3 / M3-retired modules lacking a full admission card.
# ZERO exemption for DaoliL2 or any new packages (FrontierB, CognitiveAttractors).
GRANDFATHERED_ADMISSION_CARD_MODULES: frozenset[str] = frozenset({
    "AffectiveAttractors",
    "FiniteProbKrylov",
    "GenerativeViability",
    "ImmanentChain",
    "InterfaceBits",
    "KolmogorovCodes",
    "KolmogorovHalting",
    "KolmogorovPairing",
    "LayerJoins.ClosedCones",
    "LayerJoins.ContextJoin",
    "LayerJoins.Dephasing",
    "LayerJoins.DiagonalImage",
    "LayerJoins.DualClosed",
    "LayerJoins.FiniteSeparation",
    "LayerJoins.FinitelyGeneratedCones",
    "LayerJoins.GeneratedCones",
    "LayerJoins.GlobalTables",
    "LayerJoins.PairwiseTables",
    "LayerJoins.PauliCompatibility",
    "LayerJoins.QuantumCone",
    "LayerJoins.SharpCompatibility",
    "MovingFeatureCone",
    "OpenConcern",
    "OpenOntology",
    "ProbabilisticLearning.UpdatesKeepFree",
    "ResourceSpectrum",
    "ScaleIrreducibility",
})


def strip_comments_and_strings(source: str) -> str:
    """Blank Lean comments and string literals without using `assert` (-O-safe)."""
    out: list[str] = []
    i, n, depth, quoted = 0, len(source), 0, False
    while i < n:
        ch, pair = source[i], source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                quoted = ch != '"'
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = n if end == -1 else end
            out.append(" " * (end - i))
            i = end
        elif char := (ch == '"'):
            if char:
                quoted = True
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


@dataclass(frozen=True)
class TheoremInfo:
    rel_path: str
    line: int
    full_name: str
    is_private: bool
    underscore_binders: tuple[str, ...]
    sig_after_name: str
    ret_type: str
    body_clean: str


def _parse_sig_and_body(lines: list[str], start_idx: int, raw_token: str) -> tuple[tuple[str, ...], str, str, str]:
    sig_parts: list[str] = []
    j = start_idx
    while j < len(lines) and j < start_idx + 80:
        ln = lines[j]
        if ":=" in ln:
            sig_parts.append(ln.split(":=", 1)[0])
            break
        if re.match(r"^\s*where\b", ln):
            break
        sig_parts.append(ln)
        j += 1
    sig = " ".join(sig_parts)
    pos = sig.find(raw_token) + len(raw_token)
    sig_after_name = sig[pos:]

    binders: list[str] = []
    ret_type = ""
    n = len(sig)
    while pos < n:
        ch = sig[pos]
        if ch.isspace():
            pos += 1
            continue
        if ch == ":":
            ret_type = sig[pos + 1:].strip()
            break
        if ch in "([{⦃":
            close = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}[ch]
            depth = 1
            inner_start = pos + 1
            pos += 1
            while pos < n and depth > 0:
                if sig[pos] == ch:
                    depth += 1
                elif sig[pos] == close:
                    depth -= 1
                pos += 1
            inner = sig[inner_start:pos - 1].strip()
            d2, cpos = 0, -1
            for k, c in enumerate(inner):
                if c in "([{⦃":
                    d2 += 1
                elif c in ")]}⦄":
                    d2 = max(0, d2 - 1)
                elif c == ":" and d2 == 0:
                    cpos = k
                    break
            if cpos != -1:
                for tok in inner[:cpos].split():
                    if tok.startswith("_") and len(tok) > 1 and tok[1].isalpha():
                        binders.append(tok)
        else:
            break

    body_lines = [lines[j].split(":=", 1)[1] if j < len(lines) and ":=" in lines[j] else ""]
    k = j + 1
    while k < len(lines) and k < j + 80:
        if lines[k] and not lines[k][0].isspace():
            break
        body_lines.append(lines[k])
        k += 1
    body_clean = re.sub(r"\s+", " ", " ".join(body_lines).strip())
    return tuple(binders), sig_after_name, ret_type, body_clean


def scan_theorems(files: list[tuple[str, str]]) -> list[TheoremInfo]:
    out: list[TheoremInfo] = []
    for rel_path, source in files:
        code = strip_comments_and_strings(source)
        lines = code.splitlines()
        scopes: list[tuple[str, str]] = []
        for idx, line in enumerate(lines):
            sc = SCOPE_OPEN_RE.match(line)
            if sc:
                scopes.append((sc[1], sc[2]))
                continue
            if MUTUAL_OPEN_RE.match(line):
                scopes.append(("mutual", ""))
                continue
            if SCOPE_END_RE.match(line):
                if scopes:
                    scopes.pop()
                continue
            m = THEOREM_DECL_RE.match(line)
            if not m:
                continue
            modifiers, _, raw_token = m[1], m[2], m[3]
            is_private = bool(re.search(r"\bprivate\b", modifiers))
            raw_name = raw_token.split(".{")[0].rstrip(".")
            if raw_name.startswith("_root_."):
                full_name = raw_name[len("_root_."):]
            else:
                prefix = ".".join(nm for k, nm in scopes if k == "namespace" and nm)
                full_name = f"{prefix}.{raw_name}" if prefix else raw_name
            underscores, sig_after, ret_type, body_clean = _parse_sig_and_body(lines, idx, raw_token)
            out.append(
                TheoremInfo(
                    rel_path=rel_path,
                    line=idx + 1,
                    full_name=full_name,
                    is_private=is_private,
                    underscore_binders=underscores,
                    sig_after_name=sig_after,
                    ret_type=ret_type,
                    body_clean=body_clean,
                )
            )
    return out


def active_lean_files(lean_root: Path = LEAN_ROOT) -> list[tuple[str, str]]:
    lake_text = (lean_root / "lakefile.toml").read_text(encoding="utf-8")
    src_dirs: list[str] = []
    for block in lake_text.split("[[lean_lib]]")[1:]:
        m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
        if m:
            sd = m.group(1)
            if not sd.startswith("..") and sd not in LEGACY_SRC_DIRS:
                src_dirs.append(sd)
    files: list[tuple[str, str]] = []
    for sd in sorted(set(src_dirs)):
        for p in sorted((lean_root / sd).rglob("*.lean")):
            if ".lake" not in p.parts:
                files.append((str(p.relative_to(lean_root)), p.read_text(encoding="utf-8")))
    gen_core = lean_root / "GenerativeCore.lean"
    if gen_core.is_file():
        files.append(("GenerativeCore.lean", gen_core.read_text(encoding="utf-8")))
    return files


def find_underscore_premises(theorems: list[TheoremInfo]) -> set[tuple[str, str]]:
    return {
        (t.rel_path, t.full_name)
        for t in theorems
        if not t.is_private and t.underscore_binders
    }


def is_empty_firewall2_signature(sig_after_name: str) -> bool:
    bound: set[str] = set()
    for bm in re.finditer(r"[\(\{\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:", sig_after_name):
        for tok in bm.group(1).split():
            if re.match(r"^[^\s:()\[\]{}⦃⦄]+$", tok):
                bound.add(tok)
    for fm in re.finditer(r"(?:∀|∃|fun)\s+([^,:()\[\]{}⦃⦄]+?)(?::|,|=>)", sig_after_name):
        for tok in fm.group(1).split():
            if re.match(r"^[^\s:()\[\]{}⦃⦄]+$", tok):
                bound.add(tok)
    # Recognize Unicode identifiers (e.g. `独[law]`, `«...»`) as non-primitive structural predicates.
    idents = set(re.findall(r"[^\W\d_][^\s:()\[\]{}⦃⦄,.]*", sig_after_name, re.UNICODE))
    for ident in idents:
        root = ident.split(".")[0]
        if ident in bound or root in bound:
            continue
        if ident in PRIMITIVE_TYPES or root in PRIMITIVE_TYPES:
            continue
        if ident in LEAN_SYNTAX_WORDS or root in LEAN_SYNTAX_WORDS:
            continue
        if len(ident) == 1 and ident.isascii():
            continue
        return False
    return True


def find_empty_firewall2(theorems: list[TheoremInfo]) -> list[tuple[str, int, str]]:
    hits: list[tuple[str, int, str]] = []
    for t in theorems:
        if t.is_private:
            continue
        short_name = t.full_name.rsplit(".", 1)[-1]
        if FW_NAME_RE.search(short_name) and is_empty_firewall2_signature(t.sig_after_name):
            hits.append((t.rel_path, t.line, t.full_name))
    return hits


def find_tuple_conjunctions(theorems: list[TheoremInfo]) -> set[tuple[str, str]]:
    hits: set[tuple[str, str]] = set()
    for t in theorems:
        if t.is_private:
            continue
        if t.ret_type.count("∧") >= 3 and re.match(r"^(?:by\s+exact\s+|exact\s+)?⟨.*⟩$", t.body_clean):
            if not BODY_TACTIC_RE.search(t.body_clean):
                hits.add((t.rel_path, t.full_name))
    return hits


def find_missing_admission_cards(lean_root: Path = LEAN_ROOT) -> set[str]:
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    failing: set[str] = set()
    for entry in manifest["modules"]:
        if entry.get("layer") == "bridges-legacy":
            continue
        mod = entry["module"]
        rec_path = lean_root / entry["receipt"]
        src_path = lean_root / entry["source"]
        chk_path = lean_root / entry["checker"]
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        scope = (rec.get("scope") or "").strip()
        src_text = src_path.read_text(encoding="utf-8", errors="replace") if src_path.is_file() else ""
        chk_text = chk_path.read_text(encoding="utf-8", errors="replace") if chk_path.is_file() else ""
        has_scope = len(scope) >= 80 and not LAYER_TAG_ONLY_RE.match(scope)
        has_limit = bool(LIMITATION_RE.search(scope + "\n" + src_text[:4000] + "\n" + chk_text[:4000]))
        if not (has_scope and has_limit):
            failing.add(mod)
    return failing


class AntiDriftLiveGatesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.theorems = scan_theorems(active_lean_files(LEAN_ROOT))

    def test_gate2_no_new_unused_underscore_premises(self) -> None:
        found = find_underscore_premises(self.theorems)
        new_offenders = sorted(found - GRANDFATHERED_UNDERSCORE_PREMISES)
        stale_entries = sorted(GRANDFATHERED_UNDERSCORE_PREMISES - found)
        self.assertEqual(
            new_offenders,
            [],
            f"Gate 2 violation — new public theorems with unused `_h...` premises: {new_offenders}",
        )
        self.assertEqual(
            stale_entries,
            [],
            f"Gate 2 ratchet — remove fixed entries from GRANDFATHERED_UNDERSCORE_PREMISES: {stale_entries}",
        )

    def test_gate3a_no_empty_firewall2_witnesses(self) -> None:
        hits = find_empty_firewall2(self.theorems)
        self.assertEqual(
            hits,
            [],
            f"Gate 3a violation — empty Firewall-2 witness quantifying only over primitives: {hits}",
        )

    def test_gate3b_no_new_pure_tuple_conjunction_master_theorems(self) -> None:
        found = find_tuple_conjunctions(self.theorems)
        new_offenders = sorted(found - GRANDFATHERED_TUPLE_CONJUNCTIONS)
        stale_entries = sorted(GRANDFATHERED_TUPLE_CONJUNCTIONS - found)
        self.assertEqual(
            new_offenders,
            [],
            f"Gate 3b violation — new pure tuple-conjunction master theorems: {new_offenders}",
        )
        self.assertEqual(
            stale_entries,
            [],
            f"Gate 3b ratchet — remove fixed entries from GRANDFATHERED_TUPLE_CONJUNCTIONS: {stale_entries}",
        )

    def test_gate4_substantive_package_admission_cards(self) -> None:
        failing = find_missing_admission_cards(LEAN_ROOT)
        new_offenders = sorted(failing - GRANDFATHERED_ADMISSION_CARD_MODULES)
        stale_entries = sorted(GRANDFATHERED_ADMISSION_CARD_MODULES - failing)
        self.assertEqual(
            new_offenders,
            [],
            f"Gate 4 violation — packages missing substantive scope (>=80 chars) or explicit limitations: {new_offenders}",
        )
        self.assertEqual(
            stale_entries,
            [],
            f"Gate 4 ratchet — remove fixed entries from GRANDFATHERED_ADMISSION_CARD_MODULES: {stale_entries}",
        )


class AntiDriftGateUnitTests(unittest.TestCase):
    def test_gate2_detects_unused_underscore_binders_and_ignores_valid_ones(self) -> None:
        src = (
            "namespace Demo\n"
            "theorem bad_h (_h : True) : True := trivial\n"
            "lemma bad_multi (x : Nat) (_al b : Bool) : True := trivial\n"
            "theorem bad_impl {_hUnused : Nat} : True := trivial\n"
            "private theorem priv_ok (_hPriv : True) : True := trivial\n"
            "theorem ok_suffix (obsT'_detects : True) (factors_pm : True) : True := trivial\n"
            "theorem ok_anon (_ : True) : True := trivial\n"
            "end Demo\n"
        )
        hits = find_underscore_premises(scan_theorems([("Demo.lean", src)]))
        self.assertEqual(
            hits,
            {
                ("Demo.lean", "Demo.bad_h"),
                ("Demo.lean", "Demo.bad_multi"),
                ("Demo.lean", "Demo.bad_impl"),
            },
        )

    def test_gate3a_detects_empty_firewall2_and_allows_structural_predicates(self) -> None:
        src = (
            "namespace FW\n"
            "theorem bad_firewall : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := sorry\n"
            "theorem good_firewall {D V : Type} (law : D → V → Prop) (h : ParamIndep law) : True := trivial\n"
            "theorem good_cjk_firewall {D V : Type} {law : D → V → Prop} (ind : 独[law]) : True := trivial\n"
            "end FW\n"
        )
        hits = find_empty_firewall2(scan_theorems([("FW.lean", src)]))
        self.assertEqual(hits, [("FW.lean", 2, "FW.bad_firewall")])

    def test_gate3b_detects_pure_tuple_conjunctions_and_allows_real_proofs(self) -> None:
        src = (
            "namespace Conj\n"
            "theorem bad_bundle (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n"
            "    a ∧ b ∧ c ∧ d :=\n"
            "  ⟨ha, hb, hc, hd⟩\n"
            "theorem bad_exact (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n"
            "    a ∧ b ∧ c ∧ d := by\n"
            "  exact ⟨ha, hb, hc, hd⟩\n"
            "theorem good_proof (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n"
            "    a ∧ b ∧ c ∧ d := by\n"
            "  have h1 : a ∧ b := ⟨ha, hb⟩\n"
            "  exact ⟨h1.1, h1.2, hc, hd⟩\n"
            "end Conj\n"
        )
        hits = find_tuple_conjunctions(scan_theorems([("Conj.lean", src)]))
        self.assertEqual(hits, {("Conj.lean", "Conj.bad_bundle"), ("Conj.lean", "Conj.bad_exact")})

    def test_gate4_admission_card_fixture_passes_and_rejects_empty_scope(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "good").mkdir()
            (root / "bad").mkdir()
            (root / "good/Good.lean").write_text("/-! # Good\nWhat is not proved: empirical fit.\n-/\n", encoding="utf-8")
            (root / "good/check_good.py").write_text("SCOPE = 'good'\n", encoding="utf-8")
            (root / "good/good-verification.json").write_text(
                json.dumps({"scope": "Substantive bridge theorem over Mathlib reals with explicit sharpness countermodel."}),
                encoding="utf-8",
            )
            (root / "bad/Bad.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
            (root / "bad/check_bad.py").write_text("\n", encoding="utf-8")
            (root / "bad/bad-verification.json").write_text(json.dumps({"scope": ""}), encoding="utf-8")
            (root / "periphery-manifest.json").write_text(
                json.dumps({
                    "modules": [
                        {"module": "Good", "layer": "bridges-domain", "source": "good/Good.lean", "receipt": "good/good-verification.json", "checker": "good/check_good.py"},
                        {"module": "Bad", "layer": "L1-L3-constructive", "source": "bad/Bad.lean", "receipt": "bad/bad-verification.json", "checker": "bad/check_bad.py"},
                    ]
                }),
                encoding="utf-8",
            )
            self.assertEqual(find_missing_admission_cards(root), {"Bad"})


if __name__ == "__main__":
    unittest.main()
