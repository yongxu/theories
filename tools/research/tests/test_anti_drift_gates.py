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

import ast
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[3]
LEAN_ROOT = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean"
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import audit_support  # noqa: E402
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
IN_PREFIX = r"(?:open|variable|universes?|include|omit|set_option)\b.*?\bin"
MODIFIER = r"(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)"
MODIFIER_LINE_RE = re.compile(rf"^\s*(?:(?:{IN_PREFIX})\s*)*((?:{MODIFIER}\s*)*)$")


def has_private_modifier(lines: list[str], idx: int, modifiers: str) -> bool:
    while True:
        if re.search(r"\bprivate\b", re.sub(r"@\[[^\]]*\]", "", modifiers)):
            return True
        idx -= 1
        if idx < 0:
            return False
        previous = MODIFIER_LINE_RE.fullmatch(lines[idx])
        if previous is None:
            return False
        modifiers = previous[1]


THEOREM_DECL_RE = re.compile(
    rf"^\s*(?:{IN_PREFIX}\s+)*((?:{MODIFIER}\s*)*)"
    r"(theorem|lemma)(?:\s+([^\s:(\[{⦃]+)|\s*$)"
)
ANY_DECL_RE = re.compile(
    rf"^\s*(?:{IN_PREFIX}\s+)*((?:{MODIFIER}\s*)*)"
    r"(theorem|lemma|def|abbrev|inductive|structure)(?:\s+([^\s:(\[{⦃]+)|\s*$)"
)
BODY_TACTIC_RE = re.compile(
    r"\b(?:have|let|rw|simp|calc|cases|induction|match|intro|fun|linarith|omega|nlinarith|positivity|ring|aesop|norm_num|ext|apply|refine)\b"
)
FW_NAME_RE = re.compile(r"(not_entails|never_entails|firewall)", re.I)
FIREWALL_BOILERPLATE_RE = re.compile(r"firewall", re.I)
IDENT_COMPONENT = r"(?:«[^»]+»|[^\W\d_][\w'!?]*)"
IDENT_RE = re.compile(rf"(?:_root_\.)?{IDENT_COMPONENT}(?:\.{IDENT_COMPONENT})*")
ETA_RE = re.compile(
    r"\bfun\s+((?:[A-Za-z_][\w']*\s+)+)=>\s*([A-Za-z_][\w.']*)((?:\s+[A-Za-z_][\w']*)+)(?=\s*[,⟩)])"
)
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
    r"not proved|what is not proved|outside this|outside the (?:proof|scope|model|frame|theorem|formalism)\b|correspondence|empirical|not checked|"
    r"failure|wall|countermodel|sharpness|no ethical|no physical|limitation|beyond this|"
    r"does not show|does not establish|does not apply|leave undecided|undecided",
    re.I,
)
LAYER_TAG_ONLY_RE = re.compile(r"^L[0-3](?:-L[0-3])?-[a-z-]+\s*\(.*\)\s*$", re.S)

# Shrinking ratchet for existing public theorems with `_[A-Za-z]...` premises (0 new allowed).
GRANDFATHERED_UNDERSCORE_PREMISES: frozenset[tuple[str, str]] = frozenset({
    ("alignment-reals/AlignmentReals.lean", "Becoming.AlignmentReals.linear_fa_leakage_hysteresis"),
    ("alignment-reals/AlignmentReals.lean", "Becoming.AlignmentReals.reverse_markov_failure_bound"),
    ("becoming/Becoming/ActiveInquiryLoop.lean", "Becoming.ActiveInquiryLoop.ActiveProbeWitness.gRegime_rises"),
    ("becoming/Becoming/ActiveInquiryLoop.lean", "Becoming.ActiveInquiryLoop.threshold_blind_open_collapse"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.AlignmentDichotomy.alignmentSpine_admits_rival"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.ComposedSpine.MasterSpineWitness.witnessTolLifts"),
    ("becoming/Becoming/AlignmentSpine.lean", "Becoming.AlignmentSpine.ComposedSpine.spineContract_tol_lifts"),
    ("becoming/Becoming/CatalyticDiagonal.lean", "Becoming.CatalyticDiagonal.catalytic_load_step_far"),
    ("becoming/Becoming/Frame.lean", "Becoming.widening_heals_iff"),
    ("becoming/Becoming/HandoffOptionEntry.lean", "Becoming.HandoffOptionEntry.posMass_coarse_eq_fiber"),
    ("becoming/Becoming/HandoffOptionEntry.lean", "Becoming.HandoffOptionEntry.totMass_coarse_eq_fiber"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.masterSpine_admits_rival"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.pace_margin_feasibility_window"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.pace_margin_feasibility_window_exact"),
    ("becoming/Becoming/PacedStock.lean", "Becoming.PacedStock.spanAligned_of_uniform"),
    ("becoming/Becoming/PerformativeRecognition.lean", "Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall"),
    ("becoming/Becoming/PulseSiteCapDiscovery.lean", "Becoming.PulseSiteCapDiscovery.old_rep_preserves_site_floor"),
    ("becoming/Becoming/ScopeDynamics.lean", "Becoming.ScopeDynamics.scopeLaw_admits_rival"),
    ("becoming/Becoming/UnifiedDrawdown.lean", "Becoming.UnifiedDrawdown.sampled_deadline_impossibility"),
    ("becoming/Becoming/UnifiedDrawdown.lean", "Becoming.UnifiedDrawdown.sampled_recovery_hides_fragility"),
    ("moving-feature-cone/MovingFeatureCone.lean", "Becoming.MovingFeatureCone.intra_boundary_or_osc"),
    ("observational-channels/ObservationalChannels/ObservationalFidelity.lean", "ObservationalFidelity.tvDist_pushKernel_dobrushin_step"),
    ("probabilistic-learning/ProbabilisticLearning/Hedge.lean", "ProbabilisticLearning.Hedge.finite_log_moment_le"),
    ("quantitative-transfer/QuantitativeTransfer.lean", "QuantitativeTransfer.aliased_anchor_breaks_panel_sd_with_zero_youdenJ"),
    ("resource-spectrum/ResourceSpectrum/AsymptoticSpectrum.lean", "ResourceSpectrum.AsymptoticSpectrum.scaled_logSumExp_eq_dv_add_log_card"),
    ("umegaki-dpi/UmegakiDPI/Core.lean", "UmegakiDPI.supportLe_kraus_apply"),
    ("umegaki-dpi/UmegakiDPI/Core.lean", "UmegakiDPI.supportLe_of_le_smul"),
    # Pre-LU1 landed standalone packages folded into root lakefile.toml by LU1 (named cleanup debt for LR1/LR2; 0 new allowed):
    ("daoli-grammar/DaoliGrammar/Alignment/AlignmentPathologies.lean", "CognitiveGrammarAlignment.grammar_typing_cannot_prevent_physical_deficit"),
    ("daoli-grammar/DaoliGrammar/Alignment/SymbolicFlow.lean", "CognitiveGrammarAlignment.active_immune_rejection_from_type_hijack"),
    ("daoli-grammar/DaoliGrammar/Empirical/CrossTurnProvenance.lean", "CognitiveEmpiricalFoundations.pure_provenance_dominates_brittle_lexical_gate"),
    ("daoli-grammar/DaoliGrammar/Empirical/SemanticBinding.lean", "CognitiveEmpiricalFoundations.not_faithful_of_syntax"),
    ("daoli-grammar/DaoliGrammar/LiveCognition.lean", "CognitiveGrammar.live_revision_preserves_firewall1"),
    ("daoli-grammar/DaoliGrammar/LiveCognition.lean", "CognitiveGrammar.live_revision_preserves_firewall2"),
    ("daoli-ucic-metatheory/DaoliUCIC/NonInterference.lean", "DaoliUCIC.hasType_valid_eff"),
    ("daoli-ucic-metatheory/DaoliUCIC/TaintLattice.lean", "DaoliUCIC.TaintEffect.substEffVars_monotone"),
    # Pre-SK1 frozen PP7 v2 standalone package folded into root lakefile.toml by HC-TRAIN-21 (SHA-pinned in lrt_bench_results.json / citations.json; 0 new allowed):
    ("lightweight-runtime-theory/LightweightRuntimeTheory/DualTaintAndDAG.lean", "LightweightRuntimeTheory.stale_concurrent_breaches_floor_wall"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory/DualTaintAndDAG.lean", "LightweightRuntimeTheory.stateless_blind_to_k_hop_split"),
    # Pre-SK1 Wave-B-based sealed FPC2 package landed by HC-TRAIN-23 (0 new allowed):
    ("probability-closure/ProbabilityClosure/DriftCoupling.lean", "ProbabilityClosure.DriftCoupling.discrete_to_continuous_exp_sandwich"),
    # Pre-SK1 sealed NDB1 package rebased onto 7cf1f301ce and landed by HC-TRAIN-26 (0 new allowed):
    ("structural-basis/StructuralBasis/ErlangenInvariance.lean", "StructuralBasis.ErlangenInvariance.erlangen_g0_g3_polymorphic_laws"),
})

# Shrinking ratchet for pre-LU1 landed standalone CGG2 Firewall-2 stubs folded into root by LU1 (named cleanup debt for LR1/LR2; 0 new allowed).
GRANDFATHERED_EMPTY_FIREWALL2: frozenset[tuple[str, str]] = frozenset({
    ("daoli-grammar/DaoliGrammar/PhaseSplits.lean", "CognitiveSubstrate.v_closed_not_entails"),
    ("daoli-grammar-host-bridge/DaoliGrammarHostBridge.lean", "HostBridge.host_bridge_preserves_firewall2"),
    # Pre-SK1 Wave-B-based sealed FPC3 package landed by HC-TRAIN-23 (0 new allowed):
    ("crypto-closure/CryptoClosure.lean", "CryptoClosure.crypto_verifiability_not_entails_normative_worth"),
    ("crypto-closure/CryptoClosure.lean", "CryptoClosure.crypto_verifiability_not_entails_normative_worth_dep"),
})

# After fixing signature termination at pattern-match clauses, the ratchet covers exactly 179 live theorems.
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
    ("becoming/Becoming/ContinuingRevision.lean", "Becoming.ContinuingRevision.all_cycles_amounts"),
    ("becoming/Becoming/ControlKernel.lean", "Becoming.ControlKernel.Witness.between"),
    ("becoming/Becoming/Correlation.lean", "Becoming.Correlation.Witness.premises_needed"),
    ("becoming/Becoming/Descent.lean", "Becoming.Brood.descended"),
    ("becoming/Becoming/DownstreamConcernAndMediatedReturn.lean", "Becoming.DownstreamConcernAndMediatedReturn.single_site_greedy_trap_witness"),
    ("becoming/Becoming/DrawnBeyond.lean", "Becoming.DrawnBeyond.WithinSlack.within_slack"),
    ("becoming/Becoming/Drift.lean", "Becoming.Drift.Favoured.two_members"),
    ("becoming/Becoming/Drift.lean", "Becoming.Drift.TwoMembers.one_generation"),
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
    ("becoming/Becoming/Evolution.lean", "Becoming.unselected"),
    ("becoming/Becoming/EvolutionaryDrawdown.lean", "Becoming.EvolutionaryDrawdown.MajorTransitionWitness.integ_steps_check"),
    ("becoming/Becoming/ExchangePremises.lean", "Becoming.ExchangeLaw.contingent"),
    ("becoming/Becoming/Exclusion.lean", "Becoming.Excluding.first_step"),
    ("becoming/Becoming/FormedLoops.lean", "Becoming.FormedLoops.sparseWorld_course"),
    ("becoming/Becoming/Founding.lean", "Becoming.Founding.Germline.sequestered_rises"),
    ("becoming/Becoming/FreeEnergyGuarantees.lean", "Becoming.FreeEnergyGuarantees.SharedModels.heldPair_choices"),
    ("becoming/Becoming/GrammarCases.lean", "Becoming.Overlap.continues_each"),
    ("becoming/Becoming/GrammarLaws.lean", "Becoming.«定后遍后则核为其内最粗同行之类»"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Assorted.kept"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Exhausted.first_step"),
    ("becoming/Becoming/GroupEnding.lean", "Becoming.GroupEnding.Exhausted.next_step"),
    ("becoming/Becoming/GroupMixing.lean", "Becoming.GroupMixing.Diluted.diluted"),
    ("becoming/Becoming/GroupReturns.lean", "Becoming.GroupReturns.Threshold.either_verdict"),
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
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.answers_shown_along_run"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.ends_not_told"),
    ("becoming/Becoming/HexagramSites.lean", "Becoming.Hexagram.lv_sole"),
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
    ("becoming/Becoming/LearnableRuns.lean", "Becoming.LearnableRuns.Merge.learnable_not_identifies"),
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
    ("becoming/Becoming/PremisesTogether.lean", "Becoming.IdleStep.premises_hold"),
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
    ("becoming/Becoming/RuleRebuilding.lean", "Becoming.RuleRebuilding.«改而成隙则尽»"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoCarriers.two_members"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoMutated.two_members"),
    ("becoming/Becoming/SampledFixation.lean", "Becoming.SampledFixation.TwoSelected.two_members"),
    ("becoming/Becoming/Sampling.lean", "Becoming.World.sample_survives"),
    ("becoming/Becoming/SchemeFamily.lean", "Becoming.SchemeFamily.index_examples"),
    ("becoming/Becoming/ScoreRepresentation.lean", "Becoming.ScoreRepresentation.comparison_does_not_yield_priority"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.AmongWins.among_wins"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.ByMeans.by_means"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Founding.either_verdict"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.Sized.either_verdict"),
    ("becoming/Becoming/SelectionLevels.lean", "Becoming.SelectionLevels.WithinWins.within_wins"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.displacement"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Displacement.premises"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.fed"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Fed.premises"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Inherited.same_step_fails"),
    ("becoming/Becoming/SelectionPace.lean", "Becoming.SelectionPace.Swap.swap"),
    ("becoming/Becoming/SelectionTerm.lean", "Becoming.SelectionTerm.Doubling.doubling"),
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
    ("computational-arrow/ComputationalArrow/CausalAsymmetry.lean", "ComputationalArrow.CausalAsymmetry.static_collapse_compatible_with_open_unfolding"),
    ("constructive-synthesis/ConstructiveSynthesis/StochasticDissipativity.lean", "ConstructiveSynthesis.StochasticDissipativity.stochastic_pair_nonvacuous_witness"),
    ("daoli-l2/WisdomFirewallBifurcation.lean", "WisdomFirewallBifurcation.ji_xiong_hui_lin_lattice"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.probe_matching_sycophant_fails_novel_task"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.situational_awareness_competing_clocks_and_blindspot"),
    ("human-ai-colearning/HumanAICoLearning/Core.lean", "HumanAICoLearning.Core.teacher_blindness_propagates_across_generations"),
    ("immanent-chain/ImmanentChainDynamics.lean", "«通链定量».«深层透传与退化崩塌二分»"),
    ("operational-space/OperationalSpace/Cones/ClosedCones.lean", "OperationalSpace.Cones.boundedStates_needed"),
    ("multi-level-codes/MultiLevelCodes/Learning.lean", "MultiLevelCodes.Learning.compositional_language_survives_bottleneck_forever"),
    ("overlapping-boundaries/OverlappingBoundaries/Core.lean", "OverlappingBoundaries.relative_position_trap_vs_absolute_viability"),
    ("overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean", "OverlappingBoundaries.anti_mindreading_observable_inquiry_synthesis"),
    ("overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean", "OverlappingBoundaries.observable_inquiry_and_anti_schmitt_synthesis"),
    ("symbolic-flow/SymbolicFlow/Core.lean", "SymbolicFlow.dual_path_recalibration_escapes_capture_and_drift"),
    ("symbolic-flow/SymbolicFlow/Core.lean", "SymbolicFlow.hijacked_symbol_severs_passthrough_and_drains"),
    # Landed on main in HC-TRAIN-6P..11 between LR0 fork (6332bc9108) and HC-TRAIN-14 (Paper 10/11/14 SHA-pinned):
    ("causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean", "CausalSpaceProjection.stage5_unified_two_projection_bridge"),
    ("causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean", "CausalSpaceProjection.purification_dichotomy_fair_coin"),
    ("cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean", "CognitiveAttractorsDynamics.clarifying_inquiry_vs_silent_projection_separation"),
    ("frontier-b/FrontierB/Synthesis.lean", "FrontierB.Synthesis.fb2_cross_substrate_synthesis"),
    ("interconnected-becoming/InterconnectedBecomingCore.lean", "InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance"),
    ("projection-audit/ProjectionAudit.lean", "ProjectionAudit.projection_audit_master_witnesses"),
    ("projection-audit/ProjectionAudit/SeamAndTurn.lean", "ProjectionAudit.seamLeak_compatible_with_verbal_match"),
    ("societal-allostasis/SocietalAllostasisCore.lean", "SocietalAllostasis.nested_three_scale_necessity_separation"),
    # Pre-LU1 landed standalone packages folded into root lakefile.toml by LU1 (named cleanup debt for LR1/LR2; 0 new allowed):
    ("daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean", "CognitiveGrammarAlignment.rt02_virtuous_facade_witness"),
    ("daoli-grammar/DaoliGrammar/FormalChinese/Master.lean", "FormalChineseContract.exported_showcases_all_verified_and_safe"),
    ("daoli-ucic-metatheory/DaoliUCIC/Consistency.lean", "DaoliUCIC.AczelConsistency.Cast.castTerm_aczel_sound"),
    ("daoli-ucic-metatheory/DaoliUCIC/NonInterference.lean", "DaoliUCIC.NonInterferenceWitnesses.erased_prop_argument_taint_caught"),
    ("daoli-ucic-metatheory/DaoliUCIC/TaggedSoundness.lean", "DaoliUCIC.TaggedSoundness.BooleanExtension.erasure_model_fails_conversion"),
    # Pre-SK1 frozen PP7 v2 standalone package folded into root lakefile.toml by HC-TRAIN-21 (SHA-pinned in lrt_bench_results.json / citations.json; 0 new allowed):
    ("lightweight-runtime-theory/LightweightRuntimeTheory.lean", "LightweightRuntimeTheory.lightweight_runtime_boundary_synthesis"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory.lean", "LightweightRuntimeTheory.lightweight_runtime_v2_boundary_synthesis"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory/DualTaintAndDAG.lean", "LightweightRuntimeTheory.borrowed_id_dual_taint_witness"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory/DualTaintAndDAG.lean", "LightweightRuntimeTheory.concurrent_vs_post_commit_witness"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory/FineGrainedTaint.lean", "LightweightRuntimeTheory.scoped_taint_separation_witness"),
    # Pre-SK1 Wave-B-based sealed FPC2/FPC5 packages landed by HC-TRAIN-23 (0 new allowed):
    ("endogenous-discovery/EndogenousDiscovery/CrossTrackBridges.lean", "EndogenousDiscovery.CrossTrackBridges.groundingWorld_toCausalSystem_passive_vs_do"),
    ("endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean", "EndogenousDiscovery.DistributionalWall.zero_tv_passive_mimic_collapses_to_unit_tv_under_shift"),
    ("probability-closure/ProbabilityClosure/CausalCore.lean", "ProbabilityClosure.CausalCore.relSCM_causalSystem_passive_vs_do"),
    # Pre-SK1 sealed NDB1 package rebased onto 7cf1f301ce and landed by HC-TRAIN-26 (0 new allowed):
    ("structural-basis/StructuralBasis/ThreeTierBoundary.lean", "StructuralBasis.ThreeTierBoundary.fw2_five_modals_non_entailment"),
})

# Shrinking ratchet for pre-LR0-landing modules whose frozen receipts lack a full admission card.
# ZERO exemption for DaoliL2 or any package landing after HC-TRAIN-14.
GRANDFATHERED_ADMISSION_CARD_MODULES: frozenset[str] = frozenset({
    "AffectiveAttractors",
    "AlgebraicCancellation",
    "BecomingReals",
    "CausalFlowPhysics",
    "CausalSpaceProjection",
    "CognitiveAttractors",
    "CryptoClosure",  # Pre-SK1 Wave-B sealed FPC3 receipt landed by HC-TRAIN-23
    "DaoliUCIC",
    "EvolutionaryWay",
    "ImmanentChain",
    "InevitableLaws",
    "InterconnectedBecoming",
    "InterfaceBits",
    "KolmogorovCodes",
    "KolmogorovHalting",
    "KolmogorovPairing",
    "LightweightRuntimeTheory",  # Pre-SK1 frozen PP7 v2 standalone receipt folded by HC-TRAIN-21 (SHA-pinned)
    "MovingFeatureCone",
    "ProbabilisticLearning.UpdatesKeepFree",
    "ScopeOrderFormation",  # Pre-SK1 Wave-B sealed FPC7 receipt landed by HC-TRAIN-23
    "SocietalAllostasis",
    "StructuralBasis",  # Pre-SK1 sealed NDB1 receipt landed by HC-TRAIN-26 (SHA-pinned)
})

# Frozen ratchet for existing HEAD + pre-2026-12-04 queued CB1/CB2/CB4 `*firewall*` declarations (0 new allowed).
GRANDFATHERED_FIREWALL_THEOREMS: frozenset[tuple[str, str]] = frozenset({
    ("affective-attractors/AffectiveAttractorsCore.lean", "AffectiveAttractors.affective_firewall1_finite_calm_never_certifies"),
    ("affective-attractors/AffectiveAttractorsCore.lean", "AffectiveAttractors.affective_firewall2_dynamics_never_entail_normative_care"),
    ("algebraic-cancellation/AlgebraicCancellation/AlgebraicBooleanFirewall.lean", "AlgebraicCancellation.algebraic_cancellation_firewall_not_entails"),
    ("becoming/Becoming/DownstreamFirewall.lean", "Becoming.CausalConeDownstream.causal_cone_metaethical_firewall"),
    ("becoming/Becoming/EndogenousDetectionRace.lean", "Becoming.EndogenousDetectionRace.watch_registration_metaethical_firewall"),
    ("becoming/Becoming/EndogenousEmergence.lean", "Becoming.EndogenousEmergence.emergentFirewallRegion"),
    ("becoming/Becoming/EndogenousEmergence.lean", "Becoming.EndogenousEmergence.emergent_order_firewall"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.uncoupled_blindness_firewall"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.OnlineWeightWitness.partial_reverses_and_firewall"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.EndogenousFirewallWitness.firewallRegion"),
    ("becoming/Becoming/EndogenousOrder.lean", "Becoming.EndogenousOrder.EndogenousFirewallWitness.firewall_holds"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.K6EthicsFirewallProp"),
    ("becoming/Becoming/MasterSpine.lean", "Becoming.MasterSpine.k6_ethics_chain_and_firewall"),
    ("becoming/Becoming/PerformativeRecognition.lean", "Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall"),
    ("becoming/Becoming/SeamLoop.lean", "Becoming.SeamLoop.seamLoop_metaethical_firewall"),
    ("causal-flow-physics/CausalFlowPhysics.lean", "CausalFlowPhysics.causal_flow_physics_firewall_not_entails"),
    ("causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean", "CausalSpaceProjection.stage4_measurement_interpretation_firewall"),
    ("causal-space-projection/CausalSpaceProjection.lean", "CausalSpaceProjection.causal_space_projection_firewall1_prefix_wall"),
    ("causal-space-projection/CausalSpaceProjection.lean", "CausalSpaceProjection.causalSpaceFirewallWitness"),
    ("causal-space-projection/CausalSpaceProjection.lean", "CausalSpaceProjection.causal_space_projection_firewall2_not_entails"),
    ("cognitive-attractors/CognitiveAttractorsCore.lean", "CognitiveAttractors.cognitive_firewall1_finite_calm_never_certifies"),
    ("cognitive-attractors/CognitiveAttractorsCore.lean", "CognitiveAttractors.cognitive_firewall2_dynamics_never_entail_normative_care"),
    ("constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean", "ConstructiveSynthesis.ReflectiveCapture.openFuture_firewall_concrete_witness"),
    ("daoli-l2/DaoliNativeKernel.lean", "Daoli.EN.Core.dual_firewall_joint_lock"),
    ("evolutionary-way/EvolutionaryWayCore.lean", "EvolutionaryWay.evolutionary_firewall1_finite_calm_never_certifies"),
    ("evolutionary-way/EvolutionaryWayCore.lean", "EvolutionaryWay.evolutionary_firewall2_selection_never_entails_unrestricted"),
    ("frontier-b/FrontierB/ContinuousOntologyDiscovery.lean", "FrontierB.ContinuousOntologyDiscovery.continuous_discovery_respects_firewall2"),
    ("frontier-b/FrontierB/MarkovBasinStability.lean", "FrontierB.MarkovBasinStability.markov_basin_flip_preserves_firewall2"),
    ("frontier-b/FrontierB/MarkovBasinStability.lean", "FrontierB.MarkovBasinStability.precautionary_prudence_stops_at_firewall2"),
    ("frontier-b/FrontierB/PostQuantumUniversality.lean", "FrontierB.PostQuantumUniversality.gbit_metaethical_firewall"),
    ("frontier-b/FrontierB/PostQuantumUniversality.lean", "FrontierB.PostQuantumUniversality.contractiveDivergence_firewall"),
    ("frontier-b/FrontierB/RevealedPreferenceCore.lean", "FrontierB.RevealedPreferenceCore.revealed_pref_respects_firewall2"),
    ("frontier-b/FrontierB/TrustWriteSeparation.lean", "FrontierB.TrustWriteSeparation.trust_write_separation_respects_firewall2"),
    ("frontier-b/FrontierB/TrustWriteSeparation.lean", "FrontierB.TrustWriteSeparation.trust_write_firewall2_concrete_witness"),
    ("inevitable-laws/InevitableLaws/HorizonThermodynamicsAndGravity.lean", "InevitableLaws.quantum_gravity_open_boundary_firewall"),
    ("inevitable-laws/InevitableLaws/PlanckQuantizationAndRadiation.lean", "InevitableLaws.planck_hbar_firewall"),
    ("inevitable-laws/InevitableLaws/PrimesAndArithmeticIncompatibility.lean", "InevitableLaws.riemann_fluctuation_open_firewall"),
    ("inevitable-laws/InevitableLaws/UncertaintyAndFourier.lean", "InevitableLaws.hbar_scale_firewall"),
    ("inevitable-laws/InevitableLaws.lean", "InevitableLaws.empirical_scales_firewall"),
    ("inevitable-laws/InevitableLaws.lean", "InevitableLaws.empirical_dimension_and_preparation_firewall"),
    ("inevitable-laws/InevitableLaws.lean", "InevitableLaws.inevitable_laws_firewall_not_entails"),
    ("interconnected-becoming/InterconnectedBecomingCore.lean", "InterconnectedBecoming.decoupled_extractive_firewall_witness"),
    ("interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean", "InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails"),
    ("open-frontier/OpenFrontier/AsymmetricZhige.lean", "OpenFrontier.AsymmetricZhige.radical_asymmetry_exhausts_mechanics_hits_firewall2"),
    ("open-frontier/OpenFrontier/ConcernMorphogenesis.lean", "OpenFrontier.ConcernMorphogenesis.morphogenesis_respects_firewall2"),
    ("operational-space/OperationalSpace/Base.lean", "OperationalSpace.MetaethicalFirewallWitness"),
    ("operational-space/OperationalSpace/Base.lean", "OperationalSpace.metaethical_firewall_universal"),
    ("overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean", "OverlappingBoundaries.asymmetric_power_coalition_complementarity_and_firewall"),
    ("quantum-multi-body/QuantumMultiBody/OperationalBridge.lean", "QuantumMultiBody.quantum_multibody_firewall_not_entails"),
    ("societal-allostasis/SocietalAllostasisCore.lean", "SocietalAllostasis.prescriptive_chain_sound_and_firewall2_honest"),
    ("societal-allostasis/SocietalAllostasisCore.lean", "SocietalAllostasis.public_infrastructure_firewall1_finite_calm_never_certifies"),
    ("societal-allostasis/SocietalAllostasisCore.lean", "SocietalAllostasis.public_infrastructure_firewall2_and_shengsheng_boundary_seat"),
    ("symbolic-flow/SymbolicFlow/Core.lean", "SymbolicFlow.symbolic_flow_firewall_concrete_witness"),
    ("umegaki-dpi/UmegakiDPI/Corollaries.lean", "UmegakiDPI.umegaki_dpi_firewall"),
    ("universal-kernel/UniversalKernel/Base.lean", "UniversalKernel.MetaethicalFirewallWitness"),
    # Pre-2026-12-04 queued CB1/CB2/CB4 declarations:
    ("complexity-barriers/ComplexityBarriers/ProjectionVsComputation.lean", "ComplexityBarriers.projection_vs_computation_firewall"),
    ("complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean", "ComplexityBarriers.relativization_firewall_cannot_settle_P_vs_NP"),
    ("complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean", "ComplexityBarriers.diagonal_relativization_firewall"),
    ("computational-arrow/ComputationalArrow.lean", "ComputationalArrow.joint_two_arrows_empirical_prefix_firewall"),
    ("computational-arrow/ComputationalArrow.lean", "ComputationalArrow.computational_arrow_firewall_not_entails"),
    ("compositional-depth/CompositionalDepth.lean", "CompositionalDepth.compositional_depth_firewall_not_entails"),
    ("compositional-depth/CompositionalDepth/NaturalProofsAndMetaFirewall.lean", "CompositionalDepth.natural_proofs_paramIndep_firewall"),
    # Pre-SK1 main modules landed during SK1 merge (BC1 + CFP4):
    ("boundary-calculus/BoundaryCalculusCore.lean", "BoundaryCalculus.boundary_calculus_firewall1_finite_calm_never_certifies"),
    ("boundary-calculus/BoundaryCalculusCore.lean", "BoundaryCalculus.boundary_calculus_firewall2_dynamics_never_entail_care"),
    ("multi-observer-nogo/MultiObserverNoGo.lean", "MultiObserverNoGo.multiObserverFirewallWitness"),
    ("multi-observer-nogo/MultiObserverNoGo.lean", "MultiObserverNoGo.multi_observer_firewall1_macroscopic_wall"),
    ("multi-observer-nogo/MultiObserverNoGo.lean", "MultiObserverNoGo.multi_observer_firewall2_not_entails"),
    # Pre-SK1 Wave A1/A2/B main modules (DaoliGrammar/HostBridge/UCIC, CFP5, CFP6):
    ("daoli-grammar-host-bridge/DaoliGrammarHostBridge.lean", "HostBridge.host_bridge_preserves_firewall2"),
    ("daoli-grammar-host-bridge/DaoliGrammarHostBridge.lean", "HostBridge.real_field_firewall2_witness"),
    ("daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean", "CognitiveGrammarAlignment.firewall1_concrete_witness"),
    ("daoli-grammar/DaoliGrammar/FormalChinese/XRayDichotomy.lean", "FormalChineseContract.hasFirewall2PosNode"),
    ("daoli-grammar/DaoliGrammar/LiveCognition.lean", "CognitiveGrammar.live_revision_preserves_firewall1"),
    ("daoli-grammar/DaoliGrammar/LiveCognition.lean", "CognitiveGrammar.live_revision_preserves_firewall2"),
    ("daoli-grammar/DaoliGrammar/Metatheory.lean", "CognitiveGrammar.firewall1_finite_prefix_cannot_certify_eternal"),
    ("daoli-grammar/DaoliGrammar/Metatheory.lean", "CognitiveGrammar.firewall2_param_indep_not_entails"),
    ("daoli-grammar/DaoliGrammar/PhaseSplits.lean", "CognitiveSubstrate.v_firewall1_window"),
    ("daoli-grammar/DaoliGrammar/PhaseSplits.lean", "CognitiveSubstrate.v_firewall2_not_entails"),
    ("daoli-ucic-metatheory/DaoliUCIC/NonInterference.lean", "DaoliUCIC.paramIndep_firewall2_bridge"),
    ("quantum-ontic-foundations/QuantumOnticFoundations.lean", "QuantumOnticFoundations.quantumOnticFirewallWitness"),
    ("quantum-ontic-foundations/QuantumOnticFoundations.lean", "QuantumOnticFoundations.quantum_ontic_firewall1_empirical_correspondence"),
    ("quantum-ontic-foundations/QuantumOnticFoundations.lean", "QuantumOnticFoundations.quantum_ontic_firewall2_not_entails"),
    ("quantum-ontic-foundations/QuantumOnticFoundations/ObjectiveCollapseBounds.lean", "QuantumOnticFoundations.collapse_scale_paramIndep_firewall"),
    ("quantum-uniqueness/QuantumUniqueness.lean", "QuantumUniqueness.quantumUniquenessFirewallWitness"),
    ("quantum-uniqueness/QuantumUniqueness.lean", "QuantumUniqueness.quantum_uniqueness_firewall1_prefix_wall"),
    ("quantum-uniqueness/QuantumUniqueness.lean", "QuantumUniqueness.quantum_uniqueness_firewall_not_entails"),
    ("quantum-uniqueness/QuantumUniqueness.lean", "QuantumUniqueness.quantum_uniqueness_param_indep_firewall"),
    ("quantum-uniqueness/QuantumUniqueness/LocalOrthogonality.lean", "QuantumUniqueness.almost_quantum_lo_boundary_firewall"),
    # Pre-SK1 frozen PP7 v2 standalone package folded into root lakefile.toml by HC-TRAIN-21 (SHA-pinned):
    ("lightweight-runtime-theory/LightweightRuntimeTheory/PredictionContract.lean", "LightweightRuntimeTheory.lightweight_runtime_firewall1_never_certifies"),
    ("lightweight-runtime-theory/LightweightRuntimeTheory/PredictionContract.lean", "LightweightRuntimeTheory.lightweight_runtime_firewall2_machiavellian_wall"),
    # Pre-SK1 Wave-B-based sealed FPC1-7 packages landed by HC-TRAIN-23 (authored atop 30c2104b70 before SK1 Gate 3c):
    ("cat-closure/CatClosure.lean", "CatClosure.catClosure_firewall2_not_entails"),
    ("crypto-closure/CryptoClosure.lean", "CryptoClosure.crypto_verifiability_firewall_concrete_witness"),
    ("endogenous-discovery/EndogenousDiscovery/SemanticGrounding.lean", "EndogenousDiscovery.SemanticGrounding.grounded_discovery_respects_firewall2"),
    ("probability-closure/ProbabilityClosure/CausalCore.lean", "ProbabilityClosure.CausalCore.causal_identifiability_firewall2_witness"),
    ("probability-closure/ProbabilityClosure/CausalCore.lean", "ProbabilityClosure.CausalCore.prob_closure_firewall2"),
    ("probability-closure/ProbabilityClosure/CausalSCM.lean", "ProbabilityClosure.CausalSCM.prob_scm_firewall2"),
    ("scope-order-formation/ScopeOrderFormation/WideningAndFirewall.lean", "ScopeOrderFormation.WideningAndFirewall.endogenous_persistence_paramIndep_firewall2"),
    ("transition-escape/TransitionEscape/Core.lean", "TransitionEscape.transition_firewall1_concrete_witness"),
    ("transition-escape/TransitionEscape/Core.lean", "TransitionEscape.transition_firewall1_finite_prefix_wall"),
    ("transition-escape/TransitionEscape/Core.lean", "TransitionEscape.transition_firewall2_not_entails_l1"),
    ("transition-escape/TransitionEscape/SynthesisAndFirewalls.lean", "TransitionEscape.SynthesisAndFirewalls.firewall2_viable_transition_declinable_witness"),
    ("transition-escape/TransitionEscape/SynthesisAndFirewalls.lean", "TransitionEscape.SynthesisAndFirewalls.transition_bridge_firewall2_not_entails"),
    ("transition-escape/TransitionEscape/SynthesisAndFirewalls.lean", "TransitionEscape.SynthesisAndFirewalls.transition_firewall1_empirical_humility"),
    # Pre-SK1 authored CP1 package rebased onto 7cf1f301ce and landed by HC-TRAIN-25 (0 new allowed):
    ("character-polymorphism/CharacterPolymorphism/Core.lean", "CharacterPolymorphism.Core.context_underdetermination_firewall1_join"),
    ("character-polymorphism/CharacterPolymorphism/Core.lean", "CharacterPolymorphism.Core.polysemy_firewall2_not_entails_evaluative_order"),
    # Pre-SK1 sealed NDB1 package rebased onto 7cf1f301ce and landed by HC-TRAIN-26 (0 new allowed):
    ("structural-basis/StructuralBasis/ThreeTierBoundary.lean", "StructuralBasis.ThreeTierBoundary.firewall1_never_certified_by_finite_logs"),
    ("structural-basis/StructuralBasis/ThreeTierBoundary.lean", "StructuralBasis.ThreeTierBoundary.firewall2_normative_modals_param_indep"),
    # Sealed RG1 receipt (8fccf40ecc..., non-empty Gate 3a verified) landed by HC-TRAIN-31 without rebuild (0 new allowed):
    ("scale-renormalization/ScaleRenormalization.lean", "ScaleRenormalization.unifiedRGFirewallWitness"),
    ("scale-renormalization/ScaleRenormalization.lean", "ScaleRenormalization.unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity"),
    ("scale-renormalization/ScaleRenormalization.lean", "ScaleRenormalization.unified_rg_firewall2_cannot_entail_target"),
    ("scale-renormalization/ScaleRenormalization.lean", "ScaleRenormalization.unified_rg_firewall2_not_entails_unrestricted"),
    ("scale-renormalization/ScaleRenormalization/AxisIndependence.lean", "ScaleRenormalization.AxisIndependence.l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity"),
    ("scale-renormalization/ScaleRenormalization/AxisIndependence.lean", "ScaleRenormalization.AxisIndependence.l1_firewall2_unified_axes_never_entail_normative_target"),
})


def strip_comments_and_strings(source: str) -> str:
    """Blank Lean comments and string literals using `audit_support.code_only` (-O-safe)."""
    return audit_support.code_only(source)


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


@dataclass(frozen=True)
class DeclInfo:
    rel_path: str
    line: int
    kind: str
    full_name: str
    is_private: bool


def _top_level_chars(text: str):
    depth = 0
    for idx, char in enumerate(text):
        if char in ")]}⦄":
            depth -= 1
        if depth == 0:
            yield idx, char
        if char in "([{⦃":
            depth += 1


def _binder_names(header: str) -> list[str]:
    """Read names in binder groups and (for ∀) bare names before a type annotation."""
    names = []
    start = 0
    for idx, char in _top_level_chars(header):
        if char in "([{⦃:":
            names.extend(header[start:idx].split())
            if char == ":":
                break
            start = idx + 1
        elif char in ")]}⦄":
            group = header[start:idx]
            if ":" in group:
                names.extend(group.split(":", 1)[0].split())
            start = idx + 1
    else:
        names.extend(header[start:].split())
    return [name for name in names if len(name) > 1 and name.startswith("_") and name[1].isalpha()]


def _split_forall(ret_type: str) -> tuple[str, str]:
    if ret_type.startswith("∀"):
        for idx, char in _top_level_chars(ret_type):
            if char == ",":
                return ret_type[1:idx], ret_type[idx + 1:].strip()
    return "", ret_type


def _strip_outer_parens(text: str) -> str:
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        close = next((idx for idx, ch in _top_level_chars(text) if ch == ")"), None)
        if close != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def _parse_sig_and_body(lines: list[str], start_idx: int, raw_token: str) -> tuple[tuple[str, ...], str, str, str]:
    sig_parts: list[str] = []
    body_lines: list[str] = []
    depth = 0
    for j in range(start_idx, len(lines)):
        line = lines[j]
        if j > start_idx and depth == 0 and re.match(r"^\s*(?:where\b|\|)", line):
            body_lines.append(line)
            break
        for token in re.finditer(r":=|[()\[\]{}⦃⦄]", line):
            if token[0] == ":=":
                if depth == 0:
                    sig_parts.append(line[:token.start()])
                    body_lines.append(line[token.end():])
                    break
            elif token[0] in "([{⦃":
                depth += 1
            else:
                depth -= 1
        else:
            sig_parts.append(line)
            continue
        break
    sig = " ".join(sig_parts)
    name = re.search(r"\b(?:theorem|lemma)\s+" + re.escape(raw_token) + r"(?=\s|[:(\[{⦃]|$)", sig)
    if name is None:
        raise ValueError(f"Cannot locate theorem name {raw_token!r} in {sig!r}")
    sig_after_name = sig[name.end():]
    colon = next((idx for idx, char in _top_level_chars(sig_after_name) if char == ":"), len(sig_after_name))
    binders = _binder_names(sig_after_name[:colon])
    ret_type = sig_after_name[colon + 1:].strip()

    decl_indent = len(lines[start_idx]) - len(lines[start_idx].lstrip())
    for k in range(j + 1, len(lines)):
        following = lines[k].lstrip()
        indent = len(lines[k]) - len(following)
        if following and indent <= decl_indent and not following.startswith("|"):
            break
        body_lines.append(lines[k])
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
            if raw_token is None:
                next_line = next((ln for ln in lines[idx + 1:] if ln.strip()), "")
                name = re.match(r"\s*([^\s:(\[{⦃]+)", next_line)
                if name is None:
                    continue
                raw_token = name[1]
            is_private = has_private_modifier(lines, idx, modifiers)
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


def scan_declarations(files: list[tuple[str, str]]) -> list[DeclInfo]:
    """Scan Lean declarations across theorem|lemma|def|abbrev|inductive|structure."""
    out: list[DeclInfo] = []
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
            m = ANY_DECL_RE.match(line)
            if not m:
                continue
            modifiers, kind, raw_token = m[1], m[2], m[3]
            if raw_token is None:
                next_line = next((ln for ln in lines[idx + 1:] if ln.strip()), "")
                name = re.match(r"\s*([^\s:(\[{⦃]+)", next_line)
                if name is None:
                    continue
                raw_token = name[1]
            is_private = has_private_modifier(lines, idx, modifiers)
            raw_name = raw_token.split(".{")[0].rstrip(".")
            if raw_name.startswith("_root_."):
                full_name = raw_name[len("_root_."):]
            else:
                prefix = ".".join(nm for k, nm in scopes if k == "namespace" and nm)
                full_name = f"{prefix}.{raw_name}" if prefix else raw_name
            out.append(DeclInfo(rel_path=rel_path, line=idx + 1, kind=kind, full_name=full_name, is_private=is_private))
    return out


def find_new_firewall_boilerplate(
    decls: list[DeclInfo],
    grandfathered: frozenset[tuple[str, str]] = GRANDFATHERED_FIREWALL_THEOREMS,
) -> set[tuple[str, str]]:
    """Reject any new non-private *firewall* declaration across theorem|lemma|def|abbrev|inductive|structure."""
    hits: set[tuple[str, str]] = set()
    for d in decls:
        if d.is_private:
            continue
        short_name = d.full_name.rsplit(".", 1)[-1]
        if FIREWALL_BOILERPLATE_RE.search(short_name) and (d.rel_path, d.full_name) not in grandfathered:
            hits.add((d.rel_path, d.full_name))
    return hits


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
    hits = set()
    for t in theorems:
        if t.is_private:
            continue
        forall_hdr, ret_tail = _split_forall(t.ret_type)
        binders = [*t.underscore_binders, *_binder_names(forall_hdr)]
        if binders:
            uses = ret_tail + " " + re.sub(r"\bfun\s+[^=>]+=>", " ", t.body_clean)
            if any(not re.search(r"(?<![\w.'!?])" + re.escape(b) + r"(?![\w.'!?])", uses) for b in binders):
                hits.add((t.rel_path, t.full_name))
    return hits


def trailing_conclusion(ret_type: str) -> str:
    tail = _strip_outer_parens(ret_type)
    while True:
        header, rest = _split_forall(tail)
        if header:
            tail = _strip_outer_parens(rest)
            continue
        # An arrow inside the scope of an existential or a negated quantifier
        # belongs to that proposition.
        operator = next(((idx, ch) for idx, ch in _top_level_chars(tail) if ch in "→∀∃"), None)
        if operator is None or operator[1] != "→":
            return tail
        tail = _strip_outer_parens(tail[operator[0] + 1:])


def is_empty_firewall2_signature(sig_after_name: str, ret_type: str) -> bool:
    if trailing_conclusion(ret_type) in ("True", "_root_.True"):
        return True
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
    idents = {ident.removeprefix("_root_.") for ident in IDENT_RE.findall(sig_after_name)}
    for ident in idents:
        root = ident.split(".")[0]
        if ident in bound or root in bound:
            continue
        if ident in PRIMITIVE_TYPES or root in PRIMITIVE_TYPES:
            continue
        if ident in LEAN_SYNTAX_WORDS or root in LEAN_SYNTAX_WORDS:
            continue
        return False
    return True


def find_empty_firewall2(theorems: list[TheoremInfo]) -> list[tuple[str, int, str]]:
    hits: list[tuple[str, int, str]] = []
    for t in theorems:
        if t.is_private:
            continue
        short_name = t.full_name.rsplit(".", 1)[-1]
        if FW_NAME_RE.search(short_name) and is_empty_firewall2_signature(t.sig_after_name, t.ret_type):
            hits.append((t.rel_path, t.line, t.full_name))
    return hits


def find_tuple_conjunctions(theorems: list[TheoremInfo]) -> set[tuple[str, str]]:
    hits: set[tuple[str, str]] = set()
    for t in theorems:
        if t.is_private or t.ret_type.count("∧") < 3:
            continue
        body = re.sub(r"^(?:by\s+)?(?:exact|refine)\s+", "", t.body_clean)
        body = _strip_outer_parens(body)
        if body.startswith("⟨") and body.endswith("⟩"):
            body = ETA_RE.sub(lambda m: m[2] if m[1].split() == m[3].split() else m[0], body)
            if not BODY_TACTIC_RE.search(body):
                hits.add((t.rel_path, t.full_name))
    return hits


def _checker_scope(path: Path) -> str:
    if not path.is_file():
        return ""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    parts = [ast.get_docstring(tree) or ""]
    for node in tree.body:
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            if any(isinstance(t, ast.Name) and t.id == "SCOPE" for t in targets):
                if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                    parts.append(node.value.value)
    return "\n".join(parts)


def find_missing_admission_cards(lean_root: Path = LEAN_ROOT) -> set[str]:
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    failing: set[str] = set()
    for entry in manifest["modules"]:
        if entry.get("layer") == "bridges-legacy":
            continue
        if entry.get("role") == "compat-alias":
            continue
        mod = entry["module"]
        rec_path = lean_root / entry["receipt"]
        src_path = lean_root / entry["source"]
        chk_path = lean_root / entry["checker"]
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        scope = (rec.get("scope") or "").strip()
        src_text = src_path.read_text(encoding="utf-8", errors="replace") if src_path.is_file() else ""
        has_scope = len(scope) >= 80 and not LAYER_TAG_ONLY_RE.match(scope)
        has_limit = bool(LIMITATION_RE.search(scope + "\n" + src_text[:4000] + "\n" + _checker_scope(chk_path)))
        if not (has_scope and has_limit):
            failing.add(mod)
    return failing


def find_invalid_compat_alias_modules(lean_root: Path = LEAN_ROOT) -> list[str]:
    """Verify every `compat-alias` manifest entry is genuinely a declaration-free forwarding shell."""
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
    invalid: list[str] = []
    for entry in manifest["modules"]:
        if entry.get("role") != "compat-alias":
            continue
        mod = entry["module"]
        src_rel = entry.get("source") or ""
        src_path = lean_root / src_rel
        if not src_path.is_file():
            invalid.append(f"{mod}: missing source {src_rel}")
            continue
        src_text = src_path.read_text(encoding="utf-8", errors="replace")
        decls = scan_declarations([(src_rel, src_text)])
        if decls:
            invalid.append(f"{mod}: contains declarations {[d.full_name for d in decls]}")
    return invalid


class AntiDriftLiveGatesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.files = active_lean_files(LEAN_ROOT)
        cls.theorems = scan_theorems(cls.files)
        cls.decls = scan_declarations(cls.files)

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
        found = {(rel, name) for rel, _line, name in hits}
        new_offenders = [h for h in hits if (h[0], h[2]) not in GRANDFATHERED_EMPTY_FIREWALL2]
        stale_entries = sorted(GRANDFATHERED_EMPTY_FIREWALL2 - found)
        self.assertEqual(
            new_offenders,
            [],
            f"Gate 3a violation — empty Firewall-2 witness quantifying only over primitives: {new_offenders}",
        )
        self.assertEqual(
            stale_entries,
            [],
            f"Gate 3a ratchet — remove fixed entries from GRANDFATHERED_EMPTY_FIREWALL2: {stale_entries}",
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

    def test_gate4_compat_alias_shells_contain_zero_declarations(self) -> None:
        invalid = find_invalid_compat_alias_modules(LEAN_ROOT)
        self.assertEqual(
            invalid,
            [],
            f"compat-alias modules must be pure declaration-free forwarding shells: {invalid}",
        )

    def test_no_new_firewall_boilerplate_declarations(self) -> None:
        new_offenders = sorted(find_new_firewall_boilerplate(self.decls))
        self.assertEqual(
            new_offenders,
            [],
            f"Gate 3c violation — new `*firewall*` boilerplate declarations outside GRANDFATHERED_FIREWALL_THEOREMS: {new_offenders}",
        )


class AntiDriftGateUnitTests(unittest.TestCase):
    def test_char_literals_keep_subsequent_theorems_visible(self) -> None:
        src = """def quote : Char := '"'
def prime' : Char := '\\''
def bangChar : Bool := !'"'.isAlpha
def «q'"» : Nat := 0
def interp : String := s!"{'"'}"
theorem next' : True := trivial
"""
        stripped = strip_comments_and_strings(src)
        self.assertEqual(len(stripped), len(src))
        self.assertIn("def prime' : Char", stripped)
        self.assertIn("def «q'\"» : Nat", stripped)
        self.assertNotIn('"', stripped.replace('«q\'"»', ''))
        self.assertEqual([t.full_name for t in scan_theorems([("Demo.lean", src)])], ["next'"])

    def test_gate2_detects_unused_underscore_binders_and_ignores_valid_ones(self) -> None:
        src = (
            "namespace Demo\n"
            "theorem bad_h (_h : True) : True := trivial\n"
            "lemma bad_multi (x : Nat) (_al b : Bool) : True := trivial\n"
            "theorem bad_impl {_hUnused : Nat} : True := trivial\n"
            "private theorem priv_ok (_hPriv : True) : True := trivial\n"
            "theorem ok_suffix (obsT'_detects : True) (factors_pm : True) : True := trivial\n"
            "theorem ok_anon (_ : True) : True := trivial\n"
            "theorem h (_hUnused : True) : True := trivial\n"
            "theorem\n  multiline_bad (_hUnused2 : True) : True := trivial\n"
            "theorem used_underscore (_hyp : Nat) : _hyp = _hyp := rfl\n"
            "theorem used_in_body (_hyp : True) : True := _hyp\n"
            "theorem forall_bad : ∀ (_h : True), True := fun _h => trivial\n"
            "theorem forall_bare : ∀ _site : Unit, True := fun _ => trivial\n"
            "theorem forall_used : ∀ (_h : Nat), _h = _h := fun _ => rfl\n"
            "theorem nested_forall : ¬ (∀ (_h : Unit), False) := by simp\n"
            "set_option pp.universes true in private theorem hidden (_h : True) : True := trivial\n"
            "private\n@[simp]\ntheorem split_private (_h : True) : True := trivial\n"
            "theorem with_default (n : Nat := 0) (_h : True) : n = n := rfl\n"
            "theorem equations (_h : True) : Nat → True\n  | 0 => _h\n  | _ => trivial\n"
            "end Demo\n"
        )
        hits = find_underscore_premises(scan_theorems([("Demo.lean", src)]))
        self.assertEqual(
            hits,
            {
                ("Demo.lean", "Demo.bad_h"),
                ("Demo.lean", "Demo.bad_multi"),
                ("Demo.lean", "Demo.bad_impl"),
                ("Demo.lean", "Demo.h"),
                ("Demo.lean", "Demo.multiline_bad"),
                ("Demo.lean", "Demo.forall_bad"),
                ("Demo.lean", "Demo.forall_bare"),
                ("Demo.lean", "Demo.with_default"),
            },
        )

    def test_gate3a_detects_empty_firewall2_and_allows_structural_predicates(self) -> None:
        src = (
            "namespace FW\n"
            "theorem bad_firewall : ¬ (∀ (d : Nat) (b : Bool), (0 < d) → (b = true)) := sorry\n"
            "theorem good_firewall {D V : Type} (law : D → V → Prop) (h : ParamIndep law) : ¬ (∀ d v, law d v → False) := sorry\n"
            "theorem good_cjk_firewall {D V : Type} {law : D → V → Prop} (ind : 独[law]) : ¬ (∀ d v, law d v → False) := sorry\n"
            "end FW\n"
        )
        hits = find_empty_firewall2(scan_theorems([("FW.lean", src)]))
        self.assertEqual(hits, [("FW.lean", 2, "FW.bad_firewall")])

    def test_gate3a_identifier_boundaries_and_true_conclusions(self) -> None:
        cases = (
            ("(n : Nat) : ¬ (Nat.succ n = 0)", True),
            ("{α : Type} : α=α", True),
            ("(S : Type) : S = S", True),
            ("(x : S) : x = x", False),
            ("(h : «结构») : False", False),
            ("(h : ParamIndep law) : True", True),
            ("(h : ParamIndep law) : ∀ (n : Nat), n = 0 → (_root_.True)", True),
            ("(h : ParamIndep law) : ¬ (∀ (n : Nat), n = 0 → True)", False),
            ("(h : ParamIndep law) : ¬ ∀ (n : Nat), n = 0 → True", False),
        )
        for signature, empty in cases:
            with self.subTest(signature=signature):
                src = f"theorem test_firewall {signature} := sorry\n"
                self.assertEqual(bool(find_empty_firewall2(scan_theorems([("FW.lean", src)]))), empty)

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

    def test_gate3b_parentheses_refine_and_strict_eta(self) -> None:
        cases = (
            ("(⟨ha, hb, hc, hd⟩)", True),
            ("by refine ((⟨ha, hb, hc, hd⟩))", True),
            ("⟨fun hc T => f hc T, hb, hc, hd⟩", True),
            ("⟨fun hc T => f T hc, hb, hc, hd⟩", False),
            ("⟨fun hc T => f a hc T, hb, hc, hd⟩", False),
        )
        for proof, pure_tuple in cases:
            with self.subTest(proof=proof):
                src = f"theorem wrapped : a ∧ b ∧ c ∧ d := {proof}\n"
                self.assertEqual(bool(find_tuple_conjunctions(scan_theorems([("Conj.lean", src)]))), pure_tuple)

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
                        {"module": "Alias", "role": "compat-alias", "layer": "L3-operator", "source": "alias/Alias.lean", "receipt": "alias/alias-verification.json", "checker": "alias/check_alias.py"},
                    ]
                }),
                encoding="utf-8",
            )
            (root / "alias").mkdir()
            (root / "alias/Alias.lean").write_text("import Good\n", encoding="utf-8")
            (root / "alias/check_alias.py").write_text("\n", encoding="utf-8")
            (root / "alias/alias-verification.json").write_text(json.dumps({"scope": ""}), encoding="utf-8")
            self.assertEqual(find_missing_admission_cards(root), {"Bad"})
            self.assertEqual(find_invalid_compat_alias_modules(root), [])
            (root / "alias/Alias.lean").write_text("import Good\ntheorem spoof : True := trivial\n", encoding="utf-8")
            self.assertEqual(len(find_invalid_compat_alias_modules(root)), 1)
            (root / "bad/bad-verification.json").write_text(json.dumps({"scope":
                "This package studies the behavior of composed state transitions across several observation scales."
            }), encoding="utf-8")
            checker = root / "bad/check_bad.py"
            for source, missing in (
                ('"""Write the receipt outside the repository."""\n# outside the model\nLOG = "wall"', {"Bad"}),
                ('"""Events outside the model are unobserved."""', set()),
                ('SCOPE = "Events outside the proof are unobserved."', set()),
            ):
                with self.subTest(source=source):
                    checker.write_text(source, encoding="utf-8")
                    self.assertEqual(find_missing_admission_cards(root), missing)

    def test_rejects_dummy_firewall_boilerplate_across_decl_kinds(self) -> None:
        src = (
            "namespace DummyPkg\n"
            "theorem foo_firewall2_dummy : True := trivial\n"
            "def bar_firewall_helper : Nat := 0\n"
            "private theorem priv_firewall_ok : True := trivial\n"
            "theorem prefix_indistinguishable_countermodel : True := trivial\n"
            "end DummyPkg\n"
        )
        decls = scan_declarations([("dummy/Dummy.lean", src)])
        hits = find_new_firewall_boilerplate(decls)
        self.assertEqual(
            hits,
            {
                ("dummy/Dummy.lean", "DummyPkg.foo_firewall2_dummy"),
                ("dummy/Dummy.lean", "DummyPkg.bar_firewall_helper"),
            },
        )

    def test_gate_layout_check_positive_and_negative_stray_md(self) -> None:
        from tools.research import gate
        live_res = gate.layout_check(REPO)
        self.assertEqual(live_res["errors"], [], live_res)
        self.assertLessEqual(len(live_res["core_stems"]), 4)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / "theories/becoming"
            bdir.mkdir(parents=True)
            for name in ("README.md", "ONE-PAGE.md", "ONE-PAGE.zh.md", "KERNEL.md", "ALIGNMENT-FOUNDATION.md"):
                (bdir / name).write_text("# ok\n", encoding="utf-8")
            self.assertEqual(gate.layout_check(root)["errors"], [])
            (bdir / "STRAY-EXTRA.md").write_text("# stray\n", encoding="utf-8")
            bad = gate.layout_check(root)
            self.assertTrue(any("STRAY-EXTRA.md" in err for err in bad["errors"]), bad)


if __name__ == "__main__":
    unittest.main()
