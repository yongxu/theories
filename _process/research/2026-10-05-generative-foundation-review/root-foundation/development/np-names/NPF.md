# Row NPF: what payloads 1 and 2 did, and what stays open

30 November 2026, at Ren's word "continue and finish elegantly"
([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-continue-and-finish-elegantly.md)).
Branch `claude/finish-names-folds-20261130`. A study note, not a live page. AI-written.

## Payload 1 (tip `ab39679825`)

- Retired the per-package evaluative firewalls and cross-regime conjunctions that only applied the
  core `not_entails` schemas to witnesses, or only joined cells proved elsewhere; the witnesses stay.
- Retired `NonPossessiveSupportWitnesses` (hypothesis-free real arithmetic with no caller).
- Moved the measured-handoff tail of `ReplicatorThresholds` to `OpenConcern.MeasuredHandoffs`.
- Split `ReserveCoupledReading` into five modules, statements and proofs unchanged.
- Checkers, tamper suites, records, the canonical map, the kernel page and the other live pages
  followed.

## Payload 2

- **The reversed-efficacy twin.** `reversed_efficacy_twin_not_entails` ended in a non-entailment of
  `Unrestricted` from `EvidenceAboveUpkeepGainAboveOutlay`, a predicate that restated three fields
  of `ChainAcquiredSystem` and so held of every system. It now ends in
  `reversed_efficacy_no_mechanism_keeps_both` at `greedyTrapSpec`: whatever a mechanism does, one
  twin's downstream `d` is `0` at every step after the first, because the acts agree across `keep`
  (`CausalConeDownstream.universal_causal_cone_invariance`) and `keep` reverses their effect. A
  first version of this payload ended instead in the kernel's `ParamIndep` firewall over a
  predicate `ProtectsAtEveryStep`; that predicate held for every system under `chainAcquiredMech`,
  so the firewall only restated the `keep = false` outcome, and a reader's check replaced it.
  `ChainAcquiredSystem`, its two witnesses, `EvidenceAboveUpkeepGainAboveOutlay`, `ChainSite`,
  `chainExcludedRegion`, `ProtectsAtEveryStep` and `protectsAtEveryStep_paramIndep` are retired.
- **The tripartite theorem.** Its last conjunct, a non-entailment of `Unrestricted` from a predicate
  restating three fields of `DownstreamTripartiteSystem`, is replaced by
  `tripartite_leaves_cFull_cSafe_unranked`: every such system whose updater runs over the emergence
  items leaves `cFull` and `cSafe` unranked at every step (through
  `EndogenousOrder.uncoupled_blindness_firewall`, with the `downstreamUnowned` fields and
  `cFull_widensBy_cSafe`). The docstring says which conjuncts are about the witness and which are
  context facts.
- **The sharpness suite.** `master_sharpness_suite_complete` only projected named witnesses and
  closed computations; it is retired, and `alignment_spine_end_to_end` and MasterSpine's
  `AlignmentPanoramaProp` read the witnesses directly. The pages, the module header, the core root,
  `regions.json` and two records now say eleven small constructed systems (`CE01a`, `CE01b`,
  `CE02`–`CE04`, `CE05b`, `CE08a`, `CE08b`, `CE09`, `CE10`, `CE14`), each a failure mode of a premise
  the spine's theorems take (ten with that premise dropped; CE14 with the hiding safeguards met and
  a threshold crossing still leaked): witnesses of separate failure modes, not premise-by-premise
  necessity on one fixed implication, and not `CE01`–`CE15`.
- **Imports.** `OpenConcern.Core` no longer imports `Becoming.EndogenousOrder` or
  `Becoming.ScopeDynamics` (both still reached through
  `Becoming.DownstreamConcernAndMediatedReturn`, which `Core` keeps importing: removing it broke
  `OpenConcern.HarmAwareCondensation`, which reaches `Becoming.PremiseWitnesses`' `LiftModel`
  through it);
  `QuantumOperatorLayer.EvaluativeFirewallBridge` no longer imports
  `QuantumOperatorLayer.IncompatibleObservables`; `OpenConcern.CrossLayerCondensation` no longer
  imports `UniversalKernel`, `QuantumOperatorLayer.EvaluativeFirewallBridge` or
  `OpenConcern.NetworkHandoffs`. `UniversalKernel.UniversalLaws` imports only
  `UniversalKernel.Base` and keeps it.

- **Two names brought to what they state (done).** `reversed_efficacy_twin_not_entails` is now
  `same_act_twins_opposite_downstream` (same acts in both twins, opposite downstream outcomes, no
  mechanism keeping `d` in both), and
  `tripartite_epistemic_plus_selfConcern_not_entails_unrestricted` is now
  `tripartite_detection_and_self_concern_leave_cFull_cSafe_unranked` (its conjuncts no longer
  include a non-entailment of `Unrestricted`). The Lean, the record's non-history fields and the
  atlas entry follow; history notes and generated files keep the old names.
- **The architecture diagram (done).** `tools/research/architecture_map.py` says "eleven CE
  counter-models" and "separate failure modes of the spine's premises" in place of "CE01–CE10,
  CE14" and "dropping individual safeguards"; the render rebuilds the two SVGs.

## Open

- **Each safeguard necessary on one fixed implication.** The stronger statement than the eleven
  counter-models: one implication (the composed spine's viability from its premises) such that,
  for each premise, a model meeting all the others fails the conclusion. Not built; the
  counter-models are separate systems, one failure mode each.
- **CE10's last conjunct.** `ViableSelfExternalizesVictim.witness` ends in the same weak pattern
  (a law holding at the witness does not entail that every significance is unrestricted), which
  says nothing about the system; MasterSpine's `AlignmentPanoramaProp` now carries it through
  `type_of%`.
- **Two pure assemblies remain**: `AlignmentSpine.alignment_spine_end_to_end` (a slice of projections)
  and `MasterSpine.full_obstruction_and_sharpness_panorama` (which says of itself that it adds no
  cross-module inference). Both have callers or pages that cite them; not retired here.
- **The fold of `UniversalKernel.ClassicalitySeparations` with `OperationalSpace.Classicality`**,
  named on the row, is not in payloads 1 and 2.
- **The receipts, generated pages and proof-uses files** follow at the landing run, not here.
