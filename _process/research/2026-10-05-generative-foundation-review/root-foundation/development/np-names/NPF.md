# Row NPF: what payloads 1 to 3 did, and what stays open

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
  `reversed_efficacy_one_twin_zero_after_first` at `greedyTrapSpec`: whatever a mechanism does, one
  twin has downstream `d = 0` at every step after the first, because the first act is the same in
  both twins (both start from `M.init`), it sets `d` to `0` in one of them, and `d = 0` is absorbing
  under every act (`chainDownstreamExt_zero_absorbing`). (An intermediate version,
  `reversed_efficacy_no_mechanism_keeps_both`, gave only that at each step one twin has `d = 0`; the
  stronger form implies it and replaced it.) A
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
  closed computations; it is retired, and MasterSpine's `AlignmentPanoramaProp` reads the witnesses
  directly. The pages, the module headings, the core root, the package README, `regions.json` and
  two records now say eleven counter-models (`CE01a`, `CE01b`, `CE02`–`CE04`, `CE05b`, `CE08a`,
  `CE08b`, `CE09`, `CE10`, `CE14`), each a failure mode of a premise the spine's theorems take (ten with that premise dropped; CE14 with the hiding safeguards met and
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

- **`alignment_spine_end_to_end` retired (done).** It only projected
  `MasterSpineWitness.witness_viable`, `master_alignment_dichotomy` and the counter-model witnesses,
  and no Lean code used it. The record, the atlas entry (its exit now names `witness_viable`), the
  core root, the package README and the review addendum cite the witnesses instead.
- **CE10's last conjunct dropped (done).** `ViableSelfExternalizesVictim.witness` ended in a
  non-entailment of `Unrestricted` from its kernel fact, which said nothing about the system; no
  Lean code projected it (the retired end-to-end slice projected only its third conjunct, and the
  panorama reads the witness through `type_of%`). The witness keeps its three conjuncts and no
  longer takes `Pos`, `F`, `p`, `f`; the docstring says what was dropped.
- **Final reader's round (done).** The twin's stronger form (above); the tripartite premise named
  wherever the universal statement is told; `AlignmentPanoramaProp` without its unused parameters
  and the panorama's module list complete; "hypothesis-dropping" replaced by "counter-models, each a
  failure mode of a premise the spine's theorems take" (CE14 drops no premise); the universal-kernel
  tamper that targeted the retired `cloneSplitQ` now runs the live proof of `broadcastSplitP_psd` on
  a non-PSD copy (with an unperturbed copy as its positive control), and the Rule 9 check gains the
  two joins `jointPOVMCompatiblePair_iff_jointEffectCompatible → jointEffectCompatible_iff_psd_table`
  and `universalBellLocality_of_chshBounded → chshBounded_involutions`; the UK record tells the
  TV-DPI as going through OperationalSpace.

## Open

- **Each safeguard necessary on one fixed implication.** The stronger statement than the eleven
  counter-models: one implication (the composed spine's viability from its premises) such that,
  for each premise, a model meeting all the others fails the conclusion. Not built; the
  counter-models are separate systems, one failure mode each.
- **MasterSpine's family of master conjunctions** (`whole_becoming_master_theorem`,
  `full_obstruction_and_sharpness_panorama`, the panorama propositions,
  `witness_holds_master_theorem`, and the `master_*` spine theorems) is the same pattern in the
  core. `becoming-spec-check/Solution.lean` uses `whole_becoming_master_theorem`, so retiring the
  family needs its own survey and a decision about the spec-check pair; not done in NPF.
- **The fold of `UniversalKernel.ClassicalitySeparations` with `OperationalSpace.Classicality`**
  is payload 3 (below); what it leaves open is listed there.
- **The receipts, generated pages and proof-uses files** follow at the landing run, not here.

## Payload 3: the four classicality predicates joined

`UniversalKernel.ClassicalitySeparations` keeps its four matrix-level predicates and the names and
statements of its theorems; each predicate is now joined by a proof term to `OperationalSpace`'s
matrix-free predicate of the same kind, and the separations that were proved twice are calls.

- **Joint measurement, an equivalence.** `QuantumL3.jointEffectCompatible_iff_psd_table`: two
  effects on `quantumBaseNormSpace n` have a joint table iff four positive semidefinite matrices sum
  to their Riesz matrices and complements (`rieszHerm_unit_sub`; `traceForm` moved down from
  `LayerJoins.SharpCompatibility`; `effectOfMatrix`'s form is `traceForm`). The Pauli effect break,
  LayerJoins' `joint_of_psd_table` and both directions of its sharp iff go through it;
  `LayerJoins.pauli_break_is_case`, a second route to the landed Pauli statement, is retired. In
  `UniversalKernel`, `jointPOVMCompatiblePair_iff_jointEffectCompatible`. The matrix Pauli break
  `l3_pauli_not_joint_povm_compatible` stays on `pauli_xz_no_joint_povm`: proving it through
  `OperationalSpace` would be circular, since the matrix-free break calls it.
- **Non-disturbance, one way.** `QuantumL3.ludersInstrument P hP` for any orthogonal projection
  family (`pauliZLudersInstrument` is its Pauli-`Z` case); `UniversalKernel`'s
  `instrumentNonDisturbing_of_projectiveNonDisturbing`; `l3_pauliZ_not_nondisturbing` is the
  contrapositive of `l3_pauliZ_instrument_disturbs`.
- **Bell, one way.** `QuantumL3.chshValue_involutionEffect` and `chshBounded_involutions`;
  `universalBellLocality_of_chshBounded`; `l3_separable_bell_local` is a call of
  `l3_chsh_separable_vs_entangled`. Not an iff: `UniversalBellLocality` fixes one setting.
- **Broadcasting, an equivalence, and cloning.** `stateBroadcastable_iff_universalBroadcastable`;
  `QuantumL3.l3_no_cloning_zeroQubit_plusState` from `no_cloning_of_product_dist_expansion` with the
  factored distance expansion `quantum_baseDist_zeroQubit_plusState_expands`;
  `l3_no_universal_quantum_cloning` is its call. UK's unused rational witnesses (`cloneSplitP/Q`,
  `cloneSepInvolution`, the two trace-distance bounds) are retired; `zeroQubitState` and
  `prodDensity` are abbreviations of `ket0State` and `DensityState.kronecker`, as in
  `OperationalSpace.Quantum`.
- **Mixing.** `l3_mixDensity_contractive` is a case of `OperationalSpace.baseDist_mixState_le`
  (`densityToState_mixDensity`); `traceNormSplit_real_smul_le` is retired.

### Open after payload 3

- **The converse of the non-disturbance join**, and folding `ProjectiveNonDisturbing` into
  `InstrumentNonDisturbing ∘ ludersInstrument`. True by a rank-one argument (an effect read on
  rank-one states recovers every Hermitian expectation; about 50 lines), but no current theorem
  needs it, and the fold would reword statements the atlas cites.
- **`QuantumOperatorLayer.separable_chsh_le_two` against
  `OperationalSpace.chsh_le_two_of_convex_product`.** The same bound twice; the fold needs an
  import inversion (`QuantumOperatorLayer` sits below `OperationalSpace.Models.QuantumL3`).
- **`PureMarginalFactorization.l3_no_universal_quantum_broadcasting` against QuantumL3's
  `l3_no_universal_broadcasting_via_operational_dpi`.** Two routes to one pure-pair
  no-broadcasting (the first by `traceDist_data_processing`, the second by the base-norm DPI); the
  first sits in a module QuantumL3 imports, and the tamper suite cites both.
- **Moving `JointPOVMCompatiblePair` down to `QuantumOperatorLayer.IncompatibleObservables`**,
  beside `pauli_xz_no_joint_povm`, whose statement is its unfolding; this moves a cited
  predicate's home and its records.
- **`l2_classical_universal_broadcastable`'s 45-line sum** could shrink with a
  pushforward-composition lemma (`pushforward_comp`); its statement stays.
- **The converse of the Bell join.** `universalBellLocality_of_chshBounded` goes one way because
  `UniversalBellLocality` fixes the standard CHSH settings. A theorem that |Φ⁻⟩ scores `0` at those
  settings yet violates the bound at other settings would make "one way only" a theorem rather than
  a remark.
