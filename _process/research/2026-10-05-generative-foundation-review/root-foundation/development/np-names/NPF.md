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
  of `ChainAcquiredSystem` and so held of every system. It now ends in what the record's
  non-implication says: protecting at every step (`ProtectsAtEveryStep S keep`) does not vary with
  the downstream parameter `keep` (`protectsAtEveryStep_paramIndep`, from
  `CausalConeDownstream.universal_causal_cone_invariance`), so by the kernel's
  `Kernel.Modal.ParamIndep.cannot_entail_dep` it does not entail `1 ≤ d` at every step; the
  `keep = false` twin is the counter-parameter. `ChainAcquiredSystem`, its two witnesses,
  `EvidenceAboveUpkeepGainAboveOutlay`, `ChainSite` and `chainExcludedRegion` are retired.
- **The tripartite theorem** is kept, with its weak last conjunct said in its docstring and in the
  record: its predicate restates three fields of `DownstreamTripartiteSystem`, and the system
  carries no significance and its one parameter leaves the ranking of `cFull` and `cSafe` unmoved,
  so no parameter-independent restatement exists on the present definitions.
- **The sharpness suite.** `master_sharpness_suite_complete` only projected named witnesses and
  closed computations; it is retired, and `alignment_spine_end_to_end` and MasterSpine's
  `AlignmentPanoramaProp` read the witnesses directly. The pages, the module header, the core root,
  `regions.json` and two records now say eleven counter-models (`CE01a`, `CE01b`, `CE02`–`CE04`,
  `CE05b`, `CE08a`, `CE08b`, `CE09`, `CE10`, `CE14`), each a witness that dropping one safeguard or
  coupling lets the spine fail: witnesses of separate failure modes, not premise-by-premise
  necessity on one fixed implication, and not `CE01`–`CE15`.
- **Imports.** `OpenConcern.Core` no longer imports `Becoming.EndogenousOrder` or
  `Becoming.ScopeDynamics`, both still reached through
  `Becoming.DownstreamConcernAndMediatedReturn`; that import stays, though `Core` names nothing in
  it, because `OpenConcern.HarmAwareCondensation` reaches `Becoming.PremiseWitnesses`' `LiftModel`
  through it (removing it broke that module);
  `QuantumOperatorLayer.EvaluativeFirewallBridge` no longer imports
  `QuantumOperatorLayer.IncompatibleObservables`; `OpenConcern.CrossLayerCondensation` no longer
  imports `UniversalKernel`, `QuantumOperatorLayer.EvaluativeFirewallBridge` or
  `OpenConcern.NetworkHandoffs`. `UniversalKernel.UniversalLaws` imports only
  `UniversalKernel.Base` and keeps it.

## Open

- **Each safeguard necessary on one fixed implication.** The stronger statement than the eleven
  counter-models: one implication (the composed spine's viability from its premises) such that,
  for each premise, a model meeting all the others fails the conclusion. Not built; the
  counter-models are separate systems, one failure mode each.
- **The tripartite non-entailment with content.** It needs a system that carries its significance,
  or a parameter on which a system-level target varies while the predicate does not.
- **Two pure assemblies remain**: `AlignmentSpine.alignment_spine_end_to_end` (a slice of projections)
  and `MasterSpine.full_obstruction_and_sharpness_panorama` (which says of itself that it adds no
  cross-module inference). Both have callers or pages that cite them; not retired here.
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
