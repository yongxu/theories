# Slice report: the seven later Rank 0 modules (DifferentialRing, CompoundDynamics, AttentionAndCompression, CausalCompression, IntersubjectiveField, ImpermanentBecoming, AdaptiveHorizons)

I read every `def`, `structure` and theorem statement in all seven files (5,623 lines), and the proof of every pillar-tagged or atlas-named theorem. I also read the earlier statements they call: `agreeRefutesClosedCert`, `wideningRefinesSeparates`, `soundPrefixMonitorPassesBad`, `ParamIndep.notEntails`, `gapUnsaid`, `endogenousSigmaGenesis`, `totalRefutesCrossedRelations`, `surgicalQuotientExistsIff`, `realizedQuotientExistsIff`, `neutralPairGfpViability`, `natPigeonholeBounded`, and the `ViabilityCert` and Gfp lemmas. Nothing was built or run.

**Bottom line.** This slice is where the gap between how results are told and what they state is widest. There are 70 `@[pillar]` tags across the seven files. About 27 of them sit on things with no new mathematical content:
- 13 are renamings of an earlier theorem;
- about 8 are the second half of `agreeRefutesClosedCert` (the `.2.2` projection) applied to a pair the hypotheses already give;
- 2 are propositional tautologies;
- 4 are finite Bool witnesses.

Real content concentrates in a few places:
- the coarsest causal quotient (CausalCompression);
- the depth-D parity bound, the pointer-chasing wall and the off-sample flip argument (AdaptiveHorizons);
- the symbolic chain rule and dual-number correctness (DifferentialRing, which nothing uses);
- a few small, correct lemmas in IntersubjectiveField and ImpermanentBecoming.

## 1. Verdict per module

Grades are given as statement strength / structure / elegance.

**DifferentialRing** (statement B, structure D, elegance B). It contains:
- a hand-written commutative ring record and a derivation record (`DiffRing`), which is never instantiated and never used, even in this file;
- forward-mode dual-number evaluation of a polynomial syntax tree, proved equal to symbolic differentiation (`symDerivEqDualEval`);
- a correct, non-trivial symbolic chain rule for substitution (`symDerivChainRule`);
- a typing judgment for `inv`/`ln` expressions with no derivative defined on it.

Nothing in the repository imports the module. It is standard algebra and automatic differentiation, done carefully, in the wrong place.

**CompoundDynamics** (D / D / C). In plain mathematics:
- a non-injective map has no decoder (three times, under three names);
- if two maps have jointly trivial kernels, their pairing is injective (the hypothesis is the conclusion);
- pigeonhole from 4 elements into Bool;
- `P ∧ Q ⊆ P ⊆ P ∨ Q`;
- a two-phase counter on Nat stays at or above a level;
- a 3-element decode table;
- an alias of `endogenousSigmaGenesis`.

There are no "contexts", no "shifts" and no compound dynamics in any statement.

**AttentionAndCompression** (C / C / C). Here "focus" is the joint kernel of a finite list of maps, `focusFiber`. A "compiled token" is a map whose kernel is that joint kernel, and that equality is a field of the structure. Two results are real but elementary:
- a list of length at most B cannot contain all of 0..N−1 when B < N (`compressionAttentionCapacityWall`), with its counting version (`missingDimsCountLowerBound`);
- a weakened pigeonhole.

The rest is mostly `agreeRefutesClosedCert` instantiated on that kernel. The "drift" hypotheses do no work (finding F5).

**CausalCompression** (B / B− / C). This is the best module in the slice:
- `CausalEquiv` is the greatest bisimulation (defined as a Gfp) over readout, passive step and admitted interventions. `minimalCausalQuotientUniversal` proves it is the coarsest causally closed congruence and is terminal among split-surjective causal quotients. It is applied for real downstream (`Learning/CompressionBridge.lean:365`).
- `coalescenceLeverageThresholdIff` is a correct break-even reuse count in Nat.
- `alphaRepresentationInvariance` is transport of structure.

The weak parts are `noUltimateStaticCodebook`, a stapled list of seven earlier theorems, and `paretoFrontierNoGlobalCodebook`, whose name claims more than it proves. `CompressionPoint` is never instantiated.

**IntersubjectiveField** (C− / C / B). It contains:
- the necessity operator `Box dyn Safe` is invariant under a forward-simulation congruence (`emergentGraphCoheresOfFiberRespecting`, real);
- pulling back closed predicates along a kernel-preserving map;
- an invariant set gives Gfp membership;
- composition of `OpenDimExtension`s;
- Cantor's diagonal for Bool;
- three aliases.

"Intersubjective" is `dimsA ++ dimsB`. "Field-image" is a map `img : S → Img`, which the viability proof never uses.

**ImpermanentBecoming** (D / D / C). It contains:
- a time-indexed family of slice families;
- "non-commuting cuts": a function cannot take two different values at one point;
- "complementarity forbids joint sharpness", with complementarity assumed as a hypothesis;
- identity dynamics preserves everything;
- a Nat sequence that drops by at least 1 while positive hits 0;
- a real reuse of `Unread`/`Locked`/`paced` (fixation lock), which is the one place with genuine descent;
- an exact duplicate of an IntersubjectiveField theorem.

It imports IntersubjectiveField and uses nothing from it.

**AdaptiveHorizons** (B− / C / C). Real results:
- `boundedDepthDagParityWall`: a depth-D, fan-in-2 formula reads at most 2^D inputs, so it cannot compute parity on N > 2^D bits. This is a genuine, classical lower bound that reuses AttentionAndCompression's counting lemma.
- `boundedHopCausalChainWall`: H-hop locality cannot decide (H+1)-hop pointer chasing.
- `nflOffSampleInvolutionWall`: flipping one unseen label defeats every learner on one of the two twins.
- Linear functionals over GF(2) are determined by their values on basis vectors.

Weak parts:
- `externalizedScratchpadLiftsFixedDepth` proves that pairs of syntactically identical recursions agree.
- The frozen-versus-embodied tracker stipulates its conclusion in the model.
- The file re-proves the drain-to-zero lemma from ImpermanentBecoming, while its `refines` tag names that lemma (finding F9).
- It holds three unrelated "horizons" in one file.

## 2. Findings, most serious first

**F1. Pillar-tagged renamings (re-packing).** The statement equals an earlier theorem's, and the proof is that theorem applied. `[read]`
- Copies of `soundPrefixMonitorPassesBad`:
  - `AttentionAndCompression.lean:875` `finiteFocusHistoryNeverCertifiesCompression`
  - `IntersubjectiveField.lean:572` `finiteFieldConsensusNeverCertifiesEternity`
  - `ImpermanentBecoming.lean:858` `finiteBecomingHistoryNeverCertifiesEternity`
  - `AdaptiveHorizons.lean:1270` `finiteAdaptiveHistoryNeverCertifies`
- Copies of `ParamIndep.notEntails`:
  - `AttentionAndCompression.lean:890` `attentionGeometryNotEntailsNormativePriority`
  - `IntersubjectiveField.lean:587` `fieldImageIlluminatesWithoutCoercingBeing`
  - `ImpermanentBecoming.lean:873` `becomingDynamicsNotEntailsNormativeWay`
  - `AdaptiveHorizons.lean:1283` `adaptiveArchitectureNotEntailsNormativeWay`
- Single renamings:
  - `IntersubjectiveField.lean:486` `crossContextScalarCollapseRefutesHarmony` = `totalRefutesCrossedRelations`
  - `IntersubjectiveField.lean:500` `sealedMapRefutedByDiagonalOpenness` = `gapUnsaid flipMoves`. Its docstring says "finite or static", but nothing about finiteness is stated.
  - `AdaptiveHorizons.lean:1245` `faithfulScratchpadQuotientIff` = `realizedQuotientExistsIff`
- Two definitions that are the identity on `endogenousSigmaGenesis`: `AttentionAndCompression.lean:786` `novelDriftRequiresEndogenousGenesis` and `CompoundDynamics.lean:382` `conflictReprojectionSpawnsAxis`. The first is named "Requires", but it is a construction, not a necessity.
- Why it matters: these are 13 of 70 pillar tags. Each new name in a new theme makes the pillar map look denser and more interconnected than it is.
- Smallest fix: delete them, and keep the theme as a one-line docstring mention on the original, or as an `example`.

**F2. Exact duplicate theorem.** `ImpermanentBecoming.lean:427` `chaoticFiberSplitRefutesCert` and `IntersubjectiveField.lean:148` `emergentNodeSplitRefutesClosedCert` have identical statements and proofs under different names. Both carry `@[pillar P1 obstruction]`. Delete one. `[read]`

**F3. `noUltimateStaticCodebook` is a stapled conjunction** (`CausalCompression.lean:979`, README atlas P4). `[read]`
- It has no hypotheses and seven conjuncts. Each is a closed, universally quantified restatement proved by a single call to an earlier lemma: pigeonhole, `gapUnsaid`, `claimsIncomplete`, `indexedStockUnheld`, `Unfolds.neverReturns`, `soundPrefixMonitorPassesBad`, and `unfoldingUnfolds ∧ endogenousGenesisBreaksSealing`.
- No codebook object is shared between the conjuncts, and no premise links them.
- The docstring's conclusion, that "optimal compression over an open world can only be an immutable seed plus a growing extension", is not stated anywhere in the statement.
- Fix: either state one theorem about a single codebook `code : Nat → Nat` (or `ψ`) facing a single unfolding, or remove it from the atlas and cite the seven originals.

**F4. `paretoFrontierNoGlobalCodebook`: the name claims more than the statement** (`CausalCompression.lean:309`, README atlas P3). `[read]`
- What it proves: two contexts cross on feasibility for codebooks a and b. From that, the costs are strictly opposed. So neither of a, b Pareto-dominates the other, both lie on the frontier of the two-element set {a, b}, and no g in {a, b} is feasible in both contexts. The first conjunct is `totalRefutesCrossedRelations` verbatim.
- Why it falls short: the "no global codebook" conjunct only ranges over {a, b}. A third codebook feasible in both contexts is not excluded.
- Fix: rename it to something like `crossedPairBothOnFrontier`. Alternatively, add a hypothesis that every codebook is infeasible in c₁ or in c₂; this is what the finite razor `crossedContextNoSingleOptimalCodebook` (`:935`) actually checks over all of `Bool`.

**F5. Drift hypotheses that do no work.** `[read]`
- `AttentionAndCompression.lean:471` `cachedCompressionInducesAutomatedInattention` assumes `FDrift`, `d`, `_hd` (whose leading underscore marks it unused) and `hDrift`. The token's blindness, conjunct 1, comes entirely from `hPreAgree` plus `C.exactFactor`, which holds with or without drift. Conjuncts 2 and 3 are the `.2.2` projection of `agreeRefutesClosedCert` and a decoder triviality. `FDrift` is an arbitrary second family with no link to `C.family`. `hDrift` feeds only conjunct 4: a pair differing in its second component differs.
- `decompressionRestoresLostDistinction` (`:686`) likewise never uses `_hd`.
- `ImpermanentBecoming.lean:119` `impermanenceBreaksFrozenName` re-proves the same thing with `FDrift := F T`.
- Fix: one lemma, "an exact token is blind to every pair its compile-time family merges". Drift then becomes an `example`, or it gets a real link such as `F (t+1)` obtained from `F t` by a stated update.

**F6. Conclusion in the premises.** `[read]`
- `CompoundDynamics.lean:89` `binaryKernelIntersectionSeparates`: the hypothesis `hTriv` is pair-injectivity in curried form.
- `AttentionAndCompression.lean:154` `focusEmergesAtIntersection`: `hJoint` is conjunct 1; "emerges" names an assumption.
- `AttentionAndCompression.lean:365` `compressionPreservesExactFocusAtUnitCost`: conjunct 1 is the field `C.exactFactor`. Conjunct 2 uses `compiledLookupCost unitCost := unitCost` (`:320`), so the cost model is stipulated. Conjunct 3 follows from conjunct 2.
- `IntersubjectiveField.lean:424` `intersubjectiveJointMirrorRestoresSharedBase`: the hypothesis `hJointClosed` is conjunct 5.
- `ImpermanentBecoming.lean:249` `complementaryCutsForbidJointSharpness`: complementarity is assumed as `hComp`, and conjunct 2 is modus ponens.
- `ImpermanentBecoming.lean:690` `coupledFeedbackPreservesHostGfp`: `hCoupled` is invariance of the floor, and `subMass` plays no role.
- `AdaptiveHorizons.lean:594` `embodiedUpdateStep` defines `slowState := world+1−uFast`, so "mismatch = 0" holds by construction, and `hostReserve` is never touched.
- Fix: state each as what it is (an invariance or projection lemma), or drop it.

**F7. Toys presented as laws.** `[read]`
- `ImpermanentBecoming.lean:198` `nonCommutingCutsRefuteStaticProperties`. The docstring invokes wave–particle and uncertainty language. The statement is only that `prop s = x ∧ prop s = y → x = y` at a single point s.
- `CompoundDynamics.lean:220` `narrowingAndSpanningDuality` and `AttentionAndCompression.lean:292` `attentionZoomInVsZoomOutDuality` are the same tautology, `P∧Q→P`, `P→P∨Q`, under two P4 construction tags (and a near re-packing of each other).
- `CompoundDynamics.lean:201` `headedCompositionSeparatesSwap`: Bool computations, P3 construction. The parameter `k` feeds only one conjunct.
- `CompoundDynamics.lean:507` `asymmetricCompanionPreservesRecovery`: a 3-element table, P2.
- `AttentionAndCompression.lean:244` `focusIsCutRelative`: two projections of Bool³ are incomparable, P3.
- `ImpermanentBecoming.lean:487` `livingImpermanenceCorridorWitness`: a P4 tag on a Bool×Bool witness stitched together from earlier witnesses.
- `ImpermanentBecoming.lean:381` `frozenWorldTrivialReflexSuffices`: identity dynamics preserves every predicate, P2.
- `AdaptiveHorizons.lean:337` `cryptographicChaosForbidsQuotient`: nothing cryptographic. One pair violating the congruence is the contrapositive of `realizedQuotientExistsIff`.
- Fix: untag them and keep them as witnesses; the docstrings should name the finite model.

**F8. Re-packing by definition.** `AdaptiveHorizons.lean:1190` `externalizedScratchpadLiftsFixedDepth` (P4 construction). `[read]`
- Conjunct 5 proves `scratchpadStateRun = foldState` (`:1171`, `:1177`): two textually identical recursions.
- Conjunct 3 proves `scratchpadHopRun (fun t s => t s) = followHops`: again the same recursion.
- Conjunct 1 is parity run equals parity fold: the same recursion with `evalDag` unfolded.
- The real content, that iterating a fixed-depth step computes unbounded-length parity, is therefore definitional. The contrast with `boundedDepthDagParityWall` is not stated as a theorem.
- Fix: state the contrast in one theorem — "no depth-D formula computes `seqParity · N` for N > 2^D, but iterating `oneStepXorDag` does" — and delete `foldState`/`scratchpadStateRun` as a duplicate pair.

**F9. Nominal `refines` tags.** The proof does not use the target. `[read]`
- `monopolarFlowExhaustsWhileConjugateCycles` (CompoundDynamics:280) → `neutralPairGfpViability`.
- `faithfulFieldImageGuidesViableAction` (IntersubjectiveField:338) → `neutralPairGfpViability`.
- `coupledFeedbackPreservesHostGfp` (ImpermanentBecoming:690) → `neutralPairGfpViability`.
- `decoupledProliferationExhaustsHostAndSelf` (ImpermanentBecoming:741) → `ziDiscreteUnfedExhausts`: re-proved from scratch.
- `frozenSlowStateDriftWallVsEmbodiedCoBecoming` (AdaptiveHorizons:731) → `decoupledProliferationExhaustsHostAndSelf`: it re-proves the same drain as `postEscDrainZero`/`postZeroStayZero` (`:669`, `:697`), duplicating `drainReachesZeroAux`/`zeroStaysZero` (ImpermanentBecoming:700, 722).
- `localCompositionalityBeatsExponentialWall` (AdaptiveHorizons:500) → `noInjectiveIntoShorterList`: not used.
- `symmetryOrbitCollapsesSampleComplexity` (AdaptiveHorizons:524) → `equivHomFactorizesGuiQiShu`: only `f.equivariant` is used, and no sample-complexity quantity appears.
- `alphaRepresentationInvariance` (CausalCompression:585) → `refinesLabelSwapEquiv`: only `CarrierBijection` is used.
- `hierarchicalCompressionBeatsFlat` (CausalCompression:452) → `ziComposeEmergesMacroZi`: pure Nat arithmetic.
- Fix: drop these tags, or route each proof through the target (see the mother theorems in section 4).

**F10. Stapled conjunctions.** The conjuncts share no premise that links them. `[read]`
- `orthogonalSliceRefinesFocus` (AttentionAndCompression:135): conjunct 3 does not involve `j`.
- `isolatedSilosFailSharedBase` (IntersubjectiveField:403): two independent `agreeRefutesClosedCert` calls under a P3 tag.
- `alphaRepresentationInvariance`: conjunct 5 (Pareto under relabelling) is independent of the system `C`.
- `localCompositionalityBeatsExponentialWall`: `n+1 < 2^n`, the basis-determination lemma and a Bool³ example.
- `minimalCausalQuotientUniversal`: `hIso` is used only by conjunct 3.

**F11. Parallel primitives.** `[read]`
- Five iteration operators: `Composition.iterMap` (already exists), `CompoundDynamics.iterStep` (`:257`, same shape as `iterMap`), `ImpermanentBecoming.iterStep` (`:373`, a different argument order under the same name), `IntersubjectiveField.guidedIter` (`:328`), and `frozenSlowOrbit`/`followHops`/`foldState`/`scratchpadStateRun`.
- Wrappers that are each just a map `S → Q` (or an `S → S` "post" step): `ShiftReadout`, `CompositeSeal`, `FieldImageAction`, `DisturbingCut`. Each comes with its own split-pair lemma.
- `focusFiber F dims` is the kernel of `nodeImage F dims` (IntersubjectiveField:229), but only one direction is proved (`nodeImageEqOfFocusFiber`). With the converse, every `focusFiber` result becomes an instance of the existing kernel lemmas.
- Helpers re-derived although `Arithmetic` or Init already has them `[inferred]`: `natAddSubOfLe` (AdaptiveHorizons:711, while Arithmetic has `addSubOfLe`), `natAddSubCancel` and `natSubLeOfLeAdd` (AttentionAndCompression:337, 344), `listAppendLength` (AdaptiveHorizons:171), the `memAppendLeft/Right` pair (defined twice, IntersubjectiveField:79 and AdaptiveHorizons:179), and `xorB`/`andB`/`orB`. Check the Init versions with `#print axioms` before replacing.

**F12. Dead or unwitnessed objects.** `[read]`
- Never instantiated anywhere in the repo: `CompressionPoint` (CausalCompression:195), `DiffRing` (DifferentialRing:118), `HeadedPair` (CompoundDynamics:168).
- `DiffRing.derivOne` is a redundant field: it follows from Leibniz plus cancellation.
- `natPosRejectsZero` (DifferentialRing:413) is `Nat.lt_irrefl 0`.
- Imports declared but unused:
  - `ScaleUnit` in CompoundDynamics, AttentionAndCompression, ImpermanentBecoming and AdaptiveHorizons;
  - `SituationOperator` in CompoundDynamics;
  - `Boundaries` in DifferentialRing;
  - `IntersubjectiveField` in ImpermanentBecoming;
  - `ImpermanentBecoming` in AdaptiveHorizons, used only in a `refines` string.

  So the "imports twelve modules" appearance overstates how much each file descends from earlier ones.

**F13. DifferentialRing pillar tags do not fit the pillars.** `[read]`
- `symDerivEqDualEval` carries P2 (persistence/drain), but it is automatic-differentiation correctness.
- `diffDomainGuardBlocksZeroLn` carries P1 obstruction, but it is constructor inversion on an inductive predicate whose `val` is an arbitrary function, not an evaluator.
- `dualChainRule` is just `mulAssoc`.

**F14. Smaller wording issues.**
- `triSliceFocalEmergenceWitness` (AttentionAndCompression:191): the docstring says "any 2-axis subset"; the statement covers [0,1] and [1,2] only.
- `BoundedFanInDag` (AdaptiveHorizons:885) is a tree (a formula without sharing), not a DAG. The bound stays true for DAGs, but the name misdescribes the type.
- `minimalCausalQuotientUniversal`'s docstring claims "any two realizations have identical kernels". That is not stated, though it is immediate from `hRealizes`.

## 3. Genuinely strong results (the spine of this slice)

- **`minimalCausalQuotientUniversal`** (CausalCompression:249) with `CausalEquiv`, `causalQuotientRefinesCausalEquiv` and `causalEquivTrans`. The coinductive coarsest congruence for passive steps plus interventions plus readout is correct and well placed. It really applies `surgicalQuotientExistsIff` and `cardLowerBoundOfPairwiseSep`, and it is used downstream. "Universal" is justified: it is terminality among causal quotients under factorization, restricted to split-surjective ones (because `sec` is required). The docstring should say "terminal among split-epi causal quotients". The premise `hRealizes` (a function whose kernel equals `CausalEquiv`) is reasonable for a zero-axiom setting; downstream derives it.
- **`boundedDepthDagParityWall`** (AdaptiveHorizons:1007). A real lower bound. It reuses `missingDimsCountLowerBound` and `findUncoveredNat`, which is the best example of descent in the slice. It generalizes for free to any target that is sensitive to some unread wire.
- **`boundedHopCausalChainWall`** (`:1124`) and **`nflOffSampleInvolutionWall`** (`:281`). Both are clean adversary constructions; the fourth conjunct of the NFL theorem (any learner succeeds on f iff it fails on its twin) is the real content.
- **`coalescenceLeverageThresholdIff`** (CausalCompression:361). A correct closed form for the break-even reuse count, d + δ + k·r < k·i ⟺ r < i ∧ ⌊(d+δ)/(i−r)⌋ + 1 ≤ k, with the subtraction handled honestly. It is elementary arithmetic. The P2 tag and the two parameters `cDef`/`cDrift` (they only ever appear as a sum) are cosmetic.
- **`symDerivChainRule`** and **`symDerivEqDualEval`** (DifferentialRing:286, 232). Correct, and the chain-rule proof is real work. Their home is wrong; see section 4.
- **`emergentGraphCoheresOfFiberRespecting`** (IntersubjectiveField:119). `Box` is invariant under a forward-simulation congruence and coincides with `Box` on the induced quotient relation. A small, correct lemma.
- **`fixationSelfSealingBlindCycle`** and **`coBecomingBreaksFixationLock`** (ImpermanentBecoming:522, 573). Real applications of `lockedStays`, `unreadCourse` and `readsBeyondOfApart`.
- **`cachedCompressionOpensEndogenousDimension`** and **`emergentNodeSplitOpensEndogenousDimension`**. Honest one-line instances of `endogenousGenesisOfAgreeWitness`, and their docstrings state the decidable-probe premise openly. This is the right pattern for the rest of the slice.

## 4. Missing links and mother theorems

1. **One split-pair theorem.** Most obstruction theorems here are "construct `FiberSplit q P`, then quote `fiberSplitRefutesClosedCert` and `fiberSplitRefutesReadsOff`". The real content of each is only the construction of the split: the unread wire, the two chain tables, `flipAt`, the token pre-agreement. State each as `FiberSplit q P` and let one corollary carry "no closed certificate, no decoder". This removes about 20 restated conjunct blocks and makes the shared structure visible.
2. **Invariant set gives viability.** `ViabilityCert.kernel` plus `kernelIffGfp` already exist in Persistence. Five results re-derive them through `gfpGreatest`/`postFixedGuardBoxOpIff`: `monopolarFlow…` (parts 2 and 3), `faithfulFieldImageGuidesViableAction`, `frozenWorldTrivialReflexSuffices`, `coupledFeedbackPreservesHostGfp`, and part 2 of `frozenSlowState…`. The last uses the right lemmas, so it shows how the others should look. Make the first four corollaries.
3. **Drain to zero.** `monopolarStep_iter`, `drainReachesZeroAux`/`zeroStaysZero`, `postEscDrainZero`/`postZeroStayZero` and `ziDiscreteUnfedExhausts` should become one lemma: a Nat sequence that drops by at least 1 while positive and is absorbing at 0 is 0 from step `x 0` on.
4. **Quotient dynamics exists iff fibre congruence** (`realizedQuotientExistsIff`). `cryptographicChaosForbidsQuotient` (conjunct 1), `lossyScratchpadRefutesRecurrence` and `faithfulScratchpadQuotientIff` are its contrapositive or the theorem itself. `IsCausalQuotient` is its multi-step-relation analogue.
5. **Stale token.** `impermanenceBreaksFrozenName` should be derived from `cachedCompressionInducesAutomatedInattention`, or both from a lemma with drift removed (finding F5).
6. **Widening by a pair.** `decompressionRestoresLostDistinction`, `intersubjectiveJointMirrorRestoresSharedBase` and `coBecomingBreaksFixationLock` all apply `wideningRefinesSeparates` with the wide relation being the kernel of `(old, new)`. One lemma — "if P factors through `(q, r)` and q merges a P-split pair, then r separates it" — would make all three corollaries.
7. **focusFiber is a kernel.** Prove `focusFiber F dims s t ↔ nodeImage F dims s = nodeImage F dims t`. Then the whole `SliceFamily` layer becomes an instance of Observation's kernel lemmas instead of running in parallel to them.
8. **Parity contrast.** State `boundedDepthDagParityWall` together with the scratchpad iteration as one theorem (finding F8).

**Could the seven be fewer?** Yes, roughly three:
- **(a) A kernels-of-observation-families file, about 400 lines.** It would absorb CompoundDynamics, AttentionAndCompression, IntersubjectiveField and ImpermanentBecoming: the kernel lemmas, the counting and capacity walls, `Box` under a congruence, the stale-token lemma, and the fixation lock; the rest becomes examples or is deleted.
- **(b) CausalCompression as it is,** minus `noUltimateStaticCodebook` and with `paretoFrontier…` renamed.
- **(c) A locality and lower-bounds file:** parity wall, pointer chasing, the NFL flip and linear basis determination.

The tracker toy, the scratchpad definitional equalities and the firewall aliases would go.

**DifferentialRing** should leave Rank 0's pillar map. It is a self-contained standard formalization (an Init-only commutative ring, dual numbers, AD-equals-symbolic correctness, the chain rule) with no consumer in `formal/` and no tie to the four pillars. If it is kept, it needs three things:
- an instance of `DiffRing`;
- a proof that `DualNumber` with `dualAdd`/`dualMul` satisfies `CommRingData`, so that "R[ε]/(ε²)" is earned rather than asserted;
- the derivative defined on `GuardedDiffExpr`.

A plausible home is next to Wen, if Wen needs verified differentiation; that link was not checked.

## 5. Not read

- Proofs of non-tagged private helpers were read only where they mattered: the `countCovered` lemmas, `scrambleCubeBijective` and the `seqParity_flip_wire` case analysis were skimmed, and their statements are correct.
- The large rewrite blocks in `alphaRepresentationInvariance` (CausalCompression:611–793) were skimmed, not checked line by line.
- `Learning/CompressionBridge.lean` was checked only to confirm that `minimalCausalQuotientUniversal` and `hierarchicalCompressionBeatsFlat` are actually applied there, at `:365` and `:444`.