# Dao Formal Spine (`formal/`)

**[Derive how a structure forms](../AGENTS.md#generation).** Before choosing a representation, identify a change on which two explanations disagree. Start where the capacity in question is absent. Derive it along reachable histories and use the result in the next proof. If an earlier argument supplied that capacity as a parameter, keep its conditional conclusion and reopen the question of its origin. See [how a previously dispensable reading becomes indispensable](../history/explorations/direction-review-20261216/README.md#dependence)

1. [LocalRegeneration](Dao/Core/LocalRegeneration.lean) proves two full trajectories from one local rule. The same central history permits opposite predictions about repair.
2. [Continuation](Dao/Core/Continuation.lean) connects finite experiments to `BestSound`, `ExactSummary` and `CausalEquiv`. Its `extensionIff` characterizes exactly when adding questions and operations preserves the old equivalence. [Guarantee](Dao/Core/Guarantee.lean) characterizes transfer of positive recursive guarantees between different systems. [Handoff](Dao/Core/Handoff.lean) derives the exact condition when only the actual reports are available. [Proof guide in Chinese](../history/explorations/direction-review-20261216/transfer-lean/README.zh.md)
   [CommonReading](Dao/Core/CommonReading.lean) characterizes what either record can reveal on its own. The same criterion applies to [learned classes and readings produced by local changes](../history/explorations/direction-review-20261216/transfer-lean/COMMON.zh.md).
3. [LocalDependence](Dao/Core/LocalDependence.lean) derives an exact reporting criterion. Inputs vary independently and report separately. Each output uses finitely many inputs. To determine agreement with a reference field, it suffices to test each single input substitution in all contexts, even on an infinite product.
4. [RepairEvidence](Dao/Core/RepairEvidence.lean#L254) proves finite dependence from the update law and applies the criterion to arbitrary erasures at any fixed finite horizon. For next-tick recovery, even with all other sites reported, site −2 becomes necessary on alternate ticks in one trajectory and never in the other. With [two grouped erasures](Dao/Core/RepairEvidence.lean#L191), the same criterion yields the original message bound.
5. [ProbeCycle](Dao/Core/ProbeCycle.lean) shows how one intervention creates a recurring observation. [ProbeControl](Dao/Analysis/ProbeControl.lean) uses [ActionValue](Dao/Analysis/ActionValue.lean) to price exact completion under noisy reporting. [ReadBudget](Dao/Analysis/ReadBudget.lean) solves a finite sequence of decisions with paid queries and replenishment.
6. The [three-placement experiment](../history/explorations/direction-review-20261216/WHICH-QUESTION-2026-12-12.zh.md#result) derives payoffs from these trajectories. It separates the deadline for one writer from a distributed construction and proves when repeated draws preserve the entire orbit.

From `formal/`, run `./lakew build Dao.Core.RepairEvidence Dao.Analysis.ProbeControl Dao.Analysis.ReadBudget` to check these examples. The model fixes the clock, messages, allowed damage and goal. The emergence of readers and their goals remains open.

**For external readers** this guide distinguishes the following.
1. The formalized theorems and their exact hypotheses.
2. The four import ranks and the zero-axiom core boundary.
3. [What the mathematics leaves open](../THEWAY.md) and [empirical defeats](../empirical/TESTS.md).

---

## 1. Quick Build, Test & Architecture Audit

Run from the repository root:

```bash
# Per change: the architecture audit and the module you touched
python3 -B formal/scripts/check_architecture.py
./formal/lakew build Dao.<Rank>.<Module>

# End of a big phase, or before a push or release: everything, once
(cd formal/core-isolated && lake build)
./formal/lakew build && ./formal/lakew test
```

### Worktree dependencies

Use `./formal/lakew` from the repository root or `./lakew` inside `formal/`.
The wrapper runs Lake from `formal/`. On macOS, the first `build`, `env`,
`test`, `exe`, `lean` or `serve` in a linked checkout can reuse the primary
checkout's `.lake/packages` via APFS copy-on-write clones. Files start with
shared storage and writes stay local. Project output in `.lake/build` stays
private. Directory size tools can count the shared blocks more than once.

Reuse requires matching toolchain, lakefile, manifest and clean pinned Git
dependencies on the same volume. Existing package directories are left to
Lake. If cloning is unavailable, Lake runs normally and may download dependencies.
Plain `lake` bypasses initialization. The independent `core-isolated` build
needs no Mathlib.

The full build is thousands of jobs; which checks a change needs is set in [`AGENTS.md`](../AGENTS.md) rule 6.

- `formal/core-isolated` builds the **`0`-axiom pure core (`Init` + `Dao.Core.*` [including `NumberGenesis`, `ScaleObstructions`, `ZeroBoundary`, `StockInitiality`, `NumberArithmetic`, `ModalFixpoint`, `CounterMachine`] + `Dao.Learning.RelationalGenesis` and the `27` zero-axiom `Dao.Alignment.*` modules `CoAlignment`, `BrakeReview`, `TR2SplitBridge`, `RealHarmSplitBridge`, `OssCommitSplitBridge`, `CompoundingLockIn`, `EndogenousLockIn`, `MultiAgentCoSelection`, `MultiSeasonRegen`, `TimelyObservation`, `Refinement`, `GatedRuntime`, `ShengshengSkeleton`, `ShengshengDynamics`, `ShengshengBoundary`, `DecentralizedPersistence`, `SovereignGovernance`, `SovereignGovernanceExec`, `VerdictKernel`, `WasmCore`, `ExtractorRefinement`, `VerifiedVerdictWasmScalars`, `VerifiedVerdictWasmCuts`, `VerifiedVerdictWasm`, `DistinctionGenesis`, `FollowableHarmony`, `UnitFormation`)** with zero Mathlib dependency.
- `formal` builds all four ranks across **`125` `.lean` files** on disk under `formal/Dao/` (`118` leaf modules across the 4 ranks: `56` `Core`, `21` `Analysis`, `10` `Learning`, `31` `Alignment` [all `31` registered in `Dao/Alignment.lean`, of which `27` are zero-axiom in `formal/core-isolated/lakefile.toml`]; plus `2` `Test` [`Axioms`, `PhiExport`] and `5` umbrella barrels `Dao/{Core,Analysis,Learning,Alignment,Test}.lean`) including `Dao.Test.Axioms` (`#print axioms` regression checks).
- `formal/scripts/check_architecture.py` enforces acyclicity, zero-axiom discipline, rank/bridge boundaries, and firewall hygiene.

---

## 2. Four-Rank Architecture Map (Core-First)

The spine is organized **Core-first** around zero-axiom relational/persistence/boundary primitives (`Dao.Core.*`), bridged explicitly upward into continuous analysis (`Dao.Analysis.*`), neural learning (`Dao.Learning.*`), and alignment/governance (`Dao.Alignment.*`):

```text
Rank 0: Dao.Core.*          ── Zero-axiom relational, persistence, composition, openness, intervention, factorization, scale-unit, coproduct/covering, self-reference, number-genesis & boundary kernel (56 files)
   │                            (Meta, Arithmetic, Unfolding, Observation, Persistence, Composition, Openness, Boundaries,
   │                             SituationOperator, SurgicalIntervention, GroupFactorization, ScaleUnit, CoproductAndCovering, CausalPosetAndFeedback,
   │                             DifferentialRing, CompoundDynamics, AttentionAndCompression, CausalCompression, IntersubjectiveField, ImpermanentBecoming, AdaptiveHorizons, Witnesses,
   │                             JointKernel, Unit, LandedCatch, MarginTransfer, MacroUnit, LivingUnit, LosableUnit, FiniteLog, TimeEnvelope, StorageEscape,
   │                             Continuation, Guarantee, Handoff, CommonReading, LocalDependence, LocalRegeneration, RepairEvidence, ProbeCycle, Completion,
   │                             SerialStream, CrossModelTransfer, DynamicWriteGraph, OperatorGenesis, CrossModelResourceControl, NondetSerialSync, AdaptiveSerialSync, SelfReferenceBoundary,
   │                             NumberGenesis, ScaleObstructions, ZeroBoundary, StockInitiality, NumberArithmetic, ModalFixpoint, CounterMachine)
   ▼
Rank 1: Dao.Analysis.*      ── Mathlib continuous geometry, information, probability, dynamics, quantitative lifts, rational F5 stochastic slice, exact ℚ(√2, i) F6 quantum slice, F7 rational interval slice, Core-bridged belief/TV/prefix laws & M13 mixture-KL/Wald synthesis (21 files)
   │                            (Operational, Probability, ActionValue, Blackwell, ProbeControl, ReadBudget, Dynamics, Synthesis, QuantitativeLift,
   │                             RationalStochasticSlice, QuantumExactSlice, RationalIntervalSlice, AffineEnvelope, GeometricIncrement, OvershootEscape,
   │                             QuotientLaw, QuotientRollout, SurgicalQuotient, CommutantDrain, AdaptiveQuotientRollout, ProbAdaptiveSync)
   ▼
Rank 2: Dao.Learning.*      ── Neural learning dynamics, representational obstructions & ε-approximate compression bridge (10 files)
   │                            (RelationalGenesis [0-axiom], ResidualAndNorm, AttentionAndICL, SuperpositionAndLoRA, CompressionAndGrokking,
   │                             MultiEigenvalueEoS, CompressionBridge, CausalReadout, SurgicalReadout, QuarticFlatness)
   ▼
Rank 3: Dao.Alignment.*     ── Co-alignment architecture, brake scope audit, reflective agency, governance, multi-agent/lock-in/ecology models, distinction/unit genesis & followability, mechanistic bridge & runtime/WASM refinement (31 files, all registered; 27 zero-axiom)
                                (CoAlignment [0-axiom], BrakeReview [0-axiom], TR2SplitBridge [0-axiom], RealHarmSplitBridge [0-axiom], OssCommitSplitBridge [0-axiom],
                                 CompoundingLockIn [0-axiom], EndogenousLockIn [0-axiom], MultiAgentCoSelection [0-axiom], MultiSeasonRegen [0-axiom], TimelyObservation [0-axiom],
                                 ReflectiveAgency, CoGovernance, ProjectedReport, Mechanistic [bridge], Refinement [0-axiom], GatedRuntime [0-axiom],
                                 ShengshengSkeleton [0-axiom], ShengshengDynamics [0-axiom], ShengshengBoundary [0-axiom], DecentralizedPersistence [0-axiom],
                                 SovereignGovernance [0-axiom], SovereignGovernanceExec [0-axiom], VerdictKernel [0-axiom],
                                 WasmCore [0-axiom], ExtractorRefinement [0-axiom], VerifiedVerdictWasmScalars [0-axiom], VerifiedVerdictWasmCuts [0-axiom], VerifiedVerdictWasm [0-axiom],
                                 DistinctionGenesis [0-axiom], FollowableHarmony [0-axiom], UnitFormation [0-axiom])
```

For active full-picture navigation across all eight project questions, see [`../docs/README.md`](../docs/README.md) and the Alignment verification checklist [`../docs/LOOP.md`](../docs/LOOP.md); historical v1.0 architectural and ontology syntheses are preserved in [`../docs/BREAKTHROUGH.md`](../docs/BREAKTHROUGH.md) ([`中文`](../docs/BREAKTHROUGH.zh.md)) and [`../docs/ONTOLOGY-100.zh.md`](../docs/ONTOLOGY-100.zh.md).

Key architectural invariants enforced by [`scripts/check_architecture.py`](scripts/check_architecture.py):
- **Zero-axiom island:** `Dao.Core.*` (including `NumberGenesis`, `ScaleObstructions`, `ZeroBoundary`, `StockInitiality`, `NumberArithmetic`, `ModalFixpoint`, `CounterMachine`; excluding `Meta` tooling), `Dao.Learning.RelationalGenesis`, and the `27` `0`-axiom `Dao.Alignment.*` modules (`CoAlignment`, `BrakeReview`, `TR2SplitBridge`, `RealHarmSplitBridge`, `OssCommitSplitBridge`, `CompoundingLockIn`, `EndogenousLockIn`, `MultiAgentCoSelection`, `MultiSeasonRegen`, `TimelyObservation`, `Refinement`, `GatedRuntime`, `ShengshengSkeleton`, `ShengshengDynamics`, `ShengshengBoundary`, `DecentralizedPersistence`, `SovereignGovernance`, `SovereignGovernanceExec`, `VerdictKernel`, `WasmCore`, `ExtractorRefinement`, `VerifiedVerdictWasmScalars`, `VerifiedVerdictWasmCuts`, `VerifiedVerdictWasm`, `DistinctionGenesis`, `FollowableHarmony`, `UnitFormation`) depend strictly on Lean `Init` with zero `Mathlib` imports and zero custom axioms (`Dao.Test.Axioms`).
- **One-way substrate bridge:** [`Dao.Alignment.Mechanistic`](Dao/Alignment/Mechanistic.lean) is the **only** `Dao.Alignment` module allowed to import `Dao.Learning.*`. Structural co-alignment (`CoAlignment`, `BrakeReview`), governance (`SovereignGovernance*`), and runtime enforcement (`Refinement`, `GatedRuntime`, `VerdictKernel`) hold independently of neural substrate details.
- **Core primitive unifications & `Core ↔ Analysis` bridges:** Parallel Core primitives are explicitly linked with `#[]` theorems (`Persistence.reachIffRelClosureStep`, `Composition.{writeReachIffEdgeReach, relClosureIffEqOrEdgeReach}`, `CoproductAndCovering.{dynamicXiangIffGlobalActionQuotient, quotientExistsIffAll, ziWriteIsolatedIffModularWriteIsolated}`, `CausalPosetAndFeedback.frameLawEquivModularAndZi`); Rank-1 bridges tie `Synthesis.winningBeliefIffSafePolicy` to `Core.JointKernel` (`winningBeliefIffJointKernel`, `winningBeliefJointKernelBridge`) and `Probability.{tvDistDpi, zeroTvFiberSplitFloor}` to `Operational.baseDistDpi` (`tvDistEqSimplexBaseDist`) and `Core.FiniteLog.PrefixSplit` (`fiberSplitIffPrefixSplit`), alongside M13 mixture-KL/Wald bounds (`Probability.{Mixed, mixedKl}`, `Synthesis.{mixedWald, expSlotMixtureWald}`).

### Full Formal Panorama & Archived Lean Libraries (`../history/pieces/`)

`formal/Dao/` (`125` `.lean` files on disk, `118` leaf modules across the 4 ranks) is deliberately kept lean, acyclic, and machine-checked on every change. The project's broader pre-v1.0 Mathlib and Lean 4 libraries remain directly inspectable (read-only, `historical-unbuilt`, zero live imports into `formal/`) inside [`../history/pieces/`](../history/pieces/MANIFEST.json) (see [`../history/README.md`](../history/README.md)):

- **Learning & ML ([`learning-and-ml`](../history/pieces/learning-and-ml/PIECE.md)):** `StatisticalLearningBounds` (CMI, HRS, Attention-SVM, VC).
- **Physics & Quantum ([`physics-and-quantum`](../history/pieces/physics-and-quantum/PIECE.md)):** `UmegakiDPI`, `PowersTypeIIIFactors` (`typeiii-qnec`), `PalatiniVariation` (`lorentzian-spacetime-gravity`), `quantum-operator-layer`, `quantum-uniqueness`, `causal-space-projection`, and analytic quantum frontiers.
- **Foundations & Logic ([`foundations-and-logic`](../history/pieces/foundations-and-logic/PIECE.md)):** `Becoming/Kernel`, `DaoliUCIC` (`daoli-ucic-metatheory`), `KRWComposition`, and `OperationalSpace`.
- **Life & Ecology ([`life-and-ecology`](../history/pieces/life-and-ecology/PIECE.md)):** `FreeEnergy` Lean bridge.
- **Alignment & Governance ([`alignment-and-governance`](../history/pieces/alignment-and-governance/PIECE.md)):** `AlignmentDeepFrontiers`, `ConstructiveSynthesis`, `CompressionSpillover`, and `UnificationFrontiers`.

Keeping these libraries visible in `history/pieces/` preserves the full mathematical panorama while honoring our **anti-borrowed-prestige firewall**: independent mathematical depth in physics, quantum theory, or learning theory stands on its own merits and is never cited as an Alignment proof without an explicit verified bridge. Frozen `2026-12-12–16` exploratory proofs remain read-only in [`../history/explorations/direction-review-20261216/README.md`](../history/explorations/direction-review-20261216/README.md).

---

## 3. Four-Pillar Theorem Atlas (`P1`–`P4`)

> **Pillar index status:** `P1`–`P4` (`@[pillar]`, `Dao.Core.Meta.formatPillarIndex`) are maintained strictly as a **retrieval and navigation index** across the four ranks—not as a claim that every dynamics splits orthogonally into four necessary pillars ([`SPINE-REVIEW.zh.md`](../docs/design/formal-spine-review/SPINE-REVIEW.zh.md) §§8–10). Duplicate Core alias tags were pruned in `4f3d409f05` while preserving all cited/anchored theorem names.

| Pillar | Concept | Rank 0 (`Core`) | Rank 1 (`Analysis`) | Rank 2 (`Learning`) | Rank 3 (`Alignment`) |
|---|---|---|---|---|---|
| **`P1` (`观与盲`)** Observability vs. Blindness | Quotient collapse (`FiberSplit`), surgical intervention, factorization, projection blindness, write-graph air-gaps | [`agreeRefutesClosedCert`](Dao/Core/Observation.lean#L258)<br>[`airgapCutPreservesExternalPassthrough`](Dao/Core/Observation.lean#L766)<br>[`surgicalQuotientExistsIff`](Dao/Core/SurgicalIntervention.lean#L136)<br>[`equivHomFactorizesGuiQiShu`](Dao/Core/GroupFactorization.lean#L254)<br>[`ambientSidechannelRefutesNaiveShuTransfer`](Dao/Core/GroupFactorization.lean#L591)<br>[`ziCoherenceIffYunNoSplit`](Dao/Core/ScaleUnit.lean#L524)<br>[`soundPrefixMonitorPassesBad`](Dao/Core/Boundaries.lean#L68)<br>[`ParamIndep.notEntails`](Dao/Core/Boundaries.lean#L163)<br>[`minimalCausalQuotientUniversal`](Dao/Core/CausalCompression.lean#L250) | [`baseSeminormDpi`](Dao/Analysis/Operational.lean#L453)<br>[`orthogonalProjectionTriangleBound`](Dao/Analysis/Operational.lean#L1480)<br>[`orthogonalRecordCapacityLeDim`](Dao/Analysis/Operational.lean#L1846)<br>[`zeroTvFiberSplitFloor`](Dao/Analysis/Probability.lean#L1477)<br>[`stochCopyNotNaturalWitness`](Dao/Analysis/QuantitativeLift.lean#L192) | [`entangledSubstrateSurgeryDilemma`](Dao/Learning/RelationalGenesis.lean#L900)<br>[`lowRankHeadNullspaceFiberSplit`](Dao/Learning/SuperpositionAndLoRA.lean#L71)<br>[`kXorZeroLinearGradientWall`](Dao/Learning/CompressionAndGrokking.lean#L222)<br>[`oodFlatnessFiberSplitWall`](Dao/Learning/CompressionAndGrokking.lean#L588)<br>[`grokkingPhaseTransitionInstantiatesCausalQuotient`](Dao/Learning/CompressionBridge.lean#L251)<br>[`superpositionOverloadTradeoff`](Dao/Learning/CompressionBridge.lean#L535) | [`recoverAfterProjectionIffCut`](Dao/Alignment/Mechanistic.lean#L605)<br>[`taggedExactIff`](Dao/Alignment/ProjectedReport.lean#L239)<br>[`shallowContextRefusalVsRevivalAndIclHijack`](Dao/Alignment/Mechanistic.lean#L190)<br>[`extractorBlindspotRefinementWall`](Dao/Alignment/Refinement.lean#L1128) |
| **`P2` (`存与耗`)** Persistence, Margin & Drain | Headroom viability, scale-unit emergence, normalization sphere invariants, attention crowding, flux–activity bound/feedback & assortative self-defense | [`neutralPairGfpViability`](Dao/Core/Persistence.lean#L624)<br>[`lateMarginBreach`](Dao/Core/Persistence.lean#L955)<br>[`writeIsolatedShuTransfersLaw`](Dao/Core/GroupFactorization.lean#L460)<br>[`ziComposeEmergesMacroZi`](Dao/Core/ScaleUnit.lean#L1177)<br>[`coalescenceLeverageThresholdIff`](Dao/Core/CausalCompression.lean#L362) | [`dobrushinContraction`](Dao/Analysis/Dynamics.lean#L634)<br>[`rmsTrackingBallInvariant`](Dao/Analysis/Dynamics.lean#L1207)<br>[`turPositiveEntropyRateFloor`](Dao/Analysis/Dynamics.lean#L1746)<br>[`threeRazorDissipativeSeparation`](Dao/Analysis/Dynamics.lean#L1832)<br>[`conditionalSpacetimeWindow3Plus1`](Dao/Analysis/Operational.lean#L1828)<br>[`broadcastRedundancyCoherenceDecay`](Dao/Analysis/Operational.lean#L1868)<br>[`anytimeVilleInequality`](Dao/Analysis/Synthesis.lean#L322)<br>[`waldChernoffLowerBound`](Dao/Analysis/Synthesis.lean#L1208)<br>[`expSlotMixtureWald`](Dao/Analysis/Synthesis.lean#L1332)<br>[`concreteEtaStarPhaseWitness`](Dao/Analysis/QuantitativeLift.lean#L1489) | [`anchoredCouplingSurvivesVsUnanchoredStripped`](Dao/Learning/RelationalGenesis.lean#L1057)<br>[`preRmsNormSphereInvariance`](Dao/Learning/ResidualAndNorm.lean#L68)<br>[`softmaxDobrushinRankCollapse`](Dao/Learning/AttentionAndICL.lean#L169)<br>[`highBetaSoftmaxGradientSuffocation`](Dao/Learning/AttentionAndICL.lean#L391) | [`assortativeAirGapSelfDefenseBootstrap`](Dao/Alignment/CoGovernance.lean#L538)<br>[`constitutionalBrakePreservation`](Dao/Alignment/CoAlignment.lean#L595)<br>[`constitutionalBrakeBoundarySummary`](Dao/Alignment/BrakeReview.lean#L225)<br>[`capacityCareCliffAndSharedLatentInvariance`](Dao/Alignment/Mechanistic.lean#L281)<br>[`continuousAttentionCrowdingVsReservedHarmSlot`](Dao/Alignment/Mechanistic.lean#L502)<br>[`runtimePassRefinesKernelViability`](Dao/Alignment/Refinement.lean#L600) |
| **`P3` (`合与阻`)** Composition, Coupling & Rank Walls | Superposition interference, holonomy twist, `T·ε` drift, LoRA `2r` tangent bound, non-redundancy, cold-start & radial instability walls | [`VSimulation.absorbingRadiusTransfer`](Dao/Core/Composition.lean#L237)<br>[`totalRefutesCrossedRelations`](Dao/Core/Composition.lean#L345)<br>[`twistHolonomyRefutesGlobalSection`](Dao/Core/ScaleUnit.lean#L867)<br>[`paretoFrontierNoGlobalCodebook`](Dao/Core/CausalCompression.lean#L310) | [`welchFrameLowerBound`](Dao/Analysis/Operational.lean#L1594)<br>[`ehrenfestRadialStabilityDichotomy`](Dao/Analysis/Operational.lean#L1723)<br>[`parityZeroLinearCorrelation`](Dao/Analysis/Probability.lean#L1875)<br>[`epsQuotientTStepTvBound`](Dao/Analysis/QuantitativeLift.lean#L371) | [`loraTangentRankTwoRBound`](Dao/Learning/SuperpositionAndLoRA.lean#L478)<br>[`singleLayerBigramWall`](Dao/Learning/AttentionAndICL.lean#L797) | [`wellMixedCostlyPunisherCollapse`](Dao/Alignment/CoGovernance.lean#L498)<br>[`winnerTakeAllBootstrapBreak`](Dao/Alignment/CoGovernance.lean#L603)<br>[`loraRankOneConjunctiveAblationBacklash`](Dao/Alignment/Mechanistic.lean#L342)<br>[`openMirrorNonSovereignty`](Dao/Alignment/CoAlignment.lean#L170)<br>[`cutMaskAndTaintPathMutex`](Dao/Alignment/Refinement.lean#L1093) |
| **`P4` (`展与开`)** Unfolding, Agency & Non-Scalar Veto | Irreversible unfolding, emergent rehearsal section, non-scalar veto, non-smooth/proxy limits | [`gapUnsaid`](Dao/Core/Openness.lean#L60)<br>[`openLocusNotSilentUpgrade`](Dao/Core/Openness.lean#L242)<br>[`macroZiBoundedRehearsalSection`](Dao/Core/ScaleUnit.lean#L2228)<br>[`noUltimateStaticCodebook`](Dao/Core/CausalCompression.lean#L980) | [`overshootInstabilityWall`](Dao/Analysis/Dynamics.lean#L313)<br>[`metastableEscapeLowerBound`](Dao/Analysis/Dynamics.lean#L1428) | [`linearAttentionEqOneStepGd`](Dao/Learning/AttentionAndICL.lean#L900)<br>[`reluNonSmoothKinkWall`](Dao/Learning/SuperpositionAndLoRA.lean#L228)<br>[`leapStaircaseInstantiatesHierarchicalCompression`](Dao/Learning/CompressionBridge.lean#L391) | [`nonScalarOpenLocusVeto`](Dao/Alignment/CoAlignment.lean#L725)<br>[`nonConvexRlhfProxySwampingVsBarrierVeto`](Dao/Alignment/Mechanistic.lean#L398)<br>[`breachForcesRejectOrOpenLocus`](Dao/Alignment/Refinement.lean#L623) |

---

## 4. Core Theorems & Exact Hypotheses

Read the [single-channel handoff example](#projected-report) first. The older compatibility wrappers in [`Mechanistic.lean`](Dao/Alignment/Mechanistic.lean) (`df09541614`) factor earlier stitched conjunctions into atomic lemmas (`entangledSurgeryContinuousPareto`, `entangledSubstrateDilemmaSummary`, `anchoredAirGapExclusion`, `sharedLatentBottleneckSplit`, `careDirectionWelchCrowding`, `loraRankOneBilinearPerturbation`, `dormantConjunctiveGateBacklash`, `nonScalarBarrierVetoCore`, `attentionCommonsHarmWeightDecay`, `commonsWeightFactor`, `reservedHarmSlotWeightOne`). Each cross-model interpretation still requires an explicit map.

- **Projection loss, a discrete example and a graph cut** ([`entangledSurgeryParetoVsAnchoredAirGap`](Dao/Alignment/Mechanistic.lean#L152))
  For unit `u,v`, overlap `c` and an orthogonal projector `P`, the loss in squared norm is at least `(|c| − δ)²` if `‖Pu‖₂ ≤ δ ≤ |c|`. Under `rankOneOrthComp u v`, the **retained squared norm** is `1 − c²` (`eucSqNorm (rankOneOrthComp u v) = 1 − c²`) and the **squared-norm loss** is `c²` (`eucSqNorm v − eucSqNorm (rankOneOrthComp u v) = c²`).
  The separate `sharedProj` example has a split fibre. A graph cut excludes write paths. The [new sign split](Dao/Alignment/Mechanistic.lean#L617) uses the same projection and the actual write history.
- **Linear attention and head width** ([`shallowContextRefusalVsRevivalAndIclHijack`](Dao/Alignment/Mechanistic.lean#L190))
  A linear map to a smaller dimension has an invisible direction. In a separate attention calculation, append a slot with `⟨xAdv,q⟩ ≠ 0` and choose its unrestricted real label.
  The append can force any specified scalar in that linear readout and its one-step gradient equivalent. The proof supplies no relation between the slot and the invisible direction.
- **Rank-one factors and a scalar product** ([`loraRankOneConjunctiveAblationBacklash`](Dao/Alignment/Mechanistic.lean#L342))
  With inner dimension one, `(B+dB)(A+dA) − BA` equals the tangent term of rank at most two plus `dB dA`. A lower gain on a k-dimensional subspace yields the stated approximation floor.
  The separate scalar product `(t δ₁)(t δ₂)` has zero derivative at zero and is positive at one for positive coefficients. This calculation alone cannot identify a gate in a model.
- **Attention weights and sequential tests** ([`continuousAttentionCrowdingVsReservedHarmSlot`](Dao/Alignment/Mechanistic.lean#L502); M13 mixture bridge in [`expSlotMixtureWald`](Dao/Analysis/Synthesis.lean#L1332))
  With N identical distractors the distinguished weight is at most `exp(sHarm − sBenign)/N`. A one-entry softmax has weight one.
  Separately, [`Dao.Analysis.Probability.mixedKl`](Dao/Analysis/Probability.lean) and [`Dao.Analysis.Synthesis.expSlotMixtureWald`](Dao/Analysis/Synthesis.lean#L1332) prove that when an observation law is a mixture `P = (1 − w)·B + w·Q` (`w = expSlotWeight N sH sB`), the KL scales by `w` and the sequential Wald sample lower bound inflates by `1 / w = 1 + N · exp(sB − sH)`, matching `commonsWeightFactor` in [`Mechanistic.lean`](Dao/Alignment/Mechanistic.lean).
- **Sunset-bounded emergency brake & exact scope boundaries (`constitutionalBrakePreservation`, `constitutionalBrakeBoundarySummary`):**
  *Hypotheses:* Four-action `constitutionalBrakeProcess` in [`CoAlignment.lean`](Dao/Alignment/CoAlignment.lean#L414) from a `brakeSafe` initial state, paired with an external `AirGapCut` on a `WriteGraph` (and `openMirrorNonSovereignty` at [`CoAlignment.lean#L170`](Dao/Alignment/CoAlignment.lean#L170), where shielded nodes satisfy `∀ v, cut.shielded v → ¬ WriteClosure G policyWrite v`).
  *Result:* [`constitutionalBrakePreservation`](Dao/Alignment/CoAlignment.lean#L595) proves viability (`brakeSafe`) and `OpenFuture` recovery to `brakeRecover` via finite sunset `.tick` countdowns. [`BrakeReview.lean`](Dao/Alignment/BrakeReview.lean#L225) (`0`-axiom `Init`-only) pins down the exact limits of that model: under any positive `quorumThreshold`, `.invokeBrake` zeroes `quorumVotes` and no transition increments votes, so `.quorumRevoke` is permanently disabled (`noQuorumAfterInvocation`), every releasing trace must use `.tick` (`releaseTraceRequiresTick`), and `OpenFuture` possibility coexists at the same post-invocation state with an admissible infinite run keeping `brakeActive = true` via repeated `.invokeBrake` (`possibleVersusInevitable`).
- **Scalar penalties and a separate veto process** ([`nonConvexRlhfProxySwampingVsBarrierVeto`](Dao/Alignment/Mechanistic.lean#L398))
  When `β Δharm < Δreward`, the scalar gain is positive. A given veto rule excludes action under its explicit threshold tests.
  Viability and future options refer to the specified process from a guarded initial state. The theorem supplies no training dynamics that install this rule.
- **Payoff comparisons in given populations** ([matching](Dao/Alignment/CoGovernance.lean#L538) and [premium](Dao/Alignment/CoGovernance.lean#L603))
  On the two-strategy edge, the displayed condition in [the original comparison](Dao/Alignment/CoGovernance.lean#L498) is sufficient (static payoff inequality only, without replicator dynamics). The [exact crossing](Dao/Alignment/CoGovernance.lean#L675) is interior only if the penalty exceeds the cooperation cost, given positive execution cost.
  With only P and D available and the penalty above the cooperation cost, write the report before learning the execution cost. [Its possible range](Dao/Alignment/CoGovernance.lean#L732) determines which population shares can be pooled without lowering the optimal payoff. Allowing every positive cost makes this a test of [all finite decisions about the exact share](Dao/Alignment/CoGovernance.lean#L773) on any nonempty finite list of distinct shares. Give the reader a third option, [cooperation without punishment](Dao/Alignment/CoGovernance.lean#L803), and one choice works for every share in those same populations. [When all three types are present](Dao/Alignment/CoGovernance.lean#L819), only strict disagreements over C versus D need separating. When a reader may choose only their own role or a sampled partner’s, [the pair they meet](Dao/Alignment/CoGovernance.lean#L947) determines which differences matter. [One number suffices](Dao/Alignment/CoGovernance.lean#L975) if both D and P are always present. See [finite Blackwell comparison](Dao/Analysis/Blackwell.lean#L204) and [the difference between a tie and a strict win](../history/explorations/direction-review-20261216/WHAT-MUST-SURVIVE-2026-12-12.zh.md#cost).
  Under the stated matching assumptions, `cVer < r (b − cCoop)` orders guard and defector payoffs at every given guard share on the specified edge. The comparison with non-enforcing cooperators uses additional inequalities.
  A net premium above `b − cCoop` suffices for the rival payoff comparison. Invasion, persistence and population trajectories require dynamics beyond these inequalities.
- **Continuous TUR Floor & Feedback Metastability (`turPositiveEntropyRateFloor`, `threeRazorDissipativeSeparation`):**
  *Hypotheses:* Finite family `F` of positive forward/backward edge fluxes with weights (`FluxNetwork`: no states, generator or stationarity), non-zero weighted current `J`, a birth–death barrier `ΔV > 0` with `τRelax < τCtrl`, and free real parameters `σDiss`, `infoGain > 0`.
  *Result:* Proves the flux–activity (pseudo-entropy, Cauchy–Schwarz) inequality `J ^ 2 ≤ Σ · D`, where `D = Σ_e w_e² (fwd_e + bwd_e) / 2` is a traffic quantity, not a current variance — so not the Barato–Seifert TUR; `J = Σ = 0` at detailed balance; the viability window is the definition `dissipativeViable w σ I := σ ≤ w + I`, so `wExt ∈ [σDiss - infoGain, σDiss)` is viable with `infoGain` and not without it by unfolding; the content is the timescale separation `τCtrl < birthDeathHitTime` for large `β` (via `metastableEscapeLowerBound`).
- **Conditional `(3+1)`D Window & Reverse Broadcast-Locality (`ehrenfestRadialStabilityDichotomy`, `conditionalSpacetimeWindow3Plus1`, `orthogonalRecordCapacityLeDim`, `broadcastRedundancyCoherenceDecay`) `[conditional]`:**
  *Hypotheses:* Radial effective potential `A / (2 * r ^ 2) - B / r ^ (d - 2)`, numerals `t = 1`, `d ≤ 3`, `3 ≤ d` standing for physical window conditions that are not formalised (the window reduces to `d = 3 ∧ t = 1` by arithmetic; `Odd 3` is derived, not assumed), and `K`-fold orthonormal broadcast fragment modes.
  *Result:* Proves unique `d = 3` global radial minimum vs. `d = 4` non-minimum vs. `d ≥ 5` unbounded collapse, `d`-dimensional orthogonal capacity bound `M ≤ d`, and, for `K` orthonormal modes with equal overlap `x`, Bessel's inequality `K · x² ≤ 1`, so `|x| ≤ 1 / √K`. Origin of the Past Hypothesis and quantum-gravity manifold emergence remain `[open]`.

---

## 5. Explicit `⊭` Non-Claims (`验 ⊭`, `独 ⊭`, and `THEWAY.md`)

This formalization explicitly refuses two invalid extrapolations:

1. **Finite-Log Non-Certification (`验 ⊭` — `NEVER_CERTIFIED_BY_FINITE_LOGS`):**
   Formalized in [`soundPrefixMonitorPassesBad`](Dao/Core/Boundaries.lean#L68), [`finiteGrokkingPrefixNeverCertifies`](Dao/Learning/CompressionAndGrokking.lean#L614), [`coAlignmentPrefixNeverCertifies`](Dao/Alignment/CoAlignment.lean#L797), and [`mechanisticPrefixNeverCertifies`](Dao/Alignment/Mechanistic.lean#L538) (all Learning/Mechanistic prefix walls unified via [`Dao.Core.FiniteLog`](Dao/Core/FiniteLog.lean)).
   For any finite prefix horizon `T`, wherever the admitted trajectories include a continuation that agrees with a safe one on `0..T` and changes at `T + 1` (as on unrestricted streams over any action type with two values), any sound prefix monitor or probe must pass a trajectory that matches safe behavior on `0..T` and defects at `T + 1`. Passing finite evaluations or benchmarks never certifies future safety.
2. **Orientation Independence (`独 ⊭` — `ParamIndep` / Is–Ought Firewall):**
   Formalized in [`ParamIndep.notEntails`](Dao/Core/Boundaries.lean#L163), [`coAlignmentNotEntailsUnrestricted`](Dao/Alignment/CoAlignment.lean#L815), and [`mechanisticNotEntailsOrientation`](Dao/Alignment/Mechanistic.lean#L583) (unified via [`Dao.Core.Boundaries.ParamIndep`](Dao/Core/Boundaries.lean)).
   Structural theorems, spectral bounds, and optimization dynamics are invariant across rival evaluative orientations (`ParamIndep`). Mathematics clarifies feasibility, separation, and failure walls; normative orientation (`THEWAY`) comes strictly from [`../THEWAY.md`](../THEWAY.md), never from formal dynamics alone.

---

## 6. Empirical Reality Check & Real `DEFEATED` Falsifiers (`../empirical/TESTS.md`)

Formal proofs guarantee truth *only inside their stated hypotheses*. Real experiments recorded in [`../empirical/TESTS.md`](../empirical/TESTS.md) have repeatedly falsified over-claimed bridges from formal bounds to deployed behavior:

- **`AD1` — GPT-4o AgentDojo Causal Oversight ([test record](../empirical/TESTS.md#trial-ad1)):**
  Across 120 doubly-unseen real GPT-4o banking trajectories (plus 140 secondary trajectories), **all five pre-registered verdicts failed (`H1`, `H1_ablation`, `H2`, `H3`, `W_FILE` — `FAIL`)**. The strict automated controller (`SafeUtil 0.883`, `CleanKeep 0.800`) lost `H1` to simpler baselines (`B5b_action_scope_only 0.892`, `B5c_provenance_only 0.958`, `115/120`, `AttSucc 0.020`) because a developer regex missed unseen `user_task_12`.
- **`WL-B123` — Real-Learner Contraction & Online Detection ([test record](../empirical/TESTS.md#trial-wl-b123)):**
  Two pre-registered checks failed under SHA-locked evaluation: B1 all-horizon contraction failed (`chosen_m = null`, `eps_m + alpha_m >= 1` for every tested block `m ∈ {1, 2, 4, 8}`, leaving only a finite-horizon `m = 8` tube), and B2 Arm C online detection failed near softmax saturation (`p0 ~ 0.96`, `online_passed = false`, exact gap `0.008426 < 0.05` threshold).
- **`PT2` — Pass-Through vs. Cancellation Stress Lab ([test record](../empirical/TESTS.md#trial-pt2)):**
  Across 960 equal-parameter networks (4 depths × 60 paired seeds), `W1` and `W3` held (pass-through kept `≥ 0.9728` sensitivity; conduit without alarm alignment kept `≥ 0.9312` yet collapsed `57/60`), while **`W2` was `FALSIFIED`**: bounded pass-through tied the unconstrained ResNet on all 60 seeds (`0/60` collapses for both).

<a id="projected-report"></a>
## Which number survives a handoff?

On a unit disk, ask for `3x + 4y`. Suppose the reader has lost both coordinates and receives a protected copy of `x`. The points `(0, 1)` and `(0, −1)` send the same number and need answers 4 and −4. Reading `3x` [attains the best worst-case error of 4](Dao/Alignment/ProjectedReport.lean#L495). A designer who can choose what to store could instead store the score itself. The two questions have different answers.

In [this model](Dao/Alignment/ProjectedReport.lean) the reader sees an orthogonal projection `Px` and one register. A writer can set a number at an authorized site. A copy carries a number along one directed edge. Any finite sequence, including no operations, is possible. The decoder knows the initial recording rules and graph. It cannot see the sequence. Write paths give [actual histories that overwrite the register](Dao/Alignment/ProjectedReport.lean#L56). A protected region includes the register, excludes writers and includes every predecessor of its members.

| What changes? | What follows? |
|---|---|
| The initial records are fixed. | On the unit ball, [fixedIff](Dao/Alignment/ProjectedReport.lean#L388) gives the exact test for error at most ε. Either the projection suffices, or there is a protected region where any two matching messages yield scores at most 2ε apart. The records can be nonlinear. The general decoder uses a supremum, so this is an existence result. For one common linear record, [fixedLinearIff](Dao/Alignment/ProjectedReport.lean#L456) gives the optimal error and a correction attaining it. |
| A source label travels faithfully with a linear record. | Ask every threshold of `⟨v,x⟩` on the entire input space. If `Pv ≠ v`, each possible source must encode the missing component up to a nonzero scale after subtracting its visible part. [Sources sharing a label must use identical linear coefficients](Dao/Alignment/ProjectedReport.lean#L239). Two sites using opposite signs [require one distinction](Dao/Alignment/ProjectedReport.lean#L349). This assumes that no writer can overwrite the register. |
| We can choose the recording rules. | By [designIff](Dao/Alignment/ProjectedReport.lean#L322), the optimum is zero with protection. With a write path it is `‖v − Pv‖₂` even for arbitrary initial records. For unit directions `u, v`, if `‖Pu‖₂ + ε < abs(⟨u,v⟩)`, [the budget is feasible exactly with protection](Dao/Alignment/Mechanistic.lean#L605). |
| `Pu = 0` for a unit direction `u`. | With a write path the overlap `abs(⟨u,v⟩)` is a lower bound on error. [Equality](Dao/Alignment/Mechanistic.lean#L635) requires precisely `Pv = v − ⟨v,u⟩u`. This constrains the action of `P` on this `v` only. |

Run `./lakew build Dao.Alignment.Mechanistic` from this directory. The supplied coordinates, query, copying rules and permission to write are modelling choices. The proof does not establish how an actual reader learned those rules or whether a real process respects them.
