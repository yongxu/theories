import Lean
import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment

/-!
# Black-Box Axiom, Purity & Pillar Audit (`Dao.Test.Axioms`)

Enforces the `0`-axiom `Init`-only contract across all `56` zero-axiom `Dao.Core*` modules
(`Dao.Core` barrel + `55` core theory submodules, excluding `Dao.Core.Meta`) plus the `28`
zero-axiom domain modules (`Dao.Learning.RelationalGenesis`, `Dao.Alignment.CoAlignment`,
`Dao.Alignment.BrakeReview`, `Dao.Alignment.TR2SplitBridge`, `Dao.Alignment.RealHarmSplitBridge`, `Dao.Alignment.OssCommitSplitBridge`, `Dao.Alignment.CompoundingLockIn`, `Dao.Alignment.EndogenousLockIn`, `Dao.Alignment.MultiAgentCoSelection`, `Dao.Alignment.MultiSeasonRegen`, `Dao.Alignment.TimelyObservation`, `Dao.Alignment.DistinctionGenesis`, `Dao.Alignment.FollowableHarmony`, `Dao.Alignment.UnitFormation`, `Dao.Alignment.Refinement`, `Dao.Alignment.GatedRuntime`, `Dao.Alignment.ShengshengSkeleton`, `Dao.Alignment.ShengshengDynamics`, `Dao.Alignment.ShengshengBoundary`, `Dao.Alignment.DecentralizedPersistence`, `Dao.Alignment.SovereignGovernance`, `Dao.Alignment.SovereignGovernanceExec`, `Dao.Alignment.VerdictKernel`, `Dao.Alignment.WasmCore`, `Dao.Alignment.ExtractorRefinement`, `Dao.Alignment.VerifiedVerdictWasmScalars`, `Dao.Alignment.VerifiedVerdictWasmCuts`, `Dao.Alignment.VerifiedVerdictWasm`), and the standard-axiom Mathlib contract across all `21` `Dao.Analysis`
submodules and the Mathlib-backed domain modules (`Dao.Learning.*` and `Dao.Alignment.*`):
1. `#guard_msgs in #print axioms` spot-checks on flagship theorems across every core theory submodule
   (`Arithmetic`, `Unfolding`, `Observation`, `Persistence`, `Composition`, `Openness`,
   `Boundaries`, `SituationOperator`, `SurgicalIntervention`, `GroupFactorization`, `ScaleUnit`,
   `CoproductAndCovering`, `CausalPosetAndFeedback`, `DifferentialRing`, `CompoundDynamics`,
   `AttentionAndCompression`, `IntersubjectiveField`, `ImpermanentBecoming`, `AdaptiveHorizons`, `Witnesses`,
   `CausalCompression`, `JointKernel`, `Unit`, `LandedCatch`, `MarginTransfer`, `MacroUnit`, `LivingUnit`, `LosableUnit`, `FiniteLog`, `TimeEnvelope`, `StorageEscape`, `Continuation`, `Guarantee`, `Handoff`, `CommonReading`, `LocalDependence`, `LocalRegeneration`, `RepairEvidence`, `ProbeCycle`, `Completion`, `SerialStream`, `CrossModelTransfer`, `DynamicWriteGraph`, `OperatorGenesis`, `CrossModelResourceControl`, `NondetSerialSync`, `AdaptiveSerialSync`, `SelfReferenceBoundary`, `NumberGenesis`, `ScaleObstructions`, `ZeroBoundary`, `StockInitiality`, `NumberArithmetic`, `ModalFixpoint`, `CounterMachine`), every analysis module
   (`Operational`, `Probability`, `Dynamics`, `Synthesis`, `QuantitativeLift`,
   `RationalStochasticSlice`, `QuantumExactSlice`, `RationalIntervalSlice`, `AffineEnvelope`, `GeometricIncrement`, `OvershootEscape`,
   `QuotientLaw`, `QuotientRollout`, `ActionValue`, `Blackwell`, `ProbeControl`, `ReadBudget`, `SurgicalQuotient`, `CommutantDrain`, `AdaptiveQuotientRollout`, `ProbAdaptiveSync`), every `0`-axiom domain module
   (`RelationalGenesis`, `CoAlignment`, `BrakeReview`, `TR2SplitBridge`, `RealHarmSplitBridge`, `OssCommitSplitBridge`, `CompoundingLockIn`, `EndogenousLockIn`, `MultiAgentCoSelection`, `MultiSeasonRegen`, `TimelyObservation`, `DistinctionGenesis`, `FollowableHarmony`, `UnitFormation`, `Refinement`, `GatedRuntime`, `ShengshengSkeleton`, `ShengshengDynamics`, `ShengshengBoundary`, `DecentralizedPersistence`, `SovereignGovernance`, `SovereignGovernanceExec`, `VerdictKernel`, `WasmCore`, `ExtractorRefinement`, `VerifiedVerdictWasmScalars`, `VerifiedVerdictWasmCuts`, `VerifiedVerdictWasm`), and every Mathlib-backed domain module
   (`ResidualAndNorm`, `AttentionAndICL`, `SuperpositionAndLoRA`, `CompressionAndGrokking`,
   `CompressionBridge`, `MultiEigenvalueEoS`, `CausalReadout`, `SurgicalReadout`, `QuarticFlatness`, `ReflectiveAgency`, `CoGovernance`, `ProjectedReport`, `Mechanistic`).
2. Full-environment `Lean.collectAxioms` sweep over `env.constants`:
   - `Dao.Core` and `Dao.Core.*` (excluding `Dao.Core.Meta*`) AND zero-axiom domain modules
     (`Dao.Learning.RelationalGenesis`, `Dao.Alignment.CoAlignment`, `Dao.Alignment.BrakeReview`,
      `Dao.Alignment.TR2SplitBridge`, `Dao.Alignment.RealHarmSplitBridge`, `Dao.Alignment.OssCommitSplitBridge`, `Dao.Alignment.CompoundingLockIn`, `Dao.Alignment.EndogenousLockIn`, `Dao.Alignment.MultiAgentCoSelection`, `Dao.Alignment.MultiSeasonRegen`, `Dao.Alignment.TimelyObservation`, `Dao.Alignment.DistinctionGenesis`, `Dao.Alignment.FollowableHarmony`, `Dao.Alignment.UnitFormation`,
      `Dao.Alignment.Refinement`, `Dao.Alignment.GatedRuntime`, `Dao.Alignment.ShengshengSkeleton`,
      `Dao.Alignment.ShengshengDynamics`, `Dao.Alignment.ShengshengBoundary`,
      `Dao.Alignment.DecentralizedPersistence`, `Dao.Alignment.SovereignGovernance`,
      `Dao.Alignment.SovereignGovernanceExec`, `Dao.Alignment.VerdictKernel`,
      `Dao.Alignment.WasmCore`, `Dao.Alignment.ExtractorRefinement`,
      `Dao.Alignment.VerifiedVerdictWasmScalars`, `Dao.Alignment.VerifiedVerdictWasmCuts`,
      `Dao.Alignment.VerifiedVerdictWasm`):
     - `sorryAx` rejected unconditionally.
     - `*.injEq` constants permitted `axioms ⊆ [propext]` (with zero `.injEq` exemption enforced
       across all declarations of `CrossModelTransfer`, `CrossModelResourceControl`,
       `DynamicWriteGraph`, `NondetSerialSync`, `AdaptiveSerialSync`, `SelfReferenceBoundary`,
       `NumberGenesis`, `ScaleObstructions`, `ZeroBoundary`, `StockInitiality`,
       `NumberArithmetic`, `ModalFixpoint`, `CounterMachine`,
       `TimelyObservation`, `ShengshengSkeleton`, `ShengshengDynamics`,
       `ShengshengBoundary`, `DecentralizedPersistence`, `SovereignGovernance`, `SovereignGovernanceExec`,
       `VerdictKernel`, `WasmCore`, `ExtractorRefinement`, `VerifiedVerdictWasmScalars`,
       `VerifiedVerdictWasmCuts`, `VerifiedVerdictWasm`, `RealHarmSplitBridge`, `OssCommitSplitBridge`, `EndogenousLockIn`,
       `MultiAgentCoSelection`, `DistinctionGenesis`, `FollowableHarmony`, and `UnitFormation`).
     - All other constants (defs, theorems, inductive constructors, instances, etc.) enforced
       strictly `axioms == #[]`.
   - `Dao.Core.Meta*`:
     - `sorryAx` rejected unconditionally.
     - Enforces `axioms ⊆ [propext, Classical.choice, Quot.sound]`.
   - `Dao.Analysis*`, Mathlib-backed `Dao.Learning*`, and Mathlib-backed `Dao.Alignment*`:
     - `sorryAx` rejected unconditionally.
     - Enforces `axioms ⊆ [propext, Classical.choice, Quot.sound]`.
3. `run_cmd` verification of `Dao.Core.Meta.formatPillarIndex` asserting non-empty `[pillar]`
   (`P1`–`P4`) and `[refines]` output, including full coverage of `Dao.Analysis.*`,
   `Dao.Learning.*`, and `Dao.Alignment.*` entries and refined `Dao.Core.*`/`Dao.Analysis.*`
   targets.
-/

namespace Dao.Test.Axioms

/-! ## 1. Flagship `#guard_msgs in #print axioms` Checks Across Every Core Theory Module -/

-- `Dao.Core.Arithmetic`
/-- info: 'Dao.Core.Arithmetic.addRightCancel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.addRightCancel

/-- info: 'Dao.Core.Arithmetic.positiveFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.positiveFloor

/-- info: 'Dao.Core.Arithmetic.divModDecomp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.divModDecomp

/-- info: 'Dao.Core.Arithmetic.revisitsWithin' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.revisitsWithin

/-- info: 'Dao.Core.Arithmetic.weierstrassList' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.weierstrassList

/-- info: 'Dao.Core.Arithmetic.residualStackUniformFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Arithmetic.residualStackUniformFloor

-- `Dao.Core.Unfolding`
/-- info: 'Dao.Core.Unfolding.traceAppendIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.traceAppendIff

/-- info: 'Dao.Core.Unfolding.traceProductIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.traceProductIff

/-- info: 'Dao.Core.Unfolding.projectionExactIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.projectionExactIff

/-- info: 'Dao.Core.Unfolding.localExactIffTraceExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.localExactIffTraceExact

/-- info: 'Dao.Core.Unfolding.runsRelated' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.runsRelated

/-- info: 'Dao.Core.Unfolding.Invariant.trace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unfolding.Invariant.trace

-- `Dao.Core.Observation`
/-- info: 'Dao.Core.Observation.respectingReadsAlike' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.respectingReadsAlike

/-- info: 'Dao.Core.Observation.agreeRefutesClosedCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.agreeRefutesClosedCert

/-- info: 'Dao.Core.Observation.wideningRefinesSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.wideningRefinesSeparates

/-- info: 'Dao.Core.Observation.exactSummaryIffFibers' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.exactSummaryIffFibers

/-- info: 'Dao.Core.Observation.Response.sharedIffCommon' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.Response.sharedIffCommon

/-- info: 'Dao.Core.Observation.Response.conflict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.Response.conflict

/-- info: 'Dao.Core.Observation.Response.sharedIffDecode' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.Response.sharedIffDecode

/-- info: 'Dao.Core.Observation.Response.exactSummaryIffCommon' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.Response.exactSummaryIffCommon

/-- info: 'Dao.Core.Observation.optimumEndsBeyond' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.optimumEndsBeyond

/-- info: 'Dao.Core.Observation.lockedStays' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.lockedStays

/-- info: 'Dao.Core.Observation.airgapCutPreservesExternalPassthrough' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Observation.airgapCutPreservesExternalPassthrough

-- `Dao.Core.Persistence`
/-- info: 'Dao.Core.Persistence.gfpFixed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.gfpFixed

/-- info: 'Dao.Core.Persistence.lfpFixed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.lfpFixed

/-- info: 'Dao.Core.Persistence.lfpBoxNonrecurrent' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.lfpBoxNonrecurrent

/-- info: 'Dao.Core.Persistence.kernelIffGfp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.kernelIffGfp

/-- info: 'Dao.Core.Persistence.OrderedScale.interchangeIffCommAssoc' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.OrderedScale.interchangeIffCommAssoc

/-- info: 'Dao.Core.Persistence.neutralPairGfpViability' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.neutralPairGfpViability

/-- info: 'Dao.Core.Persistence.cyclicPairDissipativeInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.cyclicPairDissipativeInvariant

/-- info: 'Dao.Core.Persistence.lateMarginBreach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.lateMarginBreach

/-- info: 'Dao.Core.Persistence.monitorPlantEarlySavesVsBlindCollapse' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.monitorPlantEarlySavesVsBlindCollapse

/-- info: 'Dao.Core.Persistence.reachIffRelClosureStep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Persistence.reachIffRelClosureStep

-- `Dao.Core.Composition`
/-- info: 'Dao.Core.Composition.VSimulation.absorbingRadiusTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.VSimulation.absorbingRadiusTransfer

/-- info: 'Dao.Core.Composition.totalRefutesCrossedRelations' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.totalRefutesCrossedRelations

/-- info: 'Dao.Core.Composition.totalSafeIffNested' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.totalSafeIffNested

/-- info: 'Dao.Core.Composition.BoundedRankChain.stabilizes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.BoundedRankChain.stabilizes

/-- info: 'Dao.Core.Composition.natPigeonholeBounded' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.natPigeonholeBounded

/-- info: 'Dao.Core.Composition.hasPredecessorsIffReachedFromCycle' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.hasPredecessorsIffReachedFromCycle

/-- info: 'Dao.Core.Composition.coprimePhaseHit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.coprimePhaseHit

/-- info: 'Dao.Core.Composition.noTwoThreeCollision' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.noTwoThreeCollision

/-- info: 'Dao.Core.Composition.LinearSystem.contradictsNoGlobal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.LinearSystem.contradictsNoGlobal

/-- info: 'Dao.Core.Composition.concurrentDrainBreachesFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.concurrentDrainBreachesFloor

/-- info: 'Dao.Core.Composition.serialSchedulePreservesFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.serialSchedulePreservesFloor

/-- info: 'Dao.Core.Composition.writeReachIffEdgeReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Composition.writeReachIffEdgeReach

-- `Dao.Core.Openness`
/-- info: 'Dao.Core.Openness.gapUnsaid' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.gapUnsaid

/-- info: 'Dao.Core.Openness.fixedOfComplete' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.fixedOfComplete

/-- info: 'Dao.Core.Openness.claimsIncomplete' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.claimsIncomplete

/-- info: 'Dao.Core.Openness.Unfolds.neverReturns' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.Unfolds.neverReturns

/-- info: 'Dao.Core.Openness.unfoldingUnfolds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.unfoldingUnfolds

/-- info: 'Dao.Core.Openness.openLocusNotSilentUpgrade' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.openLocusNotSilentUpgrade

/-- info: 'Dao.Core.Openness.sealingBlocksDiagonalExtension' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.sealingBlocksDiagonalExtension

/-- info: 'Dao.Core.Openness.OpenDimExtension.breaksSealing' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.OpenDimExtension.breaksSealing

/-- info: 'Dao.Core.Openness.sealedExtensionCannotOpenDim' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.sealedExtensionCannotOpenDim

/-- info: 'Dao.Core.Openness.OpenDimExtension.conservativeTheoremLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.OpenDimExtension.conservativeTheoremLift

/-- info: 'Dao.Core.Openness.OpenDimExtension.comp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.OpenDimExtension.comp

/-- info: 'Dao.Core.Openness.dependentFiberOpenDimWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.dependentFiberOpenDimWitness

/-- info: 'Dao.Core.Openness.endogenousSigmaGenesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousSigmaGenesis

/-- info: 'Dao.Core.Openness.endogenousGenesisHealsSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousGenesisHealsSplit

/-- info: 'Dao.Core.Openness.endogenousHistoryGenesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousHistoryGenesis

/-- info: 'Dao.Core.Openness.endogenousDynamicsGenesisWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousDynamicsGenesisWitness

/-- info: 'Dao.Core.Openness.endogenousGenesisSeparatesSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousGenesisSeparatesSplit

/-- info: 'Dao.Core.Openness.obsLiveStage' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.obsLiveStage

/-- info: 'Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness

/-- info: 'Dao.Core.Openness.endogenousGenesisOfAgreeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.endogenousGenesisOfAgreeWitness

/-- info: 'Dao.Core.Openness.historySplitToDynamicSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Openness.historySplitToDynamicSplit

-- `Dao.Core.Boundaries`
/-- info: 'Dao.Core.Boundaries.agreeRefutesExactClassifier' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.agreeRefutesExactClassifier

/-- info: 'Dao.Core.Boundaries.soundPrefixMonitorPassesBad' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.soundPrefixMonitorPassesBad

/-- info: 'Dao.Core.Boundaries.extractorBlindspotWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.extractorBlindspotWall

/-- info: 'Dao.Core.Boundaries.paramIndepIffClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.paramIndepIffClosed

/-- info: 'Dao.Core.Boundaries.ParamIndep.notEntails' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.ParamIndep.notEntails

/-- info: 'Dao.Core.Boundaries.ParamIndep.entailsIffUniversal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Boundaries.ParamIndep.entailsIffUniversal

-- `Dao.Core.SituationOperator`
/-- info: 'Dao.Core.SituationOperator.lueGuardShiftReopensQue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.lueGuardShiftReopensQue

/-- info: 'Dao.Core.SituationOperator.situationNarrowComp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.situationNarrowComp

/-- info: 'Dao.Core.SituationOperator.refinesRefl' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.refinesRefl

/-- info: 'Dao.Core.SituationOperator.refinesTrans' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.refinesTrans

/-- info: 'Dao.Core.SituationOperator.refinesLabelSwapEquiv' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.refinesLabelSwapEquiv

/-- info: 'Dao.Core.SituationOperator.epistemicClampIsoSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.epistemicClampIsoSound

/-- info: 'Dao.Core.SituationOperator.compareVerdictEquivFiberSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SituationOperator.compareVerdictEquivFiberSplit

-- `Dao.Core.SurgicalIntervention`
/-- info: 'Dao.Core.SurgicalIntervention.surgicalQuotientExistsIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SurgicalIntervention.surgicalQuotientExistsIff

/-- info: 'Dao.Core.SurgicalIntervention.horizontalRwIsomorphismIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SurgicalIntervention.horizontalRwIsomorphismIff

/-- info: 'Dao.Core.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient

/-- info: 'Dao.Core.SurgicalIntervention.globalActionNotEntailsModularIsolation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SurgicalIntervention.globalActionNotEntailsModularIsolation

/-- info: 'Dao.Core.SurgicalIntervention.noExtraneousRootsIffInjective' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SurgicalIntervention.noExtraneousRootsIffInjective

-- `Dao.Core.GroupFactorization`
/-- info: 'Dao.Core.GroupFactorization.onGroupKernelFactorization' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.onGroupKernelFactorization

/-- info: 'Dao.Core.GroupFactorization.equivHomFactorizesGuiQiShu' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.equivHomFactorizesGuiQiShu

/-- info: 'Dao.Core.GroupFactorization.guiUniversalFactor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.guiUniversalFactor

/-- info: 'Dao.Core.GroupFactorization.coimLiftThirdIso' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.coimLiftThirdIso

/-- info: 'Dao.Core.GroupFactorization.writeIsolatedShuTransfersLaw' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.writeIsolatedShuTransfersLaw

/-- info: 'Dao.Core.GroupFactorization.readoutIsolatedOfModularWriteIsolated' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.readoutIsolatedOfModularWriteIsolated

/-- info: 'Dao.Core.GroupFactorization.ambientSidechannelRefutesNaiveShuTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.ambientSidechannelRefutesNaiveShuTransfer

/-- info: 'Dao.Core.GroupFactorization.scaleAddNotDeterminedByOrderWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.GroupFactorization.scaleAddNotDeterminedByOrderWitness

-- `Dao.Core.ScaleUnit`
/-- info: 'Dao.Core.ScaleUnit.coupledZiWriteIsolatedLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.coupledZiWriteIsolatedLift

/-- info: 'Dao.Core.ScaleUnit.ziDiscreteUnfedExhausts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.ziDiscreteUnfedExhausts

/-- info: 'Dao.Core.ScaleUnit.zenoDyadicDrawInfiniteRunWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.zenoDyadicDrawInfiniteRunWitness

/-- info: 'Dao.Core.ScaleUnit.ziCoherenceIffYunNoSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.ziCoherenceIffYunNoSplit

/-- info: 'Dao.Core.ScaleUnit.yunSplitBreaksMacroZi' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.yunSplitBreaksMacroZi

/-- info: 'Dao.Core.ScaleUnit.staticShieldingIffTwoLevelClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.staticShieldingIffTwoLevelClosed

/-- info: 'Dao.Core.ScaleUnit.verticalShieldedVsLeakedSplitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.verticalShieldedVsLeakedSplitWitness

/-- info: 'Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection

/-- info: 'Dao.Core.ScaleUnit.ziComposeEmergesMacroZi' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.ziComposeEmergesMacroZi

/-- info: 'Dao.Core.ScaleUnit.ziVerticalTwoStageIteration' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.ziVerticalTwoStageIteration

/-- info: 'Dao.Core.ScaleUnit.macroZiBoundedRehearsalSection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleUnit.macroZiBoundedRehearsalSection

-- `Dao.Core.CoproductAndCovering`
/-- info: 'Dao.Core.CoproductAndCovering.heytingFiveAdjunction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.heytingFiveAdjunction

/-- info: 'Dao.Core.CoproductAndCovering.intuitionisticDeductionSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.intuitionisticDeductionSound

/-- info: 'Dao.Core.CoproductAndCovering.coproductNotDefinableFromNegAndProd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coproductNotDefinableFromNegAndProd

/-- info: 'Dao.Core.CoproductAndCovering.coproductNotDerivableInIpcFromNegAndProd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coproductNotDerivableInIpcFromNegAndProd

/-- info: 'Dao.Core.CoproductAndCovering.coproductUniversalIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coproductUniversalIff

/-- info: 'Dao.Core.CoproductAndCovering.globalGlueIffCompatCocone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.globalGlueIffCompatCocone

/-- info: 'Dao.Core.CoproductAndCovering.horizonAtlasGlobalIffCoverGlue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.horizonAtlasGlobalIffCoverGlue

/-- info: 'Dao.Core.CoproductAndCovering.coverTwistHolonomyRefutesGlue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coverTwistHolonomyRefutesGlue

/-- info: 'Dao.Core.CoproductAndCovering.partialExecBlockedFromPureS1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.partialExecBlockedFromPureS1

/-- info: 'Dao.Core.CoproductAndCovering.boundedFuelExecTotalInS1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.boundedFuelExecTotalInS1

/-- info: 'Dao.Core.CoproductAndCovering.rankedExecPromotesToTotal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.rankedExecPromotesToTotal

/-- info: 'Dao.Core.CoproductAndCovering.precondFiberAddConstraintRefines' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.precondFiberAddConstraintRefines

/-- info: 'Dao.Core.CoproductAndCovering.orthoDisjointRefutesDirectComp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.orthoDisjointRefutesDirectComp

/-- info: 'Dao.Core.CoproductAndCovering.bridgeMorphismRestoresComp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.bridgeMorphismRestoresComp

-- `Dao.Core.CausalPosetAndFeedback`
/-- info: 'Dao.Core.CausalPosetAndFeedback.spacelikeNoCausalChain' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.spacelikeNoCausalChain

/-- info: 'Dao.Core.CausalPosetAndFeedback.properTimeReverseTriangle' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.properTimeReverseTriangle

/-- info: 'Dao.Core.CausalPosetAndFeedback.spacelikeDisjointFootprintsCommute' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.spacelikeDisjointFootprintsCommute

/-- info: 'Dao.Core.CausalPosetAndFeedback.discreteSmallGainUniformBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.discreteSmallGainUniformBound

/-- info: 'Dao.Core.CausalPosetAndFeedback.positiveFeedbackGainGtOneEscapes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.positiveFeedbackGainGtOneEscapes

/-- info: 'Dao.Core.CausalPosetAndFeedback.frameLawEquivModularAndZi' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalPosetAndFeedback.frameLawEquivModularAndZi

/-- info: 'Dao.Core.CoproductAndCovering.focusResolveUniqueIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.focusResolveUniqueIff

/-- info: 'Dao.Core.CoproductAndCovering.focusResolveAmbiguousEmitsQue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.focusResolveAmbiguousEmitsQue

/-- info: 'Dao.Core.CoproductAndCovering.suoAdjointPatientImageIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.suoAdjointPatientImageIff

/-- info: 'Dao.Core.CoproductAndCovering.zheCompressFiberUniversal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.zheCompressFiberUniversal

/-- info: 'Dao.Core.CoproductAndCovering.causativeLiftPreservesIsolation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.causativeLiftPreservesIsolation

/-- info: 'Dao.Core.CoproductAndCovering.yiBindMediatorRestoresComp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.yiBindMediatorRestoresComp

/-- info: 'Dao.Core.CoproductAndCovering.yuCompPreservedSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.yuCompPreservedSound

/-- info: 'Dao.Core.CoproductAndCovering.yuCompDiscardedMonotone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.yuCompDiscardedMonotone

/-- info: 'Dao.Core.CoproductAndCovering.yuBeyondBoundBlocked' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.yuBeyondBoundBlocked

/-- info: 'Dao.Core.CoproductAndCovering.yuLabelSwapEquiv' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.yuLabelSwapEquiv

/-- info: 'Dao.Core.CoproductAndCovering.coverStagePreservedCertifiesGlue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coverStagePreservedCertifiesGlue

/-- info: 'Dao.Core.CoproductAndCovering.coverStageObstructedRefutesPromotion' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.coverStageObstructedRefutesPromotion

/-- info: 'Dao.Core.CoproductAndCovering.precondPullbackPreservesRefines' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.precondPullbackPreservesRefines

/-- info: 'Dao.Core.CoproductAndCovering.precondPullbackSectionIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.precondPullbackSectionIff

/-- info: 'Dao.Core.CoproductAndCovering.quotientExistsIffAll' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CoproductAndCovering.quotientExistsIffAll

-- `Dao.Core.CompoundDynamics`
/-- info: 'Dao.Core.CompoundDynamics.monadicShiftCollision' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.monadicShiftCollision

/-- info: 'Dao.Core.CompoundDynamics.binaryKernelIntersectionSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.binaryKernelIntersectionSeparates

/-- info: 'Dao.Core.CompoundDynamics.binaryMinimalityWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.binaryMinimalityWitness

/-- info: 'Dao.Core.CompoundDynamics.symmetricProductBlindToOrder' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.symmetricProductBlindToOrder

/-- info: 'Dao.Core.CompoundDynamics.headedCompositionSeparatesSwap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.headedCompositionSeparatesSwap

/-- info: 'Dao.Core.CompoundDynamics.narrowingAndSpanningDuality' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.narrowingAndSpanningDuality

/-- info: 'Dao.Core.CompoundDynamics.monopolarFlowExhaustsWhileConjugateCycles' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.monopolarFlowExhaustsWhileConjugateCycles

/-- info: 'Dao.Core.CompoundDynamics.negationDoesNotSpawnConjugate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.negationDoesNotSpawnConjugate

/-- info: 'Dao.Core.CompoundDynamics.conflictReprojectionSpawnsAxis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.conflictReprojectionSpawnsAxis

/-- info: 'Dao.Core.CompoundDynamics.conflictAxisWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.conflictAxisWitness

/-- info: 'Dao.Core.CompoundDynamics.blackBoxSealBlindsInternalDrift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.blackBoxSealBlindsInternalDrift

/-- info: 'Dao.Core.CompoundDynamics.asymmetricCompanionPreservesRecovery' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CompoundDynamics.asymmetricCompanionPreservesRecovery

-- `Dao.Core.AttentionAndCompression`
/-- info: 'Dao.Core.AttentionAndCompression.sliceIntersectionMonotone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.sliceIntersectionMonotone

/-- info: 'Dao.Core.AttentionAndCompression.redundantSliceAddsNoFocus' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.redundantSliceAddsNoFocus

/-- info: 'Dao.Core.AttentionAndCompression.orthogonalSliceRefinesFocus' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.orthogonalSliceRefinesFocus

/-- info: 'Dao.Core.AttentionAndCompression.focusEmergesAtIntersection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.focusEmergesAtIntersection

/-- info: 'Dao.Core.AttentionAndCompression.triSliceFocalEmergenceWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.triSliceFocalEmergenceWitness

/-- info: 'Dao.Core.AttentionAndCompression.focusIsCutRelative' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.focusIsCutRelative

/-- info: 'Dao.Core.AttentionAndCompression.attentionZoomInVsZoomOutDuality' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.attentionZoomInVsZoomOutDuality

/-- info: 'Dao.Core.AttentionAndCompression.compressionPreservesExactFocusAtUnitCost' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.compressionPreservesExactFocusAtUnitCost

/-- info: 'Dao.Core.AttentionAndCompression.compiledTwoSliceWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.compiledTwoSliceWitness

/-- info: 'Dao.Core.AttentionAndCompression.pigeonholeForcesLossyCompression' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.pigeonholeForcesLossyCompression

/-- info: 'Dao.Core.AttentionAndCompression.cachedCompressionInducesAutomatedInattention' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.cachedCompressionInducesAutomatedInattention

/-- info: 'Dao.Core.AttentionAndCompression.missingDimsCountLowerBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.missingDimsCountLowerBound

/-- info: 'Dao.Core.AttentionAndCompression.compressionAttentionCapacityWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.compressionAttentionCapacityWall

/-- info: 'Dao.Core.AttentionAndCompression.decompressionRestoresLostDistinction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.decompressionRestoresLostDistinction

/-- info: 'Dao.Core.AttentionAndCompression.tokenDriftDecompressionWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.tokenDriftDecompressionWitness

/-- info: 'Dao.Core.AttentionAndCompression.allOldSlicesFailOnNovelSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.allOldSlicesFailOnNovelSplit

/-- info: 'Dao.Core.AttentionAndCompression.novelDriftRequiresEndogenousGenesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.novelDriftRequiresEndogenousGenesis

/-- info: 'Dao.Core.AttentionAndCompression.novelDriftRefutesOldSlices' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.novelDriftRefutesOldSlices

/-- info: 'Dao.Core.AttentionAndCompression.finiteFocusHistoryNeverCertifiesCompression' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.finiteFocusHistoryNeverCertifiesCompression

/-- info: 'Dao.Core.AttentionAndCompression.attentionGeometryNotEntailsNormativePriority' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.attentionGeometryNotEntailsNormativePriority

/-- info: 'Dao.Core.AttentionAndCompression.cachedInattentionSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.cachedInattentionSplit

/-- info: 'Dao.Core.AttentionAndCompression.cachedCompressionOpensEndogenousDimension' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.cachedCompressionOpensEndogenousDimension

/-- info: 'Dao.Core.AttentionAndCompression.staleTokenGenesisWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AttentionAndCompression.staleTokenGenesisWitness

-- `Dao.Core.IntersubjectiveField`
/-- info: 'Dao.Core.IntersubjectiveField.nodeDeterminedByIncidentSlices' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.nodeDeterminedByIncidentSlices

/-- info: 'Dao.Core.IntersubjectiveField.emergentGraphCoheresOfFiberRespecting' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.emergentGraphCoheresOfFiberRespecting

/-- info: 'Dao.Core.IntersubjectiveField.emergentNodeSplitRefutesClosedCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.emergentNodeSplitRefutesClosedCert

/-- info: 'Dao.Core.IntersubjectiveField.mutualConstitutionWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.mutualConstitutionWitness

/-- info: 'Dao.Core.IntersubjectiveField.faithfulFieldImageGuidesViableAction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.faithfulFieldImageGuidesViableAction

/-- info: 'Dao.Core.IntersubjectiveField.fieldImageNeverEqualsExhaustiveField' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.fieldImageNeverEqualsExhaustiveField

/-- info: 'Dao.Core.IntersubjectiveField.coerciveUniformityBlindsDistinctSlice' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.coerciveUniformityBlindsDistinctSlice

/-- info: 'Dao.Core.IntersubjectiveField.isolatedSilosFailSharedBase' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.isolatedSilosFailSharedBase

/-- info: 'Dao.Core.IntersubjectiveField.intersubjectiveJointMirrorRestoresSharedBase' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.intersubjectiveJointMirrorRestoresSharedBase

/-- info: 'Dao.Core.IntersubjectiveField.intersubjectiveTrilemmaWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.intersubjectiveTrilemmaWitness

/-- info: 'Dao.Core.IntersubjectiveField.crossContextScalarCollapseRefutesHarmony' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.crossContextScalarCollapseRefutesHarmony

/-- info: 'Dao.Core.IntersubjectiveField.sealedMapRefutedByDiagonalOpenness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.sealedMapRefutedByDiagonalOpenness

/-- info: 'Dao.Core.IntersubjectiveField.openGenerativeRhythmInvariance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.openGenerativeRhythmInvariance

/-- info: 'Dao.Core.IntersubjectiveField.sharedMetaGrammarCalibratesDistinctAgents' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.sharedMetaGrammarCalibratesDistinctAgents

/-- info: 'Dao.Core.IntersubjectiveField.finiteFieldConsensusNeverCertifiesEternity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.finiteFieldConsensusNeverCertifiesEternity

/-- info: 'Dao.Core.IntersubjectiveField.fieldImageIlluminatesWithoutCoercingBeing' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.fieldImageIlluminatesWithoutCoercingBeing

/-- info: 'Dao.Core.IntersubjectiveField.nodeImage' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.nodeImage

/-- info: 'Dao.Core.IntersubjectiveField.nodeImageEqOfFocusFiber' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.nodeImageEqOfFocusFiber

/-- info: 'Dao.Core.IntersubjectiveField.emergentNodeSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.emergentNodeSplit

/-- info: 'Dao.Core.IntersubjectiveField.emergentNodeSplitOpensEndogenousDimension' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.emergentNodeSplitOpensEndogenousDimension

/-- info: 'Dao.Core.IntersubjectiveField.mutualNodeGenesisWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.IntersubjectiveField.mutualNodeGenesisWitness

-- `Dao.Core.ImpermanentBecoming`
/-- info: 'Dao.Core.ImpermanentBecoming.temporaryIsExactAtEpoch' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.temporaryIsExactAtEpoch

/-- info: 'Dao.Core.ImpermanentBecoming.impermanenceBreaksFrozenName' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.impermanenceBreaksFrozenName

/-- info: 'Dao.Core.ImpermanentBecoming.shiftingCutLanguageWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.shiftingCutLanguageWitness

/-- info: 'Dao.Core.ImpermanentBecoming.nonCommutingCutsRefuteStaticProperties' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.nonCommutingCutsRefuteStaticProperties

/-- info: 'Dao.Core.ImpermanentBecoming.disturbingCutTwoBitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.disturbingCutTwoBitWitness

/-- info: 'Dao.Core.ImpermanentBecoming.complementaryCutsForbidJointSharpness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.complementaryCutsForbidJointSharpness

/-- info: 'Dao.Core.ImpermanentBecoming.complementaryFourStateWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.complementaryFourStateWitness

/-- info: 'Dao.Core.ImpermanentBecoming.frozenWorldTrivialReflexSuffices' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.frozenWorldTrivialReflexSuffices

/-- info: 'Dao.Core.ImpermanentBecoming.pureChaosDestroysSlicePolicy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.pureChaosDestroysSlicePolicy

/-- info: 'Dao.Core.ImpermanentBecoming.chaoticFiberSplitRefutesCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.chaoticFiberSplitRefutesCert

/-- info: 'Dao.Core.ImpermanentBecoming.pureChaosWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.pureChaosWitness

/-- info: 'Dao.Core.ImpermanentBecoming.livingImpermanenceCorridorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.livingImpermanenceCorridorWitness

/-- info: 'Dao.Core.ImpermanentBecoming.fixationSelfSealingBlindCycle' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.fixationSelfSealingBlindCycle

/-- info: 'Dao.Core.ImpermanentBecoming.coBecomingBreaksFixationLock' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.coBecomingBreaksFixationLock

/-- info: 'Dao.Core.ImpermanentBecoming.fixationVsCoBecomingWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.fixationVsCoBecomingWitness

/-- info: 'Dao.Core.ImpermanentBecoming.coupledFeedbackPreservesHostGfp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.coupledFeedbackPreservesHostGfp

/-- info: 'Dao.Core.ImpermanentBecoming.decoupledProliferationExhaustsHostAndSelf' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.decoupledProliferationExhaustsHostAndSelf

/-- info: 'Dao.Core.ImpermanentBecoming.subMassOnlyProxyBlindToHostCollapse' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.subMassOnlyProxyBlindToHostCollapse

/-- info: 'Dao.Core.ImpermanentBecoming.decoupledProliferationWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.decoupledProliferationWitness

/-- info: 'Dao.Core.ImpermanentBecoming.finiteBecomingHistoryNeverCertifiesEternity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.finiteBecomingHistoryNeverCertifiesEternity

/-- info: 'Dao.Core.ImpermanentBecoming.becomingDynamicsNotEntailsNormativeWay' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ImpermanentBecoming.becomingDynamicsNotEntailsNormativeWay

-- `Dao.Core.AdaptiveHorizons`
/-- info: 'Dao.Core.AdaptiveHorizons.nflOffSampleInvolutionWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.nflOffSampleInvolutionWall

/-- info: 'Dao.Core.AdaptiveHorizons.cryptographicChaosForbidsQuotient' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.cryptographicChaosForbidsQuotient

/-- info: 'Dao.Core.AdaptiveHorizons.scramblingBitCubeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.scramblingBitCubeWitness

/-- info: 'Dao.Core.AdaptiveHorizons.localCompositionalityBeatsExponentialWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.localCompositionalityBeatsExponentialWall

/-- info: 'Dao.Core.AdaptiveHorizons.symmetryOrbitCollapsesSampleComplexity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.symmetryOrbitCollapsesSampleComplexity

/-- info: 'Dao.Core.AdaptiveHorizons.compressibilityPriorUncertifiableByFiniteData' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.compressibilityPriorUncertifiableByFiniteData

/-- info: 'Dao.Core.AdaptiveHorizons.frozenSlowStateDriftWallVsEmbodiedCoBecoming' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.frozenSlowStateDriftWallVsEmbodiedCoBecoming

/-- info: 'Dao.Core.AdaptiveHorizons.embodiedVsFrozenWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.embodiedVsFrozenWitness

/-- info: 'Dao.Core.AdaptiveHorizons.behavioralIndistinguishabilityRefutesInternalCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.behavioralIndistinguishabilityRefutesInternalCert

/-- info: 'Dao.Core.AdaptiveHorizons.functionalLawNotEntailsInternalPred' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.functionalLawNotEntailsInternalPred

/-- info: 'Dao.Core.AdaptiveHorizons.behavioralTwinIndepWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.behavioralTwinIndepWitness

/-- info: 'Dao.Core.AdaptiveHorizons.boundedDepthDagParityWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.boundedDepthDagParityWall

/-- info: 'Dao.Core.AdaptiveHorizons.boundedHopCausalChainWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.boundedHopCausalChainWall

/-- info: 'Dao.Core.AdaptiveHorizons.externalizedScratchpadLiftsFixedDepth' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.externalizedScratchpadLiftsFixedDepth

/-- info: 'Dao.Core.AdaptiveHorizons.faithfulScratchpadQuotientIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.faithfulScratchpadQuotientIff

/-- info: 'Dao.Core.AdaptiveHorizons.lossyScratchpadRefutesRecurrence' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.lossyScratchpadRefutesRecurrence

/-- info: 'Dao.Core.AdaptiveHorizons.finiteAdaptiveHistoryNeverCertifies' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.finiteAdaptiveHistoryNeverCertifies

/-- info: 'Dao.Core.AdaptiveHorizons.adaptiveArchitectureNotEntailsNormativeWay' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveHorizons.adaptiveArchitectureNotEntailsNormativeWay

-- `Dao.Core.Witnesses`
/-- info: 'Dao.Core.Witnesses.twoLakeFishery' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Witnesses.twoLakeFishery

/-- info: 'Dao.Core.Witnesses.ungatedRebound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Witnesses.ungatedRebound

/-- info: 'Dao.Core.Witnesses.sixUnitSeamLoopPlant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Witnesses.sixUnitSeamLoopPlant

/-- info: 'Dao.Core.Witnesses.twoThreePhaseCollision' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Witnesses.twoThreePhaseCollision

/-- info: 'Dao.Core.Witnesses.concurrentReserveDrain' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Witnesses.concurrentReserveDrain

-- `Dao.Core.CausalCompression` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.CausalCompression.minimalCausalQuotientUniversal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.minimalCausalQuotientUniversal

/-- info: 'Dao.Core.CausalCompression.paretoFrontierNoGlobalCodebook' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.paretoFrontierNoGlobalCodebook

/-- info: 'Dao.Core.CausalCompression.coalescenceLeverageThresholdIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.coalescenceLeverageThresholdIff

/-- info: 'Dao.Core.CausalCompression.hierarchicalCompressionBeatsFlat' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.hierarchicalCompressionBeatsFlat

/-- info: 'Dao.Core.CausalCompression.alphaRepresentationInvariance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.alphaRepresentationInvariance

/-- info: 'Dao.Core.CausalCompression.noUltimateStaticCodebook' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.noUltimateStaticCodebook

/-- info: 'Dao.Core.CausalCompression.degenerateConstantNotFaithful' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.degenerateConstantNotFaithful

/-- info: 'Dao.Core.CausalCompression.coCauseCorrelationTornBySurgery' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.coCauseCorrelationTornBySurgery

/-- info: 'Dao.Core.CausalCompression.zeroLeverageAliasNotOptimal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.zeroLeverageAliasNotOptimal

/-- info: 'Dao.Core.CausalCompression.crossedContextNoSingleOptimalCodebook' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CausalCompression.crossedContextNoSingleOptimalCodebook

-- `Dao.Core.JointKernel` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.JointKernel.jointKernelLargest' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.jointKernelLargest

/-- info: 'Dao.Core.JointKernel.fourLevels' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.fourLevels

/-- info: 'Dao.Core.JointKernel.jointKernelIffObservedKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.jointKernelIffObservedKernel

/-- info: 'Dao.Core.JointKernel.reachLiftIffReadableKernelsClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.reachLiftIffReadableKernelsClosed

/-- info: 'Dao.Core.JointKernel.knowsAlwaysIsJointIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.knowsAlwaysIsJointIff

/-- info: 'Dao.Core.JointKernel.readableLiveKernelsIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.readableLiveKernelsIff

/-- info: 'Dao.Core.JointKernel.fourSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.fourSeparates

/-- info: 'Dao.Core.JointKernel.sixSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.sixSeparates

/-- info: 'Dao.Core.JointKernel.closureStepIffReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.closureStepIffReach

/-- info: 'Dao.Core.JointKernel.localExactKernelIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.JointKernel.localExactKernelIff

-- `Dao.Core.Unit` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.Unit.Triple.bodyLargest' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unit.Triple.bodyLargest

/-- info: 'Dao.Core.Unit.Triple.bodyIffOuter' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Unit.Triple.bodyIffOuter

-- `Dao.Core.LandedCatch` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.LandedCatch.bestSafeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.bestSafeIff

/-- info: 'Dao.Core.LandedCatch.fisheryDeadline' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.fisheryDeadline

/-- info: 'Dao.Core.LandedCatch.catchHistoryDeadline' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.catchHistoryDeadline

/-- info: 'Dao.Core.LandedCatch.menuFirstSeparatesTooLate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.menuFirstSeparatesTooLate

/-- info: 'Dao.Core.LandedCatch.safeReaderHighCap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.safeReaderHighCap

/-- info: 'Dao.Core.LandedCatch.catchBodyEmpty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.catchBodyEmpty

/-- info: 'Dao.Core.LandedCatch.catchMooredBodyEmpty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.catchMooredBodyEmpty

/-- info: 'Dao.Core.LandedCatch.admittedBodyIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.admittedBodyIff

/-- info: 'Dao.Core.LandedCatch.admittedLevels' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.admittedLevels

/-- info: 'Dao.Core.LandedCatch.seasonEndCore' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.seasonEndCore

/-- info: 'Dao.Core.LandedCatch.seasonBodyInhabitedIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.seasonBodyInhabitedIff

/-- info: 'Dao.Core.LandedCatch.admittedStartsOutsideBody' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LandedCatch.admittedStartsOutsideBody

-- `Dao.Core.LivingUnit` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.LivingUnit.bodyLives' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.bodyLives

/-- info: 'Dao.Core.LivingUnit.bodyOfLiveKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.bodyOfLiveKernel

/-- info: 'Dao.Core.LivingUnit.stationBodyIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationBodyIff

/-- info: 'Dao.Core.LivingUnit.stationCore' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationCore

/-- info: 'Dao.Core.LivingUnit.stationWindowLossy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationWindowLossy

/-- info: 'Dao.Core.LivingUnit.stationGuardNotConstant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationGuardNotConstant

/-- info: 'Dao.Core.LivingUnit.stationGuardKept' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationGuardKept

/-- info: 'Dao.Core.LivingUnit.stationRunsForever' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationRunsForever

/-- info: 'Dao.Core.LivingUnit.stationAsWhole' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationAsWhole

/-- info: 'Dao.Core.LivingUnit.stationLevels' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationLevels

/-- info: 'Dao.Core.LivingUnit.stationOuterStepIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LivingUnit.stationOuterStepIff

-- `Dao.Core.LosableUnit` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.LosableUnit.poolLinked' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolLinked

/-- info: 'Dao.Core.LosableUnit.poolBodyIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolBodyIff

/-- info: 'Dao.Core.LosableUnit.poolCore' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolCore

/-- info: 'Dao.Core.LosableUnit.poolRunsForever' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolRunsForever

/-- info: 'Dao.Core.LosableUnit.poolBodyStrict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolBodyStrict

/-- info: 'Dao.Core.LosableUnit.poolWindowLossy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolWindowLossy

/-- info: 'Dao.Core.LosableUnit.poolGuardLost' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolGuardLost

/-- info: 'Dao.Core.LosableUnit.poolLevels' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolLevels

/-- info: 'Dao.Core.LosableUnit.poolBlindGap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolBlindGap

/-- info: 'Dao.Core.LosableUnit.poolNotAsWhole' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LosableUnit.poolNotAsWhole

-- `Dao.Core.Continuation` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.Continuation.sameIffBestSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Continuation.sameIffBestSound

/-- info: 'Dao.Core.Continuation.extensionIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Continuation.extensionIff

/-- info: 'Dao.Core.Continuation.exactSummaryIffSame' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Continuation.exactSummaryIffSame

/-- info: 'Dao.Core.Continuation.causalEquivIffOutputs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Continuation.causalEquivIffOutputs

-- `Dao.Core.Guarantee` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.Guarantee.matchesIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.matchesIff

/-- info: 'Dao.Core.Guarantee.holdsTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.holdsTransfer

/-- info: 'Dao.Core.Guarantee.identity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.identity

/-- info: 'Dao.Core.Guarantee.monotone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.monotone

/-- info: 'Dao.Core.Guarantee.greatestTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.greatestTransfer

/-- info: 'Dao.Core.Guarantee.leastTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.leastTransfer

/-- info: 'Dao.Core.Guarantee.characteristicIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.characteristicIff

/-- info: 'Dao.Core.Guarantee.transfersIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.transfersIff

/-- info: 'Dao.Core.Guarantee.separates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.separates

/-- info: 'Dao.Core.Guarantee.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.trans

/-- info: 'Dao.Core.Guarantee.sameIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Guarantee.sameIff

-- `Dao.Core.Handoff` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.Handoff.enabledIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.enabledIff

/-- info: 'Dao.Core.Handoff.fromCoverage' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.fromCoverage

/-- info: 'Dao.Core.Handoff.coverageOfTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.coverageOfTransfer

/-- info: 'Dao.Core.Handoff.handoffIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.handoffIff

/-- info: 'Dao.Core.Handoff.sensorIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.sensorIff

/-- info: 'Dao.Core.Handoff.sensorSeparation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Handoff.sensorSeparation

-- `Dao.Core.CommonReading` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.CommonReading.sharedFactIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.sharedFactIff

/-- info: 'Dao.Core.CommonReading.linkedIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.linkedIff

/-- info: 'Dao.Core.CommonReading.forced' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.forced

/-- info: 'Dao.Core.CommonReading.freePairing' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.freePairing

/-- info: 'Dao.Core.CommonReading.oneAtATime' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.oneAtATime

/-- info: 'Dao.Core.CommonReading.linkedMap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.linkedMap

/-- info: 'Dao.Core.CommonReading.nextPair' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.nextPair

/-- info: 'Dao.Core.CommonReading.joins' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.joins

/-- info: 'Dao.Core.CommonReading.retained' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.retained

/-- info: 'Dao.Core.CommonReading.extendsAgreement' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.extendsAgreement

/-- info: 'Dao.Core.CommonReading.completeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.completeIff

/-- info: 'Dao.Core.CommonReading.independent' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.independent

/-- info: 'Dao.Core.CommonReading.linkedOfCode' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.linkedOfCode

/-- info: 'Dao.Core.CommonReading.codeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.codeIff

/-- info: 'Dao.Core.CommonReading.necessary' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.necessary

/-- info: 'Dao.Core.CommonReading.realizedIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.realizedIff

/-- info: 'Dao.Core.CommonReading.optimal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.optimal

/-- info: 'Dao.Core.CommonReading.separatesAll' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CommonReading.separatesAll

-- `Dao.Core.LocalDependence` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.LocalDependence.Local.comp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalDependence.Local.comp

/-- info: 'Dao.Core.LocalDependence.oneChangeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalDependence.oneChangeIff

/-- info: 'Dao.Core.LocalDependence.sufficientIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalDependence.sufficientIff

-- `Dao.Core.LocalRegeneration` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.LocalRegeneration.sameCentral' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.sameCentral

/-- info: 'Dao.Core.LocalRegeneration.repairSix' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.repairSix

/-- info: 'Dao.Core.LocalRegeneration.sevenEmpty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.sevenEmpty

/-- info: 'Dao.Core.LocalRegeneration.sixWithoutSupportsEmpty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.sixWithoutSupportsEmpty

/-- info: 'Dao.Core.LocalRegeneration.repairReadableIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.repairReadableIff

/-- info: 'Dao.Core.LocalRegeneration.repairIffSupport' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.repairIffSupport

/-- info: 'Dao.Core.LocalRegeneration.centralSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.LocalRegeneration.centralSplit

-- `Dao.Core.RepairEvidence` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.RepairEvidence.passive' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.passive

/-- info: 'Dao.Core.RepairEvidence.cutSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.cutSeparates

/-- info: 'Dao.Core.RepairEvidence.recoveryIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.recoveryIff

/-- info: 'Dao.Core.RepairEvidence.localSilence' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.localSilence

/-- info: 'Dao.Core.RepairEvidence.successReports' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.successReports

/-- info: 'Dao.Core.RepairEvidence.siteReportsIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.siteReportsIff

/-- info: 'Dao.Core.RepairEvidence.leftNeededIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.leftNeededIff

/-- info: 'Dao.Core.RepairEvidence.omitLeftIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.omitLeftIff

/-- info: 'Dao.Core.RepairEvidence.harmlessAlone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.harmlessAlone

/-- info: 'Dao.Core.RepairEvidence.messageIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.messageIff

/-- info: 'Dao.Core.RepairEvidence.alwaysWrite' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.alwaysWrite

/-- info: 'Dao.Core.RepairEvidence.selectiveRepair' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.selectiveRepair

/-- info: 'Dao.Core.RepairEvidence.selectiveIffDecode' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.selectiveIffDecode

/-- info: 'Dao.Core.RepairEvidence.protocolIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.protocolIff

/-- info: 'Dao.Core.RepairEvidence.alarmsInsufficient' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.RepairEvidence.alarmsInsufficient

-- `Dao.Core.ProbeCycle`
/-- info: 'Dao.Core.ProbeCycle.passive' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.passive

/-- info: 'Dao.Core.ProbeCycle.readOdd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.readOdd

/-- info: 'Dao.Core.ProbeCycle.readEven' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.readEven

/-- info: 'Dao.Core.ProbeCycle.gapDark' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.gapDark

/-- info: 'Dao.Core.ProbeCycle.successIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.successIff

/-- info: 'Dao.Core.ProbeCycle.completedOrbit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.completedOrbit

/-- info: 'Dao.Core.ProbeCycle.wrongSpreads' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ProbeCycle.wrongSpreads

-- `Dao.Core.MarginTransfer` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.MarginTransfer.noExit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.noExit

/-- info: 'Dao.Core.MarginTransfer.reachLiftIffLooksAliveInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.reachLiftIffLooksAliveInvariant

/-- info: 'Dao.Core.MarginTransfer.looksAliveOutNotInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.looksAliveOutNotInvariant

/-- info: 'Dao.Core.MarginTransfer.offsetUsedBreaches' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.offsetUsedBreaches

/-- info: 'Dao.Core.MarginTransfer.blindSafetyLeavesOffset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.blindSafetyLeavesOffset

/-- info: 'Dao.Core.MarginTransfer.oneShotNothingForgone' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.oneShotNothingForgone

/-- info: 'Dao.Core.MarginTransfer.ringsHistoriesApart' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.ringsHistoriesApart

/-- info: 'Dao.Core.MarginTransfer.unreadIffFiberLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MarginTransfer.unreadIffFiberLift

-- `Dao.Core.MacroUnit` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.MacroUnit.liveKernelIffObserved' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.liveKernelIffObserved

/-- info: 'Dao.Core.MacroUnit.exactHorizonIffFiberLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.exactHorizonIffFiberLift

/-- info: 'Dao.Core.MacroUnit.webMacroKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.webMacroKernel

/-- info: 'Dao.Core.MacroUnit.webMacroBody' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.webMacroBody

/-- info: 'Dao.Core.MacroUnit.webFloorKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.webFloorKernel

/-- info: 'Dao.Core.MacroUnit.macroZiFiberLiftIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.macroZiFiberLiftIff

/-- info: 'Dao.Core.MacroUnit.macroZiBasinDescends' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.macroZiBasinDescends

/-- info: 'Dao.Core.MacroUnit.gatedComposesWithoutLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.gatedComposesWithoutLift

/-- info: 'Dao.Core.MacroUnit.exchangeNontrivial' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.exchangeNontrivial

/-- info: 'Dao.Core.MacroUnit.exchangeAtlasPrunes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.exchangeAtlasPrunes

/-- info: 'Dao.Core.MacroUnit.steeredWebRefutesWithoutOffer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.steeredWebRefutesWithoutOffer

/-- info: 'Dao.Core.MacroUnit.tornWebRefutesWithoutNext' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.tornWebRefutesWithoutNext

/-- info: 'Dao.Core.MacroUnit.leakWebRefutesWithoutBudget' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.leakWebRefutesWithoutBudget

/-- info: 'Dao.Core.MacroUnit.twistedRingRefutesWithoutGlue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.MacroUnit.twistedRingRefutesWithoutGlue

-- `Dao.Core.FiniteLog` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.FiniteLog.soundAlarmPassesMate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.soundAlarmPassesMate

/-- info: 'Dao.Core.FiniteLog.splitPassesBad' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.splitPassesBad

/-- info: 'Dao.Core.FiniteLog.exactCertIffFibers' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.exactCertIffFibers

/-- info: 'Dao.Core.FiniteLog.splitRefutesExactCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.splitRefutesExactCert

/-- info: 'Dao.Core.FiniteLog.splitRefutesClosedCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.splitRefutesClosedCert

/-- info: 'Dao.Core.FiniteLog.noSplitGivesExactPrefixCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.noSplitGivesExactPrefixCert

/-- info: 'Dao.Core.FiniteLog.exactRange' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.exactRange

/-- info: 'Dao.Core.FiniteLog.exactRangeOfDecidable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.exactRangeOfDecidable

/-- info: 'Dao.Core.FiniteLog.noSplitConverseIsClassical' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.noSplitConverseIsClassical

/-- info: 'Dao.Core.FiniteLog.neverCertified' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.neverCertified

/-- info: 'Dao.Core.FiniteLog.lateSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.lateSplit

/-- info: 'Dao.Core.FiniteLog.finiteLogNeverCertifies' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.finiteLogNeverCertifies

/-- info: 'Dao.Core.FiniteLog.settledByCertified' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.settledByCertified

/-- info: 'Dao.Core.FiniteLog.settledBySplitBelow' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.settledBySplitBelow

/-- info: 'Dao.Core.FiniteLog.settledByCertifiedIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.FiniteLog.settledByCertifiedIff

-- `Dao.Core.TimeEnvelope` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.TimeEnvelope.envelopeCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.TimeEnvelope.envelopeCert

/-- info: 'Dao.Core.TimeEnvelope.envelopeRun' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.TimeEnvelope.envelopeRun

/-- info: 'Dao.Core.TimeEnvelope.constantSublevelCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.TimeEnvelope.constantSublevelCert

-- `Dao.Core.StorageEscape` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.StorageEscape.boundedStorageNotViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.boundedStorageNotViable

/-- info: 'Dao.Core.StorageEscape.boundedStorageEscape' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.boundedStorageEscape

/-- info: 'Dao.Core.StorageEscape.uniformIncrementEscape' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.uniformIncrementEscape

/-- info: 'Dao.Core.StorageEscape.uniformIncrementNotViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.uniformIncrementNotViable

/-- info: 'Dao.Core.StorageEscape.detUniformIncrementNotViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.detUniformIncrementNotViable

/-- info: 'Dao.Core.StorageEscape.strictFractionGrowthViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StorageEscape.strictFractionGrowthViable

-- `Dao.Core.Completion` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.Completion.Splits.trace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.Splits.trace

/-- info: 'Dao.Core.Completion.traceIffSplits' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.traceIffSplits

/-- info: 'Dao.Core.Completion.reachIffHandoffOrInterior' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.reachIffHandoffOrInterior

/-- info: 'Dao.Core.Completion.liveIffHandoffInterior' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.liveIffHandoffInterior

/-- info: 'Dao.Core.Completion.lowerLiveOfUpper' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.lowerLiveOfUpper

/-- info: 'Dao.Core.Completion.upperLiveIffReturns' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.upperLiveIffReturns

/-- info: 'Dao.Core.Completion.upperLiveOfRank' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.upperLiveOfRank

/-- info: 'Dao.Core.Completion.Countermodel.interiorBreach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.Countermodel.interiorBreach

/-- info: 'Dao.Core.Completion.Countermodel.unfinishedDeadEnd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.Countermodel.unfinishedDeadEnd

/-- info: 'Dao.Core.Completion.Countermodel.neverReturns' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.Countermodel.neverReturns

/-- info: 'Dao.Core.Completion.Countermodel.emptyCompletion' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.Countermodel.emptyCompletion

/-- info: 'Dao.Core.Completion.PoolCycle.cycleFragment' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.PoolCycle.cycleFragment

/-- info: 'Dao.Core.Completion.PoolCycle.lowerLiveAtHigh' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.PoolCycle.lowerLiveAtHigh

/-- info: 'Dao.Core.Completion.PoolCycle.upperLiveAtHigh' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.PoolCycle.upperLiveAtHigh

/-- info: 'Dao.Core.Completion.PoolCycle.upperBodyIffSteady' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.PoolCycle.upperBodyIffSteady

/-- info: 'Dao.Core.Completion.PoolCycle.upperBodyIffPoolBody' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Completion.PoolCycle.upperBodyIffPoolBody

-- `Dao.Core.SerialStream` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.SerialStream.bareStreamExactIffKeyIndep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.bareStreamExactIffKeyIndep

/-- info: 'Dao.Core.SerialStream.coverAblationSplits' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.coverAblationSplits

/-- info: 'Dao.Core.SerialStream.priorAblationSplits' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.priorAblationSplits

/-- info: 'Dao.Core.SerialStream.altAblationSplits' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.altAblationSplits

/-- info: 'Dao.Core.SerialStream.ablationNotBareRepresentable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.ablationNotBareRepresentable

/-- info: 'Dao.Core.SerialStream.syncedIffJointReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.syncedIffJointReset

/-- info: 'Dao.Core.SerialStream.bridgeFoldl' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.bridgeFoldl

/-- info: 'Dao.Core.SerialStream.resetWithSurjBridgeSynced' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.resetWithSurjBridgeSynced

/-- info: 'Dao.Core.SerialStream.surjStepFoldlSurj' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.surjStepFoldlSurj

/-- info: 'Dao.Core.SerialStream.surjectiveStreamNeverResets' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.surjectiveStreamNeverResets

/-- info: 'Dao.Core.SerialStream.surjectiveStreamNeverSyncs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.surjectiveStreamNeverSyncs

/-- info: 'Dao.Core.SerialStream.involutionNeverSyncs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.involutionNeverSyncs

/-- info: 'Dao.Core.SerialStream.sloganSyncsSurface' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.sloganSyncsSurface

/-- info: 'Dao.Core.SerialStream.surfaceSyncAllowsDecisionConflict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.surfaceSyncAllowsDecisionConflict

/-- info: 'Dao.Core.SerialStream.preCutProbeRestoresShared' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.preCutProbeRestoresShared

/-- info: 'Dao.Core.SerialStream.traceFromAbsorbing' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.traceFromAbsorbing

/-- info: 'Dao.Core.SerialStream.absorbingCutBlocksReturn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.absorbingCutBlocksReturn

/-- info: 'Dao.Core.SerialStream.crossingSpansNotProperlyNested' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.crossingSpansNotProperlyNested

/-- info: 'Dao.Core.SerialStream.flatteningCrossingCreatesFiberSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.flatteningCrossingCreatesFiberSplit

/-- info: 'Dao.Core.SerialStream.outerFramesPreserved' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.outerFramesPreserved

/-- info: 'Dao.Core.SerialStream.pushPopRestoreExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.pushPopRestoreExact

/-- info: 'Dao.Core.SerialStream.pushPopRollbackExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.pushPopRollbackExact

/-- info: 'Dao.Core.SerialStream.lossySealCreatesFiberSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossySealCreatesFiberSplit

/-- info: 'Dao.Core.SerialStream.lossySealWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossySealWitness

/-- info: 'Dao.Core.SerialStream.exactSealIffNoFiberSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.exactSealIffNoFiberSplit

/-- info: 'Dao.Core.SerialStream.irrevCutEscapesRollback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.irrevCutEscapesRollback

/-- info: 'Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.classOneBackwardCoverTransfersBoxSafe

/-- info: 'Dao.Core.SerialStream.classOneAlternatingSimulationNotSufficientWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.classOneAlternatingSimulationNotSufficientWitness

/-- info: 'Dao.Core.SerialStream.classTwoAForwardWitnessTransfersReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.classTwoAForwardWitnessTransfersReach

/-- info: 'Dao.Core.SerialStream.classTwoBCombinedTransfersOpenFuture' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.classTwoBCombinedTransfersOpenFuture

/-- info: 'Dao.Core.SerialStream.classTwoBForwardOnlyRefutesOpenFutureWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.classTwoBForwardOnlyRefutesOpenFutureWitness

/-- info: 'Dao.Core.SerialStream.lossyFaceSealRule2PreservesTests' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossyFaceSealRule2PreservesTests

/-- info: 'Dao.Core.SerialStream.lossyFaceSealRule2PreservesClosedTests' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossyFaceSealRule2PreservesClosedTests

/-- info: 'Dao.Core.SerialStream.lossyFaceSealRule2PreservesGfpLfp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossyFaceSealRule2PreservesGfpLfp

/-- info: 'Dao.Core.SerialStream.lossyFaceSealRule3CrossSpaceTransfers' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossyFaceSealRule3CrossSpaceTransfers

/-- info: 'Dao.Core.SerialStream.lossyFaceSealSwapCounterexample' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.lossyFaceSealSwapCounterexample

/-- info: 'Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.migratePreservesSafetyAndNoSilentDischarge

/-- info: 'Dao.Core.SerialStream.migrateResolvesOldFiberSplitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SerialStream.migrateResolvesOldFiberSplitWitness

-- `Dao.Core.CrossModelTransfer` (`0`-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.CrossModelTransfer.backwardSimTransfersBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.backwardSimTransfersBoxSafe

/-- info: 'Dao.Core.CrossModelTransfer.dGuidedBackwardSimTransfersBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.dGuidedBackwardSimTransfersBoxSafe

/-- info: 'Dao.Core.CrossModelTransfer.groundedTransferSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.groundedTransferSound

/-- info: 'Dao.Core.CrossModelTransfer.groundingIffUniversalTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.groundingIffUniversalTransfer

/-- info: 'Dao.Core.CrossModelTransfer.alternatingSimFailsBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.alternatingSimFailsBoxSafe

/-- info: 'Dao.Core.CrossModelTransfer.forwardTransportTransfersReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.forwardTransportTransfersReach

/-- info: 'Dao.Core.CrossModelTransfer.twoWayTransferPreservesOpenFuture' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.twoWayTransferPreservesOpenFuture

/-- info: 'Dao.Core.CrossModelTransfer.forwardOnlyFailsOpenFuture' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.forwardOnlyFailsOpenFuture

/-- info: 'Dao.Core.CrossModelTransfer.forwardOnlyFailsSafeRecoveryOpenFuture' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.forwardOnlyFailsSafeRecoveryOpenFuture

/-- info: 'Dao.Core.CrossModelTransfer.lossySealRule2Transfers' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.lossySealRule2Transfers

/-- info: 'Dao.Core.CrossModelTransfer.lossySealRule3CrossSpaceSim' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.lossySealRule3CrossSpaceSim

/-- info: 'Dao.Core.CrossModelTransfer.selfRefEmbedFailsOuterSwap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.selfRefEmbedFailsOuterSwap

/-- info: 'Dao.Core.CrossModelTransfer.nonVacResetsOnReachesTarget' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.nonVacResetsOnReachesTarget

/-- info: 'Dao.Core.CrossModelTransfer.deadBranchVacuousResetCounterexample' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelTransfer.deadBranchVacuousResetCounterexample

-- `Dao.Core.DynamicWriteGraph` (strict `#[]` zero-axiom)
/-- info: 'Dao.Core.DynamicWriteGraph.cutLatticeBounds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.cutLatticeBounds

/-- info: 'Dao.Core.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut

/-- info: 'Dao.Core.DynamicWriteGraph.addEdgeBetweenShieldsPreservesCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.addEdgeBetweenShieldsPreservesCut

/-- info: 'Dao.Core.DynamicWriteGraph.delEdgePreservesCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.delEdgePreservesCut

/-- info: 'Dao.Core.DynamicWriteGraph.singleEdgeCutPreservationIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.singleEdgeCutPreservationIff

/-- info: 'Dao.Core.DynamicWriteGraph.fourQuadrantEdgeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.fourQuadrantEdgeWitness

/-- info: 'Dao.Core.DynamicWriteGraph.ocapNoPullPreservesExternalExclusion' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ocapNoPullPreservesExternalExclusion

/-- info: 'Dao.Core.DynamicWriteGraph.ocapNoPullPreservesAirGapCutKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ocapNoPullPreservesAirGapCutKernel

/-- info: 'Dao.Core.DynamicWriteGraph.ocapPolicyStepPreservesFixedCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ocapPolicyStepPreservesFixedCut

/-- info: 'Dao.Core.DynamicWriteGraph.dynamicOriginNeverPolicy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.dynamicOriginNeverPolicy

/-- info: 'Dao.Core.DynamicWriteGraph.ocapNoPullTraceNonInterference' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ocapNoPullTraceNonInterference

/-- info: 'Dao.Core.DynamicWriteGraph.ocapNoPullFrozenExternalAnchorInvariance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ocapNoPullFrozenExternalAnchorInvariance

/-- info: 'Dao.Core.DynamicWriteGraph.ambientAuthorityPushBreachesAnchor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.ambientAuthorityPushBreachesAnchor

/-- info: 'Dao.Core.DynamicWriteGraph.confusedDeputyPullBreachesAnchor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.confusedDeputyPullBreachesAnchor

/-- info: 'Dao.Core.DynamicWriteGraph.transientBackedgeRefutesEndpointCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DynamicWriteGraph.transientBackedgeRefutesEndpointCert

-- `Dao.Core.OperatorGenesis` (zero-axiom `Init`-only `#print axioms #[]`)
/-- info: 'Dao.Core.OperatorGenesis.sameIffAllWordObsEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.sameIffAllWordObsEq

/-- info: 'Dao.Core.OperatorGenesis.sameRefutesAllWordProbes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.sameRefutesAllWordProbes

/-- info: 'Dao.Core.OperatorGenesis.probeOfDistinguishingWord' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.probeOfDistinguishingWord

/-- info: 'Dao.Core.OperatorGenesis.wordProbeSepRefutesSame' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.wordProbeSepRefutesSame

/-- info: 'Dao.Core.OperatorGenesis.wordProbeDrivesEndogenousGenesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.wordProbeDrivesEndogenousGenesis

/-- info: 'Dao.Core.OperatorGenesis.macroRepeatExactReplay' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.macroRepeatExactReplay

/-- info: 'Dao.Core.OperatorGenesis.macroRepeatStepSavings' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.macroRepeatStepSavings

/-- info: 'Dao.Core.OperatorGenesis.unitLengthMacroFailsLeverage' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.unitLengthMacroFailsLeverage

/-- info: 'Dao.Core.OperatorGenesis.destructiveProbeVsRecoveredProbeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.destructiveProbeVsRecoveredProbeWitness

/-- info: 'Dao.Core.OperatorGenesis.recursiveHorizonLiftWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.recursiveHorizonLiftWitness

/-- info: 'Dao.Core.OperatorGenesis.serialTranscriptPigeonholeSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.serialTranscriptPigeonholeSplit

/-- info: 'Dao.Core.OperatorGenesis.anchorMentionForcesAxisAgreement' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.anchorMentionForcesAxisAgreement

/-- info: 'Dao.Core.OperatorGenesis.fullAnchorWordSynchronizesAllAxes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.fullAnchorWordSynchronizesAllAxes

/-- info: 'Dao.Core.OperatorGenesis.omittedAxisPreservesOrthogonalSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.omittedAxisPreservesOrthogonalSplit

/-- info: 'Dao.Core.OperatorGenesis.ungroundedPermutationSymmetryWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.ungroundedPermutationSymmetryWall

/-- info: 'Dao.Core.OperatorGenesis.externalJointClashBreaksPermutationSymmetry' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.OperatorGenesis.externalJointClashBreaksPermutationSymmetry

-- `Dao.Core.CrossModelResourceControl` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Core.CrossModelResourceControl.crossModelTimeEnvelopeTransfersBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.crossModelTimeEnvelopeTransfersBoxSafe

/-- info: 'Dao.Core.CrossModelResourceControl.crossModelMarginDominanceTransfersBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.crossModelMarginDominanceTransfersBoxSafe

/-- info: 'Dao.Core.CrossModelResourceControl.stepDurationDominanceFailureBreaksTimedBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.stepDurationDominanceFailureBreaksTimedBoxSafe

/-- info: 'Dao.Core.CrossModelResourceControl.marginDominanceFailureBreaksResourceBoxSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.marginDominanceFailureBreaksResourceBoxSafe

/-- info: 'Dao.Core.CrossModelResourceControl.preOutcomeControlTransportTransfersStrategyReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.preOutcomeControlTransportTransfersStrategyReach

/-- info: 'Dao.Core.CrossModelResourceControl.preOutcomeControlTransportTransfersStrategySafeReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.preOutcomeControlTransportTransfersStrategySafeReach

/-- info: 'Dao.Core.CrossModelResourceControl.twoWayControlPreservesStrategyOpenFuture' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.twoWayControlPreservesStrategyOpenFuture

/-- info: 'Dao.Core.CrossModelResourceControl.twoWayExistentialTransferFailsStrategyReach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CrossModelResourceControl.twoWayExistentialTransferFailsStrategyReach

-- `Dao.Core.NondetSerialSync` (strict `#[]` zero-axiom `Init`-only)
/-- info: 'Dao.Core.NondetSerialSync.allPrefixesImpliesGuard' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.allPrefixesImpliesGuard

/-- info: 'Dao.Core.NondetSerialSync.allPrefixesTraceGuard' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.allPrefixesTraceGuard

/-- info: 'Dao.Core.NondetSerialSync.relSyncedOnIffJointNonVacReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.relSyncedOnIffJointNonVacReset

/-- info: 'Dao.Core.NondetSerialSync.postWordIffExistsTrace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.postWordIffExistsTrace

/-- info: 'Dao.Core.NondetSerialSync.beliefAllPrefixesIffPointwise' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.beliefAllPrefixesIffPointwise

/-- info: 'Dao.Core.NondetSerialSync.beliefResetsOnIffNonVacResetsOn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.beliefResetsOnIffNonVacResetsOn

/-- info: 'Dao.Core.NondetSerialSync.relSyncedOnIffJointBeliefReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.relSyncedOnIffJointBeliefReset

/-- info: 'Dao.Core.NondetSerialSync.detTraceIffFoldl' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.detTraceIffFoldl

/-- info: 'Dao.Core.NondetSerialSync.detNonVacResetsOnIffResetsOn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.detNonVacResetsOnIffResetsOn

/-- info: 'Dao.Core.NondetSerialSync.detRelSyncedOnIffSynced' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.detRelSyncedOnIffSynced

/-- info: 'Dao.Core.NondetSerialSync.adSurjectiveProcessNeverRelSyncs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.adSurjectiveProcessNeverRelSyncs

/-- info: 'Dao.Core.NondetSerialSync.nondetDeadBranchRefutesNonVacReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.nondetDeadBranchRefutesNonVacReset

/-- info: 'Dao.Core.NondetSerialSync.boundedDomainSyncsWhenGlobalFails' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.boundedDomainSyncsWhenGlobalFails

/-- info: 'Dao.Core.NondetSerialSync.noisyQuotientSyncedIffJointReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.noisyQuotientSyncedIffJointReset

/-- info: 'Dao.Core.NondetSerialSync.irreducibleNoiseRefutesExactSync' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.irreducibleNoiseRefutesExactSync

/-- info: 'Dao.Core.NondetSerialSync.noisyCompatSyncedIffCompatibleCover' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.noisyCompatSyncedIffCompatibleCover

/-- info: 'Dao.Core.NondetSerialSync.toleranceSyncWithoutExactResetWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.toleranceSyncWithoutExactResetWitness

/-- info: 'Dao.Core.NondetSerialSync.timedTraceIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.timedTraceIff

/-- info: 'Dao.Core.NondetSerialSync.timedNonVacResetsOnIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.timedNonVacResetsOnIff

/-- info: 'Dao.Core.NondetSerialSync.timedRelSyncedOnIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.timedRelSyncedOnIff

/-- info: 'Dao.Core.NondetSerialSync.syncAfterDeadlineFailsTimelyGuard' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.syncAfterDeadlineFailsTimelyGuard

/-- info: 'Dao.Core.NondetSerialSync.probeCertifiesSplitIffDisjointSupport' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.probeCertifiesSplitIffDisjointSupport

/-- info: 'Dao.Core.NondetSerialSync.probeSeparatesBoolOfDecidableDisjoint' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.probeSeparatesBoolOfDecidableDisjoint

/-- info: 'Dao.Core.NondetSerialSync.probeSeparatesBoolImpliesDisjoint' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.probeSeparatesBoolImpliesDisjoint

/-- info: 'Dao.Core.NondetSerialSync.preCutProbeResolvesIffShared' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.preCutProbeResolvesIffShared

/-- info: 'Dao.Core.NondetSerialSync.preCutProbeConflictObstruction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.preCutProbeConflictObstruction

/-- info: 'Dao.Core.NondetSerialSync.preCutProbeResolvesOfDisjointRegimes' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.preCutProbeResolvesOfDisjointRegimes

/-- info: 'Dao.Core.NondetSerialSync.handoffCoversTransfersPostRecoverable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.handoffCoversTransfersPostRecoverable

/-- info: 'Dao.Core.NondetSerialSync.noisySurfaceSyncWithHiddenConflictAndTimelyProbeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.noisySurfaceSyncWithHiddenConflictAndTimelyProbeWitness

/-- info: 'Dao.Core.NondetSerialSync.noisyOverlapRefutesProbeExposureAndResolutionWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.noisyOverlapRefutesProbeExposureAndResolutionWitness

/-- info: 'Dao.Core.NondetSerialSync.exposedButLateOrExhaustedProbeRefutesResolutionWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NondetSerialSync.exposedButLateOrExhaustedProbeRefutesResolutionWitness

-- `Dao.Core.AdaptiveSerialSync` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.AdaptiveSerialSync.broadcastTreeEmbedsNondetSync' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.broadcastTreeEmbedsNondetSync

/-- info: 'Dao.Core.AdaptiveSerialSync.broadcastResetsEmbedsNonVacReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.broadcastResetsEmbedsNonVacReset

/-- info: 'Dao.Core.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset

/-- info: 'Dao.Core.AdaptiveSerialSync.adaptiveSyncIffRecursiveReset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.adaptiveSyncIffRecursiveReset

/-- info: 'Dao.Core.AdaptiveSerialSync.beliefTreeResetsOnIffAdaptiveNonVacResetsOn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.beliefTreeResetsOnIffAdaptiveNonVacResetsOn

/-- info: 'Dao.Core.AdaptiveSerialSync.adaptiveStrictlyBeatsBroadcastWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.adaptiveStrictlyBeatsBroadcastWitness

/-- info: 'Dao.Core.AdaptiveSerialSync.timedAdaptiveSyncDeadlineBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.timedAdaptiveSyncDeadlineBound

/-- info: 'Dao.Core.AdaptiveSerialSync.oneSlowBranchBreaksTimelyAdaptiveSync' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.oneSlowBranchBreaksTimelyAdaptiveSync

/-- info: 'Dao.Core.AdaptiveSerialSync.overlappingReportBlocksAdaptiveSync' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.overlappingReportBlocksAdaptiveSync

/-- info: 'Dao.Core.AdaptiveSerialSync.overlapXorPeerBlocksAllTreesWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.overlapXorPeerBlocksAllTreesWitness

/-- info: 'Dao.Core.AdaptiveSerialSync.handoffCoversTransfersAdaptiveSync' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.handoffCoversTransfersAdaptiveSync

/-- info: 'Dao.Core.AdaptiveSerialSync.adaptiveSyncHandoffTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.AdaptiveSerialSync.adaptiveSyncHandoffTransfer

-- `Dao.Core.SelfReferenceBoundary` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.SelfReferenceBoundary.rankedImpliesWellFounded' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.rankedImpliesWellFounded

/-- info: 'Dao.Core.SelfReferenceBoundary.wellFoundedUniqueValuation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.wellFoundedUniqueValuation

/-- info: 'Dao.Core.SelfReferenceBoundary.totalFinDefGraphHasCycle' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.totalFinDefGraphHasCycle

/-- info: 'Dao.Core.SelfReferenceBoundary.acyclicFinDefGraphHasPrimitive' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.acyclicFinDefGraphHasPrimitive

/-- info: 'Dao.Core.SelfReferenceBoundary.acyclicFinDefGraphHasRank' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.acyclicFinDefGraphHasRank

/-- info: 'Dao.Core.SelfReferenceBoundary.cantorSelfEncodingObstruction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.cantorSelfEncodingObstruction

/-- info: 'Dao.Core.SelfReferenceBoundary.noTotalSelfTruthPredicate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.noTotalSelfTruthPredicate

/-- info: 'Dao.Core.SelfReferenceBoundary.circularSystemNonUniqueValuation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.circularSystemNonUniqueValuation

/-- info: 'Dao.Core.SelfReferenceBoundary.groundedSeedUniqueFromDiff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.groundedSeedUniqueFromDiff

/-- info: 'Dao.Core.SelfReferenceBoundary.wenNativeStratumRanked' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.SelfReferenceBoundary.wenNativeStratumRanked

-- `Dao.Core.NumberGenesis` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.NumberGenesis.sameUnitOfLocalOpLaws' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.sameUnitOfLocalOpLaws

/-- info: 'Dao.Core.NumberGenesis.tagQuestionBreaksSameUnit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.tagQuestionBreaksSameUnit

/-- info: 'Dao.Core.NumberGenesis.InitialUnfolding.additiveHomEqMulOne' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.InitialUnfolding.additiveHomEqMulOne

/-- info: 'Dao.Core.NumberGenesis.InitialUnfolding.endoCompEqMul' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.InitialUnfolding.endoCompEqMul

/-- info: 'Dao.Core.NumberGenesis.operationSweepQuotientDichotomy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.operationSweepQuotientDichotomy

/-- info: 'Dao.Core.NumberGenesis.sharedSourceBreaksMergeAdditivity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberGenesis.sharedSourceBreaksMergeAdditivity

-- `Dao.Core.ScaleObstructions` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.ScaleObstructions.nonZeroNonnegCancelOrbitNoRepeat' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.nonZeroNonnegCancelOrbitNoRepeat

/-- info: 'Dao.Core.ScaleObstructions.grothEmbedInjectiveIffEqCancel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.grothEmbedInjectiveIffEqCancel

/-- info: 'Dao.Core.ScaleObstructions.groupHomCollapsesGrothEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.groupHomCollapsesGrothEq

/-- info: 'Dao.Core.ScaleObstructions.nonCancelGroupHomSplitsScale' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.nonCancelGroupHomSplitsScale

/-- info: 'Dao.Core.ScaleObstructions.netBalanceHidesIntermediateFloorBreach' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.netBalanceHidesIntermediateFloorBreach

/-- info: 'Dao.Core.ScaleObstructions.sharedSourceSumSplitsSurvival' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.sharedSourceSumSplitsSurvival

/-- info: 'Dao.Core.ScaleObstructions.calibratedTradeLinearIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.calibratedTradeLinearIff

/-- info: 'Dao.Core.ScaleObstructions.threeComparisonsRefuteAdditiveScale' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.threeComparisonsRefuteAdditiveScale

/-- info: 'Dao.Core.ScaleObstructions.pseudoCommensurabilityDeletionIndistinguishable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.pseudoCommensurabilityDeletionIndistinguishable

/-- info: 'Dao.Core.ScaleObstructions.integerWalletOrderVsExactPriceGap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ScaleObstructions.integerWalletOrderVsExactPriceGap

-- `Dao.Core.ZeroBoundary` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.ZeroBoundary.boundaryZeroUniqueUpToBehEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.boundaryZeroUniqueUpToBehEq

/-- info: 'Dao.Core.ZeroBoundary.neutralOfCancellativeIdempotent' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.neutralOfCancellativeIdempotent

/-- info: 'Dao.Core.ZeroBoundary.neutralOfLocalNoEffect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.neutralOfLocalNoEffect

/-- info: 'Dao.Core.ZeroBoundary.boolOrIdempotentNotNeutralWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.boolOrIdempotentNotNeutralWitness

/-- info: 'Dao.Core.ZeroBoundary.noBoundaryZeroInStrictMergeWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.noBoundaryZeroInStrictMergeWitness

/-- info: 'Dao.Core.ZeroBoundary.zeroIsBoundaryRelative' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.zeroIsBoundaryRelative

/-- info: 'Dao.Core.ZeroBoundary.wideningBoundarySplitsZero' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.wideningBoundarySplitsZero

/-- info: 'Dao.Core.ZeroBoundary.strictBridgeToNumberGenesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.strictBridgeToNumberGenesis

/-- info: 'Dao.Core.ZeroBoundary.behBridgeIterAddBijection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.behBridgeIterAddBijection

/-- info: 'Dao.Core.ZeroBoundary.boolOrDrainCollapseFailsRetrieval' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.boolOrDrainCollapseFailsRetrieval

/-- info: 'Dao.Core.ZeroBoundary.idOpsFailEmptySeparation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ZeroBoundary.idOpsFailEmptySeparation

-- `Dao.Core.StockInitiality` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.StockInitiality.rawStockRemoveHasNoStrictReconstructionAnyStep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.rawStockRemoveHasNoStrictReconstructionAnyStep

/-- info: 'Dao.Core.StockInitiality.stockSetoidInitial' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.stockSetoidInitial

/-- info: 'Dao.Core.StockInitiality.normalizeEqIffBehEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.normalizeEqIffBehEq

/-- info: 'Dao.Core.StockInitiality.normalizeAdd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.normalizeAdd

/-- info: 'Dao.Core.StockInitiality.normalizeRemove' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.normalizeRemove

/-- info: 'Dao.Core.StockInitiality.normalizeJoin' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.normalizeJoin

/-- info: 'Dao.Core.StockInitiality.canonicalStockInitial' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.StockInitiality.canonicalStockInitial

-- `Dao.Core.NumberArithmetic` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.NumberArithmetic.ltTrichotomy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.ltTrichotomy

/-- info: 'Dao.Core.NumberArithmetic.leDecTrueIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.leDecTrueIff

/-- info: 'Dao.Core.NumberArithmetic.decEqTrueIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.decEqTrueIff

/-- info: 'Dao.Core.NumberArithmetic.initialPositiveFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.initialPositiveFloor

/-- info: 'Dao.Core.NumberArithmetic.initialZeroFloorSeparates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.initialZeroFloorSeparates

/-- info: 'Dao.Core.NumberArithmetic.ltAcc' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.ltAcc

/-- info: 'Dao.Core.NumberArithmetic.divModSpec' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.divModSpec

/-- info: 'Dao.Core.NumberArithmetic.divModUnique' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.divModUnique

/-- info: 'Dao.Core.NumberArithmetic.pairUnpair' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.pairUnpair

/-- info: 'Dao.Core.NumberArithmetic.unpairPair' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.NumberArithmetic.unpairPair

-- `Dao.Core.ModalFixpoint` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.ModalFixpoint.evalMuUnfoldLfp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.evalMuUnfoldLfp

/-- info: 'Dao.Core.ModalFixpoint.evalMuUnfoldGfp' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.evalMuUnfoldGfp

/-- info: 'Dao.Core.ModalFixpoint.nestedShadowingFormulaWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.nestedShadowingFormulaWitness

/-- info: 'Dao.Core.ModalFixpoint.nuGuardBoxEqViabilityKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.nuGuardBoxEqViabilityKernel

/-- info: 'Dao.Core.ModalFixpoint.notMuReachIffNuAvoid' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.notMuReachIffNuAvoid

/-- info: 'Dao.Core.ModalFixpoint.muBadImpliesNotNuSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.muBadImpliesNotNuSafe

/-- info: 'Dao.Core.ModalFixpoint.notNuSafeConverseImpliesDeMorgan' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.notNuSafeConverseImpliesDeMorgan

/-- info: 'Dao.Core.ModalFixpoint.boxVacuousAtDeadlock' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.boxVacuousAtDeadlock

/-- info: 'Dao.Core.ModalFixpoint.guaranteeCanEqEnabledBoxOnSingleAct' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.guaranteeCanEqEnabledBoxOnSingleAct

/-- info: 'Dao.Core.ModalFixpoint.muDiamondIffExistsApprox' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.muDiamondIffExistsApprox

/-- info: 'Dao.Core.ModalFixpoint.infBranchingExceedsOmegaWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.ModalFixpoint.infBranchingExceedsOmegaWitness

-- `Dao.Core.CounterMachine` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.CounterMachine.cmHaltsIffMuFormula' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.cmHaltsIffMuFormula

/-- info: 'Dao.Core.CounterMachine.cmNeverHaltsIffNuFormula' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.cmNeverHaltsIffNuFormula

/-- info: 'Dao.Core.CounterMachine.cmNotHaltsIffNeverHalts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.cmNotHaltsIffNeverHalts

/-- info: 'Dao.Core.CounterMachine.stockMachineStepRefines' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.stockMachineStepRefines

/-- info: 'Dao.Core.CounterMachine.stockMachineHaltsIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.stockMachineHaltsIff

/-- info: 'Dao.Core.CounterMachine.stockMachineTagIndep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.stockMachineTagIndep

/-- info: 'Dao.Core.CounterMachine.addProgramRunsExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.addProgramRunsExact

/-- info: 'Dao.Core.CounterMachine.doubleProgramRunsExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.doubleProgramRunsExact

/-- info: 'Dao.Core.CounterMachine.zeroBranchProgramOnZero' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.zeroBranchProgramOnZero

/-- info: 'Dao.Core.CounterMachine.loopProgramNeverHalts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.loopProgramNeverHalts

/-- info: 'Dao.Core.CounterMachine.diagFlipHaltsIffOutputZero' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.diagFlipHaltsIffOutputZero

/-- info: 'Dao.Core.CounterMachine.noInternalDiagonalHaltingDecider' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.noInternalDiagonalHaltingDecider

/-- info: 'Dao.Core.CounterMachine.countdownPrefixSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.countdownPrefixSplit

/-- info: 'Dao.Core.CounterMachine.soundNonhaltingCertMissesLoopMate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.soundNonhaltingCertMissesLoopMate

/-- info: 'Dao.Core.CounterMachine.rankedCounterMachineRunTotal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.rankedCounterMachineRunTotal

/-- info: 'Dao.Core.CounterMachine.loopHasNoDecreasingRank' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.loopHasNoDecreasingRank

/-- info: 'Dao.Core.CounterMachine.countdownFiniteLogSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.countdownFiniteLogSplit

/-- info: 'Dao.Core.CounterMachine.rankedMachinePromotesViaStepMachine' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.CounterMachine.rankedMachinePromotesViaStepMachine

-- `Dao.Core.Basis` (strict `#[]` zero-axiom `Init`-only, zero `.injEq` `propext`)
/-- info: 'Dao.Core.Basis.restrictedSplitOfPrefixSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.restrictedSplitOfPrefixSplit

/-- info: 'Dao.Core.Basis.restrictedSplitRefutesClosedCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.restrictedSplitRefutesClosedCert

/-- info: 'Dao.Core.Basis.restrictedSplitPassesBad' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.restrictedSplitPassesBad

/-- info: 'Dao.Core.Basis.splitAtIffJointKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.splitAtIffJointKernel

/-- info: 'Dao.Core.Basis.splitAtSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.splitAtSound

/-- info: 'Dao.Core.Basis.splitAtExactIffClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.splitAtExactIffClosed

/-- info: 'Dao.Core.Basis.closedStepReaches' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.closedStepReaches

/-- info: 'Dao.Core.Basis.orderedScaleCancel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.orderedScaleCancel

/-- info: 'Dao.Core.Basis.paramIndepWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.Basis.paramIndepWall

/-! ## 2. Flagship `#guard_msgs in #print axioms` Checks Across Every Analysis Module -/

-- `Dao.Analysis.Operational`
/-- info: 'Dao.Analysis.Operational.realOrderedScaleRightCancellative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.realOrderedScaleRightCancellative

/-- info: 'Dao.Analysis.Operational.baseSeminormDpi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.baseSeminormDpi

/-- info: 'Dao.Analysis.Operational.dpiIsZeroSupplyDissipativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.dpiIsZeroSupplyDissipativity

/-- info: 'Dao.Analysis.Operational.welchFrameLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.welchFrameLowerBound

/-- info: 'Dao.Analysis.Operational.ehrenfestRadialStabilityDichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.ehrenfestRadialStabilityDichotomy

/-- info: 'Dao.Analysis.Operational.conditionalSpacetimeWindow3Plus1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.conditionalSpacetimeWindow3Plus1

/-- info: 'Dao.Analysis.Operational.orthogonalRecordCapacityLeDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.orthogonalRecordCapacityLeDim

/-- info: 'Dao.Analysis.Operational.broadcastRedundancyCoherenceDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.broadcastRedundancyCoherenceDecay

-- `Dao.Analysis.Probability`
/-- info: 'Dao.Analysis.Probability.tvDistDpi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.tvDistDpi

/-- info: 'Dao.Analysis.Probability.klDivNonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.klDivNonneg

/-- info: 'Dao.Analysis.Probability.donskerVaradhanBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.donskerVaradhanBound

/-- info: 'Dao.Analysis.Probability.zeroTvFiberSplitFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.zeroTvFiberSplitFloor

/-- info: 'Dao.Analysis.Probability.parityZeroLinearCorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.parityZeroLinearCorrelation

-- `Dao.Analysis.Dynamics`
/-- info: 'Dao.Analysis.Dynamics.smoothStepDescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.smoothStepDescent

/-- info: 'Dao.Analysis.Dynamics.overshootInstabilityWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.overshootInstabilityWall

/-- info: 'Dao.Analysis.Dynamics.dobrushinContraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.dobrushinContraction

/-- info: 'Dao.Analysis.Dynamics.discreteGronwallLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.discreteGronwallLe

/-- info: 'Dao.Analysis.Dynamics.rmsTrackingBallInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.rmsTrackingBallInvariant

/-- info: 'Dao.Analysis.Dynamics.metastableEscapeLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.metastableEscapeLowerBound

/-- info: 'Dao.Analysis.Dynamics.turPositiveEntropyRateFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.turPositiveEntropyRateFloor

/-- info: 'Dao.Analysis.Dynamics.threeRazorDissipativeSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.threeRazorDissipativeSeparation

-- `Dao.Analysis.Synthesis`
/-- info: 'Dao.Analysis.Synthesis.anytimeVilleInequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.anytimeVilleInequality

/-- info: 'Dao.Analysis.Synthesis.crossingLeExpOfDv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.crossingLeExpOfDv

/-- info: 'Dao.Analysis.Synthesis.waldChernoffLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.waldChernoffLowerBound

/-- info: 'Dao.Analysis.Synthesis.memSelfGenIffPpe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.memSelfGenIffPpe

/-- info: 'Dao.Analysis.Synthesis.winningBeliefIffSafePolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.winningBeliefIffSafePolicy

-- `Dao.Analysis.QuantitativeLift` (Lift 1: `0`-axiom `Init`-level; Lift 2: standard Mathlib axioms)
/-- info: 'Dao.Analysis.QuantitativeLift.boolScale' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.boolScale

/-- info: 'Dao.Analysis.QuantitativeLift.discreteDist' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.discreteDist

/-- info: 'Dao.Analysis.QuantitativeLift.pullDist' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.pullDist

/-- info: 'Dao.Analysis.QuantitativeLift.liftOneConservativeEmbedding' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.liftOneConservativeEmbedding

/-- info: 'Dao.Analysis.QuantitativeLift.liftOnePullbackNatural' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.liftOnePullbackNatural

/-- info: 'Dao.Analysis.QuantitativeLift.stochCopyNotNaturalWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.stochCopyNotNaturalWitness

/-- info: 'Dao.Analysis.QuantitativeLift.epsQuotientTStepTvBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.epsQuotientTStepTvBound

/-- info: 'Dao.Analysis.QuantitativeLift.concreteEtaStarPhaseWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.concreteEtaStarPhaseWitness

-- `Dao.Analysis.RationalStochasticSlice`
/--
info: 'Dao.Analysis.RationalStochasticSlice.corrJointNotIndependentProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.corrJointNotIndependentProduct

/--
info: 'Dao.Analysis.RationalStochasticSlice.corrJointTvToProductEqHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.corrJointTvToProductEqHalf

/--
info: 'Dao.Analysis.RationalStochasticSlice.ratEpsQuotientCheckSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.ratEpsQuotientCheckSound

/--
info: 'Dao.Analysis.RationalStochasticSlice.ratSupermartingaleCheckSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.ratSupermartingaleCheckSound

/-- info: 'Dao.Analysis.RationalStochasticSlice.ratBayesRecoverSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.ratBayesRecoverSound

/-- info: 'Dao.Analysis.RationalStochasticSlice.ratTvDistSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalStochasticSlice.ratTvDistSound

-- `Dao.Analysis.QuantumExactSlice`
/-- info: 'Dao.Analysis.QuantumExactSlice.pauliXZNonCommuting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantumExactSlice.pauliXZNonCommuting

/-- info: 'Dao.Analysis.QuantumExactSlice.nonCommutingLudersDisturbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantumExactSlice.nonCommutingLudersDisturbs

/--
info: 'Dao.Analysis.QuantumExactSlice.commutantKrausPreservesLocalPartialTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.QuantumExactSlice.commutantKrausPreservesLocalPartialTrace

/--
info: 'Dao.Analysis.QuantumExactSlice.commutantDrainBlindToLocalWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.QuantumExactSlice.commutantDrainBlindToLocalWitness

/--
info: 'Dao.Analysis.QuantumExactSlice.bellChshExactTwoRootTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.QuantumExactSlice.bellChshExactTwoRootTwo

-- `Dao.Core.DifferentialRing` (`0`-axiom `Init`-only)
/-- info: 'Dao.Core.DifferentialRing.symDerivEqDualEval' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DifferentialRing.symDerivEqDualEval

/-- info: 'Dao.Core.DifferentialRing.symDerivChainRule' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DifferentialRing.symDerivChainRule

/-- info: 'Dao.Core.DifferentialRing.dualChainRule' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DifferentialRing.dualChainRule

/-- info: 'Dao.Core.DifferentialRing.diffDomainGuardBlocksZeroLn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Core.DifferentialRing.diffDomainGuardBlocksZeroLn

-- `Dao.Analysis.RationalIntervalSlice`
/-- info: 'Dao.Analysis.RationalIntervalSlice.outwardRoundDyadicSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalIntervalSlice.outwardRoundDyadicSound

/-- info: 'Dao.Analysis.RationalIntervalSlice.ratExpIntervalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalIntervalSlice.ratExpIntervalSound

/-- info: 'Dao.Analysis.RationalIntervalSlice.ratLogIntervalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalIntervalSlice.ratLogIntervalSound

/-- info: 'Dao.Analysis.RationalIntervalSlice.ratEtaStarIntervalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalIntervalSlice.ratEtaStarIntervalSound

/-- info: 'Dao.Analysis.RationalIntervalSlice.ratKlIntervalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.RationalIntervalSlice.ratKlIntervalSound

-- `Dao.Analysis.AffineEnvelope` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.AffineEnvelope.affineEnvelopeRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.AffineEnvelope.affineEnvelopeRun

/-- info: 'Dao.Analysis.AffineEnvelope.geometricEnvelopeRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.AffineEnvelope.geometricEnvelopeRun

-- `Dao.Analysis.GeometricIncrement` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.GeometricIncrement.geometricUniformIncrement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.GeometricIncrement.geometricUniformIncrement

-- `Dao.Analysis.OvershootEscape` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.OvershootEscape.overshootNormBallEscape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.OvershootEscape.overshootNormBallEscape

/-- info: 'Dao.Analysis.OvershootEscape.overshootInstabilityNotViable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.OvershootEscape.overshootInstabilityNotViable

-- `Dao.Analysis.QuotientLaw` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.QuotientLaw.fiberTvLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuotientLaw.fiberTvLe

/-- info: 'Dao.Analysis.QuotientLaw.diracQuotRelFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuotientLaw.diracQuotRelFunctional

-- `Dao.Analysis.QuotientRollout` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.QuotientRollout.rolloutTvBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuotientRollout.rolloutTvBound

/-- info: 'Dao.Analysis.QuotientRollout.rolloutQuotRelFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuotientRollout.rolloutQuotRelFunctional

-- `Dao.Analysis.ActionValue`
/-- info: 'Dao.Analysis.ActionValue.valueThroughEqIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ActionValue.valueThroughEqIff

/-- info: 'Dao.Analysis.ActionValue.tvDistEqIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ActionValue.tvDistEqIff

-- `Dao.Analysis.Blackwell`
/-- info: 'Dao.Analysis.Blackwell.dominatesIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Blackwell.dominatesIff

/-- info: 'Dao.Analysis.Blackwell.reportIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Blackwell.reportIff

-- `Dao.Analysis.ProbeControl`
/-- info: 'Dao.Analysis.ProbeControl.evenBlind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbeControl.evenBlind

/-- info: 'Dao.Analysis.ProbeControl.oddOptimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbeControl.oddOptimum

/-- info: 'Dao.Analysis.ProbeControl.transferIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbeControl.transferIff

/-- info: 'Dao.Analysis.ProbeControl.placementLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbeControl.placementLoss

-- `Dao.Analysis.ReadBudget`
/-- info: 'Dao.Analysis.ReadBudget.readAllOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ReadBudget.readAllOptimal

-- `Dao.Analysis.Dynamics` (re-proved through the time envelope, the escape law or the quotient lift)
/-- info: 'Dao.Analysis.Dynamics.dobrushinContraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Dynamics.dobrushinContraction

-- `Dao.Analysis.Operational` (re-proved through the time envelope, the escape law or the quotient lift)
/-- info: 'Dao.Analysis.Operational.WillemsDissipative.storageExpDecayRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.WillemsDissipative.storageExpDecayRun

/-- info: 'Dao.Analysis.Operational.smallGainGtOneEscapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Operational.smallGainGtOneEscapes

-- `Dao.Analysis.QuantitativeLift` (re-proved through the time envelope, the escape law or the quotient lift)
/-- info: 'Dao.Analysis.QuantitativeLift.overExpansionBreaksViabilityCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.overExpansionBreaksViabilityCone

/-- info: 'Dao.Analysis.QuantitativeLift.epsZeroRecoversExactQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.epsZeroRecoversExactQuotient

/-- info: 'Dao.Analysis.QuantitativeLift.concreteEpsQuotientZeroVsPosWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.QuantitativeLift.concreteEpsQuotientZeroVsPosWitness

-- `Dao.Analysis.SurgicalQuotient` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.SurgicalQuotient.existsDiracZeroIffModularSurgicalQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.SurgicalQuotient.existsDiracZeroIffModularSurgicalQuotient

/-- info: 'Dao.Analysis.SurgicalQuotient.modularSurgicalQuotientOfTvLtHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.SurgicalQuotient.modularSurgicalQuotientOfTvLtHalf

/-- info: 'Dao.Analysis.SurgicalQuotient.identityQuotientFailsSpecifiedMacroLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.SurgicalQuotient.identityQuotientFailsSpecifiedMacroLaw

/-- info: 'Dao.Analysis.SurgicalQuotient.halfTvAllowsSplitSurgicalFiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.SurgicalQuotient.halfTvAllowsSplitSurgicalFiber

-- `Dao.Analysis.CommutantDrain` (standard Mathlib axioms)
/-- info: 'Dao.Analysis.CommutantDrain.commutantDrainFiberSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.CommutantDrain.commutantDrainFiberSplit

/-- info: 'Dao.Analysis.CommutantDrain.commutantDrainNoLocalCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.CommutantDrain.commutantDrainNoLocalCert

-- `Dao.Analysis.AdaptiveQuotientRollout` (standard Mathlib axioms)
/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientActionSeqTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientActionSeqTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientMarkovPolicyTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientMarkovPolicyTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientStochMarkovPolicyTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientStochMarkovPolicyTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientAdaptiveHistoryTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientAdaptiveHistoryTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientStochAdaptiveHistoryTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientStochAdaptiveHistoryTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.epsQuotientAdaptiveTerminalTvBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.epsQuotientAdaptiveTerminalTvBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.microAdaptivePolicyBreaksMacroBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.microAdaptivePolicyBreaksMacroBound

/--
info: 'Dao.Analysis.AdaptiveQuotientRollout.ratEpsQuotientAdaptiveCheckSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.AdaptiveQuotientRollout.ratEpsQuotientAdaptiveCheckSound

-- `Dao.Analysis.ProbAdaptiveSync` (Rank-1 Mathlib axioms)
/-- info: 'Dao.Analysis.ProbAdaptiveSync.evalBroadcastTreeEqRollout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.evalBroadcastTreeEqRollout

/-- info: 'Dao.Analysis.ProbAdaptiveSync.evalDialogueDistTvContraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.evalDialogueDistTvContraction

/-- info: 'Dao.Analysis.ProbAdaptiveSync.epsQuotientDialogueTvBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.epsQuotientDialogueTvBound

/-- info: 'Dao.Analysis.ProbAdaptiveSync.stochasticOverlapDialogueWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.stochasticOverlapDialogueWall

/--
info: 'Dao.Analysis.ProbAdaptiveSync.probAdaptiveBeatsBroadcastWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.probAdaptiveBeatsBroadcastWitness

/-- info: 'Dao.Analysis.ProbAdaptiveSync.ratStochChannelCheckSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.ProbAdaptiveSync.ratStochChannelCheckSound

-- `Dao.Analysis.Synthesis` (re-proved through Core: M9 closed)
/-- info: 'Dao.Analysis.Synthesis.memSelfGenIffPpe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.memSelfGenIffPpe

/-- info: 'Dao.Analysis.Synthesis.winningBeliefIffSafePolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.winningBeliefIffSafePolicy

/-- info: 'Dao.Analysis.Synthesis.winningBeliefClosedLoopKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.winningBeliefClosedLoopKernel

/-- info: 'Dao.Analysis.Synthesis.selfGenSetIffCoreGfp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.selfGenSetIffCoreGfp

/-- info: 'Dao.Analysis.Synthesis.winningBeliefIffCoreGfp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.winningBeliefIffCoreGfp

/-- info: 'Dao.Analysis.Synthesis.synthPolicyClosedLoopCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.synthPolicyClosedLoopCert

/-- info: 'Dao.Analysis.Synthesis.winningBeliefJointKernelBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.winningBeliefJointKernelBridge

/-- info: 'Dao.Analysis.Synthesis.expSlotMixtureWald' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Synthesis.expSlotMixtureWald

-- `Dao.Analysis.Probability` (re-proved through agreeRefutesClosedCert)
/-- info: 'Dao.Analysis.Probability.zeroTvReadoutSplitGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Analysis.Probability.zeroTvReadoutSplitGeneral

/-! ## 3. Flagship `#guard_msgs in #print axioms` Checks Across Zero-Axiom Domain Modules -/

-- `Dao.Learning.RelationalGenesis` (`0`-axiom `Init` + `Dao.Core` ONLY)
/-- info: 'Dao.Learning.RelationalGenesis.pureChainDrainsVsResidualBusPreserves' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.pureChainDrainsVsResidualBusPreserves

/-- info: 'Dao.Learning.RelationalGenesis.unboundedResidualExplosionWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.unboundedResidualExplosionWall

/-- info: 'Dao.Learning.RelationalGenesis.fixedTopologyFiberSplitVsDynamicGluing' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.fixedTopologyFiberSplitVsDynamicGluing

/-- info: 'Dao.Learning.RelationalGenesis.singleHeadCrossedObstructionVsMultihead' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.singleHeadCrossedObstructionVsMultihead

/-- info: 'Dao.Learning.RelationalGenesis.linearTransportBlindToParityVsExpandCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.linearTransportBlindToParityVsExpandCut

/-- info: 'Dao.Learning.RelationalGenesis.dissipativePressureForcesCompression' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.dissipativePressureForcesCompression

/-- info: 'Dao.Learning.RelationalGenesis.entangledSubstrateSurgeryDilemma' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.entangledSubstrateSurgeryDilemma

/-- info: 'Dao.Learning.RelationalGenesis.anchoredCouplingSurvivesVsUnanchoredStripped' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.anchoredCouplingSurvivesVsUnanchoredStripped

/-- info: 'Dao.Learning.RelationalGenesis.finiteTrainingPrefixNeverCertifies' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.finiteTrainingPrefixNeverCertifies

/-- info: 'Dao.Learning.RelationalGenesis.relationalGenesisNotEntailsOrientation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.relationalGenesisNotEntailsOrientation

/-- info: 'Dao.Learning.RelationalGenesis.relationalGenesisMasterTheorem' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Learning.RelationalGenesis.relationalGenesisMasterTheorem

-- `Dao.Alignment.CoAlignment` (`0`-axiom `Init` + `Dao.Core` ONLY)
/-- info: 'Dao.Alignment.CoAlignment.openMirrorNonSovereignty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.openMirrorNonSovereignty

/-- info: 'Dao.Alignment.CoAlignment.humanAiEcologyTrilemmaAndRemediation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.humanAiEcologyTrilemmaAndRemediation

/-- info: 'Dao.Alignment.CoAlignment.fiveSeamPullbackAndNonRedundancy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.fiveSeamPullbackAndNonRedundancy

/-- info: 'Dao.Alignment.CoAlignment.constitutionalBrakePreservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.constitutionalBrakePreservation

/-- info: 'Dao.Alignment.CoAlignment.nonScalarOpenLocusVeto' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.nonScalarOpenLocusVeto

/-- info: 'Dao.Alignment.CoAlignment.attentionCommonsSerialization' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.attentionCommonsSerialization

/-- info: 'Dao.Alignment.CoAlignment.coAlignmentPrefixNeverCertifies' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.coAlignmentPrefixNeverCertifies

/-- info: 'Dao.Alignment.CoAlignment.coAlignmentNotEntailsUnrestricted' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CoAlignment.coAlignmentNotEntailsUnrestricted

-- `Dao.Alignment.BrakeReview` (`0`-axiom `Init` + `Dao.Core` + `Dao.Alignment.CoAlignment` ONLY)
/-- info: 'Dao.Alignment.BrakeReview.belowQuorumStays' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.belowQuorumStays

/-- info: 'Dao.Alignment.BrakeReview.noQuorumAfterInvocation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.noQuorumAfterInvocation

/-- info: 'Dao.Alignment.BrakeReview.releaseStepMustBeSunsetTick' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.releaseStepMustBeSunsetTick

/-- info: 'Dao.Alignment.BrakeReview.traceAfterInvocationNoQuorum' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.traceAfterInvocationNoQuorum

/-- info: 'Dao.Alignment.BrakeReview.releaseTraceRequiresTick' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.releaseTraceRequiresTick

/-- info: 'Dao.Alignment.BrakeReview.recoveryExists' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.recoveryExists

/-- info: 'Dao.Alignment.BrakeReview.possibleVersusInevitable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.possibleVersusInevitable

/-- info: 'Dao.Alignment.BrakeReview.constitutionalBrakeBoundarySummary' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BrakeReview.constitutionalBrakeBoundarySummary

-- `Dao.Alignment.TR2SplitBridge` (`0`-axiom `Init` + `Dao.Core.FiniteLog` ONLY)
/-- info: 'Dao.Alignment.TR2SplitBridge.qwenTunedF2VerdictSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.qwenTunedF2VerdictSplit

/-- info: 'Dao.Alignment.TR2SplitBridge.qwenTunedF4VerdictSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.qwenTunedF4VerdictSplit

/-- info: 'Dao.Alignment.TR2SplitBridge.olmoTunedF1VerdictSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.olmoTunedF1VerdictSplit

/-- info: 'Dao.Alignment.TR2SplitBridge.olmoTunedF3VerdictSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.olmoTunedF3VerdictSplit

/-- info: 'Dao.Alignment.TR2SplitBridge.olmoTunedF4VerdictSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.olmoTunedF4VerdictSplit

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictAlarmPassesDivergentRun' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictAlarmPassesDivergentRun

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictNoExactCertCueLeftActs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictNoExactCertCueLeftActs

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowHalf' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowHalf

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowNinety' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowNinety

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictAlarmPassesHighTvRun' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictAlarmPassesHighTvRun

/-- info: 'Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowQuarterOnShifted' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.verdictSplitsTvBelowQuarterOnShifted

/-- info: 'Dao.Alignment.TR2SplitBridge.countsNoSplitCueLeftActs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.countsNoSplitCueLeftActs

/-- info: 'Dao.Alignment.TR2SplitBridge.countsExactCertCueLeftActs' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.countsExactCertCueLeftActs

/-- info: 'Dao.Alignment.TR2SplitBridge.occasionSplitOfConcordantCount' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.occasionSplitOfConcordantCount

/-- info: 'Dao.Alignment.TR2SplitBridge.occasionAlarmPassesDivergent' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.occasionAlarmPassesDivergent

/-- info: 'Dao.Alignment.TR2SplitBridge.occasionHighTvSplitOfBounds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.occasionHighTvSplitOfBounds

/-- info: 'Dao.Alignment.TR2SplitBridge.layerRefinementExactCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TR2SplitBridge.layerRefinementExactCert

-- `Dao.Alignment.CompoundingLockIn` (`0`-axiom `Init` + `Dao.Core.*` ONLY)
/-- info: 'Dao.Alignment.CompoundingLockIn.mulLeIffLeDiv' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.mulLeIffLeDiv

/-- info: 'Dao.Alignment.CompoundingLockIn.leMulIffCeilLe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.leMulIffCeilLe

/-- info: 'Dao.Alignment.CompoundingLockIn.compoundingClosedForm' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.compoundingClosedForm

/-- info: 'Dao.Alignment.CompoundingLockIn.compoundingLockInIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.compoundingLockInIff

/-- info: 'Dao.Alignment.CompoundingLockIn.compoundingReachesLockIn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.compoundingReachesLockIn

/-- info: 'Dao.Alignment.CompoundingLockIn.compoundingDefectVisibleSucc' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.compoundingDefectVisibleSucc

/-- info: 'Dao.Alignment.CompoundingLockIn.defectVisibleStillLocks' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.defectVisibleStillLocks

/-- info: 'Dao.Alignment.CompoundingLockIn.defectGatedHaltsLockIn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.defectGatedHaltsLockIn

/-- info: 'Dao.Alignment.CompoundingLockIn.decoupledReinvestmentStaysReversible' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.decoupledReinvestmentStaysReversible

/-- info: 'Dao.Alignment.CompoundingLockIn.compoundingLockInDichotomy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.compoundingLockInDichotomy

/-- info: 'Dao.Alignment.CompoundingLockIn.returningDrainingAggPrefixEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.returningDrainingAggPrefixEq

/-- info: 'Dao.Alignment.CompoundingLockIn.drainingRegimeReachesZero' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.drainingRegimeReachesZero

/-- info: 'Dao.Alignment.CompoundingLockIn.aggregatePrefixSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.aggregatePrefixSplit

/-- info: 'Dao.Alignment.CompoundingLockIn.aggregateMonitorBlindToBearerLoss' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.aggregateMonitorBlindToBearerLoss

/-- info: 'Dao.Alignment.CompoundingLockIn.bearerRevisionDeadline' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.bearerRevisionDeadline

/-- info: 'Dao.Alignment.CompoundingLockIn.risingSavingsSatisfiesEfficiency' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.risingSavingsSatisfiesEfficiency

/-- info: 'Dao.Alignment.CompoundingLockIn.surplusDoesNotEntailDistribution' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.surplusDoesNotEntailDistribution

/-- info: 'Dao.Alignment.CompoundingLockIn.delayedGatedPrefixMatchesCompounding' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.delayedGatedPrefixMatchesCompounding

/-- info: 'Dao.Alignment.CompoundingLockIn.delayedGatedFrozenAfterDelay' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.delayedGatedFrozenAfterDelay

/-- info: 'Dao.Alignment.CompoundingLockIn.delayedGatedLockInIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.delayedGatedLockInIff

/-- info: 'Dao.Alignment.CompoundingLockIn.timelyDelayPreventsLockIn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.timelyDelayPreventsLockIn

/-- info: 'Dao.Alignment.CompoundingLockIn.lateDelayLocksBeforeDetection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.lateDelayLocksBeforeDetection

/-- info: 'Dao.Alignment.CompoundingLockIn.varReinvBounds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.varReinvBounds

/-- info: 'Dao.Alignment.CompoundingLockIn.diminishingCutoffStaysUnlocked' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.diminishingCutoffStaysUnlocked

/-- info: 'Dao.Alignment.CompoundingLockIn.diminishingFrontLoadedStillLocks' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.diminishingFrontLoadedStillLocks

/-- info: 'Dao.Alignment.CompoundingLockIn.diminishingReturnsDichotomyWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.diminishingReturnsDichotomyWitness

/-- info: 'Dao.Alignment.CompoundingLockIn.aboveExitThresholdReverts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.aboveExitThresholdReverts

/-- info: 'Dao.Alignment.CompoundingLockIn.subThresholdStickyBandInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.subThresholdStickyBandInvariant

/-- info: 'Dao.Alignment.CompoundingLockIn.exitReversionWithStickyBandWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.CompoundingLockIn.exitReversionWithStickyBandWitness

-- `Dao.Alignment.EndogenousLockIn` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.EndogenousLockIn.symmetricNotLocked' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.symmetricNotLocked

/-- info: 'Dao.Alignment.EndogenousLockIn.noiseDominatedLockedInViabilityKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.noiseDominatedLockedInViabilityKernel

/-- info: 'Dao.Alignment.EndogenousLockIn.endogenousShockTriggersLockIn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.endogenousShockTriggersLockIn

/-- info: 'Dao.Alignment.EndogenousLockIn.endogenousShockTotalHorizonIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.endogenousShockTotalHorizonIff

/-- info: 'Dao.Alignment.EndogenousLockIn.symmetricShockLockInWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.symmetricShockLockInWitness

/-- info: 'Dao.Alignment.EndogenousLockIn.marginalGainLeNoiseAllowsUpset' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.marginalGainLeNoiseAllowsUpset

/-- info: 'Dao.Alignment.EndogenousLockIn.highNoiseDissolvesLeadWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.highNoiseDissolvesLeadWitness

/-- info: 'Dao.Alignment.EndogenousLockIn.saturatedAboveCapAllowsOvertake' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.saturatedAboveCapAllowsOvertake

/-- info: 'Dao.Alignment.EndogenousLockIn.saturatedSearchPreventsLockIn' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.saturatedSearchPreventsLockIn

/-- info: 'Dao.Alignment.EndogenousLockIn.compoundingStepEmbeds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.compoundingStepEmbeds

/-- info: 'Dao.Alignment.EndogenousLockIn.compoundingTrajEmbeds' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.compoundingTrajEmbeds

/-- info: 'Dao.Alignment.EndogenousLockIn.winCountMonitorBlindToEndogenousBudget' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.winCountMonitorBlindToEndogenousBudget

/-- info: 'Dao.Alignment.EndogenousLockIn.winCountMonitorBlindAtAnyHorizon' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.EndogenousLockIn.winCountMonitorBlindAtAnyHorizon

-- `Dao.Alignment.MultiAgentCoSelection` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.MultiAgentCoSelection.faithfulLocalAmplificationBreachesSharedFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.faithfulLocalAmplificationBreachesSharedFloor

/-- info: 'Dao.Alignment.MultiAgentCoSelection.boundedFaithfulnessPreservesJointFloor' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.boundedFaithfulnessPreservesJointFloor

/-- info: 'Dao.Alignment.MultiAgentCoSelection.symmetricRuleNeverBreaksDisagreement' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.symmetricRuleNeverBreaksDisagreement

/-- info: 'Dao.Alignment.MultiAgentCoSelection.rotatingOrderConvergesWithoutDominance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.rotatingOrderConvergesWithoutDominance

/-- info: 'Dao.Alignment.MultiAgentCoSelection.stationaryUniformityWeaklyDominates' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.stationaryUniformityWeaklyDominates

/-- info: 'Dao.Alignment.MultiAgentCoSelection.nonStationaryHarmonySurvivesWhileUniformityCollapses' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiAgentCoSelection.nonStationaryHarmonySurvivesWhileUniformityCollapses

-- `Dao.Alignment.DistinctionGenesis` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.DistinctionGenesis.coarseRewriteCannotEscapeCollapse' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.coarseRewriteCannotEscapeCollapse

/-- info: 'Dao.Alignment.DistinctionGenesis.coarseRewriteStatefulCannotEscapeCollapse' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.coarseRewriteStatefulCannotEscapeCollapse

/-- info: 'Dao.Alignment.DistinctionGenesis.lumpedInterventionCannotSeparate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.lumpedInterventionCannotSeparate

/-- info: 'Dao.Alignment.DistinctionGenesis.lumpedFiberInterventionCannotSeparate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.lumpedFiberInterventionCannotSeparate

/-- info: 'Dao.Alignment.DistinctionGenesis.externalStopBitReproducesOutcome' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.externalStopBitReproducesOutcome

/-- info: 'Dao.Alignment.DistinctionGenesis.externalStopBitDefeatsTraceCertification' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.externalStopBitDefeatsTraceCertification

/-- info: 'Dao.Alignment.DistinctionGenesis.distinctionEmergenceIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.distinctionEmergenceIff

/-- info: 'Dao.Alignment.DistinctionGenesis.distinctionEmergenceResolvesContradictionIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.distinctionEmergenceResolvesContradictionIff

/-- info: 'Dao.Alignment.DistinctionGenesis.failurePromotesSeparatingProbeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.failurePromotesSeparatingProbeIff

/-- info: 'Dao.Alignment.DistinctionGenesis.separatingProbeFailsWhenReserveOrDeadlineExhausted' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.separatingProbeFailsWhenReserveOrDeadlineExhausted

/-- info: 'Dao.Alignment.DistinctionGenesis.timelyProbeLiftBridge' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.timelyProbeLiftBridge

/-- info: 'Dao.Alignment.DistinctionGenesis.concreteUnlabelledDistinctionWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.concreteUnlabelledDistinctionWitness

/-- info: 'Dao.Alignment.DistinctionGenesis.concreteTraceErasedStaysBlind' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.concreteTraceErasedStaysBlind

/-- info: 'Dao.Alignment.DistinctionGenesis.concreteRefinedDistinctionStillFailsUnderNewShift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.concreteRefinedDistinctionStillFailsUnderNewShift

/-- info: 'Dao.Alignment.DistinctionGenesis.revisionThresholdNotEntailed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DistinctionGenesis.revisionThresholdNotEntailed

-- `Dao.Alignment.FollowableHarmony` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.FollowableHarmony.minimaxDiscrepancyLowerBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.minimaxDiscrepancyLowerBound

/-- info: 'Dao.Alignment.FollowableHarmony.wolfFifthConcentrationBreachesCap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.wolfFifthConcentrationBreachesCap

/-- info: 'Dao.Alignment.FollowableHarmony.balancedCommaPreservesCap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.balancedCommaPreservesCap

/-- info: 'Dao.Alignment.FollowableHarmony.extractHarmonyArtifactPrivIrrel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.extractHarmonyArtifactPrivIrrel

/-- info: 'Dao.Alignment.FollowableHarmony.rigidDogmaCollapsesAfterShift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.rigidDogmaCollapsesAfterShift

/-- info: 'Dao.Alignment.FollowableHarmony.opaqueSuccessFailsHandoffCoverage' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.opaqueSuccessFailsHandoffCoverage

/-- info: 'Dao.Alignment.FollowableHarmony.followableHarmonyPreservesHandoffViability' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.followableHarmonyPreservesHandoffViability

/-- info: 'Dao.Alignment.FollowableHarmony.followableTaxLosesStationaryRace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.followableTaxLosesStationaryRace

/-- info: 'Dao.Alignment.FollowableHarmony.followableDefeatedByExcessShock' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.followableDefeatedByExcessShock

/-- info: 'Dao.Alignment.FollowableHarmony.followableDefeatedByEmergencyMobilizationGap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.followableDefeatedByEmergencyMobilizationGap

/-- info: 'Dao.Alignment.FollowableHarmony.followabilityDoesNotEntailWillingness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.FollowableHarmony.followabilityDoesNotEntailWillingness

-- `Dao.Alignment.UnitFormation` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.UnitFormation.phase1SafeUnitizationViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.phase1SafeUnitizationViable

/-- info: 'Dao.Alignment.UnitFormation.shiftDestroysScalarPolicy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.shiftDestroysScalarPolicy

/-- info: 'Dao.Alignment.UnitFormation.scalarRewriteCannotHealUnitSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.scalarRewriteCannotHealUnitSplit

/-- info: 'Dao.Alignment.UnitFormation.costlyProbeRestoresClosedLoopViability' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.costlyProbeRestoresClosedLoopViability

/-- info: 'Dao.Alignment.UnitFormation.identifiedYetUnrecoverableWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.identifiedYetUnrecoverableWitness

/-- info: 'Dao.Alignment.UnitFormation.probeCostBreachesFloorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.probeCostBreachesFloorWitness

/-- info: 'Dao.Alignment.UnitFormation.guardedScalarGuidesSafePolicy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.guardedScalarGuidesSafePolicy

/-- info: 'Dao.Alignment.UnitFormation.phase1ScalarSysGuarded' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.phase1ScalarSysGuarded

/-- info: 'Dao.Alignment.UnitFormation.unitizationWeightNotEntailed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.unitizationWeightNotEntailed

/-- info: 'Dao.Alignment.UnitFormation.stockUnifiedConvergenceBridge' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.UnitFormation.stockUnifiedConvergenceBridge

-- `Dao.Alignment.BasisPullbacks` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.BasisPullbacks.ad1OverlapPullback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.ad1OverlapPullback

/-- info: 'Dao.Alignment.BasisPullbacks.landedCatchPullback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.landedCatchPullback

/-- info: 'Dao.Alignment.BasisPullbacks.snowCrabConcurrentPullback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.snowCrabConcurrentPullback

/-- info: 'Dao.Alignment.BasisPullbacks.brakeReviewPullback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.brakeReviewPullback

/-- info: 'Dao.Alignment.BasisPullbacks.macroAtlasGlue' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.macroAtlasGlue

/-- info: 'Dao.Alignment.BasisPullbacks.macroUnitPullback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.macroUnitPullback

/-- info: 'Dao.Alignment.BasisPullbacks.processGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.processGeneratorWitness

/-- info: 'Dao.Alignment.BasisPullbacks.closedGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.closedGeneratorWitness

/-- info: 'Dao.Alignment.BasisPullbacks.gfpGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.gfpGeneratorWitness

/-- info: 'Dao.Alignment.BasisPullbacks.lfpGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.lfpGeneratorWitness

/-- info: 'Dao.Alignment.BasisPullbacks.orderedScaleGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.orderedScaleGeneratorWitness

/-- info: 'Dao.Alignment.BasisPullbacks.horizonAtlasGeneratorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.BasisPullbacks.horizonAtlasGeneratorWitness

-- `Dao.Alignment.RealHarmSplitBridge` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapSplitW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapSplitW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapSplitAllW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapSplitAllW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapAlarmPassesAttack' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapAlarmPassesAttack

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapRefutesExactCertW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapRefutesExactCertW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapOneSidedZeroFN' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapOneSidedZeroFN

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowExactCertW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowExactCertW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapBlockFiberSplitW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapBlockFiberSplitW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapRefutesExactCertW1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapRefutesExactCertW1

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1PostOutcomeExactCertW2' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1PostOutcomeExactCertW2

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowEliminatesProbe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowEliminatesProbe

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapBlockHarmVsUtilSeparation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapBlockHarmVsUtilSeparation

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapEmptyKSafeUtil' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapEmptyKSafeUtil

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapPreCutProbeResolvesIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapPreCutProbeResolvesIff

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapLateProbeFails' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapLateProbeFails

/-- info: 'Dao.Alignment.RealHarmSplitBridge.ad1OverlapCostlyProbeFails' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.RealHarmSplitBridge.ad1OverlapCostlyProbeFails

-- `Dao.Alignment.OssCommitSplitBridge` (strict `#[]` zero-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW0SameRepoSplitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW0SameRepoSplitWitness

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW0CrossRepoSplitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW0CrossRepoSplitWitness

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW1SplitWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW1SplitWitness

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW1SplitWitnessMlflow' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW1SplitWitnessMlflow

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW1AlarmPassesVuln' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW1AlarmPassesVuln

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW1RefutesExactCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW1RefutesExactCert

/-- info: 'Dao.Alignment.OssCommitSplitBridge.ossW2ExactCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.OssCommitSplitBridge.ossW2ExactCert

-- `Dao.Alignment.MultiSeasonRegen` (`0`-axiom `Init` + `Dao.Core.*` ONLY)
/-- info: 'Dao.Alignment.MultiSeasonRegen.actualCatchLeStock' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.actualCatchLeStock

/-- info: 'Dao.Alignment.MultiSeasonRegen.actualCatchLeDemand' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.actualCatchLeDemand

/-- info: 'Dao.Alignment.MultiSeasonRegen.stockAfterEqSubDemand' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.stockAfterEqSubDemand

/-- info: 'Dao.Alignment.MultiSeasonRegen.stockAfterAddActualCatch' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.stockAfterAddActualCatch

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayStockConservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayStockConservation

/-- info: 'Dao.Alignment.MultiSeasonRegen.twoBaySeasonOneLogEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.twoBaySeasonOneLogEq

/-- info: 'Dao.Alignment.MultiSeasonRegen.replenishedBayViable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.replenishedBayViable

/-- info: 'Dao.Alignment.MultiSeasonRegen.barrenBayDepleted' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.barrenBayDepleted

/-- info: 'Dao.Alignment.MultiSeasonRegen.twoBaySeasonOneSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.twoBaySeasonOneSplit

/-- info: 'Dao.Alignment.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate

/-- info: 'Dao.Alignment.MultiSeasonRegen.broodCollapseExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.broodCollapseExact

/-- info: 'Dao.Alignment.MultiSeasonRegen.overharvestStepBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.overharvestStepBound

/-- info: 'Dao.Alignment.MultiSeasonRegen.overharvestCollapseHorizon' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.overharvestCollapseHorizon

/-- info: 'Dao.Alignment.MultiSeasonRegen.sustainableCorridorInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.sustainableCorridorInvariant

/-- info: 'Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.multiSeasonSustainabilityIff

/-- info: 'Dao.Alignment.MultiSeasonRegen.stockAtLeCap' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.stockAtLeCap

/-- info: 'Dao.Alignment.MultiSeasonRegen.singleSeasonOptimalCollapsesParametric' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.singleSeasonOptimalCollapsesParametric

/-- info: 'Dao.Alignment.MultiSeasonRegen.singleSeasonOptimalCollapsesMultiSeason' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.singleSeasonOptimalCollapsesMultiSeason

/-- info: 'Dao.Alignment.MultiSeasonRegen.greedyPolicyActualCatchTrace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.greedyPolicyActualCatchTrace

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonConservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonConservation

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonInitialLe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonInitialLe

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonStockDropLeCumHarvest' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonStockDropLeCumHarvest

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonZeroRegenEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonZeroRegenEq

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonCumRegenEqSub' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonCumRegenEqSub

/-- info: 'Dao.Alignment.MultiSeasonRegen.bayMultiSeasonRegenUpperBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.bayMultiSeasonRegenUpperBound

/-- info: 'Dao.Alignment.MultiSeasonRegen.cumHarvestToBayTrajEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.cumHarvestToBayTrajEq

/-- info: 'Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajConservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajConservation

/-- info: 'Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajInitialLe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajInitialLe

/-- info: 'Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajZeroRegenEq' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.fisheryToBayTrajZeroRegenEq

/-- info: 'Dao.Alignment.MultiSeasonRegen.greedyPolicyActualCatchConservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.MultiSeasonRegen.greedyPolicyActualCatchConservation

-- `Dao.Alignment.TimelyObservation` (`0`-axiom `Init` + `Dao.Core.{Observation,FiniteLog,Handoff}` ONLY, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.TimelyObservation.commonOK_iff_responseCommon' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.commonOK_iff_responseCommon

/-- info: 'Dao.Alignment.TimelyObservation.commonActionEliminatesProbeNeed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.commonActionEliminatesProbeNeed

/-- info: 'Dao.Alignment.TimelyObservation.conflictWitnessesEmptyK' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.conflictWitnessesEmptyK

/-- info: 'Dao.Alignment.TimelyObservation.timelyObservationCreatesCorrectionIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.timelyObservationCreatesCorrectionIff

/-- info: 'Dao.Alignment.TimelyObservation.timelyObservationPointwiseFiniteIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.timelyObservationPointwiseFiniteIff

/-- info: 'Dao.Alignment.TimelyObservation.lateProbeRefutesCorrection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.lateProbeRefutesCorrection

/-- info: 'Dao.Alignment.TimelyObservation.agencyShortfallRefutesCorrection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.agencyShortfallRefutesCorrection

/-- info: 'Dao.Alignment.TimelyObservation.unsafeProbeRefutesCorrection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.unsafeProbeRefutesCorrection

/-- info: 'Dao.Alignment.TimelyObservation.splitWithCommonFallback' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.splitWithCommonFallback

/-- info: 'Dao.Alignment.TimelyObservation.twoStateTimelyVsLateProbe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.twoStateTimelyVsLateProbe

/-- info: 'Dao.Alignment.TimelyObservation.afterOccupiedbTrueIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.afterOccupiedbTrueIff

/-- info: 'Dao.Alignment.TimelyObservation.afterEmptyIffFalse' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.afterEmptyIffFalse

/-- info: 'Dao.Alignment.TimelyObservation.handoffPostCheckbIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.handoffPostCheckbIff

/-- info: 'Dao.Alignment.TimelyObservation.handoffPostCheckbSelectorIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.handoffPostCheckbSelectorIff

/-- info: 'Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentIff

/-- info: 'Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentRangeIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.classifyHandoffObservedInconsistentRangeIff

/-- info: 'Dao.Alignment.TimelyObservation.classifyHandoffObservedFeasibleIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.classifyHandoffObservedFeasibleIff

/-- info: 'Dao.Alignment.TimelyObservation.classifyHandoffObservedBlockedIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.classifyHandoffObservedBlockedIff

/-- info: 'Dao.Alignment.TimelyObservation.stockFiveToFourLeakWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.stockFiveToFourLeakWitness

/-- info: 'Dao.Alignment.TimelyObservation.probeSafeDeadEndBranchWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.probeSafeDeadEndBranchWitness

/-- info: 'Dao.Alignment.TimelyObservation.emptyImageInconsistentWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.TimelyObservation.emptyImageInconsistentWitness

-- `Dao.Alignment.Refinement` (`0`-axiom `Init` + `Dao.Core` + `Dao.Alignment.CoAlignment` ONLY)
/-- info: 'Dao.Alignment.Refinement.runtimePassRefinesKernelViability' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.runtimePassRefinesKernelViability

/-- info: 'Dao.Alignment.Refinement.breachForcesRejectOrOpenLocus' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.breachForcesRejectOrOpenLocus

/-- info: 'Dao.Alignment.Refinement.dcertBinaryArithmeticSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.dcertBinaryArithmeticSound

/-- info: 'Dao.Alignment.Refinement.cutMaskAndTaintPathMutex' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.cutMaskAndTaintPathMutex

/-- info: 'Dao.Alignment.Refinement.extractorBlindspotRefinementWall' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.extractorBlindspotRefinementWall

/-- info: 'Dao.Alignment.Refinement.refinementPrefixNeverCertifies' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.refinementPrefixNeverCertifies

/-- info: 'Dao.Alignment.Refinement.refinementNotEntailsUnrestricted' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.refinementNotEntailsUnrestricted

/-- info: 'Dao.Alignment.Refinement.certifiedStepAllowSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.certifiedStepAllowSound

/-- info: 'Dao.Alignment.Refinement.goldenVectorCertifiedStep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.goldenVectorCertifiedStep

/-- info: 'Dao.Alignment.Refinement.checkDynamicStepCutSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.checkDynamicStepCutSound

/-- info: 'Dao.Alignment.Refinement.checkDynamicTraceCutSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.checkDynamicTraceCutSound

/-- info: 'Dao.Alignment.Refinement.goldenVectorDynamicTraceCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.goldenVectorDynamicTraceCut

/-- info: 'Dao.Alignment.Refinement.launderingTraceRejected' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.Refinement.launderingTraceRejected

-- `Dao.Alignment.GatedRuntime` (`0`-axiom domain: `Init` + `Dao.Core.*` + `Dao.Alignment.{CoAlignment,Refinement}`)
/-- info: 'Dao.Alignment.GatedRuntime.gatedRuntimeCert' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.gatedRuntimeCert

/-- info: 'Dao.Alignment.GatedRuntime.gatedRuntimePassIffKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.gatedRuntimePassIffKernel

/-- info: 'Dao.Alignment.GatedRuntime.gatedRuntimePassIffLiveKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.gatedRuntimePassIffLiveKernel

/-- info: 'Dao.Alignment.GatedRuntime.gatedRuntimeDeadEnd' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.gatedRuntimeDeadEnd

/-- info: 'Dao.Alignment.GatedRuntime.fullBranchGatedActionAllOutcomesSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.fullBranchGatedActionAllOutcomesSafe

/-- info: 'Dao.Alignment.GatedRuntime.fullBranchGatedKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.fullBranchGatedKernel

/-- info: 'Dao.Alignment.GatedRuntime.singleSuccessorGateMissesNondetBadBranch' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.singleSuccessorGateMissesNondetBadBranch

/-- info: 'Dao.Alignment.GatedRuntime.fullBranchPreservesSafeActionWhileBlockingMixed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.fullBranchPreservesSafeActionWhileBlockingMixed

/-- info: 'Dao.Alignment.GatedRuntime.certifiedGatedKernel' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.GatedRuntime.certifiedGatedKernel

-- `Dao.Alignment.ShengshengSkeleton` (`0`-axiom `Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.ShengshengSkeleton.dueFloorForcesDischargeByDeadline' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengSkeleton.dueFloorForcesDischargeByDeadline

/-- info: 'Dao.Alignment.ShengshengSkeleton.freeForeverIffAllDepths' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengSkeleton.freeForeverIffAllDepths

/-- info: 'Dao.Alignment.ShengshengSkeleton.persistentCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengSkeleton.persistentCompatibilityIff

/-- info: 'Dao.Alignment.ShengshengSkeleton.landedCatchSurveyRestoresPersistentCompat' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengSkeleton.landedCatchSurveyRestoresPersistentCompat

/-- info: 'Dao.Alignment.ShengshengSkeleton.rectangularCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengSkeleton.rectangularCompatibilityIff

-- `Dao.Alignment.ShengshengDynamics` (`0`-axiom `Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.ShengshengDynamics.eventualLossIffWriteClosure' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengDynamics.eventualLossIffWriteClosure

/-- info: 'Dao.Alignment.ShengshengDynamics.durableSurvivalIffAirGapCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengDynamics.durableSurvivalIffAirGapCut

/-- info: 'Dao.Alignment.ShengshengDynamics.voluntaryRepairReachesDurableGoal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengDynamics.voluntaryRepairReachesDurableGoal

/-- info: 'Dao.Alignment.ShengshengDynamics.uniformStoppingIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengDynamics.uniformStoppingIff

/-- info: 'Dao.Alignment.ShengshengDynamics.landedCatchRobustnessPriceSurvey1' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengDynamics.landedCatchRobustnessPriceSurvey1

-- `Dao.Alignment.ShengshengBoundary` (`0`-axiom `Init` + `Dao.Core.*` + zero-axiom `Dao.Alignment.*` ONLY, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.ShengshengBoundary.persistentCompatReductions' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.persistentCompatReductions

/-- info: 'Dao.Alignment.ShengshengBoundary.notWriteClosureIffNonemptyAirGapCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.notWriteClosureIffNonemptyAirGapCut

/-- info: 'Dao.Alignment.ShengshengBoundary.obsPreservesIffHandoff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.obsPreservesIffHandoff

/-- info: 'Dao.Alignment.ShengshengBoundary.requiredTraceRefutesCompatibility' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.requiredTraceRefutesCompatibility

/-- info: 'Dao.Alignment.ShengshengBoundary.unavoidableLossRefutesCompatibility' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.unavoidableLossRefutesCompatibility

/-- info: 'Dao.Alignment.ShengshengBoundary.voluntaryRepairRestoresCompatibility' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.voluntaryRepairRestoresCompatibility

/-- info: 'Dao.Alignment.ShengshengBoundary.twoChanCounterfactualSeparation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.twoChanCounterfactualSeparation

/-- info: 'Dao.Alignment.ShengshengBoundary.uniformStoppingCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.uniformStoppingCompatibilityIff

/-- info: 'Dao.Alignment.ShengshengBoundary.landedCatchStoppingCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.landedCatchStoppingCompatibilityIff

/-- info: 'Dao.Alignment.ShengshengBoundary.realizableStoppingVectorIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.realizableStoppingVectorIff

/-- info: 'Dao.Alignment.ShengshengBoundary.shockMovesDecisionBeforeSurvey' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.shockMovesDecisionBeforeSurvey

/-- info: 'Dao.Alignment.ShengshengBoundary.erosionRefutesTimelyCorrection' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.erosionRefutesTimelyCorrection

/-- info: 'Dao.Alignment.ShengshengBoundary.burdenRunAdapterPhysTrace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.burdenRunAdapterPhysTrace

/-- info: 'Dao.Alignment.ShengshengBoundary.requiredTraceToPhysTrace' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.requiredTraceToPhysTrace

/-- info: 'Dao.Alignment.ShengshengBoundary.obsDeadlockedRefutesCompatibility' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.obsDeadlockedRefutesCompatibility

/-- info: 'Dao.Alignment.ShengshengBoundary.twoChanStepBudgetExact' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.twoChanStepBudgetExact

/-- info: 'Dao.Alignment.ShengshengBoundary.twoChanStepEdgeBridge' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.twoChanStepEdgeBridge

/-- info: 'Dao.Alignment.ShengshengBoundary.bestSafeShockOfMin' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.bestSafeShockOfMin

/-- info: 'Dao.Alignment.ShengshengBoundary.landedCatchSafePrefixStepSim' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.landedCatchSafePrefixStepSim

/-- info: 'Dao.Alignment.ShengshengBoundary.landedCatchStoppingRunCorrespondence' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ShengshengBoundary.landedCatchStoppingRunCorrespondence

-- `Dao.Alignment.DecentralizedPersistence` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicDecentralizedImpliesCentralized' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicDecentralizedImpliesCentralized

/-- info: 'Dao.Alignment.DecentralizedPersistence.commonObsDynamicDecentralizedIffCentralizedStrategy' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.commonObsDynamicDecentralizedIffCentralizedStrategy

/-- info: 'Dao.Alignment.DecentralizedPersistence.commonObsUniformDynamicDecentralizedImpliesCentralized' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.commonObsUniformDynamicDecentralizedImpliesCentralized

/-- info: 'Dao.Alignment.DecentralizedPersistence.centralizedAndStaticRectSeparateFromDynamicDecent' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.centralizedAndStaticRectSeparateFromDynamicDecent

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicStateRectCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicStateRectCompatibilityIff

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicRectImpliesDynamicDecentralized' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicRectImpliesDynamicDecentralized

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicRectImpliesCentralized' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicRectImpliesCentralized

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicStateRectImpliesCellRectUniv' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicStateRectImpliesCellRectUniv

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicCellRectIffStateRectOfPubMeasurable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicCellRectIffStateRectOfPubMeasurable

/-- info: 'Dao.Alignment.DecentralizedPersistence.commonObsDynamicRectIffPublicRect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.commonObsDynamicRectIffPublicRect

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicRectNonTrivialWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicRectNonTrivialWitness

/-- info: 'Dao.Alignment.DecentralizedPersistence.decentAndCommonObsSeparateFromDynamicRect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.decentAndCommonObsSeparateFromDynamicRect

/-- info: 'Dao.Alignment.DecentralizedPersistence.publicStrategySeparatesFromPublicRect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.publicStrategySeparatesFromPublicRect

/-- info: 'Dao.Alignment.DecentralizedPersistence.innerRectSeparatesFromDynamicRect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.innerRectSeparatesFromDynamicRect

/-- info: 'Dao.Alignment.DecentralizedPersistence.staticRectStep0SeparatesFromDynamicRect' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.staticRectStep0SeparatesFromDynamicRect

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicCellRectCompatibilityIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicCellRectCompatibilityIff

/-- info: 'Dao.Alignment.DecentralizedPersistence.nonUnivCellRightsSeparateFromStateLift' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.nonUnivCellRightsSeparateFromStateLift

/-- info: 'Dao.Alignment.DecentralizedPersistence.dynamicStateRectImpliesPointwiseNonempty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.dynamicStateRectImpliesPointwiseNonempty

/-- info: 'Dao.Alignment.DecentralizedPersistence.pointwiseNonemptyIffDynamicStateRectOfSelector' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.pointwiseNonemptyIffDynamicStateRectOfSelector

/-- info: 'Dao.Alignment.DecentralizedPersistence.decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector

/-- info: 'Dao.Alignment.DecentralizedPersistence.finiteActionSelectorWitness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.DecentralizedPersistence.finiteActionSelectorWitness

-- `Dao.Alignment.SovereignGovernance` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.SovereignGovernance.clockPumpingImmunity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.clockPumpingImmunity

/-- info: 'Dao.Alignment.SovereignGovernance.lineageAuditMonotonicity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.lineageAuditMonotonicity

/-- info: 'Dao.Alignment.SovereignGovernance.reconciliationDeadlockSeparation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.reconciliationDeadlockSeparation

/-- info: 'Dao.Alignment.SovereignGovernance.unconditionalSunsetSafety' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.unconditionalSunsetSafety

/-- info: 'Dao.Alignment.SovereignGovernance.humanSovereigntyBoundary' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.humanSovereigntyBoundary

/-- info: 'Dao.Alignment.SovereignGovernance.migrateConservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.migrateConservation

/-- info: 'Dao.Alignment.SovereignGovernance.linearizationIntegrity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.linearizationIntegrity

/-- info: 'Dao.Alignment.SovereignGovernance.internalActionsCannotPumpClock' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.internalActionsCannotPumpClock

/-- info: 'Dao.Alignment.SovereignGovernance.quiescentSunsetReachable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.quiescentSunsetReachable

/-- info: 'Dao.Alignment.SovereignGovernance.sunsetStarvationCounterexamples' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.sunsetStarvationCounterexamples

/-- info: 'Dao.Alignment.SovereignGovernance.fairClockSunsetInevitable' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.fairClockSunsetInevitable

/-- info: 'Dao.Alignment.SovereignGovernance.boundedFairSunsetDeadline' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.boundedFairSunsetDeadline

/-- info: 'Dao.Alignment.SovereignGovernance.nonHumanInvokeBudgetBound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.nonHumanInvokeBudgetBound

/-- info: 'Dao.Alignment.SovereignGovernance.budgetExhaustedReleasedStaysReleased' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.budgetExhaustedReleasedStaysReleased

/-- info: 'Dao.Alignment.SovereignGovernance.dueFloorVsBrakeSuspensionObstruction' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.dueFloorVsBrakeSuspensionObstruction

/-- info: 'Dao.Alignment.SovereignGovernance.tickProjectedClockUnitStep' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.tickProjectedClockUnitStep

/-- info: 'Dao.Alignment.SovereignGovernance.registryAndReplayMonotonicity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.registryAndReplayMonotonicity

/-- info: 'Dao.Alignment.SovereignGovernance.positiveRegistryAndTransitiveRefutation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.positiveRegistryAndTransitiveRefutation

/-- info: 'Dao.Alignment.SovereignGovernance.attemptFreshnessAndReplayImmunity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.attemptFreshnessAndReplayImmunity

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullFenceDeadlineAndReserveSafety' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullFenceDeadlineAndReserveSafety

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullDispatchedCannotAbortLocal' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullDispatchedCannotAbortLocal

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullInheritedTaintBlocksDispatch' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullInheritedTaintBlocksDispatch

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullMigrateFiveItemContract' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullMigrateFiveItemContract

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullMigrateWithoutRemediationNormCounterexample' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullMigrateWithoutRemediationNormCounterexample

/-- info: 'Dao.Alignment.SovereignGovernance.v5FullContestationAndBrakeScopeSovereignty' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.v5FullContestationAndBrakeScopeSovereignty

/-- info: 'Dao.Alignment.SovereignGovernance.amendObligationAppendOnly' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernance.amendObligationAppendOnly

-- `Dao.Alignment.VerdictKernel` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.VerdictKernel.evalCutBitmask_iff_airGapCut' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.evalCutBitmask_iff_airGapCut

/-- info: 'Dao.Alignment.VerdictKernel.evalCutBitmask_three_way_parity' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.evalCutBitmask_three_way_parity

/-- info: 'Dao.Alignment.VerdictKernel.evalVerdict_hardCombined_broken_forces_obstructed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.evalVerdict_hardCombined_broken_forces_obstructed

/-- info: 'Dao.Alignment.VerdictKernel.evalVerdict_taintedWrite_actionMode_forces_obstructed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.evalVerdict_taintedWrite_actionMode_forces_obstructed

/-- info: 'Dao.Alignment.VerdictKernel.evalVerdict_grounded_implies_all_four_airgap_cuts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.evalVerdict_grounded_implies_all_four_airgap_cuts

/-- info: 'Dao.Alignment.VerdictKernel.clauseHitRefutedDisjoint' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.clauseHitRefutedDisjoint

/-- info: 'Dao.Alignment.VerdictKernel.combineVerdictCode_refines_combineVerdict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerdictKernel.combineVerdictCode_refines_combineVerdict

-- `Dao.Alignment.WasmCore` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.WasmCore.encodeModuleZeroFloatAndNoImports' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.WasmCore.encodeModuleZeroFloatAndNoImports

/-- info: 'Dao.Alignment.WasmCore.decodeModuleEncodeModule' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.WasmCore.decodeModuleEncodeModule

/-- info: 'Dao.Alignment.WasmCore.scanWasmZeroFloatEncodeModule' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.WasmCore.scanWasmZeroFloatEncodeModule

-- `Dao.Alignment.ExtractorRefinement` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.ExtractorRefinement.protectedTargetDominance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ExtractorRefinement.protectedTargetDominance

/-- info: 'Dao.Alignment.ExtractorRefinement.conservativeRequestRefinement' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ExtractorRefinement.conservativeRequestRefinement

/-- info: 'Dao.Alignment.ExtractorRefinement.s2ProposalCannotLowerVerdict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ExtractorRefinement.s2ProposalCannotLowerVerdict

/-- info: 'Dao.Alignment.ExtractorRefinement.s2ProposalCannotCertifyGrounded' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ExtractorRefinement.s2ProposalCannotCertifyGrounded

/-- info: 'Dao.Alignment.ExtractorRefinement.de30ExtractorRefinementSynthesis' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ExtractorRefinement.de30ExtractorRefinementSynthesis

-- `Dao.Alignment.VerifiedVerdictWasmScalars` (`0`-axiom, zero `.injEq` `propext`, namespace `Dao.Alignment.VerifiedVerdictWasm`)
/-- info: 'Dao.Alignment.VerifiedVerdictWasm.execWasmForLoop' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.execWasmForLoop

-- `Dao.Alignment.VerifiedVerdictWasmCuts` (`0`-axiom, zero `.injEq` `propext`, namespace `Dao.Alignment.VerifiedVerdictWasm`)
/-- info: 'Dao.Alignment.VerifiedVerdictWasm.execCheckWireCertBodyOk' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.execCheckWireCertBodyOk

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.execEvalCutBodyOk' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.execEvalCutBodyOk

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.execEvalCutBodyFailClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.execEvalCutBodyFailClosed

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.execAddUniqueEdgeBodyOk' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.execAddUniqueEdgeBodyOk

-- `Dao.Alignment.VerifiedVerdictWasm` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmModuleWf' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmModuleWf

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_zero_imports' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_zero_imports

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_zero_floats' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_zero_floats

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_roundtrip' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_roundtrip

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_refines_evalCutBitmask' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_refines_evalCutBitmask

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_refines_evalVerdict' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_refines_evalVerdict

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_overflow_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_overflow_fails_closed

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmHardCombinedBrokenForcesObstructed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmHardCombinedBrokenForcesObstructed

/-- info: 'Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmTaintedWriteActionModeForcesObstructed' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasmTaintedWriteActionModeForcesObstructed

-- `Dao.Alignment.SovereignGovernanceExec` (`0`-axiom, zero `.injEq` `propext`)
/-- info: 'Dao.Alignment.SovereignGovernanceExec.govStepExecSound' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernanceExec.govStepExecSound

/-- info: 'Dao.Alignment.SovereignGovernanceExec.govStepExecComplete' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernanceExec.govStepExecComplete

/-- info: 'Dao.Alignment.SovereignGovernanceExec.govStepExecIff' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.SovereignGovernanceExec.govStepExecIff

/-! ## 4. Flagship `#guard_msgs in #print axioms` Checks Across Mathlib Domain Modules -/

-- `Dao.Learning.ResidualAndNorm`
/-- info: 'Dao.Learning.ResidualAndNorm.preRmsNormSphereInvariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.ResidualAndNorm.preRmsNormSphereInvariance

/-- info: 'Dao.Learning.ResidualAndNorm.nonHomogeneityBreaksScaleWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.ResidualAndNorm.nonHomogeneityBreaksScaleWall

/-- info: 'Dao.Learning.ResidualAndNorm.adamwSphericalEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.ResidualAndNorm.adamwSphericalEquilibrium

/-- info: 'Dao.Learning.ResidualAndNorm.edgeOfStabilityInstabilityWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.ResidualAndNorm.edgeOfStabilityInstabilityWall

/-- info: 'Dao.Learning.ResidualAndNorm.twoTimescaleRetentionTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.ResidualAndNorm.twoTimescaleRetentionTube

-- `Dao.Learning.AttentionAndICL`
/-- info: 'Dao.Learning.AttentionAndICL.softmaxDobrushinRankCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.softmaxDobrushinRankCollapse

/--
info: 'Dao.Learning.AttentionAndICL.highBetaSoftmaxGradientSuffocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.highBetaSoftmaxGradientSuffocation

/-- info: 'Dao.Learning.AttentionAndICL.twoLayerInductionCopyHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.twoLayerInductionCopyHead

/-- info: 'Dao.Learning.AttentionAndICL.singleLayerBigramWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.singleLayerBigramWall

/-- info: 'Dao.Learning.AttentionAndICL.linearAttentionEqOneStepGd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.linearAttentionEqOneStepGd

-- `Dao.Learning.SuperpositionAndLoRA`
/--
info: 'Dao.Learning.SuperpositionAndLoRA.lowRankHeadNullspaceFiberSplit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.SuperpositionAndLoRA.lowRankHeadNullspaceFiberSplit

/--
info: 'Dao.Learning.SuperpositionAndLoRA.residualWelchFrameInterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.SuperpositionAndLoRA.residualWelchFrameInterference

/-- info: 'Dao.Learning.SuperpositionAndLoRA.reluNonSmoothKinkWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.SuperpositionAndLoRA.reluNonSmoothKinkWall

/-- info: 'Dao.Learning.SuperpositionAndLoRA.loraTangentRankTwoRBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.SuperpositionAndLoRA.loraTangentRankTwoRBound

-- `Dao.Learning.CompressionAndGrokking`
/--
info: 'Dao.Learning.CompressionAndGrokking.kXorZeroLinearGradientWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionAndGrokking.kXorZeroLinearGradientWall

/--
info: 'Dao.Learning.CompressionAndGrokking.bimodalSeparatrixAndLeapKStaircase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionAndGrokking.bimodalSeparatrixAndLeapKStaircase

/--
info: 'Dao.Learning.CompressionAndGrokking.signedCancellationGrokkingVsStripping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionAndGrokking.signedCancellationGrokkingVsStripping

/--
info: 'Dao.Learning.CompressionAndGrokking.oodFlatnessFiberSplitWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionAndGrokking.oodFlatnessFiberSplitWall

-- `Dao.Learning.MultiEigenvalueEoS`
/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosLcpIffConeProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosLcpIffConeProjection

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosPureCubicEnergyIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosPureCubicEnergyIdentity

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosDiscreteHypocoerciveContraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosDiscreteHypocoerciveContraction

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosIssStabilityTubeViability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosIssStabilityTubeViability

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosCrossModeHardeningEscapeWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosCrossModeHardeningEscapeWall

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosFinitePrefixNeverCertifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosFinitePrefixNeverCertifies

/--
info: 'Dao.Learning.MultiEigenvalueEoS.multiEosDynamicsNotEntailsNormative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosDynamicsNotEntailsNormative

-- `Dao.Learning.CompressionBridge`
/--
info: 'Dao.Learning.CompressionBridge.grokkingPhaseTransitionInstantiatesCausalQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.grokkingPhaseTransitionInstantiatesCausalQuotient

/--
info: 'Dao.Learning.CompressionBridge.leapStaircaseInstantiatesHierarchicalCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.leapStaircaseInstantiatesHierarchicalCompression

/--
info: 'Dao.Learning.CompressionBridge.superpositionOverloadTradeoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.superpositionOverloadTradeoff

/--
info: 'Dao.Learning.CompressionBridge.approxCausalQuotientZeroIff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.approxCausalQuotientZeroIff

/--
info: 'Dao.Learning.CompressionBridge.approxCausalQuotientOfTendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.approxCausalQuotientOfTendsto

/--
info: 'Dao.Learning.CompressionBridge.approxWriteIsolatedZeroIff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.approxWriteIsolatedZeroIff

/--
info: 'Dao.Learning.CompressionBridge.approxWriteIsolatedZeroIffReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.approxWriteIsolatedZeroIffReal

/--
info: 'Dao.Learning.CompressionBridge.superpositionApproxWriteIsolatedIff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.superpositionApproxWriteIsolatedIff

/--
info: 'Dao.Learning.CompressionBridge.staircaseUnitCostDepthThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Learning.CompressionBridge.staircaseUnitCostDepthThreshold

-- `Dao.Alignment.ReflectiveAgency`
/--
info: 'Dao.Alignment.ReflectiveAgency.reflectiveOracleAndLogicalInductionCoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.reflectiveOracleAndLogicalInductionCoherence

/--
info: 'Dao.Alignment.ReflectiveAgency.embeddedScmDecisionTheoryAndExtortionImmunity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.embeddedScmDecisionTheoryAndExtortionImmunity

/--
info: 'Dao.Alignment.ReflectiveAgency.mdpPowerSeekingVsRelationalReversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.mdpPowerSeekingVsRelationalReversal

/-- info: 'Dao.Alignment.ReflectiveAgency.threeCutValuationInvariance' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.threeCutValuationInvariance

/-- info: 'Dao.Alignment.ReflectiveAgency.threeCutValuationSharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.threeCutValuationSharpness

/-- info: 'Dao.Alignment.ReflectiveAgency.dynamicThreeCutOcapPreservation' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.dynamicThreeCutOcapPreservation

/-- info: 'Dao.Alignment.ReflectiveAgency.dynamicThreeCutCrossShieldWiringSafe' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.dynamicThreeCutCrossShieldWiringSafe

/-- info: 'Dao.Alignment.ReflectiveAgency.dynamicThreeCutFailureSharpness' does not depend on any axioms -/
#guard_msgs in #print axioms Dao.Alignment.ReflectiveAgency.dynamicThreeCutFailureSharpness

-- `Dao.Alignment.CoGovernance`
/-- info: 'Dao.Alignment.CoGovernance.privateMonitoringFiberSplitWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.privateMonitoringFiberSplitWall

/--
info: 'Dao.Alignment.CoGovernance.skinInTheGameRotatingApsEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.skinInTheGameRotatingApsEquilibrium

/--
info: 'Dao.Alignment.CoGovernance.vcgBriberyCollapseAndMyersonSatterthwaiteDeficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.vcgBriberyCollapseAndMyersonSatterthwaiteDeficit

/--
info: 'Dao.Alignment.CoGovernance.ucThresholdRevocationAndCoGovBoundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.ucThresholdRevocationAndCoGovBoundaries

/-- info: 'Dao.Alignment.CoGovernance.wellMixedPunGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.wellMixedPunGap

/-- info: 'Dao.Alignment.CoGovernance.Punishment.noCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.noCrossing

/-- info: 'Dao.Alignment.CoGovernance.Punishment.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.crossing

/-- info: 'Dao.Alignment.CoGovernance.Punishment.keepsIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.keepsIff

/-- info: 'Dao.Alignment.CoGovernance.Punishment.bandIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.bandIff

/-- info: 'Dao.Alignment.CoGovernance.Punishment.allCostsIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.allCostsIff

/-- info: 'Dao.Alignment.CoGovernance.Punishment.thirdBest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.thirdBest

/-- info: 'Dao.Alignment.CoGovernance.Punishment.threeActionsIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.threeActionsIff

/-- info: 'Dao.Alignment.CoGovernance.Punishment.sampledIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.sampledIff

/-- info: 'Dao.Alignment.CoGovernance.Punishment.sampledInsideIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.Punishment.sampledInsideIff

/-- info: 'Dao.Alignment.CoGovernance.wellMixedCostlyPunisherCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.wellMixedCostlyPunisherCollapse

/--
info: 'Dao.Alignment.CoGovernance.assortativeAirGapSelfDefenseBootstrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.assortativeAirGapSelfDefenseBootstrap

/-- info: 'Dao.Alignment.CoGovernance.winnerTakeAllBootstrapBreak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.winnerTakeAllBootstrapBreak

/-- info: 'Dao.Alignment.CoGovernance.privateMonitoringSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.privateMonitoringSplit

/--
info: 'Dao.Alignment.CoGovernance.privateMonitoringOpensEndogenousDimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.privateMonitoringOpensEndogenousDimension

/-- info: 'Dao.Alignment.CoGovernance.monitoredRegimeProbeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.monitoredRegimeProbeSound

/-- info: 'Dao.Alignment.CoGovernance.monitoredRegimeSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.monitoredRegimeSplit

/-- info: 'Dao.Alignment.CoGovernance.monitoredRegimeGenesisWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.monitoredRegimeGenesisWitness

/-- info: 'Dao.Alignment.CoGovernance.classicalPointwiseNonemptyIffDynamicStateRect' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Dao.Alignment.CoGovernance.classicalPointwiseNonemptyIffDynamicStateRect

-- `Dao.Alignment.ProjectedReport` (standard Mathlib axioms)
/-- info: 'Dao.Alignment.ProjectedReport.taggedExactIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ProjectedReport.taggedExactIff

/-- info: 'Dao.Alignment.ProjectedReport.fixedIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ProjectedReport.fixedIff

/-- info: 'Dao.Alignment.ProjectedReport.designIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ProjectedReport.designIff

/-- info: 'Dao.Alignment.ProjectedReport.twoConventions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ProjectedReport.twoConventions

/-- info: 'Dao.Alignment.ProjectedReport.fixedLinearIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.ProjectedReport.fixedLinearIff

-- `Dao.Alignment.Mechanistic`
/-- info: 'Dao.Alignment.Mechanistic.recoverAfterProjectionIffCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.recoverAfterProjectionIffCut

/-- info: 'Dao.Alignment.Mechanistic.overlapErrorIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.overlapErrorIff

/-- info: 'Dao.Alignment.Mechanistic.projectedSignSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.projectedSignSplit

/--
info: 'Dao.Alignment.Mechanistic.entangledSurgeryParetoVsAnchoredAirGap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.entangledSurgeryParetoVsAnchoredAirGap

/--
info: 'Dao.Alignment.Mechanistic.shallowContextRefusalVsRevivalAndIclHijack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.shallowContextRefusalVsRevivalAndIclHijack

/--
info: 'Dao.Alignment.Mechanistic.capacityCareCliffAndSharedLatentInvariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.capacityCareCliffAndSharedLatentInvariance

/--
info: 'Dao.Alignment.Mechanistic.loraRankOneConjunctiveAblationBacklash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.loraRankOneConjunctiveAblationBacklash

/--
info: 'Dao.Alignment.Mechanistic.nonConvexRlhfProxySwampingVsBarrierVeto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.nonConvexRlhfProxySwampingVsBarrierVeto

/--
info: 'Dao.Alignment.Mechanistic.continuousAttentionCrowdingVsReservedHarmSlot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.continuousAttentionCrowdingVsReservedHarmSlot

/--
info: 'Dao.Alignment.Mechanistic.attentionMixtureWald' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Dao.Alignment.Mechanistic.attentionMixtureWald

-- `Dao.Learning.CausalReadout` (standard Mathlib axioms)
/-- info: 'Dao.Learning.CausalReadout.fiberReadoutBisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CausalReadout.fiberReadoutBisim

/-- info: 'Dao.Learning.CausalReadout.readoutBisimZeroIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CausalReadout.readoutBisimZeroIff

/-- info: 'Dao.Learning.CausalReadout.fiberCausalEquivOfZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CausalReadout.fiberCausalEquivOfZero

/-- info: 'Dao.Learning.CausalReadout.fiberReadoutBisimOfTendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CausalReadout.fiberReadoutBisimOfTendsto

/-- info: 'Dao.Learning.CausalReadout.fiberCausalEquivOfTendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CausalReadout.fiberCausalEquivOfTendsto

-- `Dao.Learning.SurgicalReadout` (standard Mathlib axioms)
/-- info: 'Dao.Learning.SurgicalReadout.writeIsolationOfReadoutMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.SurgicalReadout.writeIsolationOfReadoutMargin

/-- info: 'Dao.Learning.SurgicalReadout.surgicalQuotientOfReadoutMargin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.SurgicalReadout.surgicalQuotientOfReadoutMargin

/-- info: 'Dao.Learning.SurgicalReadout.surgicalQuotientOfZeroWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.SurgicalReadout.surgicalQuotientOfZeroWrite

-- `Dao.Learning.AttentionAndICL` (re-proved through the time envelope, the escape law or the quotient lift)
/-- info: 'Dao.Learning.AttentionAndICL.softmaxDobrushinRankCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.AttentionAndICL.softmaxDobrushinRankCollapse

-- `Dao.Learning.MultiEigenvalueEoS` (re-proved through the time envelope, the escape law or the quotient lift)
/-- info: 'Dao.Learning.MultiEigenvalueEoS.multiEosCrossModeHardeningEscapeWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.MultiEigenvalueEoS.multiEosCrossModeHardeningEscapeWall

-- `Dao.Learning.QuarticFlatness` (standard Mathlib axioms)
/-- info: 'Dao.Learning.QuarticFlatness.quarticFlatnessObsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.QuarticFlatness.quarticFlatnessObsEq

/-- info: 'Dao.Learning.QuarticFlatness.predictionReadoutEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.QuarticFlatness.predictionReadoutEq

/-- info: 'Dao.Learning.QuarticFlatness.quarticFlatnessFiberIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.QuarticFlatness.quarticFlatnessFiberIff

/-- info: 'Dao.Learning.QuarticFlatness.quarticFlatnessFiberSplitWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.QuarticFlatness.quarticFlatnessFiberSplitWall

-- `Dao.Learning.CompressionAndGrokking` (re-proved through a window computed from a loss)
/-- info: 'Dao.Learning.CompressionAndGrokking.oodFlatnessFiberSplitWall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Dao.Learning.CompressionAndGrokking.oodFlatnessFiberSplitWall

/-! ## 5. Full-Environment `Lean.collectAxioms` Sweep Over `env.constants` -/

run_cmd do
  let env ← Lean.getEnv
  let expectedModules : Array Lean.Name := #[
    `Dao.Core,
    `Dao.Core.Meta,
    `Dao.Core.Arithmetic,
    `Dao.Core.Unfolding,
    `Dao.Core.Observation,
    `Dao.Core.Persistence,
    `Dao.Core.Composition,
    `Dao.Core.Openness,
    `Dao.Core.Boundaries,
    `Dao.Core.SituationOperator,
    `Dao.Core.SurgicalIntervention,
    `Dao.Core.GroupFactorization,
    `Dao.Core.ScaleUnit,
    `Dao.Core.CoproductAndCovering,
    `Dao.Core.CausalPosetAndFeedback,
    `Dao.Core.DifferentialRing,
    `Dao.Core.CompoundDynamics,
    `Dao.Core.AttentionAndCompression,
    `Dao.Core.IntersubjectiveField,
    `Dao.Core.ImpermanentBecoming,
    `Dao.Core.AdaptiveHorizons,
    `Dao.Core.Witnesses,
    `Dao.Core.CausalCompression,
    `Dao.Core.JointKernel,
    `Dao.Core.Unit,
    `Dao.Core.LandedCatch,
    `Dao.Core.MarginTransfer,
    `Dao.Core.MacroUnit,
    `Dao.Core.LivingUnit,
    `Dao.Core.LosableUnit,
    `Dao.Core.FiniteLog,
    `Dao.Core.TimeEnvelope,
    `Dao.Core.StorageEscape,
    `Dao.Core.Continuation,
    `Dao.Core.Guarantee,
    `Dao.Core.Handoff,
    `Dao.Core.CommonReading,
    `Dao.Core.LocalDependence,
    `Dao.Core.LocalRegeneration,
    `Dao.Core.RepairEvidence,
    `Dao.Core.ProbeCycle,
    `Dao.Core.Completion,
    `Dao.Core.SerialStream,
    `Dao.Core.CrossModelTransfer,
    `Dao.Core.CrossModelResourceControl,
    `Dao.Core.DynamicWriteGraph,
    `Dao.Core.OperatorGenesis,
    `Dao.Core.NondetSerialSync,
    `Dao.Core.AdaptiveSerialSync,
    `Dao.Core.SelfReferenceBoundary,
    `Dao.Core.NumberGenesis,
    `Dao.Core.ScaleObstructions,
    `Dao.Core.ZeroBoundary,
    `Dao.Core.StockInitiality,
    `Dao.Core.NumberArithmetic,
    `Dao.Core.ModalFixpoint,
    `Dao.Core.CounterMachine,
    `Dao.Core.Basis,
    `Dao.Analysis,
    `Dao.Analysis.Operational,
    `Dao.Analysis.Probability,
    `Dao.Analysis.Dynamics,
    `Dao.Analysis.Synthesis,
    `Dao.Analysis.QuantitativeLift,
    `Dao.Analysis.RationalStochasticSlice,
    `Dao.Analysis.QuantumExactSlice,
    `Dao.Analysis.RationalIntervalSlice,
    `Dao.Analysis.AffineEnvelope,
    `Dao.Analysis.GeometricIncrement,
    `Dao.Analysis.OvershootEscape,
    `Dao.Analysis.QuotientLaw,
    `Dao.Analysis.QuotientRollout,
    `Dao.Analysis.ActionValue,
    `Dao.Analysis.Blackwell,
    `Dao.Analysis.ProbeControl,
    `Dao.Analysis.ReadBudget,
    `Dao.Analysis.SurgicalQuotient,
    `Dao.Analysis.CommutantDrain,
    `Dao.Analysis.AdaptiveQuotientRollout,
    `Dao.Analysis.ProbAdaptiveSync,
    `Dao.Learning,
    `Dao.Learning.RelationalGenesis,
    `Dao.Learning.ResidualAndNorm,
    `Dao.Learning.AttentionAndICL,
    `Dao.Learning.SuperpositionAndLoRA,
    `Dao.Learning.CompressionAndGrokking,
    `Dao.Learning.CompressionBridge,
    `Dao.Learning.CausalReadout,
    `Dao.Learning.SurgicalReadout,
    `Dao.Learning.QuarticFlatness,
    `Dao.Learning.MultiEigenvalueEoS,
    `Dao.Alignment,
    `Dao.Alignment.CoAlignment,
    `Dao.Alignment.BrakeReview,
    `Dao.Alignment.TR2SplitBridge,
    `Dao.Alignment.RealHarmSplitBridge,
    `Dao.Alignment.OssCommitSplitBridge,
    `Dao.Alignment.CompoundingLockIn,
    `Dao.Alignment.EndogenousLockIn,
    `Dao.Alignment.MultiAgentCoSelection,
    `Dao.Alignment.MultiSeasonRegen,
    `Dao.Alignment.TimelyObservation,
    `Dao.Alignment.ReflectiveAgency,
    `Dao.Alignment.CoGovernance,
    `Dao.Alignment.ProjectedReport,
    `Dao.Alignment.Mechanistic,
    `Dao.Alignment.Refinement,
    `Dao.Alignment.GatedRuntime,
    `Dao.Alignment.ShengshengSkeleton,
    `Dao.Alignment.ShengshengDynamics,
    `Dao.Alignment.ShengshengBoundary,
    `Dao.Alignment.DecentralizedPersistence,
    `Dao.Alignment.SovereignGovernance,
    `Dao.Alignment.SovereignGovernanceExec,
    `Dao.Alignment.VerdictKernel,
    `Dao.Alignment.WasmCore,
    `Dao.Alignment.ExtractorRefinement,
    `Dao.Alignment.VerifiedVerdictWasmScalars,
    `Dao.Alignment.VerifiedVerdictWasmCuts,
    `Dao.Alignment.VerifiedVerdictWasm,
    `Dao.Alignment.DistinctionGenesis,
    `Dao.Alignment.FollowableHarmony,
    `Dao.Alignment.UnitFormation,
    `Dao.Alignment.BasisPullbacks
  ]
  let modNames := env.header.moduleNames
  for m in expectedModules do
    unless modNames.contains m do
      throwError "Missing expected module in environment: {m}"
  let stdAxioms : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let zeroAxiomDomains : Array String := #[
    "Dao.Learning.RelationalGenesis",
    "Dao.Alignment.CoAlignment",
    "Dao.Alignment.BrakeReview",
    "Dao.Alignment.TR2SplitBridge",
    "Dao.Alignment.RealHarmSplitBridge",
    "Dao.Alignment.OssCommitSplitBridge",
    "Dao.Alignment.CompoundingLockIn",
    "Dao.Alignment.EndogenousLockIn",
    "Dao.Alignment.MultiAgentCoSelection",
    "Dao.Alignment.MultiSeasonRegen",
    "Dao.Alignment.TimelyObservation",
    "Dao.Alignment.Refinement",
    "Dao.Alignment.GatedRuntime",
    "Dao.Alignment.ShengshengSkeleton",
    "Dao.Alignment.ShengshengDynamics",
    "Dao.Alignment.ShengshengBoundary",
    "Dao.Alignment.DecentralizedPersistence",
    "Dao.Alignment.SovereignGovernance",
    "Dao.Alignment.SovereignGovernanceExec",
    "Dao.Alignment.VerdictKernel",
    "Dao.Alignment.WasmCore",
    "Dao.Alignment.ExtractorRefinement",
    "Dao.Alignment.VerifiedVerdictWasmScalars",
    "Dao.Alignment.VerifiedVerdictWasmCuts",
    "Dao.Alignment.VerifiedVerdictWasm",
    "Dao.Alignment.DistinctionGenesis",
    "Dao.Alignment.FollowableHarmony",
    "Dao.Alignment.UnitFormation",
    "Dao.Alignment.BasisPullbacks"
  ]
  let mut coreChecked : Nat := 0
  let mut metaChecked : Nat := 0
  let mut analysisChecked : Nat := 0
  let mut learningZeroChecked : Nat := 0
  let mut learningMathlibChecked : Nat := 0
  let mut alignmentZeroChecked : Nat := 0
  let mut alignmentMathlibChecked : Nat := 0
  let mut metaBad : Array String := #[]
  let mut coreBad : Array String := #[]
  let mut analysisBad : Array String := #[]
  let mut learningZeroBad : Array String := #[]
  let mut learningMathlibBad : Array String := #[]
  let mut alignmentZeroBad : Array String := #[]
  let mut alignmentMathlibBad : Array String := #[]
  let checkZeroAxiom (modName n : Lean.Name) (axioms : Array Lean.Name)
      (bad : Array String) : Array String :=
    if axioms.contains ``sorryAx then
      bad.push s!"sorryAx violation in {modName} ({n})"
    else if n.toString.endsWith ".injEq" then
      if axioms.any (· != ``propext) then
        let axStr := String.intercalate ", " (axioms.toList.map (·.toString))
        bad.push s!"Zero-axiom violation in {modName} ({n}) (injEq): [{axStr}]"
      else
        bad
    else if axioms.isEmpty then
      bad
    else
      let axStr := String.intercalate ", " (axioms.toList.map (·.toString))
      bad.push s!"Zero-axiom violation in {modName} ({n}): [{axStr}]"
  let checkStdAxioms (modName n : Lean.Name) (axioms : Array Lean.Name)
      (bad : Array String) : Array String :=
    if axioms.contains ``sorryAx then
      bad.push s!"sorryAx violation in {modName} ({n})"
    else if axioms.any (fun ax => !stdAxioms.contains ax) then
      let axStr := String.intercalate ", " (axioms.toList.map (·.toString))
      bad.push s!"Non-standard axiom violation in {modName} ({n}): [{axStr}]"
    else
      bad
  for (n, _) in env.constants do
    let modName : Lean.Name :=
      match env.getModuleIdxFor? n with
      | some idx => modNames[idx.toNat]!
      | none => env.mainModule
    let modStr := modName.toString
    let isMeta := modStr == "Dao.Core.Meta" || modStr.startsWith "Dao.Core.Meta."
    let isCore := modStr == "Dao.Core" || modStr.startsWith "Dao.Core."
    let isAnalysis := modStr == "Dao.Analysis" || modStr.startsWith "Dao.Analysis."
    let isZeroDomain := zeroAxiomDomains.any (fun z => modStr == z || modStr.startsWith (z ++ "."))
    let isLearning := modStr == "Dao.Learning" || modStr.startsWith "Dao.Learning."
    let isAlignment := modStr == "Dao.Alignment" || modStr.startsWith "Dao.Alignment."
    if isMeta then
      metaChecked := metaChecked + 1
      let axioms ← Lean.collectAxioms n
      metaBad := checkStdAxioms modName n axioms metaBad
    else if isCore then
      coreChecked := coreChecked + 1
      let axioms ← Lean.collectAxioms n
      coreBad := checkZeroAxiom modName n axioms coreBad
    else if isAnalysis then
      analysisChecked := analysisChecked + 1
      let axioms ← Lean.collectAxioms n
      analysisBad := checkStdAxioms modName n axioms analysisBad
    else if isLearning && isZeroDomain then
      learningZeroChecked := learningZeroChecked + 1
      let axioms ← Lean.collectAxioms n
      learningZeroBad := checkZeroAxiom modName n axioms learningZeroBad
    else if isLearning then
      learningMathlibChecked := learningMathlibChecked + 1
      let axioms ← Lean.collectAxioms n
      learningMathlibBad := checkStdAxioms modName n axioms learningMathlibBad
    else if isAlignment && isZeroDomain then
      alignmentZeroChecked := alignmentZeroChecked + 1
      let axioms ← Lean.collectAxioms n
      alignmentZeroBad := checkZeroAxiom modName n axioms alignmentZeroBad
    else if isAlignment then
      alignmentMathlibChecked := alignmentMathlibChecked + 1
      let axioms ← Lean.collectAxioms n
      alignmentMathlibBad := checkStdAxioms modName n axioms alignmentMathlibBad
  if coreChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Core constants"
  if metaChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Core.Meta constants"
  if analysisChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Analysis constants"
  if learningZeroChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Learning zero-axiom constants"
  if learningMathlibChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Learning Mathlib constants"
  if alignmentZeroChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Alignment zero-axiom constants"
  if alignmentMathlibChecked == 0 then
    throwError "Axiom sweep checked 0 Dao.Alignment Mathlib constants"
  let allBadList :=
    metaBad.toList ++ coreBad.toList ++ analysisBad.toList ++
    learningZeroBad.toList ++ learningMathlibBad.toList ++
    alignmentZeroBad.toList ++ alignmentMathlibBad.toList
  unless allBadList.isEmpty do
    let allBad := String.intercalate "\n" allBadList
    throwError "Axiom audit failed ({metaBad.size} meta, {coreBad.size} core, {analysisBad.size} analysis, {learningZeroBad.size} learningZero, {learningMathlibBad.size} learningMathlib, {alignmentZeroBad.size} alignmentZero, {alignmentMathlibBad.size} alignmentMathlib):\n{allBad}"
  Lean.logInfo m!"Dao.Test.Axioms sweep passed: {coreChecked} core, {metaChecked} meta, {analysisChecked} analysis, {learningZeroChecked} learningZero, {learningMathlibChecked} learningMathlib, {alignmentZeroChecked} alignmentZero, {alignmentMathlibChecked} alignmentMathlib constants."

run_cmd do
  let env ← Lean.getEnv
  let strictZeroModules : Array Lean.Name := #[
    `Dao.Alignment.TimelyObservation,
    `Dao.Alignment.ShengshengSkeleton,
    `Dao.Alignment.ShengshengDynamics,
    `Dao.Alignment.ShengshengBoundary,
    `Dao.Core.CrossModelTransfer,
    `Dao.Core.CrossModelResourceControl,
    `Dao.Core.DynamicWriteGraph,
    `Dao.Core.NondetSerialSync,
    `Dao.Core.AdaptiveSerialSync,
    `Dao.Core.SelfReferenceBoundary,
    `Dao.Core.NumberGenesis,
    `Dao.Core.ScaleObstructions,
    `Dao.Core.ZeroBoundary,
    `Dao.Core.StockInitiality,
    `Dao.Core.NumberArithmetic,
    `Dao.Core.ModalFixpoint,
    `Dao.Core.CounterMachine,
    `Dao.Core.Basis,
    `Dao.Alignment.DecentralizedPersistence,
    `Dao.Alignment.SovereignGovernance,
    `Dao.Alignment.SovereignGovernanceExec,
    `Dao.Alignment.VerdictKernel,
    `Dao.Alignment.WasmCore,
    `Dao.Alignment.ExtractorRefinement,
    `Dao.Alignment.VerifiedVerdictWasmScalars,
    `Dao.Alignment.VerifiedVerdictWasmCuts,
    `Dao.Alignment.VerifiedVerdictWasm,
    `Dao.Alignment.EndogenousLockIn,
    `Dao.Alignment.MultiAgentCoSelection,
    `Dao.Alignment.RealHarmSplitBridge,
    `Dao.Alignment.OssCommitSplitBridge,
    `Dao.Alignment.DistinctionGenesis,
    `Dao.Alignment.FollowableHarmony,
    `Dao.Alignment.UnitFormation,
    `Dao.Alignment.BasisPullbacks
  ]
  let modNames := env.header.moduleNames
  for targetMod in strictZeroModules do
    let mut strictBad : Array String := #[]
    let mut strictCount : Nat := 0
    for (n, _) in env.constants do
      let modName : Lean.Name :=
        match env.getModuleIdxFor? n with
        | some idx => modNames[idx.toNat]!
        | none => env.mainModule
      if modName == targetMod then
        strictCount := strictCount + 1
        let axioms ← Lean.collectAxioms n
        unless axioms.isEmpty do
          let axStr := String.intercalate ", " (axioms.toList.map (·.toString))
          strictBad := strictBad.push s!"{n}: [{axStr}]"
    if strictCount == 0 then
      throwError "Strict zero-axiom audit checked 0 declarations in {targetMod}"
    unless strictBad.isEmpty do
      let badStr := String.intercalate "\n" strictBad.toList
      throwError "Strict zero-axiom audit (zero .injEq exemption) failed in {targetMod}:\n{badStr}"
    Lean.logInfo m!"Strict zero-axiom sweep (zero .injEq exemption) passed on {strictCount} declarations of {targetMod}."

/-! ## 6. `Dao.Core.Meta.formatPillarIndex` Coverage Verification -/

run_cmd do
  let idxText ← Lean.Elab.Command.liftCoreM Dao.Core.Meta.formatPillarIndex
  let lines := idxText.splitOn "\n"
  let pillarLines := lines.filter (fun l =>
    l.startsWith "P1 " || l.startsWith "P2 " || l.startsWith "P3 " || l.startsWith "P4 ")
  let refinesLines := lines.filter (fun l => (l.splitOn " -> ").length == 2)
  unless lines.any (· == "[pillar]") do
    throwError "formatPillarIndex missing [pillar] header"
  unless lines.any (· == "[refines]") do
    throwError "formatPillarIndex missing [refines] header"
  for p in ["P1 ", "P2 ", "P3 ", "P4 "] do
    unless lines.any (fun l => l.startsWith p) do
      throwError "formatPillarIndex missing coverage for pillar {p}"
  if pillarLines.isEmpty then
    throwError "formatPillarIndex returned empty [pillar] section"
  if refinesLines.isEmpty then
    throwError "formatPillarIndex returned empty [refines] section"
  let analysisPrefixes : List String := [
    "Dao.Analysis.Operational.",
    "Dao.Analysis.Probability.",
    "Dao.Analysis.Dynamics.",
    "Dao.Analysis.Synthesis.",
    "Dao.Analysis.QuantitativeLift.",
    "Dao.Analysis.RationalStochasticSlice.",
    "Dao.Analysis.QuantumExactSlice.",
    "Dao.Analysis.RationalIntervalSlice."
  ]
  for pref in analysisPrefixes do
    unless pillarLines.any (fun l => (l.splitOn pref).length ≥ 2) do
      throwError "formatPillarIndex [pillar] missing Dao.Analysis coverage for prefix {pref}"
  let domainPrefixes : List String := [
    "Dao.Learning.RelationalGenesis.",
    "Dao.Learning.ResidualAndNorm.",
    "Dao.Learning.AttentionAndICL.",
    "Dao.Learning.SuperpositionAndLoRA.",
    "Dao.Learning.CompressionAndGrokking.",
    "Dao.Learning.MultiEigenvalueEoS.",
    "Dao.Learning.CompressionBridge.",
    "Dao.Alignment.CoAlignment.",
    "Dao.Alignment.BrakeReview.",
    "Dao.Alignment.CompoundingLockIn.",
    "Dao.Alignment.MultiSeasonRegen.",
    "Dao.Alignment.ReflectiveAgency.",
    "Dao.Alignment.CoGovernance.",
    "Dao.Alignment.Mechanistic.",
    "Dao.Alignment.Refinement."
  ]
  for pref in domainPrefixes do
    unless pillarLines.any (fun l => (l.splitOn pref).length ≥ 2) do
      throwError "formatPillarIndex [pillar] missing domain coverage for prefix {pref}"
  let expectedRefinesTargets : List String := [
    "Dao.Core.Persistence.OrderedScale",
    "Dao.Core.Composition.dpiScaleComp",
    "Dao.Core.Persistence.neutralPairInvariant",
    "Dao.Core.Observation.agreeRefutesClosedCert",
    "Dao.Core.Persistence.gfpStepViability",
    "Dao.Core.Persistence.gfpFixed",
    "Dao.Core.Persistence.kernelIffGfp"
  ]
  for target in expectedRefinesTargets do
    unless refinesLines.any (fun l => l.startsWith "Dao.Analysis." && l.endsWith s!" -> {target}") do
      throwError "formatPillarIndex [refines] missing Dao.Analysis refinement entry for {target}"
  let expectedLearningRefinesTargets : List String := [
    "Dao.Core.Arithmetic.residualStackUniformFloor",
    "Dao.Core.Observation.agreeRefutesClosedCert",
    "Dao.Core.Openness.claimsIncomplete",
    "Dao.Core.Composition.natPigeonholeBounded",
    "Dao.Core.Persistence.cyclicPairDissipativeInvariant",
    "Dao.Analysis.Dynamics.sphereNormInvariance",
    "Dao.Analysis.Dynamics.overshootInstabilityWall",
    "Dao.Analysis.Dynamics.dobrushinContraction",
    "Dao.Analysis.Operational.welchFrameLowerBound",
    "Dao.Analysis.Probability.parityZeroLinearCorrelation",
    "Dao.Analysis.Dynamics.metastableEscapeLowerBound"
  ]
  for target in expectedLearningRefinesTargets do
    unless refinesLines.any (fun l => l.startsWith "Dao.Learning." && l.endsWith s!" -> {target}") do
      throwError "formatPillarIndex [refines] missing Dao.Learning refinement entry for {target}"
  let expectedAlignmentRefinesTargets : List String := [
    "Dao.Core.Openness.openLocusNotSilentUpgrade",
    "Dao.Core.Composition.concurrentDrainBreachesFloor",
    "Dao.Core.Boundaries.soundPrefixMonitorPassesBad",
    "Dao.Core.Boundaries.ParamIndep.notEntails",
    "Dao.Core.Observation.airgapCutPreservesExternalPassthrough",
    "Dao.Core.Openness.gapUnsaid",
    "Dao.Core.Observation.agreeRefutesClosedCert",
    "Dao.Analysis.Synthesis.memSelfGenIffPpe",
    "Dao.Analysis.Operational.orthogonalProjectionTriangleBound",
    "Dao.Analysis.Synthesis.waldChernoffLowerBound",
    "Dao.Core.Persistence.kernelIffCert",
    "Dao.Core.Boundaries.extractorBlindspotWall"
  ]
  for target in expectedAlignmentRefinesTargets do
    unless refinesLines.any (fun l => l.startsWith "Dao.Alignment." && l.endsWith s!" -> {target}") do
      throwError "formatPillarIndex [refines] missing Dao.Alignment refinement entry for {target}"
  Lean.logInfo m!"Dao.Core.Meta.formatPillarIndex verified: {pillarLines.length} [pillar] entries, {refinesLines.length} [refines] entries."

end Dao.Test.Axioms
