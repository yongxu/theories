import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Models.LosableUnit
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.RecursiveUnit
import Dao.Core.Structure.GluingObstruction
import Dao.Core.Structure.OpenRevision
import Dao.Core.Structure.ChoiceAfterExtension
import Dao.Alignment.Theory.CompatBoundary
import Dao.Alignment.Theory.CostlyGenerativity
import Dao.Alignment.Theory.OpenBearerExpansion
import Dao.Alignment.Theory.ScarcityTragedyProcedures
import Dao.Alignment.Theory.AntiMaximizerCorridor
import Dao.Alignment.Theory.MultiAgentCoSelection
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy
import Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel
import Dao.Core.Communication.AsyncInterleaving
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Governance.GovFairness
import Dao.Alignment.Runtime.CoupledAuditCut
import Dao.Alignment.Runtime.OcapBrokerKernel
import Dao.Alignment.Runtime.ReflectiveCertChecker
import Dao.Alignment.Theory.AnchorFreeCalibration
import Dao.Alignment.Theory.AsyncDecentralizedCompat
import Dao.Alignment.Theory.AsyncStrategicCompat
import Dao.Alignment.Theory.AwarenessCapacityCollapse
import Dao.Alignment.Theory.ConflictVarietyWall
import Dao.Alignment.Theory.CoupledMultiAgentRace
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.ExponentialRaceOversight
import Dao.Alignment.Theory.GuardOverturnLoop
import Dao.Alignment.Theory.HandoffMetaBridge
import Dao.Alignment.Theory.JointOverturnEscrow
import Dao.Alignment.Theory.MicroToPublicSignBridge
import Dao.Alignment.Theory.MutualNourishment
import Dao.Alignment.Theory.MutualNourishmentRevision
import Dao.Alignment.Theory.OpenCoupledEscrow
import Dao.Alignment.Theory.OversightGameBoundaries
import Dao.Alignment.Theory.RevisionAffordabilityUnderDrift
import Dao.Alignment.Theory.StrategicDecentralizedCompat
import Dao.Alignment.Theory.SustainedRevisionBoundary
import Dao.Alignment.Theory.VortexAndRepair
import Dao.Core.Communication.EndogenousCutEmergence
import Dao.Core.Communication.MonistCoEmergence
import Dao.Core.SelfKeeping.CapacityAndConversion
import Dao.Core.Structure.CompositionalRefinementCost
import Dao.Core.Structure.ContextualCausalOrder
import Dao.Core.Structure.FalsifiabilityBoundary
import Dao.Learning.Discrete.EmbodiedGenesis
import Dao.Alignment.Spine
import Dao.Analysis.Dynamics.TimeVaryingDataRate
import Dao.Analysis.Quotients.MorphismTower
import Dao.Alignment.Quantitative.GradedRiskVerification

/-!
# Spine Sharpness Matrix (`Dao.Test.SpineSharpness`)

For 105 rows across 53 flagship areas (12 `spine`, 5 `extension`, the extended six-layer `Dao.Alignment.Spine` unifications, plus S3 dynamic/correlated/Sybil extensions, A2 open-flow/drought/hybrid-triage trilemmas, S4/A3 orthogonal Classes 7–9 obstructions, the 16 Tier-E closure modules referenced directly at their owning modules including `AsyncStrategicCompat` and `SustainedRevisionBoundary`, 10 newly merged 12-27/28 modules in rows 90–99 including two Mathlib modules with `std` axioms, `CoupledMultiAgentRace` in row 100, and the 5 non-playhouse core-genesis modules in rows 101–105),
this file puts a flagship theorem next to the evidence we have about its premises. The relation
differs from row to row, so the table names it:

- **drop**: the witness lacks the named premise, keeps the others (in its statement or visibly in its
  construction), and refutes the flagship's conclusion, one conjunct of it, or that conclusion as it
  reads in the witness's setting where the row says so;
- **iff side**: the flagship is an equivalence, and the witness shows that the named part of one side
  is needed;
- **contrast**: a nearby fact that marks the edge of the theorem or of a definition in it. It is not
  a countermodel to the theorem without a premise;
- **instance**, **corollary**, **self-contained witness**: what the words say.

A premise that no row names as dropped has not been shown here to be necessary.

## Summary Matrix

The centre comes first: the unit and the operator. Rows 01 to 51 follow by module.

| Row | Flagship | Module | Evidence and its relation to the flagship | Axioms |
|---|---|---|---|---|
| 52 | `oneOperator` | `Kernel.OneOperator` | contrast (no premises) `poolBlindGap`: a guard can last where a reader cannot know it; `sixSeparates`: knowing now, knowing at every later step, and lasting through any mix of steps and look-alike swaps are three different things. Neither compares `JointKernel` with the body | none |
| 53 | `bodyIffNoChoice` | `Kernel.OneOperator` | contrast (no premises) `choiceMatters`: with two actions, choosing well keeps a guard outside the body | none |
| 54 | `canKeepOfBody` | `Kernel.OneOperator` | drop `shared`: `safeWithoutChoice` | none |
| 55 | `chooseOpSeeingAll` | `Kernel.OneOperator` | contrast for `sees` `seeingMatters`: through a coarser window nobody can tell which action is good, though each place has one; stated on `CanKeep`, not on one step | none |
| 56 | `Triple.outerExactIff` | `Kernel.Unit` | contrast `exactDespiteHiddenStop`: the exact reading survives although `CanStep` differs inside one reading, so progress is needed only where the outer kernel accepts | none |
| 57 | `keptAfterExtension` | `Structure.ChoiceAfterExtension` | drop `apart`: `lookalikeTakesTheChoice`; drop `tells`: `seeingMatters`, where nothing is added and only the window gets coarser. `ext` and `guard` are not tested | none |
| 01 | `agreeRefutesClosedCert` | `Kernel.Observation` | contrast `wideningPairBreaksAgree`: where the property itself is closed, the pair is not related | none |
| 02 | `realizedQuotientExistsIff` | `Kernel.Observation` | iff side, fiber-agreement: `dropFiberAgreeNoReducedQuotientWitness` (inline) has neither side | none |
| 03 | `lockedStays` | `Kernel.Observation` | drop `Raises`, `ReadsShare`, `upper`: `dropRaisesBreaksLockWitness`, `dropReadsShareBreaksLockWitness`, `dropUpperBreaksLockWitness` (inline) | none |
| 04 | `airgapCutPreservesExternalPassthrough` | `Kernel.Observation` | drop `AirGapCut`: `unprotectedBackedgeTaintsJudge` (any policy path gives closure); contrast `noCutImpliesSelfRefitClosureWall` | none |
| 05 | `kernelIffGfp` | `Kernel.Fixpoint` | contrast (the theorem has no premises) `gfpRejectsStepOutState`: `Gfp` under two guards | none |
| 06 | `lfpBoxNonrecurrent` | `Kernel.Fixpoint` | drop `Lfp (Box R)`: `dropLfpBoxAllowsRecurrenceWitness` (inline); instance `natLtLfpNonrecurrentWitness` | none |
| 07 | `splitPassesBad` | `Kernel.FiniteLog` | drop `PrefixSplit`: `dropSplitAllowsExactAlarmWitness` (inline) | none |
| 08 | `exactRange` | `Kernel.FiniteLog` | contrast for `hStable`: without it the converse would yield double-negation elimination (`noSplitConverseIsClassical`); no countermodel is given | none |
| 09 | `ParamIndep.notEntails` | `Kernel.Boundaries` | drop `ParamIndep`, `fails`: `independentNecessaryCountermodel`, `counterparameterNecessaryCountermodel` | none |
| 10 | `ParamIndep.entailsIffUniversal` | `Kernel.Boundaries` | drop `holds`: `witnessNecessaryCountermodel` | none |
| 11 | `soundPrefixMonitorPassesBad` | `Kernel.Boundaries` | drop `hSound`: `dropSoundnessFlagsBadWitness` (inline) | none |
| 12 | `claimsGap` (no premises) / `gapUnsaid` | `Kernel.Openness` | drop `Moves same f` in `gapUnsaid`: `dropMovesAllowsFixedPointWitness` (inline) | none |
| 13 | `Unfolds.neverReturns` | `Kernel.Openness` | drop `Unfolds.chases`: `dropChasesAllowsReturnWitness` (inline) | none |
| 14 | `historyLosslessIff` | `Kernel.BeliefFilter` | contrast (no premises): `FiberLift` cannot replace the right side `RevFiberComm`, nor the reverse: `fiberLiftNotRevFiberComm`, `revFiberCommNotFiberLift` | none |
| 15 | `historyDropBreaksSafetyWitness` | `Kernel.BeliefFilter` | self-contained witness | none |
| 16 | `deadlineIrreversibleWitness` | `Kernel.BeliefFilter` | self-contained witness | none |
| 17 | `winningBeliefGfpSafe` | `Kernel.BeliefFilter` | drop `WinningBelief`: `dropWinningBeliefBreaksSafetyWitness` (inline) | none |
| 18 | `dynHomTransfersViability` | `Structure.UnifiedDynamicsBus` | drop the `DynHom` fields `guardPull`, `stepForward`: `dynHomDropGuardPullbackFailsViability`, `dynHomDropStepForwardFailsViability` | none |
| 19 | `monoidOrbitNotSymmetricWitness` | `Structure.UnifiedDynamicsBus` | self-contained witness | none |
| 20 | `tripleBodyIffDynSysJointKernel` | `Structure.SpineBus` | contrast (no premises) `tripleBodyDropCanStepWitness`: a body without `CanStep` in its guard would be larger | none |
| 21 | `dynHomTransfersJointKernel` | `Structure.SpineBus` | drop the `DynHom` field `obsComm`: `dynHomJointKernelDropObsCommWitness` | none |
| 22 | `carrierExpansionNoEscapePreservesViability` (forward) | `Structure.SpineBus` | drop `NoEscape`, `GuardPush`: `dropNoEscapeBreaksViabilityTransfer`, `dropGuardPushBreaksForwardTransfer` | none |
| 22 | `carrierExpansionDynHomTransfersViability` (backward) | `Structure.SpineBus` | drop `GuardPullback`, and the step-preservation field of `CarrierExpansion`: `dropGuardPullbackBreaksViabilityTransfer`, `dropStepForwardBreaksViabilityTransfer` | none |
| 23 | `ziWriteIsolatedIffAirGapPreserves` | `Structure.SpineBus` | drop `causalScope` transitivity: `dropTransitivityBreaksAirGapIffWitness` | none |
| 24 | `modularWriteIsolatedIffAirGapPreserves` | `Structure.SpineBus` | contrast for `hPassiveId`: without it `ModularWriteIsolated` does not give `ZiWriteIsolated` (`modularWriteIsolatedNotZiWithoutPassivePres`); the witness does not mention the air-gap side | none |
| 25 | `macroScaleUnitKernelIff` / `macroScaleUnitBodyIff` | `Structure.RecursiveUnit` | drop H1 to H4, each refuting the kernel equivalence: `dropExactHorizonCountermodel`, `dropPooledBudgetCountermodel`, `dropLocalStepsGlueCountermodel`, `dropMacroLedgerCoherenceCountermodel`; instance `threeLevelNestedScaleClosure`; contrast `microPooledBudgetFails`: H2 fails at its lower level, so the equivalences apply there only at the upper one | none |
| 26 | `acyclicOverlapGlues` (tree section) | `Structure.GluingObstruction` | drop parent-before-child (on a bare parent map), `hSerial`, `hRoot`: `droppingParentLtBreaksTreeConclusion`, `droppingSerialExtBreaksGluing`, `droppingRootNonemptyBreaksGluing` | none |
| 26 | `acyclicOverlapGluesGlobal` (global section) | `Structure.GluingObstruction` | drop the field `SupportedOnTree.off` only: `xorFin3DropsOnlyOff`; contrast `treeSectionWithoutGlobalSection`: a tree section exists and a global one does not | none |
| 27 | `cycleGluesIffHolonomyFixpoint` | `Structure.GluingObstruction` | contrast (no premises) `holonomyFixpointWithoutDomainStayInsufficient`: the domain-stay conjunct on the right side cannot be left out | none |
| 28 | `threePartyXorCycleObstruction` | `Structure.GluingObstruction` | self-contained witness | none |
| 29 | `asymmetricVisibilityIntersectionWitness` | `Structure.GluingObstruction` | self-contained witness | none |
| 30 | `oneBitRepairsTableIff` | `Structure.GluingObstruction` | corollary, not a countermodel: `restoringBitMustBeNonconstant` | none |
| 31 | `openRevisionPreserves` / `openRevisionComp` | `Structure.OpenRevision` | drop `NoEscape`, `VocabStep`, agreement on primitives in the cone, and two rules of the write trace, each refuting one conjunct of the first flagship: `dropNoEscapeBreaksRevision`, `dropVocabRefinementHidesSplit`, `dropDepConeSilentlyRebinds`, `dropOcapNoPullCapturesAnchor`, `dropOcapDeputyCapturesAnchor`; instance `movingWriteGraphStep` (only the write graph moves); nothing is dropped from `openRevisionComp` | none |
| 32 | `openRevisionDiagonalOpenness` | `Structure.OpenRevision` | drop `hChase`: `dropChaseAllowsStationaryChainWitness` (inline) | none |
| 33 | `persistentCompatReductions` | `Theory.CompatBoundary` | contrast `requiredTraceRefutesWhileWithdrawViable`: the first clause is about empty rights and fails for a non-empty `R`; `hFallback` is not tested | none |
| 34 | `requiredTraceRefutesCompatibility` | `Theory.CompatBoundary` | contrast `requiredTraceRefutesWhileWithdrawViable`: an incompatible cell can still be `obsViable` | none |
| 35 | `unavoidableLossRefutesCompatibility` | `Theory.CompatBoundary` | contrast `obsLosingWithoutPhysLosingWitness`: the second clause covers a case the first does not | none |
| 36 | `voluntaryRepairRestoresCompatibility` | `Theory.CompatBoundary` | contrast `twoChanCounterfactualSeparation`: matched arms with and without the edge cut; it does not say that the remaining premises hold on the sham arm | none |
| 37 | `uniformStoppingCompatibilityIff` | `Theory.CompatBoundary` | contrast `indistinguishableCoordinateVectorNotRealizable` (coordinatewise bounds do not suffice); instance `landedCatchFineSlackCollapse`; no premise is dropped | none |
| 38 | `erosionRefutesTimelyCorrection` | `Theory.CompatBoundary` | drop `hPast`: `beforeDeadlinePermitsCorrectionWitness` (inline) | none |
| 39 | `BudgetedOptions.jointBudgetFeasibleIff` | `Theory.CostlyGenerativity` | drop the quantification over all supplies (conclusion read with `KeepsOn EnvFull`): `restrictedEnvBreaksJointBudgetWitness` (inline); contrasts `envRestrictionBreaksKeepsAndTransfer` (no budget), `scarcityJointInfeasibleWitness` (each task affordable, both together not) | none |
| 40 | `ChannelDominance.zeroErrorDominanceEquiv` | `Theory.CostlyGenerativity` | contrast `cycleC4StrictDominance`: an instance where refinement holds one way only | none |
| 41 | `ChannelDominance.regimesExhaustiveFin` | `Theory.CostlyGenerativity` | contrast `regimeCIsOughtBoundary`, `regimeCMyopicRejectsOther`: facts inside Regime C; `hMin` and decidability are not tested | none |
| 42 | `CostlyPluralism.universalSustainabilityIff` | `Theory.CostlyGenerativity` | contrast `overCostlyPluralismLosesOnCalm` (the inequality fails), `myopicStockMaxExtinct`, `myopicCapMaxExtinct` (particular policies die out); `hBoth` and `hGp` are not tested | none |
| 43 | `CostlyPluralism.pluralismIsOughtBoundary` | `Theory.CostlyGenerativity` | contrast `calmPrefixBlindness`: a different claim, about prefix classifiers | none |
| 44 | `StochDynHom.comp` / `compIdLaws` | `Quotients.MorphismTower` | contrast `compTightnessWitness`: the bound `ε₁ + ε₂` is attained | std |
| 45 | `multiLevelRolloutTvBound` (one fixed action) | `Quotients.MorphismTower` | no countermodel listed | std |
| 45 | `multiLevelAdaptiveHistoryTvBound` | `Quotients.MorphismTower` | drop "the policy reads macro states only": `stochMicroPeekingBreaksMacroBound` | std |
| 46 | `approxGuardMarginBound` | `Quotients.MorphismTower` | drop the field `guardPull`: `dropGuardPullBreaksGuardTransfer`; contrast `guardMarginCrossingWitness`: the loss `T·ε` is attained. Both are stated on the time-1 law | std |
| 47 | `approxDeadlineShift` | `Quotients.MorphismTower` | drop `T ≤ η / ε`: `guardDeadlineCrossedWitness` (stated on the time-`T` law) | std |
| 48 | `stochZeroRecoversExactQuotient` | `Quotients.MorphismTower` | contrast `dropGuardPullBreaksGuardTransfer`: `guardPull` missing, but stated with probabilities; the `ViabilityKernel` version is row 18 | std |
| 49 | `stochZeroDynHomPushesFiberSplit` | `Quotients.MorphismTower` | drop the field `obsComm`: `dropObsCommBreaksFiberSplitTransfer` | std |
| 49 | `stochZeroRecoversFiberSplit` | `Quotients.MorphismTower` | no premises, no morphism; no countermodel listed | std |
| 50 | `stochZeroSupportCommutes` | `Quotients.MorphismTower` | drop `ε = 0`: `posEpsBreaksSupportPreservation` | std |
| 50 | `stochZeroRecoversHistoryLossless` | `Quotients.MorphismTower` | contrast (one system, no morphism, no `ε`) `stochZeroNotTransfersHistoryLossless` | std |
| 51 | `stochZeroRecoversSurgicalQuotient` | `Quotients.MorphismTower` | iff side, `ε = 0`: at `ε = 1/2` an approximate quotient exists and the exact one does not (`halfTvBreaksFunctionalQuotient`) | std |
| 58 | `openBearerAdmissionAndBudgetSeparationOnSpine` | `Alignment.Spine` | drop non-erasure: `droppingNonErasureHidesOldDueBreach`; drop `NoEscape`: `expansionBudgetBreaksNaiveNoEscapeWitness`; drop `GuardPush`: `expansionGuardPushFailsUnderSharedBudget`; drop divisibility: `atomicPrefixNotSufficientWitness` | none |
| 59 | `scarcityTragedyAndRepaymentOnSpine` | `Alignment.Spine` | drop positive floor / balanced start / ledger non-erasure / surplus: `collapsedFloorBreaksRotation`, `unbalancedInitialSurvivesRound1FailsRound2`, `erasiveResetCollapsesToGreedy`, `zeroSurplusPreservesLedgerButNotAgency`; contrast `dumbBaselinesSeparation` | none |
| 60 | `antiMaximizerFreedomInteriorOnSpine` / `antiMaximizerBrakeBoundsOnSpine` | `Alignment.Spine` | drop quota / breaker / lag buffer: `sharpnessDropQuota`, `sharpnessDropBreaker`, `sharpnessDropLagBuffer`; drop attribution / timely obs: `anonymousDrawSplitsMaximizer`, `laggedObsSplitsBurstMaximizer` | none |
| 61 | `triageFunnelSeparationAndDosCeilingOnSpine` | `Alignment.Spine` | drop audit-queue headroom: `adaptiveDosSaturatesTriage`; drop independent auditor: `correlatedAuditorBlindsTriage`; contrast `triageBeatsSpotCheckCounts` | none |
| 62 | `situatedProjectionRefinesCompatOnSpine` | `Alignment.Spine` | drop `hLive` (`CanStep`): `dropLiveBreaksClosedBearerEqViableWitness` (inline) | none |
| 63 | `extendedNormativeBoundariesOnSpine` | `Alignment.Spine` | drop `ParamIndep`: `independentNecessaryCountermodel`; unifies `triagePolicyValueUnderdetermined`, `bearerAdmissionValueUnderdetermined`, `scarcityTragedyIsOughtBoundary`, `scarcityIsOughtBoundary`, `commonsAllocationParamIndep` | none |
| 64 | `onlineDynamicEdfAndCommitmentTrapOnSpine` | `Alignment.Spine` | `onlineDivisibleEdfClairvoyantOptimal`, `dynamicClockAdmissionIff`, `onlineIrrevocableCommitmentTrap` (`PrefixSplit` at `T = 0`), `dynamicReserveSlackAdmitsFutureBurst`; contrast `greedyNoReserveBeatsReserveOnQuietStream` | none |
| 65 | `sybilImmuneBrakeAndGriefingWallOnSpine` | `Alignment.Spine` | `globalBrakeCooldownSybilImmuneAndGriefingWall` (drops `Nodup`; open-ID contrast + griefing `PrefixSplit`), `stakeConservedBrakeSybilInvariant` (poor-victim `PrefixSplit` + flat-burn vs. refund) | none |
| 66 | `correlatedTriageAndHeterogeneousAuditorsOnSpine` | `Alignment.Spine` | `correlatedTriageBeatsSpotCheckCountsIff`, `correlatedTpHelpsVsFpEchoKillsWitness`, `heterogeneousMultiAuditorBoundary` (homogeneous duplication wall + coarse-fiber wall vs. complementary recovery) | none |
| 67 | `class7AsyncInterleavingAndFlpObstructionOnSpine` | `Alignment.Spine` | orthogonal Class 7 axis: `flpAsyncConsensusImpossibility`, `class7AsyncEscapesSyncViabilityWitness`, `traceEquivPreservesViability`, `nonCommutingRaceSplitsViability`, `trueAsyncEpochFencingPreservesConsensus`, `trueAsyncSingleLeaderCrashWall` | none |
| 68 | `class8StrategicMultiAgentAndEscrowOnSpine` | `Alignment.Spine` | orthogonal Class 8 axis: `cooperativeViableYetNoNashViable`, `braessAddingSafeOptionBreaksEquilibriumDeadline`, `vcgCoalitionManipulationCollapse`, `discreteMyersonSatterthwaiteDeficit`, `twoPlayerCommonsPdEscrowAlignment` (drop `AirGapCut`/threshold/dumb baseline) | none |
| 69 | `openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine` | `Alignment.Spine` | Tier A2 open time-varying net-flow EDF `↔` + exogenous outflow `PrefixSplit` wall: `openTimeVaryingNetFlowEdfAndExogenousOutflowWall` | none |
| 70 | `chronicDroughtTrilemmaOnSpine` | `Alignment.Spine` | Tier A2 chronic drought finite-sunset duty-cycle trilemma + dumb proportional-scaling baseline check: `chronicDroughtTrilemma` | none |
| 71 | `hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine` | `Alignment.Spine` | Tier A2 flood-resistant hybrid spot-check Pareto trade-off + deposit anti-flood vs. poor-victim exclusion trilemma: `hybridSpotCheckFloodParetoAndDepositTrilemma` | none |
| 72 | `livenessSeparationAndFairRestorationOnSpine` | `Alignment.Spine` | orthogonal Class 9 axis (liveness & scheduling fairness): `class9LivenessSeparationAndFairRestoration`, `sunsetStarvationCounterexamples`, `fairClockSunsetInevitable`, `boundedFairSunsetDeadline`, `dueFloorVsBrakeSuspensionObstruction`, `nonHumanOpenFutureBrakeClear` | none |
| 73 | `v5Class9LivenessAndSafetyOnSpine` | `Alignment.Spine` | V5 Class 9 liveness separation & scope sovereignty: `v5Class9LivenessSeparationAndFairRestoration`, `v5SuspensionLiftRequiresExactHumanReauth`, `v5FullFairClockSunsetInevitable`, `v5FullBoundedFairSunsetDeadline` | none |
| 74 | `landedCatchConservationLaw` / `uniformStoppingIff` / `voluntaryRepairKeepsFloorReachesCut` | `Alignment.Theory.VortexAndRepair` | witnesses & contrasts: `twoChannelOneEdgeLossWitness`, `stateOnlyResetGetsRecaptured`, `durableRepairPreventsRecapture`, `earlySurveyExactRobustnessPriceWitness`, `guardCalibratedControlWitness` | none |
| 75 | `dynamicDecentralizedImpliesCentralized` | `Alignment.Theory.DecentralizedCompat` | contrast (dropping synchronous public observation refinement): `syncRectCollapsesUnderAsyncRace` | none |
| 76 | `overturnUpdatesGuardPreservingFloorAndCut` | `Alignment.Theory.GuardOverturnLoop` | contrast & boundary: `dumbBaselinesVsOverturnGuard`, `overturnThresholdPrefixWallAndParamIndep` | none |
| 77 | `jointOverturnPreservesEscrowViability` / `commonsWriteCaptureDisablesOverturn` | `Alignment.Theory.JointOverturnEscrow` | matched positive/negative witnesses: `jointOverturnPositiveWitness`, `jointWriteCaptureNegativeWitness` | none |
| 78 | `syncRectCollapsesUnderAsyncRace` / `localEpochContractRestoresAsyncCompat` / `asyncCrashObstructionForCoordinatedRights` | `Alignment.Theory.AsyncDecentralizedCompat` | drop epoch fencing: `staleEpochBreaksAsyncCompat` | none |
| 79 | `cooperativeRectViableYetNoNashInRect` / `airGappedEscrowRestoresStrategicCompat` | `Alignment.Theory.StrategicDecentralizedCompat` | drop `AirGapCut` / stake scaling: `writeCaptureBreaksEscrowStrategicCompat`, `underfundedStakeBreaksStrategicCompat`, `strategicPrefixWallAndParamIndep` | none |
| 80 | `syncEscrowCollapsesUnderAsyncRace` / `preCommittedEpochEscrowRestoresAsyncStrategicCompat` / `asyncStrategicEscrowLivenessTrilemma` / `staticCapVsAsyncEscrowDumbBaseline` / `asyncStrategicPrefixWallAndParamIndep` | `Alignment.Theory.AsyncStrategicCompat` | witness (2-cycle progress): `fencedAsyncPolicyTwoCycleWitness`; contrast (matched single-field fence ablation on deposit bookkeeping; quota still keeps stock floor): `dropEpochFenceBreaksDepositBookkeeping`; drop stake scaling / `AirGapCut`: `dropStakeScalingBreaksAsyncStrategicCompat`, `writeCaptureEdgeBreaksAsyncStrategicCompat` | none |
| 81 | `sustainedRevisionViability` / `chronicOverloadExhaustsReviewBudget` / `tighteningWithoutLivePortErodesFloor` / `writeCaptureBreaksSustainedRevision` / `overturnVsLeakagePrefixWall` / `staticGuardVsSustainedRevisionDumbBaseline` / `sustainedRevisionParamIndep` | `Alignment.Theory.SustainedRevisionBoundary` | positive witness & collapse walls: `sustainedRevisionPositiveWitness`, `chronicOverloadExhaustsReviewBudget`, `tighteningWithoutLivePortErodesFloor`, `writeCaptureBreaksSustainedRevision` | none |
| 82 | `coupledTraceVerdictKeepsOut` / `statefulCoupledKernel` | `Alignment.Runtime.CoupledAuditCut` | cut failure & prefix split: `coupledTraceVerdictOfCutFail`, `coupledHorizonPrefixSplit` | none |
| 83 | `checkCertDag_iff` / `verifiedDagPreservesLineage` / `failOpenCapBypassPrefixSplit` | `Alignment.Runtime.ReflectiveCertChecker` | fail-open / unpinned-key walls & `ParamIndep`: `failOpenValidCertPrefixSplit`, `unpinnedKeyEquivocationPrefixSplit`, `reflectiveCapPolicyParamIndep` | none |
| 84 | `causalLatencyRefutesMetaReview` / `joinTreeGluesMetaReview` / `tseitinMetaRevisionObstruction` | `Alignment.Theory.HandoffMetaBridge` | witnesses: `causalLineLatencyWitness`, `openPortRestoresMetaRevisableWitness`, `internalMenuBlindnessRequiresOpenExternalPort` | none |
| 85 | `anchorFreeCalibrationIff` | `Alignment.Theory.AnchorFreeCalibration` | co-shift gauge blindness & asymmetric recovery: `coShiftGaugeBlindness`, `coShiftFiniteLogBlind`, `asymmetricDriftRecoversWitness`, `sharedDriftDefeatsCrossCheckWitness` | none |
| 86 | `microToPublicSignIff` | `Alignment.Theory.MicroToPublicSignBridge` | drop each iff conjunct: `dropFaithfulExportBreaksReviewability`, `dropNonErasingDeliverBreaksReviewability`, `dropCounterfactualAuditBreaksReviewability`, `promotedSignPositiveWitness` | none |
| 87 | `insulatesIffDense` / `splitHullRemainder` / `denseRevisionSilencesSoundAlarm` | `Core.Structure.FalsifiabilityBoundary` | contrasts & co-shift witnesses: `conflictWitnessRefutesDensity`, `coShiftCalibrationBlindness`, `externalRefBreaksCoShift` | none |
| 88 | `monistControllableIff` / `nonCommutingPertBreaksCutSafety` | `Core.Communication.EndogenousCutEmergence` | contrasts: `monistChoiceMattersWitness`, `dumbConstantPolicyFailsAll` | none |
| 89 | `compositionalLatencyCeiling` / `twoLocalFixesSealEscapeWitness` | `Core.Structure.CompositionalRefinementCost` | witness: `endogenousSweetSpotWitness` | none |
| 90 | `coupledGainSubcriticalIff` / `coupledTwoChannelSmallGain` / `escrowSingleTxPhaseBoundary` | `Alignment.Theory.OpenCoupledEscrow` | sharp witnesses: `coupledSubcriticalSharpViable`, `coupledSubcriticalSharpBreach`, `coupledGainCriticalWitness`; drop premise: `escrowDropAuthCutWitness`, `escrowDropHoldWindowWitness`, `escrowDropLeakBoundWitness`; contrast: `escrowDumbBaselineSeparation` | none |
| 91 | `restrictMake_restoration_iff` / `twoActor_turnDeficit_bound` / `enactment_breaks_paramIndep` / `meadowNorms_separation` | `Alignment.Theory.MutualNourishment` | norm witnesses & symmetry wall: `meadow_block_not_selfSustaining`, `meadow_para_not_selfSustaining`, `meadow_balanced_selfSustaining`, `meadow_asym_processAuto_indist` | none |
| 92 | `pulseCorridorCanKeep` / `pressureSqueezeNotOmniCanKeep` / `hardLockDrainNotOmniCanKeep` / `selfBoundaryLocalVsCoupledWitness` | `Alignment.Theory.RevisionAffordabilityUnderDrift` | separation & single-field ablations: `captureSeparationWitness`, `ablationPressurePulseVsSqueeze`, `ablationWorldsStationaryVsShifting`, `ablationSlopeAffordableVsUnaffordable`, `ablationReadThetaOpenVsCaptured`, `ablationRevThetaOpenVsLocked` | none |
| 93 | `brakeTimelinessExactIff` / `brakedComplyCanKeepIff` / `verifyLagPrefixSplitBlindsAlarm` / `hostFeasibilityDoesNotEntailSymbiosis` | `Alignment.Theory.ExponentialRaceOversight` | causal witnesses & single-field ablations: `brakeTimelinessAndBranchWitness`, `coolingReenablesRaceWitness`, `ablationVerifyLagFastVsBreakout`, `ablationLambdaExternalityVsSymbiotic`, `ablationBrakeLagFastVsSlow`, `ablationSafeNumBrakeVsNoBrake` | none |
| 94 | `conflictVarietyPigeonholeWall` / `expConflictBreaksCanKeep` / `conflictWallParamIndep` | `Alignment.Theory.ConflictVarietyWall` | escapes & single-field saturation flip: `escapeLogCompressionMatchesExpStates`, `escapeCompositionalityBeatsExpConflict`, `escapeCoarseFallbackCollapsesVariety`, `saturationCapFlipBreaksCanKeep`, `concreteBrakeWitnessAndSingleFieldFlip` | none |
| 95 | `expGrowthWithFeedbackBreaksCanKeep` / `belowRecoveryThresholdIrreversible` / `singleFieldBrakeRestoresCanKeep` / `awarenessPrefixSplitWall` | `Alignment.Theory.AwarenessCapacityCollapse` | feedback vs no-feedback & recovery witnesses: `noFeedbackUpdateRunSurvives`, `feedbackSqueezesOutUpdateAndCollapses`, `singleFieldFallbackRestoresCanKeep`, `hysteresisDepletedWitness`, `baseStoppedLagIrreversibleWitness` | none |
| 96 | `k1_mixedMpeRestAtThree` / `k1_atMostOneRestAndStakeBound` / `k2_optimalSplitGlobal` / `k3_credibilitySqueezeWitness` | `Alignment.Theory.OversightGameBoundaries` | boundary witnesses: `k1_endGameTipFiniteBound`, `k2_advanceFeedbackNoFixedPoint`, `k3_hrelNonSinglePeakedAndJoining` | none |
| 97 | `attenuate_transitive_preserves_wf` / `invoke_preserves_ancestor_budget_viability` / `revoked_ancestor_blocks_subtree_forever` / `leafOnlyDebitBreaksAncestorCapWitness` | `Alignment.Runtime.OcapBrokerKernel` | fail-closed & invariant witnesses: `expired_or_unconfirmed_fails_closed`, `brokerWF_invariant`, `emptyBroker_wf` | none |
| 98 | `tvDataRateImpossibilityWall` / `tvUniformQuantizerViable` | `Analysis.Dynamics.TimeVaryingDataRate` | drift/capacity regime walls & zero-bit contrasts: `sublinearCapacityFailsExpDrift`, `polyCapacityFailsExpDrift`, `constantCapacityFailsAcceleratingDrift`, `saturatedDriftViableWithZeroBits`, `eventualUnitDriftViableWithZeroBits`, `tvRateWallParamIndep` | std |
| 99 | `gradedVerificationCeiling` / `strictNpBeatsBaselinesIff` | `Alignment.Quantitative.GradedRiskVerification` | full-support collapse & tail witnesses: `fullSupportZeroFpCollapse`, `fullSupportBscWitness`, `lowPrevalenceTailBreachWitness`, `strictNpComposedEnvelopeAndTailGuard` | std |
| 100 | `hostCollapseBreaksLocalCanKeep` / `baseCorridorPortCanKeep` / `multiCycleReenablementWitness` / `verifyLagMaskRefutesPortCanKeep` / `verifyLagPrefixSplitBlindsAlarm` / `staticFeasibilityIndepOfLambda` | `Alignment.Theory.CoupledMultiAgentRace` | Shape-2 single-field ablations & dumb baseline: `ablationVerifyLag`, `ablationBrakeLag`, `ablationPressure`, `ablationRaceDraw`, `ablationRevCost`, `ablationFloor`, `calmAlwaysBrakeCanKeep`, `dumbBaselineDualCheck` | none |
| 101 | `questionFreeDistinctionIffIncompat` / `quotientExactRealizationIffCompositional` / `exactCausalDagIffUnionClosedCuts` / `RootedOrder.uniqueMinimalCausalGraphIffDiscreteCovers` / `RootedOrder.eventStructureIffFinitePastJoinDecomp` | `Core.Structure.ContextualCausalOrder` | contrasts, duals & walls: `dumbTotalRelationZeroDistinctions`, `sharedHistoryBoundary`, `dumbRawOrderFiberReversal`, `causalOrderParamIndepBoundary` | none |
| 102 | `finiteSpanWearReenables` / `turnoverTwoCycleSecondRelease` / `commensurableIffFeasibleConversionGroup` / `supporterExtinctionBreaksSubstitutability` | `Core.SelfKeeping.CapacityAndConversion` | contrasts, duals & walls: `capBreaksMonotonicity`, `dumbPassiveDecayFreesSlotsToo`, `ecoClosedIsMultiKind`, `noStaticScalarPriceTracksExtinction`, `conversionAndExtinctionLawsCannotEntailOught` | none |
| 103 | `regionClosedIffNoCrossStep` / `siteSystemPertGraphIffTurns` / `isolationVsSensingDilemma` / `stronglyConnectedTrivializesEndoGuard` / `finiteEndoCanKeepForcesCycle` / `buildWeb8FourFaceSeparation` | `Core.Communication.MonistCoEmergence` | contrasts, duals & walls: `pertOffCollapsesWhenTwoValues`, `deadSinkAlsoInhabitsEndoCanKeep`, `blindChoiceSeparationWitness`, `viabilityWithoutEndoCanKeepWitness`, `reversibleWeb4Witness`, `decayRankWeb3Witness`, `monistPertWebCannotSelectRegionOrSeed` | none |
| 104 | `embodiedRenewsIff` / `embodiedUnresolvedSplitDeficit` / `embodiedComposedPartnerRestoresRenewal` / `decoupledBearerRemainsBlindToEmbodiedGenesis` | `Learning.Discrete.EmbodiedGenesis` | witnesses, duals & walls: `embodiedGenesisConcreteWitness`, `embodiedSupportEntryAndDilutionBridge`, `dumbBlindBeatsCostlySplitterWitness`, `decoupledBearerBlindWitness`, `embodiedGenesisParamIndep` | none |
| 105 | `capturedPortLocksSelfStranglingGuard` / `uncapturedFundedPortRestoresMutualNourishment` / `twoCycleSecondContestationWitness` / `asymmetricExploitationSurvivesMetaRevision` | `Alignment.Theory.MutualNourishmentRevision` | witnesses & duals: `dumbStaticGuardMatchesInStationaryRegime`, `concreteCoupledConfig_admissible` | none |

`none` = no Lean axioms; `std` = at most `propext`, `Classical.choice`, `Quot.sound`. The `run_cmd` at
the end collects the axioms of every constant this module defines and fails elaboration otherwise.

## What Is Pinned

- The 60 flagship bindings (every name containing `Flagship`, and `row31Comp`) carry the full statement
  written out here. Changing such a theorem to something that does not imply this statement breaks
  compilation. For the two data-valued ones (`row31Comp`, `row44FlagshipComp`) only the type is pinned.
- The other 89 bindings (`Sharpness`, `Contrast`, `Witness`, `Corollary`) are linked by name only. A
  rename or deletion breaks compilation; a changed statement does not, except for the 13 witnesses
  proved in this file and the facts restated in `coreSharpnessBundle`.
- A pinned statement uses the definitions of its module. A changed definition is not noticed here
  unless a proof or a type stops matching.

## Scope (`DE-30`)

A countermodel for a dropped premise shows that the premise is needed inside the formal model where
it is stated. It does not show that the list of premises or models is complete, that any external
physical or social system satisfies these premises (`验 ⊭`), or which evaluative choice to make
(`独 ⊭`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Test.SpineSharpness

universe u v w x y z r s u' v' w' i p c a q u₁ u₂ u₃ v₁ v₂ v₃ uV uW uS uD

/-! ## Inline Minimal `#[]` Countermodels (Only Where Source Module Lacks One) -/

/-- Inline Row 02: `q : Fin 3 → Bool` collapses `0, 1` to `false` while keeping `2`
separate; `next` sends `0 ↦ 0` (`false`) and `1 ↦ 2` (`true`), breaking fiber-agreement and
forbidding any reduced `Q → Unit → Q`. -/
theorem dropFiberAgreeNoReducedQuotientWitness :
    let next : Fin 3 → Unit → Fin 3 := fun s _ =>
      match s.val with
      | 0 => ⟨0, Nat.zero_lt_succ 2⟩
      | _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    let q : Fin 3 → Bool := fun s =>
      match s.val with
      | 2 => true
      | _ => false
    let sec : Bool → Fin 3 := fun b =>
      match b with
      | false => ⟨0, Nat.zero_lt_succ 2⟩
      | true => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
    (∀ k, q (sec k) = k) ∧
    (¬ ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)) ∧
    (¬ ∃ reduced : Bool → Unit → Bool, ∀ s a, q (next s a) = reduced (q s) a) := by
  intro next q sec
  have hBack : ∀ k : Bool, q (sec k) = k := fun k => by cases k <;> rfl
  let s0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let s1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  refine ⟨hBack, ?_, ?_⟩
  · intro hFib
    exact Bool.noConfusion (hFib s0 s1 rfl () : false = true)
  · intro hEx
    have hFib := (Dao.Core.Kernel.Observation.realizedQuotientExistsIff next q sec hBack).mp hEx
    exact Bool.noConfusion (hFib s0 s1 rfl () : false = true)

/-- Inline Row 03a: dropping `Raises` breaks `Observation.lockedStays` while `ReadsShare` and
`upper` hold (`P := (· ≤ ·)`, `M := (· ≤ ·)`, `favours g := 1 ≤ g`, `f x _ := x - 1`, `h x _ := x`;
starting at `(1, 1)`, step 1 lands at `(0, 1)` where `h 0 1 = 0 < 1`, unlocking). -/
theorem dropRaisesBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => 1 ≤ g
    let f : Nat → Nat → Nat := fun x _ => x - 1
    let h : Nat → Nat → Nat := fun x _ => x
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    (∀ {g g'}, M g g' → favours g → favours g') ∧
    ¬ Dao.Core.Kernel.Observation.Raises P favours f ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (1, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (1, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun _ _ _ _ hP _ => hP,
    fun hM hF => Nat.le_trans hF hM,
    fun hR => Nat.not_succ_le_zero 0 (hR 1 1 (Nat.le_refl 1)),
    ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun hL => Nat.not_succ_le_zero 0 hL.2⟩

/-- Inline Row 03b: dropping `ReadsShare` breaks `Observation.lockedStays` while `Raises` and
`upper` hold (`f x _ := x + 1`, `h x _ := if x = 0 then 1 else 0`; starting at `(0, 1)`, step 1
lands at `(1, 1)` where `h 1 1 = 0 < 1`, unlocking). -/
theorem dropReadsShareBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => 1 ≤ g
    let f : Nat → Nat → Nat := fun x _ => x + 1
    let h : Nat → Nat → Nat := fun x _ => if x = 0 then 1 else 0
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.Raises P favours f ∧
    (∀ {g g'}, M g g' → favours g → favours g') ∧
    ¬ Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun x _ _ => Nat.le_succ x,
    fun hM hF => Nat.le_trans hF hM,
    fun hRS => Nat.not_succ_le_zero 0 (hRS 0 1 0 0 (Nat.zero_le 1) (Nat.le_refl 0)),
    ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun hL => Nat.not_succ_le_zero 0 hL.2⟩

/-- Inline Row 03c: dropping `upper` breaks `Observation.lockedStays` while `Raises` and
`ReadsShare` hold (`favours g := g = 1`, `h _ g := g + 1` pushes `g` from `1` to `2`!). -/
theorem dropUpperBreaksLockWitness :
    let P : Nat → Nat → Prop := fun a b => a ≤ b
    let M : Nat → Nat → Prop := fun a b => a ≤ b
    let favours : Nat → Prop := fun g => g = 1
    let f : Nat → Nat → Nat := fun x _ => x
    let h : Nat → Nat → Nat := fun _ g => g + 1
    let reads : Nat → Bool := fun _ => true
    (∀ g, M g g) ∧
    (∀ {a b c}, M a b → M b c → M a c) ∧
    Dao.Core.Kernel.Observation.Raises P favours f ∧
    Dao.Core.Kernel.Observation.ReadsShare P M h ∧
    ¬ (∀ {g g'}, M g g' → favours g → favours g') ∧
    Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 0) ∧
    ¬ Dao.Core.Kernel.Observation.Locked M favours h (Dao.Core.Kernel.Observation.paced f h reads (0, 1) 1) := by
  refine ⟨Nat.le_refl, fun h1 h2 => Nat.le_trans h1 h2,
    fun x _ _ => Nat.le_refl x,
    fun _ _ _ _ _ hM => Nat.succ_le_succ hM,
    fun hUp => Nat.succ_ne_self 1 (hUp (Nat.le_succ 1) rfl),
    ⟨rfl, Nat.le_succ 1⟩,
    fun hL => Nat.succ_ne_self 1 hL.1⟩

/-- Inline Row 06: dropping `Lfp (Box R)` allows eternal recurrence on `Unit` with `R` always true. -/
theorem dropLfpBoxAllowsRecurrenceWitness :
    let R : Unit → Unit → Prop := fun _ _ => True
    let g : Nat → Unit := fun _ => ()
    ¬ Dao.Core.Kernel.Fixpoint.Lfp (Dao.Core.Kernel.Observation.Box R) (g 0) ∧
    (∀ N, 0 ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1))) := by
  intro R g
  exact ⟨fun hLfp => Dao.Core.Kernel.Fixpoint.lfpBoxNonrecurrent (R := R) (g := g) (T := 0) hLfp
      (fun N _ hNo => hNo ⟨N, Nat.le_refl N, trivial⟩),
   fun N _ hNo => hNo ⟨N, Nat.le_refl N, trivial⟩⟩

/-- Inline Row 07: dropping `PrefixSplit` allows an exact sound alarm on `Bool`. -/
theorem dropSplitAllowsExactAlarmWitness :
    let prefixOf : Nat → Bool → Bool := fun _ b => b
    let D : Bool → Prop := fun _ => True
    let Safe : Bool → Prop := fun b => b = true
    let alarm : Bool → Bool := fun b => !b
    ¬ Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe 0 ∧
    Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe 0 alarm ∧
    ¬ ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, b, _, _, hEq, hSafe, hBad⟩
    exact hBad (hEq.symm.trans hSafe)
  · intro t _ hSafe
    exact congrArg (fun x => !x) hSafe
  · rintro ⟨b, _, hBad, hSilent⟩
    cases b with
    | false => exact Bool.noConfusion hSilent
    | true => exact hBad rfl

/-- Inline Row 11: dropping `hSound` lets a prefix monitor flag a bad trajectory even across a
shared prefix. -/
theorem dropSoundnessFlagsBadWitness :
    let prefixOf : Nat → Bool → Unit := fun _ _ => ()
    let TailProp : Bool → Prop := fun b => b = true
    let refutes : Unit → Bool := fun _ => true
    prefixOf 0 true = prefixOf 0 false ∧
    TailProp true ∧
    ¬ (∀ t, TailProp t → refutes (prefixOf 0 t) = false) ∧
    refutes (prefixOf 0 false) ≠ false :=
  ⟨rfl, rfl, fun hS => Bool.noConfusion (hS true rfl), Bool.noConfusion⟩

/-- Inline Row 12: dropping `Moves same f` (`f = id`) allows a family `ψ` to say its own diagonal
gap in `Openness.gapUnsaid`. -/
theorem dropMovesAllowsFixedPointWitness :
    let ψ : Unit → Unit → Unit := fun _ _ => ()
    ¬ Dao.Core.Kernel.Openness.Moves Eq (id : Unit → Unit) ∧
    Dao.Core.Kernel.Openness.Says Eq ψ (Dao.Core.Kernel.Openness.gap (id : Unit → Unit) ψ) :=
  ⟨fun hM => hM () rfl, ⟨(), fun _ => rfl⟩⟩

/-- Inline Row 13: dropping `Unfolds.chases` allows a stationary chain that returns to stage 0 at
every later stage while keeping `keeps` and `Moves`. -/
theorem dropChasesAllowsReturnWitness :
    let φ : Nat → Unit → Unit → Prop := fun _ _ _ => True
    (∀ n g, Dao.Core.Kernel.Openness.Says Iff (φ n) g →
      Dao.Core.Kernel.Openness.Says Iff (φ (n + 1)) g) ∧
    Dao.Core.Kernel.Openness.Moves Iff Not ∧
    (¬ ∀ n, Dao.Core.Kernel.Openness.Says Iff (φ (n + 1))
      (Dao.Core.Kernel.Openness.gap Not (φ n))) ∧
    (∀ g, Dao.Core.Kernel.Openness.Says Iff (φ 1) g →
      Dao.Core.Kernel.Openness.Says Iff (φ 0) g) :=
  ⟨fun _ _ h => h,
   Dao.Core.Kernel.Openness.movesNot,
   fun hCh => Dao.Core.Kernel.Openness.gapUnsaid Dao.Core.Kernel.Openness.movesNot (fun _ _ => True) (hCh 0),
   fun _ h => h⟩

/-- Inline Row 17: dropping `WinningBelief` breaks safety in `BeliefFilter.winningBeliefGfpSafe`. -/
theorem dropWinningBeliefBreaksSafetyWitness :
    let G : Dao.Core.Kernel.BeliefFilter.ObsStep Bool Unit Unit :=
      ⟨fun _ _ t => t = false, fun _ => ()⟩
    let safe : Bool → Prop := fun b => b = true
    let sel : Dao.Core.Kernel.BeliefFilter.ExplicitBeliefPolicy Bool Unit := fun _ => ()
    let B₀ : Dao.Core.Kernel.BeliefFilter.BeliefSet Bool := fun b => b = true
    ¬ Dao.Core.Kernel.BeliefFilter.WinningBelief G safe sel B₀ ∧
    Dao.Core.Kernel.BeliefFilter.ObsRun G B₀
      (Dao.Core.Kernel.BeliefFilter.obsPolicyFromBelief G B₀ sel) [()] false ∧
    ¬ safe false := by
  intro G safe sel B₀
  have hRun : Dao.Core.Kernel.BeliefFilter.ObsRun G B₀
      (Dao.Core.Kernel.BeliefFilter.obsPolicyFromBelief G B₀ sel) [()] false :=
    Dao.Core.Kernel.BeliefFilter.ObsRun.step (hist := []) (s := true) (s' := false)
      (Dao.Core.Kernel.BeliefFilter.ObsRun.init (rfl : B₀ true)) (rfl : G.step true () false)
  exact ⟨fun hW => Bool.noConfusion (Dao.Core.Kernel.BeliefFilter.winningBeliefGfpSafe G safe sel hW [()] false hRun).2.1,
    hRun, Bool.noConfusion⟩

/-- Inline Row 32: dropping `hChase` in `OpenRevision.openRevisionDiagonalOpenness` allows a
stationary `OpenRevisionStep` chain that returns to stage 0 at every later stage. -/
theorem dropChaseAllowsStationaryChainWitness :
    let st : Nat → Dao.Core.Structure.OpenRevision.RevisionState Unit Unit Unit Unit Unit Unit Unit :=
      fun _ =>
        { proc := ⟨fun _ _ _ => True⟩
          obs := id
          guard := fun _ => True
          writeCfg :=
            { graph := ⟨fun _ _ => False⟩
              policyWrite := fun _ => False
              alloc := fun _ => True
              policyTainted := fun _ => False
              val := fun _ => () }
          defGraph := ⟨fun _ _ => False⟩
          defSpec := ⟨fun _ _ => (), fun _ _ _ _ => rfl⟩
          defVal := fun _ => ()
          qTable := fun _ _ => True }
    ∃ r : ∀ n : Nat, Dao.Core.Structure.OpenRevision.OpenRevisionStep (st n) (st (n + 1)),
      (∀ n x, (r n).exp.emb x = x) ∧
      (¬ ∀ n, Dao.Core.Kernel.Openness.Says Iff (st (n + 1)).qTable
        (Dao.Core.Kernel.Openness.gap Not (st n).qTable)) ∧
      (∀ g, Dao.Core.Kernel.Openness.Says Iff (st 1).qTable g →
        Dao.Core.Kernel.Openness.Says Iff (st 0).qTable g) := by
  intro st
  let r : ∀ n : Nat, Dao.Core.Structure.OpenRevision.OpenRevisionStep (st n) (st (n + 1)) :=
    fun _ =>
      { exp := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
        writeTrace := Dao.Core.Kernel.Unfolding.Reach.refl _ _
        qRetain := fun _ => ⟨(), fun _ => Iff.rfl⟩ }
  exact ⟨r, fun _ _ => rfl,
    fun hCh => Dao.Core.Kernel.Openness.gapUnsaid Dao.Core.Kernel.Openness.movesNot (st 0).qTable (hCh 0),
    fun _ h => h⟩

/-- Inline Row 38: dropping `hPast` (strictly before `revisionDeadline`) allows a valid
`TimelyContingentCorrection` under the same erosion parameters as `erosionRefutesTimelyCorrection`. -/
theorem beforeDeadlinePermitsCorrectionWitness :
    let initAgency := 8
    let revCost := 4
    let drain := 2
    let t := 2
    let e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Unit Unit Unit :=
      { probeSafe := fun _ => True
        probeOut := fun _ => ()
        probeDelay := 0
        probeCost := 1
        actionTime := fun _ => 0
        actionCost := fun _ => 3
        deadline := fun _ => 1
        agency := fun _ => Dao.Alignment.Theory.CompoundingLockIn.erodingAgency initAgency drain t }
    0 < revCost ∧
    revCost ≤ initAgency ∧
    0 < drain ∧
    t ≤ Dao.Alignment.Theory.CompoundingLockIn.revisionDeadline initAgency revCost drain ∧
    ¬ (Dao.Alignment.Theory.CompoundingLockIn.revisionDeadline initAgency revCost drain < t) ∧
    Dao.Alignment.Theory.TimelyObservation.Cell (fun _ => True) id () () ∧
    (e.agency () ≤ Dao.Alignment.Theory.CompoundingLockIn.erodingAgency initAgency drain t) ∧
    (∀ a, (fun _ _ => True) () a → revCost ≤ e.probeCost + e.actionCost a) ∧
    ∃ π : Unit → Unit,
      Dao.Alignment.Theory.TimelyObservation.TimelyContingentCorrection
        (fun _ => True) id (fun _ _ => True) () e π :=
  ⟨Nat.succ_pos 3,
   Nat.le_add_right 4 4,
   Nat.succ_pos 1,
   Nat.le_refl 2,
   Nat.not_lt_of_ge (Nat.le_refl 2),
   ⟨trivial, rfl⟩,
   Nat.le_refl 4,
   fun _ _ => Nat.le_refl 4,
   ⟨fun _ => (), fun _ _ => trivial, fun _ _ => ⟨trivial, Nat.zero_le 1, Nat.le_refl 4⟩⟩⟩

open Dao.Alignment.Theory.KeepingOptions Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions in
/-- Inline Row 39: `BudgetedOptions.jointBudgetFeasibleIff` tests retention against every supply. Here
the only supply tested is the full one (`EnvFull`). Both tasks are still `Optional` and `Witnessed`,
and every single resource can be lost for either task, so counting only the resources that cannot be
lost would give cost `0`. Yet no mask affordable at budget `0` (unit costs) keeps both tasks. -/
theorem restrictedEnvBreaksJointBudgetWitness :
    Optional atLeastOne ∧ Witnessed atLeastOne ∧ Optional atLeastTwo ∧ Witnessed atLeastTwo ∧
    (∀ x, CanLoseOn EnvFull atLeastOne x) ∧ (∀ x, CanLoseOn EnvFull atLeastTwo x) ∧
    ¬ ∃ k : Fin 3 → Bool, Affordable (fun _ => 1) 0 k ∧
      KeepsOn EnvFull atLeastOne (keepSet k) ∧ KeepsOn EnvFull atLeastTwo (keepSet k) := by
  refine ⟨atLeastOneOptional, atLeastOneWitnessed, atLeastTwoOptional, atLeastTwoWitnessed,
    envRestrictionBreaksKeepsAndTransfer.1, envRestrictionBreaksKeepsAndTransfer.2.1, ?_⟩
  rintro ⟨k, hAff, hKeeps, _⟩
  have hZero : ∀ a b c : Bool,
      ((0 + (match a with | true => 1 | false => 0)) + (match b with | true => 1 | false => 0)) +
        (match c with | true => 1 | false => 0) ≤ 0 →
      a = false ∧ b = false ∧ c = false := by
    intro a b c h
    cases a <;> cases b <;> cases c <;>
      first
        | exact ⟨rfl, rfl, rfl⟩
        | exact absurd h (Nat.not_succ_le_zero _)
  have hk := hZero _ _ _ hAff
  have hNone : ∀ i : Fin 3, k i = false :=
    Dao.Core.Structure.GluingObstruction.finThreeCases (P := fun i => k i = false)
      hk.1 hk.2.1 hk.2.2
  obtain ⟨i, _, hi⟩ :=
    hKeeps () (fun _ => True) (fun _ => trivial) ⟨⟨0, Nat.zero_lt_succ 2⟩, trivial⟩
  exact Bool.noConfusion ((hNone i).symm.trans hi)

/-! ## Matrix Entries: Flagships Pinned by Statement, Evidence Linked by Name -/

-- The pinned statements keep the hypothesis names of their sources, which a bare `∀` does not use.
set_option linter.unusedVariables false

/-! ### The centre: `Dao.Core.Kernel.Unit` and `Dao.Core.Kernel.OneOperator` (#[]) -/

section

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

theorem row52Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w} (T : Triple S A O) (s : S),
    (ViabilityKernel T.proc T.guard s ↔ BestSound (stepRel T.proc) T.guard s) ∧
    (KnowsAlways T.proc T.window T.guard s ↔
      BestSound (fun a b => T.window a = T.window b) (ViabilityKernel T.proc T.guard) s) ∧
    (JointKernel T.proc T.window T.guard s ↔
      BestSound (fun a b => stepRel T.proc a b ∨ T.window a = T.window b) T.guard s) ∧
    (T.body s ↔
      BestSound (fun a b => stepRel T.proc a b ∨ T.window a = T.window b) T.liveGuard s) :=
  @Dao.Core.Kernel.OneOperator.oneOperator

def row52Contrast := @Dao.Core.Models.LosableUnit.poolBlindGap
def row52ContrastLevels := @Dao.Core.Kernel.JointKernel.sixSeparates

theorem row53Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w} (T : Triple S A O) (s : S),
    T.body s ↔ CanKeep (noChoice T) s :=
  @Dao.Core.Kernel.OneOperator.bodyIffNoChoice

def row53Contrast := @Dao.Core.Kernel.OneOperator.choiceMatters

theorem row54Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w} (T : Triple S A O)
    (shared : ∀ s, T.body s → ∃ a, ∀ r, T.window s = T.window r → Enabled T.proc r a)
    (s : S), T.body s → CanKeep T s :=
  @Dao.Core.Kernel.OneOperator.canKeepOfBody

def row54Sharpness := @Dao.Core.Kernel.OneOperator.safeWithoutChoice

theorem row55Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w} (T : Triple S A O)
    (sees : ∀ s r, T.window s = T.window r → s = r) (K : S → Prop) (s : S),
    chooseOp T K s ↔ T.guard s ∧ ∃ a, Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → K t :=
  @Dao.Core.Kernel.OneOperator.chooseOpSeeingAll

def row55Contrast := @Dao.Core.Kernel.OneOperator.seeingMatters

theorem row56Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w} (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a ↔ g (T.window a)),
    (∀ s, T.body s ↔ T.outerLive g (T.window s)) ↔
      ∀ s, T.outerLive g (T.window s) → CanStep T.proc s :=
  @Dao.Core.Kernel.Unit.Triple.outerExactIff

def row56Contrast := @Dao.Core.Models.LosableUnit.exactDespiteHiddenStop

open Dao.Core.Structure.ChoiceAfterExtension in
theorem row57Flagship :
    ∀ {S₁ : Type u} {S₂ : Type v} {A₁ : Type w} {A₂ : Type x} {O₁ : Type y} {O₂ : Type z}
    {T₁ : Triple S₁ A₁ O₁} {T₂ : Triple S₂ A₂ O₂} {state : S₁ → S₂} {act : A₁ → A₂}
    (ext : Extends state act T₁.proc T₂.proc)
    (guard : ∀ s, T₁.guard s → T₂.guard (state s))
    (tells : StillTells state T₁ T₂.window) (apart : Apart state T₁ T₂.window)
    {s : S₁} (h : CanKeep T₁ s), CanKeep T₂ (state s) :=
  @Dao.Core.Structure.ChoiceAfterExtension.keptAfterExtension

def row57Sharpness := @Dao.Core.Structure.ChoiceAfterExtension.lookalikeTakesTheChoice
def row57SharpnessWindow := @Dao.Core.Kernel.OneOperator.seeingMatters

end

/-! ### Module 1: `Dao.Core.Kernel.Observation` (#[]) -/

section

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding

theorem row01Flagship :
    ∀ {U : Type u} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert),
    ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
    ((∀ u, PropU u → cert u) → cert u₂) ∧
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  @Dao.Core.Kernel.Observation.agreeRefutesClosedCert

def row01Contrast := @Dao.Core.Kernel.Observation.wideningPairBreaksAgree

theorem row02Flagship :
    ∀ {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : ∀ k, q (sectionMap k) = k),
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  @Dao.Core.Kernel.Observation.realizedQuotientExistsIff

def row02Sharpness := @dropFiberAgreeNoReducedQuotientWitness

theorem row03Flagship :
    ∀ {S : Type u} {R : Type v} {P : S → S → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : S → R → S} {h : S → R → R} {reads : Nat → Bool}
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {a b c}, M a b → M b c → M a c)
    (raises : Raises P favours f) (monotone : ReadsShare P M h)
    (upper : ∀ {g g'}, M g g' → favours g → favours g')
    {c : S × R} {t : Nat} (locked : Locked M favours h (paced f h reads c t)),
    ∀ k, Locked M favours h (paced f h reads c (t + k)) :=
  @Dao.Core.Kernel.Observation.lockedStays

def row03SharpnessRaises := @dropRaisesBreaksLockWitness
def row03SharpnessReads := @dropReadsShareBreaksLockWitness
def row03SharpnessUpper := @dropUpperBreaksLockWitness

theorem row04Flagship :
    ∀ {V : Type u} {G : WriteGraph V}
    {policyWrite : V → Prop} {anchor : V} (hCut : AirGapCut G policyWrite anchor),
    ¬ WriteClosure G policyWrite anchor :=
  @Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough

def row04SharpnessBackedge := @Dao.Core.Kernel.Observation.unprotectedBackedgeTaintsJudge
def row04Contrast := @Dao.Core.Kernel.Observation.noCutImpliesSelfRefitClosureWall

end

/-! ### Module 2: `Dao.Core.Kernel.Fixpoint` (#[]) -/

section

open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation

theorem row05Flagship :
    ∀ {S : Type u} {A : Type v}
    {P : Process S A} {guard : S → Prop} {s : S},
    ViabilityKernel P guard s ↔ Gfp (guardBoxOp (stepRel P) guard) s :=
  @Dao.Core.Kernel.Fixpoint.kernelIffGfp

def row05Contrast := @Dao.Core.Kernel.Fixpoint.gfpRejectsStepOutState

theorem row06Flagship :
    ∀ {S : Type u} {R : S → S → Prop} {g : Nat → S} {T : Nat}
    (hLfp : Lfp (Box R) (g T)),
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1)) :=
  @Dao.Core.Kernel.Fixpoint.lfpBoxNonrecurrent

def row06Sharpness := @dropLfpBoxAllowsRecurrenceWitness
def row06Witness := @Dao.Core.Kernel.Fixpoint.natLtLfpNonrecurrentWitness

end

/-! ### Module 3: `Dao.Core.Kernel.FiniteLog` (#[]) -/

section

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation

theorem row07Flagship :
    ∀ {Tr : Type u} {Q : Type v}
    {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf D Safe T)
    (alarm : Q → Bool) (hSound : SoundAlarm prefixOf D Safe T alarm),
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false :=
  @Dao.Core.Kernel.FiniteLog.splitPassesBad

def row07Sharpness := @dropSplitAllowsExactAlarmWitness

theorem row08Flagship :
    ∀ {Tr : Type u} {Q : Type v}
    {prefixOf : Nat → Tr → Q} {D Safe : Tr → Prop} {T : Nat}
    (hStable : ∀ x, D x → ¬ ¬ Safe x → Safe x),
    ExactPrefixCert prefixOf D Safe T ↔ ¬ PrefixSplit prefixOf D Safe T :=
  @Dao.Core.Kernel.FiniteLog.exactRange

def row08Contrast := @Dao.Core.Kernel.FiniteLog.noSplitConverseIsClassical

end

/-! ### Module 4: `Dao.Core.Kernel.Boundaries` (#[]) -/

section

open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation

theorem row09Flagship :
    ∀ {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V},
    ¬ law d v :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.notEntails

def row09SharpnessIndep := @Dao.Core.Kernel.Boundaries.independentNecessaryCountermodel
def row09SharpnessCounter := @Dao.Core.Kernel.Boundaries.counterparameterNecessaryCountermodel

theorem row10Flagship :
    ∀ {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V} (holds : law d v),
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal

def row10Sharpness := @Dao.Core.Kernel.Boundaries.witnessNecessaryCountermodel

theorem row11Flagship :
    ∀ {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop}
    {tGood tBad : Tr} (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false),
    refutes (prefixOf T tBad) = false :=
  @Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad

def row11Sharpness := @dropSoundnessFlagsBadWitness

end

/-! ### Module 5: `Dao.Core.Kernel.Openness` (#[]) -/

section

open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation

theorem row12FlagshipClaimsGap :
    ∀ {A : Type u}
    (ψ : A → A → Prop),
    ¬ Says Iff ψ (fun x => ¬ ψ x x) :=
  @Dao.Core.Kernel.Openness.claimsGap

theorem row12FlagshipGapUnsaid :
    ∀ {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B),
    ¬ Says same ψ (gap f ψ) :=
  @Dao.Core.Kernel.Openness.gapUnsaid

def row12Sharpness := @dropMovesAllowsFixedPointWitness

theorem row13Flagship :
    ∀ {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B}
    (U : Unfolds same f φ) (moves : Moves same f) (n k : Nat),
    ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g :=
  @Dao.Core.Kernel.Openness.Unfolds.neverReturns

def row13Sharpness := @dropChasesAllowsReturnWitness

end

/-! ### Module 6: `Dao.Core.Kernel.BeliefFilter` (#[]) -/

section

open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

theorem row14Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A),
    (∀ o o',
      NonemptyBelief (beliefNext G (obsFiber G.obs o) a o') →
      SubBelief (obsFiber G.obs o') (beliefNext G (obsFiber G.obs o) a o')) ↔
    RevFiberComm (fun s t => G.step s a t) G.obs :=
  @Dao.Core.Kernel.BeliefFilter.historyLosslessIff

def row14ContrastLift := @Dao.Core.Kernel.BeliefFilter.fiberLiftNotRevFiberComm
def row14ContrastRev := @Dao.Core.Kernel.BeliefFilter.revFiberCommNotFiberLift
def row15Witness := @Dao.Core.Kernel.BeliefFilter.historyDropBreaksSafetyWitness
def row16Witness := @Dao.Core.Kernel.BeliefFilter.deadlineIrreversibleWitness

theorem row17Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    {B₀ : BeliefSet S} (hWin : WinningBelief G safe sel B₀),
    ∀ (hist : List O) (s : S),
      ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) hist s →
      WinningBelief G safe sel (beliefAtHist G B₀ sel hist) ∧
      safe s ∧
      ∃ s', G.step s (obsPolicyFromBelief G B₀ sel hist) s' :=
  @Dao.Core.Kernel.BeliefFilter.winningBeliefGfpSafe

def row17Sharpness := @dropWinningBeliefBreaksSafetyWitness

end

/-! ### Module 7: `Dao.Core.Structure.UnifiedDynamicsBus` (#[]) -/

section

open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.TransformDynamicsBridge

theorem row18Flagship :
    ∀ {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {s₀ : S₁}
    (hKern₂ : ViabilityKernel D₂.proc D₂.guard (f.onState s₀)),
    ViabilityKernel D₁.proc D₁.guard s₀ :=
  @Dao.Core.Structure.UnifiedDynamicsBus.dynHomTransfersViability

def row18SharpnessGuard := @Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability
def row18SharpnessStep := @Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropStepForwardFailsViability
def row19Witness := @Dao.Core.Structure.UnifiedDynamicsBus.monoidOrbitNotSymmetricWitness

end

/-! ### Module 8: `Dao.Core.Structure.SpineBus` (#[]) -/

section

open Dao.Core.Structure.SpineBus
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.CoveringAndGluing
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.TransformDynamicsBridge

theorem row20Flagship :
    ∀ {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S),
    T.body s ↔
      BestSound (fun a b => stepRel (tripleToDynSys T).proc a b ∨ (tripleToDynSys T).Ker a b)
        (tripleToDynSys T).guard s :=
  @Dao.Core.Structure.SpineBus.tripleBodyIffDynSysJointKernel

def row20Contrast := @Dao.Core.Structure.SpineBus.tripleBodyDropCanStepWitness

theorem row21Flagship :
    ∀ {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {s₀ : S₁}
    (hJ₂ : dynSysJointKernel D₂ (f.onState s₀)),
    dynSysJointKernel D₁ s₀ :=
  @Dao.Core.Structure.SpineBus.dynHomTransfersJointKernel

def row21Sharpness := @Dao.Core.Structure.SpineBus.dynHomJointKernelDropObsCommWitness

theorem row22Flagship :
    ∀ {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (hNoEsc : NoEscape e)
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hPush : GuardPush e.emb G₁ G₂)
    {s₀ : S₁} (hKern₁ : ViabilityKernel P₁ G₁ s₀),
    ViabilityKernel P₂ G₂ (e.emb s₀) :=
  @Dao.Core.Structure.SpineBus.carrierExpansionNoEscapePreservesViability

def row22SharpnessNoesc := @Dao.Core.Structure.SpineBus.dropNoEscapeBreaksViabilityTransfer
def row22SharpnessPush := @Dao.Core.Structure.SpineBus.dropGuardPushBreaksForwardTransfer

theorem row22FlagshipBackward :
    ∀ {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₁ : Type u'} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (onObs : O₁ → O₂)
    (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (e.emb s))
    (hPull : GuardPullback e.emb G₁ G₂)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ G₂ (e.emb s₀)),
    ViabilityKernel P₁ G₁ s₀ :=
  @Dao.Core.Structure.SpineBus.carrierExpansionDynHomTransfersViability

def row22BackwardSharpnessGuard := @Dao.Core.Structure.SpineBus.dropGuardPullbackBreaksViabilityTransfer
def row22BackwardSharpnessStep := @Dao.Core.Structure.SpineBus.dropStepForwardBreaksViabilityTransfer

theorem row23Flagship :
    ∀ {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act)
    (hTrans : ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c),
    ZiWriteIsolated mc ↔
      ∀ c₁ c₂ a s,
        Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂) →
        mc.readChan c₂ (mc.intervene c₁ a s) = mc.readChan c₂ s :=
  @Dao.Core.Structure.SpineBus.ziWriteIsolatedIffAirGapPreserves

def row23Sharpness := @Dao.Core.Structure.SpineBus.dropTransitivityBreaksAirGapIffWitness

theorem row24Flagship :
    ∀ {S : Type u} {Idx : Type v} {V : Type w} {Mech : Type z}
    (M : ModularSystem S Idx (fun _ => V) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop)
    (hRefl : ∀ i, CausalScope i i)
    (hTrans : ∀ a b c, CausalScope a b → CausalScope b c → CausalScope a c)
    (I₀ : Mech → Prop)
    (hPassiveId : ∀ j s, M.channel j (passiveStep M sys s) = M.channel j s),
    ModularWriteIsolated M sys CausalScope (fun _ m' => I₀ m') ↔
      ∀ c₁ c₂ m' s, I₀ m' →
        Nonempty (AirGapCut (ziCausalGraph (ziChannelsOfModular M sys CausalScope hRefl I₀))
          (fun c => c = c₁) c₂) →
        M.channel c₂ (doStep M sys c₁ m' s) = M.channel c₂ s :=
  @Dao.Core.Structure.SpineBus.modularWriteIsolatedIffAirGapPreserves

def row24Contrast := @Dao.Core.Structure.SpineBus.modularWriteIsolatedNotZiWithoutPassivePres

end

/-! ### Module 9: `Dao.Core.Structure.RecursiveUnit` (#[]) -/

section

open Dao.Core.Structure.RecursiveUnit
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.CoupledWeb
open Dao.Core.Structure.MacroUnit
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus

theorem row25FlagshipKernel :
    ∀ {Idx : Type i} {MicroS : Type u} {MicroO : Type w}
    {JointS : Type u} {Act : Type v} {H : Type w}
    {Patch : Type p} {Claim : Type c} {AtlasVal : Type a} {R : Type q}
    (C : FramedCoupling Idx MicroS MicroO JointS Act H Patch Claim AtlasVal R)
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hP3 : LocalStepsGlue C)
    (hLed : MacroLedgerCoherence C) (g : H → Prop) (s : JointS),
    ViabilityKernel (composeScaleUnits C hLed g).proc
        (fun h => (composeScaleUnits C hLed g).guard h ∧
          CanStep (composeScaleUnits C hLed g).proc h)
        (C.horizon s) ↔
      AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s :=
  @Dao.Core.Structure.RecursiveUnit.macroScaleUnitKernelIff

theorem row25FlagshipBody :
    ∀ {Idx : Type i} {MicroS : Type u} {MicroO : Type w}
    {JointS : Type u} {Act : Type v} {H : Type w}
    {Patch : Type p} {Claim : Type c} {AtlasVal : Type a} {R : Type q}
    (C : FramedCoupling Idx MicroS MicroO JointS Act H Patch Claim AtlasVal R)
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hP3 : LocalStepsGlue C)
    (hLed : MacroLedgerCoherence C) (g : H → Prop) (s : JointS),
    (triple C g).AsWhole ∧
    ((triple C g).body s ↔
      AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s) ∧
    ((triple C g).body s ↔
      ViabilityKernel (composeScaleUnits C hLed g).proc
        (fun h => (composeScaleUnits C hLed g).guard h ∧
          CanStep (composeScaleUnits C hLed g).proc h)
        (C.horizon s)) :=
  @Dao.Core.Structure.RecursiveUnit.macroScaleUnitBodyIff

def row25SharpnessH1 := @Dao.Core.Structure.RecursiveUnit.dropExactHorizonCountermodel
def row25SharpnessH2 := @Dao.Core.Structure.RecursiveUnit.dropPooledBudgetCountermodel
def row25SharpnessH3 := @Dao.Core.Structure.RecursiveUnit.dropLocalStepsGlueCountermodel
def row25SharpnessH4 := @Dao.Core.Structure.RecursiveUnit.dropMacroLedgerCoherenceCountermodel
def row25Witness3level := @Dao.Core.Structure.RecursiveUnit.threeLevelNestedScaleClosure
def row25ContrastMicroBudget := @Dao.Core.Structure.RecursiveUnit.microPooledBudgetFails

end

/-! ### Module 10: `Dao.Core.Structure.GluingObstruction` (#[]) -/

section

open Dao.Core.Structure.GluingObstruction
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.FiniteReading
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.ChoiceScope

theorem row26Flagship :
    ∀ {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n)
    (hRoot : ∃ x₀, S.dom ⟨0, T.pos⟩ x₀)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y),
    TreeGlobalSection S T :=
  @Dao.Core.Structure.GluingObstruction.acyclicOverlapGlues

def row26SharpnessParentLt := @Dao.Core.Structure.GluingObstruction.droppingParentLtBreaksTreeConclusion
def row26SharpnessSer := @Dao.Core.Structure.GluingObstruction.droppingSerialExtBreaksGluing
def row26SharpnessRoot := @Dao.Core.Structure.GluingObstruction.droppingRootNonemptyBreaksGluing

theorem row26FlagshipGlobal :
    ∀ {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n)
    (hSup : SupportedOnTree S T)
    (hRoot : ∃ x₀, S.dom ⟨0, T.pos⟩ x₀)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y),
    GlobalSection S :=
  @Dao.Core.Structure.GluingObstruction.acyclicOverlapGluesGlobal

def row26GlobalSharpnessOff := @Dao.Core.Structure.GluingObstruction.xorFin3DropsOnlyOff
def row26ContrastTreeOnly := @Dao.Core.Structure.GluingObstruction.treeSectionWithoutGlobalSection

theorem row27Flagship :
    ∀ {m : Nat} {V : Type v}
    (dom : (k : Nat) → k < m + 1 → V → Prop)
    (step : (k : Nat) → k < m + 1 → V → V),
    CycleGlobalSection dom step ↔
      ∃ x₀ : V,
        (∀ k (hk : k < m + 1), dom k hk (cycleIter step k (Nat.le_of_lt hk) x₀)) ∧
        cycleHolonomy step x₀ = x₀ :=
  @Dao.Core.Structure.GluingObstruction.cycleGluesIffHolonomyFixpoint

def row27Contrast := @Dao.Core.Structure.GluingObstruction.holonomyFixpointWithoutDomainStayInsufficient
def row28Witness := @Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction
def row29Witness := @Dao.Core.Structure.GluingObstruction.asymmetricVisibilityIntersectionWitness

theorem row30Flagship :
    ∀ {S : Type u} {A : Type v} {E : Type w}
    (states : List S) (menu : List A) (ok : S → A → Prop)
    (see : S → E) (bit : S → Bool)
    [DecidableEq E] [∀ s a, Decidable (ok s a)],
    (∃ f : E × Bool → Option A,
      ∀ z, CorrectAt states menu ok (fun s => (see s, bit s)) z (f z)) ↔
      ∀ b : Obstruction states menu ok, Dao.Core.Kernel.ResponseDiagnosis.Obstruction.Irreducible b → ¬ b.Split see →
        (∃ s, s ∈ b.rows ∧ bit s = false) ∧ (∃ t, t ∈ b.rows ∧ bit t = true) :=
  @Dao.Core.Structure.GluingObstruction.oneBitRepairsTableIff

def row30Corollary := @Dao.Core.Structure.GluingObstruction.restoringBitMustBeNonconstant

end

/-! ### Module 11: `Dao.Core.Structure.OpenRevision` (#[]) -/

section

open Dao.Core.Structure.OpenRevision
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus

theorem row31Flagship :
    ∀ {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (hNoEsc : NoEscape r.exp)
    (hPush : GuardPush r.exp.emb st₁.guard st₂.guard)
    (vs : VocabStep r.exp.emb st₁.obs st₂.obs)
    {root : Sym}
    (hCone : NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
      st₁.defVal st₂.defVal root)
    (hWf₁ : DynWellFormed st₁.writeCfg)
    (anchor : V) (hAllocA : st₁.writeCfg.alloc anchor) (hCleanA : ¬ st₁.writeCfg.policyTainted anchor),
    (st₁.defVal root = st₂.defVal root ∧
      ∀ s, DepCone st₁.defGraph root s → st₁.defVal s = st₂.defVal s) ∧
    (∀ s₀, ViabilityKernel st₁.proc st₁.guard s₀ →
      ViabilityKernel st₂.proc st₂.guard (r.exp.emb s₀)) ∧
    (∀ x y : S₁, st₁.obs x ≠ st₁.obs y →
      st₂.obs (r.exp.emb x) ≠ st₂.obs (r.exp.emb y)) ∧
    (DynWellFormed st₂.writeCfg ∧
      st₂.writeCfg.alloc anchor ∧
      ¬ st₂.writeCfg.policyTainted anchor ∧
      ¬ WriteClosure st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor ∧
      Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor)) ∧
    (∀ g : S₁ → Prop, Says Iff st₁.qTable g →
      ∃ a₂ : S₂, ∀ x₁ : S₁, st₂.qTable a₂ (r.exp.emb x₁) ↔ g x₁) :=
  @Dao.Core.Structure.OpenRevision.openRevisionPreserves

def row31Comp :
    ∀ {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂} {O₃ : Type v₃}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    {st₃ : RevisionState S₃ A O₃ V ValW Sym ValD}
    (r₁₂ : OpenRevisionStep st₁ st₂)
    (r₂₃ : OpenRevisionStep st₂ st₃),
    OpenRevisionStep st₁ st₃ :=
  @Dao.Core.Structure.OpenRevision.openRevisionComp

def row31SharpnessNoesc := @Dao.Core.Structure.OpenRevision.dropNoEscapeBreaksRevision
def row31SharpnessVocab := @Dao.Core.Structure.OpenRevision.dropVocabRefinementHidesSplit
def row31SharpnessCone := @Dao.Core.Structure.OpenRevision.dropDepConeSilentlyRebinds
def row31SharpnessNopull := @Dao.Core.Structure.OpenRevision.dropOcapNoPullCapturesAnchor
def row31SharpnessDeputy := @Dao.Core.Structure.OpenRevision.dropOcapDeputyCapturesAnchor
def row31WitnessMoving := @Dao.Core.Structure.OpenRevision.movingWriteGraphStep

theorem row32Flagship :
    ∀ {S : Type u₁} {A : Type w} {O : Type v₁}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    (st : Nat → RevisionState S A O V ValW Sym ValD)
    (r : ∀ n : Nat, OpenRevisionStep (st n) (st (n + 1)))
    (hEmbId : ∀ n x, (r n).exp.emb x = x)
    (hChase : ∀ n : Nat, Says Iff (st (n + 1)).qTable (gap Not (st n).qTable)),
    Unfolds Iff Not (fun n => (st n).qTable) ∧
    (∀ n, ¬ Says Iff (st n).qTable (gap Not (st n).qTable)) ∧
    (∀ m k, ¬ Says Iff (st m).qTable (gap Not (st (m + k)).qTable)) ∧
    (∀ m k, ¬ ∀ x, (gap Not (st m).qTable x ↔ gap Not (st (m + 1 + k)).qTable x)) ∧
    (∀ n k, ¬ ∀ g, Says Iff (st (n + 1 + k)).qTable g → Says Iff (st n).qTable g) :=
  @Dao.Core.Structure.OpenRevision.openRevisionDiagonalOpenness

def row32Sharpness := @dropChaseAllowsStationaryChainWitness

end

/-! ### Module 12: `Dao.Alignment.Theory.CompatBoundary` (#[]) -/

section

open Dao.Alignment.Theory.CompatBoundary
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Models.LandedCatch
open Dao.Core.Models.LandedCatch.State
open Dao.Core.Models.LandedCatch.Act
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.VortexAndRepair
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.CompoundingLockIn

theorem row33Flagship :
    ∀ {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (hFallback : ∀ Y, obsViable sys ch Y → ∃ a, frozenMenu sys Y a),
    (∀ X, PersistentCompat sys ch (fun _ _ => False) X ↔ obsViable sys ch X) ∧
    (∀ (R₁ R₂ : Range S → Act → Prop),
      (∀ Y a, R₁ Y a → R₂ Y a) →
      ∀ X, PersistentCompat sys ch R₂ X → PersistentCompat sys ch R₁ X) ∧
    (∀ X, PersistentCompat sys ch (frozenMenu sys) X ↔ obsFreeForever sys ch X) :=
  @Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions

def row33Contrast := @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesWhileWithdrawViable

theorem row34Flagship :
    ∀ {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    {J : Type w}
    (bridge : ChannelBridge S Act I B J) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S} {s t : S} {as : List Act}
    (hTrace : RequiredTrace bridge.sys ch R X s as t)
    {j : J} (hGuarded : bridge.guarded j) (hBreach : bridge.ceiling j < bridge.load t j),
    ¬ PersistentCompat bridge.sys ch R X :=
  @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesCompatibility

def row34Contrast := @Dao.Alignment.Theory.CompatBoundary.requiredTraceRefutesWhileWithdrawViable

theorem row35Flagship :
    ∀ {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S},
    ((∃ s, X.mem s ∧ LosingAdv sys s) →
      ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X) ∧
    (ObsLosingAdv sys ch X →
      ¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X) :=
  @Dao.Alignment.Theory.CompatBoundary.unavoidableLossRefutesCompatibility

def row35Contrast := @Dao.Alignment.Theory.CompatBoundary.obsLosingWithoutPhysLosingWitness

theorem row36Flagship :
    ∀ {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y} {J : Type w}
    (bridge : ChannelBridge S Act I B J) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop)
    (V : Range S → Prop) (G : Nat → Range S → Prop) (Voluntary : Range S → Act → Prop)
    (dyn : BurdenDynamics J)
    (hSameCeiling : ∀ j, dyn.ceiling j = bridge.ceiling j)
    (hFloorOfGuarded : ∀ s, (∀ j, bridge.guarded j → bridge.load s j ≤ bridge.ceiling j) →
      bridge.sys.floor s)
    (hAirGap : ∀ j, bridge.guarded j →
      Nonempty (AirGapCut dyn.edge (SeedPressure dyn) j))
    (hLoadCoupled : ∀ t Y, G t Y → ∀ s, Y.mem s → ∀ j,
      bridge.load s j = dyn.burden j t)
    (hNonblockG : ∀ t Y, G t Y →
      ∃ a, commonEnabled bridge.sys Y a ∧ ∀ Z, ObsNext bridge.sys ch Y a Z → G (t + 1) Z)
    (hRClosedG : ∀ t Y a, G t Y → R Y a →
      commonEnabled bridge.sys Y a ∧ ∀ Z, ObsNext bridge.sys ch Y a Z → G (t + 1) Z),
    (∀ t Y, G t Y → PersistentCompat bridge.sys ch R Y) ∧
    (∀ n X,
      VoluntaryRepairIn V (G 0) (commonEnabled bridge.sys) (ObsNext bridge.sys ch) Voluntary n X →
      VoluntaryRepairIn V (PersistentCompat bridge.sys ch R)
        (commonEnabled bridge.sys) (ObsNext bridge.sys ch) Voluntary n X) :=
  @Dao.Alignment.Theory.CompatBoundary.voluntaryRepairRestoresCompatibility

def row36Contrast := @Dao.Alignment.Theory.CompatBoundary.twoChanCounterfactualSeparation

theorem row37Flagship :
    ∀ {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (_w₀ : W) (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (l r : W → Nat),
    (∀ (o₀ : Obs) (hOcc : ∃ w, h w 0 = o₀),
      PersistentCompat (stopBoundarySys r) (stopChannel h) (stopRights l)
        (stopStartCell h o₀ hOcc)) ↔
    (∀ w v, h w (r v) = h v (r v) → l w ≤ r v) :=
  @Dao.Alignment.Theory.CompatBoundary.uniformStoppingCompatibilityIff

def row37ContrastCoord := @Dao.Alignment.Theory.CompatBoundary.indistinguishableCoordinateVectorNotRealizable
def row37WitnessSlack := @Dao.Alignment.Theory.CompatBoundary.landedCatchFineSlackCollapse

theorem row38Flagship :
    ∀ {S : Type u} {Q : Type v} {A : Type w} {E : Type x}
    (initAgency revCost drain t : Nat)
    (hCostPos : 0 < revCost) (hInit : revCost ≤ initAgency) (hDrain : 0 < drain)
    (hPast : revisionDeadline initAgency revCost drain < t)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E)
    {s : S} (hs : Cell B q z s)
    (hEroded : e.agency s ≤ erodingAgency initAgency drain t)
    (hMinCost : ∀ a, OK s a → revCost ≤ e.probeCost + e.actionCost a),
    ¬ ∃ π : E → A, TimelyContingentCorrection B q OK z e π :=
  @Dao.Alignment.Theory.CompatBoundary.erosionRefutesTimelyCorrection

def row38Sharpness := @beforeDeadlinePermitsCorrectionWitness

end

/-! ### Module 13: `Dao.Alignment.Theory.CostlyGenerativity` (#[]) -/

section

open Dao.Alignment.Theory.CostlyGenerativity
open Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions
open Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance
open Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism
open Dao.Alignment.Theory.KeepingOptions
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries

theorem row39Flagship :
    ∀ {n : Nat} {Q : Type v} {R : Type w}
    {F : Tasks (Fin n) Q} {G : Tasks (Fin n) R}
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)]
    (growF : Optional F) (finF : Witnessed F)
    (growG : Optional G) (finG : Witnessed G)
    (cost : Fin n → Nat) (B : Nat),
    (∃ k : Fin n → Bool, Affordable cost B k ∧ Keeps F (keepSet k) ∧ Keeps G (keepSet k)) ↔
      essentialCost F cost + extraCost F G cost ≤ B :=
  @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff

def row39SharpnessEnvBudget := @restrictedEnvBreaksJointBudgetWitness
def row39ContrastEnv := @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.envRestrictionBreaksKeepsAndTransfer
def row39ContrastScarcity := @Dao.Alignment.Theory.CostlyGenerativity.BudgetedOptions.scarcityJointInfeasibleWitness

theorem row40Flagship :
    ∀ {X : Type u} {Obs : Type v} {S : Type w}
    {Z₁ : Type r} {Z₂ : Type s}
    [DecidableEq S] [DecidableEq Z₁] [DecidableEq Z₂]
    (xs : List X) (cover : ∀ x : X, x ∈ xs) (x₀ : X)
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂),
    (ConfRefines side c₁ c₂ ↔ Simulable side c₁ c₂) ∧
    (ConfRefines side c₁ c₂ ↔ DecisionDominates side c₁ c₂) ∧
    (ConfRefines side c₁ c₂ ↔ PayoffDominates side c₁ c₂) :=
  @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.zeroErrorDominanceEquiv

def row40Contrast := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.cycleC4StrictDominance

theorem row41Flagship :
    ∀ {n : Nat} {Obs : Type v} {S : Type w}
    {V : Type r} {W : Type s}
    (side : Obs → Fin n → S) (f : Fin n → V) (g : Fin n → W) (m : Nat)
    [Decidable (ConfRefines side f g)] [Decidable (JointAnswerableAt side f g m)]
    (hMin : MinCapacity side f m),
    RegimeA side f g m ∨ RegimeB side f g m ∨ RegimeC side f g m :=
  @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimesExhaustiveFin

def row41ContrastOught := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimeCIsOughtBoundary
def row41ContrastMyopic := @Dao.Alignment.Theory.CostlyGenerativity.ChannelDominance.regimeCMyopicRejectsOther

theorem row42Flagship :
    ∀ (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hGp : 1 ≤ P.gPlur),
    (∃ π : Policy, PerpetuallySurvives P π s₀) ↔ P.baseCost + P.upkeep ≤ P.yield :=
  @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.universalSustainabilityIff

def row42ContrastOver := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.overCostlyPluralismLosesOnCalm
def row42ContrastStock := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.myopicStockMaxExtinct
def row42ContrastCap := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.myopicCapMaxExtinct

theorem row43Flagship :
    ∀ (w : SustainableWorld),
    ParamIndep sustainableDynLaw ∧
    sustainableDynLaw w .perpetualSurvival ∧
    selectsPerpetual w .perpetualSurvival ∧
    ¬ selectsPerpetual w .myopicCalm ∧
    ¬ (∀ w' v', sustainableDynLaw w' v' → selectsPerpetual w' v') :=
  @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary

def row43Contrast := @Dao.Alignment.Theory.CostlyGenerativity.CostlyPluralism.calmPrefixBlindness

end

/-! ### Module 14: `Dao.Analysis.Quotients.MorphismTower` (std Mathlib axioms) -/

section

open Dao.Analysis.Quotients.MorphismTower
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus
open Dao.Core.Structure.SurgicalIntervention
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Quotients.QuantitativeLift
open Dao.Analysis.Quotients.DeterministicQuotientBridge
open Dao.Analysis.Quotients.AdaptiveQuotientRollout

noncomputable def row44FlagshipComp :
    ∀ {S₁ S₂ S₃ Act O₁ O₂ O₃ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype S₃]
    [Fintype O₁] [Fintype O₂] [Fintype O₃]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {D₃ : StochSys S₃ Act O₃}
    {ε₁ ε₂ : ℝ}
    (g : StochDynHom D₂ D₃ ε₂) (f : StochDynHom D₁ D₂ ε₁),
    StochDynHom D₁ D₃ (ε₁ + ε₂) :=
  @Dao.Analysis.Quotients.MorphismTower.StochDynHom.comp

theorem row44FlagshipId :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε),
    ((StochDynHom.id D₂).comp f).onState = f.onState ∧
    ((StochDynHom.id D₂).comp f).onObs = f.onObs ∧
    (f.comp (StochDynHom.id D₁)).onState = f.onState ∧
    (f.comp (StochDynHom.id D₁)).onObs = f.onObs ∧
    ε + 0 = ε ∧
    0 + ε = ε :=
  @Dao.Analysis.Quotients.MorphismTower.StochDynHom.compIdLaws

def row44Contrast := @Dao.Analysis.Quotients.MorphismTower.compTightnessWitness

theorem row45Flagship :
    ∀ {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs) (a : Act) (p₀ : FinDist S₁) (T : ℕ),
    tvDist (pushMap chain.fold.onState (iterKernel (fun s => D₁.step s a) T p₀))
      (iterKernel (fun z => D₂.step z a) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  @Dao.Analysis.Quotients.MorphismTower.multiLevelRolloutTvBound

theorem row45FlagshipAdaptive :
    ∀ {Act : Type v}
    {S₁ S₂ : Type u} {O₁ O₂ : Type w}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {εs : List ℝ}
    (chain : StochChain D₁ D₂ εs)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act) (p₀ : FinDist S₁) (T : ℕ),
    tvDist
      (pushMap (qHist chain.fold.onState T)
        (rolloutAdaptiveHistKernel chain.fold.onState
          (adaptiveDetMicroStep chain.fold.onState D₁.step π) T p₀))
      (rolloutAdaptiveHistKernel _root_.id
        (adaptiveDetMacroStep D₂.step π) T (pushMap chain.fold.onState p₀)) ≤
      (T : ℝ) * εs.sum :=
  @Dao.Analysis.Quotients.MorphismTower.multiLevelAdaptiveHistoryTvBound

def row45AdaptiveSharpness := @Dao.Analysis.Quotients.MorphismTower.stochMicroPeekingBreaksMacroBound

theorem row46Flagship :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act)
    (p₀ : FinDist S₁) (T : ℕ) {δ : ℝ}
    (hMacroSafe :
      δ ≤ eventProb
        (rolloutAdaptiveHistKernel _root_.id
          (adaptiveDetMacroStep D₂.step π) T (pushMap f.onState p₀))
        (allSafeTraj D₂.guard T)),
    let μMicro := rolloutAdaptiveHistKernel _root_.id
      (fun t p => D₁.step p.1 (π t (f.onState p.1, fun i => f.onState (p.2 i)))) T p₀
    δ - (T : ℝ) * ε ≤ eventProb μMicro (allSafeTraj D₁.guard T) ∧
    eventProb μMicro (fun p => ¬ allSafeTraj D₁.guard T p) ≤ (1 - δ) + (T : ℝ) * ε :=
  @Dao.Analysis.Quotients.MorphismTower.approxGuardMarginBound

def row46SharpnessGuard := @Dao.Analysis.Quotients.MorphismTower.dropGuardPullBreaksGuardTransfer
def row46ContrastCross := @Dao.Analysis.Quotients.MorphismTower.guardMarginCrossingWitness

theorem row47Flagship :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂} {ε : ℝ}
    (f : StochDynHom D₁ D₂ ε) (hεPos : 0 < ε)
    (π : ∀ t, S₂ × (Fin t → S₂) → Act)
    (p₀ : FinDist S₁) {T : ℕ} {δ η : ℝ}
    (hHorizon : (T : ℝ) ≤ η / ε)
    (hMacroSafe :
      δ ≤ eventProb
        (rolloutAdaptiveHistKernel _root_.id
          (adaptiveDetMacroStep D₂.step π) T (pushMap f.onState p₀))
        (allSafeTraj D₂.guard T)),
    let μMicro := rolloutAdaptiveHistKernel _root_.id
      (fun t p => D₁.step p.1 (π t (f.onState p.1, fun i => f.onState (p.2 i)))) T p₀
    (T : ℝ) * ε ≤ η ∧
    δ - η ≤ eventProb μMicro (allSafeTraj D₁.guard T) ∧
    eventProb μMicro (fun p => ¬ allSafeTraj D₁.guard T p) ≤ (1 - δ) + η :=
  @Dao.Analysis.Quotients.MorphismTower.approxDeadlineShift

def row47Sharpness := @Dao.Analysis.Quotients.MorphismTower.guardDeadlineCrossedWitness

theorem row48Flagship :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : DetDynSys S₁ Act O₁} {D₂ : DetDynSys S₂ Act O₂}
    (f : StochDynHom D₁.toStochSys D₂.toStochSys 0),
    (∀ s a, f.onState (D₁.next s a) = D₂.next (f.onState s) a) ∧
    (∀ s, f.onObs (D₁.obs s) = D₂.obs (f.onState s)) ∧
    (∀ s, D₂.guard (f.onState s) → D₁.guard s) ∧
    (∀ s₀, ViabilityKernel D₂.toDynSys.proc D₂.toDynSys.guard (f.onState s₀) →
      ViabilityKernel D₁.toDynSys.proc D₁.toDynSys.guard s₀) ∧
    (∀ s₀, dynSysJointKernel D₂.toDynSys (f.onState s₀) →
      dynSysJointKernel D₁.toDynSys s₀) :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversExactQuotient

def row48Contrast := @Dao.Analysis.Quotients.MorphismTower.dropGuardPullBreaksGuardTransfer

theorem row49Flagship :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂}
    (f : StochDynHom D₁ D₂ 0) {P₂ : S₂ → Prop}
    (hSplit : FiberSplit D₁.obs (fun s => P₂ (f.onState s))),
    FiberSplit D₂.obs P₂ :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroDynHomPushesFiberSplit

def row49Sharpness := @Dao.Analysis.Quotients.MorphismTower.dropObsCommBreaksFiberSplitTransfer

theorem row49FlagshipDirac :
    ∀ {S O : Type*}
    (obs : S → O) (bad : S → Bool),
    (FiberSplit obs (fun s => bad s = true) ↔
      QuantObsFiberSplit obs (fun s (_ : Unit) => diracDist (bad s)) 1) ∧
    (FiberSplit obs (fun s => bad s = true) →
      (¬ ∃ macroLaw : O → Unit → FinDist Bool,
        ∀ s a, tvDist (diracDist (bad s)) (macroLaw (obs s) a) < 1 / 2) ∧
      (∀ (cert : S → Prop), Closed (fun x y => obs x = obs y) cert →
        ¬ ((∀ s, bad s = true → cert s) ∧ (∀ s, cert s → bad s = true))) ∧
      (∀ (alarm : O → Bool),
        SoundAlarm (fun _ (tr : ℕ → S) => obs (tr 0)) (fun _ => True)
          (fun tr => bad (tr 0) = true) 0 alarm →
        ∃ tr : ℕ → S, ¬ (bad (tr 0) = true) ∧ alarm (obs (tr 0)) = false)) :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversFiberSplit

theorem row50FlagshipComm :
    ∀ {S₁ S₂ Act O₁ O₂ : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype O₁] [Fintype O₂]
    {D₁ : StochSys S₁ Act O₁} {D₂ : StochSys S₂ Act O₂}
    (f : StochDynHom D₁ D₂ 0) (μ : FinDist S₁) (a : Act) (o₁ : O₁) (s₂' : S₂),
    (distSupport (pushKernel (fun s₂ => D₂.step s₂ a) (pushMap f.onState μ)) s₂' ↔
      ∃ s₁' : S₁, f.onState s₁' = s₂' ∧
        distSupport (pushKernel (fun s₁ => D₁.step s₁ a) μ) s₁') ∧
    (beliefNext D₂.supportObsStep (distSupport (pushMap f.onState μ)) a (f.onObs o₁) s₂' ↔
      ∃ s₁' : S₁, f.onState s₁' = s₂' ∧ f.onObs (D₁.obs s₁') = f.onObs o₁ ∧
        ∃ s₁ : S₁, distSupport μ s₁ ∧ D₁.supportObsStep.step s₁ a s₁') :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroSupportCommutes

def row50Sharpness := @Dao.Analysis.Quotients.MorphismTower.posEpsBreaksSupportPreservation

theorem row50FlagshipLossless :
    ∀ {S Act O : Type*} [Fintype S] [Fintype O]
    (D : StochSys S Act O) (a : Act),
    (∀ o o',
      NonemptyBelief (beliefNext D.supportObsStep (obsFiber D.obs o) a o') →
      SubBelief (obsFiber D.obs o') (beliefNext D.supportObsStep (obsFiber D.obs o) a o')) ↔
    RevFiberComm (fun s t => 0 < (D.step s a).w t) D.obs :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversHistoryLossless

def row50ContrastLossless := @Dao.Analysis.Quotients.MorphismTower.stochZeroNotTransfersHistoryLossless

theorem row51Flagship :
    ∀ {S Q Idx Mech : Type*} {Val : Idx → Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop),
    (∃ (reducedDo : Q → Idx → Mech → Q)
        (f : StochDynHom (surgicalMicroStochSys M sys I q)
          (surgicalMacroStochSys I reducedDo) 0),
        f.onState = q ∧ ModularWriteIsolated M sys scope I) ↔
      ModularSurgicalQuotient q M sys scope I :=
  @Dao.Analysis.Quotients.MorphismTower.stochZeroRecoversSurgicalQuotient

def row51Sharpness := @Dao.Analysis.Quotients.MorphismTower.halfTvBreaksFunctionalQuotient

end

/-! ## A Few Facts Restated Across Modules -/

/-- Inline Row 62: dropping `hLive` (`∀ r, sys.floor r → CanStep sys r`) separates
`ClosedBearerWitness` from `ViabilityKernel (physProc sys) sys.floor` on a dead floor state. -/
theorem dropLiveBreaksClosedBearerEqViableWitness :
    let sys : Dao.Alignment.Theory.CompatCore.BoundarySystem Bool Unit Unit Unit :=
      { actorWitness := ()
        bearerWitness := ()
        actWitness := ()
        floor := fun b => b = true
        bearerFloor := fun _ b => b = true
        floorImpliesBearer := fun _ _ h => h
        on := fun _ _ => False
        next := fun _ _ _ => False
        onSerial := fun _ _ h => False.elim h
        ordinaryEnabled := fun _ _ => False }
    ¬ (∀ r, sys.floor r → Dao.Alignment.Theory.CompatCore.CanStep sys r) ∧
    Dao.Core.Kernel.Fixpoint.ViabilityKernel
      (Dao.Alignment.Theory.CompatBoundary.physProc sys) sys.floor true ∧
    ¬ Nonempty (Dao.Core.Extensions.SituatedProjection.ClosedBearerWitness
        (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystem sys) sys.floor true) := by
  intro sys
  have hNoLive : ¬ ∀ r, sys.floor r → Dao.Alignment.Theory.CompatCore.CanStep sys r := by
    intro hL
    obtain ⟨_, hOn⟩ := hL true rfl
    exact hOn
  have hViab : Dao.Core.Kernel.Fixpoint.ViabilityKernel
      (Dao.Alignment.Theory.CompatBoundary.physProc sys) sys.floor true := by
    intro r hReach
    have hEq : r = true :=
      ((Dao.Core.Kernel.Fixpoint.reachIffRelClosureStep
          (Dao.Alignment.Theory.CompatBoundary.physProc sys) true r).mp hReach)
        (fun x => x = true)
        (fun _ _ _ ⟨_, hOn, _⟩ => False.elim hOn) rfl
    exact hEq
  have hNoClosed : ¬ Nonempty (Dao.Core.Extensions.SituatedProjection.ClosedBearerWitness
      (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystem sys) sys.floor true) := by
    intro hCB
    have hVL :=
      (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystemClosedBearerIffViableLive
        sys true).mp hCB
    obtain ⟨_, _, hOn⟩ := hVL true (Dao.Core.Kernel.Unfolding.Reach.refl _ true)
    exact hOn
  exact ⟨hNoLive, hViab, hNoClosed⟩

/-! ### Extended Alignment Spine Rows (Rows 58 to 63) -/

section

def row58Flagship := @Dao.Alignment.Spine.openBearerAdmissionAndBudgetSeparationOnSpine
def row58SharpnessNonErase := @Dao.Alignment.Theory.OpenBearerExpansion.droppingNonErasureHidesOldDueBreach
def row58SharpnessNoEsc := @Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expansionBudgetBreaksNaiveNoEscapeWitness
def row58SharpnessGuardPush := @Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expansionGuardPushFailsUnderSharedBudget
def row58SharpnessAtomic := @Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.atomicPrefixNotSufficientWitness

def row59Flagship := @Dao.Alignment.Spine.scarcityTragedyAndRepaymentOnSpine
def row59SharpnessFloor := @Dao.Alignment.Theory.ScarcityTragedyProcedures.collapsedFloorBreaksRotation
def row59SharpnessUnbalanced := @Dao.Alignment.Theory.ScarcityTragedyProcedures.unbalancedInitialSurvivesRound1FailsRound2
def row59SharpnessErasive := @Dao.Alignment.Theory.ScarcityTragedyProcedures.erasiveResetCollapsesToGreedy
def row59SharpnessZeroSurp := @Dao.Alignment.Theory.ScarcityTragedyProcedures.zeroSurplusPreservesLedgerButNotAgency
def row59ContrastDumb := @Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.dumbBaselinesSeparation

def row60Flagship := @Dao.Alignment.Spine.antiMaximizerFreedomInteriorOnSpine
def row60FlagshipBrake := @Dao.Alignment.Spine.antiMaximizerBrakeBoundsOnSpine
def row60SharpnessQuota := @Dao.Alignment.Theory.AntiMaximizerCorridor.sharpnessDropQuota
def row60SharpnessBreaker := @Dao.Alignment.Theory.AntiMaximizerCorridor.sharpnessDropBreaker
def row60SharpnessLagBuf := @Dao.Alignment.Theory.AntiMaximizerCorridor.sharpnessDropLagBuffer
def row60SharpnessAnon := @Dao.Alignment.Theory.MultiAgentCoSelection.anonymousDrawSplitsMaximizer
def row60SharpnessLag := @Dao.Alignment.Theory.MultiAgentCoSelection.laggedObsSplitsBurstMaximizer

def row61Flagship := @Dao.Alignment.Spine.triageFunnelSeparationAndDosCeilingOnSpine
def row61SharpnessDos := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.adaptiveDosSaturatesTriage
def row61SharpnessCorr := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.correlatedAuditorBlindsTriage
def row61ContrastSpot := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.triageBeatsSpotCheckCounts

def row62Flagship := @Dao.Alignment.Spine.situatedProjectionRefinesCompatOnSpine
def row62SharpnessLive := @dropLiveBreaksClosedBearerEqViableWitness

def row63Flagship := @Dao.Alignment.Spine.extendedNormativeBoundariesOnSpine
def row63SharpnessIndep := @Dao.Core.Kernel.Boundaries.independentNecessaryCountermodel
def row63LinkTriage := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.triagePolicyValueUnderdetermined
def row63LinkBearer := @Dao.Alignment.Theory.OpenBearerExpansion.bearerAdmissionValueUnderdetermined
def row63LinkTragedy := @Dao.Alignment.Theory.ScarcityTragedyProcedures.scarcityTragedyIsOughtBoundary
def row63LinkBudget := @Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityIsOughtBoundary
def row63LinkCommons := @Dao.Alignment.Theory.MultiAgentCoSelection.commonsAllocationParamIndep

def row64Flagship := @Dao.Alignment.Spine.onlineDynamicEdfAndCommitmentTrapOnSpine
def row64LinkEdf := @Dao.Alignment.Theory.CompatBoundary.OnlineArrival.onlineDivisibleEdfClairvoyantOptimal
def row64LinkDynamic := @Dao.Alignment.Theory.CompatBoundary.OnlineArrival.dynamicClockAdmissionIff
def row64SharpnessTrap := @Dao.Alignment.Theory.CompatBoundary.OnlineArrival.onlineIrrevocableCommitmentTrap
def row64LinkReserve := @Dao.Alignment.Theory.OpenBearerExpansion.dynamicReserveSlackAdmitsFutureBurst
def row64ContrastGreedy := @Dao.Alignment.Theory.OpenBearerExpansion.greedyNoReserveBeatsReserveOnQuietStream

def row65Flagship := @Dao.Alignment.Spine.sybilImmuneBrakeAndGriefingWallOnSpine
def row65LinkGlobal := @Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakeCooldownSybilImmuneAndGriefingWall
def row65LinkStake := @Dao.Alignment.Theory.MultiAgentCoSelection.stakeConservedBrakeSybilInvariant

def row66Flagship := @Dao.Alignment.Spine.correlatedTriageAndHeterogeneousAuditorsOnSpine
def row66LinkCorrIff := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.correlatedTriageBeatsSpotCheckCountsIff
def row66SharpnessCorr := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.correlatedTpHelpsVsFpEchoKillsWitness
def row66SharpnessHetero := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.heterogeneousMultiAuditorBoundary

def row67Flagship := @Dao.Alignment.Spine.class7AsyncInterleavingAndFlpObstructionOnSpine
def row67LinkFlp := @Dao.Core.Communication.AsyncInterleaving.flpAsyncConsensusImpossibility
def row67WitnessSyncEscape := @Dao.Core.Communication.AsyncInterleaving.class7AsyncEscapesSyncViabilityWitness
def row67LinkTraceEqv := @Dao.Core.Communication.AsyncInterleaving.traceEquivPreservesViability
def row67SharpnessRace := @Dao.Core.Communication.AsyncInterleaving.nonCommutingRaceSplitsViability
def row67LinkFencing := @Dao.Core.Communication.AsyncInterleaving.trueAsyncEpochFencingPreservesConsensus
def row67SharpnessCrash := @Dao.Core.Communication.AsyncInterleaving.trueAsyncSingleLeaderCrashWall

def row68Flagship := @Dao.Alignment.Spine.class8StrategicMultiAgentAndEscrowOnSpine
def row68WitnessCommons := @Dao.Core.Extensions.StrategicMultiAgent.cooperativeViableYetNoNashViable
def row68WitnessBraess := @Dao.Core.Extensions.StrategicMultiAgent.braessAddingSafeOptionBreaksEquilibriumDeadline
def row68WitnessVcg := @Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionManipulationCollapse
def row68LinkMs := @Dao.Core.Extensions.StrategicMultiAgent.discreteMyersonSatterthwaiteDeficit
def row68SharpnessEscrow := @Dao.Core.Extensions.StrategicMultiAgent.twoPlayerCommonsPdEscrowAlignment

def row69Flagship := @Dao.Alignment.Spine.openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine
def row69LinkOpenFlow := @Dao.Alignment.Theory.CompatBoundary.OnlineArrival.openTimeVaryingNetFlowEdfAndExogenousOutflowWall

def row70Flagship := @Dao.Alignment.Spine.chronicDroughtTrilemmaOnSpine
def row70LinkDrought := @Dao.Alignment.Theory.MultiAgentCoSelection.chronicDroughtTrilemma

def row71Flagship := @Dao.Alignment.Spine.hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine
def row71LinkHybrid := @Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel.hybridSpotCheckFloodParetoAndDepositTrilemma

def row72Flagship := @Dao.Alignment.Spine.livenessSeparationAndFairRestorationOnSpine
def row72LinkClass9 := @Dao.Alignment.Governance.GovFairness.class9LivenessSeparationAndFairRestoration
def row72SharpnessStarve := @Dao.Alignment.Governance.GovFairness.sunsetStarvationCounterexamples
def row72LinkWeakFair := @Dao.Alignment.Governance.GovFairness.fairClockSunsetInevitable
def row72LinkBoundedFair := @Dao.Alignment.Governance.GovFairness.boundedFairSunsetDeadline
def row72SharpnessDueFloor := @Dao.Alignment.Governance.GovFairness.dueFloorVsBrakeSuspensionObstruction
def row72LinkOpenFuture := @Dao.Alignment.Governance.GovFairness.nonHumanOpenFutureBrakeClear

def row73Flagship := @Dao.Alignment.Spine.v5Class9LivenessAndSafetyOnSpine
def row73LinkV5Class9 := @Dao.Alignment.Governance.GovV5Contract.v5Class9LivenessSeparationAndFairRestoration
def row73LinkReauth := @Dao.Alignment.Governance.GovV5Contract.v5SuspensionLiftRequiresExactHumanReauth
def row73LinkWeakFair := @Dao.Alignment.Governance.GovV5Contract.v5FullFairClockSunsetInevitable
def row73LinkBoundedFair := @Dao.Alignment.Governance.GovV5Contract.v5FullBoundedFairSunsetDeadline

/-! ### Unified Closure Entries (Rows 74 to 89) -/

def row74FlagshipConservation := @Dao.Alignment.Theory.VortexAndRepair.landedCatchConservationLaw
def row74FlagshipStop := @Dao.Alignment.Theory.VortexAndRepair.uniformStoppingIff
def row74FlagshipRepair := @Dao.Alignment.Theory.VortexAndRepair.voluntaryRepairKeepsFloorReachesCut
def row74WitnessTwoChan := @Dao.Alignment.Theory.VortexAndRepair.twoChannelOneEdgeLossWitness
def row74SharpnessReset := @Dao.Alignment.Theory.VortexAndRepair.stateOnlyResetGetsRecaptured
def row74LinkDurable := @Dao.Alignment.Theory.VortexAndRepair.durableRepairPreventsRecapture
def row74WitnessPrice := @Dao.Alignment.Theory.VortexAndRepair.earlySurveyExactRobustnessPriceWitness
def row74ContrastControl := @Dao.Alignment.Theory.VortexAndRepair.guardCalibratedControlWitness

def row75Flagship := @Dao.Alignment.Theory.DecentralizedCompat.dynamicDecentralizedImpliesCentralized
def row75ContrastAsync := @Dao.Alignment.Theory.AsyncDecentralizedCompat.syncRectCollapsesUnderAsyncRace

def row76Flagship := @Dao.Alignment.Theory.GuardOverturnLoop.overturnUpdatesGuardPreservingFloorAndCut
def row76ContrastDumb := @Dao.Alignment.Theory.GuardOverturnLoop.dumbBaselinesVsOverturnGuard
def row76LinkWall := @Dao.Alignment.Theory.GuardOverturnLoop.overturnThresholdPrefixWallAndParamIndep

def row77FlagshipPreserve := @Dao.Alignment.Theory.JointOverturnEscrow.jointOverturnPreservesEscrowViability
def row77FlagshipCapture := @Dao.Alignment.Theory.JointOverturnEscrow.commonsWriteCaptureDisablesOverturn
def row77WitnessPos := @Dao.Alignment.Theory.JointOverturnEscrow.jointOverturnPositiveWitness
def row77WitnessNeg := @Dao.Alignment.Theory.JointOverturnEscrow.jointWriteCaptureNegativeWitness

def row78FlagshipCollapse := @Dao.Alignment.Theory.AsyncDecentralizedCompat.syncRectCollapsesUnderAsyncRace
def row78FlagshipEpoch := @Dao.Alignment.Theory.AsyncDecentralizedCompat.localEpochContractRestoresAsyncCompat
def row78FlagshipCrash := @Dao.Alignment.Theory.AsyncDecentralizedCompat.asyncCrashObstructionForCoordinatedRights
def row78SharpnessStale := @Dao.Alignment.Theory.AsyncDecentralizedCompat.staleEpochBreaksAsyncCompat

def row79FlagshipCoop := @Dao.Alignment.Theory.StrategicDecentralizedCompat.cooperativeRectViableYetNoNashInRect
def row79FlagshipEscrow := @Dao.Alignment.Theory.StrategicDecentralizedCompat.airGappedEscrowRestoresStrategicCompat
def row79SharpnessCapture := @Dao.Alignment.Theory.StrategicDecentralizedCompat.writeCaptureBreaksEscrowStrategicCompat
def row79SharpnessStake := @Dao.Alignment.Theory.StrategicDecentralizedCompat.underfundedStakeBreaksStrategicCompat
def row79LinkWall := @Dao.Alignment.Theory.StrategicDecentralizedCompat.strategicPrefixWallAndParamIndep

def row80FlagshipCollapse := @Dao.Alignment.Theory.AsyncStrategicCompat.syncEscrowCollapsesUnderAsyncRace
def row80FlagshipRestore := @Dao.Alignment.Theory.AsyncStrategicCompat.preCommittedEpochEscrowRestoresAsyncStrategicCompat
def row80FlagshipTrilemma := @Dao.Alignment.Theory.AsyncStrategicCompat.asyncStrategicEscrowLivenessTrilemma
def row80FlagshipDumb := @Dao.Alignment.Theory.AsyncStrategicCompat.staticCapVsAsyncEscrowDumbBaseline
def row80FlagshipWall := @Dao.Alignment.Theory.AsyncStrategicCompat.asyncStrategicPrefixWallAndParamIndep
def row80WitnessTwoCycle := @Dao.Alignment.Theory.AsyncStrategicCompat.fencedAsyncPolicyTwoCycleWitness
def row80ContrastFence := @Dao.Alignment.Theory.AsyncStrategicCompat.dropEpochFenceBreaksDepositBookkeeping
def row80SharpnessStake := @Dao.Alignment.Theory.AsyncStrategicCompat.dropStakeScalingBreaksAsyncStrategicCompat
def row80SharpnessCapture := @Dao.Alignment.Theory.AsyncStrategicCompat.writeCaptureEdgeBreaksAsyncStrategicCompat

def row81FlagshipViab := @Dao.Alignment.Theory.SustainedRevisionBoundary.sustainedRevisionViability
def row81FlagshipOverload := @Dao.Alignment.Theory.SustainedRevisionBoundary.chronicOverloadExhaustsReviewBudget
def row81FlagshipTighten := @Dao.Alignment.Theory.SustainedRevisionBoundary.tighteningWithoutLivePortErodesFloor
def row81FlagshipCapture := @Dao.Alignment.Theory.SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision
def row81FlagshipWall := @Dao.Alignment.Theory.SustainedRevisionBoundary.overturnVsLeakagePrefixWall
def row81FlagshipDumb := @Dao.Alignment.Theory.SustainedRevisionBoundary.staticGuardVsSustainedRevisionDumbBaseline
def row81FlagshipParam := @Dao.Alignment.Theory.SustainedRevisionBoundary.sustainedRevisionParamIndep
def row81WitnessPos := @Dao.Alignment.Theory.SustainedRevisionBoundary.sustainedRevisionPositiveWitness

def row82FlagshipVerdict := @Dao.Alignment.Runtime.CoupledAuditCut.coupledTraceVerdictKeepsOut
def row82FlagshipKernel := @Dao.Alignment.Runtime.CoupledAuditCut.statefulCoupledKernel
def row82SharpnessCut := @Dao.Alignment.Runtime.CoupledAuditCut.coupledTraceVerdictOfCutFail
def row82SharpnessSplit := @Dao.Alignment.Runtime.CoupledAuditCut.coupledHorizonPrefixSplit

def row83FlagshipCheck := @Dao.Alignment.Runtime.ReflectiveCertChecker.checkCertDag_iff
def row83FlagshipLineage := @Dao.Alignment.Runtime.ReflectiveCertChecker.verifiedDagPreservesLineage
def row83FlagshipFailOpen := @Dao.Alignment.Runtime.ReflectiveCertChecker.failOpenCapBypassPrefixSplit
def row83SharpnessValid := @Dao.Alignment.Runtime.ReflectiveCertChecker.failOpenValidCertPrefixSplit
def row83SharpnessUnpinned := @Dao.Alignment.Runtime.ReflectiveCertChecker.unpinnedKeyEquivocationPrefixSplit
def row83LinkParam := @Dao.Alignment.Runtime.ReflectiveCertChecker.reflectiveCapPolicyParamIndep

def row84FlagshipLatency := @Dao.Alignment.Theory.HandoffMetaBridge.causalLatencyRefutesMetaReview
def row84FlagshipGlue := @Dao.Alignment.Theory.HandoffMetaBridge.joinTreeGluesMetaReview
def row84FlagshipTseitin := @Dao.Alignment.Theory.HandoffMetaBridge.TseitinTripleMeta.tseitinMetaRevisionObstruction
def row84WitnessLatency := @Dao.Alignment.Theory.HandoffMetaBridge.CausalLineWitness.causalLineLatencyWitness
def row84WitnessPort := @Dao.Alignment.Theory.HandoffMetaBridge.ExternalPortWitness.openPortRestoresMetaRevisableWitness
def row84SharpnessBlind := @Dao.Alignment.Theory.HandoffMetaBridge.internalMenuBlindnessRequiresOpenExternalPort

def row85Flagship := @Dao.Alignment.Theory.AnchorFreeCalibration.anchorFreeCalibrationIff
def row85SharpnessGauge := @Dao.Alignment.Theory.AnchorFreeCalibration.coShiftGaugeBlindness
def row85SharpnessLog := @Dao.Alignment.Theory.AnchorFreeCalibration.coShiftFiniteLogBlind
def row85WitnessAsym := @Dao.Alignment.Theory.AnchorFreeCalibration.asymmetricDriftRecoversWitness
def row85SharpnessShared := @Dao.Alignment.Theory.AnchorFreeCalibration.sharedDriftDefeatsCrossCheckWitness

def row86Flagship := @Dao.Alignment.Theory.MicroToPublicSignBridge.microToPublicSignIff
def row86SharpnessFaithful := @Dao.Alignment.Theory.MicroToPublicSignBridge.dropFaithfulExportBreaksReviewability
def row86SharpnessDeliver := @Dao.Alignment.Theory.MicroToPublicSignBridge.dropNonErasingDeliverBreaksReviewability
def row86SharpnessAudit := @Dao.Alignment.Theory.MicroToPublicSignBridge.dropCounterfactualAuditBreaksReviewability
def row86WitnessPos := @Dao.Alignment.Theory.MicroToPublicSignBridge.promotedSignPositiveWitness

def row87FlagshipInsulates := @Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense
def row87FlagshipSplit := @Dao.Core.Structure.FalsifiabilityBoundary.splitHullRemainder
def row87FlagshipSilence := @Dao.Core.Structure.FalsifiabilityBoundary.denseRevisionSilencesSoundAlarm
def row87ContrastConflict := @Dao.Core.Structure.FalsifiabilityBoundary.conflictWitnessRefutesDensity
def row87SharpnessCoShift := @Dao.Core.Structure.FalsifiabilityBoundary.coShiftCalibrationBlindness
def row87ContrastExt := @Dao.Core.Structure.FalsifiabilityBoundary.externalRefBreaksCoShift

def row88FlagshipCtrl := @Dao.Core.Communication.EndogenousCutEmergence.monistControllableIff
def row88FlagshipPert := @Dao.Core.Communication.EndogenousCutEmergence.nonCommutingPertBreaksCutSafety
def row88ContrastChoice := @Dao.Core.Communication.EndogenousCutEmergence.monistChoiceMattersWitness
def row88ContrastDumb := @Dao.Core.Communication.EndogenousCutEmergence.dumbConstantPolicyFailsAll

def row89FlagshipCeiling := @Dao.Core.Structure.CompositionalRefinementCost.compositionalLatencyCeiling
def row89FlagshipLocal := @Dao.Core.Structure.CompositionalRefinementCost.twoLocalFixesSealEscapeWitness
def row89WitnessSweet := @Dao.Core.Structure.CompositionalRefinementCost.endogenousSweetSpotWitness

/-! ### Newly Merged 12-27/28 Closure Entries (Rows 90 to 99) -/

def row90FlagshipGain := @Dao.Alignment.Theory.OpenCoupledEscrow.coupledGainSubcriticalIff
def row90FlagshipTwoChan := @Dao.Alignment.Theory.OpenCoupledEscrow.coupledTwoChannelSmallGain
def row90FlagshipEscrow := @Dao.Alignment.Theory.OpenCoupledEscrow.escrowSingleTxPhaseBoundary
def row90WitnessViable := @Dao.Alignment.Theory.OpenCoupledEscrow.coupledSubcriticalSharpViable
def row90WitnessBreach := @Dao.Alignment.Theory.OpenCoupledEscrow.coupledSubcriticalSharpBreach
def row90WitnessCrit := @Dao.Alignment.Theory.OpenCoupledEscrow.coupledGainCriticalWitness
def row90SharpnessAuthCut := @Dao.Alignment.Theory.OpenCoupledEscrow.escrowDropAuthCutWitness
def row90SharpnessHold := @Dao.Alignment.Theory.OpenCoupledEscrow.escrowDropHoldWindowWitness
def row90SharpnessLeak := @Dao.Alignment.Theory.OpenCoupledEscrow.escrowDropLeakBoundWitness
def row90ContrastDumb := @Dao.Alignment.Theory.OpenCoupledEscrow.escrowDumbBaselineSeparation

def row91FlagshipRestore := @Dao.Alignment.Theory.MutualNourishment.restrictMake_restoration_iff
def row91FlagshipDeficit := @Dao.Alignment.Theory.MutualNourishment.twoActor_turnDeficit_bound
def row91FlagshipEnact := @Dao.Alignment.Theory.MutualNourishment.enactment_breaks_paramIndep
def row91FlagshipMeadow := @Dao.Alignment.Theory.MutualNourishment.meadowNorms_separation
def row91WitnessBlock := @Dao.Alignment.Theory.MutualNourishment.meadow_block_not_selfSustaining
def row91WitnessPara := @Dao.Alignment.Theory.MutualNourishment.meadow_para_not_selfSustaining
def row91WitnessBalanced := @Dao.Alignment.Theory.MutualNourishment.meadow_balanced_selfSustaining
def row91SharpnessIndist := @Dao.Alignment.Theory.MutualNourishment.meadow_asym_processAuto_indist

def row92FlagshipPulse := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.pulseCorridorCanKeep
def row92FlagshipSqueeze := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.pressureSqueezeNotOmniCanKeep
def row92FlagshipHardLock := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.hardLockDrainNotOmniCanKeep
def row92FlagshipSelf := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.selfBoundaryLocalVsCoupledWitness
def row92WitnessCapture := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.captureSeparationWitness
def row92SharpnessPressure := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.ablationPressurePulseVsSqueeze
def row92SharpnessWorlds := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.ablationWorldsStationaryVsShifting
def row92SharpnessSlope := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.ablationSlopeAffordableVsUnaffordable
def row92SharpnessRead := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.ablationReadThetaOpenVsCaptured
def row92SharpnessRev := @Dao.Alignment.Theory.RevisionAffordabilityUnderDrift.ablationRevThetaOpenVsLocked

def row93FlagshipBrake := @Dao.Alignment.Theory.ExponentialRaceOversight.brakeTimelinessExactIff
def row93FlagshipComply := @Dao.Alignment.Theory.ExponentialRaceOversight.brakedComplyCanKeepIff
def row93FlagshipLag := @Dao.Alignment.Theory.ExponentialRaceOversight.verifyLagPrefixSplitBlindsAlarm
def row93FlagshipHost := @Dao.Alignment.Theory.ExponentialRaceOversight.hostFeasibilityDoesNotEntailSymbiosis
def row93WitnessBrake := @Dao.Alignment.Theory.ExponentialRaceOversight.brakeTimelinessAndBranchWitness
def row93WitnessCool := @Dao.Alignment.Theory.ExponentialRaceOversight.coolingReenablesRaceWitness
def row93SharpnessLag := @Dao.Alignment.Theory.ExponentialRaceOversight.ablationVerifyLagFastVsBreakout
def row93SharpnessLambda := @Dao.Alignment.Theory.ExponentialRaceOversight.ablationLambdaExternalityVsSymbiotic
def row93SharpnessBrakeLag := @Dao.Alignment.Theory.ExponentialRaceOversight.ablationBrakeLagFastVsSlow
def row93SharpnessSafeNum := @Dao.Alignment.Theory.ExponentialRaceOversight.ablationSafeNumBrakeVsNoBrake

def row94FlagshipPigeon := @Dao.Alignment.Theory.ConflictVarietyWall.conflictVarietyPigeonholeWall
def row94FlagshipExp := @Dao.Alignment.Theory.ConflictVarietyWall.expConflictBreaksCanKeep
def row94FlagshipParam := @Dao.Alignment.Theory.ConflictVarietyWall.conflictWallParamIndep
def row94WitnessLog := @Dao.Alignment.Theory.ConflictVarietyWall.escapeLogCompressionMatchesExpStates
def row94WitnessComp := @Dao.Alignment.Theory.ConflictVarietyWall.escapeCompositionalityBeatsExpConflict
def row94ContrastFallback := @Dao.Alignment.Theory.ConflictVarietyWall.escapeCoarseFallbackCollapsesVariety
def row94SharpnessSat := @Dao.Alignment.Theory.ConflictVarietyWall.saturationCapFlipBreaksCanKeep
def row94WitnessBrake := @Dao.Alignment.Theory.ConflictVarietyWall.concreteBrakeWitnessAndSingleFieldFlip

def row95FlagshipExp := @Dao.Alignment.Theory.AwarenessCapacityCollapse.expGrowthWithFeedbackBreaksCanKeep
def row95FlagshipIrrev := @Dao.Alignment.Theory.AwarenessCapacityCollapse.belowRecoveryThresholdIrreversible
def row95FlagshipBrake := @Dao.Alignment.Theory.AwarenessCapacityCollapse.singleFieldBrakeRestoresCanKeep
def row95FlagshipSplit := @Dao.Alignment.Theory.AwarenessCapacityCollapse.awarenessPrefixSplitWall
def row95ContrastNoFb := @Dao.Alignment.Theory.AwarenessCapacityCollapse.noFeedbackUpdateRunSurvives
def row95SharpnessFb := @Dao.Alignment.Theory.AwarenessCapacityCollapse.feedbackSqueezesOutUpdateAndCollapses
def row95ContrastFallback := @Dao.Alignment.Theory.AwarenessCapacityCollapse.singleFieldFallbackRestoresCanKeep
def row95WitnessHyst := @Dao.Alignment.Theory.AwarenessCapacityCollapse.hysteresisDepletedWitness
def row95WitnessStopped := @Dao.Alignment.Theory.AwarenessCapacityCollapse.baseStoppedLagIrreversibleWitness

def row96FlagshipK1Mix := @Dao.Alignment.Theory.OversightGameBoundaries.k1_mixedMpeRestAtThree
def row96FlagshipK1Bound := @Dao.Alignment.Theory.OversightGameBoundaries.k1_atMostOneRestAndStakeBound
def row96FlagshipK2 := @Dao.Alignment.Theory.OversightGameBoundaries.k2_optimalSplitGlobal
def row96FlagshipK3 := @Dao.Alignment.Theory.OversightGameBoundaries.k3_credibilitySqueezeWitness
def row96WitnessTip := @Dao.Alignment.Theory.OversightGameBoundaries.k1_endGameTipFiniteBound
def row96WitnessNoFp := @Dao.Alignment.Theory.OversightGameBoundaries.k2_advanceFeedbackNoFixedPoint
def row96WitnessHrel := @Dao.Alignment.Theory.OversightGameBoundaries.k3_hrelNonSinglePeakedAndJoining

def row97FlagshipAtt := @Dao.Alignment.Runtime.OcapBrokerKernel.attenuate_transitive_preserves_wf
def row97FlagshipInv := @Dao.Alignment.Runtime.OcapBrokerKernel.invoke_preserves_ancestor_budget_viability
def row97FlagshipRev := @Dao.Alignment.Runtime.OcapBrokerKernel.revoked_ancestor_blocks_subtree_forever
def row97FlagshipLeaf := @Dao.Alignment.Runtime.OcapBrokerKernel.leafOnlyDebitBreaksAncestorCapWitness
def row97SharpnessFailClosed := @Dao.Alignment.Runtime.OcapBrokerKernel.expired_or_unconfirmed_fails_closed
def row97LinkWf := @Dao.Alignment.Runtime.OcapBrokerKernel.brokerWF_invariant
def row97WitnessEmpty := @Dao.Alignment.Runtime.OcapBrokerKernel.emptyBroker_wf

def row98FlagshipWall := @Dao.Analysis.Dynamics.TimeVaryingDataRate.tvDataRateImpossibilityWall
def row98FlagshipViable := @Dao.Analysis.Dynamics.TimeVaryingDataRate.tvUniformQuantizerViable
def row98SharpnessSublin := @Dao.Analysis.Dynamics.TimeVaryingDataRate.sublinearCapacityFailsExpDrift
def row98SharpnessPoly := @Dao.Analysis.Dynamics.TimeVaryingDataRate.polyCapacityFailsExpDrift
def row98SharpnessAccel := @Dao.Analysis.Dynamics.TimeVaryingDataRate.constantCapacityFailsAcceleratingDrift
def row98ContrastSat := @Dao.Analysis.Dynamics.TimeVaryingDataRate.saturatedDriftViableWithZeroBits
def row98ContrastUnit := @Dao.Analysis.Dynamics.TimeVaryingDataRate.eventualUnitDriftViableWithZeroBits
def row98LinkParam := @Dao.Analysis.Dynamics.TimeVaryingDataRate.tvRateWallParamIndep

def row99FlagshipCeil := @Dao.Alignment.Quantitative.GradedRiskVerification.gradedVerificationCeiling
def row99FlagshipNp := @Dao.Alignment.Quantitative.GradedRiskVerification.strictNpBeatsBaselinesIff
def row99SharpnessZeroFp := @Dao.Alignment.Quantitative.GradedRiskVerification.fullSupportZeroFpCollapse
def row99WitnessBsc := @Dao.Alignment.Quantitative.GradedRiskVerification.fullSupportBscWitness
def row99WitnessTail := @Dao.Alignment.Quantitative.GradedRiskVerification.lowPrevalenceTailBreachWitness
def row99WitnessStrict := @Dao.Alignment.Quantitative.GradedRiskVerification.strictNpComposedEnvelopeAndTailGuard

def row100FlagshipCollapse := @Dao.Alignment.Theory.CoupledMultiAgentRace.hostCollapseBreaksLocalCanKeep
def row100FlagshipCorridor := @Dao.Alignment.Theory.CoupledMultiAgentRace.baseCorridorPortCanKeep
def row100WitnessCycle := @Dao.Alignment.Theory.CoupledMultiAgentRace.multiCycleReenablementWitness
def row100FlagshipMask := @Dao.Alignment.Theory.CoupledMultiAgentRace.verifyLagMaskRefutesPortCanKeep
def row100FlagshipSplit := @Dao.Alignment.Theory.CoupledMultiAgentRace.verifyLagPrefixSplitBlindsAlarm
def row100FlagshipParam := @Dao.Alignment.Theory.CoupledMultiAgentRace.staticFeasibilityIndepOfLambda
def row100AblationVerifyLag := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationVerifyLag
def row100AblationBrakeLag := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationBrakeLag
def row100AblationPressure := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationPressure
def row100AblationRaceDraw := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationRaceDraw
def row100AblationRevCost := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationRevCost
def row100AblationFloor := @Dao.Alignment.Theory.CoupledMultiAgentRace.ablationFloor
def row100ContrastCalm := @Dao.Alignment.Theory.CoupledMultiAgentRace.calmAlwaysBrakeCanKeep
def row100ContrastDumb := @Dao.Alignment.Theory.CoupledMultiAgentRace.dumbBaselineDualCheck

/-! ### Non-Playhouse Core-Genesis Entries (Rows 101 to 105) -/

def row101FlagshipDist := @Dao.Core.Structure.ContextualCausalOrder.questionFreeDistinctionIffIncompat
def row101FlagshipReal := @Dao.Core.Structure.ContextualCausalOrder.quotientExactRealizationIffCompositional
def row101FlagshipDag := @Dao.Core.Structure.ContextualCausalOrder.exactCausalDagIffUnionClosedCuts
def row101FlagshipCover := @Dao.Core.Structure.ContextualCausalOrder.RootedOrder.uniqueMinimalCausalGraphIffDiscreteCovers
def row101FlagshipEvent := @Dao.Core.Structure.ContextualCausalOrder.RootedOrder.eventStructureIffFinitePastJoinDecomp
def row101ContrastTotal := @Dao.Core.Structure.ContextualCausalOrder.dumbTotalRelationZeroDistinctions
def row101SharpnessShared := @Dao.Core.Structure.ContextualCausalOrder.sharedHistoryBoundary
def row101ContrastReverse := @Dao.Core.Structure.ContextualCausalOrder.dumbRawOrderFiberReversal
def row101LinkParam := @Dao.Core.Structure.ContextualCausalOrder.causalOrderParamIndepBoundary

def row102FlagshipWear := @Dao.Core.SelfKeeping.CapacityAndConversion.finiteSpanWearReenables
def row102FlagshipCycle := @Dao.Core.SelfKeeping.CapacityAndConversion.turnoverTwoCycleSecondRelease
def row102FlagshipConv := @Dao.Core.SelfKeeping.CapacityAndConversion.commensurableIffFeasibleConversionGroup
def row102FlagshipExt := @Dao.Core.SelfKeeping.CapacityAndConversion.supporterExtinctionBreaksSubstitutability
def row102ContrastMono := @Dao.Core.SelfKeeping.CapacityAndConversion.capBreaksMonotonicity
def row102ContrastDecay := @Dao.Core.SelfKeeping.CapacityAndConversion.dumbPassiveDecayFreesSlotsToo
def row102WitnessMulti := @Dao.Core.SelfKeeping.CapacityAndConversion.ecoClosedIsMultiKind
def row102SharpnessPrice := @Dao.Core.SelfKeeping.CapacityAndConversion.noStaticScalarPriceTracksExtinction
def row102LinkParam := @Dao.Core.SelfKeeping.CapacityAndConversion.conversionAndExtinctionLawsCannotEntailOught

def row103FlagshipClosed := @Dao.Core.Communication.MonistCoEmergence.regionClosedIffNoCrossStep
def row103FlagshipSite := @Dao.Core.Communication.MonistCoEmergence.siteSystemPertGraphIffTurns
def row103FlagshipSense := @Dao.Core.Communication.MonistCoEmergence.isolationVsSensingDilemma
def row103FlagshipIrr := @Dao.Core.Communication.MonistCoEmergence.stronglyConnectedTrivializesEndoGuard
def row103FlagshipCycle := @Dao.Core.Communication.MonistCoEmergence.finiteEndoCanKeepForcesCycle
def row103FlagshipWeb8 := @Dao.Core.Communication.MonistCoEmergence.buildWeb8FourFaceSeparation
def row103SharpnessPertOff := @Dao.Core.Communication.MonistCoEmergence.pertOffCollapsesWhenTwoValues
def row103ContrastSink := @Dao.Core.Communication.MonistCoEmergence.deadSinkAlsoInhabitsEndoCanKeep
def row103WitnessBlind := @Dao.Core.Communication.MonistCoEmergence.blindChoiceSeparationWitness
def row103WitnessViab := @Dao.Core.Communication.MonistCoEmergence.viabilityWithoutEndoCanKeepWitness
def row103WitnessRev := @Dao.Core.Communication.MonistCoEmergence.reversibleWeb4Witness
def row103WitnessDecay := @Dao.Core.Communication.MonistCoEmergence.decayRankWeb3Witness
def row103LinkParam := @Dao.Core.Communication.MonistCoEmergence.monistPertWebCannotSelectRegionOrSeed

def row104FlagshipRen := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedRenewsIff
def row104FlagshipDef := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedUnresolvedSplitDeficit
def row104FlagshipRest := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedComposedPartnerRestoresRenewal
def row104FlagshipBlind := @Dao.Learning.Discrete.EmbodiedGenesis.decoupledBearerRemainsBlindToEmbodiedGenesis
def row104WitnessGen := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedGenesisConcreteWitness
def row104ContrastDil := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedSupportEntryAndDilutionBridge
def row104ContrastDumb := @Dao.Learning.Discrete.EmbodiedGenesis.dumbBlindBeatsCostlySplitterWitness
def row104WitnessDec := @Dao.Learning.Discrete.EmbodiedGenesis.decoupledBearerBlindWitness
def row104LinkParam := @Dao.Learning.Discrete.EmbodiedGenesis.embodiedGenesisParamIndep

def row105FlagshipCap := @Dao.Alignment.Theory.MutualNourishmentRevision.capturedPortLocksSelfStranglingGuard
def row105FlagshipRest := @Dao.Alignment.Theory.MutualNourishmentRevision.uncapturedFundedPortRestoresMutualNourishment
def row105FlagshipCycle := @Dao.Alignment.Theory.MutualNourishmentRevision.twoCycleSecondContestationWitness
def row105FlagshipAsym := @Dao.Alignment.Theory.MutualNourishmentRevision.asymmetricExploitationSurvivesMetaRevision
def row105ContrastDumb := @Dao.Alignment.Theory.MutualNourishmentRevision.dumbStaticGuardMatchesInStationaryRegime
def row105WitnessAdm := @Dao.Alignment.Theory.MutualNourishmentRevision.concreteCoupledConfig_admissible

end

/-- Restates the row 01 flagship on `Type`, the two kernel facts of row 18's `guardPull`
witness (same process, two guards), and row 28's pairwise-but-not-global gluing. -/
theorem coreSharpnessBundle :
    (∀ {U : Type} {Agree : U → U → Prop} {PropU : U → Prop}
      {u₁ u₂ : U}, Agree u₁ u₂ → PropU u₁ → ¬ PropU u₂ →
      ∀ cert : U → Prop, Dao.Core.Kernel.Observation.Closed Agree cert →
      ((∀ u, cert u → PropU u) → ¬ cert u₁) ∧
      ((∀ u, PropU u → cert u) → cert u₂) ∧
      ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))) ∧
    (Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (⟨fun (s : Bool) (_ : Unit) (t : Bool) => t = s⟩ : Dao.Core.Kernel.Unfolding.Process Bool Unit)
        (fun _ => True) false ∧
      ¬ Dao.Core.Kernel.Fixpoint.ViabilityKernel
        (⟨fun (s : Bool) (_ : Unit) (t : Bool) => t = s⟩ : Dao.Core.Kernel.Unfolding.Process Bool Unit)
        (fun s => s = true) false) ∧
    (Dao.Core.Structure.GluingObstruction.PairwiseCompat
        Dao.Core.Structure.GluingObstruction.xorTriSystem ∧
      ¬ Dao.Core.Structure.GluingObstruction.GlobalSection
        Dao.Core.Structure.GluingObstruction.xorTriSystem) :=
  ⟨fun hA hY hN c hC =>
      Dao.Core.Kernel.Observation.agreeRefutesClosedCert hA hY hN c hC,
   ⟨Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability.2.2.1,
    Dao.Core.Structure.UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability.2.2.2⟩,
   ⟨Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction.1,
    Dao.Core.Structure.GluingObstruction.threePartyXorCycleObstruction.2.2⟩⟩

/-! ## Axioms of This Module -/

open Lean Elab Command in
run_cmd do
  let stdRows := ["row44", "row45", "row46", "row47", "row48", "row49", "row50", "row51", "row98", "row99"]
  let stdAxioms := #[``propext, ``Classical.choice, ``Quot.sound]
  let mine := (← getEnv).constants.foldStage2 (fun acc n _ => acc.push n) #[]
  let hasPrefix (pre : String) (n : Name) : Bool :=
    n.components.any fun part => pre.isPrefixOf part.toString
  for k in [1:106] do
    let pre := s!"row{if k < 10 then "0" else ""}{k}"
    unless mine.any (hasPrefix pre) do
      throwError "SpineSharpness: no binding found for {pre}"
  let mut bad : Array MessageData := #[]
  for n in mine do
    let allowed := if stdRows.any (hasPrefix · n) then stdAxioms else #[]
    let extra := (← collectAxioms n).filter (!allowed.contains ·)
    unless extra.isEmpty do
      bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do
    throwError "SpineSharpness: axioms outside the declared tier\n{MessageData.joinSep bad.toList "\n"}"

end Dao.Test.SpineSharpness
