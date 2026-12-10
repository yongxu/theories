import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Openness
import Dao.Core.Boundaries
import Dao.Core.SituationOperator
import Dao.Core.SurgicalIntervention
import Dao.Core.GroupFactorization
import Dao.Core.ScaleUnit
import Dao.Core.CoproductAndCovering
import Dao.Core.CausalPosetAndFeedback
import Dao.Core.DifferentialRing
import Dao.Core.Witnesses

/-!
# Canonical `Dao.Core` Nucleus Barrel (`0`-Axiom `Init`-Only)

Re-exports the entire `Dao.Core` Rank-0 nucleus (`Meta`, `Arithmetic`, `Unfolding`, `Observation`,
`Persistence`, `Composition`, `Openness`, `Boundaries`, `SituationOperator`, `SurgicalIntervention`,
`GroupFactorization`, `ScaleUnit`, `CoproductAndCovering`, `CausalPosetAndFeedback`, `DifferentialRing`, `Witnesses`).

Usage rule: zero `def` or `theorem` in `Dao.Core` references `Dao.Core.Meta`; the pillar/refines
index is verified solely via `#guard_msgs in #eval Dao.Core.Meta.formatPillarIndex`.
-/

/--
info: "[pillar]\nP1 obstruction Dao.Core.Boundaries.ParamIndep.notEntails\nP1 obstruction Dao.Core.Boundaries.soundPrefixMonitorPassesBad\nP2 construction Dao.Core.CausalPosetAndFeedback.discreteSmallGainUniformBound\nP2 obstruction Dao.Core.CausalPosetAndFeedback.positiveFeedbackGainGtOneEscapes\nP2 construction Dao.Core.CausalPosetAndFeedback.properTimeReverseTriangle\nP3 construction Dao.Core.CausalPosetAndFeedback.spacelikeDisjointFootprintsCommute\nP1 obstruction Dao.Core.CausalPosetAndFeedback.spacelikeNoCausalChain\nP3 construction Dao.Core.Composition.VSimulation.absorbingRadiusTransfer\nP3 obstruction Dao.Core.Composition.totalRefutesCrossedRelations\nP3 obstruction Dao.Core.CoproductAndCovering.coverTwistHolonomyRefutesGlue\nP3 construction Dao.Core.CoproductAndCovering.globalGlueIffCompatCocone\nP2 construction Dao.Core.CoproductAndCovering.rankedExecPromotesToTotal\nP1 obstruction Dao.Core.DifferentialRing.diffDomainGuardBlocksZeroLn\nP2 construction Dao.Core.DifferentialRing.symDerivEqDualEval\nP1 obstruction Dao.Core.GroupFactorization.ambientSidechannelRefutesNaiveShuTransfer\nP1 construction Dao.Core.GroupFactorization.equivHomFactorizesGuiQiShu\nP2 construction Dao.Core.GroupFactorization.writeIsolatedShuTransfersLaw\nP1 obstruction Dao.Core.Observation.agreeRefutesClosedCert\nP1 construction Dao.Core.Observation.wideningRefinesSeparates\nP4 construction Dao.Core.Openness.Unfolds.neverReturns\nP4 construction Dao.Core.Openness.endogenousSigmaGenesis\nP4 obstruction Dao.Core.Openness.gapUnsaid\nP2 obstruction Dao.Core.Persistence.lateMarginBreach\nP2 construction Dao.Core.Persistence.neutralPairGfpViability\nP4 construction Dao.Core.ScaleUnit.macroZiBoundedRehearsalSection\nP3 obstruction Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection\nP1 obstruction Dao.Core.ScaleUnit.yunSplitBreaksMacroZi\nP1 construction Dao.Core.ScaleUnit.ziCoherenceIffYunNoSplit\nP2 construction Dao.Core.ScaleUnit.ziComposeEmergesMacroZi\nP2 obstruction Dao.Core.ScaleUnit.ziDiscreteUnfedExhausts\nP1 construction Dao.Core.SituationOperator.situationNarrowComp\nP1 obstruction Dao.Core.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient\nP1 construction Dao.Core.SurgicalIntervention.surgicalQuotientExistsIff\n[refines]\nDao.Core.CoproductAndCovering.coverTwistHolonomyRefutesGlue -> Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection\nDao.Core.CoproductAndCovering.horizonAtlasGlobalIffCoverGlue -> Dao.Core.ScaleUnit.HorizonAtlas.globalIffPairwiseAgree\nDao.Core.Observation.wideningRefinesSeparates -> Dao.Core.Observation.agreeRefutesClosedCert\nDao.Core.Openness.Unfolds.neverReturns -> Dao.Core.Openness.gapUnsaid\nDao.Core.Openness.endogenousSigmaGenesis -> Dao.Core.Openness.gapUnsaid\nDao.Core.ScaleUnit.ziCoherenceIffYunNoSplit -> Dao.Core.Observation.agreeRefutesClosedCert\nDao.Core.ScaleUnit.ziComposeEmergesMacroZi -> Dao.Core.Persistence.neutralPairGfpViability\nDao.Core.SituationOperator.compareVerdictEquivFiberSplit -> Dao.Core.Observation.agreeRefutesClosedCert"
-/
#guard_msgs in
#eval Dao.Core.Meta.formatPillarIndex
