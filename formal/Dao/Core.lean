import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Openness
import Dao.Core.Boundaries
import Dao.Core.SituationOperator
import Dao.Core.Witnesses

/-!
# Canonical `Dao.Core` Nucleus Barrel (`0`-Axiom `Init`-Only)

Re-exports the entire `Dao.Core` Rank-0 nucleus (`Meta`, `Arithmetic`, `Unfolding`, `Observation`,
`Persistence`, `Composition`, `Openness`, `Boundaries`, `SituationOperator`, `Witnesses`).

Usage rule: zero `def` or `theorem` in `Dao.Core` references `Dao.Core.Meta`; the pillar/refines
index is verified solely via `#guard_msgs in #eval Dao.Core.Meta.formatPillarIndex`.
-/

/--
info: "[pillar]\nP1 obstruction Dao.Core.Boundaries.ParamIndep.notEntails\nP1 obstruction Dao.Core.Boundaries.soundPrefixMonitorPassesBad\nP3 construction Dao.Core.Composition.VSimulation.absorbingRadiusTransfer\nP3 obstruction Dao.Core.Composition.totalRefutesCrossedRelations\nP1 obstruction Dao.Core.Observation.agreeRefutesClosedCert\nP1 construction Dao.Core.Observation.wideningRefinesSeparates\nP4 construction Dao.Core.Openness.Unfolds.neverReturns\nP4 obstruction Dao.Core.Openness.gapUnsaid\nP2 obstruction Dao.Core.Persistence.lateMarginBreach\nP2 construction Dao.Core.Persistence.neutralPairGfpViability\nP1 construction Dao.Core.SituationOperator.situationNarrowComp\n[refines]\nDao.Core.Observation.wideningRefinesSeparates -> Dao.Core.Observation.agreeRefutesClosedCert\nDao.Core.Openness.Unfolds.neverReturns -> Dao.Core.Openness.gapUnsaid\nDao.Core.SituationOperator.compareVerdictEquivFiberSplit -> Dao.Core.Observation.agreeRefutesClosedCert"
-/
#guard_msgs in
#eval Dao.Core.Meta.formatPillarIndex
