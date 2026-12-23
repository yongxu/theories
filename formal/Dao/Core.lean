import Dao.Core.Spine
import Dao.Core.Structure.CausalPoset
import Dao.Core.Structure.ChoiceScope
import Dao.Core.Structure.CoupledEndogenousRevision
import Dao.Core.Structure.GaugeAndCompositionalAtlas
import Dao.Core.Structure.GluingObstruction
import Dao.Core.Structure.HeytingCoproduct
import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.MacroUnit
import Dao.Core.Structure.OpenRevision
import Dao.Core.Structure.RecursiveUnit
import Dao.Core.Communication.CrossModelResourceControl
import Dao.Core.Communication.Completion
import Dao.Core.Communication.ProjectionAudit
import Dao.Core.Communication.SignalDecoderDuality
import Dao.Core.Communication.SignalOrigin
import Dao.Core.Communication.TotalCostPhaseMap
import Dao.Core.Communication.TribalCutAlignment
import Dao.Core.Communication.TwoSpeedCompression
import Dao.Core.Structure.Vocabulary
import Dao.Core.Models.LandedCatch
import Dao.Core.Models.LivingUnit
import Dao.Core.Models.LosableUnit
import Dao.Core.Models.Witnesses
import Dao.Core.Number.ComplexAlgebra
import Dao.Core.Number.ComplexGenesis
import Dao.Core.Number.CounterMachine
import Dao.Core.Number.ModalFixpoint
import Dao.Core.Number.NumberArithmetic
import Dao.Core.Number.NumberGenesis
import Dao.Core.Number.ScaleObstructions
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.ZeroBoundary
import Dao.Core.WenSemantics.CoreKernelMeta
import Dao.Core.WenSemantics.DifferentialRing
import Dao.Core.WenSemantics.FocusCombinators
import Dao.Core.WenSemantics.GradableScaleDrift
import Dao.Core.WenSemantics.GrammarDynamicsMap
import Dao.Core.WenSemantics.RehearsalAndMing
import Dao.Core.WenSemantics.SituationOperator
import Dao.Core.WenSemantics.XingDependentMeta
import Dao.Core.WenSemantics.XingEnvBoundary
import Dao.Core.WenSemantics.XingInductiveMeta
import Dao.Core.WenSemantics.XingUnifiedMeta
import Dao.Core.Extensions.AdaptiveHorizons
import Dao.Core.Extensions.AttentionAndCompression
import Dao.Core.Extensions.CompoundDynamics
import Dao.Core.Extensions.ImpermanentBecoming
import Dao.Core.Extensions.IntersubjectiveField

/-!
# Canonical `Dao.Core` Nucleus Barrel (`0`-Axiom `Init`-Only)

Re-exports Rank 0 `Dao.Core` across its 8 sub-namespaces (`Kernel`, `Dissipation`,
`Structure`, `Communication`, `Models`, `Number`, `WenSemantics`, `Extensions`) plus
top-level `Dao.Core.Meta` (sole `Lean`-importing Core module).

Usage rule: zero `def` or `theorem` in `Dao.Core` references `Dao.Core.Meta`;
axiom purity, `.injEq` closure, and `@[pillar]`/`@[refines]`/`@[analogous_to]`
are verified directly by `Dao.Test.Axioms`.
-/
