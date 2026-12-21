import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteReading
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Guarantee
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.CommonReading
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Openness
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Dissipation.MarginTransfer
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Structure.CausalCompression
import Dao.Core.Structure.CausalPoset
import Dao.Core.Structure.CoupledWeb
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.HeytingCoproduct
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.MacroUnit
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.ZiOperator
import Dao.Core.Communication.AdaptiveSerialSync
import Dao.Core.Communication.Completion
import Dao.Core.Communication.CrossModelResourceControl
import Dao.Core.Communication.CrossModelTransfer
import Dao.Core.Communication.LocalDependence
import Dao.Core.Communication.LocalRegeneration
import Dao.Core.Communication.NondetSerialSync
import Dao.Core.Communication.OperatorGenesis
import Dao.Core.Communication.ProbeCycle
import Dao.Core.Communication.RepairEvidence
import Dao.Core.Communication.SerialStream
import Dao.Core.Models.LandedCatch
import Dao.Core.Models.LivingUnit
import Dao.Core.Models.LosableUnit
import Dao.Core.Models.Witnesses
import Dao.Core.Number.CounterMachine
import Dao.Core.Number.ModalFixpoint
import Dao.Core.Number.NumberArithmetic
import Dao.Core.Number.NumberGenesis
import Dao.Core.Number.ScaleObstructions
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.ZeroBoundary
import Dao.Core.WenSemantics.DifferentialRing
import Dao.Core.WenSemantics.FocusCombinators
import Dao.Core.WenSemantics.RehearsalAndMing
import Dao.Core.WenSemantics.SituationOperator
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
