import Dao.Core.Spine
import Dao.Core.Dissipation.CatalyticBlock
import Dao.Core.Dissipation.CatalyticComposition
import Dao.Core.Dissipation.Fairness
import Dao.Core.Structure.CausalAbstraction
import Dao.Core.Structure.CausalPoset
import Dao.Core.Structure.ChoiceAfterExtension
import Dao.Core.Structure.ChoiceScope
import Dao.Core.Structure.CompositionalRefinementCost
import Dao.Core.Structure.ContextualCausalOrder
import Dao.Core.Structure.CoupledEndogenousRevision
import Dao.Core.Structure.CoupledWeb
import Dao.Core.Structure.FalsifiabilityBoundary
import Dao.Core.Structure.GaugeAndCompositionalAtlas
import Dao.Core.Structure.GluingObstruction
import Dao.Core.Structure.HandoffQuery
import Dao.Core.Structure.HeytingCoproduct
import Dao.Core.Structure.HypergraphGluing
import Dao.Core.Structure.MacroUnit
import Dao.Core.Structure.OpenInterfaceContracts
import Dao.Core.Structure.OpenRevision
import Dao.Core.Structure.RecordedFeeding
import Dao.Core.Structure.RecursiveUnit
import Dao.Core.Structure.RefinementDelayPhase
import Dao.Core.Structure.ReserveDuration
import Dao.Core.Structure.StandardSoundness
import Dao.Core.SelfKeeping.CapacityAndConversion
import Dao.Core.SelfKeeping.ComingBack
import Dao.Core.SelfKeeping.GoingOn
import Dao.Core.SelfKeeping.MutualMaking
import Dao.Core.SelfKeeping.Rebuilding
import Dao.Core.SelfKeeping.Renewal
import Dao.Core.SelfKeeping.RunningDown
import Dao.Core.SelfKeeping.SelfKeeping
import Dao.Core.SelfKeeping.Upkeep
import Dao.Core.Communication.AdaptiveSerialSync
import Dao.Core.Communication.AsyncInterleaving
import Dao.Core.Communication.CrossModelResourceControl
import Dao.Core.Communication.CrossModelTransfer
import Dao.Core.Communication.CausalGraphOrigin
import Dao.Core.Communication.Completion
import Dao.Core.Communication.EndogenousCutEmergence
import Dao.Core.Communication.FallibleInquiryBounds
import Dao.Core.Communication.LocalRegeneration
import Dao.Core.Communication.MonistCoEmergence
import Dao.Core.Communication.NondetSerialSync
import Dao.Core.Communication.OperatorGenesis
import Dao.Core.Communication.ProbeCycle
import Dao.Core.Communication.ProjectionAudit
import Dao.Core.Communication.RepairEvidence
import Dao.Core.Communication.Segments
import Dao.Core.Communication.SerialStream
import Dao.Core.Communication.SignalCapacityAndWires
import Dao.Core.Communication.SignalOrigin
import Dao.Core.Communication.SubsystemFactorization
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
import Dao.Core.WenSemantics.DifferentialRing
import Dao.Core.WenSemantics.FocusCombinators
import Dao.Core.WenSemantics.GradableScaleDrift
import Dao.Core.WenSemantics.GrammarDynamicsMap
import Dao.Core.WenSemantics.RehearsalAndMing
import Dao.Core.WenSemantics.SituationOperator
import Dao.Core.WenSemantics.XingConvSound
import Dao.Core.WenSemantics.XingDesc
import Dao.Core.WenSemantics.XingDescCheck
import Dao.Core.WenSemantics.XingNbeCheck
import Dao.Core.WenSemantics.XingDescTyping
import Dao.Core.WenSemantics.XingEnvBoundary
import Dao.Core.WenSemantics.XingInferSound
import Dao.Core.WenSemantics.XingUnifiedMeta
import Dao.Core.Extensions.AdaptiveHorizons
import Dao.Core.Extensions.AttentionAndCompression
import Dao.Core.Extensions.CompoundDynamics
import Dao.Core.Extensions.ImpermanentBecoming
import Dao.Core.Extensions.IntersubjectiveField
import Dao.Core.Extensions.SituatedProjection
import Dao.Core.Extensions.StrategicMultiAgent

/-!
# Core

Everything here is proved without axioms and without Mathlib. Start with `Dao.Core.Kernel`, which
holds the unit and the operator. `Dao.Core.Spine` adds what other results are built on. The rest
of this file imports the extensions:

* `Structure` and `Communication`: further ways units combine, change and exchange signs;
* `Models`: small concrete worlds that show the definitions at work;
* `Number`: how counting, order and arithmetic arise from steps and readings;
* `WenSemantics`: the language 文 and the metatheory of its checker;
* `Extensions`: applications that need several of the above.

`Dao.Core.Meta` provides the attributes used to index theorems. It is the only Core module that
imports `Lean`, and `Dao.Test.Axioms` checks that no other declaration depends on it.
-/
