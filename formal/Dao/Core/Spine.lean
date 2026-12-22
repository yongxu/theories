import Dao.Core.Kernel
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Dissipation.MarginTransfer
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Structure.Carrier
import Dao.Core.Structure.CausalCompression
import Dao.Core.Structure.CausalPoset
import Dao.Core.Structure.ChoiceScope
import Dao.Core.Structure.CoupledWeb
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.GluingObstruction
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.HeytingCoproduct
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.MacroUnit
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.OpenRevision
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.RecursiveUnit
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.SymmetryComposition
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.Vocabulary
import Dao.Core.Structure.ZiOperator
import Dao.Core.Communication.AdaptiveSerialSync
import Dao.Core.Communication.Segments
import Dao.Core.Communication.CrossModelResourceControl
import Dao.Core.Communication.CrossModelTransfer
import Dao.Core.Communication.LocalDependence
import Dao.Core.Communication.LocalRegeneration
import Dao.Core.Communication.NondetSerialSync
import Dao.Core.Communication.OperatorGenesis
import Dao.Core.Communication.ProbeCycle
import Dao.Core.Communication.RepairEvidence
import Dao.Core.Communication.SerialStream
import Dao.Core.Communication.SharedSigns

/-!
# Core theory

Extend `Dao.Core.Kernel` with dissipation, structure and communication.
Import `Dao.Core` for examples, number, language semantics and extensions.
-/
