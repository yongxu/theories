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
import Dao.Core.Structure.CoupledWeb
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.EncounterSediment
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.ProcessTransfer
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.SymmetryComposition
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.ZiOperator
import Dao.Core.Communication.AdaptiveSerialSync
import Dao.Core.Communication.Segments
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
# The spine: the kernel and what other results are built on

`Dao.Core.Kernel` gives one unit and one operator. The spine adds three questions:

* `Dao.Core.Dissipation`: what does keeping a guard cost, and how long does the reserve last?
* `Dao.Core.Structure`: what do maps between processes preserve, and when do several units make one?
* `Dao.Core.Communication`: what must pass between a sender and a reader, and what is lost?

A module is on the spine when `formal/layers.toml` lists it as `spine`. Import `Dao.Core` for the
extensions, examples, number and language as well.
-/
