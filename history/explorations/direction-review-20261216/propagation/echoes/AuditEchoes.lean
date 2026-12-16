import ProofAudit
import DisplayDrift
import ExperimentRegion
import InertialChart

run_cmd Audit.auditModules [
  `FirstReturn, `SignalLeg, `DeformSignal, `PushSignal,
  `BoundaryRead, `EchoTimes, `FreeClocks, `TwoEchoes,
  `FlatClock, `ProperTime, `ClockSupport, `NoFlatReply,
  `GlidingClock, `FlatFit, `WhatToKeep, `EchoOrder,
  `MixSignal, `EchoConvexity, `SingleClock, `TwoFit,
  `FewestPulses, `TimingErrors, `RelabelClock, `RelabelReply,
  `InertialChart, `ExperimentRegion, `DisplayDrift
]
