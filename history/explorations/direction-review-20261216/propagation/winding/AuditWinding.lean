import ProofAudit
import MovedObserver
import MovedReflector
import OneExtraReading

run_cmd Audit.auditModules [
  `FlatCover, `Unreflected, `ClockLift, `CommonLift,
  `NoShortcut, `NullPlane, `SpacelikePeriod, `CylinderLines,
  `EveryWinding, `NineStamps, `Unbent, `OneExtraReading,
  `MovingDevice, `Coasting, `MovedObserver, `MovedReflector
]
