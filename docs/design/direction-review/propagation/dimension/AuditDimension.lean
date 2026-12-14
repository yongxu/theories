import ProofAudit
import IndependentEnds
import Suffix

run_cmd Audit.auditModules [
  `Transverse, `OrderRecord, `SpareDirection, `OrderCriterion,
  `TwoTilts, `ContinuousFrame, `Orientation, `Reversal,
  `OneProbe, `Calibrated, `SingleRecord, `Coordinates,
  `HalfTurn, `Descent, `SmallChanges, `FramePath,
  `TurnPaths, `HandOff, `Reusable, `Bearing,
  `TwoFrames, `LengthMatters, `HandoffCode, `Decision,
  `Memory, `Suffix, `Transport, `IndependentEnds
]
