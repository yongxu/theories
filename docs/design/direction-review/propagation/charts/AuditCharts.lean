import ProofAudit
import LightTracks
import OneClock
import ChartEnergy
import LoopLoss
import TimeMargin
import ReadingDimension

run_cmd Audit.auditModules [
  `Overlap, `Conformal, `CompatibleReadings, `ConnectionChange,
  `FieldChange, `CurvatureChange, `InvariantLaw, `TwoCourses,
  `Trajectory, `MatchedTracks, `OneClock, `Retiming,
  `LightParameter, `LightTracks, `ChartEnergy, `CausalPieces,
  `ClockFence, `TravelTime, `TimeBound, `ShortWindows,
  `Margin, `OuterClock, `FirstTangent, `LaunchVelocity,
  `OrderCone, `TimeMargin, `OrderWindow, `InteriorReturn,
  `OrderReturn, `OrderEither, `LoopFrame, `LoopStep,
  `LoopSquare, `LoopLoss, `ConeBounds, `RoomLimit,
  `SetOut, `LocalRank, `ClockRooms, `WatchBracket,
  `OpeningClock, `UnevenTicks, `ReadingDimension
]
