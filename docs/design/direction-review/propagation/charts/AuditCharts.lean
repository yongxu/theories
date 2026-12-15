import ProofAudit
import LightTracks
import OneClock
import ChartEnergy

run_cmd Audit.auditModules [
  `Overlap, `Conformal, `CompatibleReadings, `ConnectionChange,
  `FieldChange, `CurvatureChange, `InvariantLaw, `TwoCourses,
  `Trajectory, `MatchedTracks, `OneClock, `Retiming,
  `LightParameter, `LightTracks, `ChartEnergy
]
