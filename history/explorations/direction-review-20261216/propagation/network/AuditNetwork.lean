import ProofAudit
import SharpSplit
import Density
import Legs
import Offsets

run_cmd Audit.auditModules [
  `Switches, `Lines, `Programs, `Location,
  `Catalog, `SameLog, `ExactRate, `Interaction,
  `FiniteReach, `SharpSplit, `Credits, `Services,
  `Faces, `Directions, `Periodic, `Density,
  `Legs, `Offsets
]
