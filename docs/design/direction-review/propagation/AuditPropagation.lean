import ProofAudit
import Interference
import SparseGrowth
import ThinColumns

run_cmd Audit.auditModules [
  `ResponsePolynomial, `InitialPulse, `PropagationDepth, `DepthFromGrowth,
  `FirstArrival, `Interference, `Residual, `ResidualEstimate,
  `EndTest, `ExcitationCost, `PathWeights, `PathTable,
  `PathSignal, `ThresholdPath, `Echo, `ForkedTrack,
  `PairTable, `PairGrowth, `PairWitness, `PairSignal,
  `PairResult, `DefectWitness, `Persistence, `Spreading,
  `UniformLimit, `ThinColumns, `Padding, `WholeTable,
  `PaddedBounds, `FullGrowth, `NaturalComparison, `SparseGrowth
]
