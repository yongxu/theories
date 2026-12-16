import ProofAudit
import HorizonLaw
import Signals
import BasisIndependence
import TensorProductRule

run_cmd Audit.auditModules [
  `Derivations, `FrameBracket, `LorentzBasis, `MetricResolution,
  `ResolutionSmooth, `ResolutionRates, `Koszul,
  `SmoothConnection, `FrameCurvature, `TraceBasis, `CurvatureSymmetry,
  `CurvatureDerivative, `SecondBianchi, `Ricci, `Contract,
  `DerivativeSymmetry, `ContractedBianchi, `ScreenTrace, `VectorFields,
  `Deviation, `OpticalArea, `HorizonLaw, `Signals,
  `BasisIndependence, `TensorProductRule
]
