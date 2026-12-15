import ProofAudit
import QuarterRate
import OneCarrier

run_cmd Audit.auditModules [
  `ReturnTest, `DirectionDeck, `ProperControls, `FromReturn,
  `LocalMixing, `QuarterRate, `CountingLaw, `DarkShift,
  `BrightCut, `TwoAmplitudes, `ConeBlock, `RecoverBlock,
  `SpinReading, `ConeToQubit, `AdditiveEffects, `LabelDual,
  `WeightVector, `AllEffects, `OneCarrier
]
