import ProofAudit
import NineGaps
import Components
import TwoTests
import StationPair
import LocalGates
import UniqueRate
import SameFront

run_cmd Audit.auditModules [
  `MovingInputs, `InitialBundle, `FreeFall, `AlongRay,
  `RootArea, `Gram, `Increments, `FluxInput,
  `Reading, `NineGaps, `Alternating, `MetricChange,
  `FreeField, `FieldChangeAtPoint, `FieldSource, `LightModes,
  `Waves, `ModeScreen, `OneJet, `ReadPolarization,
  `ScalarProbe, `Constitutive, `Components, `TwoTests,
  `BeamStress, `OrdinaryField, `NullFront, `FrontRates,
  `OpticalLaw, `StraightRay, `TraceEstimate, `Expansion,
  `RestTrace, `LastRate, `ShapeTest, `NoElectric,
  `LightFlux, `FromEnergy, `Widening, `PencilRates,
  `PencilField, `PencilLaunch, `BoundaryWave, `Five,
  `PhysicalEnergy, `RadialDirection, `RadialFront, `SignalLabel,
  `RadialAmplitude, `TwoStations, `RadialVector, `AngularRecord,
  `TwoDials, `FirstTurn, `AngularGradient, `AngularIdentities,
  `WedgeChange, `Superpose, `Sector, `TurningField,
  `SectorValue, `StationaryAxes, `QuarterTurn, `StationPair,
  `Passage, `Redshift, `ZeroCrossing, `TwoGates,
  `PulseTest, `OnePulse, `Flash, `FlashMeter,
  `FlashPair, `UniqueRate, `DoubleFlash, `LobeComparison,
  `MovingStation, `LocalGates, `PauseReadings, `LocalPause,
  `ScreenTraceLaw, `NullTransport, `FrameLevi, `PhaseGradient,
  `FrameMaxwell, `CurvedPulse, `GeneratorPassage, `CurvedTest,
  `RecognizeWave, `SameFront
]
