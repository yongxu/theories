import ProofAudit
import RelayChecks

run_cmd Audit.auditModules [
  `FreshRelay, `Durations, `LastChoice, `LocalReadings,
  `PulseRelay, `RemainingField, `RelayChecks
]
