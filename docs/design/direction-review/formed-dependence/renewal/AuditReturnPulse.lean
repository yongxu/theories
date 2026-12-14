import ProofAudit
import LastSignal

run_cmd Audit.auditModules [
  `HandoffLimit, `LocalBalance, `UnfinishedPulse, `Residual, `UnitEnd, `Available,
  `Window, `Freedom, `Reaction, `TransferStar, `Renew, `FormAgain, `RunAgain,
  `Carried, `SharedMode, `Inside, `PulseReturn, `LastSignal
]
