import LastPulse
import SuppliedPatch

/-! Check the original actuator, the old four-neighbour supply and the
actual terminal witnesses. Imported names alone are not sufficient. -/

open Lean in
run_cmd do
  let env ← getEnv
  for (goal, required) in [
      (``SharedLamp.contact, [``SharedLamp.together, ``FixedContact.supply,
          ``FixedContact.sendL, ``FixedContact.sendR, ``LivingRecord.again]),
      (``SharedHandoff.threshold, [``SharedHandoff.start, ``SharedLamp.written,
          ``SharedLamp.contact, ``Retest.recordAndAct, ``Retest.sufficientIff,
          ``SupplyTrace.witness, ``SupplyTrace.loss, ``SharedVisits.charged,
          ``PendingEntry.togetherIff, ``EncounterEntry.execStep]),
      (``SharedHandoff.previous, [``SharedHandoff.threshold,``KeptAfterLoss.threshold]),
      (``LastPulse.unchanged, [``SharedVisits.run,``LastPulse.watch,``SharedHandoff.start]),
      (``LastPulse.reads, [``SharedHandoff.threshold,``LastPulse.used,``LastPulse.stepSeen,
          ``FixedContact.sendR,``SharedLamp.sends]),
      (``LastPulse.necessary, [``LastPulse.collision,``LastPulse.stepSeen,``SharedHandoff.entry]),
      (``SuppliedPatch.two, [``SharedLamp.beforeWrite,``SuppliedPatch.strike,``SuppliedPatch.sent,
          ``PatchChoice.applyLight,``GuidedVisit.query,``EncounterEntry.execStep])] do
    let deps := WenBridges.Guard.reach env goal
    for req in required do
      unless deps.contains req do
        throwError "{goal} no longer reaches {req}"
    logInfo m!"{goal}: dependencies checked"
