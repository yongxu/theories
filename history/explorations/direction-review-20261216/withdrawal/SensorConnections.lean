import SuppliedLimit

/-! Follow the measured source, the actual deadlines, and the comparison
without a message. Importing a file alone is not evidence of using it. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (goal, needed) in [
      (``ReturnSensor.reversal, [``ContactEntry.detector, ``ContactEcho.recovered,
          ``ContactEcho.erased, ``PatchChoice.emitted, ``PatchChoice.budget]),
      (``AccuracyFloor.upper, [``LateRead.probForm, ``LateRead.totalProb,
          ``ReturnSensor.reduction, ``PatchControls.allowed, ``PatchControls.faithfulIff,
          ``PendingEntry.togetherIff]),
      (``AccuracyFloor.attained, [``ReturnSensor.realized, ``LateRead.project,
          ``ContactEntry.detector, ``PatchControls.allowed]),
      (``ReaderLimit.restored, [``AnotherReader.reads, ``AnotherReader.cost,
          ``AccuracyFloor.upper, ``AccuracyFloor.attained, ``EncounterRenewal.serviceIff]),
      (``SuppliedLimit.upper, [``SharedLamp.beforeWrite,``FixedContact.supply,
          ``SuppliedPatch.two,``SuppliedPatch.samePrice,``ReturnSensor.used,
          ``LateRead.probForm,``ContactEcho.recovered,``AccuracyFloor.upper]),
      (``SuppliedLimit.attained, [``SuppliedLimit.depleted,``SuppliedLimit.holds,
          ``AccuracyFloor.attained,``ReturnSensor.realized,``PatchControls.allowed]),
      (``ReaderLimit.withoutSignal, [``AnotherReader.check, ``AnotherReader.cost,
          ``AnotherReader.reads, ``KeptAfterLoss.startEq])] do
    let deps := WenBridges.Guard.reach env goal
    for req in needed do
      unless deps.contains req do
        throwError "{goal} no longer reaches {req}"
    logInfo m!"{goal}: dependencies checked"
