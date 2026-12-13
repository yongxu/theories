import ClosedHandoff
import AnotherReader
import Handoff
import NamedSources

/-! Audit the dependencies of the stated results, not just the imports. -/

open Lean in
run_cmd do
  let env ← getEnv
  let wen := ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers
  for (goal, required) in [
      (``NamedSources.price, [wen, ``TwoSeeds.survivesIff, ``Revocable.closureIff]),
      (``Handoff.equalCost, [``Overlap.indistinguishable, ``Dao.Core.Continuation.sameOfClosed]),
      (``LaterNotice.recordIff, [``BeforeDelivery.receiptIff, ``AfterLoss.learned,
                               ``PendingEntry.togetherIff, ``Relearned.installed]),
      (``LaterNotice.linked, [``LaterNotice.erasure, ``LaterNotice.dispatch]),
      (``Retest.retestIff, [wen, ``Retest.unavoidable, ``Retest.advance, ``ActingNames.reached,
                           ``PendingEntry.togetherIff, ``ProtectAfterLoss.fourth]),
      (``Retest.bitIff, [``Retest.sameVisit, ``Retest.pair, ``Retest.execute]),
      (``Retest.nowIff, [``Retest.observed, ``Retest.recordAndAct, ``PendingEntry.togetherIff]),
      (``KeptAfterLoss.threshold, [wen, ``Retest.recordAndAct, ``ReturnVisit.lost,
         ``EncounterTrace.strikes, ``EncounterRenewal.oneWrite, ``Relearned.effects,
         ``PendingEntry.togetherIff, ``EncounterEntry.execStep]),
      (``KeptAfterLoss.localAnswer, [``ReturnVisit.localRead, ``LivingRecord.last,
         ``LivingRecord.written, ``KeptAfterLoss.threshold]),
      (``RepeatedRead.persists, [``GuidedVisit.drift, ``GuidedVisit.immediate,
         ``ReturnVisit.stepCharge, ``EncounterRenewal.oneWrite, ``RepeatedRead.price]),
      (``ClosedHandoff.repaired, [``KeptAfterLoss.startEq, ``GuidedVisit.retrying,
         ``Retest.sameVisit, ``PendingEntry.togetherIff, ``RepeatedRead.price]),
      (``ClosedHandoff.remembered, [``RememberAct.staysB, ``RememberAct.resume,
         ``GuidedVisit.drift, ``Retest.recordAndAct, ``RepeatedRead.price]),
      (``PatchChoice.budget, [``KeptAfterLoss.startEq, ``PatchChoice.nextInput,
         ``GuidedVisit.consult, ``PendingEntry.togetherIff]),
      (``PatchControls.allowed, [``PatchControls.trace, ``RememberAct.resume,
         ``GuidedVisit.consult, ``PendingEntry.togetherIff]),
      (``AnotherReader.noBit, [``AnotherReader.check, ``PatchChoice.service,
         ``EncounterEntry.execStep, ``RememberAct.history, ``PendingEntry.togetherIff]),
      (``ActingNames.three, [wen, ``Revocable.price, ``AfterLoss.policy, ``AfterLoss.replay,
                           ``Relearned.installed, ``EncounterEntry.execStep])] do
    let deps := WenBridges.Guard.reach env goal
    for req in required do
      unless deps.contains req do
        throwError "{goal} no longer reaches {req}"
    if required.contains wen && deps.contains ``Dao.Core.Observation.exactSummaryIffFibers then
      throwError "{goal} also reaches the Dao version of the report theorem"
    logInfo m!"{goal}: dependencies checked"
