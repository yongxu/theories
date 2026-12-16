import PaidEvidence
import ThresholdMenu

/-! Check actual use of the learner, the old decision kernel,
the archived inquiry tree and the prepayment ledger. -/

open Lean in
run_cmd do
  let env ← getEnv
  let wen := ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers
  for (goal, required) in [
      (``NamedRecovery.boundary, [``SourceMass.select, ``Support.recover,
         ``NamedRecovery.indistinguishable, ``NamedRecovery.remaining]),
      (``SharedYield.twoBooks, [``NamedRecovery.learn, ``SharedYield.blind,
         ``SharedYield.identical, ``SharedYield.value, ``Linked.lastsIff]),
      (``SharedYield.fifteenth, [``Linked.needIff, ``SharedYield.withdrawB]),
      (``AmountPrice.oneBit, [wen, ``Revocable.alphabet, ``SharedYield.pay, ``SharedYield.blind]),
      (``AmountPrice.arbitrary, [wen, ``Revocable.alphabet, ``SharedYield.withdrawB]),
      (``ThresholdMenu.price, [wen, ``Revocable.alphabet, ``ThresholdMenu.side,
          ``ThresholdMenu.represents, ``AmountPrice.noHelp]),
      (``PaidEvidence.frontier, [wen, ``EncounterEntry.runTree, ``SharedYield.value,
          ``AmountPrice.priceIff, ``Linked.lastsIff, ``ShortPaths.bottleneck, ``ShortPaths.short,
          ``PaidEvidence.reserve, ``PaidEvidence.paths, ``PaidEvidence.reveals]),
      (``PaidEvidence.life, [wen, ``EncounterEntry.runTree, ``SharedYield.value,
          ``AmountPrice.persistsIff, ``Linked.lastsIff, ``PaidEvidence.onceReads])] do
    let deps := WenBridges.Guard.reach env goal
    for req in required do
      unless deps.contains req do
        throwError "{goal} no longer reaches {req}"
    logInfo m!"{goal}: dependencies checked"
