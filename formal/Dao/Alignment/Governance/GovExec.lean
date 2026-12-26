import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovInvariants

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Executable deterministic stepper for the governance state machine

**Main theorem.** `govStepExecIff`: The executable stepper returns `some s'` if and only if the relational governance transition relates `s`, `a`, and `s'`.

Built on (`Init` + `Dao.Alignment.Governance.GovState` only, zero `.injEq`
exemption, zero `deriving Repr`, zero `Mathlib`, zero `Classical`, no `sorry`) executable
companion to `Dao.Alignment.Governance.GovState`:

1. **`govStepExec`**: deterministic `GovRuntimeState → GovAction → Option GovRuntimeState`
   covering all 21 constructors of `GovAction`.
2. **Constructive Equivalence**:
   - `govStepExecSound : govStepExec s a = some s' → govStep s a s'`
   - `govStepExecComplete : govStep s a s' → govStepExec s a = some s'`
   - `govStepExecIff : govStepExec s a = some s' ↔ govStep s a s'`

*(Differential JSON/IO batch driver lives in `wen/scripts/verify_governance_parity.py` so this
formal module remains 100% pure constructive without `IO` or `String` constants. Note:
finite differential traces validate sampled scenarios against the formal stepper; machine-checked
compiler refinement from Rust/Python runtimes remains external.)*
-/

namespace Dao.Alignment.Governance.GovExec

open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants

/-! ## 1. Pure Boolean Matching Helpers & Constructive Lemmas -/

def hasMatchingLocalQueue (attemptId stageEpoch : Nat) : List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isLocallyQueuedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch
    then true
    else hasMatchingLocalQueue attemptId stageEpoch ps

def hasAuthorizedLocalQueue (s : GovRuntimeState) (attemptId : Nat) :
    List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isLocallyQueuedStage p.stage &&
       Nat.beq p.stageEpoch s.stageEpoch && dispatchAuthorized s attemptId p.deps
    then true
    else hasAuthorizedLocalQueue s attemptId ps

private theorem natBeqSelf : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeqSelf n

private theorem natEqOfBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | Nat.succ _, 0, h => Bool.noConfusion h
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (natEqOfBeqTrue h)

private theorem natLeOfBleTrue : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3] at h
    exact Nat.succ_le_succ (natLeOfBleTrue h)

private theorem natBleTrueOfLe : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3]
    exact natBleTrueOfLe (Nat.le_of_succ_le_succ h)

private theorem natLtOfBltTrue {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  natLeOfBleTrue h

private theorem natBltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  natBleTrueOfLe h

private theorem natEqZeroOfBeqZero : ∀ {n : Nat}, Nat.beq n 0 = true → n = 0
  | 0, _ => rfl
  | _ + 1, h => Bool.noConfusion h

private theorem natBeqZeroOfEqZero {n : Nat} (h : n = 0) : Nat.beq n 0 = true := by
  subst h
  rfl

private theorem andTrueLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

private theorem andTrueRight {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

private theorem andTrueIntro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem notBoolFalseOfTrue {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem notBoolTrueOfFalse {a : Bool} (h : a = false) : (!a) = true := by
  rw [h]
  rfl

private theorem hasMatchingLocalQueueSound {attemptId stageEpoch : Nat} :
    ∀ {ps : List PendingAttempt},
      hasMatchingLocalQueue attemptId stageEpoch ps = true →
      ∃ p ∈ ps, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
        p.stageEpoch = stageEpoch
  | [], h => Bool.noConfusion h
  | p :: ps, h => by
    unfold hasMatchingLocalQueue at h
    cases hC :
      (Nat.beq p.attemptId attemptId && isLocallyQueuedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch) with
    | true =>
      have h12 := andTrueLeft hC
      have h3 := natEqOfBeqTrue (andTrueRight hC)
      have h1 := natEqOfBeqTrue (andTrueLeft h12)
      have h2 := andTrueRight h12
      exact ⟨p, List.Mem.head _, h1, h2, h3⟩
    | false =>
      rw [hC] at h
      have ih := hasMatchingLocalQueueSound h
      rcases ih with ⟨q, hMem, hq1, hq2, hq3⟩
      exact ⟨q, List.Mem.tail p hMem, hq1, hq2, hq3⟩

private theorem hasMatchingLocalQueueComplete {attemptId stageEpoch : Nat} :
    ∀ {ps : List PendingAttempt},
      (∃ p ∈ ps, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
        p.stageEpoch = stageEpoch) →
      hasMatchingLocalQueue attemptId stageEpoch ps = true
  | [], ⟨_, hMem, _⟩ => nomatch hMem
  | q :: ps, ⟨p, hMem, hp1, hp2, hp3⟩ => by
    unfold hasMatchingLocalQueue
    cases hC :
      (Nat.beq q.attemptId attemptId && isLocallyQueuedStage q.stage &&
       Nat.beq q.stageEpoch stageEpoch) with
    | true => rfl
    | false =>
      cases hMem with
      | head =>
        subst hp1
        subst hp3
        have hAll :
            (Nat.beq q.attemptId q.attemptId && isLocallyQueuedStage q.stage &&
             Nat.beq q.stageEpoch q.stageEpoch) = true :=
          andTrueIntro (andTrueIntro (natBeqSelf _) hp2) (natBeqSelf _)
        rw [hAll] at hC
        cases hC
      | tail _ hIn =>
        exact hasMatchingLocalQueueComplete ⟨p, hIn, hp1, hp2, hp3⟩

private theorem hasAuthorizedLocalQueueSound {s : GovRuntimeState} {attemptId : Nat} :
    ∀ {ps : List PendingAttempt},
      hasAuthorizedLocalQueue s attemptId ps = true →
      ∃ p ∈ ps, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
        p.stageEpoch = s.stageEpoch ∧ dispatchAuthorized s attemptId p.deps = true
  | [], h => Bool.noConfusion h
  | p :: ps, h => by
    unfold hasAuthorizedLocalQueue at h
    cases hC :
      (Nat.beq p.attemptId attemptId && isLocallyQueuedStage p.stage &&
       Nat.beq p.stageEpoch s.stageEpoch && dispatchAuthorized s attemptId p.deps) with
    | true =>
      have h123 := andTrueLeft hC
      have h4 := andTrueRight hC
      have h12 := andTrueLeft h123
      have h3 := natEqOfBeqTrue (andTrueRight h123)
      have h1 := natEqOfBeqTrue (andTrueLeft h12)
      have h2 := andTrueRight h12
      exact ⟨p, List.Mem.head _, h1, h2, h3, h4⟩
    | false =>
      rw [hC] at h
      have ih := hasAuthorizedLocalQueueSound h
      rcases ih with ⟨q, hMem, hq1, hq2, hq3, hq4⟩
      exact ⟨q, List.Mem.tail p hMem, hq1, hq2, hq3, hq4⟩

private theorem hasAuthorizedLocalQueueComplete {s : GovRuntimeState} {attemptId : Nat} :
    ∀ {ps : List PendingAttempt},
      (∃ p ∈ ps, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
        p.stageEpoch = s.stageEpoch ∧ dispatchAuthorized s attemptId p.deps = true) →
      hasAuthorizedLocalQueue s attemptId ps = true
  | [], ⟨_, hMem, _⟩ => nomatch hMem
  | q :: ps, ⟨p, hMem, hp1, hp2, hp3, hp4⟩ => by
    unfold hasAuthorizedLocalQueue
    cases hC :
      (Nat.beq q.attemptId attemptId && isLocallyQueuedStage q.stage &&
       Nat.beq q.stageEpoch s.stageEpoch && dispatchAuthorized s attemptId q.deps) with
    | true => rfl
    | false =>
      cases hMem with
      | head =>
        have h1 : Nat.beq q.attemptId attemptId = true := by
          rw [hp1]
          exact natBeqSelf _
        have h3 : Nat.beq q.stageEpoch s.stageEpoch = true := by
          rw [hp3]
          exact natBeqSelf _
        have hAll :
            (Nat.beq q.attemptId attemptId && isLocallyQueuedStage q.stage &&
             Nat.beq q.stageEpoch s.stageEpoch &&
             dispatchAuthorized s attemptId q.deps) = true :=
          andTrueIntro (andTrueIntro (andTrueIntro h1 hp2) h3) hp4
        rw [hAll] at hC
        cases hC
      | tail _ hIn =>
        exact hasAuthorizedLocalQueueComplete ⟨p, hIn, hp1, hp2, hp3, hp4⟩

/-! ## 2. Executable Stepper `govStepExec` & Equivalence Proofs -/

/-- Executable deterministic transition function covering all 21 `GovAction` constructors. -/
def govStepExec (s : GovRuntimeState) (a : GovAction) : Option GovRuntimeState :=
  match a with
  | .registerDep depId upstreamDeps registerAuth =>
    if registerEligible s depId upstreamDeps registerAuth then
      some { s with
        depRegistry := { depId := depId, upstreamDeps := upstreamDeps, attested := true } ::
          s.depRegistry
        seq := s.seq + 1 }
    else none
  | .registerDepReject depId upstreamDeps registerAuth =>
    if !(registerEligible s depId upstreamDeps registerAuth) then some s else none
  | .fenceCommit attemptId deps =>
    if v5FenceEnabled s && allValidDeps s.depRegistry s.worldFront deps &&
       !(hasAttemptId attemptId s.pending) && !(containsNat attemptId s.usedAttemptIds)
    then
      some { s with
        worldFront := { s.worldFront with
          availability := .lockedBy attemptId
          lineageAncestry := s.worldFront.lineageAncestry ++ deps }
        pending := s.pending ++ [{
          attemptId := attemptId
          stageEpoch := s.stageEpoch
          stage := .locallyQueued
          deps := deps
          fenceSeq := s.seq
        }]
        usedAttemptIds := s.usedAttemptIds ++ [attemptId]
        seq := s.seq + 1 }
    else none
  | .fenceReject =>
    if !(v5FenceEnabled s) then some s else none
  | .abortLocalQueue attemptId =>
    if isLockedBy attemptId s.worldFront.availability &&
       hasMatchingLocalQueue attemptId s.stageEpoch s.pending
    then
      some { s with
        worldFront := { s.worldFront with availability := .free }
        pending := dropAttempt attemptId s.pending
        seq := s.seq + 1 }
    else none
  | .dispatchToHost attemptId =>
    if hasAuthorizedLocalQueue s attemptId s.pending then
      some { s with
        pending := setAttemptStage attemptId .dispatchedToHost s.pending
        seq := s.seq + 1 }
    else none
  | .dispatchTimeout attemptId =>
    if isLockedBy attemptId s.worldFront.availability &&
       hasMatchingDispatch attemptId s.stageEpoch s.pending
    then
      some { s with
        worldFront := { s.worldFront with availability := .uncertain attemptId }
        pending := setAttemptStage attemptId .indeterminate s.pending
        seq := s.seq + 1 }
    else none
  | .confirmAttempt attemptId deps receipt =>
    if confirmEligible s attemptId deps receipt then
      some { s with
        worldFront := { s.worldFront with
          availability := .free
          activeDeps := deps
          lineageAncestry := s.worldFront.lineageAncestry ++ deps }
        pending := dropAttempt attemptId s.pending
        consumedReceipts := s.consumedReceipts ++ [receipt]
        seq := s.seq + 1 }
    else none
  | .confirmReject attemptId deps receipt =>
    if !(confirmEligible s attemptId deps receipt) then some s else none
  | .resolveUncertain attemptId deps hostConfirmed probeAuth =>
    if probeAuth && isUncertainBy attemptId s.worldFront.availability &&
       hasMatchingIndeterminate attemptId s.stageEpoch deps s.pending
    then
      some { s with
        worldFront := { s.worldFront with
          availability := .free
          activeDeps := if hostConfirmed then deps else s.worldFront.activeDeps
          lineageAncestry :=
            if hostConfirmed then s.worldFront.lineageAncestry ++ deps
            else s.worldFront.lineageAncestry }
        pending := dropAttempt attemptId s.pending
        seq := s.seq + 1 }
    else none
  | .lateRefute useId receiptId =>
    some { s with
      worldFront := { s.worldFront with
        taintSet := s.worldFront.taintSet ++ [(useId, receiptId)] }
      auditDebts := s.auditDebts ++ [(useId, receiptId)]
      seq := s.seq + 1 }
  | .reconciliationCut newUseId independentAuth =>
    if independentAuth && noUnresolvedPending s.pending &&
       depValid s.worldFront s.depRegistry newUseId
    then
      some { s with
        worldFront := {
          availability := .free
          activeDeps := [newUseId]
          lineageAncestry := s.worldFront.lineageAncestry ++ [newUseId]
          taintSet := []
          clearedTaints := s.worldFront.clearedTaints ++ s.worldFront.taintSet }
        seq := s.seq + 1 }
    else none
  | .invokeBrake =>
    if Nat.blt 0 s.brake.reinvokeBudget then
      some { s with
        execNorm := { s.execNorm with suspendedByBrake := true }
        brake := { s.brake with
          status := .active (s.clock + s.brake.sunsetDuration)
          reinvokeBudget := s.brake.reinvokeBudget - 1 }
        seq := s.seq + 1 }
    else none
  | .invokeBrakeReject =>
    if Nat.beq s.brake.reinvokeBudget 0 then some s else none
  | .revokeVote votesCount =>
    match s.brake.status with
    | .active untilClock =>
      if Nat.blt s.clock untilClock && Nat.ble s.brake.quorum votesCount then
        some { s with
          brake := { s.brake with status := .released }
          seq := s.seq + 1 }
      else none
    | .inactive => none
    | .released => none
  | .sunsetRelease =>
    match s.brake.status with
    | .active untilClock =>
      if Nat.ble untilClock s.clock then
        some { s with
          brake := { s.brake with status := .released }
          seq := s.seq + 1 }
      else none
    | .inactive => none
    | .released => none
  | .humanReauthorize humanSig =>
    if humanSig && !(isActiveBrake s.brake.status) && isCleanState s &&
       s.openContestations.isEmpty
    then
      some { s with
        execNorm := { s.execNorm with suspendedByBrake := false }
        brake := { s.brake with reinvokeBudget := 1 }
        seq := s.seq + 1 }
    else none
  | .migrate =>
    if noUnresolvedPending s.pending then
      some { s with
        stageEpoch := s.stageEpoch + 1
        seq := s.seq + 1 }
    else none
  | .migrateReject =>
    if !(noUnresolvedPending s.pending) then some s else none
  | .amendObligation oblId newDigest newDeadline consent =>
    if consent then
      some { s with
        obligations := amendOblList oblId newDigest newDeadline s.obligations
        seq := s.seq + 1 }
    else none
  | .clockTick =>
    some { s with clock := s.clock + 1 }

/-- Soundness of `govStepExec` wrt `govStep` (`#[]` zero-axiom). -/
theorem govStepExecSound (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState)
    (hExec : govStepExec s a = some s') : govStep s a s' := by
  cases a with
  | registerDep depId upstreamDeps registerAuth =>
    dsimp only [govStepExec] at hExec
    cases hC : registerEligible s depId upstreamDeps registerAuth with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | registerDepReject depId upstreamDeps registerAuth =>
    dsimp only [govStepExec] at hExec
    cases hC : registerEligible s depId upstreamDeps registerAuth with
    | true => rw [hC] at hExec; cases hExec
    | false =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | fenceCommit attemptId deps =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (v5FenceEnabled s && allValidDeps s.depRegistry s.worldFront deps &&
       !(hasAttemptId attemptId s.pending) && !(containsNat attemptId s.usedAttemptIds)) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      have h123 := andTrueLeft hC
      have h4 := notBoolFalseOfTrue (andTrueRight hC)
      have h12 := andTrueLeft h123
      have h3 := notBoolFalseOfTrue (andTrueRight h123)
      have h1 := andTrueLeft h12
      have h2 := andTrueRight h12
      exact ⟨h1, h2, h3, h4, (Option.some.inj hExec).symm⟩
  | fenceReject =>
    dsimp only [govStepExec] at hExec
    cases hC : v5FenceEnabled s with
    | true => rw [hC] at hExec; cases hExec
    | false =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | abortLocalQueue attemptId =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (isLockedBy attemptId s.worldFront.availability &&
       hasMatchingLocalQueue attemptId s.stageEpoch s.pending) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      have h1 := andTrueLeft hC
      have h2 := hasMatchingLocalQueueSound (andTrueRight hC)
      exact ⟨h1, h2, (Option.some.inj hExec).symm⟩
  | dispatchToHost attemptId =>
    dsimp only [govStepExec] at hExec
    cases hC : hasAuthorizedLocalQueue s attemptId s.pending with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨hasAuthorizedLocalQueueSound hC, (Option.some.inj hExec).symm⟩
  | dispatchTimeout attemptId =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (isLockedBy attemptId s.worldFront.availability &&
       hasMatchingDispatch attemptId s.stageEpoch s.pending) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨andTrueLeft hC, andTrueRight hC, (Option.some.inj hExec).symm⟩
  | confirmAttempt attemptId deps receipt =>
    dsimp only [govStepExec] at hExec
    cases hC : confirmEligible s attemptId deps receipt with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | confirmReject attemptId deps receipt =>
    dsimp only [govStepExec] at hExec
    cases hC : confirmEligible s attemptId deps receipt with
    | true => rw [hC] at hExec; cases hExec
    | false =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | resolveUncertain attemptId deps hostConfirmed probeAuth =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (probeAuth && isUncertainBy attemptId s.worldFront.availability &&
       hasMatchingIndeterminate attemptId s.stageEpoch deps s.pending) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      have h12 := andTrueLeft hC
      have h3 := andTrueRight hC
      have h1 := andTrueLeft h12
      have h2 := andTrueRight h12
      exact ⟨h1, h2, h3, (Option.some.inj hExec).symm⟩
  | lateRefute useId receiptId =>
    dsimp only [govStepExec] at hExec
    exact (Option.some.inj hExec).symm
  | reconciliationCut newUseId independentAuth =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (independentAuth && noUnresolvedPending s.pending &&
       depValid s.worldFront s.depRegistry newUseId) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      have h12 := andTrueLeft hC
      have h3 := andTrueRight hC
      have h1 := andTrueLeft h12
      have h2 := andTrueRight h12
      exact ⟨h1, h2, h3, (Option.some.inj hExec).symm⟩
  | invokeBrake =>
    dsimp only [govStepExec] at hExec
    cases hC : Nat.blt 0 s.brake.reinvokeBudget with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨natLtOfBltTrue hC, (Option.some.inj hExec).symm⟩
  | invokeBrakeReject =>
    dsimp only [govStepExec] at hExec
    cases hC : Nat.beq s.brake.reinvokeBudget 0 with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨natEqZeroOfBeqZero hC, (Option.some.inj hExec).symm⟩
  | revokeVote votesCount =>
    dsimp only [govStepExec] at hExec
    cases hBr : s.brake.status with
    | inactive => rw [hBr] at hExec; cases hExec
    | released => rw [hBr] at hExec; cases hExec
    | active untilClock =>
      rw [hBr] at hExec
      dsimp only at hExec
      cases hC : (Nat.blt s.clock untilClock && Nat.ble s.brake.quorum votesCount) with
      | false => rw [hC] at hExec; cases hExec
      | true =>
        rw [hC] at hExec
        have hLt := natLtOfBltTrue (andTrueLeft hC)
        have hLe := natLeOfBleTrue (andTrueRight hC)
        exact ⟨untilClock, hBr, hLt, hLe, (Option.some.inj hExec).symm⟩
  | sunsetRelease =>
    dsimp only [govStepExec] at hExec
    cases hBr : s.brake.status with
    | inactive => rw [hBr] at hExec; cases hExec
    | released => rw [hBr] at hExec; cases hExec
    | active untilClock =>
      rw [hBr] at hExec
      dsimp only at hExec
      cases hC : Nat.ble untilClock s.clock with
      | false => rw [hC] at hExec; cases hExec
      | true =>
        rw [hC] at hExec
        exact ⟨untilClock, hBr, natLeOfBleTrue hC, (Option.some.inj hExec).symm⟩
  | humanReauthorize humanSig =>
    dsimp only [govStepExec] at hExec
    cases hC :
      (humanSig && !(isActiveBrake s.brake.status) && isCleanState s &&
       s.openContestations.isEmpty) with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      have h123 := andTrueLeft hC
      have h4 := andTrueRight hC
      have h12 := andTrueLeft h123
      have h3 := andTrueRight h123
      have h1 := andTrueLeft h12
      have h2 := notBoolFalseOfTrue (andTrueRight h12)
      exact ⟨h1, h2, h3, h4, (Option.some.inj hExec).symm⟩
  | migrate =>
    dsimp only [govStepExec] at hExec
    cases hC : noUnresolvedPending s.pending with
    | false => rw [hC] at hExec; cases hExec
    | true =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | migrateReject =>
    dsimp only [govStepExec] at hExec
    cases hC : noUnresolvedPending s.pending with
    | true => rw [hC] at hExec; cases hExec
    | false =>
      rw [hC] at hExec
      exact ⟨hC, (Option.some.inj hExec).symm⟩
  | amendObligation oblId newDigest newDeadline consent =>
    dsimp only [govStepExec] at hExec
    cases consent with
    | false => cases hExec
    | true => exact ⟨rfl, (Option.some.inj hExec).symm⟩
  | clockTick =>
    dsimp only [govStepExec] at hExec
    exact (Option.some.inj hExec).symm

/-- Completeness of `govStepExec` wrt `govStep` (`#[]` zero-axiom). -/
theorem govStepExecComplete (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState)
    (hStep : govStep s a s') : govStepExec s a = some s' := by
  cases a with
  | registerDep depId upstreamDeps registerAuth =>
    rcases hStep with ⟨hElig, rfl⟩
    dsimp only [govStepExec]
    rw [hElig]
    rfl
  | registerDepReject depId upstreamDeps registerAuth =>
    rcases hStep with ⟨hNotElig, rfl⟩
    dsimp only [govStepExec]
    rw [hNotElig]
    rfl
  | fenceCommit attemptId deps =>
    rcases hStep with ⟨h1, h2, h3, h4, rfl⟩
    dsimp only [govStepExec]
    have hCond :
        (v5FenceEnabled s && allValidDeps s.depRegistry s.worldFront deps &&
         !(hasAttemptId attemptId s.pending) && !(containsNat attemptId s.usedAttemptIds)) = true :=
      andTrueIntro (andTrueIntro (andTrueIntro h1 h2) (notBoolTrueOfFalse h3)) (notBoolTrueOfFalse h4)
    rw [hCond]
    rfl
  | fenceReject =>
    rcases hStep with ⟨hNot, rfl⟩
    dsimp only [govStepExec]
    rw [hNot]
    rfl
  | abortLocalQueue attemptId =>
    rcases hStep with ⟨h1, h2, rfl⟩
    dsimp only [govStepExec]
    have h2b := hasMatchingLocalQueueComplete h2
    have hCond := andTrueIntro h1 h2b
    rw [hCond]
    rfl
  | dispatchToHost attemptId =>
    rcases hStep with ⟨h1, rfl⟩
    dsimp only [govStepExec]
    have h1b := hasAuthorizedLocalQueueComplete h1
    rw [h1b]
    rfl
  | dispatchTimeout attemptId =>
    rcases hStep with ⟨h1, h2, rfl⟩
    dsimp only [govStepExec]
    rw [andTrueIntro h1 h2]
    rfl
  | confirmAttempt attemptId deps receipt =>
    rcases hStep with ⟨h1, rfl⟩
    dsimp only [govStepExec]
    rw [h1]
    rfl
  | confirmReject attemptId deps receipt =>
    rcases hStep with ⟨hNot, rfl⟩
    dsimp only [govStepExec]
    rw [hNot]
    rfl
  | resolveUncertain attemptId deps hostConfirmed probeAuth =>
    rcases hStep with ⟨h1, h2, h3, rfl⟩
    dsimp only [govStepExec]
    rw [andTrueIntro (andTrueIntro h1 h2) h3]
    rfl
  | lateRefute useId receiptId =>
    subst hStep
    rfl
  | reconciliationCut newUseId independentAuth =>
    rcases hStep with ⟨h1, h2, h3, rfl⟩
    dsimp only [govStepExec]
    rw [andTrueIntro (andTrueIntro h1 h2) h3]
    rfl
  | invokeBrake =>
    rcases hStep with ⟨hPos, rfl⟩
    dsimp only [govStepExec]
    rw [natBltTrueOfLt hPos]
    rfl
  | invokeBrakeReject =>
    rcases hStep with ⟨hZero, rfl⟩
    dsimp only [govStepExec]
    rw [natBeqZeroOfEqZero hZero]
    rfl
  | revokeVote votesCount =>
    rcases hStep with ⟨untilClock, hBr, hLt, hLe, rfl⟩
    dsimp only [govStepExec]
    rw [hBr]
    dsimp only
    rw [andTrueIntro (natBltTrueOfLt hLt) (natBleTrueOfLe hLe)]
    rfl
  | sunsetRelease =>
    rcases hStep with ⟨untilClock, hBr, hLe, rfl⟩
    dsimp only [govStepExec]
    rw [hBr]
    dsimp only
    rw [natBleTrueOfLe hLe]
    rfl
  | humanReauthorize humanSig =>
    rcases hStep with ⟨h1, h2, h3, h4, rfl⟩
    dsimp only [govStepExec]
    rw [andTrueIntro (andTrueIntro (andTrueIntro h1 (notBoolTrueOfFalse h2)) h3) h4]
    rfl
  | migrate =>
    rcases hStep with ⟨h1, rfl⟩
    dsimp only [govStepExec]
    rw [h1]
    rfl
  | migrateReject =>
    rcases hStep with ⟨hNot, rfl⟩
    dsimp only [govStepExec]
    rw [hNot]
    rfl
  | amendObligation oblId newDigest newDeadline consent =>
    rcases hStep with ⟨h1, rfl⟩
    dsimp only [govStepExec]
    rw [h1]
    rfl
  | clockTick =>
    subst hStep
    rfl

/-- Exact constructive equivalence between `govStepExec` and `govStep` (`#[]` zero-axiom). -/
theorem govStepExecIff (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState) :
    govStepExec s a = some s' ↔ govStep s a s' :=
  ⟨govStepExecSound s a s', govStepExecComplete s a s'⟩

end Dao.Alignment.Governance.GovExec
