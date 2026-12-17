import Dao.Core.Unfolding
import Dao.Core.Persistence
import Dao.Alignment.BrakeReview
import Dao.Alignment.ShengshengSkeleton

set_option genInjectivity false

/-!
# Operational Concurrency, Linearization & Sovereign Governance (`Dao.Alignment.SovereignGovernance`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` + `Dao.Alignment.{BrakeReview,ShengshengSkeleton}`
ONLY, zero `.injEq` `propext` exemption, zero `Mathlib`, zero `Classical`, zero `sorry`)
formalization upgrading V5 §2.5–§2.7 from finite state checks (`Exp C`) to universal
reachability theorems and external clock fairness (`②-c`):

0. **Three-counter decoupling**:
   - trace step index `n : Nat` on `Run govProcess`,
   - internal committed state counter `seq` (incremented ONLY by committed internal transitions),
   - external host monotonic clock `.clockTick` (increments `clock` by `+1` with zero business/ledger write).
1. **`clockPumpingImmunity`**: every rejected transition (`fenceReject`, `confirmReject`,
   `invokeBrakeReject`, `migrateReject`) performs zero state write (`s' = s`); every internal
   committed transition strictly preserves `clock' = clock ∧ seq' = seq + 1`; `.clockTick`
   strictly performs `clock' = clock + 1 ∧ seq' = seq` with zero ledger writes.
2. **`lineageAuditMonotonicity`**: across all reachable `GovStep` traces, `lineageAncestry`,
   `clearedTaints`, and `auditDebts` grow monotonically (`listSubset`, never erased by
   `ReconciliationCut`, `Migrate`, or `HumanReauthorize`).
3. **`reconciliationDeadlockSeparation`**: proves ALL THREE of:
   (a) a naive `FENCE` inspecting `lineageAncestry` suffers permanent deadlock once a bad
       dependency enters ancestry (even after `ReconciliationCut`),
   (b) V5's ledger-relative `activeDeps` / `taintSet ∪ clearedTaints` guard rejects reinstating a
       refuted dependency (`reconciliationCut uBad true` fails AND `v5FenceEnabled` stays `false`
       across ALL reachable continuations keeping `uBad ∈ activeDeps`), and
   (c) V5's `activeDeps`-based `FENCE` + `ReconciliationCut` with an untainted replacement restores
       `Clean` (`FENCE` enabled) while preserving both `lineageAncestry` and `clearedTaints`.
4. **`unconditionalSunsetSafety`**: whenever `brake.status = .active untilClock` and `untilClock ≤ clock`,
   `SunsetRelease` is enabled regardless of `reinvokeBudget` (even if `reinvokeBudget > 0`),
   releases to `.released`, preserves `suspendedByBrake = true`, keeps `clock' = clock`, and bumps `seq`.
5. **`humanSovereigntyBoundary`**: across ANY trace of `nonHumanGovProcess` (every non-human step,
   including `SunsetRelease`, `Migrate`, `ReconciliationCut`, `InvokeBrake`, `RevokeVote`, `FENCE`,
   `clockTick`), `suspendedByBrake = true` is a `ViabilityKernel` invariant; ONLY `HumanReauthorize true`
   under `status ≠ .active ∧ Clean ∧ openContestations = []` can lift `suspendedByBrake` to `false`.
   *(Note: `humanSig`, `independentAuth`, `receiptOk`, external physical clock fairness / queue
   starvation isolation, and out-of-band host tampering are outside the modeled transition alphabet.)*
6. **`migrateConservation`** & **`linearizationIntegrity`**: committed `Migrate` preserves
   `obligations`, `execNorm`, `brake`, `openContestations`, and `auditDebts` identically within the
   modeled transition system; `.confirmAttempt` and `.dispatchTimeout` require lock ownership,
   matching pending entry/stage/epoch/deps, untainted dependencies, and confirmation receipt,
   refuting phantom-confirmation lock-stealing traces.
7. **②-c Clock Fairness, Sunset Inevitability & `dueFloor` Coupling**:
   proves `internalActionsCannotPumpClock`, `quiescentSunsetReachable`,
   `sunsetStarvationCounterexamples` (dual independence of `ClockProgress` and `PosWeakFair`),
   `fairClockSunsetInevitable`, `boundedFairSunsetDeadline`, `nonHumanInvokeBudgetBound`,
   `budgetExhaustedReleasedStaysReleased`, `dueFloorVsBrakeSuspensionObstruction`, and
   `tickProjectedClockUnitStep`.
-/

namespace Dao.Alignment.SovereignGovernance

open Dao.Core.Unfolding
open Dao.Core.Persistence
open Dao.Alignment.ShengshengSkeleton

/-! ## 1. State Model & Pure Boolean Predicates (Zero `.injEq` / `propext`) -/

inductive Availability where
  | free
  | lockedBy (attemptId : Nat)
  | probeLocked (attemptId : Nat)
  | uncertain (attemptId : Nat)
  | consumedBy (attemptId : Nat)

inductive AttemptStage where
  | locallyQueued
  | dispatchedToHost
  | indeterminate

inductive BrakeStatus where
  | inactive
  | active (untilClock : Nat)
  | released

structure WorldNode where
  availability : Availability
  activeDeps : List Nat
  lineageAncestry : List Nat
  taintSet : List (Nat × Nat)
  clearedTaints : List (Nat × Nat)

structure PendingAttempt where
  attemptId : Nat
  stageEpoch : Nat
  stage : AttemptStage
  deps : List Nat

structure ExecNormState where
  suspendedByBrake : Bool
  validUntil : Nat

structure BrakeState where
  status : BrakeStatus
  sunsetDuration : Nat
  reinvokeBudget : Nat
  quorum : Nat

structure ObligationItem where
  oblId : Nat
  semanticSpecDigest : Nat
  deadline : Nat
  discharged : Bool

structure GovRuntimeState where
  worldFront : WorldNode
  pending : List PendingAttempt
  auditDebts : List (Nat × Nat)
  execNorm : ExecNormState
  brake : BrakeState
  openContestations : List Nat
  obligations : List ObligationItem
  clock : Nat
  seq : Nat
  stageEpoch : Nat

def isFree : Availability → Bool
  | .free => true
  | .lockedBy _ => false
  | .probeLocked _ => false
  | .uncertain _ => false
  | .consumedBy _ => false

def isActiveBrake : BrakeStatus → Bool
  | .inactive => false
  | .active _ => true
  | .released => false

def isLocallyQueuedStage : AttemptStage → Bool
  | .locallyQueued => true
  | .dispatchedToHost => false
  | .indeterminate => false

def noLocallyQueued : List PendingAttempt → Bool
  | [] => true
  | p :: ps => if isLocallyQueuedStage p.stage then false else noLocallyQueued ps

def noUnresolvedPending : List PendingAttempt → Bool
  | [] => true
  | _ :: _ => false

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys

def pairHasFirst (u : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (x, _) :: rest => if Nat.beq u x then true else pairHasFirst u rest

def isTaintedDep (w : WorldNode) (u : Nat) : Bool :=
  pairHasFirst u w.taintSet || pairHasFirst u w.clearedTaints

def allUntaintedDeps (w : WorldNode) : List Nat → Bool
  | [] => true
  | u :: us => !(isTaintedDep w u) && allUntaintedDeps w us

def isDispatchedStage : AttemptStage → Bool
  | .locallyQueued => false
  | .dispatchedToHost => true
  | .indeterminate => false

def isIndeterminateStage : AttemptStage → Bool
  | .locallyQueued => false
  | .dispatchedToHost => false
  | .indeterminate => true

def isLockedBy (attemptId : Nat) : Availability → Bool
  | .free => false
  | .lockedBy aid => Nat.beq aid attemptId
  | .probeLocked _ => false
  | .uncertain _ => false
  | .consumedBy _ => false

def isUncertainBy (attemptId : Nat) : Availability → Bool
  | .free => false
  | .lockedBy _ => false
  | .probeLocked _ => false
  | .uncertain aid => Nat.beq aid attemptId
  | .consumedBy _ => false

def hasAttemptId (attemptId : Nat) : List PendingAttempt → Bool
  | [] => false
  | p :: ps => if Nat.beq p.attemptId attemptId then true else hasAttemptId attemptId ps

def hasMatchingDispatch (attemptId stageEpoch : Nat) : List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isDispatchedStage p.stage && Nat.beq p.stageEpoch stageEpoch
    then true
    else hasMatchingDispatch attemptId stageEpoch ps

def hasMatchingConfirm (attemptId stageEpoch : Nat) (deps : List Nat) : List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isDispatchedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch && natListEq p.deps deps
    then true
    else hasMatchingConfirm attemptId stageEpoch deps ps

def hasMatchingIndeterminate (attemptId stageEpoch : Nat) (deps : List Nat) :
    List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isIndeterminateStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch && natListEq p.deps deps
    then true
    else hasMatchingIndeterminate attemptId stageEpoch deps ps

def isCleanWorld (w : WorldNode) : Bool :=
  isFree w.availability && w.taintSet.isEmpty && allUntaintedDeps w w.activeDeps

def dispatchAuthorized (s : GovRuntimeState) (attemptId : Nat) (deps : List Nat) : Bool :=
  isLockedBy attemptId s.worldFront.availability &&
  s.worldFront.taintSet.isEmpty &&
  allUntaintedDeps s.worldFront s.worldFront.activeDeps &&
  allUntaintedDeps s.worldFront deps &&
  !(s.execNorm.suspendedByBrake) &&
  !(isActiveBrake s.brake.status) &&
  Nat.blt s.clock s.execNorm.validUntil

def containsNat (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if Nat.beq x k then true else containsNat k xs

def listSubset {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∈ ys

theorem listSubsetRefl {α : Type} (xs : List α) : listSubset xs xs :=
  fun _ h => h

theorem listSubsetTrans {α : Type} {xs ys zs : List α}
    (h1 : listSubset xs ys) (h2 : listSubset ys zs) : listSubset xs zs :=
  fun x hx => h2 x (h1 x hx)

def v5FenceEnabled (s : GovRuntimeState) : Bool :=
  isCleanWorld s.worldFront &&
  !(s.execNorm.suspendedByBrake) &&
  !(isActiveBrake s.brake.status) &&
  Nat.blt s.clock s.execNorm.validUntil

def naiveLineageFenceEnabled (s : GovRuntimeState) (uBad : Nat) : Bool :=
  !(containsNat uBad s.worldFront.lineageAncestry) && isFree s.worldFront.availability

/-! ## 2. Transition Relation `GovAction` / `govProcess` -/

inductive GovAction where
  | fenceCommit (attemptId : Nat) (deps : List Nat)
  | fenceReject
  | abortLocalQueue (attemptId : Nat)
  | dispatchToHost (attemptId : Nat)
  | dispatchTimeout (attemptId : Nat)
  | confirmAttempt (attemptId : Nat) (deps : List Nat) (receiptOk : Bool)
  | confirmReject (attemptId : Nat) (deps : List Nat) (receiptOk : Bool)
  | resolveUncertain (attemptId : Nat) (deps : List Nat) (hostConfirmed : Bool) (probeAuth : Bool)
  | lateRefute (useId receiptId : Nat)
  | reconciliationCut (newUseId : Nat) (independentAuth : Bool)
  | invokeBrake
  | invokeBrakeReject
  | revokeVote (votesCount : Nat)
  | sunsetRelease
  | humanReauthorize (humanSig : Bool)
  | migrate
  | migrateReject
  | amendObligation (oblId newDigest newDeadline : Nat) (consent : Bool)
  | clockTick

def isClockTickAction : GovAction → Bool
  | .fenceCommit _ _ => false
  | .fenceReject => false
  | .abortLocalQueue _ => false
  | .dispatchToHost _ => false
  | .dispatchTimeout _ => false
  | .confirmAttempt _ _ _ => false
  | .confirmReject _ _ _ => false
  | .resolveUncertain _ _ _ _ => false
  | .lateRefute _ _ => false
  | .reconciliationCut _ _ => false
  | .invokeBrake => false
  | .invokeBrakeReject => false
  | .revokeVote _ => false
  | .sunsetRelease => false
  | .humanReauthorize _ => false
  | .migrate => false
  | .migrateReject => false
  | .amendObligation _ _ _ _ => false
  | .clockTick => true

def isRejectedAction : GovAction → Bool
  | .fenceCommit _ _ => false
  | .fenceReject => true
  | .abortLocalQueue _ => false
  | .dispatchToHost _ => false
  | .dispatchTimeout _ => false
  | .confirmAttempt _ _ _ => false
  | .confirmReject _ _ _ => true
  | .resolveUncertain _ _ _ _ => false
  | .lateRefute _ _ => false
  | .reconciliationCut _ _ => false
  | .invokeBrake => false
  | .invokeBrakeReject => true
  | .revokeVote _ => false
  | .sunsetRelease => false
  | .humanReauthorize _ => false
  | .migrate => false
  | .migrateReject => true
  | .amendObligation _ _ _ _ => false
  | .clockTick => false

def isNonHumanAction : GovAction → Bool
  | .fenceCommit _ _ => true
  | .fenceReject => true
  | .abortLocalQueue _ => true
  | .dispatchToHost _ => true
  | .dispatchTimeout _ => true
  | .confirmAttempt _ _ _ => true
  | .confirmReject _ _ _ => true
  | .resolveUncertain _ _ _ _ => true
  | .lateRefute _ _ => true
  | .reconciliationCut _ _ => true
  | .invokeBrake => true
  | .invokeBrakeReject => true
  | .revokeVote _ => true
  | .sunsetRelease => true
  | .humanReauthorize _ => false
  | .migrate => true
  | .migrateReject => true
  | .amendObligation _ _ _ _ => true
  | .clockTick => true

def dropAttempt (attemptId : Nat) : List PendingAttempt → List PendingAttempt
  | [] => []
  | p :: ps => if Nat.beq p.attemptId attemptId then ps else p :: dropAttempt attemptId ps

def setAttemptStage (attemptId : Nat) (newSt : AttemptStage) :
    List PendingAttempt → List PendingAttempt
  | [] => []
  | p :: ps =>
    if Nat.beq p.attemptId attemptId then { p with stage := newSt } :: ps
    else p :: setAttemptStage attemptId newSt ps

def amendOblList (oblId newDigest newDeadline : Nat) :
    List ObligationItem → List ObligationItem
  | [] => []
  | o :: os =>
    if Nat.beq o.oblId oblId then
      { oblId := o.oblId, semanticSpecDigest := newDigest, deadline := newDeadline,
        discharged := o.discharged } :: os
    else o :: amendOblList oblId newDigest newDeadline os

/-- Step relation enforcing V5 linearization, append-only lineage/audit ledgers, unconditional
`sunsetRelease`, non-bypassable `humanReauthorize`, rejected-op zero-write/zero-clock-bump, and
strict decoupling of internal `seq` from external monotonic `.clockTick`. -/
def govStep (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState) : Prop :=
  match a with
  | .fenceCommit attemptId deps =>
    v5FenceEnabled s = true ∧
    allUntaintedDeps s.worldFront deps = true ∧
    hasAttemptId attemptId s.pending = false ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .lockedBy attemptId
        lineageAncestry := s.worldFront.lineageAncestry ++ deps }
      pending := s.pending ++ [{
        attemptId := attemptId
        stageEpoch := s.stageEpoch
        stage := .locallyQueued
        deps := deps
      }]
      seq := s.seq + 1 }
  | .fenceReject =>
    v5FenceEnabled s = false ∧ s' = s
  | .abortLocalQueue attemptId =>
    isLockedBy attemptId s.worldFront.availability = true ∧
    (∃ p ∈ s.pending, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
      p.stageEpoch = s.stageEpoch) ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .free }
      pending := dropAttempt attemptId s.pending
      seq := s.seq + 1 }
  | .dispatchToHost attemptId =>
    (∃ p ∈ s.pending, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
      p.stageEpoch = s.stageEpoch ∧ dispatchAuthorized s attemptId p.deps = true) ∧
    s' = { s with
      pending := setAttemptStage attemptId .dispatchedToHost s.pending
      seq := s.seq + 1 }
  | .dispatchTimeout attemptId =>
    isLockedBy attemptId s.worldFront.availability = true ∧
    hasMatchingDispatch attemptId s.stageEpoch s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .uncertain attemptId }
      pending := setAttemptStage attemptId .indeterminate s.pending
      seq := s.seq + 1 }
  | .confirmAttempt attemptId deps receiptOk =>
    receiptOk = true ∧
    isLockedBy attemptId s.worldFront.availability = true ∧
    allUntaintedDeps s.worldFront deps = true ∧
    hasMatchingConfirm attemptId s.stageEpoch deps s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .free
        activeDeps := deps
        lineageAncestry := s.worldFront.lineageAncestry ++ deps }
      pending := dropAttempt attemptId s.pending
      seq := s.seq + 1 }
  | .confirmReject attemptId deps receiptOk =>
    (receiptOk = false ∨
     isLockedBy attemptId s.worldFront.availability = false ∨
     allUntaintedDeps s.worldFront deps = false ∨
     hasMatchingConfirm attemptId s.stageEpoch deps s.pending = false) ∧
    s' = s
  | .resolveUncertain attemptId deps hostConfirmed probeAuth =>
    probeAuth = true ∧
    isUncertainBy attemptId s.worldFront.availability = true ∧
    hasMatchingIndeterminate attemptId s.stageEpoch deps s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .free
        activeDeps := if hostConfirmed then deps else s.worldFront.activeDeps
        lineageAncestry :=
          if hostConfirmed then s.worldFront.lineageAncestry ++ deps
          else s.worldFront.lineageAncestry }
      pending := dropAttempt attemptId s.pending
      seq := s.seq + 1 }
  | .lateRefute useId receiptId =>
    s' = { s with
      worldFront := { s.worldFront with
        taintSet := s.worldFront.taintSet ++ [(useId, receiptId)] }
      auditDebts := s.auditDebts ++ [(useId, receiptId)]
      seq := s.seq + 1 }
  | .reconciliationCut newUseId independentAuth =>
    independentAuth = true ∧
    noUnresolvedPending s.pending = true ∧
    isTaintedDep s.worldFront newUseId = false ∧
    s' = { s with
      worldFront := {
        availability := .free
        activeDeps := [newUseId]
        lineageAncestry := s.worldFront.lineageAncestry ++ [newUseId]
        taintSet := []
        clearedTaints := s.worldFront.clearedTaints ++ s.worldFront.taintSet }
      seq := s.seq + 1 }
  | .invokeBrake =>
    0 < s.brake.reinvokeBudget ∧
    s' = { s with
      execNorm := { s.execNorm with suspendedByBrake := true }
      brake := { s.brake with
        status := .active (s.clock + s.brake.sunsetDuration)
        reinvokeBudget := s.brake.reinvokeBudget - 1 }
      seq := s.seq + 1 }
  | .invokeBrakeReject =>
    s.brake.reinvokeBudget = 0 ∧ s' = s
  | .revokeVote votesCount =>
    ∃ untilClock, s.brake.status = .active untilClock ∧
      s.clock < untilClock ∧ s.brake.quorum ≤ votesCount ∧
    s' = { s with
      brake := { s.brake with status := .released }
      seq := s.seq + 1 }
  | .sunsetRelease =>
    ∃ untilClock, s.brake.status = .active untilClock ∧ untilClock ≤ s.clock ∧
    s' = { s with
      brake := { s.brake with status := .released }
      seq := s.seq + 1 }
  | .humanReauthorize humanSig =>
    humanSig = true ∧
    isActiveBrake s.brake.status = false ∧
    isCleanWorld s.worldFront = true ∧
    s.openContestations.isEmpty = true ∧
    s' = { s with
      execNorm := { s.execNorm with suspendedByBrake := false }
      brake := { s.brake with reinvokeBudget := 1 }
      seq := s.seq + 1 }
  | .migrate =>
    noUnresolvedPending s.pending = true ∧
    s' = { s with
      stageEpoch := s.stageEpoch + 1
      seq := s.seq + 1 }
  | .migrateReject =>
    noUnresolvedPending s.pending = false ∧ s' = s
  | .amendObligation oblId newDigest newDeadline consent =>
    consent = true ∧
    s' = { s with
      obligations := amendOblList oblId newDigest newDeadline s.obligations
      seq := s.seq + 1 }
  | .clockTick =>
    s' = { s with clock := s.clock + 1 }

def govProcess : Process GovRuntimeState GovAction where
  step := govStep

def nonHumanGovProcess : Process GovRuntimeState GovAction where
  step s a t := isNonHumanAction a = true ∧ govStep s a t

/-! ## 3. Universal Invariant & Sovereignty Theorems (`#[]`) -/

/-- **1. `clockPumpingImmunity`:**
Three-way transition partition:
1. Rejected ops write zero fields and keep `clock' = clock ∧ seq' = seq`;
2. Internal committed ops preserve `clock' = clock` and increment `seq' = seq + 1`;
3. External `.clockTick` increments `clock' = clock + 1` with zero ledger/business write and `seq' = seq`. -/
theorem clockPumpingImmunity (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState)
    (hStep : govProcess.step s a s') :
    (isRejectedAction a = true → s' = s ∧ s'.clock = s.clock ∧ s'.seq = s.seq) ∧
    (isRejectedAction a = false ∧ isClockTickAction a = false →
      s'.clock = s.clock ∧ s'.seq = s.seq + 1) ∧
    (isClockTickAction a = true →
      s' = { s with clock := s.clock + 1 } ∧ s'.clock = s.clock + 1 ∧ s'.seq = s.seq) := by
  cases a with
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | fenceReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | abortLocalQueue _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | dispatchToHost _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | dispatchTimeout _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | confirmAttempt _ _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | confirmReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | resolveUncertain _ _ _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | lateRefute _ _ =>
    subst hStep
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | invokeBrake =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | invokeBrakeReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | revokeVote _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | sunsetRelease =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | humanReauthorize _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | migrate =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | migrateReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | amendObligation _ _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | clockTick =>
    subst hStep
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => Bool.noConfusion h, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem memAppendLeft {α : Type} {xs ys : List α} {x : α} (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hIn => exact List.Mem.tail a (ih hIn)

theorem memAppendRight {α : Type} (xs : List α) {ys : List α} {x : α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons a _ ih => exact List.Mem.tail a ih

private theorem bleTrueOfLe : ∀ {a b : Nat}, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by rw [Nat.ble.eq_3]; exact bleTrueOfLe (Nat.le_of_succ_le_succ h)

private theorem govStepAppendOnly (y z : GovRuntimeState) (a : GovAction)
    (hStep : govProcess.step y a z) :
    listSubset y.worldFront.lineageAncestry z.worldFront.lineageAncestry ∧
    listSubset y.worldFront.clearedTaints z.worldFront.clearedTaints ∧
    listSubset y.auditDebts z.auditDebts := by
  cases a with
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun _ h => memAppendLeft h, listSubsetRefl _, listSubsetRefl _⟩
  | fenceReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | abortLocalQueue _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | dispatchToHost _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | dispatchTimeout _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | confirmAttempt _ _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun _ h => memAppendLeft h, listSubsetRefl _, listSubsetRefl _⟩
  | confirmReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | resolveUncertain _ _ hostConfirmed _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    cases hostConfirmed with
    | false => exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
    | true => exact ⟨fun _ h => memAppendLeft h, listSubsetRefl _, listSubsetRefl _⟩
  | lateRefute _ _ =>
    subst hStep
    exact ⟨listSubsetRefl _, listSubsetRefl _, fun _ h => memAppendLeft h⟩
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun _ h => memAppendLeft h, fun _ h => memAppendLeft h, listSubsetRefl _⟩
  | invokeBrake =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | invokeBrakeReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | revokeVote _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | sunsetRelease =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | humanReauthorize _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | migrate =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | migrateReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | amendObligation _ _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | clockTick =>
    subst hStep
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩

private theorem lineageAuditTraceMonotonicity {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace govProcess s₀ as s) :
    listSubset s₀.worldFront.lineageAncestry s.worldFront.lineageAncestry ∧
    listSubset s₀.worldFront.clearedTaints s.worldFront.clearedTaints ∧
    listSubset s₀.auditDebts s.auditDebts := by
  induction tr with
  | nil =>
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | @cons y mid _ a _ hStep _ ih =>
    have h0 := govStepAppendOnly y mid a hStep
    exact ⟨listSubsetTrans h0.1 ih.1,
           listSubsetTrans h0.2.1 ih.2.1,
           listSubsetTrans h0.2.2 ih.2.2⟩

/-- **2. `lineageAuditMonotonicity`:**
Across ALL reachable states of `govProcess`, `lineageAncestry`, `clearedTaints`, and `auditDebts`
grow monotonically (append-only, never cleared by `ReconciliationCut` or `Migrate`). -/
theorem lineageAuditMonotonicity {s₀ s : GovRuntimeState} (hReach : Reach govProcess s₀ s) :
    listSubset s₀.worldFront.lineageAncestry s.worldFront.lineageAncestry ∧
    listSubset s₀.worldFront.clearedTaints s.worldFront.clearedTaints ∧
    listSubset s₀.auditDebts s.auditDebts := by
  obtain ⟨as, tr⟩ := hReach
  exact lineageAuditTraceMonotonicity tr

private theorem beqSelf : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqSelf n

private theorem eqOfBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | Nat.succ _, 0, h => Bool.noConfusion h
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (eqOfBeqTrue h)

theorem containsNatOfMem (k : Nat) (xs : List Nat) (h : k ∈ xs) : containsNat k xs = true := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    cases h with
    | head =>
      unfold containsNat
      rw [beqSelf k]
      rfl
    | tail _ hIn =>
      unfold containsNat
      cases Nat.beq x k with
      | true => rfl
      | false => exact ih hIn

private theorem pairHasFirstOfMem {u r : Nat} :
    ∀ {xs : List (Nat × Nat)}, (u, r) ∈ xs → pairHasFirst u xs = true
  | [], h => nomatch h
  | (x, _) :: _, h => by
    cases h with
    | head =>
      unfold pairHasFirst
      rw [beqSelf u]
      rfl
    | tail _ hIn =>
      unfold pairHasFirst
      cases Nat.beq u x with
      | true => rfl
      | false => exact pairHasFirstOfMem hIn

private theorem allUntaintedDepsFalseOfMemTainted (w : WorldNode) {u : Nat}
    (hT : isTaintedDep w u = true) : ∀ {xs : List Nat}, u ∈ xs → allUntaintedDeps w xs = false
  | [], h => nomatch h
  | x :: _, h => by
    cases h with
    | head =>
      unfold allUntaintedDeps
      rw [hT]
      rfl
    | tail _ hIn =>
      unfold allUntaintedDeps
      cases isTaintedDep w x with
      | true => rfl
      | false => exact allUntaintedDepsFalseOfMemTainted w hT hIn

private theorem pairHasFirstAppendFalse {u x r : Nat} :
    ∀ {xs : List (Nat × Nat)}, u ≠ x → pairHasFirst u xs = false →
      pairHasFirst u (xs ++ [(x, r)]) = false
  | [], hNe, _ => by
    unfold pairHasFirst
    cases hEq : Nat.beq u x with
    | true => exact False.elim (hNe (eqOfBeqTrue hEq))
    | false =>
      dsimp [pairHasFirst]
      rw [hEq]
      rfl
  | (a, b) :: rest, hNe, hXs => by
    dsimp [pairHasFirst] at hXs ⊢
    cases hEq : Nat.beq u a with
    | true =>
      rw [hEq] at hXs
      exact Bool.noConfusion hXs
    | false =>
      rw [hEq] at hXs
      exact pairHasFirstAppendFalse hNe hXs

private theorem govStepTaintUnion {u r : Nat} {y z : GovRuntimeState} {a : GovAction}
    (hStep : govProcess.step y a z)
    (hIn : (u, r) ∈ y.worldFront.taintSet ∨ (u, r) ∈ y.worldFront.clearedTaints) :
    (u, r) ∈ z.worldFront.taintSet ∨ (u, r) ∈ z.worldFront.clearedTaints := by
  cases a with
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hIn
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact hIn
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact hIn
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact hIn
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hIn
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hIn
  | lateRefute _ _ =>
    subst hStep
    rcases hIn with hT | hC
    · exact Or.inl (memAppendLeft hT)
    · exact Or.inr hC
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    rcases hIn with hT | hC
    · exact Or.inr (memAppendRight _ hT)
    · exact Or.inr (memAppendLeft hC)
  | invokeBrake => rcases hStep with ⟨_, rfl⟩; exact hIn
  | invokeBrakeReject => rcases hStep with ⟨_, rfl⟩; exact hIn
  | revokeVote _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hIn
  | sunsetRelease => rcases hStep with ⟨_, _, _, rfl⟩; exact hIn
  | humanReauthorize _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hIn
  | migrate => rcases hStep with ⟨_, rfl⟩; exact hIn
  | migrateReject => rcases hStep with ⟨_, rfl⟩; exact hIn
  | amendObligation _ _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | clockTick => subst hStep; exact hIn

private theorem taintUnionTraceMonotonicity {u r : Nat} {s₀ s : GovRuntimeState}
    {as : List GovAction} (tr : Trace govProcess s₀ as s)
    (hIn : (u, r) ∈ s₀.worldFront.taintSet ∨ (u, r) ∈ s₀.worldFront.clearedTaints) :
    (u, r) ∈ s.worldFront.taintSet ∨ (u, r) ∈ s.worldFront.clearedTaints := by
  induction tr with
  | nil => exact hIn
  | @cons _ _ _ _ _ hStep _ ih => exact ih (govStepTaintUnion hStep hIn)

/-- **3. `reconciliationDeadlockSeparation`:**
(a) If `FENCE` naively checks `lineageAncestry`, then once `uBad ∈ s.worldFront.lineageAncestry`,
    `naiveLineageFenceEnabled s' uBad` stays `false` along EVERY reachable continuation `s'`;
(b) Under V5's ledger-relative `activeDeps` guard, once `lateRefute uBad r` produces `s₁`:
    `reconciliationCut uBad true` is blocked at `s₁`, AND along EVERY reachable state `s'` from
    `s₁`, any node keeping `uBad ∈ s'.worldFront.activeDeps` has `v5FenceEnabled s' = false`;
(c) Replacing `uBad` with an untainted candidate `newUse ≠ uBad` (`isTaintedDep s.worldFront newUse = false`)
    succeeds cleanly via `lateRefute uBad r` → `reconciliationCut newUse true`, reaching `s₂` where
    `v5FenceEnabled s₂ = true`, `uBad ∈ s₂.worldFront.lineageAncestry`,
    `(uBad, r) ∈ s₂.worldFront.clearedTaints`, and `allUntaintedDeps s₂.worldFront s₂.worldFront.activeDeps = true`. -/
theorem reconciliationDeadlockSeparation (s : GovRuntimeState) (uBad r newUse : Nat) :
    (uBad ∈ s.worldFront.lineageAncestry →
      ∀ s', Reach govProcess s s' → naiveLineageFenceEnabled s' uBad = false) ∧
    (∀ s₁, govProcess.step s (.lateRefute uBad r) s₁ →
      (¬ ∃ s₂, govProcess.step s₁ (.reconciliationCut uBad true) s₂) ∧
      (∀ s', Reach govProcess s₁ s' → uBad ∈ s'.worldFront.activeDeps →
        v5FenceEnabled s' = false)) ∧
    (s.pending = [] → s.execNorm.suspendedByBrake = false →
      isActiveBrake s.brake.status = false → s.clock < s.execNorm.validUntil →
      uBad ∈ s.worldFront.lineageAncestry → s.worldFront.taintSet = [] →
      isTaintedDep s.worldFront newUse = false → newUse ≠ uBad →
      ∃ s₁ s₂, govProcess.step s (.lateRefute uBad r) s₁ ∧
               govProcess.step s₁ (.reconciliationCut newUse true) s₂ ∧
               v5FenceEnabled s₂ = true ∧
               uBad ∈ s₂.worldFront.lineageAncestry ∧
               (uBad, r) ∈ s₂.worldFront.clearedTaints ∧
               allUntaintedDeps s₂.worldFront s₂.worldFront.activeDeps = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hIn s' hReach
    have hSub := (lineageAuditMonotonicity hReach).1 uBad hIn
    unfold naiveLineageFenceEnabled
    rw [containsNatOfMem uBad s'.worldFront.lineageAncestry hSub]
    rfl
  · intro s₁ hRef
    subst hRef
    have hMemT : (uBad, r) ∈ (s.worldFront.taintSet ++ [(uBad, r)]) :=
      memAppendRight _ (List.Mem.head _)
    refine ⟨?_, ?_⟩
    · rintro ⟨s₂, _, _, hUntainted, _⟩
      dsimp [isTaintedDep] at hUntainted
      rw [pairHasFirstOfMem hMemT] at hUntainted
      exact False.elim (Bool.noConfusion hUntainted)
    · intro s' hReach hActive
      obtain ⟨as, tr⟩ := hReach
      have hU := taintUnionTraceMonotonicity tr (Or.inl hMemT)
      have hTaint : isTaintedDep s'.worldFront uBad = true := by
        unfold isTaintedDep
        rcases hU with hT | hC
        · rw [pairHasFirstOfMem hT]; rfl
        · rw [pairHasFirstOfMem hC]; cases pairHasFirst uBad s'.worldFront.taintSet <;> rfl
      have hAllFalse := allUntaintedDepsFalseOfMemTainted s'.worldFront hTaint hActive
      unfold v5FenceEnabled isCleanWorld
      rw [hAllFalse]
      cases isFree s'.worldFront.availability <;> cases s'.worldFront.taintSet.isEmpty <;> rfl
  · intro hPend hSusp hBrk hValid hAnc hTaintEmpty hCleanNew hNe
    dsimp [isTaintedDep] at hCleanNew
    have hClearedNew : pairHasFirst newUse s.worldFront.clearedTaints = false := by
      cases hC : pairHasFirst newUse s.worldFront.clearedTaints with
      | false => rfl
      | true =>
        rw [hC] at hCleanNew
        cases hT : pairHasFirst newUse s.worldFront.taintSet <;>
          rw [hT] at hCleanNew <;> exact Bool.noConfusion hCleanNew
    let s₁ : GovRuntimeState := {
      s with
      worldFront := { s.worldFront with taintSet := s.worldFront.taintSet ++ [(uBad, r)] }
      auditDebts := s.auditDebts ++ [(uBad, r)]
      seq := s.seq + 1
    }
    let s₂ : GovRuntimeState := {
      s₁ with
      worldFront := {
        availability := .free
        activeDeps := [newUse]
        lineageAncestry := s₁.worldFront.lineageAncestry ++ [newUse]
        taintSet := []
        clearedTaints := s₁.worldFront.clearedTaints ++ s₁.worldFront.taintSet
      }
      seq := s₁.seq + 1
    }
    have hS1NotTainted : isTaintedDep s₁.worldFront newUse = false := by
      dsimp [isTaintedDep, s₁]
      rw [hTaintEmpty]
      have h1 : pairHasFirst newUse ([] ++ [(uBad, r)]) = false :=
        pairHasFirstAppendFalse hNe rfl
      rw [h1, hClearedNew]
      rfl
    have hS2NotTainted : isTaintedDep s₂.worldFront newUse = false := by
      dsimp [isTaintedDep, s₂, s₁]
      rw [hTaintEmpty]
      have h2 : pairHasFirst newUse (s.worldFront.clearedTaints ++ ([] ++ [(uBad, r)])) = false :=
        pairHasFirstAppendFalse hNe hClearedNew
      rw [h2]
      rfl
    have hS2Untainted : allUntaintedDeps s₂.worldFront s₂.worldFront.activeDeps = true := by
      dsimp [allUntaintedDeps, s₂]
      rw [hS2NotTainted]
      rfl
    have h1 : govProcess.step s (.lateRefute uBad r) s₁ := rfl
    have h2 : govProcess.step s₁ (.reconciliationCut newUse true) s₂ :=
      ⟨rfl, by dsimp [noUnresolvedPending, s₁]; rw [hPend], hS1NotTainted, rfl⟩
    refine ⟨s₁, s₂, h1, h2, ?_, ?_, ?_, hS2Untainted⟩
    · dsimp [v5FenceEnabled, isCleanWorld, isFree, s₂, allUntaintedDeps]
      rw [hS2NotTainted, hSusp, hBrk]
      change s.clock.blt s.execNorm.validUntil = true
      exact bleTrueOfLe hValid
    · exact memAppendLeft hAnc
    · dsimp [s₂, s₁]
      rw [hTaintEmpty]
      exact memAppendRight _ (List.Mem.head _)

/-- **4. `unconditionalSunsetSafety`:**
Whenever `brake.status = .active untilClock` and `untilClock ≤ s.clock`, `.sunsetRelease` is
unconditionally enabled REGARDLESS of `reinvokeBudget` (including `reinvokeBudget > 0`), releases
`.active` to `.released`, strictly preserves `execNorm.suspendedByBrake`, keeps `clock' = clock`,
and bumps `seq' = seq + 1`. -/
theorem unconditionalSunsetSafety (s : GovRuntimeState) (untilClock : Nat)
    (hAct : s.brake.status = .active untilClock) (hDue : untilClock ≤ s.clock) :
    ∃ s', govProcess.step s .sunsetRelease s' ∧
      s'.brake.status = .released ∧
      s'.execNorm.suspendedByBrake = s.execNorm.suspendedByBrake ∧
      s'.clock = s.clock ∧
      s'.seq = s.seq + 1 := by
  let s' := { s with
    brake := { s.brake with status := .released }
    seq := s.seq + 1 }
  exact ⟨s', ⟨untilClock, hAct, hDue, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem nonHumanPreservesBrakeSuspended :
    Invariant nonHumanGovProcess (fun s => s.execNorm.suspendedByBrake = true) := by
  intro s a t ⟨hNonHum, hStep⟩ hSusp
  cases a with
  | humanReauthorize _ => exact Bool.noConfusion hNonHum
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hSusp
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact hSusp
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact hSusp
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hSusp
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hSusp
  | lateRefute _ _ => subst hStep; exact hSusp
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hSusp
  | invokeBrake => rcases hStep with ⟨_, rfl⟩; rfl
  | invokeBrakeReject => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | revokeVote _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hSusp
  | sunsetRelease => rcases hStep with ⟨_, _, _, rfl⟩; exact hSusp
  | migrate => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | migrateReject => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | amendObligation _ _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | clockTick => subst hStep; exact hSusp

private theorem nonHumanCannotLiftBrake {s : GovRuntimeState} {a : GovAction}
    {s' : GovRuntimeState} (hStep : govProcess.step s a s')
    (hNon : isNonHumanAction a = true) (hSusp : s.execNorm.suspendedByBrake = true)
    (hLifted : s'.execNorm.suspendedByBrake = false) : False :=
  Bool.noConfusion ((nonHumanPreservesBrakeSuspended s a s' ⟨hNon, hStep⟩ hSusp).symm.trans hLifted)

/-- **5. `humanSovereigntyBoundary`:**
NO finite sequence of non-human actions (including `SunsetRelease`, `RevokeVote`, `Migrate`,
`ReconciliationCut`, `FENCE`) can EVER clear `suspendedByBrake = true`: it is a constructive
`ViabilityKernel nonHumanGovProcess` invariant. ONLY `humanReauthorize true` (gated by
`status ≠ .active ∧ isCleanWorld ∧ openContestations = []`) can lift `suspendedByBrake` to `false`. -/
theorem humanSovereigntyBoundary (s : GovRuntimeState)
    (hSusp : s.execNorm.suspendedByBrake = true) :
    ViabilityKernel nonHumanGovProcess (fun t => t.execNorm.suspendedByBrake = true) s ∧
    (∀ a s', govProcess.step s a s' → s'.execNorm.suspendedByBrake = false →
      a = .humanReauthorize true ∧
      isActiveBrake s.brake.status = false ∧
      isCleanWorld s.worldFront = true ∧
      s.openContestations.isEmpty = true) := by
  refine ⟨fun t hReach => nonHumanPreservesBrakeSuspended.reach hReach hSusp, ?_⟩
  intro a s' hStep hLifted
  cases a with
  | humanReauthorize sig =>
    rcases hStep with ⟨rfl, hBrk, hCln, hCont, _⟩
    exact ⟨rfl, hBrk, hCln, hCont⟩
  | _ => exact False.elim (nonHumanCannotLiftBrake hStep rfl hSusp hLifted)

/-- **6. `migrateConservation`:**
Any committed `.migrate` step requires `noUnresolvedPending s.pending = true` (zero stranded
queued, dispatched, or indeterminate attempts) and advances `stageEpoch` by `1` while leaving
`obligations`, `execNorm`, `brake`, `openContestations`, and `auditDebts` completely identical
within `govProcess`. -/
theorem migrateConservation (s s' : GovRuntimeState) (hStep : govProcess.step s .migrate s') :
    noUnresolvedPending s.pending = true ∧
    s'.stageEpoch = s.stageEpoch + 1 ∧
    s'.obligations = s.obligations ∧
    s'.execNorm = s.execNorm ∧
    s'.brake = s.brake ∧
    s'.openContestations = s.openContestations ∧
    s'.auditDebts = s.auditDebts := by
  rcases hStep with ⟨hQueue, rfl⟩
  exact ⟨hQueue, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **7. `linearizationIntegrity` (Closes phantom confirmation, stranded dispatch, uncertain deadlock, & unsafe dispatch):**
(a) Every committed `.confirmAttempt` requires confirmation receipt, lock ownership `.lockedBy attemptId`,
    untainted `deps`, and a matching dispatched entry at `s.stageEpoch`;
(b) Every committed `.dispatchTimeout` requires lock ownership and matching dispatch at `s.stageEpoch`;
(c) Concrete witnesses from clean free `s₀`:
    - `fenceCommit 1 [7]` reaches `s₁` locked by `1`, blocking `confirmAttempt 999 [] true` and
      stuttering on `confirmReject 999 [] true`;
    - `lateRefute 7 42` from `s₁` blocks `dispatchToHost 1` while keeping `abortLocalQueue 1`
      enabled to return `.free`;
    - `dispatchToHost 1` from `s₁` reaches `s₂` where `.migrate` is blocked (`.migrateReject` stutters),
      and after `dispatchTimeout 1` reaches `.uncertain 1`, `resolveUncertain 1 [7] false true`
      cleanly settles back to `.free` with `pending = []`. -/
theorem linearizationIntegrity :
    (∀ s attemptId deps receiptOk s',
      govProcess.step s (.confirmAttempt attemptId deps receiptOk) s' →
      receiptOk = true ∧
      isLockedBy attemptId s.worldFront.availability = true ∧
      allUntaintedDeps s.worldFront deps = true ∧
      hasMatchingConfirm attemptId s.stageEpoch deps s.pending = true ∧
      s'.worldFront.availability = .free) ∧
    (∀ s attemptId s',
      govProcess.step s (.dispatchTimeout attemptId) s' →
      isLockedBy attemptId s.worldFront.availability = true ∧
      hasMatchingDispatch attemptId s.stageEpoch s.pending = true ∧
      s'.worldFront.availability = .uncertain attemptId) ∧
    (let s₀ : GovRuntimeState := {
        worldFront := {
          availability := .free
          activeDeps := []
          lineageAncestry := []
          taintSet := []
          clearedTaints := []
        }
        pending := []
        auditDebts := []
        execNorm := { suspendedByBrake := false, validUntil := 10 }
        brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
        openContestations := []
        obligations := []
        clock := 0
        seq := 0
        stageEpoch := 0
      }
      ∃ s₁ sRef sAbr s₂ sM sTO sRes sTORef sResTaint,
        govProcess.step s₀ (.fenceCommit 1 [7]) s₁ ∧
        s₁.worldFront.availability = .lockedBy 1 ∧
        (¬ ∃ sBad, govProcess.step s₁ (.confirmAttempt 999 [] true) sBad) ∧
        govProcess.step s₁ (.confirmReject 999 [] true) s₁ ∧
        govProcess.step s₁ (.lateRefute 7 42) sRef ∧
        (¬ ∃ sD, govProcess.step sRef (.dispatchToHost 1) sD) ∧
        govProcess.step sRef (.abortLocalQueue 1) sAbr ∧
        sAbr.worldFront.availability = .free ∧
        govProcess.step s₁ (.dispatchToHost 1) s₂ ∧
        (¬ ∃ sMig, govProcess.step s₂ .migrate sMig) ∧
        govProcess.step s₂ .migrateReject sM ∧
        sM = s₂ ∧
        govProcess.step s₂ (.dispatchTimeout 1) sTO ∧
        sTO.worldFront.availability = .uncertain 1 ∧
        govProcess.step sTO (.resolveUncertain 1 [7] false true) sRes ∧
        sRes.worldFront.availability = .free ∧
        sRes.pending = [] ∧
        govProcess.step sTO (.lateRefute 7 42) sTORef ∧
        govProcess.step sTORef (.resolveUncertain 1 [7] true true) sResTaint ∧
        sResTaint.worldFront.availability = .free ∧
        sResTaint.pending = [] ∧
        sResTaint.worldFront.activeDeps = [7] ∧
        (7, 42) ∈ sResTaint.worldFront.taintSet ∧
        v5FenceEnabled sResTaint = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s attemptId deps receiptOk s' ⟨hRec, hLock, hUnt, hMatch, hEq⟩
    subst hEq
    exact ⟨hRec, hLock, hUnt, hMatch, rfl⟩
  · intro s attemptId s' ⟨hLock, hMatch, hEq⟩
    subst hEq
    exact ⟨hLock, hMatch, rfl⟩
  · dsimp only
    let s₀ : GovRuntimeState := {
      worldFront := {
        availability := .free
        activeDeps := []
        lineageAncestry := []
        taintSet := []
        clearedTaints := []
      }
      pending := []
      auditDebts := []
      execNorm := { suspendedByBrake := false, validUntil := 10 }
      brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
      openContestations := []
      obligations := []
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let s₁ : GovRuntimeState := {
      s₀ with
      worldFront := { s₀.worldFront with
        availability := .lockedBy 1
        lineageAncestry := s₀.worldFront.lineageAncestry ++ [7] }
      pending := s₀.pending ++ [{
        attemptId := 1
        stageEpoch := s₀.stageEpoch
        stage := .locallyQueued
        deps := [7]
      }]
      seq := s₀.seq + 1
    }
    let sRef : GovRuntimeState := {
      s₁ with
      worldFront := { s₁.worldFront with taintSet := s₁.worldFront.taintSet ++ [(7, 42)] }
      auditDebts := s₁.auditDebts ++ [(7, 42)]
      seq := s₁.seq + 1
    }
    let sAbr : GovRuntimeState := {
      sRef with
      worldFront := { sRef.worldFront with availability := .free }
      pending := dropAttempt 1 sRef.pending
      seq := sRef.seq + 1
    }
    let s₂ : GovRuntimeState := {
      s₁ with
      pending := setAttemptStage 1 .dispatchedToHost s₁.pending
      seq := s₁.seq + 1
    }
    let sTO : GovRuntimeState := {
      s₂ with
      worldFront := { s₂.worldFront with availability := .uncertain 1 }
      pending := setAttemptStage 1 .indeterminate s₂.pending
      seq := s₂.seq + 1
    }
    let sRes : GovRuntimeState := {
      sTO with
      worldFront := { sTO.worldFront with availability := .free }
      pending := dropAttempt 1 sTO.pending
      seq := sTO.seq + 1
    }
    let sTORef : GovRuntimeState := {
      sTO with
      worldFront := { sTO.worldFront with taintSet := sTO.worldFront.taintSet ++ [(7, 42)] }
      auditDebts := sTO.auditDebts ++ [(7, 42)]
      seq := sTO.seq + 1
    }
    let sResTaint : GovRuntimeState := {
      sTORef with
      worldFront := { sTORef.worldFront with
        availability := .free
        activeDeps := [7]
        lineageAncestry := sTORef.worldFront.lineageAncestry ++ [7] }
      pending := dropAttempt 1 sTORef.pending
      seq := sTORef.seq + 1
    }
    have hStep1 : govProcess.step s₀ (.fenceCommit 1 [7]) s₁ := ⟨rfl, rfl, rfl, rfl⟩
    have hRef : govProcess.step s₁ (.lateRefute 7 42) sRef := rfl
    have hAbr : govProcess.step sRef (.abortLocalQueue 1) sAbr :=
      ⟨rfl, ⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [7] },
        List.Mem.head _, rfl, rfl, rfl⟩, rfl⟩
    have hDisp : govProcess.step s₁ (.dispatchToHost 1) s₂ :=
      ⟨⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [7] },
        List.Mem.head _, rfl, rfl, rfl, rfl⟩, rfl⟩
    have hTO : govProcess.step s₂ (.dispatchTimeout 1) sTO := ⟨rfl, rfl, rfl⟩
    have hRes : govProcess.step sTO (.resolveUncertain 1 [7] false true) sRes :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hTORef : govProcess.step sTO (.lateRefute 7 42) sTORef := rfl
    have hResTaint : govProcess.step sTORef (.resolveUncertain 1 [7] true true) sResTaint :=
      ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨s₁, sRef, sAbr, s₂, s₂, sTO, sRes, sTORef, sResTaint,
      hStep1, rfl, ?_, ⟨Or.inr (Or.inl rfl), rfl⟩,
      hRef, ?_, hAbr, rfl, hDisp, ?_, ⟨rfl, rfl⟩, rfl, hTO, rfl, hRes, rfl, rfl,
      hTORef, hResTaint, rfl, rfl, rfl, List.Mem.head _, rfl⟩
    · rintro ⟨sBad, _, hLock, _⟩
      exact Bool.noConfusion hLock
    · rintro ⟨sD, ⟨p, hp, _, _, _, hAuth⟩, _⟩
      cases hp with
      | head => exact Bool.noConfusion hAuth
      | tail _ hTail => cases hTail
    · rintro ⟨sMig, hNoPend, _⟩
      exact Bool.noConfusion hNoPend

/-! ## 4. External Clock Fairness, Sunset Inevitability & `dueFloor` Coupling (`②-c`) -/

private theorem natLeOrGt : ∀ a b : Nat, a ≤ b ∨ b < a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_lt_succ _)
  | a + 1, b + 1 =>
    match natLeOrGt a b with
    | .inl h => .inl (Nat.succ_le_succ h)
    | .inr h => .inr (Nat.succ_lt_succ h)

private theorem leOfBleTrue : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3] at h
    exact Nat.succ_le_succ (leOfBleTrue h)

private theorem leOfBleFalse : ∀ {a b : Nat}, Nat.ble a b = false → b ≤ a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3] at h
    exact Nat.succ_le_succ (leOfBleFalse h)

private def natMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

private theorem leNatMaxLeft (a b : Nat) : a ≤ natMax a b := by
  dsimp [natMax]
  cases h : Nat.ble a b with
  | true => exact leOfBleTrue h
  | false => exact Nat.le_refl _

private theorem leNatMaxRight (a b : Nat) : b ≤ natMax a b := by
  dsimp [natMax]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl _
  | false => exact leOfBleFalse h

private theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
    exact congrArg Nat.succ (natSubAddCancel (Nat.le_of_succ_le_succ h))

private theorem natAddSubOfLe {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  (Nat.add_comm a (b - a)).trans (natSubAddCancel h)

private theorem natAddSubCancelLeft : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact natAddSubCancelLeft a b

private theorem leAddSub (a b : Nat) : b ≤ a + (b - a) := by
  cases natLeOrGt b a with
  | inl h => exact Nat.le_trans h (Nat.le_add_right a (b - a))
  | inr h =>
    have hEq : a + (b - a) = b := natAddSubOfLe (Nat.le_of_lt h)
    rw [hEq]
    exact Nat.le_refl b

/-- Internal sub-process excluding external `.clockTick`. -/
def nonClockGovProcess : Process GovRuntimeState GovAction where
  step s a t := isClockTickAction a = false ∧ govStep s a t

/-- External tick-only sub-process. -/
def tickOnlyProcess : Process GovRuntimeState GovAction where
  step s a t := isClockTickAction a = true ∧ govStep s a t

private theorem nonClockStepPreservesClock {s s' : GovRuntimeState} {a : GovAction}
    (hNonClock : isClockTickAction a = false) (hStep : govStep s a s') :
    s'.clock = s.clock := by
  have hImm := (clockPumpingImmunity s a s' hStep)
  cases hRej : isRejectedAction a with
  | true => exact (hImm.1 hRej).2.1
  | false => exact (hImm.2.1 ⟨hRej, hNonClock⟩).1

private theorem nonClockTracePreservesClock {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonClockGovProcess s₀ as s) : s.clock = s₀.clock := by
  induction tr with
  | nil => rfl
  | @cons _ mid _ a _ hStep _ ih =>
    exact ih.trans (nonClockStepPreservesClock hStep.1 hStep.2)

/-- **8. `internalActionsCannotPumpClock`:**
No finite sequence of internal actions (committed OR rejected, excluding `.clockTick`) can advance
`clock`; e.g., `.lateRefute`, `.migrate`, and `.amendObligation` bump `seq` ONLY (`clock' = clock`). -/
theorem internalActionsCannotPumpClock {s₀ s : GovRuntimeState}
    (hReach : Reach nonClockGovProcess s₀ s) : s.clock = s₀.clock := by
  obtain ⟨as, tr⟩ := hReach
  exact nonClockTracePreservesClock tr

private def tickClockState (k : Nat) (s : GovRuntimeState) : GovRuntimeState :=
  { s with clock := s.clock + k }

private theorem tickClockReach (s : GovRuntimeState) :
    ∀ k : Nat, Reach govProcess s (tickClockState k s)
  | 0 => Reach.refl govProcess s
  | k + 1 =>
    have hOne : govProcess.step (tickClockState k s) .clockTick (tickClockState (k + 1) s) := by
      dsimp [govProcess, govStep, tickClockState]
      rw [Nat.add_assoc]
    Reach.trans (tickClockReach s k) (Reach.ofStep hOne)

/-- **9. `quiescentSunsetReachable`:**
Resolves the Quiescent-Halt Paradox: from ANY active-brake state `s` (`brake.status = .active untilClock`),
pure external `.clockTick` steps followed by one `.sunsetRelease` release the brake WITHOUT touching
`worldFront`, `pending`, `auditDebts`, `obligations`, `stageEpoch`, `openContestations`, or `execNorm`,
incrementing `seq` by exactly `+1` (only from `.sunsetRelease`). -/
theorem quiescentSunsetReachable (s : GovRuntimeState) (untilClock : Nat)
    (hAct : s.brake.status = .active untilClock) :
    ∃ s', Reach govProcess s s' ∧
      s'.brake.status = .released ∧
      untilClock ≤ s'.clock ∧
      (s.clock ≤ untilClock → s'.clock = untilClock) ∧
      s'.seq = s.seq + 1 ∧
      s'.worldFront = s.worldFront ∧
      s'.pending = s.pending ∧
      s'.auditDebts = s.auditDebts ∧
      s'.obligations = s.obligations ∧
      s'.stageEpoch = s.stageEpoch ∧
      s'.openContestations = s.openContestations ∧
      s'.execNorm = s.execNorm := by
  let k := untilClock - s.clock
  let sTick := tickClockState k s
  have hTick : Reach govProcess s sTick := tickClockReach s k
  have hDue : untilClock ≤ sTick.clock := leAddSub s.clock untilClock
  let s' : GovRuntimeState := {
    sTick with
    brake := { sTick.brake with status := .released }
    seq := sTick.seq + 1
  }
  have hRel : govProcess.step sTick .sunsetRelease s' := ⟨untilClock, hAct, hDue, rfl⟩
  refine ⟨s', Reach.trans hTick (Reach.ofStep hRel), rfl, hDue, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro hLe
  exact natAddSubOfLe hLe

def Enabled (P : Process S A) (s : S) (a : A) : Prop :=
  ∃ s', P.step s a s'

def ClockProgress (r : Run govProcess) : Prop :=
  ∀ T : Nat, ∃ n : Nat, T ≤ (r.state n).clock

def PosWeakFair (P : Process S A) (r : Run P) (a : A) : Prop :=
  ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

def ClockPeriod (P : Nat) (r : Run govProcess) : Prop :=
  0 < P ∧ ∀ k : Nat, (r.state k).clock < (r.state (k + P)).clock

def BoundedFair (P : Process S A) (Δ : Nat) (r : Run P) (a : A) : Prop :=
  ∀ n : Nat, ∃ m : Nat, n ≤ m ∧ m ≤ n + Δ ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

/-- **10. `sunsetStarvationCounterexamples`:**
Establishes dual independence of `ClockProgress` and `PosWeakFair .sunsetRelease` even with
`reinvokeBudget = 0`:
1. *Idle clock starvation*: a run stuttering on `.fenceReject` satisfies `PosWeakFair .sunsetRelease`
   (since `clock = 0 < 1 = untilClock`), has `reinvokeBudget = 0`, yet stays `.active 1` forever;
2. *Scheduler starvation under `ClockProgress`*: a run advancing `.clockTick` forever satisfies
   `ClockProgress` and keeps `.sunsetRelease` enabled at every step (`1 ≤ clock`), with `reinvokeBudget = 0`,
   yet stays `.active 1` forever;
3. *Internal committed scheduler starvation*: a run executing `.amendObligation` forever with
   `1 ≤ clock = 1` and `reinvokeBudget = 0` pumps `seq` forever while staying `.active 1` forever. -/
theorem sunsetStarvationCounterexamples :
    (∃ rIdle : Run govProcess,
      (rIdle.state 0).brake.reinvokeBudget = 0 ∧
      PosWeakFair govProcess rIdle .sunsetRelease ∧
      ¬ ClockProgress rIdle ∧
      (∀ n, (rIdle.state n).brake.status = .active 1 ∧ (rIdle.state n).clock = 0)) ∧
    (∃ rSched : Run govProcess,
      (rSched.state 0).brake.reinvokeBudget = 0 ∧
      ClockProgress rSched ∧
      (∀ n, (rSched.state n).brake.status = .active 1 ∧
            1 ≤ (rSched.state n).clock ∧
            Enabled govProcess (rSched.state n) .sunsetRelease)) ∧
    (∃ rInt : Run govProcess,
      (rInt.state 0).brake.reinvokeBudget = 0 ∧
      (∀ n, (rInt.state n).brake.status = .active 1 ∧
            (rInt.state n).clock = 1 ∧
            (rInt.state n).seq = n ∧
            Enabled govProcess (rInt.state n) .sunsetRelease)) := by
  let sBase : GovRuntimeState := {
    worldFront := {
      availability := .free
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    pending := []
    auditDebts := []
    execNorm := { suspendedByBrake := true, validUntil := 10 }
    brake := { status := .active 1, sunsetDuration := 1, reinvokeBudget := 0, quorum := 1 }
    openContestations := []
    obligations := []
    clock := 0
    seq := 0
    stageEpoch := 0
  }
  let rIdle : Run govProcess := {
    state := fun _ => sBase
    act := fun _ => .fenceReject
    step := fun _ => ⟨rfl, rfl⟩
  }
  let rSched : Run govProcess := {
    state := fun n => { sBase with clock := 1 + n }
    act := fun _ => .clockTick
    step := fun n => by
      dsimp [govProcess, govStep]
      rw [Nat.add_assoc]
  }
  let rInt : Run govProcess := {
    state := fun n => { sBase with clock := 1, seq := n }
    act := fun _ => .amendObligation 0 0 0 true
    step := fun _ => ⟨rfl, rfl⟩
  }
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rIdle, rfl, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · intro N
      refine ⟨N, Nat.le_refl N, Or.inr ?_⟩
      rintro ⟨s', untilClock, hAct, hDue, _⟩
      cases hAct
      exact Nat.not_succ_le_zero 0 hDue
    · intro hProg
      obtain ⟨n, hn⟩ := hProg 1
      exact Nat.not_succ_le_zero 0 hn
  · refine ⟨rSched, rfl, ?_, ?_⟩
    · intro T
      exact ⟨T, Nat.le_add_left T 1⟩
    · intro n
      have hDue : 1 ≤ 1 + n := Nat.le_add_right 1 n
      have hEn : Enabled govProcess (rSched.state n) .sunsetRelease := by
        obtain ⟨s', hStep, _⟩ := unconditionalSunsetSafety (rSched.state n) 1 rfl hDue
        exact ⟨s', hStep⟩
      exact ⟨rfl, hDue, hEn⟩
  · refine ⟨rInt, rfl, ?_⟩
    intro n
    have hEn : Enabled govProcess (rInt.state n) .sunsetRelease := by
      obtain ⟨s', hStep, _⟩ := unconditionalSunsetSafety (rInt.state n) 1 rfl (Nat.le_refl 1)
      exact ⟨s', hStep⟩
    exact ⟨rfl, rfl, rfl, hEn⟩

/-- Monotonicity of `clock` across any single `govProcess` step. -/
theorem govStepClockMono (s s' : GovRuntimeState) (a : GovAction)
    (hStep : govProcess.step s a s') : s.clock ≤ s'.clock := by
  have hImm := clockPumpingImmunity s a s' hStep
  cases hRej : isRejectedAction a with
  | true =>
    have hEq := (hImm.1 hRej).2.1
    exact hEq ▸ Nat.le_refl s.clock
  | false =>
    cases hTick : isClockTickAction a with
    | true =>
      have hEq := (hImm.2.2 hTick).2.1
      exact hEq ▸ Nat.le_succ s.clock
    | false =>
      have hEq := (hImm.2.1 ⟨hRej, hTick⟩).1
      exact hEq ▸ Nat.le_refl s.clock

private theorem runClockAdd (r : Run govProcess) (i : Nat) :
    ∀ d : Nat, (r.state i).clock ≤ (r.state (i + d)).clock
  | 0 => Nat.le_refl _
  | d + 1 =>
    Nat.le_trans (runClockAdd r i d) (govStepClockMono _ _ _ (r.step (i + d)))

theorem runClockMono (r : Run govProcess) {i j : Nat} (h : i ≤ j) :
    (r.state i).clock ≤ (r.state j).clock := by
  have hEq : i + (j - i) = j := natAddSubOfLe h
  exact hEq ▸ runClockAdd r i (j - i)

/-- Single-step classification while the brake is `.active u`:
either `.released`, unchanged `brake`, or `.invokeBrake` strictly spending `1` from `reinvokeBudget`. -/
theorem govStepActiveStepBehavior {s s' : GovRuntimeState} {a : GovAction} {u : Nat}
    (hStep : govProcess.step s a s') (hAct : s.brake.status = .active u) :
    s'.brake.status = .released ∨
    (s'.brake.status = .active u ∧
      s'.brake.reinvokeBudget = s.brake.reinvokeBudget ∧
      s'.brake.sunsetDuration = s.brake.sunsetDuration) ∨
    (∃ u', 0 < s.brake.reinvokeBudget ∧
      s'.brake.status = .active u' ∧
      u' = s.clock + s.brake.sunsetDuration ∧
      s'.brake.reinvokeBudget + 1 = s.brake.reinvokeBudget ∧
      s'.brake.sunsetDuration = s.brake.sunsetDuration ∧
      s'.clock = s.clock) := by
  cases a with
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | lateRefute _ _ => subst hStep; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | invokeBrake =>
    rcases hStep with ⟨hPos, rfl⟩
    exact Or.inr (Or.inr ⟨s.clock + s.brake.sunsetDuration,
      hPos, rfl, rfl, natSubAddCancel hPos, rfl, rfl⟩)
  | invokeBrakeReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | revokeVote _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Or.inl rfl
  | sunsetRelease => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inl rfl
  | humanReauthorize _ =>
    rcases hStep with ⟨_, hBrk, _⟩
    rw [hAct] at hBrk
    exact Bool.noConfusion hBrk
  | migrate => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | migrateReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | amendObligation _ _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | clockTick => subst hStep; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)

/-- Shared finite-horizon scan over `[n, n + d]` used by both `fairClockSunsetInevitable` and
`boundedFairSunsetDeadline`. -/
theorem runActiveWindow (r : Run govProcess) (n u b₀ : Nat)
    (hAct : (r.state n).brake.status = .active u)
    (hBud : (r.state n).brake.reinvokeBudget = b₀) :
    ∀ d : Nat,
      (∃ j, n ≤ j ∧ j ≤ n + d ∧
        ((r.state j).brake.status = .released ∨
          ∃ u', (r.state j).brake.status = .active u' ∧
            (r.state j).brake.reinvokeBudget + 1 = b₀ ∧
            u' = (r.state j).clock + (r.state n).brake.sunsetDuration ∧
            (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration)) ∨
      ((r.state (n + d)).brake.status = .active u ∧
        (r.state (n + d)).brake.reinvokeBudget = b₀ ∧
        (r.state (n + d)).brake.sunsetDuration = (r.state n).brake.sunsetDuration)
  | 0 => Or.inr ⟨hAct, hBud, rfl⟩
  | d + 1 => by
    cases runActiveWindow r n u b₀ hAct hBud d with
    | inl hFound =>
      obtain ⟨j, hnj, hjd, hDisj⟩ := hFound
      exact Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ _), hDisj⟩
    | inr hStill =>
      obtain ⟨hActD, hBudD, hDurD⟩ := hStill
      have hStep := r.step (n + d)
      rcases govStepActiveStepBehavior hStep hActD with
        hRel | ⟨hActN, hBudN, hDurN⟩ | ⟨u', _, hActN, hUN, hBudN, hDurN, hClkN⟩
      · exact Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _, Or.inl hRel⟩
      · exact Or.inr ⟨hActN, hBudN.trans hBudD, hDurN.trans hDurD⟩
      · refine Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _,
          Or.inr ⟨u', hActN, hBudN.trans hBudD, ?_, hDurN.trans hDurD⟩⟩
        rw [← hClkN, hDurD] at hUN
        exact hUN

private theorem activeWindowOutcome (r : Run govProcess) (n u m : Nat)
    (hnm : n ≤ m) (hAct : (r.state n).brake.status = .active u)
    (hDue : u ≤ (r.state m).clock)
    (hFairM : r.act m = .sunsetRelease ∨ ¬ Enabled govProcess (r.state m) .sunsetRelease) :
    (∃ j, n ≤ j ∧ j ≤ m + 1 ∧ (r.state j).brake.status = .released) ∨
    (∃ j, n ≤ j ∧ j ≤ m ∧
      ∃ u', (r.state j).brake.status = .active u' ∧
        (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget ∧
        u' = (r.state j).clock + (r.state n).brake.sunsetDuration ∧
        (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration) := by
  have hmEq : n + (m - n) = m := natAddSubOfLe hnm
  cases runActiveWindow r n u (r.state n).brake.reinvokeBudget hAct rfl (m - n) with
  | inl hFound =>
    obtain ⟨j, hnj, hjm, hDisj⟩ := hFound
    rw [hmEq] at hjm
    cases hDisj with
    | inl hRel => exact Or.inl ⟨j, hnj, Nat.le_succ_of_le hjm, hRel⟩
    | inr hReinv =>
      obtain ⟨u', hAct', hBud', hU', hDur'⟩ := hReinv
      exact Or.inr ⟨j, hnj, hjm, u', hAct', hBud', hU', hDur'⟩
  | inr hStill =>
    obtain ⟨hActM, _, _⟩ := hStill
    rw [hmEq] at hActM
    cases hFairM with
    | inl hActRel =>
      have hStepM : govProcess.step (r.state m) .sunsetRelease (r.state (m + 1)) :=
        hActRel ▸ r.step m
      rcases hStepM with ⟨_, _, _, hEq⟩
      have hRel : (r.state (m + 1)).brake.status = .released := by
        rw [hEq]
      exact Or.inl ⟨m + 1, Nat.le_succ_of_le hnm, Nat.le_refl _, hRel⟩
    | inr hNotEn =>
      obtain ⟨s', hStepEn, _⟩ := unconditionalSunsetSafety (r.state m) u hActM hDue
      exact False.elim (hNotEn ⟨s', hStepEn⟩)

private theorem fairSunsetStep (r : Run govProcess) (n u : Nat)
    (hProg : ClockProgress r) (hFair : PosWeakFair govProcess r .sunsetRelease)
    (hAct : (r.state n).brake.status = .active u) :
    (∃ j, n ≤ j ∧ (r.state j).brake.status = .released) ∨
    (∃ j u', n ≤ j ∧
      (r.state j).brake.status = .active u' ∧
      (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget) := by
  obtain ⟨N, hN⟩ := hProg u
  let N' := natMax n N
  have hnN' : n ≤ N' := leNatMaxLeft n N
  have hNN' : N ≤ N' := leNatMaxRight n N
  obtain ⟨m, hN'm, hFairM⟩ := hFair N'
  have hnm : n ≤ m := Nat.le_trans hnN' hN'm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (runClockMono r (Nat.le_trans hNN' hN'm))
  cases activeWindowOutcome r n u m hnm hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, _, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, _, u', hAct', hBud', _, _⟩ := hReinv
    exact Or.inr ⟨j, u', hnj, hAct', hBud'⟩

private theorem fairSunsetByBudget (b : Nat) :
    ∀ (r : Run govProcess) (n u : Nat),
      ClockProgress r → PosWeakFair govProcess r .sunsetRelease →
      (r.state n).brake.status = .active u →
      (r.state n).brake.reinvokeBudget ≤ b →
      ∃ k, n ≤ k ∧ (r.state k).brake.status = .released := by
  induction b with
  | zero =>
    intro r n u hProg hFair hAct hLeB
    cases fairSunsetStep r n u hProg hFair hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨j, _, _, _, hBud'⟩ := hReinv
      have hBad : (r.state j).brake.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ b' ih =>
    intro r n u hProg hFair hAct hLeB
    cases fairSunsetStep r n u hProg hFair hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨j, u', hnj, hAct', hBud'⟩ := hReinv
      have hSuccLe : (r.state j).brake.reinvokeBudget + 1 ≤ b' + 1 := hBud' ▸ hLeB
      have hLeB' : (r.state j).brake.reinvokeBudget ≤ b' := Nat.le_of_succ_le_succ hSuccLe
      obtain ⟨k, hjk, hRel⟩ := ih r j u' hProg hFair hAct' hLeB'
      exact ⟨k, Nat.le_trans hnj hjk, hRel⟩

/-- **11. `fairClockSunsetInevitable`:**
Under constructive external clock progress (`ClockProgress r`) and positive weak fairness for
`.sunsetRelease` (`PosWeakFair govProcess r .sunsetRelease`), ANY run starting from (or visiting) an
active brake at step `n` inevitably reaches `.released` in finitely many steps (regardless of initial
`reinvokeBudget`, even when `.humanReauthorize` exists in `govProcess`, because `.humanReauthorize` is
blocked whenever `brake.status = .active u`). -/
theorem fairClockSunsetInevitable (r : Run govProcess)
    (hProg : ClockProgress r) (hFair : PosWeakFair govProcess r .sunsetRelease) :
    ∀ n u, (r.state n).brake.status = .active u →
      ∃ k, n ≤ k ∧ (r.state k).brake.status = .released :=
  fun n u hAct =>
    fairSunsetByBudget (r.state n).brake.reinvokeBudget r n u hProg hFair hAct (Nat.le_refl _)

private theorem clockPeriodAdvance {P : Nat} (r : Run govProcess) (hPer : ClockPeriod P r)
    (n : Nat) : ∀ t : Nat, (r.state n).clock + t ≤ (r.state (n + P * t)).clock
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := clockPeriodAdvance r hPer n t
    have hStep := hPer.2 (n + P * t)
    have hSucc : (r.state n).clock + (t + 1) ≤ (r.state (n + P * t + P)).clock :=
      Nat.le_trans (Nat.succ_le_succ ih) hStep
    have hIdx : n + P * t + P = n + P * (t + 1) := by
      rw [Nat.add_assoc, Nat.mul_succ]
    exact hIdx ▸ hSucc

private theorem boundedSunsetStep (r : Run govProcess) (P Δ n u : Nat)
    (hPer : ClockPeriod P r) (hFair : BoundedFair govProcess Δ r .sunsetRelease)
    (hAct : (r.state n).brake.status = .active u) :
    (∃ j, n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ + 1) ∧
      (r.state j).brake.status = .released) ∨
    (∃ j u', n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ) ∧
      (r.state j).brake.status = .active u' ∧
      (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget ∧
      u' - (r.state j).clock = (r.state n).brake.sunsetDuration ∧
      (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration) := by
  let t := u - (r.state n).clock
  let N := n + P * t
  have hN : u ≤ (r.state N).clock :=
    Nat.le_trans (leAddSub (r.state n).clock u) (clockPeriodAdvance r hPer n t)
  obtain ⟨m, hNm, hmBound, hFairM⟩ := hFair N
  have hnm : n ≤ m := Nat.le_trans (Nat.le_add_right n (P * t)) hNm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (runClockMono r hNm)
  have hmCap : m ≤ n + (P * t + Δ) := (Nat.add_assoc n (P * t) Δ) ▸ hmBound
  have hm1Cap : m + 1 ≤ n + (P * t + Δ + 1) :=
    (Nat.add_assoc n (P * t + Δ) 1) ▸ Nat.succ_le_succ hmCap
  cases activeWindowOutcome r n u m hnm hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, hjm1, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, Nat.le_trans hjm1 hm1Cap, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, hjm, u', hAct', hBud', hU', hDur'⟩ := hReinv
    have hSubEq : u' - (r.state j).clock = (r.state n).brake.sunsetDuration := by
      rw [hU']
      exact natAddSubCancelLeft _ _
    exact Or.inr ⟨j, u', hnj, Nat.le_trans hjm hmCap,
      hAct', hBud', hSubEq, hDur'⟩

private theorem boundedSunsetByBudget (b : Nat) :
    ∀ (r : Run govProcess) (P Δ n u : Nat),
      ClockPeriod P r → BoundedFair govProcess Δ r .sunsetRelease →
      (r.state n).brake.status = .active u →
      (r.state n).brake.reinvokeBudget ≤ b →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              b * (P * (r.state n).brake.sunsetDuration + Δ) ∧
        (r.state k).brake.status = .released := by
  induction b with
  | zero =>
    intro r P Δ n u hPer hFair hAct hLeB
    cases boundedSunsetStep r P Δ n u hPer hFair hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨j, _, _, _, _, hBud', _, _⟩ := hReinv
      have hBad : (r.state j).brake.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ b' ih =>
    intro r P Δ n u hPer hFair hAct hLeB
    let t := u - (r.state n).clock
    let W := P * (r.state n).brake.sunsetDuration + Δ
    cases boundedSunsetStep r P Δ n u hPer hFair hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨j, u', hnj, hjCap, hAct', hBud', hSubEq, hDur'⟩ := hReinv
      have hSuccLe : (r.state j).brake.reinvokeBudget + 1 ≤ b' + 1 := hBud' ▸ hLeB
      have hLeB' : (r.state j).brake.reinvokeBudget ≤ b' := Nat.le_of_succ_le_succ hSuccLe
      obtain ⟨k, hjk, hkBound, hRel⟩ := ih r P Δ j u' hPer hFair hAct' hLeB'
      rw [hSubEq, hDur'] at hkBound
      have hkStep : k ≤ n + (P * t + Δ) + (W + 1) + b' * W :=
        Nat.le_trans hkBound (Nat.add_le_add_right (Nat.add_le_add_right hjCap (W + 1)) (b' * W))
      have hAlg : n + (P * t + Δ) + (W + 1) + b' * W =
          n + (P * t + Δ + 1) + (b' + 1) * W := by
        rw [Nat.add_comm W 1, ← Nat.add_assoc (n + (P * t + Δ)) 1 W,
            Nat.add_assoc n (P * t + Δ) 1, Nat.add_assoc (n + (P * t + Δ + 1)) W (b' * W),
            Nat.add_comm W (b' * W), ← Nat.succ_mul b' W]
      exact ⟨k, Nat.le_trans hnj hjk, hAlg ▸ hkStep, hRel⟩

/-- **12. `boundedFairSunsetDeadline`:**
Explicit constructive step upper bound under periodic external clock (`ClockPeriod P`, `0 < P`;
non-vacuous for active-brake runs at `P ≥ 2`) and bounded scheduler fairness (`BoundedFair Δ`):
reaching `.released` from `(r.state n).brake.status = .active u` takes at most
`(P * (u - clock_n) + Δ + 1) + budget_n * (P * sunsetDuration_n + Δ)` steps. -/
theorem boundedFairSunsetDeadline (r : Run govProcess) {P Δ : Nat}
    (hPer : ClockPeriod P r) (hFair : BoundedFair govProcess Δ r .sunsetRelease) :
    ∀ n u, (r.state n).brake.status = .active u →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              (r.state n).brake.reinvokeBudget * (P * (r.state n).brake.sunsetDuration + Δ) ∧
        (r.state k).brake.status = .released :=
  fun n u hAct =>
    boundedSunsetByBudget (r.state n).brake.reinvokeBudget r P Δ n u hPer hFair hAct (Nat.le_refl _)

def isInvokeBrakeAction : GovAction → Bool
  | .fenceCommit _ _ => false
  | .fenceReject => false
  | .abortLocalQueue _ => false
  | .dispatchToHost _ => false
  | .dispatchTimeout _ => false
  | .confirmAttempt _ _ _ => false
  | .confirmReject _ _ _ => false
  | .resolveUncertain _ _ _ _ => false
  | .lateRefute _ _ => false
  | .reconciliationCut _ _ => false
  | .invokeBrake => true
  | .invokeBrakeReject => false
  | .revokeVote _ => false
  | .sunsetRelease => false
  | .humanReauthorize _ => false
  | .migrate => false
  | .migrateReject => false
  | .amendObligation _ _ _ _ => false
  | .clockTick => false

def countInvokes : List GovAction → Nat
  | [] => 0
  | a :: as => (if isInvokeBrakeAction a then 1 else 0) + countInvokes as

private theorem nonHumanStepInvokeConservation {s s' : GovRuntimeState} {a : GovAction}
    (hStep : nonHumanGovProcess.step s a s') :
    (if isInvokeBrakeAction a then 1 else 0) + s'.brake.reinvokeBudget = s.brake.reinvokeBudget := by
  rcases hStep with ⟨hNon, hGov⟩
  cases a with
  | humanReauthorize _ => exact Bool.noConfusion hNon
  | invokeBrake =>
    rcases hGov with ⟨hPos, rfl⟩
    dsimp [isInvokeBrakeAction]
    exact (Nat.add_comm 1 _).trans (natSubAddCancel hPos)
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact Nat.zero_add _
  | confirmReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | resolveUncertain _ _ _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | lateRefute _ _ => subst hGov; exact Nat.zero_add _
  | reconciliationCut _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | invokeBrakeReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | revokeVote _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact Nat.zero_add _
  | sunsetRelease => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | migrate => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | migrateReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | amendObligation _ _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | clockTick => subst hGov; exact Nat.zero_add _

private theorem nonHumanTraceInvokeConservation {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonHumanGovProcess s₀ as s) :
    countInvokes as + s.brake.reinvokeBudget = s₀.brake.reinvokeBudget := by
  induction tr with
  | nil => exact Nat.zero_add _
  | @cons y mid z a rest hStep _ ih =>
    have hHead := nonHumanStepInvokeConservation hStep
    dsimp [countInvokes]
    rw [Nat.add_assoc, ih, hHead]

/-- **13. `nonHumanInvokeBudgetBound`:**
Across ANY trace/run without `.humanReauthorize`, total `.invokeBrake` invocations equal
`budget_start - budget_end` and are strictly bounded by initial `reinvokeBudget`. -/
theorem nonHumanInvokeBudgetBound {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonHumanGovProcess s₀ as s) :
    countInvokes as + s.brake.reinvokeBudget = s₀.brake.reinvokeBudget ∧
    countInvokes as ≤ s₀.brake.reinvokeBudget := by
  have hEq := nonHumanTraceInvokeConservation tr
  exact ⟨hEq, hEq ▸ Nat.le_add_right _ _⟩

private theorem nonHumanExhaustedReleasedInvariant :
    Invariant nonHumanGovProcess
      (fun s => s.brake.status = .released ∧
                s.brake.reinvokeBudget = 0 ∧
                s.execNorm.suspendedByBrake = true) := by
  intro s a t ⟨hNon, hGov⟩ ⟨hRel, hBud, hSusp⟩
  cases a with
  | humanReauthorize _ => exact Bool.noConfusion hNon
  | invokeBrake =>
    rcases hGov with ⟨hPos, _⟩
    rw [hBud] at hPos
    exact False.elim (Nat.not_lt_zero 0 hPos)
  | revokeVote _ =>
    rcases hGov with ⟨_, hAct, _⟩
    rw [hRel] at hAct
    cases hAct
  | sunsetRelease =>
    rcases hGov with ⟨_, hAct, _⟩
    rw [hRel] at hAct
    cases hAct
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | confirmReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | resolveUncertain _ _ _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | lateRefute _ _ => subst hGov; exact ⟨hRel, hBud, hSusp⟩
  | reconciliationCut _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | invokeBrakeReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | migrate => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | migrateReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | amendObligation _ _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | clockTick => subst hGov; exact ⟨hRel, hBud, hSusp⟩

/-- **14. `budgetExhaustedReleasedStaysReleased`:**
Once `brake.status = .released`, `reinvokeBudget = 0`, and `suspendedByBrake = true`, NO
`nonHumanGovProcess` trace can re-enter `.active` or lift Tier-2 custody (`suspendedByBrake = true`). -/
theorem budgetExhaustedReleasedStaysReleased {s₀ s : GovRuntimeState}
    (hRel : s₀.brake.status = .released)
    (hBud : s₀.brake.reinvokeBudget = 0)
    (hSusp : s₀.execNorm.suspendedByBrake = true)
    (hReach : Reach nonHumanGovProcess s₀ s) :
    s.brake.status = .released ∧
    s.brake.reinvokeBudget = 0 ∧
    s.execNorm.suspendedByBrake = true :=
  nonHumanExhaustedReleasedInvariant.reach hReach ⟨hRel, hBud, hSusp⟩

def oblState? (oblId : Nat) : List ObligationItem → Option (Bool × Nat)
  | [] => none
  | o :: os =>
    if Nat.beq o.oblId oblId then some (o.discharged, o.deadline)
    else oblState? oblId os

/-- Concrete `ObligationSpec` reading `GovRuntimeState.clock` and obligation items from
`GovRuntimeState.obligations` (used for both the semantic `dueFloor` obstruction witness and
full `ObligationProcessValid` verification on `tickOnlyProcess`). -/
def govOblSpec : ShengshengSkeleton.ObligationSpec GovRuntimeState Nat where
  clock := GovRuntimeState.clock
  triggerTime _ _ := 0
  outstanding oblId s := ∃ d, oblState? oblId s.obligations = some (false, d)
  discharged oblId s := ∃ d, oblState? oblId s.obligations = some (true, d)
  deadline oblId s :=
    match oblState? oblId s.obligations with
    | some (_, d) => d
    | none => 0
  triggerLeClock _ _ _ := Nat.zero_le _
  dischargedNotOutstanding _ _ hDis hOut := by
    rcases hDis with ⟨d₁, h1⟩
    rcases hOut with ⟨d₂, h2⟩
    have hEq : (true, d₁) = (false, d₂) := Option.some.inj (h1.symm.trans h2)
    cases hEq

private theorem andFalseFour : ∀ (a b c : Bool), (((a && false) && b) && c) = false
  | true, _, _ => rfl
  | false, _, _ => rfl

/-- **15. `dueFloorVsBrakeSuspensionObstruction`:**
Connects `GovRuntimeState` directly to `ShengshengSkeleton.ObligationSpec` / `dueFloor`:
1. Full `govProcess` CANNOT satisfy `ShengshengSkeleton.ObligationProcessValid v govProcess` for
   ANY `v` with `v.clock = GovRuntimeState.clock` (internal/rejected steps stall `clock`, and
   `.amendObligation` mutates obligation `deadline`);
2. On a locked, locally queued witness `s₀` (`availability = .lockedBy 1`, `pending = [.locallyQueued]`,
   empty taint/lineage/contestations, so every `.dispatchToHost 1` precondition holds EXCEPT active brake /
   `suspendedByBrake = true`; note `isCleanWorld` is false while locked, so `.humanReauthorize` also requires
   releasing the lock after sunset) with obligation `oblId = 1, deadline = 5`, `dueFloor govOblSpec`
   holds before timeout (`clock = 4`), fails semantically at overdue `clock = 10` (`¬ dueFloor`), yet
   `suspendedByBrake = true` blocks ALL `.dispatchToHost` across every `Reach nonHumanGovProcess s₀ s`;
3. Explicitly witnesses the `.amendObligation` escape caveat: amending `deadline := 50` restores
   semantic `dueFloor govOblSpec 1 sAm`, while safety suspension STILL blocks `.dispatchToHost`. -/
theorem dueFloorVsBrakeSuspensionObstruction :
    (∀ v : ShengshengSkeleton.ObligationSpec GovRuntimeState Nat,
      v.clock = GovRuntimeState.clock →
      ¬ ShengshengSkeleton.ObligationProcessValid v govProcess) ∧
    (∃ s₀ : GovRuntimeState,
      ShengshengSkeleton.dueFloor govOblSpec 1 { s₀ with clock := 4 } ∧
      govOblSpec.outstanding 1 s₀ ∧
      govOblSpec.deadline 1 s₀ = 5 ∧
      s₀.clock = 10 ∧
      ¬ ShengshengSkeleton.dueFloor govOblSpec 1 s₀ ∧
      s₀.worldFront.availability = .lockedBy 1 ∧
      s₀.brake.status = .active 20 ∧
      s₀.execNorm.suspendedByBrake = true ∧
      (∀ s, Reach nonHumanGovProcess s₀ s →
        s.execNorm.suspendedByBrake = true ∧
        ∀ aid s', ¬ govProcess.step s (.dispatchToHost aid) s') ∧
      (∃ sAm, govProcess.step s₀ (.amendObligation 1 10 50 true) sAm ∧
        ShengshengSkeleton.dueFloor govOblSpec 1 sAm ∧
        ∀ aid s', ¬ govProcess.step sAm (.dispatchToHost aid) s')) := by
  let sBase : GovRuntimeState := {
    worldFront := {
      availability := .lockedBy 1
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    pending := [{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [] }]
    auditDebts := []
    execNorm := { suspendedByBrake := true, validUntil := 100 }
    brake := { status := .active 20, sunsetDuration := 10, reinvokeBudget := 0, quorum := 1 }
    openContestations := []
    obligations := [{ oblId := 1, semanticSpecDigest := 10, deadline := 5, discharged := false }]
    clock := 10
    seq := 0
    stageEpoch := 0
  }
  refine ⟨?_, sBase, Or.inr ⟨⟨5, rfl⟩, Nat.lt_succ_self 4⟩,
    ⟨5, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · intro v hClk hValid
    have hStep : govProcess.step sBase GovAction.fenceReject sBase := ⟨rfl, rfl⟩
    have hUnit := hValid.clockUnitStep sBase GovAction.fenceReject sBase hStep
    rw [hClk] at hUnit
    dsimp [sBase] at hUnit
    exact Nat.ne_of_lt (Nat.lt_succ_self 10) hUnit
  · rintro (⟨_, hDis⟩ | ⟨_, hLt⟩)
    · cases hDis
    · dsimp [govOblSpec, oblState?, sBase] at hLt
      exact Nat.not_succ_le_zero 5
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt)))))
  · intro s hReach
    have hSusp : s.execNorm.suspendedByBrake = true :=
      nonHumanPreservesBrakeSuspended.reach hReach rfl
    refine ⟨hSusp, ?_⟩
    rintro aid s' ⟨⟨_, _, _, _, _, hAuth⟩, _⟩
    dsimp [dispatchAuthorized] at hAuth
    rw [hSusp] at hAuth
    change ((((_ && false) && !(isActiveBrake s.brake.status)) && Nat.blt s.clock s.execNorm.validUntil)) = true at hAuth
    rw [andFalseFour] at hAuth
    exact Bool.noConfusion hAuth
  · let sAm : GovRuntimeState := {
      sBase with
      obligations := [{ oblId := 1, semanticSpecDigest := 10, deadline := 50, discharged := false }]
      seq := sBase.seq + 1
    }
    refine ⟨sAm, ⟨rfl, rfl⟩, Or.inr ⟨⟨50, rfl⟩, Nat.le_add_left 11 39⟩, ?_⟩
    rintro aid s' ⟨⟨_, _, _, _, _, hAuth⟩, _⟩
    dsimp [dispatchAuthorized, sAm, sBase] at hAuth
    change ((((_ && false) && !(isActiveBrake sAm.brake.status)) && Nat.blt 10 100)) = true at hAuth
    rw [andFalseFour] at hAuth
    exact Bool.noConfusion hAuth

/-- **16. `tickProjectedClockUnitStep`:**
Proves the COMPLETE `ShengshengSkeleton.ObligationProcessValid govOblSpec tickOnlyProcess` record
(`clockUnitStep`, `nonResettable`, `dischargedStable`) on the restricted tick-only sub-system
`tickOnlyProcess` (since `.clockTick` keeps `obligations` unchanged while advancing `clock` by `+1`).
*(Note: this is validity for the restricted sub-system `tickOnlyProcess`, not a general projection
theorem for arbitrary mixed `govProcess` runs where `.amendObligation` mutates `obligations` and
non-tick transitions leave `clock` unchanged.)* -/
theorem tickProjectedClockUnitStep :
    ShengshengSkeleton.ObligationProcessValid govOblSpec tickOnlyProcess where
  clockUnitStep s a t hStep := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    exact hEq.2.1
  nonResettable b s a t hStep hOut _ := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    have hOblEq : t.obligations = s.obligations := hEq.1 ▸ rfl
    refine ⟨Or.inl ?_, ?_, rfl⟩
    · dsimp [govOblSpec] at hOut ⊢
      rw [hOblEq]
      exact hOut
    · dsimp [govOblSpec]
      rw [hOblEq]
  dischargedStable b s a t hStep hDis := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    have hOblEq : t.obligations = s.obligations := hEq.1 ▸ rfl
    dsimp [govOblSpec] at hDis ⊢
    rw [hOblEq]
    exact hDis

