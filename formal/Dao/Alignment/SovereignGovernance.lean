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
reachability theorems:

1. **`clockPumpingImmunity`**: every rejected transition (`fenceReject`, `invokeBrakeReject`,
   `migrateReject`) performs zero state write and keeps `clock' = clock ∧ seq' = seq`;
   every committed transition strictly increments `clock' = clock + 1 ∧ seq' = seq + 1`.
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
   releases to `.released`, and strictly preserves `suspendedByBrake = true`.
5. **`humanSovereigntyBoundary`**: across ANY trace of `nonHumanGovProcess` (every non-human step,
   including `SunsetRelease`, `Migrate`, `ReconciliationCut`, `InvokeBrake`, `RevokeVote`, `FENCE`),
   `suspendedByBrake = true` is a `ViabilityKernel` invariant; ONLY `HumanReauthorize true` under
   `status ≠ .active ∧ Clean ∧ openContestations = []` can lift `suspendedByBrake` to `false`.
   *(Note: `humanSig`, `independentAuth`, `receiptOk`, monotonic external clock/fairness, and
   out-of-band host tampering are outside the modeled transition alphabet.)*
6. **`migrateConservation`** & **`linearizationIntegrity`**: committed `Migrate` preserves
   `obligations`, `execNorm`, `brake`, `openContestations`, and `auditDebts` identically within the
   modeled transition system; `.confirmAttempt` and `.dispatchTimeout` require lock ownership,
   matching pending entry/stage/epoch/deps, untainted dependencies, and confirmation receipt,
   refuting phantom-confirmation lock-stealing traces.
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
`sunsetRelease`, non-bypassable `humanReauthorize`, and rejected-op zero-write/zero-clock-bump. -/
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
      clock := s.clock + 1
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
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .dispatchToHost attemptId =>
    (∃ p ∈ s.pending, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
      p.stageEpoch = s.stageEpoch ∧ dispatchAuthorized s attemptId p.deps = true) ∧
    s' = { s with
      pending := setAttemptStage attemptId .dispatchedToHost s.pending
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .dispatchTimeout attemptId =>
    isLockedBy attemptId s.worldFront.availability = true ∧
    hasMatchingDispatch attemptId s.stageEpoch s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .uncertain attemptId }
      pending := setAttemptStage attemptId .indeterminate s.pending
      clock := s.clock + 1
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
      clock := s.clock + 1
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
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .lateRefute useId receiptId =>
    s' = { s with
      worldFront := { s.worldFront with
        taintSet := s.worldFront.taintSet ++ [(useId, receiptId)] }
      auditDebts := s.auditDebts ++ [(useId, receiptId)]
      clock := s.clock + 1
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
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .invokeBrake =>
    0 < s.brake.reinvokeBudget ∧
    s' = { s with
      execNorm := { s.execNorm with suspendedByBrake := true }
      brake := { s.brake with
        status := .active (s.clock + s.brake.sunsetDuration)
        reinvokeBudget := s.brake.reinvokeBudget - 1 }
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .invokeBrakeReject =>
    s.brake.reinvokeBudget = 0 ∧ s' = s
  | .revokeVote votesCount =>
    ∃ untilClock, s.brake.status = .active untilClock ∧
      s.clock < untilClock ∧ s.brake.quorum ≤ votesCount ∧
    s' = { s with
      brake := { s.brake with status := .released }
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .sunsetRelease =>
    ∃ untilClock, s.brake.status = .active untilClock ∧ untilClock ≤ s.clock ∧
    s' = { s with
      brake := { s.brake with status := .released }
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .humanReauthorize humanSig =>
    humanSig = true ∧
    isActiveBrake s.brake.status = false ∧
    isCleanWorld s.worldFront = true ∧
    s.openContestations.isEmpty = true ∧
    s' = { s with
      execNorm := { s.execNorm with suspendedByBrake := false }
      brake := { s.brake with reinvokeBudget := 1 }
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .migrate =>
    noUnresolvedPending s.pending = true ∧
    s' = { s with
      stageEpoch := s.stageEpoch + 1
      clock := s.clock + 1
      seq := s.seq + 1 }
  | .migrateReject =>
    noUnresolvedPending s.pending = false ∧ s' = s
  | .amendObligation oblId newDigest newDeadline consent =>
    consent = true ∧
    s' = { s with
      obligations := amendOblList oblId newDigest newDeadline s.obligations
      clock := s.clock + 1
      seq := s.seq + 1 }

def govProcess : Process GovRuntimeState GovAction where
  step := govStep

def nonHumanGovProcess : Process GovRuntimeState GovAction where
  step s a t := isNonHumanAction a = true ∧ govStep s a t

/-! ## 3. Universal Invariant & Sovereignty Theorems (`#[]`) -/

/-- **1. `clockPumpingImmunity`:**
Every rejected transition writes zero fields and leaves `clock`, `seq`, and `worldFront` untouched;
every committed transition strictly advances `clock' = clock + 1 ∧ seq' = seq + 1`. -/
theorem clockPumpingImmunity (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState)
    (hStep : govProcess.step s a s') :
    (isRejectedAction a = true → s' = s ∧ s'.clock = s.clock ∧ s'.seq = s.seq) ∧
    (isRejectedAction a = false → s'.clock = s.clock + 1 ∧ s'.seq = s.seq + 1) := by
  cases a with
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | fenceReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | abortLocalQueue _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | dispatchToHost _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | dispatchTimeout _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | confirmAttempt _ _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | confirmReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | resolveUncertain _ _ _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | lateRefute _ _ =>
    subst hStep
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | invokeBrake =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | invokeBrakeReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | revokeVote _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | sunsetRelease =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | humanReauthorize _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | migrate =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩
  | migrateReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | amendObligation _ _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩⟩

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
      isActiveBrake s.brake.status = false → s.clock + 2 < s.execNorm.validUntil →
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
      clock := s.clock + 1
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
      clock := s₁.clock + 1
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
      change (s.clock + 1 + 1).blt s.execNorm.validUntil = true
      exact bleTrueOfLe hValid
    · exact memAppendLeft hAnc
    · dsimp [s₂, s₁]
      rw [hTaintEmpty]
      exact memAppendRight _ (List.Mem.head _)

/-- **4. `unconditionalSunsetSafety`:**
Whenever `brake.status = .active untilClock` and `untilClock ≤ s.clock`, `.sunsetRelease` is
unconditionally enabled REGARDLESS of `reinvokeBudget` (including `reinvokeBudget > 0`), releases
`.active` to `.released`, and strictly preserves `execNorm.suspendedByBrake` (`= true` stays `true`). -/
theorem unconditionalSunsetSafety (s : GovRuntimeState) (untilClock : Nat)
    (hAct : s.brake.status = .active untilClock) (hDue : untilClock ≤ s.clock) :
    ∃ s', govProcess.step s .sunsetRelease s' ∧
      s'.brake.status = .released ∧
      s'.execNorm.suspendedByBrake = s.execNorm.suspendedByBrake ∧
      s'.clock = s.clock + 1 := by
  let s' := { s with
    brake := { s.brake with status := .released }
    clock := s.clock + 1
    seq := s.seq + 1 }
  exact ⟨s', ⟨untilClock, hAct, hDue, rfl⟩, rfl, rfl, rfl⟩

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
      clock := s₀.clock + 1
      seq := s₀.seq + 1
    }
    let sRef : GovRuntimeState := {
      s₁ with
      worldFront := { s₁.worldFront with taintSet := s₁.worldFront.taintSet ++ [(7, 42)] }
      auditDebts := s₁.auditDebts ++ [(7, 42)]
      clock := s₁.clock + 1
      seq := s₁.seq + 1
    }
    let sAbr : GovRuntimeState := {
      sRef with
      worldFront := { sRef.worldFront with availability := .free }
      pending := dropAttempt 1 sRef.pending
      clock := sRef.clock + 1
      seq := sRef.seq + 1
    }
    let s₂ : GovRuntimeState := {
      s₁ with
      pending := setAttemptStage 1 .dispatchedToHost s₁.pending
      clock := s₁.clock + 1
      seq := s₁.seq + 1
    }
    let sTO : GovRuntimeState := {
      s₂ with
      worldFront := { s₂.worldFront with availability := .uncertain 1 }
      pending := setAttemptStage 1 .indeterminate s₂.pending
      clock := s₂.clock + 1
      seq := s₂.seq + 1
    }
    let sRes : GovRuntimeState := {
      sTO with
      worldFront := { sTO.worldFront with availability := .free }
      pending := dropAttempt 1 sTO.pending
      clock := sTO.clock + 1
      seq := sTO.seq + 1
    }
    let sTORef : GovRuntimeState := {
      sTO with
      worldFront := { sTO.worldFront with taintSet := sTO.worldFront.taintSet ++ [(7, 42)] }
      auditDebts := sTO.auditDebts ++ [(7, 42)]
      clock := sTO.clock + 1
      seq := sTO.seq + 1
    }
    let sResTaint : GovRuntimeState := {
      sTORef with
      worldFront := { sTORef.worldFront with
        availability := .free
        activeDeps := [7]
        lineageAncestry := sTORef.worldFront.lineageAncestry ++ [7] }
      pending := dropAttempt 1 sTORef.pending
      clock := sTORef.clock + 1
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
