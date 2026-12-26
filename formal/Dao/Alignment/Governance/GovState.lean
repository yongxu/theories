import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore

set_option genInjectivity false

/-!
# Governance state model and transition relation

**Main theorem.** `listSubsetTrans`: List inclusion for finite governance registries is transitive (with the main content being the state and action definitions).

**Proved inside this model:**
Defines the V1–V4 operational governance state carriers (`Availability`, `AttemptStage`,
`BrakeStatus`, `WorldNode`, `DepEntry`, `ReceiptToken`, `PendingAttempt`, `ExecNormState`,
`BrakeState`, `ObligationItem`, `GovRuntimeState`), pure Boolean predicates, `GovAction`, and
`govProcess`.

**External assumptions & scope:**
Abstract discrete state machine with finite list registries; cryptographic signature checking and
physical clock enforcement remain outside this model.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovState

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Theory.CompatCore

/-! ## 1. State Model & Pure Boolean Predicates (Zero `.injEq` / extensionality) -/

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

structure DepEntry where
  depId : Nat
  upstreamDeps : List Nat
  attested : Bool

structure ReceiptToken where
  tokenAttemptId : Nat
  tokenEpoch : Nat
  tokenDeps : List Nat
  tokenFenceSeq : Nat
  attestedOk : Bool

structure PendingAttempt where
  attemptId : Nat
  stageEpoch : Nat
  stage : AttemptStage
  deps : List Nat
  fenceSeq : Nat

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
  depRegistry : List DepEntry
  usedAttemptIds : List Nat
  consumedReceipts : List ReceiptToken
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

def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

def receiptTokenEq (a b : ReceiptToken) : Bool :=
  Nat.beq a.tokenAttemptId b.tokenAttemptId &&
  Nat.beq a.tokenEpoch b.tokenEpoch &&
  natListEq a.tokenDeps b.tokenDeps &&
  Nat.beq a.tokenFenceSeq b.tokenFenceSeq &&
  boolEq a.attestedOk b.attestedOk

def hasConsumedReceipt (tok : ReceiptToken) : List ReceiptToken → Bool
  | [] => false
  | r :: rs => if receiptTokenEq tok r then true else hasConsumedReceipt tok rs

def pairHasFirst (u : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (x, _) :: rest => if Nat.beq u x then true else pairHasFirst u rest

def isTaintedDep (w : WorldNode) (u : Nat) : Bool :=
  pairHasFirst u w.taintSet || pairHasFirst u w.clearedTaints

def allUntaintedDeps (w : WorldNode) : List Nat → Bool
  | [] => true
  | u :: us => !(isTaintedDep w u) && allUntaintedDeps w us

def allBool (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | u :: us => p u && allBool p us

def hasDepId (u : Nat) : List DepEntry → Bool
  | [] => false
  | e :: rest => if Nat.beq e.depId u then true else hasDepId u rest

def depValid (w : WorldNode) : List DepEntry → Nat → Bool
  | [], _ => false
  | e :: rest, u =>
    if Nat.beq e.depId u then
      e.attested && !(isTaintedDep w u) && allBool (depValid w rest) e.upstreamDeps
    else
      depValid w rest u

def allValidDeps (reg : List DepEntry) (w : WorldNode) (xs : List Nat) : Bool :=
  allBool (depValid w reg) xs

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

def hasMatchingConfirm (attemptId stageEpoch fenceSeq : Nat) (deps : List Nat) :
    List PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isDispatchedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch && Nat.beq p.fenceSeq fenceSeq && natListEq p.deps deps
    then true
    else hasMatchingConfirm attemptId stageEpoch fenceSeq deps ps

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

def isCleanState (s : GovRuntimeState) : Bool :=
  isCleanWorld s.worldFront && allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps

def dispatchAuthorized (s : GovRuntimeState) (attemptId : Nat) (deps : List Nat) : Bool :=
  isLockedBy attemptId s.worldFront.availability &&
  s.worldFront.taintSet.isEmpty &&
  allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps &&
  allValidDeps s.depRegistry s.worldFront deps &&
  !(s.execNorm.suspendedByBrake) &&
  !(isActiveBrake s.brake.status) &&
  Nat.blt s.clock s.execNorm.validUntil

def registerEligible (s : GovRuntimeState) (depId : Nat) (upstreamDeps : List Nat)
    (registerAuth : Bool) : Bool :=
  registerAuth &&
  !(hasDepId depId s.depRegistry) &&
  !(isTaintedDep s.worldFront depId) &&
  allValidDeps s.depRegistry s.worldFront upstreamDeps

def confirmEligible (s : GovRuntimeState) (attemptId : Nat) (deps : List Nat)
    (receipt : ReceiptToken) : Bool :=
  receipt.attestedOk &&
  Nat.beq receipt.tokenAttemptId attemptId &&
  Nat.beq receipt.tokenEpoch s.stageEpoch &&
  natListEq receipt.tokenDeps deps &&
  !(hasConsumedReceipt receipt s.consumedReceipts) &&
  isLockedBy attemptId s.worldFront.availability &&
  allValidDeps s.depRegistry s.worldFront deps &&
  hasMatchingConfirm attemptId s.stageEpoch receipt.tokenFenceSeq deps s.pending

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
  allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps &&
  !(s.execNorm.suspendedByBrake) &&
  !(isActiveBrake s.brake.status) &&
  Nat.blt s.clock s.execNorm.validUntil

def naiveLineageFenceEnabled (s : GovRuntimeState) (uBad : Nat) : Bool :=
  !(containsNat uBad s.worldFront.lineageAncestry) && isFree s.worldFront.availability

/-! ## 2. Transition Relation `GovAction` / `govProcess` -/

inductive GovAction where
  | registerDep (depId : Nat) (upstreamDeps : List Nat) (registerAuth : Bool)
  | registerDepReject (depId : Nat) (upstreamDeps : List Nat) (registerAuth : Bool)
  | fenceCommit (attemptId : Nat) (deps : List Nat)
  | fenceReject
  | abortLocalQueue (attemptId : Nat)
  | dispatchToHost (attemptId : Nat)
  | dispatchTimeout (attemptId : Nat)
  | confirmAttempt (attemptId : Nat) (deps : List Nat) (receipt : ReceiptToken)
  | confirmReject (attemptId : Nat) (deps : List Nat) (receipt : ReceiptToken)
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
  | .registerDep _ _ _ => false
  | .registerDepReject _ _ _ => false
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
  | .registerDep _ _ _ => false
  | .registerDepReject _ _ _ => true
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
  | .registerDep _ _ _ => true
  | .registerDepReject _ _ _ => true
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
  | .registerDep depId upstreamDeps registerAuth =>
    registerEligible s depId upstreamDeps registerAuth = true ∧
    s' = { s with
      depRegistry := { depId := depId, upstreamDeps := upstreamDeps, attested := true } :: s.depRegistry
      seq := s.seq + 1 }
  | .registerDepReject depId upstreamDeps registerAuth =>
    registerEligible s depId upstreamDeps registerAuth = false ∧ s' = s
  | .fenceCommit attemptId deps =>
    v5FenceEnabled s = true ∧
    allValidDeps s.depRegistry s.worldFront deps = true ∧
    hasAttemptId attemptId s.pending = false ∧
    containsNat attemptId s.usedAttemptIds = false ∧
    s' = { s with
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
  | .confirmAttempt attemptId deps receipt =>
    confirmEligible s attemptId deps receipt = true ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .free
        activeDeps := deps
        lineageAncestry := s.worldFront.lineageAncestry ++ deps }
      pending := dropAttempt attemptId s.pending
      consumedReceipts := s.consumedReceipts ++ [receipt]
      seq := s.seq + 1 }
  | .confirmReject attemptId deps receipt =>
    confirmEligible s attemptId deps receipt = false ∧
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
    depValid s.worldFront s.depRegistry newUseId = true ∧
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
    isCleanState s = true ∧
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


end Dao.Alignment.Governance.GovState
