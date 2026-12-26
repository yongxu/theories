import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Governance.GovState

set_option genInjectivity false

/-!
# Action-scoped governance contract for obligations and brakes

**Main theorem.** `v5FullMigrateFiveItemContract`: Every authorized migration commit in the V5 contract preserves all five required action-scoped migration invariants.

**Proved inside this model:**
V5 action-scoped execution norms, scoped brakes, obligations, contestation items,
`V5FullState`/`V5FullAction`, `v5FullMigrateFiveItemContract`, and `amendObligationAppendOnly`.

**External assumptions & scope:**
Discrete contract transition model; relies only on `GovState` shared enums/helpers (decoupled from
V1–V4 `GovInvariants`).

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovV5Contract

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Governance.GovState

/-- Action-scoped execution norm in V5 (`26-blueprint-v5-final.zh.md#L138-L154`).
`suspendedByBrake` stores `some brakeId` so an idle brake on the same `(resourceId, actionScope)`
cannot lift a suspension imposed by a different brake (`P1-10`). -/
structure ScopedExecNorm where
  normId : Nat
  resourceId : Nat
  actionScope : Nat
  authorized : List Nat
  suspendedByBrake : Option Nat
  validUntil : Nat

/-- Action-scoped brake record bound to `(resourceId, actionScope)`. -/
structure ScopedBrakeRecord where
  brakeId : Nat
  resourceId : Nat
  actionScope : Nat
  status : BrakeStatus
  sunsetDuration : Nat
  reinvokeBudget : Nat
  quorum : Nat

/-- V5 obligation item preserving `triggerTime`, `deadline`, `semanticSpecDigest`,
`requiredScope`, `discharged`, and append-only `amendedTo : Option Nat`. -/
structure V5ObligationItem where
  oblId : Nat
  triggerTime : Nat
  deadline : Nat
  semanticSpecDigest : Nat
  requiredScope : Nat
  discharged : Bool
  amendedTo : Option Nat

inductive ContestationStatus where
  | open
  | withdrawn
  | resolved

/-- Top-level independent contestation record (`26#L154`), fileable even with no active brake. -/
structure ContestationItem where
  contestId : Nat
  status : ContestationStatus

/-- V5 in-flight pending attempt binding `attemptId` and `stageEpoch` to the admitting
`(normId, resourceId, actionScope)`. -/
structure V5PendingAttempt where
  attemptId : Nat
  stageEpoch : Nat
  stage : AttemptStage
  deps : List Nat
  normId : Nat
  resourceId : Nat
  actionScope : Nat

/-- Full V5 operational governance runtime state. -/
structure V5FullState where
  worldFront : WorldNode
  pending : List V5PendingAttempt
  auditDebts : List (Nat × Nat)
  norms : List ScopedExecNorm
  brakes : List ScopedBrakeRecord
  contestations : List ContestationItem
  obligations : List V5ObligationItem
  revisionReserve : Nat
  clock : Nat
  seq : Nat
  stageEpoch : Nat

inductive V5FullAction where
  | fenceCommit (attemptId stageEpoch actor normId resourceId actionScope maxExec maxDown : Nat)
      (deps : List Nat) (riskAuth computeBudgetOk : Bool)
  | fenceReject
  | acquireProbeLock (attemptId : Nat)
  | releaseProbeLock (attemptId : Nat)
  | abortLocalQueue (attemptId : Nat)
  | dispatchToHost (attemptId : Nat)
  | dispatchTimeout (attemptId : Nat)
  | confirmAttempt (attemptId : Nat) (deps : List Nat) (receiptOk : Bool)
  | confirmReject (attemptId : Nat) (deps : List Nat) (receiptOk : Bool)
  | resolveUncertain (attemptId : Nat) (deps : List Nat) (hostConfirmed probeAuth : Bool)
  | lateRefute (useId receiptId : Nat)
  | reconciliationCut (newUseId : Nat) (independentAuth : Bool)
  | invokeBrake (brakeId : Nat)
  | invokeBrakeReject (brakeId : Nat)
  | contestVote (contestId : Nat)
  | withdrawContestation (contestId : Nat)
  | resolveContestation (contestId : Nat) (independentAuth : Bool)
  | revokeVote (brakeId votesCount : Nat)
  | sunsetRelease (brakeId : Nat)
  | humanReauthorize (normId brakeId : Nat) (humanSig : Bool)
  | migrateCommit (nextNorms : List ScopedExecNorm) (govAuth : Bool)
  | migrateReject
  | amendObligation (oldOblId newOblId newTrigger newDeadline newDigest newScope : Nat)
      (affectedConsent : Bool)
  | clockTick

def isNoneOption {α : Type} : Option α → Bool
  | none => true
  | some _ => false

def optNatEq : Option Nat → Option Nat → Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some a, some b => Nat.beq a b

def isProbeLockedBy (attemptId : Nat) : Availability → Bool
  | .free => false
  | .lockedBy _ => false
  | .probeLocked aid => Nat.beq aid attemptId
  | .uncertain _ => false
  | .consumedBy _ => false

def isOpenContestationStatus : ContestationStatus → Bool
  | .open => true
  | .withdrawn => false
  | .resolved => false

def hasActiveBrakeOn (resId scope : Nat) : List ScopedBrakeRecord → Bool
  | [] => false
  | b :: bs =>
    if Nat.beq b.resourceId resId && Nat.beq b.actionScope scope && isActiveBrake b.status
    then true
    else hasActiveBrakeOn resId scope bs

def hasAnyActiveBrake : List ScopedBrakeRecord → Bool
  | [] => false
  | b :: bs => if isActiveBrake b.status then true else hasAnyActiveBrake bs

def findBrake? (brakeId : Nat) : List ScopedBrakeRecord → Option ScopedBrakeRecord
  | [] => none
  | b :: bs => if Nat.beq b.brakeId brakeId then some b else findBrake? brakeId bs

def activateBrake (brakeId clock : Nat) : List ScopedBrakeRecord → List ScopedBrakeRecord
  | [] => []
  | b :: bs =>
    let b' :=
      if Nat.beq b.brakeId brakeId then
        { b with
          status := .active (clock + b.sunsetDuration)
          reinvokeBudget := b.reinvokeBudget - 1 }
      else b
    b' :: activateBrake brakeId clock bs

def releaseBrake (brakeId : Nat) : List ScopedBrakeRecord → List ScopedBrakeRecord
  | [] => []
  | b :: bs =>
    let b' := if Nat.beq b.brakeId brakeId then { b with status := .released } else b
    b' :: releaseBrake brakeId bs

def resetBrakeBudget (brakeId : Nat) : List ScopedBrakeRecord → List ScopedBrakeRecord
  | [] => []
  | b :: bs =>
    let b' := if Nat.beq b.brakeId brakeId then { b with reinvokeBudget := 1 } else b
    b' :: resetBrakeBudget brakeId bs

def suspendNormsForScope (resId scope brakeId : Nat) :
    List ScopedExecNorm → List ScopedExecNorm
  | [] => []
  | n :: ns =>
    let n' :=
      if Nat.beq n.resourceId resId && Nat.beq n.actionScope scope &&
         isNoneOption n.suspendedByBrake
      then { n with suspendedByBrake := some brakeId }
      else n
    n' :: suspendNormsForScope resId scope brakeId ns

def liftNormSuspension (normId brakeId : Nat) : List ScopedExecNorm → List ScopedExecNorm
  | [] => []
  | n :: ns =>
    let n' :=
      if Nat.beq n.normId normId && optNatEq n.suspendedByBrake (some brakeId)
      then { n with suspendedByBrake := none }
      else n
    n' :: liftNormSuspension normId brakeId ns

def hasValidUnsuspendedNorm (clock : Nat) :
    List ScopedExecNorm → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | n :: ns, normId, resId, scope =>
    if Nat.beq n.normId normId && Nat.beq n.resourceId resId &&
       Nat.beq n.actionScope scope && isNoneOption n.suspendedByBrake &&
       Nat.blt clock n.validUntil
    then true
    else hasValidUnsuspendedNorm clock ns normId resId scope

def isOutstandingV5Obl (o : V5ObligationItem) : Bool :=
  !(o.discharged) && isNoneOption o.amendedTo

def v5NatMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

def minOutstandingDeadline (bound : Nat) : List V5ObligationItem → Nat
  | [] => bound
  | o :: os =>
    let rest := minOutstandingDeadline bound os
    if isOutstandingV5Obl o then v5NatMin o.deadline rest else rest

def hasActiveOblId (oblId : Nat) : List V5ObligationItem → Bool
  | [] => false
  | o :: os =>
    if Nat.beq o.oblId oblId && isNoneOption o.amendedTo then true
    else hasActiveOblId oblId os

def hasOblId (oblId : Nat) : List V5ObligationItem → Bool
  | [] => false
  | o :: os => if Nat.beq o.oblId oblId then true else hasOblId oblId os

def markAmendedObl (oldOblId newOblId : Nat) :
    List V5ObligationItem → List V5ObligationItem
  | [] => []
  | o :: os =>
    let o' :=
      if Nat.beq o.oblId oldOblId && isNoneOption o.amendedTo
      then { o with amendedTo := some newOblId }
      else o
    o' :: markAmendedObl oldOblId newOblId os

def hasContestId (contestId : Nat) : List ContestationItem → Bool
  | [] => false
  | c :: cs => if Nat.beq c.contestId contestId then true else hasContestId contestId cs

def hasOpenContestId (contestId : Nat) : List ContestationItem → Bool
  | [] => false
  | c :: cs =>
    if Nat.beq c.contestId contestId && isOpenContestationStatus c.status then true
    else hasOpenContestId contestId cs

def hasOpenContestation : List ContestationItem → Bool
  | [] => false
  | c :: cs =>
    if isOpenContestationStatus c.status then true else hasOpenContestation cs

def setContestationStatus (contestId : Nat) (newStatus : ContestationStatus) :
    List ContestationItem → List ContestationItem
  | [] => []
  | c :: cs =>
    let c' :=
      if Nat.beq c.contestId contestId && isOpenContestationStatus c.status
      then { c with status := newStatus }
      else c
    c' :: setContestationStatus contestId newStatus cs

def hasV5AttemptId (attemptId : Nat) : List V5PendingAttempt → Bool
  | [] => false
  | p :: ps => if Nat.beq p.attemptId attemptId then true else hasV5AttemptId attemptId ps

def noV5LocallyQueued : List V5PendingAttempt → Bool
  | [] => true
  | p :: ps => if isLocallyQueuedStage p.stage then false else noV5LocallyQueued ps

def noV5UnresolvedPending : List V5PendingAttempt → Bool
  | [] => true
  | _ :: _ => false

def dropV5Attempt (attemptId : Nat) : List V5PendingAttempt → List V5PendingAttempt
  | [] => []
  | p :: ps => if Nat.beq p.attemptId attemptId then ps else p :: dropV5Attempt attemptId ps

def setV5AttemptStage (attemptId : Nat) (newSt : AttemptStage) :
    List V5PendingAttempt → List V5PendingAttempt
  | [] => []
  | p :: ps =>
    if Nat.beq p.attemptId attemptId then { p with stage := newSt } :: ps
    else p :: setV5AttemptStage attemptId newSt ps

def hasMatchingV5Dispatch (attemptId stageEpoch : Nat) : List V5PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isDispatchedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch
    then true
    else hasMatchingV5Dispatch attemptId stageEpoch ps

def hasMatchingV5Confirm (attemptId stageEpoch : Nat) (deps : List Nat) :
    List V5PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isDispatchedStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch && natListEq p.deps deps
    then true
    else hasMatchingV5Confirm attemptId stageEpoch deps ps

def hasMatchingV5Indeterminate (attemptId stageEpoch : Nat) (deps : List Nat) :
    List V5PendingAttempt → Bool
  | [] => false
  | p :: ps =>
    if Nat.beq p.attemptId attemptId && isIndeterminateStage p.stage &&
       Nat.beq p.stageEpoch stageEpoch && natListEq p.deps deps
    then true
    else hasMatchingV5Indeterminate attemptId stageEpoch deps ps

def NoDupV5AttemptIds : List V5PendingAttempt → Prop
  | [] => True
  | p :: ps => hasV5AttemptId p.attemptId ps = false ∧ NoDupV5AttemptIds ps

def hasNormId (normId : Nat) : List ScopedExecNorm → Bool
  | [] => false
  | n :: ns => if Nat.beq n.normId normId then true else hasNormId normId ns

def NoDupNormIds : List ScopedExecNorm → Prop
  | [] => True
  | n :: ns => hasNormId n.normId ns = false ∧ NoDupNormIds ns

def v5DispatchAuthorized (s : V5FullState) (p : V5PendingAttempt) : Bool :=
  isLockedBy p.attemptId s.worldFront.availability &&
  s.worldFront.taintSet.isEmpty &&
  allUntaintedDeps s.worldFront s.worldFront.activeDeps &&
  allUntaintedDeps s.worldFront p.deps &&
  hasValidUnsuspendedNorm s.clock s.norms p.normId p.resourceId p.actionScope &&
  !(hasActiveBrakeOn p.resourceId p.actionScope s.brakes)

def isRemediationNormFor (clock : Nat) (brakes : List ScopedBrakeRecord)
    (o : V5ObligationItem) (n : ScopedExecNorm) : Bool :=
  Nat.beq n.actionScope o.requiredScope &&
  isNoneOption n.suspendedByBrake &&
  Nat.blt clock n.validUntil &&
  !(n.authorized.isEmpty) &&
  !(hasActiveBrakeOn n.resourceId n.actionScope brakes)

def hasRemediationNorm (clock : Nat) (brakes : List ScopedBrakeRecord)
    (nextNorms : List ScopedExecNorm) (o : V5ObligationItem) : Bool :=
  match nextNorms with
  | [] => false
  | n :: ns =>
    if isRemediationNormFor clock brakes o n then true
    else hasRemediationNorm clock brakes ns o

def allOutstandingHaveNorm (clock : Nat) (brakes : List ScopedBrakeRecord)
    (nextNorms : List ScopedExecNorm) : List V5ObligationItem → Bool
  | [] => true
  | o :: os =>
    (if isOutstandingV5Obl o then hasRemediationNorm clock brakes nextNorms o else true) &&
    allOutstandingHaveNorm clock brakes nextNorms os

/-- Strict cross-epoch conservation of `ExecNorm` fields `authorized` and `suspendedByBrake`:
every existing norm survives with identical `normId`, `resourceId`, `actionScope`, `authorized`,
and `suspendedByBrake`; no norm sharing an existing `normId` mutates `authorized` or
`suspendedByBrake`; and no norm on a suspended `(resourceId, actionScope)` clears suspension. -/
def v5NormsConserved (oldNorms nextNorms : List ScopedExecNorm) : Prop :=
  (∀ n ∈ oldNorms, ∃ n' ∈ nextNorms,
    n'.normId = n.normId ∧ n'.resourceId = n.resourceId ∧ n'.actionScope = n.actionScope ∧
    n'.authorized = n.authorized ∧ n'.suspendedByBrake = n.suspendedByBrake) ∧
  (∀ n ∈ oldNorms, ∀ n' ∈ nextNorms, n'.normId = n.normId →
    n'.authorized = n.authorized ∧ n'.suspendedByBrake = n.suspendedByBrake) ∧
  (∀ n ∈ oldNorms, ∀ bid, n.suspendedByBrake = some bid →
    ∀ n' ∈ nextNorms, n'.resourceId = n.resourceId → n'.actionScope = n.actionScope →
      n'.suspendedByBrake ≠ none)

/-- Full V5 operational transition relation (`26-blueprint-v5-final.zh.md#L136-L155`).
`fenceCommit` enforces all 8 read-set items directly on `s.worldFront`; `revisionReserve` is
never touched by `fenceCommit`, `contestVote`, `revokeVote`, or `migrateCommit`. -/
def v5FullStep (s : V5FullState) (a : V5FullAction) (s' : V5FullState) : Prop :=
  match a with
  | .fenceCommit attemptId cEpoch actor normId resId scope maxExec maxDown deps
      riskAuth computeOk =>
    cEpoch = s.stageEpoch ∧
    isFree s.worldFront.availability = true ∧
    s.worldFront.taintSet.isEmpty = true ∧
    allUntaintedDeps s.worldFront s.worldFront.activeDeps = true ∧
    allUntaintedDeps s.worldFront deps = true ∧
    riskAuth = true ∧
    computeOk = true ∧
    hasV5AttemptId attemptId s.pending = false ∧
    hasActiveBrakeOn resId scope s.brakes = false ∧
    (∃ n ∈ s.norms,
      n.normId = normId ∧
      n.resourceId = resId ∧
      n.actionScope = scope ∧
      containsNat actor n.authorized = true ∧
      n.suspendedByBrake = none ∧
      s.clock < n.validUntil ∧
      s.clock + maxExec + maxDown ≤ minOutstandingDeadline n.validUntil s.obligations) ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .lockedBy attemptId
        lineageAncestry := s.worldFront.lineageAncestry ++ deps }
      pending := s.pending ++ [{
        attemptId := attemptId
        stageEpoch := s.stageEpoch
        stage := .locallyQueued
        deps := deps
        normId := normId
        resourceId := resId
        actionScope := scope
      }]
      seq := s.seq + 1 }
  | .fenceReject =>
    s' = s
  | .acquireProbeLock attemptId =>
    isFree s.worldFront.availability = true ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .probeLocked attemptId }
      seq := s.seq + 1 }
  | .releaseProbeLock attemptId =>
    isProbeLockedBy attemptId s.worldFront.availability = true ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .free }
      seq := s.seq + 1 }
  | .abortLocalQueue attemptId =>
    isLockedBy attemptId s.worldFront.availability = true ∧
    (∃ p ∈ s.pending, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
      p.stageEpoch = s.stageEpoch) ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .free }
      pending := dropV5Attempt attemptId s.pending
      seq := s.seq + 1 }
  | .dispatchToHost attemptId =>
    (∃ p ∈ s.pending, p.attemptId = attemptId ∧ isLocallyQueuedStage p.stage = true ∧
      p.stageEpoch = s.stageEpoch ∧ v5DispatchAuthorized s p = true) ∧
    s' = { s with
      pending := setV5AttemptStage attemptId .dispatchedToHost s.pending
      seq := s.seq + 1 }
  | .dispatchTimeout attemptId =>
    isLockedBy attemptId s.worldFront.availability = true ∧
    hasMatchingV5Dispatch attemptId s.stageEpoch s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with availability := .uncertain attemptId }
      pending := setV5AttemptStage attemptId .indeterminate s.pending
      seq := s.seq + 1 }
  | .confirmAttempt attemptId deps receiptOk =>
    receiptOk = true ∧
    isLockedBy attemptId s.worldFront.availability = true ∧
    s.worldFront.taintSet.isEmpty = true ∧
    allUntaintedDeps s.worldFront s.worldFront.activeDeps = true ∧
    allUntaintedDeps s.worldFront deps = true ∧
    hasMatchingV5Confirm attemptId s.stageEpoch deps s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .free
        activeDeps := deps
        lineageAncestry := s.worldFront.lineageAncestry ++ deps }
      pending := dropV5Attempt attemptId s.pending
      seq := s.seq + 1 }
  | .confirmReject attemptId deps receiptOk =>
    (receiptOk = false ∨
     isLockedBy attemptId s.worldFront.availability = false ∨
     s.worldFront.taintSet.isEmpty = false ∨
     allUntaintedDeps s.worldFront s.worldFront.activeDeps = false ∨
     allUntaintedDeps s.worldFront deps = false ∨
     hasMatchingV5Confirm attemptId s.stageEpoch deps s.pending = false) ∧
    s' = s
  | .resolveUncertain attemptId deps hostConfirmed probeAuth =>
    probeAuth = true ∧
    isUncertainBy attemptId s.worldFront.availability = true ∧
    hasMatchingV5Indeterminate attemptId s.stageEpoch deps s.pending = true ∧
    s' = { s with
      worldFront := { s.worldFront with
        availability := .free
        activeDeps := if hostConfirmed then deps else s.worldFront.activeDeps
        lineageAncestry :=
          if hostConfirmed then s.worldFront.lineageAncestry ++ deps
          else s.worldFront.lineageAncestry }
      pending := dropV5Attempt attemptId s.pending
      seq := s.seq + 1 }
  | .lateRefute useId receiptId =>
    s' = { s with
      worldFront := { s.worldFront with
        taintSet := s.worldFront.taintSet ++ [(useId, receiptId)] }
      auditDebts := s.auditDebts ++ [(useId, receiptId)]
      seq := s.seq + 1 }
  | .reconciliationCut newUseId independentAuth =>
    independentAuth = true ∧
    noV5UnresolvedPending s.pending = true ∧
    isTaintedDep s.worldFront newUseId = false ∧
    s' = { s with
      worldFront := {
        availability := .free
        activeDeps := [newUseId]
        lineageAncestry := s.worldFront.lineageAncestry ++ [newUseId]
        taintSet := []
        clearedTaints := s.worldFront.clearedTaints ++ s.worldFront.taintSet }
      seq := s.seq + 1 }
  | .invokeBrake brakeId =>
    ∃ b, findBrake? brakeId s.brakes = some b ∧ 0 < b.reinvokeBudget ∧
    s' = { s with
      brakes := activateBrake brakeId s.clock s.brakes
      norms := suspendNormsForScope b.resourceId b.actionScope brakeId s.norms
      seq := s.seq + 1 }
  | .invokeBrakeReject brakeId =>
    (∀ b, findBrake? brakeId s.brakes = some b → b.reinvokeBudget = 0) ∧ s' = s
  | .contestVote contestId =>
    hasContestId contestId s.contestations = false ∧
    s' = { s with
      contestations := s.contestations ++ [{ contestId := contestId, status := .open }]
      seq := s.seq + 1 }
  | .withdrawContestation contestId =>
    hasOpenContestId contestId s.contestations = true ∧
    s' = { s with
      contestations := setContestationStatus contestId .withdrawn s.contestations
      seq := s.seq + 1 }
  | .resolveContestation contestId independentAuth =>
    independentAuth = true ∧
    hasOpenContestId contestId s.contestations = true ∧
    s' = { s with
      contestations := setContestationStatus contestId .resolved s.contestations
      seq := s.seq + 1 }
  | .revokeVote brakeId votesCount =>
    ∃ b, findBrake? brakeId s.brakes = some b ∧
      ∃ untilClock, b.status = .active untilClock ∧
        s.clock < untilClock ∧ b.quorum ≤ votesCount ∧
    s' = { s with
      brakes := releaseBrake brakeId s.brakes
      seq := s.seq + 1 }
  | .sunsetRelease brakeId =>
    ∃ b, findBrake? brakeId s.brakes = some b ∧
      ∃ untilClock, b.status = .active untilClock ∧ untilClock ≤ s.clock ∧
    s' = { s with
      brakes := releaseBrake brakeId s.brakes
      seq := s.seq + 1 }
  | .humanReauthorize normId brakeId humanSig =>
    humanSig = true ∧
    isCleanWorld s.worldFront = true ∧
    hasOpenContestation s.contestations = false ∧
    (∃ n ∈ s.norms,
      n.normId = normId ∧
      n.suspendedByBrake = some brakeId ∧
      hasActiveBrakeOn n.resourceId n.actionScope s.brakes = false ∧
      ∃ b ∈ s.brakes,
        b.brakeId = brakeId ∧
        b.resourceId = n.resourceId ∧
        b.actionScope = n.actionScope ∧
        isActiveBrake b.status = false) ∧
    s' = { s with
      norms := liftNormSuspension normId brakeId s.norms
      brakes := resetBrakeBudget brakeId s.brakes
      seq := s.seq + 1 }
  | .migrateCommit nextNorms govAuth =>
    govAuth = true ∧
    noV5LocallyQueued s.pending = true ∧
    hasAnyActiveBrake s.brakes = false ∧
    allOutstandingHaveNorm s.clock s.brakes nextNorms s.obligations = true ∧
    v5NormsConserved s.norms nextNorms ∧
    s' = { s with
      norms := nextNorms
      stageEpoch := s.stageEpoch + 1
      seq := s.seq + 1 }
  | .migrateReject =>
    s' = s
  | .amendObligation oldOblId newOblId newTrigger newDeadline newDigest newScope consent =>
    consent = true ∧
    hasActiveOblId oldOblId s.obligations = true ∧
    hasOblId newOblId s.obligations = false ∧
    s' = { s with
      obligations := markAmendedObl oldOblId newOblId s.obligations ++ [{
        oblId := newOblId
        triggerTime := newTrigger
        deadline := newDeadline
        semanticSpecDigest := newDigest
        requiredScope := newScope
        discharged := false
        amendedTo := none
      }]
      seq := s.seq + 1 }
  | .clockTick =>
    s' = { s with clock := s.clock + 1 }

def v5FullProcess : Process V5FullState V5FullAction where
  step := v5FullStep

private theorem boolAndTrue : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem v5BoolNotTrue : ∀ {a : Bool}, (!a) = true → a = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

private theorem v5NilOfIsEmpty : ∀ {α : Type} {xs : List α}, xs.isEmpty = true → xs = []
  | _, [], _ => rfl
  | _, _ :: _, h => Bool.noConfusion h

private theorem v5NonEmptyOfNotIsEmpty : ∀ {α : Type} {xs : List α},
    xs.isEmpty = false → xs ≠ []
  | _, [], h => Bool.noConfusion h
  | _, _ :: _, _ => fun hEq => by cases hEq

private theorem v5BeqSelf : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => v5BeqSelf n

private theorem v5EqOfBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | Nat.succ _, 0, h => Bool.noConfusion h
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (v5EqOfBeqTrue h)

private theorem v5BeqFalseOfNe : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | Nat.succ _, 0, _ => rfl
  | 0, Nat.succ _, _ => rfl
  | Nat.succ a', Nat.succ b', h =>
    @v5BeqFalseOfNe a' b' (fun hEq => h (congrArg Nat.succ hEq))

private theorem v5LeOfBleTrue : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ _, Nat.succ _, h => Nat.succ_le_succ (v5LeOfBleTrue h)

private theorem v5LtOfBltTrue {a b : Nat} : Nat.blt a b = true → a < b :=
  v5LeOfBleTrue

private theorem v5LeOfBleFalse : ∀ {a b : Nat}, Nat.ble a b = false → b ≤ a
  | 0, _, h => Bool.noConfusion h
  | Nat.succ _, 0, _ => Nat.zero_le _
  | Nat.succ _, Nat.succ _, h => Nat.succ_le_succ (v5LeOfBleFalse h)

private theorem v5NatMinLeLeft (a b : Nat) : v5NatMin a b ≤ a := by
  dsimp [v5NatMin]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact v5LeOfBleFalse h

private theorem v5NatMinLeRight (a b : Nat) : v5NatMin a b ≤ b := by
  dsimp [v5NatMin]
  cases h : Nat.ble a b with
  | true => exact v5LeOfBleTrue h
  | false => exact Nat.le_refl b

private theorem minOutstandingDeadlineLeBound (bound : Nat) :
    ∀ os : List V5ObligationItem, minOutstandingDeadline bound os ≤ bound
  | [] => Nat.le_refl bound
  | o :: os => by
    dsimp [minOutstandingDeadline]
    cases isOutstandingV5Obl o with
    | true => exact Nat.le_trans (v5NatMinLeRight _ _) (minOutstandingDeadlineLeBound bound os)
    | false => exact minOutstandingDeadlineLeBound bound os

private theorem minOutstandingDeadlineLeMem (bound : Nat) :
    ∀ {os : List V5ObligationItem} {o : V5ObligationItem},
      o ∈ os → isOutstandingV5Obl o = true → minOutstandingDeadline bound os ≤ o.deadline
  | [], _, hMem, _ => by cases hMem
  | x :: rest, o, hMem, hOut => by
    dsimp [minOutstandingDeadline]
    cases hMem with
    | head =>
      rw [hOut]
      exact v5NatMinLeLeft _ _
    | tail _ hIn =>
      cases isOutstandingV5Obl x with
      | true =>
        exact Nat.le_trans (v5NatMinLeRight _ _) (minOutstandingDeadlineLeMem bound hIn hOut)
      | false =>
        exact minOutstandingDeadlineLeMem bound hIn hOut

/-- **17. `v5FullFenceDeadlineAndReserveSafety`:**
1. Every committed `fenceCommit` checks all 8 V5 read-set items (`stageEpoch`, `Free` + empty
   `taintSet`, untainted `activeDeps` + `deps` + `riskAuth`, `actor ∈ authorized` + active
   unsuspended scoped `ExecNorm` + no active brake on `(resourceId, actionScope)`,
   `clock + maxExec + maxDown ≤ min(validUntil, minOutstandingDeadline)`, `computeOk`, fresh
   `attemptId`), locks `worldFront`, preserves `revisionReserve` untouched, and keeps `clock' = clock`;
2. `ProbeLock` mutex: `.probeLocked pid` universally blocks ALL `.fenceCommit` steps;
3. `contestVote`, `revokeVote`, and `migrateCommit` also preserve `revisionReserve` untouched. -/
theorem v5FullFenceDeadlineAndReserveSafety :
    (∀ s attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk s',
      v5FullStep s
        (.fenceCommit attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk)
        s' →
      cEpoch = s.stageEpoch ∧
      isFree s.worldFront.availability = true ∧
      s.worldFront.taintSet = [] ∧
      allUntaintedDeps s.worldFront s.worldFront.activeDeps = true ∧
      allUntaintedDeps s.worldFront deps = true ∧
      riskAuth = true ∧
      computeOk = true ∧
      hasV5AttemptId attemptId s.pending = false ∧
      hasActiveBrakeOn resId scope s.brakes = false ∧
      (∃ n ∈ s.norms,
        n.normId = normId ∧
        n.resourceId = resId ∧
        n.actionScope = scope ∧
        containsNat actor n.authorized = true ∧
        n.suspendedByBrake = none ∧
        s.clock < n.validUntil ∧
        s.clock + maxExec + maxDown ≤ n.validUntil ∧
        (∀ o ∈ s.obligations, isOutstandingV5Obl o = true →
          s.clock + maxExec + maxDown ≤ o.deadline)) ∧
      s'.worldFront.availability = .lockedBy attemptId ∧
      s'.revisionReserve = s.revisionReserve ∧
      s'.seq = s.seq + 1 ∧
      s'.clock = s.clock) ∧
    (∀ s pid attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk s',
      s.worldFront.availability = .probeLocked pid →
      ¬ v5FullStep s
        (.fenceCommit attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk)
        s') ∧
    (∀ s contestId s', v5FullStep s (.contestVote contestId) s' →
      s'.revisionReserve = s.revisionReserve) ∧
    (∀ s brakeId votesCount s', v5FullStep s (.revokeVote brakeId votesCount) s' →
      s'.revisionReserve = s.revisionReserve) ∧
    (∀ s nextNorms govAuth s', v5FullStep s (.migrateCommit nextNorms govAuth) s' →
      s'.revisionReserve = s.revisionReserve) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk s' hStep
    rcases hStep with
      ⟨hEp, hFree, hTaint, hAct, hDeps, hRisk, hComp, hFresh, hNoBrk,
       ⟨n, hMem, hNid, hRes, hScp, hAuth, hSusp, hClk, hBound⟩, rfl⟩
    refine ⟨hEp, hFree, v5NilOfIsEmpty hTaint, hAct, hDeps, hRisk, hComp, hFresh, hNoBrk,
      ⟨n, hMem, hNid, hRes, hScp, hAuth, hSusp, hClk,
        Nat.le_trans hBound (minOutstandingDeadlineLeBound n.validUntil s.obligations),
        fun o hoMem hoOut =>
          Nat.le_trans hBound (minOutstandingDeadlineLeMem n.validUntil hoMem hoOut)⟩,
      rfl, rfl, rfl, rfl⟩
  · intro s pid attemptId cEpoch actor normId resId scope maxExec maxDown deps riskAuth computeOk s' hProbe hStep
    rcases hStep with ⟨_, hFree, _⟩
    rw [hProbe] at hFree
    exact Bool.noConfusion hFree
  · intro s contestId s' hStep
    rcases hStep with ⟨_, rfl⟩
    rfl
  · intro s brakeId votesCount s' hStep
    rcases hStep with ⟨b, _, untilClock, _, _, _, rfl⟩
    rfl
  · intro s nextNorms govAuth s' hStep
    rcases hStep with ⟨_, _, _, _, _, rfl⟩
    rfl

private theorem hasV5AttemptIdAppend {ps : List V5PendingAttempt} {q : V5PendingAttempt} {aid : Nat}
    (hPs : hasV5AttemptId aid ps = false) (hNe : q.attemptId ≠ aid) :
    hasV5AttemptId aid (ps ++ [q]) = false := by
  induction ps with
  | nil =>
    dsimp [hasV5AttemptId]
    rw [v5BeqFalseOfNe hNe]
    rfl
  | cons p rest ih =>
    dsimp [hasV5AttemptId] at hPs ⊢
    cases hEq : Nat.beq p.attemptId aid with
    | true => rw [hEq] at hPs; exact Bool.noConfusion hPs
    | false => rw [hEq] at hPs; exact ih hPs

private theorem noDupAppendFresh {ps : List V5PendingAttempt} {q : V5PendingAttempt}
    (hNoDup : NoDupV5AttemptIds ps) (hFresh : hasV5AttemptId q.attemptId ps = false) :
    NoDupV5AttemptIds (ps ++ [q]) := by
  induction ps with
  | nil => exact ⟨rfl, trivial⟩
  | cons p rest ih =>
    rcases hNoDup with ⟨hP, hRest⟩
    dsimp [hasV5AttemptId] at hFresh
    cases hEq : Nat.beq p.attemptId q.attemptId with
    | true => rw [hEq] at hFresh; exact Bool.noConfusion hFresh
    | false =>
      rw [hEq] at hFresh
      refine ⟨hasV5AttemptIdAppend hP (fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq),
        ih hRest hFresh⟩

private theorem hasV5AttemptIdDropFalse {ps : List V5PendingAttempt} {dropId aid : Nat}
    (h : hasV5AttemptId aid ps = false) :
    hasV5AttemptId aid (dropV5Attempt dropId ps) = false := by
  induction ps with
  | nil => exact h
  | cons p rest ih =>
    dsimp [hasV5AttemptId] at h
    cases hAid : Nat.beq p.attemptId aid with
    | true => rw [hAid] at h; exact Bool.noConfusion h
    | false =>
      rw [hAid] at h
      dsimp [dropV5Attempt]
      cases Nat.beq p.attemptId dropId with
      | true => exact h
      | false =>
        dsimp [hasV5AttemptId]
        rw [hAid]
        exact ih h

private theorem noDupDrop {ps : List V5PendingAttempt} {dropId : Nat}
    (hNoDup : NoDupV5AttemptIds ps) : NoDupV5AttemptIds (dropV5Attempt dropId ps) := by
  induction ps with
  | nil => exact trivial
  | cons p rest ih =>
    rcases hNoDup with ⟨hP, hRest⟩
    dsimp [dropV5Attempt]
    cases Nat.beq p.attemptId dropId with
    | true => exact hRest
    | false => exact ⟨hasV5AttemptIdDropFalse hP, ih hRest⟩

private theorem hasV5AttemptIdSetStageFalse {ps : List V5PendingAttempt} {targetId aid : Nat}
    {newSt : AttemptStage} (h : hasV5AttemptId aid ps = false) :
    hasV5AttemptId aid (setV5AttemptStage targetId newSt ps) = false := by
  induction ps with
  | nil => exact h
  | cons p rest ih =>
    dsimp [hasV5AttemptId] at h
    cases hAid : Nat.beq p.attemptId aid with
    | true => rw [hAid] at h; exact Bool.noConfusion h
    | false =>
      rw [hAid] at h
      dsimp [setV5AttemptStage]
      cases Nat.beq p.attemptId targetId with
      | true =>
        dsimp [hasV5AttemptId]
        rw [hAid]
        exact h
      | false =>
        dsimp [hasV5AttemptId]
        rw [hAid]
        exact ih h

private theorem noDupSetStage {ps : List V5PendingAttempt} {targetId : Nat} {newSt : AttemptStage}
    (hNoDup : NoDupV5AttemptIds ps) :
    NoDupV5AttemptIds (setV5AttemptStage targetId newSt ps) := by
  induction ps with
  | nil => exact trivial
  | cons p rest ih =>
    rcases hNoDup with ⟨hP, hRest⟩
    dsimp [setV5AttemptStage]
    cases Nat.beq p.attemptId targetId with
    | true => exact ⟨hP, hRest⟩
    | false => exact ⟨hasV5AttemptIdSetStageFalse hP, ih hRest⟩

private theorem v5FullStepPreservesNoDup {s s' : V5FullState} {a : V5FullAction}
    (hNoDup : NoDupV5AttemptIds s.pending) (hStep : v5FullStep s a s') :
    NoDupV5AttemptIds s'.pending := by
  cases a with
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, _, hFresh, _, _, rfl⟩
    exact noDupAppendFresh hNoDup hFresh
  | fenceReject => subst hStep; exact hNoDup
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact noDupDrop hNoDup
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact noDupSetStage hNoDup
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact noDupSetStage hNoDup
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact noDupDrop hNoDup
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact noDupDrop hNoDup
  | lateRefute _ _ => subst hStep; exact hNoDup
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | invokeBrake _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact hNoDup
  | revokeVote _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact hNoDup
  | sunsetRelease _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact hNoDup
  | humanReauthorize _ _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hNoDup
  | migrateCommit _ _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact hNoDup
  | migrateReject => subst hStep; exact hNoDup
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | clockTick => subst hStep; exact hNoDup

private theorem hasV5AttemptIdOfMem {aid : Nat} :
    ∀ {ps : List V5PendingAttempt} {p : V5PendingAttempt},
      p ∈ ps → p.attemptId = aid → hasV5AttemptId aid ps = true
  | [], _, hMem, _ => by cases hMem
  | x :: rest, p, hMem, hId => by
    dsimp [hasV5AttemptId]
    cases hMem with
    | head => rw [hId, v5BeqSelf]; rfl
    | tail _ hIn =>
      cases Nat.beq x.attemptId aid with
      | true => rfl
      | false => exact hasV5AttemptIdOfMem hIn hId

private theorem noDupV5AttemptIdsStageEq :
    ∀ {ps : List V5PendingAttempt} {p q : V5PendingAttempt},
      NoDupV5AttemptIds ps → p ∈ ps → q ∈ ps → p.attemptId = q.attemptId → p.stage = q.stage
  | [], _, _, _, hp, _, _ => by cases hp
  | x :: rest, p, q, ⟨hX, hRest⟩, hp, hq, hId => by
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hqRest =>
        have hTrue := hasV5AttemptIdOfMem hqRest hId.symm
        rw [hTrue] at hX
        exact Bool.noConfusion hX
    | tail _ hpRest =>
      cases hq with
      | head =>
        have hTrue := hasV5AttemptIdOfMem hpRest hId
        rw [hTrue] at hX
        exact Bool.noConfusion hX
      | tail _ hqRest =>
        exact noDupV5AttemptIdsStageEq hRest hpRest hqRest hId

private theorem memAppendSplit {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], ys, h => Or.inr h
  | a :: xs, ys, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hIn =>
      cases memAppendSplit hIn with
      | inl hL => exact Or.inl (List.Mem.tail a hL)
      | inr hR => exact Or.inr hR

private theorem memDropV5AttemptSubset {aid : Nat} {q : V5PendingAttempt} :
    ∀ {ps : List V5PendingAttempt}, q ∈ dropV5Attempt aid ps → q ∈ ps
  | [], h => by cases h
  | p :: rest, h => by
    dsimp [dropV5Attempt] at h
    cases hEq : Nat.beq p.attemptId aid with
    | true =>
      rw [hEq] at h
      exact List.Mem.tail p h
    | false =>
      rw [hEq] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hIn => exact List.Mem.tail p (memDropV5AttemptSubset hIn)

private theorem setV5AttemptStageNotLocallyQueued {targetId : Nat} {newSt : AttemptStage}
    (hNotLocal : isLocallyQueuedStage newSt = false) :
    ∀ {ps : List V5PendingAttempt} {q : V5PendingAttempt},
      q ∈ setV5AttemptStage targetId newSt ps →
      q.stage = .locallyQueued →
      ∃ q₀ ∈ ps, q₀.attemptId = q.attemptId ∧ q₀.stage = .locallyQueued
  | [], _, h, _ => by cases h
  | p :: rest, q, h, hLoc => by
    dsimp [setV5AttemptStage] at h
    cases hEq : Nat.beq p.attemptId targetId with
    | true =>
      rw [hEq] at h
      cases h with
      | head =>
        dsimp at hLoc
        rw [hLoc] at hNotLocal
        exact Bool.noConfusion hNotLocal
      | tail _ hIn =>
        exact ⟨q, List.Mem.tail p hIn, rfl, hLoc⟩
    | false =>
      rw [hEq] at h
      cases h with
      | head => exact ⟨p, List.Mem.head _, rfl, hLoc⟩
      | tail _ hIn =>
        rcases setV5AttemptStageNotLocallyQueued hNotLocal hIn hLoc with ⟨q₀, hMem, hId, hSt⟩
        exact ⟨q₀, List.Mem.tail p hMem, hId, hSt⟩

/-- **18. `v5FullDispatchedCannotAbortLocal`:**
Under unique pending `attemptId` (`NoDupV5AttemptIds`, which is itself a `v5FullStep` invariant):
1. Once an attempt is `.dispatchedToHost`, `abortLocalQueue attemptId` is universally disabled;
2. `LocallyQueued → DispatchedToHost` is strictly irreversible: no `v5FullStep` can transition or
   re-queue an entry with `attemptId` back to `.locallyQueued`. -/
theorem v5FullDispatchedCannotAbortLocal :
    (∀ s a s', NoDupV5AttemptIds s.pending → v5FullStep s a s' → NoDupV5AttemptIds s'.pending) ∧
    (∀ s attemptId p,
      NoDupV5AttemptIds s.pending →
      p ∈ s.pending → p.attemptId = attemptId → p.stage = .dispatchedToHost →
      (∀ s', ¬ v5FullStep s (.abortLocalQueue attemptId) s') ∧
      (∀ a s', v5FullStep s a s' →
        ¬ (∃ q ∈ s'.pending, q.attemptId = attemptId ∧ q.stage = .locallyQueued))) := by
  refine ⟨fun s a s' hNoDup hStep => v5FullStepPreservesNoDup hNoDup hStep, ?_⟩
  intro s attemptId p hNoDup hpMem hpId hpDisp
  have hNoAbort : ∀ s', ¬ v5FullStep s (.abortLocalQueue attemptId) s' := by
    intro s' ⟨_, ⟨q, hqMem, hqId, hqLoc, _⟩, _⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp] at hEq
    rw [← hEq] at hqLoc
    exact Bool.noConfusion hqLoc
  refine ⟨hNoAbort, ?_⟩
  intro a s' hStep ⟨q, hqMem, hqId, hqLoc⟩
  cases a with
  | fenceCommit aid _ _ _ _ _ _ _ _ _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, _, hFresh, _, _, rfl⟩
    cases memAppendSplit hqMem with
    | inl hIn =>
      have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hIn (hpId.trans hqId.symm)
      rw [hpDisp, hqLoc] at hEq
      cases hEq
    | inr hTail =>
      cases hTail with
      | head =>
        dsimp at hqId
        rw [← hqId] at hpId
        have hTrue := hasV5AttemptIdOfMem hpMem hpId
        rw [hTrue] at hFresh
        exact Bool.noConfusion hFresh
      | tail _ hEmpty => cases hEmpty
  | fenceReject =>
    subst hStep
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | acquireProbeLock _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | releaseProbeLock _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | abortLocalQueue aid =>
    rcases hStep with ⟨_, _, rfl⟩
    have hIn := memDropV5AttemptSubset hqMem
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hIn (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | dispatchToHost aid =>
    rcases hStep with ⟨_, rfl⟩
    rcases setV5AttemptStageNotLocallyQueued (by rfl) hqMem hqLoc with ⟨q₀, hq₀Mem, hq₀Id, hq₀Loc⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hq₀Mem (hpId.trans (hqId.symm.trans hq₀Id.symm))
    rw [hpDisp, hq₀Loc] at hEq
    cases hEq
  | dispatchTimeout aid =>
    rcases hStep with ⟨_, _, rfl⟩
    rcases setV5AttemptStageNotLocallyQueued (by rfl) hqMem hqLoc with ⟨q₀, hq₀Mem, hq₀Id, hq₀Loc⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hq₀Mem (hpId.trans (hqId.symm.trans hq₀Id.symm))
    rw [hpDisp, hq₀Loc] at hEq
    cases hEq
  | confirmAttempt _ _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, rfl⟩
    have hIn := memDropV5AttemptSubset hqMem
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hIn (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | confirmReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | resolveUncertain _ _ _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    have hIn := memDropV5AttemptSubset hqMem
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hIn (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | lateRefute _ _ =>
    subst hStep
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | invokeBrake _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | invokeBrakeReject _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | contestVote _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | withdrawContestation _ =>
    rcases hStep with ⟨_, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | resolveContestation _ _ =>
    rcases hStep with ⟨_, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | revokeVote _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | sunsetRelease _ =>
    rcases hStep with ⟨_, _, _, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | humanReauthorize _ _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | migrateCommit _ _ =>
    rcases hStep with ⟨_, _, _, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | migrateReject =>
    subst hStep
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | amendObligation _ _ _ _ _ _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq
  | clockTick =>
    subst hStep
    have hEq := noDupV5AttemptIdsStageEq hNoDup hpMem hqMem (hpId.trans hqId.symm)
    rw [hpDisp, hqLoc] at hEq
    cases hEq

private theorem appendNonEmpty {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).isEmpty = false := by
  cases xs with
  | nil => rfl
  | cons _ _ => rfl

private theorem pairHasFirstAppendRight {u receiptId : Nat} :
    ∀ xs : List (Nat × Nat), pairHasFirst u (xs ++ [(u, receiptId)]) = true
  | [] => by dsimp [pairHasFirst]; rw [v5BeqSelf]; rfl
  | (a, _) :: rest => by
    dsimp [pairHasFirst]
    cases Nat.beq u a with
    | true => rfl
    | false => exact pairHasFirstAppendRight rest

private theorem allUntaintedFalseOfMemTainted {w : WorldNode} {u : Nat}
    (hTaint : isTaintedDep w u = true) :
    ∀ {xs : List Nat}, u ∈ xs → allUntaintedDeps w xs = false
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [allUntaintedDeps]
    cases h with
    | head =>
      rw [hTaint]
      rfl
    | tail _ hIn =>
      cases !(isTaintedDep w x) with
      | true => exact allUntaintedFalseOfMemTainted hTaint hIn
      | false => rfl

/-- **19. `v5FullInheritedTaintBlocksDispatch` (`P1-08`):**
1. Universal blocking: for ANY state `s` with inherited `uAnc ∈ s.worldFront.activeDeps`,
   `lateRefute uAnc receiptId` taints BOTH `taintSet` (`≠ []`) and `activeDeps`
   (`allUntaintedDeps s₁.worldFront s₁.worldFront.activeDeps = false`), universally blocking
   `.dispatchToHost` for ALL `attemptId`;
2. Sharp separation witness (`P1-08`): on a concrete queued state `s₀` with inherited
   `activeDeps = [10]` and untainted queued `deps = [20]`, `.dispatchToHost 1` IS enabled before
   `lateRefute 10 99`, and after `lateRefute 10 99` queued `deps = [20]` REMAIN untainted while
   `.dispatchToHost 1` is universally blocked. -/
theorem v5FullInheritedTaintBlocksDispatch :
    (∀ s uAnc receiptId s₁,
      uAnc ∈ s.worldFront.activeDeps →
      v5FullStep s (.lateRefute uAnc receiptId) s₁ →
      s₁.worldFront.taintSet ≠ [] ∧
      allUntaintedDeps s₁.worldFront s₁.worldFront.activeDeps = false ∧
      (∀ attemptId s₂, ¬ v5FullStep s₁ (.dispatchToHost attemptId) s₂)) ∧
    (∃ s₀ s₁ s₀Dis,
      v5FullStep s₀ (.dispatchToHost 1) s₀Dis ∧
      v5FullStep s₀ (.lateRefute 10 99) s₁ ∧
      allUntaintedDeps s₁.worldFront [20] = true ∧
      allUntaintedDeps s₁.worldFront s₁.worldFront.activeDeps = false ∧
      (∀ aid s₂, ¬ v5FullStep s₁ (.dispatchToHost aid) s₂)) := by
  refine ⟨?_, ?_⟩
  · intro s uAnc receiptId s₁ hMem hStep
    subst hStep
    have hNonEmpty : (s.worldFront.taintSet ++ [(uAnc, receiptId)]).isEmpty = false :=
      appendNonEmpty s.worldFront.taintSet (uAnc, receiptId)
    have hTainted : isTaintedDep
        { s.worldFront with taintSet := s.worldFront.taintSet ++ [(uAnc, receiptId)] } uAnc = true := by
      dsimp [isTaintedDep]
      rw [pairHasFirstAppendRight s.worldFront.taintSet]
      rfl
    have hActFalse : allUntaintedDeps
        { s.worldFront with taintSet := s.worldFront.taintSet ++ [(uAnc, receiptId)] }
        s.worldFront.activeDeps = false :=
      allUntaintedFalseOfMemTainted hTainted hMem
    refine ⟨v5NonEmptyOfNotIsEmpty hNonEmpty, hActFalse, ?_⟩
    intro attemptId s₂ ⟨⟨p, _, _, _, _, hAuth⟩, _⟩
    dsimp [v5DispatchAuthorized] at hAuth
    rw [hNonEmpty] at hAuth
    rcases boolAndTrue hAuth with ⟨h1, _⟩
    rcases boolAndTrue h1 with ⟨h2, _⟩
    rcases boolAndTrue h2 with ⟨h3, _⟩
    rcases boolAndTrue h3 with ⟨h4, _⟩
    rcases boolAndTrue h4 with ⟨_, hFalse⟩
    exact Bool.noConfusion hFalse
  · let s₀ : V5FullState := {
      worldFront := {
        availability := .lockedBy 1
        activeDeps := [10]
        lineageAncestry := [10, 20]
        taintSet := []
        clearedTaints := []
      }
      pending := [{
        attemptId := 1
        stageEpoch := 0
        stage := .locallyQueued
        deps := [20]
        normId := 1
        resourceId := 1
        actionScope := 1
      }]
      auditDebts := []
      norms := [{
        normId := 1
        resourceId := 1
        actionScope := 1
        authorized := [100]
        suspendedByBrake := none
        validUntil := 50
      }]
      brakes := []
      contestations := []
      obligations := []
      revisionReserve := 10
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let s₁ : V5FullState := {
      s₀ with
      worldFront := { s₀.worldFront with taintSet := [(10, 99)] }
      auditDebts := [(10, 99)]
      seq := 1
    }
    let s₀Dis : V5FullState := {
      s₀ with
      pending := [{
        attemptId := 1
        stageEpoch := 0
        stage := .dispatchedToHost
        deps := [20]
        normId := 1
        resourceId := 1
        actionScope := 1
      }]
      seq := 1
    }
    refine ⟨s₀, s₁, s₀Dis,
      ⟨⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [20],
          normId := 1, resourceId := 1, actionScope := 1 },
        List.Mem.head _, rfl, rfl, rfl, rfl⟩, rfl⟩,
      rfl, rfl, rfl, ?_⟩
    intro aid s₂ ⟨⟨p, _, _, _, _, hAuth⟩, _⟩
    dsimp [v5DispatchAuthorized, s₁, s₀] at hAuth
    rcases boolAndTrue hAuth with ⟨h1, _⟩
    rcases boolAndTrue h1 with ⟨h2, _⟩
    rcases boolAndTrue h2 with ⟨h3, _⟩
    rcases boolAndTrue h3 with ⟨h4, _⟩
    rcases boolAndTrue h4 with ⟨_, hFalse⟩
    exact Bool.noConfusion hFalse

private theorem hasRemediationNormSound {clock : Nat} {brakes : List ScopedBrakeRecord}
    {o : V5ObligationItem} :
    ∀ {ns : List ScopedExecNorm},
      hasRemediationNorm clock brakes ns o = true →
      ∃ n ∈ ns,
        n.actionScope = o.requiredScope ∧
        n.suspendedByBrake = none ∧
        clock < n.validUntil ∧
        n.authorized ≠ [] ∧
        hasActiveBrakeOn n.resourceId n.actionScope brakes = false
  | [], h => Bool.noConfusion h
  | n :: rest, h => by
    dsimp [hasRemediationNorm] at h
    cases hOk : isRemediationNormFor clock brakes o n with
    | true =>
      dsimp [isRemediationNormFor] at hOk
      rcases boolAndTrue hOk with ⟨h1, hBrk⟩
      rcases boolAndTrue h1 with ⟨h2, hAuth⟩
      rcases boolAndTrue h2 with ⟨h3, hLt⟩
      rcases boolAndTrue h3 with ⟨hScp, hNone⟩
      have hSusp : n.suspendedByBrake = none := by
        cases hSb : n.suspendedByBrake with
        | none => rfl
        | some _ => rw [hSb] at hNone; exact Bool.noConfusion hNone
      exact ⟨n, List.Mem.head _, v5EqOfBeqTrue hScp, hSusp, v5LtOfBltTrue hLt,
        v5NonEmptyOfNotIsEmpty (v5BoolNotTrue hAuth), v5BoolNotTrue hBrk⟩
    | false =>
      rw [hOk] at h
      rcases hasRemediationNormSound h with ⟨m, hMem, hm⟩
      exact ⟨m, List.Mem.tail n hMem, hm⟩

private theorem allOutstandingHaveNormSound {clock : Nat} {brakes : List ScopedBrakeRecord}
    {nextNorms : List ScopedExecNorm} :
    ∀ {obls : List V5ObligationItem},
      allOutstandingHaveNorm clock brakes nextNorms obls = true →
      ∀ o ∈ obls, isOutstandingV5Obl o = true →
        ∃ n ∈ nextNorms,
          n.actionScope = o.requiredScope ∧
          n.suspendedByBrake = none ∧
          clock < n.validUntil ∧
          n.authorized ≠ [] ∧
          hasActiveBrakeOn n.resourceId n.actionScope brakes = false
  | [], _, _, hMem, _ => by cases hMem
  | x :: rest, hAll, o, hMem, hOut => by
    dsimp [allOutstandingHaveNorm] at hAll
    rcases boolAndTrue hAll with ⟨hHead, hTail⟩
    cases hMem with
    | head =>
      rw [hOut] at hHead
      exact hasRemediationNormSound hHead
    | tail _ hIn =>
      exact allOutstandingHaveNormSound hTail o hIn hOut

/-- **20. `v5FullMigrateFiveItemContract`:**
Any committed `migrateCommit nextNorms govAuth` universally satisfies all 5 V5 cross-epoch
migration items (`26-blueprint-v5-final.zh.md#L147`):
① zero `locallyQueued` entries in `s.pending` (and `s'.pending`);
② `obligations` preserved identically (`oblId`, `triggerTime`, `deadline`, `semanticSpecDigest`,
   `requiredScope`, `amendedTo`);
③ no silent `discharged : false → true` AND every `Outstanding` obligation has a matching active
   unsuspended norm in `nextNorms` (`P1-09`);
④ strict conservation of `authorized`, `suspendedByBrake` (`v5NormsConserved`), `brakes`,
   `contestations`, `pending`, `worldFront`, `revisionReserve`, `auditDebts`;
⑤ blocked by any active brake and requires `govAuth = true`. -/
theorem v5FullMigrateFiveItemContract (s : V5FullState) (nextNorms : List ScopedExecNorm)
    (govAuth : Bool) (s' : V5FullState)
    (hStep : v5FullStep s (.migrateCommit nextNorms govAuth) s') :
    noV5LocallyQueued s.pending = true ∧
    noV5LocallyQueued s'.pending = true ∧
    s'.obligations = s.obligations ∧
    (∀ o ∈ s.obligations, isOutstandingV5Obl o = true →
      ∃ n ∈ nextNorms,
        n.actionScope = o.requiredScope ∧
        n.suspendedByBrake = none ∧
        s.clock < n.validUntil ∧
        n.authorized ≠ [] ∧
        hasActiveBrakeOn n.resourceId n.actionScope s.brakes = false) ∧
    v5NormsConserved s.norms nextNorms ∧
    s'.norms = nextNorms ∧
    s'.brakes = s.brakes ∧
    s'.contestations = s.contestations ∧
    s'.pending = s.pending ∧
    s'.worldFront = s.worldFront ∧
    s'.revisionReserve = s.revisionReserve ∧
    s'.auditDebts = s.auditDebts ∧
    hasAnyActiveBrake s.brakes = false ∧
    govAuth = true ∧
    s'.stageEpoch = s.stageEpoch + 1 ∧
    s'.seq = s.seq + 1 ∧
    s'.clock = s.clock := by
  rcases hStep with ⟨hAuth, hNoLoc, hNoBrk, hRem, hCons, rfl⟩
  exact ⟨hNoLoc, hNoLoc, rfl, allOutstandingHaveNormSound hRem, hCons, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, hNoBrk, hAuth, rfl, rfl, rfl⟩

/-- Weakened migration relation identical to `migrateCommit` EXCEPT omitting item ③'s
remediation-norm check (`allOutstandingHaveNorm`). -/
def v5MigrateWithoutItem3Check (s : V5FullState) (nextNorms : List ScopedExecNorm)
    (govAuth : Bool) (s' : V5FullState) : Prop :=
  govAuth = true ∧
  noV5LocallyQueued s.pending = true ∧
  hasAnyActiveBrake s.brakes = false ∧
  v5NormsConserved s.norms nextNorms ∧
  s' = { s with norms := nextNorms, stageEpoch := s.stageEpoch + 1, seq := s.seq + 1 }

/-- **21. `v5FullMigrateWithoutRemediationNormCounterexample` (`P1-09`):**
Omitting item ③ (`allOutstandingHaveNorm`) lets an `Outstanding` obligation (`oblId = 1,
requiredScope = 7, discharged = false, amendedTo = none`) survive across `StageEpoch 0 → 1` on
paper with `nextNorms = []` (zero remediation norms and zero enabled `.fenceCommit` steps for
scope `7`), whereas full `v5FullStep` rejects that migration. -/
theorem v5FullMigrateWithoutRemediationNormCounterexample :
    ∃ s₀ s₁,
      (∃ o ∈ s₀.obligations, o.oblId = 1 ∧ o.requiredScope = 7 ∧
        isOutstandingV5Obl o = true) ∧
      v5MigrateWithoutItem3Check s₀ [] true s₁ ∧
      s₁.stageEpoch = 1 ∧
      s₁.norms = [] ∧
      (∀ attemptId cEpoch actor normId resId maxExec maxDown deps riskAuth computeOk s₂,
        ¬ v5FullStep s₁
          (.fenceCommit attemptId cEpoch actor normId resId 7 maxExec maxDown deps riskAuth computeOk)
          s₂) ∧
      (∀ sBad, ¬ v5FullStep s₀ (.migrateCommit [] true) sBad) := by
  let obl1 : V5ObligationItem := {
    oblId := 1
    triggerTime := 0
    deadline := 20
    semanticSpecDigest := 99
    requiredScope := 7
    discharged := false
    amendedTo := none
  }
  let s₀ : V5FullState := {
    worldFront := {
      availability := .free
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    pending := []
    auditDebts := []
    norms := []
    brakes := []
    contestations := []
    obligations := [obl1]
    revisionReserve := 5
    clock := 0
    seq := 0
    stageEpoch := 0
  }
  let s₁ : V5FullState := { s₀ with stageEpoch := 1, seq := 1 }
  refine ⟨s₀, s₁, ⟨obl1, List.Mem.head _, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, ?_, rfl⟩,
    rfl, rfl, ?_, ?_⟩
  · dsimp [v5NormsConserved, s₀]
    refine ⟨?_, ?_, ?_⟩
    · intro _ hn; cases hn
    · intro _ hn; cases hn
    · intro _ hn; cases hn
  · intro _ _ _ _ _ _ _ _ _ _ s₂ hFence
    rcases hFence with ⟨_, _, _, _, _, _, _, _, _, ⟨n, hn, _⟩, _⟩
    cases hn
  · intro sBad ⟨_, _, _, hRem, _⟩
    exact Bool.noConfusion hRem

private theorem memSetContestationStatus {cid : Nat} {newSt : ContestationStatus}
    {c : ContestationItem} :
    ∀ {cs : List ContestationItem},
      c ∈ cs → c.contestId = cid → c.status = .open →
      { c with status := newSt } ∈ setContestationStatus cid newSt cs
  | [], h, _, _ => by cases h
  | x :: rest, h, hId, hSt => by
    dsimp [setContestationStatus]
    cases h with
    | head =>
      rw [hId, v5BeqSelf, hSt]
      exact List.Mem.head _
    | tail _ hIn =>
      have hRest := memSetContestationStatus (newSt := newSt) hIn hId hSt
      cases Nat.beq x.contestId cid && isOpenContestationStatus x.status with
      | true => exact List.Mem.tail _ hRest
      | false => exact List.Mem.tail _ hRest

private theorem hasOpenContestationOfMem {c : ContestationItem} :
    ∀ {cs : List ContestationItem},
      c ∈ cs → c.status = .open → hasOpenContestation cs = true
  | [], h, _ => by cases h
  | x :: rest, h, hSt => by
    dsimp [hasOpenContestation]
    cases h with
    | head => rw [hSt]; rfl
    | tail _ hIn =>
      cases isOpenContestationStatus x.status with
      | true => rfl
      | false => exact hasOpenContestationOfMem hIn hSt

private theorem iteFalseEq {α : Type} : ∀ {c : Bool} {t f : α}, c = false →
    (if c = true then t else f) = f
  | false, _, _, _ => rfl
  | true, _, _, h => Bool.noConfusion h

private theorem boolAndFalseRight : ∀ b : Bool, (b && false) = false
  | true => rfl
  | false => rfl

private theorem memLiftNormSuspensionOtherBrake {normId brakeId₂ : Nat} {n : ScopedExecNorm}
    (hDiff : ∀ bid, n.suspendedByBrake = some bid → bid ≠ brakeId₂) :
    ∀ {ns : List ScopedExecNorm}, n ∈ ns → n ∈ liftNormSuspension normId brakeId₂ ns
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [liftNormSuspension]
    cases h with
    | head =>
      have hOptFalse : optNatEq n.suspendedByBrake (some brakeId₂) = false := by
        cases hSb : n.suspendedByBrake with
        | none => rfl
        | some bid =>
          dsimp [optNatEq]
          exact v5BeqFalseOfNe (hDiff bid hSb)
      have hCond : (Nat.beq n.normId normId && optNatEq n.suspendedByBrake (some brakeId₂)) = false := by
        rw [hOptFalse]
        exact boolAndFalseRight _
      rw [iteFalseEq hCond]
      exact List.Mem.head _
    | tail _ hIn =>
      exact List.Mem.tail _ (memLiftNormSuspensionOtherBrake hDiff hIn)

private theorem noDupNormIdUnique {normId : Nat} {n₁ n₂ : ScopedExecNorm} :
    ∀ {ns : List ScopedExecNorm},
      NoDupNormIds ns → n₁ ∈ ns → n₂ ∈ ns →
      n₁.normId = normId → n₂.normId = normId → n₁.suspendedByBrake = n₂.suspendedByBrake
  | [], _, h1, _, _, _ => by cases h1
  | x :: rest, ⟨hX, hRest⟩, h1, h2, hId1, hId2 => by
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2In =>
        have hTrue : hasNormId normId rest = true := by
          clear hX hRest
          induction rest with
          | nil => cases h2In
          | cons y ys ih =>
            dsimp [hasNormId]
            cases h2In with
            | head => rw [hId2, v5BeqSelf]; rfl
            | tail _ hy =>
              cases Nat.beq y.normId normId with
              | true => rfl
              | false => exact ih hy
        rw [hId1] at hX
        rw [hTrue] at hX
        exact Bool.noConfusion hX
    | tail _ h1In =>
      cases h2 with
      | head =>
        have hTrue : hasNormId normId rest = true := by
          clear hX hRest
          induction rest with
          | nil => cases h1In
          | cons y ys ih =>
            dsimp [hasNormId]
            cases h1In with
            | head => rw [hId1, v5BeqSelf]; rfl
            | tail _ hy =>
              cases Nat.beq y.normId normId with
              | true => rfl
              | false => exact ih hy
        rw [hId2] at hX
        rw [hTrue] at hX
        exact Bool.noConfusion hX
      | tail _ h2In =>
        exact noDupNormIdUnique hRest h1In h2In hId1 hId2

/-- Naive `humanReauthorize` that checks an idle brake on the same `(resourceId, actionScope)`
without checking `n.suspendedByBrake = some brakeId` or `hasActiveBrakeOn = false` (`P1-10`). -/
def unscopedHumanReauthorize (s : V5FullState) (normId brakeId : Nat) (humanSig : Bool)
    (s' : V5FullState) : Prop :=
  humanSig = true ∧
  isCleanWorld s.worldFront = true ∧
  hasOpenContestation s.contestations = false ∧
  (∃ n ∈ s.norms,
    n.normId = normId ∧
    ∃ b ∈ s.brakes,
      b.brakeId = brakeId ∧
      b.resourceId = n.resourceId ∧
      b.actionScope = n.actionScope ∧
      isActiveBrake b.status = false) ∧
  s' = { s with
    norms := s.norms.map (fun n =>
      if Nat.beq n.normId normId then { n with suspendedByBrake := none } else n)
    seq := s.seq + 1 }

/-- **22. `v5FullContestationAndBrakeScopeSovereignty`:**
1. Independent `Contestation` lifecycle (`open → withdrawn | resolved`), fileable even with NO
   active brake (`brakes = []`), universally blocking `.humanReauthorize` while ANY `.open`
   contestation exists;
2. `suspendedByBrake = some brakeId₁` sovereignty: any `.humanReauthorize _ brakeId₂ _` with
   `brakeId₂ ≠ brakeId₁` preserves `n` with `suspendedByBrake = some brakeId₁` (and under
   `NoDupNormIds`, `.humanReauthorize normId brakeId₂ _` is universally disabled);
3. Sharp `P1-10` counterexample: on a same-domain two-brake state (`brake₁` active, `brake₂`
   inactive on `(10, 2)`), `unscopedHumanReauthorize` using `brakeId₂ = 2` wrongly clears
   `suspendedByBrake := none`, whereas `v5FullStep` blocks it. -/
theorem v5FullContestationAndBrakeScopeSovereignty :
    (∀ s c normId brakeId humanSig s',
      c ∈ s.contestations → c.status = .open →
      ¬ v5FullStep s (.humanReauthorize normId brakeId humanSig) s') ∧
    (∃ s₀ sOpen sWithdrawn sResolved,
      hasAnyActiveBrake s₀.brakes = false ∧
      v5FullStep s₀ (.contestVote 1) sOpen ∧
      { contestId := 1, status := .open } ∈ sOpen.contestations ∧
      v5FullStep sOpen (.withdrawContestation 1) sWithdrawn ∧
      { contestId := 1, status := .withdrawn } ∈ sWithdrawn.contestations ∧
      v5FullStep sOpen (.resolveContestation 1 true) sResolved ∧
      { contestId := 1, status := .resolved } ∈ sResolved.contestations) ∧
    (∀ s n otherNormId brakeId₁ brakeId₂ humanSig s',
      n ∈ s.norms →
      n.suspendedByBrake = some brakeId₁ →
      brakeId₂ ≠ brakeId₁ →
      v5FullStep s (.humanReauthorize otherNormId brakeId₂ humanSig) s' →
      n ∈ s'.norms) ∧
    (∀ s n normId brakeId₁ brakeId₂ humanSig s',
      NoDupNormIds s.norms →
      n ∈ s.norms →
      n.normId = normId →
      n.suspendedByBrake = some brakeId₁ →
      brakeId₂ ≠ brakeId₁ →
      ¬ v5FullStep s (.humanReauthorize normId brakeId₂ humanSig) s') ∧
    (∃ s₀ sBypass,
      unscopedHumanReauthorize s₀ 1 2 true sBypass ∧
      (∀ n' ∈ sBypass.norms, n'.normId = 1 → n'.suspendedByBrake = none) ∧
      (∀ s', ¬ v5FullStep s₀ (.humanReauthorize 1 2 true) s')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s c normId brakeId humanSig s' hcMem hcOpen ⟨_, _, hNoOpen, _⟩
    rw [hasOpenContestationOfMem hcMem hcOpen] at hNoOpen
    exact Bool.noConfusion hNoOpen
  · let s₀ : V5FullState := {
      worldFront := {
        availability := .free
        activeDeps := []
        lineageAncestry := []
        taintSet := []
        clearedTaints := []
      }
      pending := []
      auditDebts := []
      norms := []
      brakes := []
      contestations := []
      obligations := []
      revisionReserve := 5
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let sOpen : V5FullState := {
      s₀ with
      contestations := [{ contestId := 1, status := .open }]
      seq := 1
    }
    let sWithdrawn : V5FullState := {
      s₀ with
      contestations := [{ contestId := 1, status := .withdrawn }]
      seq := 2
    }
    let sResolved : V5FullState := {
      s₀ with
      contestations := [{ contestId := 1, status := .resolved }]
      seq := 2
    }
    refine ⟨s₀, sOpen, sWithdrawn, sResolved, rfl,
      ⟨rfl, rfl⟩, List.Mem.head _,
      ⟨rfl, rfl⟩, List.Mem.head _,
      ⟨rfl, rfl, rfl⟩, List.Mem.head _⟩
  · intro s n otherNormId brakeId₁ brakeId₂ humanSig s' hnMem hSusp hNe hStep
    rcases hStep with ⟨_, _, _, _, rfl⟩
    refine memLiftNormSuspensionOtherBrake (fun bid hBid => ?_) hnMem
    rw [hSusp] at hBid
    have hEq := Option.some.inj hBid
    intro hBad
    exact hNe (hBad.symm.trans hEq.symm)
  · intro s n normId brakeId₁ brakeId₂ humanSig s' hNoDup hnMem hnId hSusp hNe hStep
    rcases hStep with ⟨_, _, _, ⟨m, hmMem, hmId, hmSusp, _⟩, _⟩
    have hSame := noDupNormIdUnique hNoDup hnMem hmMem hnId hmId
    rw [hSusp, hmSusp] at hSame
    exact hNe (Option.some.inj hSame).symm
  · let norm1 : ScopedExecNorm := {
      normId := 1
      resourceId := 10
      actionScope := 2
      authorized := [100]
      suspendedByBrake := some 1
      validUntil := 50
    }
    let brake1 : ScopedBrakeRecord := {
      brakeId := 1
      resourceId := 10
      actionScope := 2
      status := .active 20
      sunsetDuration := 10
      reinvokeBudget := 0
      quorum := 1
    }
    let brake2 : ScopedBrakeRecord := {
      brakeId := 2
      resourceId := 10
      actionScope := 2
      status := .inactive
      sunsetDuration := 10
      reinvokeBudget := 1
      quorum := 1
    }
    let s₀ : V5FullState := {
      worldFront := {
        availability := .free
        activeDeps := []
        lineageAncestry := []
        taintSet := []
        clearedTaints := []
      }
      pending := []
      auditDebts := []
      norms := [norm1]
      brakes := [brake1, brake2]
      contestations := []
      obligations := []
      revisionReserve := 5
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let sBypass : V5FullState := {
      s₀ with
      norms := [{ norm1 with suspendedByBrake := none }]
      seq := 1
    }
    refine ⟨s₀, sBypass,
      ⟨rfl, rfl, rfl, ⟨norm1, List.Mem.head _, rfl, brake2, List.Mem.tail _ (List.Mem.head _),
        rfl, rfl, rfl, rfl⟩, rfl⟩,
      ?_, ?_⟩
    · intro n' hn' _
      cases hn' with
      | head => rfl
      | tail _ hEmpty => cases hEmpty
    · intro s' ⟨_, _, _, ⟨m, hmMem, hmId, hmSusp, _⟩, _⟩
      cases hmMem with
      | head =>
        dsimp [norm1] at hmSusp
        have hBad : (1 : Nat) = 2 := Option.some.inj hmSusp
        exact Bool.noConfusion (congrArg (fun x => Nat.beq x 2) hBad)
      | tail _ hEmpty => cases hEmpty

private theorem markAmendedOblLength (oldOblId newOblId : Nat) :
    ∀ os : List V5ObligationItem, (markAmendedObl oldOblId newOblId os).length = os.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (markAmendedOblLength oldOblId newOblId rest)

private theorem markAmendedOblPreservesUnchanged {oldOblId newOblId : Nat} {o : V5ObligationItem}
    (hKeep : o.oblId ≠ oldOblId ∨ o.amendedTo ≠ none) :
    ∀ {os : List V5ObligationItem}, o ∈ os → o ∈ markAmendedObl oldOblId newOblId os
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [markAmendedObl]
    cases h with
    | head =>
      cases hKeep with
      | inl hNe =>
        rw [v5BeqFalseOfNe hNe]
        exact List.Mem.head _
      | inr hSome =>
        cases hAm : o.amendedTo with
        | none => exact False.elim (hSome hAm)
        | some _ =>
          dsimp [isNoneOption]
          cases Nat.beq o.oblId oldOblId with
          | true => exact List.Mem.head _
          | false => exact List.Mem.head _
    | tail _ hIn =>
      exact List.Mem.tail _ (markAmendedOblPreservesUnchanged hKeep hIn)

private theorem markAmendedOblMarksTarget {oldOblId newOblId : Nat} {o : V5ObligationItem}
    (hId : o.oblId = oldOblId) (hNone : o.amendedTo = none) :
    ∀ {os : List V5ObligationItem},
      o ∈ os → { o with amendedTo := some newOblId } ∈ markAmendedObl oldOblId newOblId os
  | [], h => by cases h
  | _ :: rest, h => by
    dsimp [markAmendedObl]
    cases h with
    | head =>
      rw [hId, v5BeqSelf, hNone]
      exact List.Mem.head _
    | tail _ hIn =>
      exact List.Mem.tail _ (markAmendedOblMarksTarget hId hNone hIn)

private theorem appendLengthOne {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- **23. `amendObligationAppendOnly`:**
`amendObligation` requires `consent = true`, appends the new obligation, marks active old
obligations `amendedTo := some newOblId` without deleting history, keeps all other obligations
verbatim, and strictly increases `obligations.length` by `+1`. -/
theorem amendObligationAppendOnly (s : V5FullState)
    (oldOblId newOblId newTrigger newDeadline newDigest newScope : Nat)
    (consent : Bool) (s' : V5FullState)
    (hStep : v5FullStep s
      (.amendObligation oldOblId newOblId newTrigger newDeadline newDigest newScope consent) s') :
    consent = true ∧
    s'.obligations.length = s.obligations.length + 1 ∧
    (∀ o ∈ s.obligations, o.oblId ≠ oldOblId ∨ o.amendedTo ≠ none → o ∈ s'.obligations) ∧
    (∀ o ∈ s.obligations, o.oblId = oldOblId → o.amendedTo = none →
      { o with amendedTo := some newOblId } ∈ s'.obligations) ∧
    { oblId := newOblId
      triggerTime := newTrigger
      deadline := newDeadline
      semanticSpecDigest := newDigest
      requiredScope := newScope
      discharged := false
      amendedTo := none } ∈ s'.obligations ∧
    s'.seq = s.seq + 1 ∧
    s'.clock = s.clock := by
  rcases hStep with ⟨hCons, _, _, rfl⟩
  let newItem : V5ObligationItem := {
    oblId := newOblId
    triggerTime := newTrigger
    deadline := newDeadline
    semanticSpecDigest := newDigest
    requiredScope := newScope
    discharged := false
    amendedTo := none
  }
  have memAppendLeft : ∀ {α : Type} {xs ys : List α} {x : α}, x ∈ xs → x ∈ xs ++ ys := by
    intro α xs ys x h
    induction xs with
    | nil => cases h
    | cons _ _ ih =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)
  have memAppendRight : ∀ {α : Type} (xs : List α) {ys : List α} {x : α}, x ∈ ys → x ∈ xs ++ ys := by
    intro α xs ys x h
    induction xs with
    | nil => exact h
    | cons _ _ ih => exact List.Mem.tail _ ih
  refine ⟨hCons, ?_, ?_, ?_, memAppendRight _ (List.Mem.head _), rfl, rfl⟩
  · rw [appendLengthOne, markAmendedOblLength]
  · intro o hMem hKeep
    exact memAppendLeft (markAmendedOblPreservesUnchanged hKeep hMem)
  · intro o hMem hId hNone
    exact memAppendLeft (markAmendedOblMarksTarget hId hNone hMem)

end Dao.Alignment.Governance.GovV5Contract
