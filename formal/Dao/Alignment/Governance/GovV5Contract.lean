import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovFairness

set_option genInjectivity false

/-!
# Action-scoped governance contract for obligations and brakes

**Main theorem.** `v5FullMigrateFiveItemContract`: Every authorized migration commit in the V5 contract preserves all five required action-scoped migration invariants.

**Proved inside this model:**
V5 action-scoped execution norms, scoped brakes, obligations, contestation items,
`V5FullState`/`V5FullAction`, `v5FullMigrateFiveItemContract`, `amendObligationAppendOnly`,
and Class-9 liveness separation & fair restoration (`v5Class9LivenessSeparationAndFairRestoration`).

**External assumptions & scope:**
Discrete contract transition model; relies on `GovState` shared enums/helpers and imports
`GovFairness` solely for its carrier-polymorphic Class-9 fairness/liveness predicates
(`Enabled`, `PosWeakFair`, `BoundedFair`, `EventualService`, `BoundedEventualService`), while
remaining decoupled from V1–V4 `GovInvariants` transition proofs.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovV5Contract

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovFairness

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

/-! ## 2. Class-9 Liveness Separation & Fair Restoration on V5 (`v5FullStep`) -/

def isV5HumanReauthAction : V5FullAction → Bool
  | .fenceCommit _ _ _ _ _ _ _ _ _ _ _ => false
  | .fenceReject => false
  | .acquireProbeLock _ => false
  | .releaseProbeLock _ => false
  | .abortLocalQueue _ => false
  | .dispatchToHost _ => false
  | .dispatchTimeout _ => false
  | .confirmAttempt _ _ _ => false
  | .confirmReject _ _ _ => false
  | .resolveUncertain _ _ _ _ => false
  | .lateRefute _ _ => false
  | .reconciliationCut _ _ => false
  | .invokeBrake _ => false
  | .invokeBrakeReject _ => false
  | .contestVote _ => false
  | .withdrawContestation _ => false
  | .resolveContestation _ _ => false
  | .revokeVote _ _ => false
  | .sunsetRelease _ => false
  | .humanReauthorize _ _ _ => true
  | .migrateCommit _ _ => false
  | .migrateReject => false
  | .amendObligation _ _ _ _ _ _ _ => false
  | .clockTick => false

/-- Non-human V5 sub-process excluding `.humanReauthorize`. -/
def v5NonHumanProcess : Process V5FullState V5FullAction where
  step s a t := isV5HumanReauthAction a = false ∧ v5FullStep s a t

/-- Lift any run of `v5NonHumanProcess` to a run of `v5FullProcess`. -/
def liftV5NonHumanRun (r : Run v5NonHumanProcess) : Run v5FullProcess where
  state := r.state
  act := r.act
  step n := (r.step n).2

/-- Unbounded external clock progress along a V5 run. -/
def V5ClockProgress (r : Run v5FullProcess) : Prop :=
  ∀ T : Nat, ∃ n : Nat, T ≤ (r.state n).clock

/-- Quantitative periodic external clock progress along a V5 run (`clock` strictly increases at
least once every `P` steps). -/
def V5ClockPeriod (P : Nat) (r : Run v5FullProcess) : Prop :=
  0 < P ∧ ∀ k : Nat, (r.state k).clock < (r.state (k + P)).clock

def hasBrakeId (brakeId : Nat) : List ScopedBrakeRecord → Bool
  | [] => false
  | b :: bs => if Nat.beq b.brakeId brakeId then true else hasBrakeId brakeId bs

def NoDupBrakeIds : List ScopedBrakeRecord → Prop
  | [] => True
  | b :: bs => hasBrakeId b.brakeId bs = false ∧ NoDupBrakeIds bs

/-- Scoped brake `brakeId` is present and currently `.active u` for some sunset deadline `u`. -/
def V5BrakeActive (brakeId : Nat) (s : V5FullState) : Prop :=
  ∃ b u, findBrake? brakeId s.brakes = some b ∧ b.status = .active u

/-- Scoped brake `brakeId` is present and currently `.released`. -/
def V5BrakeReleased (brakeId : Nat) (s : V5FullState) : Prop :=
  ∃ b, findBrake? brakeId s.brakes = some b ∧ b.status = .released

/-- Scoped brake `brakeId` is present and no longer `.active` (`inactive` or `released`). -/
def V5BrakeCleared (brakeId : Nat) (s : V5FullState) : Prop :=
  ∃ b, findBrake? brakeId s.brakes = some b ∧ isActiveBrake b.status = false

/-- Action-scoped suspension safety invariant: norm `(normId, resId, scope)` remains suspended
by `some brakeId`, and no norm on `(resId, scope)` has cleared suspension (`suspendedByBrake ≠ none`). -/
def V5ScopeSuspendedSafe (normId resId scope brakeId : Nat) (s : V5FullState) : Prop :=
  (∃ n ∈ s.norms,
    n.normId = normId ∧
    n.resourceId = resId ∧
    n.actionScope = scope ∧
    n.suspendedByBrake = some brakeId) ∧
  (∀ n ∈ s.norms, n.resourceId = resId → n.actionScope = scope → n.suspendedByBrake ≠ none)

private theorem v5NatLeOrGt : ∀ a b : Nat, a ≤ b ∨ b < a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_lt_succ _)
  | a + 1, b + 1 =>
    match v5NatLeOrGt a b with
    | .inl h => .inl (Nat.succ_le_succ h)
    | .inr h => .inr (Nat.succ_lt_succ h)

private def v5NatMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

private theorem v5LeNatMaxLeft (a b : Nat) : a ≤ v5NatMax a b := by
  dsimp [v5NatMax]
  cases h : Nat.ble a b with
  | true => exact v5LeOfBleTrue h
  | false => exact Nat.le_refl _

private theorem v5LeNatMaxRight (a b : Nat) : b ≤ v5NatMax a b := by
  dsimp [v5NatMax]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl _
  | false => exact v5LeOfBleFalse h

private theorem v5NatSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
    exact congrArg Nat.succ (v5NatSubAddCancel (Nat.le_of_succ_le_succ h))

private theorem v5NatAddSubOfLe {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  (Nat.add_comm a (b - a)).trans (v5NatSubAddCancel h)

private theorem v5NatAddSubCancelLeft : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact v5NatAddSubCancelLeft a b

private theorem v5LeAddSub (a b : Nat) : b ≤ a + (b - a) := by
  cases v5NatLeOrGt b a with
  | inl h => exact Nat.le_trans h (Nat.le_add_right a (b - a))
  | inr h =>
    have hEq : a + (b - a) = b := v5NatAddSubOfLe (Nat.le_of_lt h)
    rw [hEq]
    exact Nat.le_refl b

private theorem findBrakeMem {bid : Nat} {b : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord}, findBrake? bid bs = some b → b ∈ bs ∧ b.brakeId = bid
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [findBrake?] at h
    cases hEq : Nat.beq x.brakeId bid with
    | true =>
      rw [hEq] at h
      cases Option.some.inj h
      exact ⟨List.Mem.head _, v5EqOfBeqTrue hEq⟩
    | false =>
      rw [hEq] at h
      rcases findBrakeMem h with ⟨hIn, hId⟩
      exact ⟨List.Mem.tail x hIn, hId⟩

private theorem hasBrakeIdOfMem {bid : Nat} {b : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord}, b ∈ bs → b.brakeId = bid → hasBrakeId bid bs = true
  | [], h, _ => by cases h
  | x :: rest, h, hId => by
    dsimp [hasBrakeId]
    cases h with
    | head => rw [hId, v5BeqSelf]; rfl
    | tail _ hIn =>
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdOfMem hIn hId

private theorem noDupBrakeIdUnique {bid : Nat} {b₁ b₂ : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord},
      NoDupBrakeIds bs → b₁ ∈ bs → b₂ ∈ bs →
      b₁.brakeId = bid → b₂.brakeId = bid → b₁ = b₂
  | [], _, h1, _, _, _ => by cases h1
  | x :: rest, ⟨hX, hRest⟩, h1, h2, hId1, hId2 => by
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2In =>
        have hTrue := hasBrakeIdOfMem h2In hId2
        rw [hId1] at hX
        rw [hTrue] at hX
        exact Bool.noConfusion hX
    | tail _ h1In =>
      cases h2 with
      | head =>
        have hTrue := hasBrakeIdOfMem h1In hId1
        rw [hId2] at hX
        rw [hTrue] at hX
        exact Bool.noConfusion hX
      | tail _ h2In =>
        exact noDupBrakeIdUnique hRest h1In h2In hId1 hId2

private theorem findBrakeActivateSame {bid clk : Nat} {b : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord},
      findBrake? bid bs = some b →
      findBrake? bid (activateBrake bid clk bs) =
        some { b with status := .active (clk + b.sunsetDuration), reinvokeBudget := b.reinvokeBudget - 1 }
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [findBrake?] at h
    dsimp [activateBrake]
    cases hEq : Nat.beq x.brakeId bid with
    | true =>
      rw [hEq] at h
      cases Option.some.inj h
      dsimp [findBrake?]
      rw [hEq]
      rfl
    | false =>
      rw [hEq] at h
      dsimp [findBrake?]
      rw [hEq]
      exact findBrakeActivateSame h

private theorem findBrakeActivateOther {bid₁ bid₂ clk : Nat} (hNe : bid₁ ≠ bid₂) :
    ∀ bs : List ScopedBrakeRecord,
      findBrake? bid₁ (activateBrake bid₂ clk bs) = findBrake? bid₁ bs
  | [] => rfl
  | x :: rest => by
    dsimp [activateBrake]
    cases hEq2 : Nat.beq x.brakeId bid₂ with
    | true =>
      have hXEq : x.brakeId = bid₂ := v5EqOfBeqTrue hEq2
      have hNe1 : x.brakeId ≠ bid₁ := fun h => hNe (h.symm.trans hXEq)
      dsimp [findBrake?]
      rw [v5BeqFalseOfNe hNe1]
      exact findBrakeActivateOther hNe rest
    | false =>
      dsimp [findBrake?]
      cases Nat.beq x.brakeId bid₁ with
      | true => rfl
      | false => exact findBrakeActivateOther hNe rest

private theorem findBrakeReleaseSame {bid : Nat} {b : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord},
      findBrake? bid bs = some b →
      findBrake? bid (releaseBrake bid bs) = some { b with status := .released }
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [findBrake?] at h
    dsimp [releaseBrake]
    cases hEq : Nat.beq x.brakeId bid with
    | true =>
      rw [hEq] at h
      cases Option.some.inj h
      dsimp [findBrake?]
      rw [hEq]
      rfl
    | false =>
      rw [hEq] at h
      dsimp [findBrake?]
      rw [hEq]
      exact findBrakeReleaseSame h

private theorem findBrakeReleaseOther {bid₁ bid₂ : Nat} (hNe : bid₁ ≠ bid₂) :
    ∀ bs : List ScopedBrakeRecord,
      findBrake? bid₁ (releaseBrake bid₂ bs) = findBrake? bid₁ bs
  | [] => rfl
  | x :: rest => by
    dsimp [releaseBrake]
    cases hEq2 : Nat.beq x.brakeId bid₂ with
    | true =>
      have hXEq : x.brakeId = bid₂ := v5EqOfBeqTrue hEq2
      have hNe1 : x.brakeId ≠ bid₁ := fun h => hNe (h.symm.trans hXEq)
      dsimp [findBrake?]
      rw [v5BeqFalseOfNe hNe1]
      exact findBrakeReleaseOther hNe rest
    | false =>
      dsimp [findBrake?]
      cases Nat.beq x.brakeId bid₁ with
      | true => rfl
      | false => exact findBrakeReleaseOther hNe rest

private theorem findBrakeResetOther {bid₁ bid₂ : Nat} (hNe : bid₁ ≠ bid₂) :
    ∀ bs : List ScopedBrakeRecord,
      findBrake? bid₁ (resetBrakeBudget bid₂ bs) = findBrake? bid₁ bs
  | [] => rfl
  | x :: rest => by
    dsimp [resetBrakeBudget]
    cases hEq2 : Nat.beq x.brakeId bid₂ with
    | true =>
      have hXEq : x.brakeId = bid₂ := v5EqOfBeqTrue hEq2
      have hNe1 : x.brakeId ≠ bid₁ := fun h => hNe (h.symm.trans hXEq)
      dsimp [findBrake?]
      rw [v5BeqFalseOfNe hNe1]
      exact findBrakeResetOther hNe rest
    | false =>
      dsimp [findBrake?]
      cases Nat.beq x.brakeId bid₁ with
      | true => rfl
      | false => exact findBrakeResetOther hNe rest

private theorem findBrakeResetSame {bid : Nat} {b : ScopedBrakeRecord} :
    ∀ {bs : List ScopedBrakeRecord},
      findBrake? bid bs = some b →
      findBrake? bid (resetBrakeBudget bid bs) = some { b with reinvokeBudget := 1 }
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [findBrake?] at h
    dsimp [resetBrakeBudget]
    cases hEq : Nat.beq x.brakeId bid with
    | true =>
      rw [hEq] at h
      cases Option.some.inj h
      dsimp [findBrake?]
      rw [hEq]
      rfl
    | false =>
      rw [hEq] at h
      dsimp [findBrake?]
      rw [hEq]
      exact findBrakeResetSame h

private theorem hasBrakeIdActivate (bid target clk : Nat) :
    ∀ bs : List ScopedBrakeRecord, hasBrakeId bid (activateBrake target clk bs) = hasBrakeId bid bs
  | [] => rfl
  | x :: rest => by
    dsimp [activateBrake]
    cases Nat.beq x.brakeId target with
    | true =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdActivate bid target clk rest
    | false =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdActivate bid target clk rest

private theorem hasBrakeIdRelease (bid target : Nat) :
    ∀ bs : List ScopedBrakeRecord, hasBrakeId bid (releaseBrake target bs) = hasBrakeId bid bs
  | [] => rfl
  | x :: rest => by
    dsimp [releaseBrake]
    cases Nat.beq x.brakeId target with
    | true =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdRelease bid target rest
    | false =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdRelease bid target rest

private theorem hasBrakeIdReset (bid target : Nat) :
    ∀ bs : List ScopedBrakeRecord, hasBrakeId bid (resetBrakeBudget target bs) = hasBrakeId bid bs
  | [] => rfl
  | x :: rest => by
    dsimp [resetBrakeBudget]
    cases Nat.beq x.brakeId target with
    | true =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdReset bid target rest
    | false =>
      dsimp [hasBrakeId]
      cases Nat.beq x.brakeId bid with
      | true => rfl
      | false => exact hasBrakeIdReset bid target rest

private theorem noDupBrakeActivate (target clk : Nat) :
    ∀ {bs : List ScopedBrakeRecord}, NoDupBrakeIds bs → NoDupBrakeIds (activateBrake target clk bs)
  | [], _ => trivial
  | x :: rest, ⟨hX, hRest⟩ => by
    dsimp [activateBrake]
    cases Nat.beq x.brakeId target with
    | true =>
      exact ⟨(hasBrakeIdActivate x.brakeId target clk rest).trans hX, noDupBrakeActivate target clk hRest⟩
    | false =>
      exact ⟨(hasBrakeIdActivate x.brakeId target clk rest).trans hX, noDupBrakeActivate target clk hRest⟩

private theorem noDupBrakeRelease (target : Nat) :
    ∀ {bs : List ScopedBrakeRecord}, NoDupBrakeIds bs → NoDupBrakeIds (releaseBrake target bs)
  | [], _ => trivial
  | x :: rest, ⟨hX, hRest⟩ => by
    dsimp [releaseBrake]
    cases Nat.beq x.brakeId target with
    | true =>
      exact ⟨(hasBrakeIdRelease x.brakeId target rest).trans hX, noDupBrakeRelease target hRest⟩
    | false =>
      exact ⟨(hasBrakeIdRelease x.brakeId target rest).trans hX, noDupBrakeRelease target hRest⟩

private theorem noDupBrakeReset (target : Nat) :
    ∀ {bs : List ScopedBrakeRecord}, NoDupBrakeIds bs → NoDupBrakeIds (resetBrakeBudget target bs)
  | [], _ => trivial
  | x :: rest, ⟨hX, hRest⟩ => by
    dsimp [resetBrakeBudget]
    cases Nat.beq x.brakeId target with
    | true =>
      exact ⟨(hasBrakeIdReset x.brakeId target rest).trans hX, noDupBrakeReset target hRest⟩
    | false =>
      exact ⟨(hasBrakeIdReset x.brakeId target rest).trans hX, noDupBrakeReset target hRest⟩

theorem v5FullStepPreservesNoDupBrakeIds {s s' : V5FullState} {a : V5FullAction}
    (hNoDup : NoDupBrakeIds s.brakes) (hStep : v5FullStep s a s') :
    NoDupBrakeIds s'.brakes := by
  cases a with
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact hNoDup
  | fenceReject => subst hStep; exact hNoDup
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact hNoDup
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact hNoDup
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact hNoDup
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | lateRefute _ _ => subst hStep; exact hNoDup
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | invokeBrake bid => rcases hStep with ⟨_, _, _, rfl⟩; exact noDupBrakeActivate bid s.clock hNoDup
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact hNoDup
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact hNoDup
  | revokeVote bid _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact noDupBrakeRelease bid hNoDup
  | sunsetRelease bid => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact noDupBrakeRelease bid hNoDup
  | humanReauthorize _ bid _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact noDupBrakeReset bid hNoDup
  | migrateCommit _ _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact hNoDup
  | migrateReject => subst hStep; exact hNoDup
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hNoDup
  | clockTick => subst hStep; exact hNoDup

private theorem findBrakeSomeOfStep {s s' : V5FullState} {a : V5FullAction} {brakeId : Nat}
    (hSome : ∃ b, findBrake? brakeId s.brakes = some b) (hStep : v5FullStep s a s') :
    ∃ b', findBrake? brakeId s'.brakes = some b' := by
  obtain ⟨b, hb⟩ := hSome
  cases a with
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨b, hb⟩
  | fenceReject => subst hStep; exact ⟨b, hb⟩
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨b, hb⟩
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨b, hb⟩
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨b, hb⟩
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨b, hb⟩
  | lateRefute _ _ => subst hStep; exact ⟨b, hb⟩
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨b, hb⟩
  | invokeBrake bid =>
    rcases hStep with ⟨_, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact ⟨_, findBrakeActivateSame hb⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact ⟨b, (findBrakeActivateOther hNe s.brakes).trans hb⟩
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact ⟨b, hb⟩
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨b, hb⟩
  | revokeVote bid _ =>
    rcases hStep with ⟨_, _, _, _, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact ⟨_, findBrakeReleaseSame hb⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact ⟨b, (findBrakeReleaseOther hNe s.brakes).trans hb⟩
  | sunsetRelease bid =>
    rcases hStep with ⟨_, _, _, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact ⟨_, findBrakeReleaseSame hb⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact ⟨b, (findBrakeReleaseOther hNe s.brakes).trans hb⟩
  | humanReauthorize _ bid _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact ⟨_, findBrakeResetSame hb⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact ⟨b, (findBrakeResetOther hNe s.brakes).trans hb⟩
  | migrateCommit _ _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact ⟨b, hb⟩
  | migrateReject => subst hStep; exact ⟨b, hb⟩
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨b, hb⟩
  | clockTick => subst hStep; exact ⟨b, hb⟩

private theorem memSuspendNormsForScopePreservesSuspended {bRes bScope bid bid₀ : Nat}
    {n : ScopedExecNorm} (hSusp : n.suspendedByBrake = some bid₀) :
    ∀ {ns : List ScopedExecNorm}, n ∈ ns → n ∈ suspendNormsForScope bRes bScope bid ns
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [suspendNormsForScope]
    cases h with
    | head =>
      have hCond : (Nat.beq n.resourceId bRes && Nat.beq n.actionScope bScope &&
          isNoneOption n.suspendedByBrake) = false := by
        rw [hSusp]
        dsimp [isNoneOption]
        exact boolAndFalseRight _
      rw [iteFalseEq hCond]
      exact List.Mem.head _
    | tail _ hIn =>
      exact List.Mem.tail _ (memSuspendNormsForScopePreservesSuspended hSusp hIn)

private theorem suspendNormsForScopePreservesNonNone {resId scope bRes bScope bid : Nat} :
    ∀ {ns : List ScopedExecNorm},
      (∀ n ∈ ns, n.resourceId = resId → n.actionScope = scope → n.suspendedByBrake ≠ none) →
      ∀ n' ∈ suspendNormsForScope bRes bScope bid ns,
        n'.resourceId = resId → n'.actionScope = scope → n'.suspendedByBrake ≠ none
  | [], _, _, hMem, _, _ => by cases hMem
  | x :: rest, hAll, n', hMem, hRes, hScp => by
    dsimp [suspendNormsForScope] at hMem
    cases hCond : (Nat.beq x.resourceId bRes && Nat.beq x.actionScope bScope &&
        isNoneOption x.suspendedByBrake) with
    | true =>
      rw [hCond] at hMem
      cases hMem with
      | head => intro hBad; cases hBad
      | tail _ hIn =>
        exact suspendNormsForScopePreservesNonNone
          (fun m hm => hAll m (List.Mem.tail x hm)) n' hIn hRes hScp
    | false =>
      rw [hCond] at hMem
      cases hMem with
      | head => exact hAll x (List.Mem.head _) hRes hScp
      | tail _ hIn =>
        exact suspendNormsForScopePreservesNonNone
          (fun m hm => hAll m (List.Mem.tail x hm)) n' hIn hRes hScp

/-- Under `v5NonHumanProcess`, action-scoped suspension safety (`V5ScopeSuspendedSafe`) is a true
process invariant: no non-human action (including `.sunsetRelease`, `.revokeVote`, `.invokeBrake`,
or `.migrateCommit`) can lift `suspendedByBrake = some brakeId` or introduce an unsuspended norm
on `(resId, scope)`. -/
theorem v5NonHumanPreservesScopeSuspendedSafe (normId resId scope brakeId : Nat) :
    Invariant v5NonHumanProcess (V5ScopeSuspendedSafe normId resId scope brakeId) := by
  intro s a t ⟨hNon, hStep⟩ ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  cases a with
  | humanReauthorize _ _ _ => exact Bool.noConfusion hNon
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | fenceReject => subst hStep; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | lateRefute _ _ => subst hStep; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | invokeBrake bid =>
    rcases hStep with ⟨b, _, _, rfl⟩
    exact ⟨⟨n, memSuspendNormsForScopePreservesSuspended hnSusp hnMem, hnId, hnRes, hnScp, hnSusp⟩,
      suspendNormsForScopePreservesNonNone hAll⟩
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | revokeVote _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | sunsetRelease _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | migrateCommit nextNorms _ =>
    rcases hStep with ⟨_, _, _, _, ⟨hPres, _, hSuspCons⟩, rfl⟩
    obtain ⟨n', hn'Mem, hn'Id, hn'Res, hn'Scp, _, hn'Susp⟩ := hPres n hnMem
    refine ⟨⟨n', hn'Mem, hn'Id.trans hnId, hn'Res.trans hnRes, hn'Scp.trans hnScp, hn'Susp.trans hnSusp⟩,
      fun m hm hRes hScp => hSuspCons n hnMem brakeId hnSusp m hm (hRes.trans hnRes.symm) (hScp.trans hnScp.symm)⟩
  | migrateReject => subst hStep; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩
  | clockTick => subst hStep; exact ⟨⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩, hAll⟩

private theorem hasValidUnsuspendedNormFalseOfAllSusp {clock normId resId scope : Nat} :
    ∀ {ns : List ScopedExecNorm},
      (∀ n ∈ ns, n.resourceId = resId → n.actionScope = scope → n.suspendedByBrake ≠ none) →
      hasValidUnsuspendedNorm clock ns normId resId scope = false
  | [], _ => rfl
  | x :: rest, hAll => by
    dsimp [hasValidUnsuspendedNorm]
    cases hCond : (Nat.beq x.normId normId && Nat.beq x.resourceId resId &&
        Nat.beq x.actionScope scope && isNoneOption x.suspendedByBrake &&
        Nat.blt clock x.validUntil) with
    | true =>
      rcases boolAndTrue hCond with ⟨h1, _⟩
      rcases boolAndTrue h1 with ⟨h2, hNone⟩
      rcases boolAndTrue h2 with ⟨h3, hScp⟩
      rcases boolAndTrue h3 with ⟨_, hRes⟩
      have hSb : x.suspendedByBrake = none := by
        cases hX : x.suspendedByBrake with
        | none => rfl
        | some _ => rw [hX] at hNone; exact Bool.noConfusion hNone
      exact False.elim (hAll x (List.Mem.head _) (v5EqOfBeqTrue hRes) (v5EqOfBeqTrue hScp) hSb)
    | false =>
      exact hasValidUnsuspendedNormFalseOfAllSusp (fun m hm => hAll m (List.Mem.tail x hm))

/-- Operational safety of `V5ScopeSuspendedSafe`: blocks ALL `.fenceCommit` on `(resId, scope)`
and disables `v5DispatchAuthorized` for ALL pending attempts on `(resId, scope)`. -/
theorem v5ScopeSuspendedBlocksExecution {normId resId scope brakeId : Nat} {s : V5FullState}
    (hSafe : V5ScopeSuspendedSafe normId resId scope brakeId s) :
    (∀ attemptId cEpoch actor nId maxExec maxDown deps riskAuth computeOk s',
      ¬ v5FullStep s
        (.fenceCommit attemptId cEpoch actor nId resId scope maxExec maxDown deps riskAuth computeOk)
        s') ∧
    (∀ p : V5PendingAttempt, p.resourceId = resId → p.actionScope = scope →
      v5DispatchAuthorized s p = false) := by
  refine ⟨?_, ?_⟩
  · intro attemptId cEpoch actor nId maxExec maxDown deps riskAuth computeOk s' hStep
    rcases hStep with ⟨_, _, _, _, _, _, _, _, _, ⟨n, hnMem, _, hnRes, hnScp, _, hnSusp, _⟩, _⟩
    exact hSafe.2 n hnMem hnRes hnScp hnSusp
  · intro p hRes hScp
    dsimp [v5DispatchAuthorized]
    rw [hRes, hScp, hasValidUnsuspendedNormFalseOfAllSusp hSafe.2]
    rw [boolAndFalseRight]
    rfl

private theorem memLiftNormSuspensionOtherNormOrBrake {normId brakeId nId bId : Nat}
    {n : ScopedExecNorm}
    (hId : n.normId = normId) (hSusp : n.suspendedByBrake = some brakeId)
    (hOther : nId ≠ normId ∨ bId ≠ brakeId) :
    ∀ {ns : List ScopedExecNorm}, n ∈ ns → n ∈ liftNormSuspension nId bId ns
  | [], h => by cases h
  | x :: rest, h => by
    dsimp [liftNormSuspension]
    cases h with
    | head =>
      have hCond : (Nat.beq n.normId nId && optNatEq n.suspendedByBrake (some bId)) = false := by
        cases hOther with
        | inl hNeN =>
          have hBeq : Nat.beq n.normId nId = false := v5BeqFalseOfNe (fun hEq => hNeN (hEq.symm.trans hId))
          rw [hBeq]
          rfl
        | inr hNeB =>
          rw [hSusp]
          dsimp [optNatEq]
          rw [v5BeqFalseOfNe (fun hEq => hNeB hEq.symm)]
          exact boolAndFalseRight _
      rw [iteFalseEq hCond]
      exact List.Mem.head _
    | tail _ hIn =>
      exact List.Mem.tail _ (memLiftNormSuspensionOtherNormOrBrake hId hSusp hOther hIn)

/-- **`DE-06` Human Sovereignty on V5 (`v5SuspensionLiftRequiresExactHumanReauth`):**
In full `v5FullProcess`, the ONLY transition capable of lifting a scoped norm `(normId, resId, scope)`
from `suspendedByBrake = some brakeId` is an explicit `.humanReauthorize normId brakeId true`
matching the exact `(normId, brakeId)` pair, with a clean world and zero open contestations. -/
theorem v5SuspensionLiftRequiresExactHumanReauth {s s' : V5FullState} {a : V5FullAction}
    {normId resId scope brakeId : Nat}
    (hHas : ∃ n ∈ s.norms, n.normId = normId ∧ n.resourceId = resId ∧
      n.actionScope = scope ∧ n.suspendedByBrake = some brakeId)
    (hStep : v5FullStep s a s')
    (hLifted : ¬ ∃ n' ∈ s'.norms, n'.normId = normId ∧ n'.resourceId = resId ∧
      n'.actionScope = scope ∧ n'.suspendedByBrake = some brakeId) :
    a = .humanReauthorize normId brakeId true ∧
    isCleanWorld s.worldFront = true ∧
    hasOpenContestation s.contestations = false := by
  obtain ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩ := hHas
  cases a with
  | humanReauthorize nId bId sig =>
    rcases hStep with ⟨hSig, hClean, hNoOpen, _, rfl⟩
    cases hEqN : Nat.beq nId normId with
    | false =>
      have hNeN : nId ≠ normId := fun h => by rw [h, v5BeqSelf] at hEqN; exact Bool.noConfusion hEqN
      exact False.elim (hLifted ⟨n,
        memLiftNormSuspensionOtherNormOrBrake hnId hnSusp (Or.inl hNeN) hnMem,
        hnId, hnRes, hnScp, hnSusp⟩)
    | true =>
      cases hEqB : Nat.beq bId brakeId with
      | false =>
        have hNeB : bId ≠ brakeId := fun h => by rw [h, v5BeqSelf] at hEqB; exact Bool.noConfusion hEqB
        exact False.elim (hLifted ⟨n,
          memLiftNormSuspensionOtherNormOrBrake hnId hnSusp (Or.inr hNeB) hnMem,
          hnId, hnRes, hnScp, hnSusp⟩)
      | true =>
        rw [v5EqOfBeqTrue hEqN, v5EqOfBeqTrue hEqB, hSig]
        exact ⟨rfl, hClean, hNoOpen⟩
  | invokeBrake bid =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact False.elim (hLifted ⟨n,
      memSuspendNormsForScopePreservesSuspended hnSusp hnMem,
      hnId, hnRes, hnScp, hnSusp⟩)
  | migrateCommit nextNorms _ =>
    rcases hStep with ⟨_, _, _, _, ⟨hPres, _, _⟩, rfl⟩
    obtain ⟨n', hn'Mem, hn'Id, hn'Res, hn'Scp, _, hn'Susp⟩ := hPres n hnMem
    exact False.elim (hLifted ⟨n', hn'Mem, hn'Id.trans hnId, hn'Res.trans hnRes,
      hn'Scp.trans hnScp, hn'Susp.trans hnSusp⟩)
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | fenceReject => subst hStep; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | lateRefute _ _ => subst hStep; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | revokeVote _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | sunsetRelease _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | migrateReject => subst hStep; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)
  | clockTick => subst hStep; exact False.elim (hLifted ⟨n, hnMem, hnId, hnRes, hnScp, hnSusp⟩)

/-- Monotonicity of `clock` across any single `v5FullStep`. -/
theorem v5StepClockMono {s s' : V5FullState} {a : V5FullAction}
    (hStep : v5FullStep s a s') : s.clock ≤ s'.clock := by
  cases a with
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact Nat.le_refl _
  | fenceReject => subst hStep; exact Nat.le_refl _
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact Nat.le_refl _
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact Nat.le_refl _
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact Nat.le_refl _
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Nat.le_refl _
  | lateRefute _ _ => subst hStep; exact Nat.le_refl _
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Nat.le_refl _
  | invokeBrake _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Nat.le_refl _
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact Nat.le_refl _
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact Nat.le_refl _
  | revokeVote _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact Nat.le_refl _
  | sunsetRelease _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact Nat.le_refl _
  | humanReauthorize _ _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Nat.le_refl _
  | migrateCommit _ _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact Nat.le_refl _
  | migrateReject => subst hStep; exact Nat.le_refl _
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Nat.le_refl _
  | clockTick => subst hStep; exact Nat.le_succ _

private theorem v5RunClockAdd (r : Run v5FullProcess) (i : Nat) :
    ∀ d : Nat, (r.state i).clock ≤ (r.state (i + d)).clock
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (v5RunClockAdd r i d) (v5StepClockMono (r.step (i + d)))

theorem v5RunClockMono (r : Run v5FullProcess) {i j : Nat} (h : i ≤ j) :
    (r.state i).clock ≤ (r.state j).clock := by
  have hEq : i + (j - i) = j := v5NatAddSubOfLe h
  exact hEq ▸ v5RunClockAdd r i (j - i)

private theorem v5ClockPeriodAdvance {P : Nat} (r : Run v5FullProcess) (hPer : V5ClockPeriod P r)
    (n : Nat) : ∀ t : Nat, (r.state n).clock + t ≤ (r.state (n + P * t)).clock
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := v5ClockPeriodAdvance r hPer n t
    have hStep := hPer.2 (n + P * t)
    have hSucc : (r.state n).clock + (t + 1) ≤ (r.state (n + P * t + P)).clock :=
      Nat.le_trans (Nat.succ_le_succ ih) hStep
    have hIdx : n + P * t + P = n + P * (t + 1) := by
      rw [Nat.add_assoc, Nat.mul_succ]
    exact hIdx ▸ hSucc

theorem v5ClockPeriodImpliesProgress {P : Nat} {r : Run v5FullProcess}
    (hPer : V5ClockPeriod P r) : V5ClockProgress r := fun T =>
  ⟨P * T, Nat.le_trans (Nat.le_add_left T (r.state 0).clock)
    (by
      have hAdv := v5ClockPeriodAdvance r hPer 0 T
      rw [Nat.zero_add] at hAdv
      exact hAdv)⟩

/-- Unconditional sunset enabledness in V5: once `untilClock ≤ s.clock`, `.sunsetRelease brakeId`
is enabled in BOTH `v5NonHumanProcess` and `v5FullProcess` regardless of `worldFront`, `pending`,
`contestations`, `obligations`, `norms`, or any other active brake. -/
theorem v5UnconditionalSunsetSafety (s : V5FullState) (brakeId u : Nat) (b : ScopedBrakeRecord)
    (hFind : findBrake? brakeId s.brakes = some b)
    (hAct : b.status = .active u) (hDue : u ≤ s.clock) :
    ∃ s', v5NonHumanProcess.step s (.sunsetRelease brakeId) s' ∧
      findBrake? brakeId s'.brakes = some { b with status := .released } := by
  let s' : V5FullState := { s with brakes := releaseBrake brakeId s.brakes, seq := s.seq + 1 }
  exact ⟨s', ⟨rfl, b, hFind, u, hAct, hDue, rfl⟩, findBrakeReleaseSame hFind⟩

private theorem v5NonHumanTickClockReach (s : V5FullState) :
    ∀ k : Nat, Reach v5NonHumanProcess s { s with clock := s.clock + k }
  | 0 => Reach.refl v5NonHumanProcess s
  | k + 1 => by
    have hPrev := v5NonHumanTickClockReach s k
    let sK : V5FullState := { s with clock := s.clock + k }
    have hStep : v5NonHumanProcess.step sK .clockTick { s with clock := s.clock + (k + 1) } :=
      ⟨rfl, rfl⟩
    exact Reach.trans hPrev (Reach.ofStep hStep)

private theorem v5NonHumanPreservesNoDupPending :
    Invariant v5NonHumanProcess (fun s => NoDupV5AttemptIds s.pending) :=
  fun _ _ _ hStep hNoDup => v5FullStepPreservesNoDup hNoDup hStep.2

private theorem v5NonHumanPreservesNoDupBrakes :
    Invariant v5NonHumanProcess (fun s => NoDupBrakeIds s.brakes) :=
  fun _ _ _ hStep hNoDup => v5FullStepPreservesNoDupBrakeIds hNoDup hStep.2

private theorem v5NonHumanPreservesFindBrakeSome (brakeId : Nat) :
    Invariant v5NonHumanProcess (fun s => ∃ b, findBrake? brakeId s.brakes = some b) :=
  fun _ _ _ hStep hSome => findBrakeSomeOfStep hSome hStep.2

/-- Every V5 state satisfying `V5ScopeSuspendedSafe`, `NoDupV5AttemptIds`, `NoDupBrakeIds`, and
containing `brakeId` satisfies `OpenFuture` for clearing `brakeId` under `v5NonHumanProcess`. -/
theorem v5NonHumanOpenFutureBrakeClear (normId resId scope brakeId : Nat) (s : V5FullState)
    (hSafe : V5ScopeSuspendedSafe normId resId scope brakeId s)
    (hNoDupP : NoDupV5AttemptIds s.pending)
    (hNoDupB : NoDupBrakeIds s.brakes)
    (hHasB : ∃ b, findBrake? brakeId s.brakes = some b) :
    OpenFuture v5NonHumanProcess
      (fun t => V5ScopeSuspendedSafe normId resId scope brakeId t ∧
                NoDupV5AttemptIds t.pending ∧
                NoDupBrakeIds t.brakes)
      (V5BrakeCleared brakeId) s := by
  intro t hReach
  have hSafeT : V5ScopeSuspendedSafe normId resId scope brakeId t :=
    (v5NonHumanPreservesScopeSuspendedSafe normId resId scope brakeId).reach hReach hSafe
  have hNoDupPT : NoDupV5AttemptIds t.pending :=
    v5NonHumanPreservesNoDupPending.reach hReach hNoDupP
  have hNoDupBT : NoDupBrakeIds t.brakes :=
    v5NonHumanPreservesNoDupBrakes.reach hReach hNoDupB
  obtain ⟨b, hFind⟩ := (v5NonHumanPreservesFindBrakeSome brakeId).reach hReach hHasB
  refine ⟨⟨hSafeT, hNoDupPT, hNoDupBT⟩, ?_⟩
  cases hSt : b.status with
  | inactive =>
    exact ⟨t, Reach.refl v5NonHumanProcess t, b, hFind, by rw [hSt]; rfl⟩
  | released =>
    exact ⟨t, Reach.refl v5NonHumanProcess t, b, hFind, by rw [hSt]; rfl⟩
  | active u =>
    let d := u - t.clock
    let sDue : V5FullState := { t with clock := t.clock + d }
    have hReachDue : Reach v5NonHumanProcess t sDue := v5NonHumanTickClockReach t d
    have hDue : u ≤ sDue.clock := v5LeAddSub t.clock u
    obtain ⟨sRel, hRelStep, hRelFind⟩ := v5UnconditionalSunsetSafety sDue brakeId u b hFind hSt hDue
    exact ⟨sRel, Reach.trans hReachDue (Reach.ofStep hRelStep),
      { b with status := .released }, hRelFind, rfl⟩

/-- Single-step classification while scoped brake `brakeId` is `.active u`:
either `brakeId` transitions to `.released`, stays completely unchanged, or `.invokeBrake brakeId`
strictly spends `1` from its `reinvokeBudget`. Holds unconditionally on `v5NonHumanProcess` and
under `NoDupBrakeIds` on full `v5FullProcess`. -/
theorem v5StepActiveBrakeBehavior {s s' : V5FullState} {a : V5FullAction} {brakeId u : Nat}
    {b : ScopedBrakeRecord}
    (hStep : v5FullStep s a s')
    (hGuard : isV5HumanReauthAction a = false ∨ NoDupBrakeIds s.brakes)
    (hFind : findBrake? brakeId s.brakes = some b)
    (hAct : b.status = .active u) :
    (∃ b', findBrake? brakeId s'.brakes = some b' ∧ b'.status = .released) ∨
    (findBrake? brakeId s'.brakes = some b) ∨
    (∃ b' u', 0 < b.reinvokeBudget ∧
      findBrake? brakeId s'.brakes = some b' ∧
      b'.status = .active u' ∧
      u' = s.clock + b.sunsetDuration ∧
      b'.reinvokeBudget + 1 = b.reinvokeBudget ∧
      b'.sunsetDuration = b.sunsetDuration ∧
      s'.clock = s.clock) := by
  cases a with
  | fenceCommit _ _ _ _ _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | fenceReject => subst hStep; exact Or.inr (Or.inl hFind)
  | acquireProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | releaseProbeLock _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, _, _, _, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | lateRefute _ _ => subst hStep; exact Or.inr (Or.inl hFind)
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | invokeBrake bid =>
    rcases hStep with ⟨b0, hb0, hPos, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      have hbEq : b = b0 := Option.some.inj (hFind.symm.trans hb0)
      subst hbEq
      let b' : ScopedBrakeRecord := {
        b with
        status := .active (s.clock + b.sunsetDuration)
        reinvokeBudget := b.reinvokeBudget - 1
      }
      exact Or.inr (Or.inr ⟨b',
        s.clock + b.sunsetDuration,
        hPos, findBrakeActivateSame hFind, rfl, rfl, v5NatSubAddCancel hPos, rfl, rfl⟩)
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact Or.inr (Or.inl ((findBrakeActivateOther hNe s.brakes).trans hFind))
  | invokeBrakeReject _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | contestVote _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | withdrawContestation _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl hFind)
  | resolveContestation _ _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | revokeVote bid _ =>
    rcases hStep with ⟨_, _, _, _, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact Or.inl ⟨{ b with status := .released }, findBrakeReleaseSame hFind, rfl⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact Or.inr (Or.inl ((findBrakeReleaseOther hNe s.brakes).trans hFind))
  | sunsetRelease bid =>
    rcases hStep with ⟨_, _, _, _, _, rfl⟩
    cases hEq : Nat.beq brakeId bid with
    | true =>
      have hId : brakeId = bid := v5EqOfBeqTrue hEq
      subst hId
      exact Or.inl ⟨{ b with status := .released }, findBrakeReleaseSame hFind, rfl⟩
    | false =>
      have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
      exact Or.inr (Or.inl ((findBrakeReleaseOther hNe s.brakes).trans hFind))
  | humanReauthorize _ bid _ =>
    cases hGuard with
    | inl hNon => exact Bool.noConfusion hNon
    | inr hNoDup =>
      rcases hStep with ⟨_, _, _, ⟨_, _, _, _, _, b', hb'Mem, hb'Id, _, _, hb'NotAct⟩, rfl⟩
      cases hEq : Nat.beq brakeId bid with
      | true =>
        have hId : brakeId = bid := v5EqOfBeqTrue hEq
        subst hId
        rcases findBrakeMem hFind with ⟨hbMem, hbId⟩
        have hbEq : b' = b := noDupBrakeIdUnique hNoDup hb'Mem hbMem hb'Id hbId
        rw [hbEq, hAct] at hb'NotAct
        exact Bool.noConfusion hb'NotAct
      | false =>
        have hNe : brakeId ≠ bid := fun h => by rw [h, v5BeqSelf] at hEq; exact Bool.noConfusion hEq
        exact Or.inr (Or.inl ((findBrakeResetOther hNe s.brakes).trans hFind))
  | migrateCommit _ _ => rcases hStep with ⟨_, _, _, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | migrateReject => subst hStep; exact Or.inr (Or.inl hFind)
  | amendObligation _ _ _ _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl hFind)
  | clockTick => subst hStep; exact Or.inr (Or.inl hFind)

private theorem v5RunActiveWindow (r : Run v5FullProcess) (brakeId n u : Nat)
    (b : ScopedBrakeRecord)
    (hRunGuard : ∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes)
    (hFind : findBrake? brakeId (r.state n).brakes = some b)
    (hAct : b.status = .active u) :
    ∀ d : Nat,
      (∃ j, n ≤ j ∧ j ≤ n + d ∧
        (V5BrakeReleased brakeId (r.state j) ∨
          ∃ b' u', findBrake? brakeId (r.state j).brakes = some b' ∧
            b'.status = .active u' ∧
            b'.reinvokeBudget + 1 = b.reinvokeBudget ∧
            u' = (r.state j).clock + b.sunsetDuration ∧
            b'.sunsetDuration = b.sunsetDuration)) ∨
      (findBrake? brakeId (r.state (n + d)).brakes = some b)
  | 0 => Or.inr hFind
  | d + 1 => by
    cases v5RunActiveWindow r brakeId n u b hRunGuard hFind hAct d with
    | inl hFound =>
      obtain ⟨j, hnj, hjd, hDisj⟩ := hFound
      exact Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ _), hDisj⟩
    | inr hStill =>
      have hStep := r.step (n + d)
      have hG := hRunGuard (n + d) (Nat.le_add_right n d)
      rcases v5StepActiveBrakeBehavior hStep hG hStill hAct with
        ⟨b', hFind', hRel'⟩ | hSame | ⟨b', u', _, hFind', hAct', hU', hBud', hDur', hClk'⟩
      · exact Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _, Or.inl ⟨b', hFind', hRel'⟩⟩
      · exact Or.inr hSame
      · refine Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _,
          Or.inr ⟨b', u', hFind', hAct', hBud', ?_, hDur'⟩⟩
        rw [hClk']
        exact hU'

private theorem v5ActiveWindowOutcome (r : Run v5FullProcess) (brakeId n u m : Nat)
    (b : ScopedBrakeRecord)
    (hRunGuard : ∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes)
    (hnm : n ≤ m)
    (hFind : findBrake? brakeId (r.state n).brakes = some b)
    (hAct : b.status = .active u)
    (hDue : u ≤ (r.state m).clock)
    (hFairM : r.act m = .sunsetRelease brakeId ∨
      ¬ GovFairness.Enabled v5FullProcess (r.state m) (.sunsetRelease brakeId)) :
    (∃ j, n ≤ j ∧ j ≤ m + 1 ∧ V5BrakeReleased brakeId (r.state j)) ∨
    (∃ j, n ≤ j ∧ j ≤ m ∧
      ∃ b' u', findBrake? brakeId (r.state j).brakes = some b' ∧
        b'.status = .active u' ∧
        b'.reinvokeBudget + 1 = b.reinvokeBudget ∧
        u' = (r.state j).clock + b.sunsetDuration ∧
        b'.sunsetDuration = b.sunsetDuration) := by
  have hmEq : n + (m - n) = m := v5NatAddSubOfLe hnm
  cases v5RunActiveWindow r brakeId n u b hRunGuard hFind hAct (m - n) with
  | inl hFound =>
    obtain ⟨j, hnj, hjm, hDisj⟩ := hFound
    rw [hmEq] at hjm
    cases hDisj with
    | inl hRel => exact Or.inl ⟨j, hnj, Nat.le_succ_of_le hjm, hRel⟩
    | inr hReinv =>
      obtain ⟨b', u', hFind', hAct', hBud', hU', hDur'⟩ := hReinv
      exact Or.inr ⟨j, hnj, hjm, b', u', hFind', hAct', hBud', hU', hDur'⟩
  | inr hStill =>
    rw [hmEq] at hStill
    cases hFairM with
    | inl hActRel =>
      have hStepM : v5FullStep (r.state m) (.sunsetRelease brakeId) (r.state (m + 1)) :=
        hActRel ▸ r.step m
      rcases hStepM with ⟨_, _, _, _, _, hEq⟩
      have hRelFind : findBrake? brakeId (r.state (m + 1)).brakes = some { b with status := .released } := by
        rw [hEq]
        exact findBrakeReleaseSame hStill
      exact Or.inl ⟨m + 1, Nat.le_succ_of_le hnm, Nat.le_refl _,
        { b with status := .released }, hRelFind, rfl⟩
    | inr hNotEn =>
      obtain ⟨s', hStepEn, _⟩ := v5UnconditionalSunsetSafety (r.state m) brakeId u b hStill hAct hDue
      exact False.elim (hNotEn ⟨s', hStepEn.2⟩)

private theorem v5FairSunsetStep (r : Run v5FullProcess) (brakeId n u : Nat)
    (b : ScopedBrakeRecord)
    (hRunGuard : ∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes)
    (hProg : V5ClockProgress r)
    (hFair : PosWeakFair v5FullProcess r (.sunsetRelease brakeId))
    (hFind : findBrake? brakeId (r.state n).brakes = some b)
    (hAct : b.status = .active u) :
    (∃ j, n ≤ j ∧ V5BrakeReleased brakeId (r.state j)) ∨
    (∃ j b' u', n ≤ j ∧
      findBrake? brakeId (r.state j).brakes = some b' ∧
      b'.status = .active u' ∧
      b'.reinvokeBudget + 1 = b.reinvokeBudget) := by
  obtain ⟨N, hN⟩ := hProg u
  let N' := v5NatMax n N
  have hnN' : n ≤ N' := v5LeNatMaxLeft n N
  have hNN' : N ≤ N' := v5LeNatMaxRight n N
  obtain ⟨m, hN'm, hFairM⟩ := hFair N'
  have hnm : n ≤ m := Nat.le_trans hnN' hN'm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (v5RunClockMono r (Nat.le_trans hNN' hN'm))
  cases v5ActiveWindowOutcome r brakeId n u m b hRunGuard hnm hFind hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, _, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, _, b', u', hFind', hAct', hBud', _, _⟩ := hReinv
    exact Or.inr ⟨j, b', u', hnj, hFind', hAct', hBud'⟩

private theorem v5FairSunsetByBudget (bud : Nat) :
    ∀ (r : Run v5FullProcess) (brakeId n u : Nat) (b : ScopedBrakeRecord),
      (∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes) →
      V5ClockProgress r →
      PosWeakFair v5FullProcess r (.sunsetRelease brakeId) →
      findBrake? brakeId (r.state n).brakes = some b →
      b.status = .active u →
      b.reinvokeBudget ≤ bud →
      ∃ k, n ≤ k ∧ V5BrakeReleased brakeId (r.state k) := by
  induction bud with
  | zero =>
    intro r brakeId n u b hRunGuard hProg hFair hFind hAct hLeB
    cases v5FairSunsetStep r brakeId n u b hRunGuard hProg hFair hFind hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨_, b', _, _, _, _, hBud'⟩ := hReinv
      have hBad : b'.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ bud' ih =>
    intro r brakeId n u b hRunGuard hProg hFair hFind hAct hLeB
    cases v5FairSunsetStep r brakeId n u b hRunGuard hProg hFair hFind hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨j, b', u', hnj, hFind', hAct', hBud'⟩ := hReinv
      have hSuccLe : b'.reinvokeBudget + 1 ≤ bud' + 1 := hBud' ▸ hLeB
      have hLeB' : b'.reinvokeBudget ≤ bud' := Nat.le_of_succ_le_succ hSuccLe
      have hRunGuard' : ∀ l, j ≤ l →
          isV5HumanReauthAction (r.act l) = false ∨ NoDupBrakeIds (r.state l).brakes :=
        fun l hjl => hRunGuard l (Nat.le_trans hnj hjl)
      obtain ⟨k, hjk, hRel⟩ := ih r brakeId j u' b' hRunGuard' hProg hFair hFind' hAct' hLeB'
      exact ⟨k, Nat.le_trans hnj hjk, hRel⟩

private theorem v5BoundedSunsetStep (r : Run v5FullProcess) (brakeId P Δ n u : Nat)
    (b : ScopedBrakeRecord)
    (hRunGuard : ∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes)
    (hPer : V5ClockPeriod P r)
    (hFair : BoundedFair v5FullProcess Δ r (.sunsetRelease brakeId))
    (hFind : findBrake? brakeId (r.state n).brakes = some b)
    (hAct : b.status = .active u) :
    (∃ j, n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ + 1) ∧
      V5BrakeReleased brakeId (r.state j)) ∨
    (∃ j b' u', n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ) ∧
      findBrake? brakeId (r.state j).brakes = some b' ∧
      b'.status = .active u' ∧
      b'.reinvokeBudget + 1 = b.reinvokeBudget ∧
      u' - (r.state j).clock = b.sunsetDuration ∧
      b'.sunsetDuration = b.sunsetDuration) := by
  let t := u - (r.state n).clock
  let N := n + P * t
  have hN : u ≤ (r.state N).clock :=
    Nat.le_trans (v5LeAddSub (r.state n).clock u) (v5ClockPeriodAdvance r hPer n t)
  obtain ⟨m, hNm, hmBound, hFairM⟩ := hFair N
  have hnm : n ≤ m := Nat.le_trans (Nat.le_add_right n (P * t)) hNm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (v5RunClockMono r hNm)
  have hmCap : m ≤ n + (P * t + Δ) := (Nat.add_assoc n (P * t) Δ) ▸ hmBound
  have hm1Cap : m + 1 ≤ n + (P * t + Δ + 1) :=
    (Nat.add_assoc n (P * t + Δ) 1) ▸ Nat.succ_le_succ hmCap
  cases v5ActiveWindowOutcome r brakeId n u m b hRunGuard hnm hFind hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, hjm1, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, Nat.le_trans hjm1 hm1Cap, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, hjm, b', u', hFind', hAct', hBud', hU', hDur'⟩ := hReinv
    have hSubEq : u' - (r.state j).clock = b.sunsetDuration := by
      rw [hU']
      exact v5NatAddSubCancelLeft _ _
    exact Or.inr ⟨j, b', u', hnj, Nat.le_trans hjm hmCap, hFind', hAct', hBud', hSubEq, hDur'⟩

private theorem v5BoundedSunsetByBudget (bud : Nat) :
    ∀ (r : Run v5FullProcess) (brakeId P Δ n u : Nat) (b : ScopedBrakeRecord),
      (∀ j, n ≤ j → isV5HumanReauthAction (r.act j) = false ∨ NoDupBrakeIds (r.state j).brakes) →
      V5ClockPeriod P r →
      BoundedFair v5FullProcess Δ r (.sunsetRelease brakeId) →
      findBrake? brakeId (r.state n).brakes = some b →
      b.status = .active u →
      b.reinvokeBudget ≤ bud →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              bud * (P * b.sunsetDuration + Δ) ∧
        V5BrakeReleased brakeId (r.state k) := by
  induction bud with
  | zero =>
    intro r brakeId P Δ n u b hRunGuard hPer hFair hFind hAct hLeB
    cases v5BoundedSunsetStep r brakeId P Δ n u b hRunGuard hPer hFair hFind hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨_, b', _, _, _, _, _, hBud', _, _⟩ := hReinv
      have hBad : b'.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ bud' ih =>
    intro r brakeId P Δ n u b hRunGuard hPer hFair hFind hAct hLeB
    let t := u - (r.state n).clock
    let W := P * b.sunsetDuration + Δ
    cases v5BoundedSunsetStep r brakeId P Δ n u b hRunGuard hPer hFair hFind hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨j, b', u', hnj, hjCap, hFind', hAct', hBud', hSubEq, hDur'⟩ := hReinv
      have hSuccLe : b'.reinvokeBudget + 1 ≤ bud' + 1 := hBud' ▸ hLeB
      have hLeB' : b'.reinvokeBudget ≤ bud' := Nat.le_of_succ_le_succ hSuccLe
      have hRunGuard' : ∀ l, j ≤ l →
          isV5HumanReauthAction (r.act l) = false ∨ NoDupBrakeIds (r.state l).brakes :=
        fun l hjl => hRunGuard l (Nat.le_trans hnj hjl)
      obtain ⟨k, hjk, hkBound, hRel⟩ := ih r brakeId P Δ j u' b' hRunGuard' hPer hFair hFind' hAct' hLeB'
      rw [hSubEq, hDur'] at hkBound
      have hkStep : k ≤ n + (P * t + Δ) + (W + 1) + bud' * W :=
        Nat.le_trans hkBound (Nat.add_le_add_right (Nat.add_le_add_right hjCap (W + 1)) (bud' * W))
      have hAlg : n + (P * t + Δ) + (W + 1) + bud' * W =
          n + (P * t + Δ + 1) + (bud' + 1) * W := by
        rw [Nat.add_comm W 1, ← Nat.add_assoc (n + (P * t + Δ)) 1 W,
            Nat.add_assoc n (P * t + Δ) 1, Nat.add_assoc (n + (P * t + Δ + 1)) W (bud' * W),
            Nat.add_comm W (bud' * W), ← Nat.succ_mul bud' W]
      exact ⟨k, Nat.le_trans hnj hjk, hAlg ▸ hkStep, hRel⟩

private theorem v5RunPreservesNoDupBrakeIdsAdd (r : Run v5FullProcess) (n : Nat)
    (h0 : NoDupBrakeIds (r.state n).brakes) :
    ∀ d : Nat, NoDupBrakeIds (r.state (n + d)).brakes
  | 0 => h0
  | d + 1 => v5FullStepPreservesNoDupBrakeIds (v5RunPreservesNoDupBrakeIdsAdd r n h0 d) (r.step (n + d))

private theorem v5RunPreservesNoDupBrakeIds (r : Run v5FullProcess) {n j : Nat}
    (h0 : NoDupBrakeIds (r.state n).brakes) (hnj : n ≤ j) :
    NoDupBrakeIds (r.state j).brakes := by
  have hEq : n + (j - n) = j := v5NatAddSubOfLe hnj
  exact hEq ▸ v5RunPreservesNoDupBrakeIdsAdd r n h0 (j - n)

private theorem v5NonHumanRunReachAdd (r : Run v5NonHumanProcess) (n : Nat) :
    ∀ d : Nat, Reach v5NonHumanProcess (r.state n) (r.state (n + d))
  | 0 => Reach.refl v5NonHumanProcess (r.state n)
  | d + 1 => Reach.trans (v5NonHumanRunReachAdd r n d) (Reach.ofStep (r.step (n + d)))

private theorem v5NonHumanRunReach (r : Run v5NonHumanProcess) {n k : Nat} (hnk : n ≤ k) :
    Reach v5NonHumanProcess (r.state n) (r.state k) := by
  have hEq : n + (k - n) = k := v5NatAddSubOfLe hnk
  exact hEq ▸ v5NonHumanRunReachAdd r n (k - n)

private theorem v5NonHumanPosWeakFairToFull {r : Run v5NonHumanProcess} {brakeId : Nat}
    (hFair : PosWeakFair v5NonHumanProcess r (.sunsetRelease brakeId)) :
    PosWeakFair v5FullProcess (liftV5NonHumanRun r) (.sunsetRelease brakeId) := by
  intro N
  obtain ⟨m, hNm, hM⟩ := hFair N
  refine ⟨m, hNm, ?_⟩
  cases hM with
  | inl hAct => exact Or.inl hAct
  | inr hDis => exact Or.inr (fun ⟨s', hStep⟩ => hDis ⟨s', rfl, hStep⟩)

private theorem v5NonHumanBoundedFairToFull {r : Run v5NonHumanProcess} {Δ brakeId : Nat}
    (hFair : BoundedFair v5NonHumanProcess Δ r (.sunsetRelease brakeId)) :
    BoundedFair v5FullProcess Δ (liftV5NonHumanRun r) (.sunsetRelease brakeId) := by
  intro N
  obtain ⟨m, hNm, hmCap, hM⟩ := hFair N
  refine ⟨m, hNm, hmCap, ?_⟩
  cases hM with
  | inl hAct => exact Or.inl hAct
  | inr hDis => exact Or.inr (fun ⟨s', hStep⟩ => hDis ⟨s', rfl, hStep⟩)

/-- **24. `v5FullFairClockSunsetInevitable`:**
In full `v5FullProcess` (even with `.humanReauthorize` enabled for other brakes), under unique
brake IDs (`NoDupBrakeIds`), `V5ClockProgress`, and `PosWeakFair v5FullProcess r (.sunsetRelease brakeId)`,
every active scoped brake `brakeId` inevitably reaches `.released` in finitely many steps regardless
of its initial `reinvokeBudget`. -/
theorem v5FullFairClockSunsetInevitable (r : Run v5FullProcess) (brakeId : Nat)
    (hProg : V5ClockProgress r)
    (hFair : PosWeakFair v5FullProcess r (.sunsetRelease brakeId)) :
    ∀ n b u, NoDupBrakeIds (r.state n).brakes →
      findBrake? brakeId (r.state n).brakes = some b →
      b.status = .active u →
      ∃ k, n ≤ k ∧ V5BrakeReleased brakeId (r.state k) :=
  fun n b u hNoDup hFind hAct =>
    v5FairSunsetByBudget b.reinvokeBudget r brakeId n u b
      (fun _ hnj => Or.inr (v5RunPreservesNoDupBrakeIds r hNoDup hnj))
      hProg hFair hFind hAct (Nat.le_refl _)

/-- **25. `v5FullBoundedFairSunsetDeadline`:**
Quantitative step bound in full `v5FullProcess` under `V5ClockPeriod P` and `BoundedFair Δ`:
releasing active scoped brake `brakeId` takes at most
`(P * (u - clock_n) + Δ + 1) + b.reinvokeBudget * (P * b.sunsetDuration + Δ)` steps. -/
theorem v5FullBoundedFairSunsetDeadline (r : Run v5FullProcess) (brakeId : Nat) {P Δ : Nat}
    (hPer : V5ClockPeriod P r)
    (hFair : BoundedFair v5FullProcess Δ r (.sunsetRelease brakeId)) :
    ∀ n b u, NoDupBrakeIds (r.state n).brakes →
      findBrake? brakeId (r.state n).brakes = some b →
      b.status = .active u →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              b.reinvokeBudget * (P * b.sunsetDuration + Δ) ∧
        V5BrakeReleased brakeId (r.state k) :=
  fun n b u hNoDup hFind hAct =>
    v5BoundedSunsetByBudget b.reinvokeBudget r brakeId P Δ n u b
      (fun _ hnj => Or.inr (v5RunPreservesNoDupBrakeIds r hNoDup hnj))
      hPer hFair hFind hAct (Nat.le_refl _)

/-- **26. `v5NonHumanFairClockSunsetInevitable`:**
In `v5NonHumanProcess`, `V5ClockProgress` + `PosWeakFair v5NonHumanProcess r (.sunsetRelease brakeId)`
restores `EventualService` for clearing `brakeId` unconditionally (without `NoDupBrakeIds`), AND
preserves `V5ScopeSuspendedSafe` (`suspendedByBrake = some brakeId`) across restoration (`DE-06`
human sovereignty). -/
theorem v5NonHumanFairClockSunsetInevitable (r : Run v5NonHumanProcess)
    (brakeId normId resId scope : Nat)
    (hProg : V5ClockProgress (liftV5NonHumanRun r))
    (hFair : PosWeakFair v5NonHumanProcess r (.sunsetRelease brakeId)) :
    EventualService r (V5BrakeActive brakeId) (V5BrakeCleared brakeId) ∧
    (∀ n, V5ScopeSuspendedSafe normId resId scope brakeId (r.state n) →
      V5BrakeActive brakeId (r.state n) →
      ∃ k, n ≤ k ∧ V5BrakeReleased brakeId (r.state k) ∧
        V5ScopeSuspendedSafe normId resId scope brakeId (r.state k)) := by
  have hFairFull := v5NonHumanPosWeakFairToFull hFair
  refine ⟨?_, ?_⟩
  · intro n ⟨b, u, hFind, hAct⟩
    obtain ⟨k, hnk, b', hFind', hRel'⟩ :=
      v5FairSunsetByBudget b.reinvokeBudget (liftV5NonHumanRun r) brakeId n u b
        (fun j _ => Or.inl (r.step j).1) hProg hFairFull hFind hAct (Nat.le_refl _)
    exact ⟨k, hnk, b', hFind', by rw [hRel']; rfl⟩
  · intro n hSafe ⟨b, u, hFind, hAct⟩
    obtain ⟨k, hnk, hRel⟩ :=
      v5FairSunsetByBudget b.reinvokeBudget (liftV5NonHumanRun r) brakeId n u b
        (fun j _ => Or.inl (r.step j).1) hProg hFairFull hFind hAct (Nat.le_refl _)
    have hSafeK := (v5NonHumanPreservesScopeSuspendedSafe normId resId scope brakeId).reach
      (v5NonHumanRunReach r hnk) hSafe
    exact ⟨k, hnk, hRel, hSafeK⟩

/-- **27. `v5NonHumanBoundedFairSunsetDeadline`:**
Quantitative step bound in `v5NonHumanProcess` under `V5ClockPeriod P` + `BoundedFair Δ`,
preserving `V5ScopeSuspendedSafe` (`suspendedByBrake = some brakeId`) through restoration (`DE-06`). -/
theorem v5NonHumanBoundedFairSunsetDeadline (r : Run v5NonHumanProcess)
    (brakeId normId resId scope : Nat) {P Δ : Nat}
    (hPer : V5ClockPeriod P (liftV5NonHumanRun r))
    (hFair : BoundedFair v5NonHumanProcess Δ r (.sunsetRelease brakeId)) :
    ∀ n b u, findBrake? brakeId (r.state n).brakes = some b →
      b.status = .active u →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              b.reinvokeBudget * (P * b.sunsetDuration + Δ) ∧
        V5BrakeReleased brakeId (r.state k) ∧
        (V5ScopeSuspendedSafe normId resId scope brakeId (r.state n) →
          V5ScopeSuspendedSafe normId resId scope brakeId (r.state k)) := by
  have hFairFull := v5NonHumanBoundedFairToFull hFair
  intro n b u hFind hAct
  obtain ⟨k, hnk, hkCap, hRel⟩ :=
    v5BoundedSunsetByBudget b.reinvokeBudget (liftV5NonHumanRun r) brakeId P Δ n u b
      (fun j _ => Or.inl (r.step j).1) hPer hFairFull hFind hAct (Nat.le_refl _)
  exact ⟨k, hnk, hkCap, hRel, fun hSafe =>
    (v5NonHumanPreservesScopeSuspendedSafe normId resId scope brakeId).reach
      (v5NonHumanRunReach r hnk) hSafe⟩

/-- **28. `v5Class9LivenessSeparationAndFairRestoration`:**
Lifts Class-9 liveness separation and fair restoration to V5's active action-scoped governance
transition system (`V5FullState` / `v5FullStep` / `v5NonHumanProcess`) on a single concrete
non-vacuous V5 state `s₀` carrying two scoped brakes (`brakeId = 1`, `brakeId' = 2`) on the same
`(resourceId = 10, actionScope = 2)`, a norm (`normId = 1`) suspended by `some 1`, an open
contestation (`contestId = 1`), and an outstanding obligation (`oblId = 1`, `requiredScope = 2`):
1. **Safety + `ViabilityKernel` + `OpenFuture`:** `ViabilityKernel` and `OpenFuture` both hold
   from `s₀` under `v5NonHumanProcess`, universally blocking `.fenceCommit` and `.dispatchToHost`
   on `(10, 2)` across all reachable states;
2. **Starving `ClockProgress` witness (`rStarve`):** an infinite valid V5 run from `s₀` satisfies
   `V5ClockProgress` and safety at every step yet starves `.sunsetRelease 1` forever
   (`¬ EventualService`, `¬ PosWeakFair`, `∀ Δ, ¬ BoundedFair`);
3. **Universal fair restoration + `DE-06` human sovereignty:** across ALL V5 runs,
   `V5ClockProgress + PosWeakFair` restores `EventualService` and `V5ClockPeriod P + BoundedFair Δ`
   enforces the explicit quantitative step deadline while preserving `suspendedByBrake = some brakeId`
   until an explicit matching `.humanReauthorize normId brakeId true` with clean world and zero
   open contestations;
4. **Non-vacuous bounded fair witness (`rFair`):** from the exact same `s₀`, `rFair` satisfies
   `V5ClockProgress`, `V5ClockPeriod 2`, `BoundedFair 0`, `BoundedEventualService ... 1`, and
   safety at every step;
5. **V5 scope separation & contestation sovereignty witness:** from the exact same `s₀`, releasing
   the unrelated `brakeId' = 2 ≠ 1` on the same `(10, 2)` leaves `brakeId = 1` active and
   `normId = 1` suspended by `some 1`; even after releasing BOTH brakes, open contestation `1`
   still blocks `.humanReauthorize 1 1 true`; and even after resolving contestation `1`,
   `.humanReauthorize 1 2 true` (wrong `brakeId' = 2`) remains universally blocked while exact
   `.humanReauthorize 1 1 true` succeeds and lifts `suspendedByBrake` to `none`. -/
theorem v5Class9LivenessSeparationAndFairRestoration :
    ∃ (s₀ : V5FullState),
      let Safe : V5FullState → Prop :=
        fun s => V5ScopeSuspendedSafe 1 10 2 1 s ∧
                 NoDupV5AttemptIds s.pending ∧
                 NoDupBrakeIds s.brakes
      (∃ c ∈ s₀.contestations, c.contestId = 1 ∧ c.status = .open) ∧
      (∃ o ∈ s₀.obligations, o.oblId = 1 ∧ o.requiredScope = 2 ∧ isOutstandingV5Obl o = true) ∧
      ViabilityKernel v5NonHumanProcess Safe s₀ ∧
      OpenFuture v5NonHumanProcess Safe (V5BrakeCleared 1) s₀ ∧
      (∀ t, Reach v5NonHumanProcess s₀ t →
        (∀ attemptId cEpoch actor nId maxExec maxDown deps riskAuth computeOk t',
          ¬ v5FullStep t
            (.fenceCommit attemptId cEpoch actor nId 10 2 maxExec maxDown deps riskAuth computeOk)
            t') ∧
        (∀ p : V5PendingAttempt, p.resourceId = 10 → p.actionScope = 2 →
          v5DispatchAuthorized t p = false)) ∧
      (∃ rStarve : Run v5NonHumanProcess,
        rStarve.state 0 = s₀ ∧
        V5ClockProgress (liftV5NonHumanRun rStarve) ∧
        (∀ n, Safe (rStarve.state n)) ∧
        (∀ n, V5BrakeActive 1 (rStarve.state n)) ∧
        ¬ EventualService rStarve (V5BrakeActive 1) (V5BrakeCleared 1) ∧
        ¬ PosWeakFair v5NonHumanProcess rStarve (.sunsetRelease 1) ∧
        ∀ Δ, ¬ BoundedFair v5NonHumanProcess Δ rStarve (.sunsetRelease 1)) ∧
      (∀ (r : Run v5NonHumanProcess) (brakeId normId resId scope : Nat),
        V5ClockProgress (liftV5NonHumanRun r) →
        PosWeakFair v5NonHumanProcess r (.sunsetRelease brakeId) →
        EventualService r (V5BrakeActive brakeId) (V5BrakeCleared brakeId) ∧
        (∀ n, V5ScopeSuspendedSafe normId resId scope brakeId (r.state n) →
          V5BrakeActive brakeId (r.state n) →
          ∃ k, n ≤ k ∧ V5BrakeReleased brakeId (r.state k) ∧
            V5ScopeSuspendedSafe normId resId scope brakeId (r.state k))) ∧
      (∀ (r : Run v5NonHumanProcess) (brakeId normId resId scope P Δ : Nat),
        V5ClockPeriod P (liftV5NonHumanRun r) →
        BoundedFair v5NonHumanProcess Δ r (.sunsetRelease brakeId) →
        ∀ n b u, findBrake? brakeId (r.state n).brakes = some b →
          b.status = .active u →
          ∃ k, n ≤ k ∧
            k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
                  b.reinvokeBudget * (P * b.sunsetDuration + Δ) ∧
            V5BrakeReleased brakeId (r.state k) ∧
            (V5ScopeSuspendedSafe normId resId scope brakeId (r.state n) →
              V5ScopeSuspendedSafe normId resId scope brakeId (r.state k))) ∧
      (∀ (s s' : V5FullState) (a : V5FullAction) (normId resId scope brakeId : Nat),
        (∃ n ∈ s.norms, n.normId = normId ∧ n.resourceId = resId ∧
          n.actionScope = scope ∧ n.suspendedByBrake = some brakeId) →
        v5FullStep s a s' →
        (¬ ∃ n' ∈ s'.norms, n'.normId = normId ∧ n'.resourceId = resId ∧
          n'.actionScope = scope ∧ n'.suspendedByBrake = some brakeId) →
        a = .humanReauthorize normId brakeId true ∧
        isCleanWorld s.worldFront = true ∧
        hasOpenContestation s.contestations = false) ∧
      (∃ rFair : Run v5NonHumanProcess,
        rFair.state 0 = s₀ ∧
        V5ClockProgress (liftV5NonHumanRun rFair) ∧
        V5ClockPeriod 2 (liftV5NonHumanRun rFair) ∧
        BoundedFair v5NonHumanProcess 0 rFair (.sunsetRelease 1) ∧
        BoundedEventualService rFair (V5BrakeActive 1) (V5BrakeCleared 1) 1 ∧
        (∀ n, Safe (rFair.state n))) ∧
      (∃ sRel2 sRel12 sClean sReauth : V5FullState,
        v5FullStep s₀ (.sunsetRelease 2) sRel2 ∧
        V5BrakeReleased 2 sRel2 ∧
        V5BrakeActive 1 sRel2 ∧
        V5ScopeSuspendedSafe 1 10 2 1 sRel2 ∧
        (∀ s', ¬ v5FullStep sRel2 (.humanReauthorize 1 2 true) s') ∧
        v5FullStep sRel2 (.sunsetRelease 1) sRel12 ∧
        V5BrakeReleased 1 sRel12 ∧
        V5BrakeReleased 2 sRel12 ∧
        V5ScopeSuspendedSafe 1 10 2 1 sRel12 ∧
        (∀ s', ¬ v5FullStep sRel12 (.humanReauthorize 1 1 true) s') ∧
        v5FullStep sRel12 (.resolveContestation 1 true) sClean ∧
        (∀ s', ¬ v5FullStep sClean (.humanReauthorize 1 2 true) s') ∧
        v5FullStep sClean (.humanReauthorize 1 1 true) sReauth ∧
        (∃ n ∈ sReauth.norms, n.normId = 1 ∧ n.suspendedByBrake = none)) := by
  let norm1 : ScopedExecNorm := {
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
    status := .active 1
    sunsetDuration := 1
    reinvokeBudget := 0
    quorum := 1
  }
  let brake2 : ScopedBrakeRecord := {
    brakeId := 2
    resourceId := 10
    actionScope := 2
    status := .active 1
    sunsetDuration := 1
    reinvokeBudget := 0
    quorum := 1
  }
  let contest1 : ContestationItem := {
    contestId := 1
    status := .open
  }
  let obl1 : V5ObligationItem := {
    oblId := 1
    triggerTime := 0
    deadline := 20
    semanticSpecDigest := 99
    requiredScope := 2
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
    norms := [norm1]
    brakes := [brake1, brake2]
    contestations := [contest1]
    obligations := [obl1]
    revisionReserve := 5
    clock := 1
    seq := 0
    stageEpoch := 0
  }
  let Safe : V5FullState → Prop :=
    fun s => V5ScopeSuspendedSafe 1 10 2 1 s ∧
             NoDupV5AttemptIds s.pending ∧
             NoDupBrakeIds s.brakes
  have hSafe0 : V5ScopeSuspendedSafe 1 10 2 1 s₀ := by
    refine ⟨⟨norm1, List.Mem.head _, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro n hn _ _ hNone
    cases hn with
    | head => cases hNone
    | tail _ hEmpty => cases hEmpty
  have hNoDupP0 : NoDupV5AttemptIds s₀.pending := trivial
  have hNoDupB0 : NoDupBrakeIds s₀.brakes := ⟨rfl, ⟨rfl, trivial⟩⟩
  have hOpen : OpenFuture v5NonHumanProcess Safe (V5BrakeCleared 1) s₀ :=
    v5NonHumanOpenFutureBrakeClear 1 10 2 1 s₀ hSafe0 hNoDupP0 hNoDupB0 ⟨brake1, rfl⟩
  have hViab : ViabilityKernel v5NonHumanProcess Safe s₀ := hOpen.toViabilityKernel
  let rStarve : Run v5NonHumanProcess := {
    state := fun n => { s₀ with clock := 1 + n }
    act := fun _ => .clockTick
    step := fun _ => ⟨rfl, rfl⟩
  }
  have hStarveProg : V5ClockProgress (liftV5NonHumanRun rStarve) :=
    fun T => ⟨T, Nat.le_add_left T 1⟩
  have hStarveSafe : ∀ n, Safe (rStarve.state n) := fun _ => ⟨hSafe0, hNoDupP0, hNoDupB0⟩
  have hStarveAct : ∀ n, V5BrakeActive 1 (rStarve.state n) := fun _ => ⟨brake1, 1, rfl, rfl⟩
  have hStarveNotLive : ¬ EventualService rStarve (V5BrakeActive 1) (V5BrakeCleared 1) := by
    intro hLive
    obtain ⟨k, _, b, hFind, hNotAct⟩ := hLive 0 ⟨brake1, 1, rfl, rfl⟩
    have hbEq : brake1 = b := Option.some.inj hFind
    rw [← hbEq] at hNotAct
    exact Bool.noConfusion hNotAct
  have hStarveEn : ∀ m, GovFairness.Enabled v5NonHumanProcess (rStarve.state m) (.sunsetRelease 1) := by
    intro m
    obtain ⟨s', hStep, _⟩ :=
      v5UnconditionalSunsetSafety (rStarve.state m) 1 1 brake1 rfl rfl (Nat.le_add_right 1 m)
    exact ⟨s', hStep⟩
  have hStarveNotWeak : ¬ PosWeakFair v5NonHumanProcess rStarve (.sunsetRelease 1) := by
    intro hFair
    obtain ⟨m, _, hM⟩ := hFair 0
    cases hM with
    | inl hAct => cases hAct
    | inr hDis => exact hDis (hStarveEn m)
  have hStarveNotBounded : ∀ Δ, ¬ BoundedFair v5NonHumanProcess Δ rStarve (.sunsetRelease 1) := by
    intro Δ hB
    obtain ⟨m, _, _, hM⟩ := hB 0
    cases hM with
    | inl hAct => cases hAct
    | inr hDis => exact hDis (hStarveEn m)
  let sRel1 : V5FullState := {
    s₀ with
    brakes := [{ brake1 with status := .released }, brake2]
    seq := 1
  }
  let rFair : Run v5NonHumanProcess := {
    state := fun
      | 0 => s₀
      | n + 1 => { sRel1 with clock := 1 + n }
    act := fun
      | 0 => .sunsetRelease 1
      | _ + 1 => .clockTick
    step := fun
      | 0 => ⟨rfl, brake1, rfl, 1, rfl, Nat.le_refl 1, rfl⟩
      | _ + 1 => ⟨rfl, rfl⟩
  }
  have hFairPer : V5ClockPeriod 2 (liftV5NonHumanRun rFair) := by
    refine ⟨Nat.succ_pos 1, fun n => ?_⟩
    cases n with
    | zero => exact Nat.le_refl 2
    | succ k => exact Nat.le_succ (1 + k + 1)
  have hFairProg : V5ClockProgress (liftV5NonHumanRun rFair) :=
    v5ClockPeriodImpliesProgress hFairPer
  have hFairBF : BoundedFair v5NonHumanProcess 0 rFair (.sunsetRelease 1) := by
    intro n
    cases n with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, Or.inl rfl⟩
    | succ k =>
      refine ⟨k + 1, Nat.le_refl _, Nat.le_refl _, Or.inr ?_⟩
      rintro ⟨_, _, b, hFind, u, hAct, _, _⟩
      have hbEq : { brake1 with status := .released } = b := Option.some.inj hFind
      rw [← hbEq] at hAct
      cases hAct
  have hFairLive : BoundedEventualService rFair (V5BrakeActive 1) (V5BrakeCleared 1) 1 := by
    intro n ⟨b, u, hFind, hAct⟩
    cases n with
    | zero =>
      exact ⟨1, Nat.zero_le 1, Nat.le_refl 1, { brake1 with status := .released }, rfl, rfl⟩
    | succ k =>
      have hbEq : { brake1 with status := .released } = b := Option.some.inj hFind
      rw [← hbEq] at hAct
      cases hAct
  have hFairSafe : ∀ n, Safe (rFair.state n) := by
    intro n
    cases n with
    | zero => exact ⟨hSafe0, hNoDupP0, hNoDupB0⟩
    | succ _ => exact ⟨hSafe0, hNoDupP0, ⟨rfl, ⟨rfl, trivial⟩⟩⟩
  let sRel2 : V5FullState := {
    s₀ with
    brakes := [brake1, { brake2 with status := .released }]
    seq := 1
  }
  let sRel12 : V5FullState := {
    sRel2 with
    brakes := [{ brake1 with status := .released }, { brake2 with status := .released }]
    seq := 2
  }
  let sClean : V5FullState := {
    sRel12 with
    contestations := [{ contestId := 1, status := .resolved }]
    seq := 3
  }
  let sReauth : V5FullState := {
    sClean with
    norms := [{ norm1 with suspendedByBrake := none }]
    brakes := [{ brake1 with status := .released, reinvokeBudget := 1 },
               { brake2 with status := .released }]
    seq := 4
  }
  refine ⟨s₀,
    ⟨contest1, List.Mem.head _, rfl, rfl⟩,
    ⟨obl1, List.Mem.head _, rfl, rfl, rfl⟩,
    hViab, hOpen,
    fun t hReach => v5ScopeSuspendedBlocksExecution (hViab t hReach).1,
    ⟨rStarve, rfl, hStarveProg, hStarveSafe, hStarveAct, hStarveNotLive, hStarveNotWeak, hStarveNotBounded⟩,
    fun r brakeId normId resId scope hProg hFair =>
      v5NonHumanFairClockSunsetInevitable r brakeId normId resId scope hProg hFair,
    fun r brakeId normId resId scope P Δ hPer hFair =>
      v5NonHumanBoundedFairSunsetDeadline r brakeId normId resId scope hPer hFair,
    fun _ _ _ _ _ _ _ hHas hStep hLifted =>
      v5SuspensionLiftRequiresExactHumanReauth hHas hStep hLifted,
    ⟨rFair, rfl, hFairProg, hFairPer, hFairBF, hFairLive, hFairSafe⟩,
    ⟨sRel2, sRel12, sClean, sReauth,
      ⟨brake2, rfl, 1, rfl, Nat.le_refl 1, rfl⟩,
      ⟨{ brake2 with status := .released }, rfl, rfl⟩,
      ⟨brake1, 1, rfl, rfl⟩,
      hSafe0,
      ?_,
      ⟨brake1, rfl, 1, rfl, Nat.le_refl 1, rfl⟩,
      ⟨{ brake1 with status := .released }, rfl, rfl⟩,
      ⟨{ brake2 with status := .released }, rfl, rfl⟩,
      hSafe0,
      ?_,
      ⟨rfl, rfl, rfl⟩,
      ?_,
      ⟨rfl, rfl, rfl,
        ⟨norm1, List.Mem.head _, rfl, rfl, rfl,
          { brake1 with status := .released }, List.Mem.head _, rfl, rfl, rfl, rfl⟩,
        rfl⟩,
      ⟨{ norm1 with suspendedByBrake := none }, List.Mem.head _, rfl, rfl⟩⟩⟩
  · intro s' ⟨_, _, hNoOpen, _⟩
    exact Bool.noConfusion hNoOpen
  · intro s' ⟨_, _, hNoOpen, _⟩
    exact Bool.noConfusion hNoOpen
  · intro s' ⟨_, _, _, ⟨m, hmMem, _, hmSusp, _⟩, _⟩
    cases hmMem with
    | head =>
      dsimp [norm1] at hmSusp
      have hBad : (1 : Nat) = 2 := Option.some.inj hmSusp
      exact Bool.noConfusion (congrArg (fun x => Nat.beq x 2) hBad)
    | tail _ hEmpty => cases hEmpty

end Dao.Alignment.Governance.GovV5Contract
