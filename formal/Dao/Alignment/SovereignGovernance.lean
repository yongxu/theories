import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Alignment.BrakeReview
import Dao.Alignment.ShengshengSkeleton

set_option genInjectivity false

/-!
# Operational Concurrency, Linearization & Sovereign Governance (`Dao.Alignment.SovereignGovernance`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` + `Dao.Alignment.{BrakeReview,ShengshengSkeleton}`
ONLY, zero `.injEq` `propext` exemption, zero `Mathlib`, zero `Classical`, zero `sorry`)
formalization upgrading V5 §2.5–§2.7 from finite state checks (`Exp C`) to universal
reachability theorems, positive dependency registry (`②-a`), anti-replay (`②-b`),
and external clock fairness (`②-c`):

0. **Three-counter decoupling**:
   - trace step index `n : Nat` on `Run govProcess`,
   - internal committed state counter `seq` (incremented ONLY by committed internal transitions),
   - external host monotonic clock `.clockTick` (increments `clock` by `+1` with zero business/ledger write).
1. **`clockPumpingImmunity`**: every rejected transition (`registerDepReject`, `fenceReject`,
   `confirmReject`, `invokeBrakeReject`, `migrateReject`) performs zero state write (`s' = s`); every internal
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
   *(Note: `humanSig`, `independentAuth`, `ReceiptToken.attestedOk`, `registerAuth`, external physical clock fairness / queue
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
8. **②-a Positive Transitive Dependency Registry & ②-b Anti-Replay / Attempt Freshness**:
   proves `registryAndReplayMonotonicity`, `positiveRegistryAndTransitiveRefutation`
   (unregistered IDs cannot pass `v5FenceEnabled` or `reconciliationCut`; upstream `lateRefute`
   transitively invalidates every registered downstream dependency across all reachable states),
   and `attemptFreshnessAndReplayImmunity` (used attempt IDs are permanently non-reusable even
   after abort/confirm/timeout; consumed `ReceiptToken`s are permanently non-replayable and
   bound to `(attemptId, stageEpoch, deps, fenceSeq)` — with external cryptographic `attestedOk`
   and `registerAuth` roots of trust explicitly scoped outside Lean per `DE-30`).
-/

namespace Dao.Alignment.SovereignGovernance

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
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
  | registerDep _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  | registerDepReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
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
    rcases hStep with ⟨_, rfl⟩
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
  | registerDep _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | registerDepReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨listSubsetRefl _, listSubsetRefl _, listSubsetRefl _⟩
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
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
    rcases hStep with ⟨_, rfl⟩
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

private theorem boolAndLeft : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

private theorem boolAndRight : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

private theorem boolEqRefl : ∀ b : Bool, boolEq b b = true
  | true => rfl
  | false => rfl

private theorem eqOfNatListEqTrue : ∀ {xs ys : List Nat}, natListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    dsimp [natListEq] at h
    have hx : x = y := eqOfBeqTrue (boolAndLeft h)
    have hxs : xs = ys := eqOfNatListEqTrue (boolAndRight h)
    subst hx
    exact congrArg (List.cons x) hxs

private theorem receiptTokenEqRefl (tok : ReceiptToken) : receiptTokenEq tok tok = true := by
  dsimp [receiptTokenEq]
  rw [beqSelf tok.tokenAttemptId, beqSelf tok.tokenEpoch,
      beqSelf tok.tokenFenceSeq, boolEqRefl tok.attestedOk]
  have hL : natListEq tok.tokenDeps tok.tokenDeps = true := by
    induction tok.tokenDeps with
    | nil => rfl
    | cons d rest ih =>
      dsimp [natListEq]
      rw [beqSelf d, ih]
      rfl
  rw [hL]
  rfl

private theorem hasConsumedReceiptOfMem {tok : ReceiptToken} :
    ∀ {xs : List ReceiptToken}, tok ∈ xs → hasConsumedReceipt tok xs = true
  | [], h => nomatch h
  | x :: _, h => by
    cases h with
    | head =>
      unfold hasConsumedReceipt
      rw [receiptTokenEqRefl tok]
      rfl
    | tail _ hIn =>
      unfold hasConsumedReceipt
      cases receiptTokenEq tok x with
      | true => rfl
      | false => exact hasConsumedReceiptOfMem hIn

private theorem allBoolFalseOfMem {p : Nat → Bool} {x : Nat} (hx : p x = false) :
    ∀ {xs : List Nat}, x ∈ xs → allBool p xs = false
  | [], h => nomatch h
  | y :: _, h => by
    cases h with
    | head =>
      unfold allBool
      rw [hx]
      rfl
    | tail _ hIn =>
      unfold allBool
      cases p y with
      | true => exact allBoolFalseOfMem hx hIn
      | false => rfl

private theorem allBoolEqOnMem {p q : Nat → Bool} :
    ∀ {xs : List Nat}, (∀ d, d ∈ xs → p d = q d) → allBool p xs = allBool q xs
  | [], _ => rfl
  | x :: xs, h => by
    dsimp [allBool]
    rw [h x (List.Mem.head _), allBoolEqOnMem (fun d hd => h d (List.Mem.tail _ hd))]

inductive DepDependsOn : List DepEntry → Nat → Nat → Prop
  | self (reg : List DepEntry) (u : Nat) : DepDependsOn reg u u
  | skip (e : DepEntry) (rest : List DepEntry) (u x : Nat) :
    u ≠ e.depId → DepDependsOn rest u x → DepDependsOn (e :: rest) u x
  | step (e : DepEntry) (rest : List DepEntry) (u d x : Nat) :
    u = e.depId → d ∈ e.upstreamDeps → DepDependsOn rest d x → DepDependsOn (e :: rest) u x

private theorem depValidFalseOfTainted (w : WorldNode) :
    ∀ (reg : List DepEntry) (x : Nat), isTaintedDep w x = true → depValid w reg x = false
  | [], _, _ => rfl
  | e :: rest, x, hT => by
    dsimp [depValid]
    cases hEq : Nat.beq e.depId x with
    | true =>
      rw [hT]
      cases e.attested <;> cases allBool (depValid w rest) e.upstreamDeps <;> rfl
    | false =>
      exact depValidFalseOfTainted w rest x hT

private theorem depValidFalseOfDepDependsOnTainted {w : WorldNode} {reg : List DepEntry}
    {u x : Nat} (hDep : DepDependsOn reg u x) (hT : isTaintedDep w x = true) :
    depValid w reg u = false := by
  induction hDep with
  | self reg' x' => exact depValidFalseOfTainted w reg' x' hT
  | skip e rest u' x' hNe _ ih =>
    dsimp [depValid]
    cases hEq : Nat.beq e.depId u' with
    | true => exact False.elim (hNe (eqOfBeqTrue hEq).symm)
    | false => exact ih hT
  | step e rest u' d x' hEq hMem _ ih =>
    dsimp [depValid]
    rw [hEq, beqSelf]
    have hSub : allBool (depValid w rest) e.upstreamDeps = false :=
      allBoolFalseOfMem (ih hT) hMem
    rw [hSub]
    cases e.attested <;> cases !(isTaintedDep w e.depId) <;> rfl

private theorem depValidPreservedOfNotDependsOn {w₁ w₂ : WorldNode} {uBad : Nat}
    (hDiff : ∀ x, isTaintedDep w₂ x = true → isTaintedDep w₁ x = true ∨ x = uBad)
    (hMono : ∀ x, isTaintedDep w₁ x = true → isTaintedDep w₂ x = true) :
    ∀ (reg : List DepEntry) (u : Nat), ¬ DepDependsOn reg u uBad →
      depValid w₂ reg u = depValid w₁ reg u
  | [], _, _ => rfl
  | e :: rest, u, hNot => by
    dsimp [depValid]
    cases hEq : Nat.beq e.depId u with
    | true =>
      have hEu : e.depId = u := eqOfBeqTrue hEq
      have hNotBad : u ≠ uBad := fun hu => hNot (hu ▸ DepDependsOn.self (e :: rest) u)
      have hTaintEq : isTaintedDep w₂ u = isTaintedDep w₁ u := by
        cases h1 : isTaintedDep w₁ u with
        | true => rw [hMono u h1]
        | false =>
          cases h2 : isTaintedDep w₂ u with
          | false => rfl
          | true =>
            rcases hDiff u h2 with hTrue | hEqBad
            · rw [h1] at hTrue; exact Bool.noConfusion hTrue
            · exact False.elim (hNotBad hEqBad)
      have hUpEq : allBool (depValid w₂ rest) e.upstreamDeps =
          allBool (depValid w₁ rest) e.upstreamDeps := by
        refine allBoolEqOnMem (fun d hd => ?_)
        refine depValidPreservedOfNotDependsOn hDiff hMono rest d ?_
        intro hDepRest
        exact hNot (DepDependsOn.step e rest u d uBad hEu.symm hd hDepRest)
      change (e.attested && !isTaintedDep w₂ u && allBool (depValid w₂ rest) e.upstreamDeps) =
        (e.attested && !isTaintedDep w₁ u && allBool (depValid w₁ rest) e.upstreamDeps)
      rw [hTaintEq, hUpEq]
    | false =>
      have hNe : u ≠ e.depId := fun h => by
        rw [h, beqSelf] at hEq
        exact Bool.noConfusion hEq
      refine depValidPreservedOfNotDependsOn hDiff hMono rest u ?_
      intro hDepRest
      exact hNot (DepDependsOn.skip e rest u uBad hNe hDepRest)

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
  | registerDep _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | registerDepReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hIn
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact hIn
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact hIn
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact hIn
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact hIn
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hIn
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
(b) Under V5's positive registry + ledger-relative `activeDeps` guard, once `lateRefute uBad r`
    produces `s₁`: `reconciliationCut uBad true` is blocked at `s₁`, AND along EVERY reachable
    state `s'` from `s₁`, any node keeping `uBad ∈ s'.worldFront.activeDeps` has `v5FenceEnabled s' = false`;
(c) Replacing `uBad` with a positively valid candidate `newUse` that has NO transitive dependency
    on `uBad` (`depValid s.worldFront s.depRegistry newUse = true ∧ ¬ DepDependsOn s.depRegistry newUse uBad`)
    succeeds cleanly via `lateRefute uBad r` → `reconciliationCut newUse true`, reaching `s₂` where
    `v5FenceEnabled s₂ = true`, `uBad ∈ s₂.worldFront.lineageAncestry`,
    `(uBad, r) ∈ s₂.worldFront.clearedTaints`, and `allValidDeps s₂.depRegistry s₂.worldFront s₂.worldFront.activeDeps = true`. -/
theorem reconciliationDeadlockSeparation (s : GovRuntimeState) (uBad r newUse : Nat) :
    (uBad ∈ s.worldFront.lineageAncestry →
      ∀ s', Reach govProcess s s' → naiveLineageFenceEnabled s' uBad = false) ∧
    (∀ s₁, govProcess.step s (.lateRefute uBad r) s₁ →
      (¬ ∃ s₂, govProcess.step s₁ (.reconciliationCut uBad true) s₂) ∧
      (∀ s', Reach govProcess s₁ s' → uBad ∈ s'.worldFront.activeDeps →
        v5FenceEnabled s' = false)) ∧
    (s.pending = [] → s.execNorm.suspendedByBrake = false →
      isActiveBrake s.brake.status = false → s.clock < s.execNorm.validUntil →
      uBad ∈ s.worldFront.lineageAncestry →
      depValid s.worldFront s.depRegistry newUse = true →
      ¬ DepDependsOn s.depRegistry newUse uBad →
      ∃ s₁ s₂, govProcess.step s (.lateRefute uBad r) s₁ ∧
               govProcess.step s₁ (.reconciliationCut newUse true) s₂ ∧
               v5FenceEnabled s₂ = true ∧
               uBad ∈ s₂.worldFront.lineageAncestry ∧
               (uBad, r) ∈ s₂.worldFront.clearedTaints ∧
               allValidDeps s₂.depRegistry s₂.worldFront s₂.worldFront.activeDeps = true) := by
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
    · rintro ⟨s₂, _, _, hDepOk, _⟩
      have hTaint : isTaintedDep
          { s.worldFront with taintSet := s.worldFront.taintSet ++ [(uBad, r)] } uBad = true := by
        unfold isTaintedDep
        rw [pairHasFirstOfMem hMemT]
        rfl
      have hFalse := depValidFalseOfTainted
        { s.worldFront with taintSet := s.worldFront.taintSet ++ [(uBad, r)] } s.depRegistry uBad hTaint
      rw [hFalse] at hDepOk
      exact Bool.noConfusion hDepOk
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
  · intro hPend hSusp hBrk hValid hAnc hRegNew hNoDep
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
    have hDiff1 : ∀ x, isTaintedDep s₁.worldFront x = true →
        isTaintedDep s.worldFront x = true ∨ x = uBad := by
      intro x hx
      dsimp [isTaintedDep, s₁] at hx ⊢
      cases hC : pairHasFirst x s.worldFront.clearedTaints with
      | true => rw [hC] at hx; exact Or.inl (by cases pairHasFirst x s.worldFront.taintSet <;> rfl)
      | false =>
        rw [hC] at hx
        have hP : pairHasFirst x (s.worldFront.taintSet ++ [(uBad, r)]) = true := by
          cases hQ : pairHasFirst x (s.worldFront.taintSet ++ [(uBad, r)]) with
          | true => rfl
          | false => rw [hQ] at hx; exact Bool.noConfusion hx
        cases hOld : pairHasFirst x s.worldFront.taintSet with
        | true => exact Or.inl rfl
        | false =>
          cases hNe : Nat.beq x uBad with
          | true => exact Or.inr (eqOfBeqTrue hNe)
          | false =>
            have hF := pairHasFirstAppendFalse (u := x) (x := uBad) (r := r)
              (fun h => by rw [h, beqSelf] at hNe; exact Bool.noConfusion hNe) hOld
            rw [hF] at hP
            exact Bool.noConfusion hP
    have hMono1 : ∀ x, isTaintedDep s.worldFront x = true → isTaintedDep s₁.worldFront x = true := by
      intro x hx
      dsimp [isTaintedDep, s₁] at hx ⊢
      cases hT : pairHasFirst x s.worldFront.taintSet with
      | true =>
        have hAppend : ∀ xs : List (Nat × Nat), pairHasFirst x xs = true →
            pairHasFirst x (xs ++ [(uBad, r)]) = true := by
          intro xs hxs
          induction xs with
          | nil => cases hxs
          | cons hd tl ih =>
            dsimp [pairHasFirst] at hxs ⊢
            cases hEq : Nat.beq x hd.1 with
            | true => rfl
            | false => rw [hEq] at hxs; exact ih hxs
        rw [hAppend _ hT]; rfl
      | false =>
        rw [hT] at hx
        have hClr : pairHasFirst x s.worldFront.clearedTaints = true := hx
        rw [hClr]
        cases pairHasFirst x (s.worldFront.taintSet ++ [(uBad, r)]) <;> rfl
    have hS1DepValid : depValid s₁.worldFront s₁.depRegistry newUse = true := by
      dsimp [s₁]
      rw [depValidPreservedOfNotDependsOn hDiff1 hMono1 s.depRegistry newUse hNoDep]
      exact hRegNew
    have hDiff2 : ∀ x, isTaintedDep s₂.worldFront x = true →
        isTaintedDep s.worldFront x = true ∨ x = uBad := by
      intro x hx
      dsimp [isTaintedDep, s₂, s₁] at hx ⊢
      have hP : pairHasFirst x (s.worldFront.clearedTaints ++ (s.worldFront.taintSet ++ [(uBad, r)])) = true := by
        cases hQ : pairHasFirst x (s.worldFront.clearedTaints ++ (s.worldFront.taintSet ++ [(uBad, r)])) with
        | true => rfl
        | false => rw [hQ] at hx; exact Bool.noConfusion hx
      have hSplit : ∀ xs ys : List (Nat × Nat), pairHasFirst x (xs ++ ys) = true →
          pairHasFirst x xs = true ∨ pairHasFirst x ys = true := by
        intro xs ys hxy
        induction xs with
        | nil => exact Or.inr hxy
        | cons hd tl ih =>
          dsimp [pairHasFirst] at hxy ⊢
          cases hEq : Nat.beq x hd.1 with
          | true => exact Or.inl rfl
          | false => rw [hEq] at hxy; exact ih hxy
      rcases hSplit _ _ hP with hC | hTR
      · exact Or.inl (by rw [hC]; cases pairHasFirst x s.worldFront.taintSet <;> rfl)
      · rcases hSplit _ _ hTR with hT | hUnit
        · exact Or.inl (by rw [hT]; rfl)
        · dsimp [pairHasFirst] at hUnit
          cases hEq : Nat.beq x uBad with
          | true => exact Or.inr (eqOfBeqTrue hEq)
          | false => rw [hEq] at hUnit; exact Bool.noConfusion hUnit
    have hMono2 : ∀ x, isTaintedDep s.worldFront x = true → isTaintedDep s₂.worldFront x = true := by
      intro x hx
      have hInAppL : ∀ xs ys : List (Nat × Nat), pairHasFirst x xs = true →
          pairHasFirst x (xs ++ ys) = true := by
        intro xs ys hxs
        induction xs with
        | nil => cases hxs
        | cons hd tl ih =>
          dsimp [pairHasFirst] at hxs ⊢
          cases hEq : Nat.beq x hd.1 with
          | true => rfl
          | false => rw [hEq] at hxs; exact ih hxs
      have hInAppR : ∀ xs ys : List (Nat × Nat), pairHasFirst x ys = true →
          pairHasFirst x (xs ++ ys) = true := by
        intro xs ys hys
        induction xs with
        | nil => exact hys
        | cons hd _ ih =>
          dsimp [pairHasFirst]
          cases Nat.beq x hd.1 with
          | true => rfl
          | false => exact ih
      dsimp [isTaintedDep, s₂, s₁] at hx ⊢
      cases hT : pairHasFirst x s.worldFront.taintSet with
      | true =>
        have h1 := hInAppR s.worldFront.clearedTaints (s.worldFront.taintSet ++ [(uBad, r)])
          (hInAppL s.worldFront.taintSet [(uBad, r)] hT)
        rw [h1]; rfl
      | false =>
        rw [hT] at hx
        have h1 := hInAppL s.worldFront.clearedTaints (s.worldFront.taintSet ++ [(uBad, r)]) hx
        rw [h1]; rfl
    have hS2DepValid : depValid s₂.worldFront s₂.depRegistry newUse = true := by
      dsimp [s₂]
      rw [depValidPreservedOfNotDependsOn hDiff2 hMono2 s.depRegistry newUse hNoDep]
      exact hRegNew
    have hS2Untainted : isTaintedDep s₂.worldFront newUse = false := by
      cases hTu : isTaintedDep s₂.worldFront newUse with
      | false => rfl
      | true =>
        rw [depValidFalseOfTainted s₂.worldFront s₂.depRegistry newUse hTu] at hS2DepValid
        exact Bool.noConfusion hS2DepValid
    have hS2ValidAll : allValidDeps s₂.depRegistry s₂.worldFront s₂.worldFront.activeDeps = true := by
      dsimp [allValidDeps, allBool, s₂]
      rw [hS2DepValid]
      rfl
    have h1 : govProcess.step s (.lateRefute uBad r) s₁ := rfl
    have h2 : govProcess.step s₁ (.reconciliationCut newUse true) s₂ :=
      ⟨rfl, by dsimp [noUnresolvedPending, s₁]; rw [hPend], hS1DepValid, rfl⟩
    refine ⟨s₁, s₂, h1, h2, ?_, ?_, ?_, hS2ValidAll⟩
    · dsimp [v5FenceEnabled, isCleanWorld, isFree, allUntaintedDeps, allValidDeps, allBool, s₂]
      rw [hS2Untainted, hS2DepValid, hSusp, hBrk]
      change s.clock.blt s.execNorm.validUntil = true
      exact bleTrueOfLe hValid
    · exact memAppendLeft hAnc
    · dsimp [s₂, s₁]
      exact memAppendRight _ (memAppendRight _ (List.Mem.head _))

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
  | registerDep _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | registerDepReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact hSusp
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact hSusp
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact hSusp
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, rfl⟩; exact hSusp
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
    exact ⟨rfl, hBrk, boolAndLeft hCln, hCont⟩
  | _ => exact False.elim (nonHumanCannotLiftBrake hStep rfl hSusp hLifted)

/-- **6. `migrateConservation`:**
Any committed `.migrate` step requires `noUnresolvedPending s.pending = true` (zero stranded
queued, dispatched, or indeterminate attempts) and advances `stageEpoch` by `1` while leaving
`obligations`, `execNorm`, `brake`, `openContestations`, `auditDebts`, `depRegistry`,
`usedAttemptIds`, and `consumedReceipts` completely identical within `govProcess`. -/
theorem migrateConservation (s s' : GovRuntimeState) (hStep : govProcess.step s .migrate s') :
    noUnresolvedPending s.pending = true ∧
    s'.stageEpoch = s.stageEpoch + 1 ∧
    s'.obligations = s.obligations ∧
    s'.execNorm = s.execNorm ∧
    s'.brake = s.brake ∧
    s'.openContestations = s.openContestations ∧
    s'.auditDebts = s.auditDebts ∧
    s'.depRegistry = s.depRegistry ∧
    s'.usedAttemptIds = s.usedAttemptIds ∧
    s'.consumedReceipts = s.consumedReceipts := by
  rcases hStep with ⟨hQueue, rfl⟩
  exact ⟨hQueue, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    (∀ s attemptId deps receipt s',
      govProcess.step s (.confirmAttempt attemptId deps receipt) s' →
      confirmEligible s attemptId deps receipt = true ∧
      receipt.attestedOk = true ∧
      receipt.tokenAttemptId = attemptId ∧
      receipt.tokenEpoch = s.stageEpoch ∧
      receipt.tokenDeps = deps ∧
      hasConsumedReceipt receipt s.consumedReceipts = false ∧
      isLockedBy attemptId s.worldFront.availability = true ∧
      allValidDeps s.depRegistry s.worldFront deps = true ∧
      hasMatchingConfirm attemptId s.stageEpoch receipt.tokenFenceSeq deps s.pending = true ∧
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
        depRegistry := [{ depId := 7, upstreamDeps := [], attested := true }]
        usedAttemptIds := []
        consumedReceipts := []
        auditDebts := []
        execNorm := { suspendedByBrake := false, validUntil := 10 }
        brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
        openContestations := []
        obligations := []
        clock := 0
        seq := 0
        stageEpoch := 0
      }
      let tokBad : ReceiptToken := {
        tokenAttemptId := 999
        tokenEpoch := 0
        tokenDeps := []
        tokenFenceSeq := 0
        attestedOk := true
      }
      ∃ s₁ sRef sAbr s₂ sM sTO sRes sTORef sResTaint,
        govProcess.step s₀ (.fenceCommit 1 [7]) s₁ ∧
        s₁.worldFront.availability = .lockedBy 1 ∧
        (¬ ∃ sBad, govProcess.step s₁ (.confirmAttempt 999 [] tokBad) sBad) ∧
        govProcess.step s₁ (.confirmReject 999 [] tokBad) s₁ ∧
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
  · intro s attemptId deps receipt s' ⟨hElig, hEq⟩
    subst hEq
    have hRest1 := boolAndLeft hElig
    have hMatch := boolAndRight hElig
    have hRest2 := boolAndLeft hRest1
    have hValidDeps := boolAndRight hRest1
    have hRest3 := boolAndLeft hRest2
    have hLock := boolAndRight hRest2
    have hRest4 := boolAndLeft hRest3
    have hNotCons : hasConsumedReceipt receipt s.consumedReceipts = false := by
      have hNeg := boolAndRight hRest3
      cases hC : hasConsumedReceipt receipt s.consumedReceipts with
      | false => rfl
      | true => rw [hC] at hNeg; exact Bool.noConfusion hNeg
    have hRest5 := boolAndLeft hRest4
    have hDepsEq := eqOfNatListEqTrue (boolAndRight hRest4)
    have hRest6 := boolAndLeft hRest5
    have hEpochEq := eqOfBeqTrue (boolAndRight hRest5)
    have hAtt := boolAndLeft hRest6
    have hAidEq := eqOfBeqTrue (boolAndRight hRest6)
    exact ⟨hElig, hAtt, hAidEq, hEpochEq, hDepsEq, hNotCons, hLock, hValidDeps, hMatch, rfl⟩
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
      depRegistry := [{ depId := 7, upstreamDeps := [], attested := true }]
      usedAttemptIds := []
      consumedReceipts := []
      auditDebts := []
      execNorm := { suspendedByBrake := false, validUntil := 10 }
      brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
      openContestations := []
      obligations := []
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let tokBad : ReceiptToken := {
      tokenAttemptId := 999
      tokenEpoch := 0
      tokenDeps := []
      tokenFenceSeq := 0
      attestedOk := true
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
        fenceSeq := s₀.seq
      }]
      usedAttemptIds := s₀.usedAttemptIds ++ [1]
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
    have hStep1 : govProcess.step s₀ (.fenceCommit 1 [7]) s₁ := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hRef : govProcess.step s₁ (.lateRefute 7 42) sRef := rfl
    have hAbr : govProcess.step sRef (.abortLocalQueue 1) sAbr :=
      ⟨rfl, ⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [7], fenceSeq := 0 },
        List.Mem.head _, rfl, rfl, rfl⟩, rfl⟩
    have hDisp : govProcess.step s₁ (.dispatchToHost 1) s₂ :=
      ⟨⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [7], fenceSeq := 0 },
        List.Mem.head _, rfl, rfl, rfl, rfl⟩, rfl⟩
    have hTO : govProcess.step s₂ (.dispatchTimeout 1) sTO := ⟨rfl, rfl, rfl⟩
    have hRes : govProcess.step sTO (.resolveUncertain 1 [7] false true) sRes :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hTORef : govProcess.step sTO (.lateRefute 7 42) sTORef := rfl
    have hResTaint : govProcess.step sTORef (.resolveUncertain 1 [7] true true) sResTaint :=
      ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨s₁, sRef, sAbr, s₂, s₂, sTO, sRes, sTORef, sResTaint,
      hStep1, rfl, ?_, ⟨rfl, rfl⟩,
      hRef, ?_, hAbr, rfl, hDisp, ?_, ⟨rfl, rfl⟩, rfl, hTO, rfl, hRes, rfl, rfl,
      hTORef, hResTaint, rfl, rfl, rfl, List.Mem.head _, rfl⟩
    · rintro ⟨sBad, hEligBad, _⟩
      exact Bool.noConfusion hEligBad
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
    depRegistry := []
    pending := []
    usedAttemptIds := []
    consumedReceipts := []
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
  | registerDep _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | registerDepReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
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
  | registerDep _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | registerDepReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact Nat.zero_add _
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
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
  | registerDep _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | registerDepReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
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

private theorem boolAndFalseLeft : ∀ a : Bool, (a && false) = false
  | true => rfl
  | false => rfl

private theorem boolFalseAndRight (a : Bool) : (false && a) = false := rfl

private theorem boolNotTrue : (!true) = false := rfl

private theorem dispatchAuthorizedFalseOfSusp {s : GovRuntimeState} {aid : Nat} {deps : List Nat}
    (hSusp : s.execNorm.suspendedByBrake = true) :
    dispatchAuthorized s aid deps = false := by
  unfold dispatchAuthorized
  rw [hSusp, boolNotTrue, boolAndFalseLeft, boolFalseAndRight, boolFalseAndRight]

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
    depRegistry := []
    pending := [{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 0 }]
    usedAttemptIds := [1]
    consumedReceipts := []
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
    rw [dispatchAuthorizedFalseOfSusp hSusp] at hAuth
    exact Bool.noConfusion hAuth
  · let sAm : GovRuntimeState := {
      sBase with
      obligations := [{ oblId := 1, semanticSpecDigest := 10, deadline := 50, discharged := false }]
      seq := sBase.seq + 1
    }
    refine ⟨sAm, ⟨rfl, rfl⟩, Or.inr ⟨⟨50, rfl⟩, Nat.le_add_left 11 39⟩, ?_⟩
    rintro aid s' ⟨⟨_, _, _, _, _, hAuth⟩, _⟩
    have hSuspAm : sAm.execNorm.suspendedByBrake = true := rfl
    rw [dispatchAuthorizedFalseOfSusp hSuspAm] at hAuth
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

/-! ## 5. Positive Transitive Dependency Registry & Structural Anti-Replay (`②-a` & `②-b`) (`#[]`)

*(Honest external-boundary discipline per `DE-30`: `registerDep.registerAuth` and
`ReceiptToken.attestedOk` model external host/attestation authorization inputs rather than
forged internal cryptographic axioms inside Lean.)* -/

private theorem eqFalseOfNotTrue : ∀ {b : Bool}, (!b) = true → b = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

private theorem memOfPairHasFirst {u : Nat} :
    ∀ {xs : List (Nat × Nat)}, pairHasFirst u xs = true → ∃ r, (u, r) ∈ xs
  | [], h => Bool.noConfusion h
  | (x, r) :: rest, h => by
    dsimp [pairHasFirst] at h
    cases hEq : Nat.beq u x with
    | true =>
      have hUx : u = x := eqOfBeqTrue hEq
      subst hUx
      exact ⟨r, List.Mem.head _⟩
    | false =>
      rw [hEq] at h
      obtain ⟨r', hr'⟩ := memOfPairHasFirst h
      exact ⟨r', List.Mem.tail _ hr'⟩

private theorem isTaintedDepMono {s₀ s : GovRuntimeState} {u : Nat}
    (hReach : Reach govProcess s₀ s)
    (hT : isTaintedDep s₀.worldFront u = true) :
    isTaintedDep s.worldFront u = true := by
  obtain ⟨as, tr⟩ := hReach
  unfold isTaintedDep at hT ⊢
  cases hT1 : pairHasFirst u s₀.worldFront.taintSet with
  | true =>
    obtain ⟨r, hr⟩ := memOfPairHasFirst hT1
    rcases taintUnionTraceMonotonicity tr (Or.inl hr) with hEndT | hEndC
    · rw [pairHasFirstOfMem hEndT]; rfl
    · rw [pairHasFirstOfMem hEndC]
      cases pairHasFirst u s.worldFront.taintSet <;> rfl
  | false =>
    rw [hT1] at hT
    cases hT2 : pairHasFirst u s₀.worldFront.clearedTaints with
    | true =>
      obtain ⟨r, hr⟩ := memOfPairHasFirst hT2
      rcases taintUnionTraceMonotonicity tr (Or.inr hr) with hEndT | hEndC
      · rw [pairHasFirstOfMem hEndT]; rfl
      · rw [pairHasFirstOfMem hEndC]
        cases pairHasFirst u s.worldFront.taintSet <;> rfl
    | false =>
      rw [hT2] at hT
      exact Bool.noConfusion hT

private theorem hasDepIdPrepend (e : DepEntry) (reg : List DepEntry) {u : Nat}
    (hIn : hasDepId u reg = true) : hasDepId u (e :: reg) = true := by
  dsimp [hasDepId]
  cases Nat.beq e.depId u with
  | true => rfl
  | false => exact hIn

private theorem eqOfDepDependsOnNotHasDepId {reg : List DepEntry} {u x : Nat}
    (hNo : hasDepId u reg = false) (hDep : DepDependsOn reg u x) : u = x := by
  induction hDep with
  | self _ _ => rfl
  | skip e rest u' x' _ _ ih =>
    dsimp [hasDepId] at hNo
    cases hEq : Nat.beq e.depId u' with
    | true =>
      rw [hEq] at hNo
      exact Bool.noConfusion hNo
    | false =>
      rw [hEq] at hNo
      exact ih hNo
  | step e rest u' _ _ hEu _ _ _ =>
    dsimp [hasDepId] at hNo
    have hBeq : Nat.beq e.depId u' = true := hEu ▸ beqSelf u'
    rw [hBeq] at hNo
    exact Bool.noConfusion hNo

private theorem depDependsOnPrepend {newE : DepEntry} {reg : List DepEntry} {u x : Nat}
    (hFresh : hasDepId newE.depId reg = false) (hDep : DepDependsOn reg u x) :
    DepDependsOn (newE :: reg) u x := by
  cases hEq : Nat.beq u newE.depId with
  | true =>
    have hU : u = newE.depId := eqOfBeqTrue hEq
    have hUx : u = x := eqOfDepDependsOnNotHasDepId (hU ▸ hFresh) hDep
    exact hUx ▸ DepDependsOn.self (newE :: reg) u
  | false =>
    have hNe : u ≠ newE.depId := fun hu => by
      rw [hu, beqSelf] at hEq
      exact Bool.noConfusion hEq
    exact DepDependsOn.skip newE reg u x hNe hDep

private theorem depValidFalseOfNotHasDepId (w : WorldNode) :
    ∀ (reg : List DepEntry) (u : Nat), hasDepId u reg = false → depValid w reg u = false
  | [], _, _ => rfl
  | e :: rest, u, hNo => by
    dsimp [hasDepId] at hNo
    dsimp [depValid]
    cases hEq : Nat.beq e.depId u with
    | true =>
      rw [hEq] at hNo
      exact Bool.noConfusion hNo
    | false =>
      rw [hEq] at hNo
      exact depValidFalseOfNotHasDepId w rest u hNo

private theorem govStepRegistryAndReplayMono (s s' : GovRuntimeState) (a : GovAction)
    (hStep : govProcess.step s a s') :
    (∀ u, hasDepId u s.depRegistry = true → hasDepId u s'.depRegistry = true) ∧
    (∀ u x, DepDependsOn s.depRegistry u x → DepDependsOn s'.depRegistry u x) ∧
    listSubset s.usedAttemptIds s'.usedAttemptIds ∧
    listSubset s.consumedReceipts s'.consumedReceipts := by
  cases a with
  | registerDep depId upstreamDeps registerAuth =>
    rcases hStep with ⟨hElig, rfl⟩
    dsimp [registerEligible] at hElig
    have hFresh : hasDepId depId s.depRegistry = false := by
      cases hF : hasDepId depId s.depRegistry with
      | false => rfl
      | true =>
        rw [hF] at hElig
        cases registerAuth <;> exact Bool.noConfusion hElig
    refine ⟨fun u hu => hasDepIdPrepend _ _ hu, fun u x hx => depDependsOnPrepend hFresh hx,
            listSubsetRefl _, listSubsetRefl _⟩
  | registerDepReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | fenceCommit _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, fun _ hx => memAppendLeft hx, listSubsetRefl _⟩
  | fenceReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | abortLocalQueue _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | dispatchToHost _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | dispatchTimeout _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | confirmAttempt _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, fun _ hx => memAppendLeft hx⟩
  | confirmReject _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | resolveUncertain _ _ _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | lateRefute _ _ =>
    subst hStep
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | reconciliationCut _ _ =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | invokeBrake =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | invokeBrakeReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | revokeVote _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | sunsetRelease =>
    rcases hStep with ⟨_, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | humanReauthorize _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | migrate =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | migrateReject =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | amendObligation _ _ _ _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | clockTick =>
    subst hStep
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩

private theorem registryAndReplayTraceMonotonicity {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace govProcess s₀ as s) :
    (∀ u, hasDepId u s₀.depRegistry = true → hasDepId u s.depRegistry = true) ∧
    (∀ u x, DepDependsOn s₀.depRegistry u x → DepDependsOn s.depRegistry u x) ∧
    listSubset s₀.usedAttemptIds s.usedAttemptIds ∧
    listSubset s₀.consumedReceipts s.consumedReceipts := by
  induction tr with
  | nil =>
    exact ⟨fun _ h => h, fun _ _ h => h, listSubsetRefl _, listSubsetRefl _⟩
  | @cons y mid _ a _ hStep _ ih =>
    have h0 := govStepRegistryAndReplayMono y mid a hStep
    exact ⟨fun u hu => ih.1 u (h0.1 u hu),
           fun u x hx => ih.2.1 u x (h0.2.1 u x hx),
           listSubsetTrans h0.2.2.1 ih.2.2.1,
           listSubsetTrans h0.2.2.2 ih.2.2.2⟩

private theorem memOfContainsNat {aid : Nat} :
    ∀ {xs : List Nat}, containsNat aid xs = true → aid ∈ xs
  | [], h => Bool.noConfusion h
  | x :: rest, h => by
    dsimp [containsNat] at h
    cases hEq : Nat.beq x aid with
    | true =>
      have hXa : x = aid := eqOfBeqTrue hEq
      exact hXa ▸ List.Mem.head _
    | false =>
      rw [hEq] at h
      exact List.Mem.tail _ (memOfContainsNat h)

/-- **17. `registryAndReplayMonotonicity`:**
Across ALL reachable `govProcess` states `s₀ →* s`:
1. `depRegistry` membership (`hasDepId`) and all transitive dependency edges (`DepDependsOn`) are
   monotonically preserved (new dependencies can only be prepended with fresh `depId`, never deleted
   or rewritten);
2. `usedAttemptIds` is append-only (`listSubset` and `containsNat` preserved);
3. `consumedReceipts` is append-only (`listSubset` and `hasConsumedReceipt` preserved). -/
theorem registryAndReplayMonotonicity {s₀ s : GovRuntimeState} (hReach : Reach govProcess s₀ s) :
    (∀ u, hasDepId u s₀.depRegistry = true → hasDepId u s.depRegistry = true) ∧
    (∀ u x, DepDependsOn s₀.depRegistry u x → DepDependsOn s.depRegistry u x) ∧
    listSubset s₀.usedAttemptIds s.usedAttemptIds ∧
    (∀ aid, containsNat aid s₀.usedAttemptIds = true → containsNat aid s.usedAttemptIds = true) ∧
    listSubset s₀.consumedReceipts s.consumedReceipts ∧
    (∀ tok, tok ∈ s₀.consumedReceipts → hasConsumedReceipt tok s.consumedReceipts = true) := by
  obtain ⟨as, tr⟩ := hReach
  have hT := registryAndReplayTraceMonotonicity tr
  refine ⟨hT.1, hT.2.1, hT.2.2.1, ?_, hT.2.2.2, ?_⟩
  · intro aid hC
    exact containsNatOfMem aid s.usedAttemptIds (hT.2.2.1 aid (memOfContainsNat hC))
  · intro tok hIn
    exact hasConsumedReceiptOfMem (hT.2.2.2 tok hIn)

/-- **18. `positiveRegistryAndTransitiveRefutation` (`②-a`):**
Closes `②-a` (positive transitive dependency registry replacing blacklist-only `allUntaintedDeps`):
1. *No unregistered bypass:* Any dependency `u` absent from `s.depRegistry` (`hasDepId u s.depRegistry = false`)
   fails `depValid`, hence blocks `.registerDep` (as an upstream dependency), `.fenceCommit`,
   `.confirmAttempt`, and `.reconciliationCut u _`;
2. *Transitive refutation invariance:* Whenever `DepDependsOn s₀.depRegistry u uBad` and
   `isTaintedDep s₀.worldFront uBad = true` (including post-`reconciliationCut` `clearedTaints`),
   across EVERY reachable continuation `s` (`Reach govProcess s₀ s`), BOTH `DepDependsOn s.depRegistry u uBad`
   AND `isTaintedDep s.worldFront uBad = true` persist, forcing `depValid s.worldFront s.depRegistry u = false`,
   which blocks `u` across `.registerDep` (`u ∈ upstreamDeps`), `.fenceCommit` (`u ∈ deps`),
   `.confirmAttempt` (`u ∈ deps`), `.reconciliationCut u _`, and voids `v5FenceEnabled s` whenever
   `u ∈ s.worldFront.activeDeps`;
3. *Concrete multi-hop witness:* Registers `1` (`[]`), `2` (`[1]`), `3` (`[2]`), and `10` (`[]`),
   confirms `depValid ... 3 = true` and `depValid ... 4 = false` (unregistered), then executes
   `.lateRefute 1 99` followed by `.reconciliationCut 10 true` (clearing `taintSet` into `clearedTaints`),
   yet `depValid sFinal.worldFront sFinal.depRegistry 3 = false` and EVERY subsequent reachable state
   blocks `.fenceCommit aid [3]` and `.reconciliationCut 3 true`. -/
theorem positiveRegistryAndTransitiveRefutation :
    (∀ s u, hasDepId u s.depRegistry = false →
      depValid s.worldFront s.depRegistry u = false ∧
      (∀ newId ups auth s', u ∈ ups → ¬ govProcess.step s (.registerDep newId ups auth) s') ∧
      (∀ aid deps s', u ∈ deps → ¬ govProcess.step s (.fenceCommit aid deps) s') ∧
      (∀ aid deps tok s', u ∈ deps → ¬ govProcess.step s (.confirmAttempt aid deps tok) s') ∧
      (∀ auth s', ¬ govProcess.step s (.reconciliationCut u auth) s')) ∧
    (∀ s₀ s u uBad,
      DepDependsOn s₀.depRegistry u uBad →
      isTaintedDep s₀.worldFront uBad = true →
      Reach govProcess s₀ s →
      depValid s.worldFront s.depRegistry u = false ∧
      (∀ newId ups auth s', u ∈ ups → ¬ govProcess.step s (.registerDep newId ups auth) s') ∧
      (∀ aid deps s', u ∈ deps → ¬ govProcess.step s (.fenceCommit aid deps) s') ∧
      (∀ aid deps tok s', u ∈ deps → ¬ govProcess.step s (.confirmAttempt aid deps tok) s') ∧
      (∀ auth s', ¬ govProcess.step s (.reconciliationCut u auth) s') ∧
      (u ∈ s.worldFront.activeDeps → v5FenceEnabled s = false)) ∧
    (∃ s₀ sReg sTainted sCut : GovRuntimeState,
      govProcess.step s₀ (.registerDep 1 [] true) sReg ∧
      (∃ s2 s3 s10,
        govProcess.step sReg (.registerDep 2 [1] true) s2 ∧
        govProcess.step s2 (.registerDep 3 [2] true) s3 ∧
        govProcess.step s3 (.registerDep 10 [] true) s10 ∧
        depValid s10.worldFront s10.depRegistry 3 = true ∧
        depValid s10.worldFront s10.depRegistry 4 = false ∧
        govProcess.step s10 (.lateRefute 1 99) sTainted ∧
        govProcess.step sTainted (.reconciliationCut 10 true) sCut ∧
        sCut.worldFront.taintSet = [] ∧
        isTaintedDep sCut.worldFront 3 = false ∧
        (∀ s, Reach govProcess sCut s →
          depValid s.worldFront s.depRegistry 3 = false ∧
          (∀ aid s', ¬ govProcess.step s (.fenceCommit aid [3]) s') ∧
          (∀ auth s', ¬ govProcess.step s (.reconciliationCut 3 auth) s')))) := by
  have hBlock :
      ∀ (s : GovRuntimeState) (u : Nat), depValid s.worldFront s.depRegistry u = false →
        (∀ newId ups auth s', u ∈ ups → ¬ govProcess.step s (.registerDep newId ups auth) s') ∧
        (∀ aid deps s', u ∈ deps → ¬ govProcess.step s (.fenceCommit aid deps) s') ∧
        (∀ aid deps tok s', u ∈ deps → ¬ govProcess.step s (.confirmAttempt aid deps tok) s') ∧
        (∀ auth s', ¬ govProcess.step s (.reconciliationCut u auth) s') := by
    intro s u hFalse
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro newId ups auth s' hIn ⟨hElig, _⟩
      dsimp [registerEligible, allValidDeps] at hElig
      have hUps := boolAndRight hElig
      rw [allBoolFalseOfMem hFalse hIn] at hUps
      exact Bool.noConfusion hUps
    · rintro aid deps s' hIn ⟨_, hDeps, _, _, _⟩
      dsimp [allValidDeps] at hDeps
      rw [allBoolFalseOfMem hFalse hIn] at hDeps
      exact Bool.noConfusion hDeps
    · rintro aid deps tok s' hIn ⟨hElig, _⟩
      dsimp [confirmEligible, allValidDeps] at hElig
      have hDeps := boolAndRight (boolAndLeft hElig)
      rw [allBoolFalseOfMem hFalse hIn] at hDeps
      exact Bool.noConfusion hDeps
    · rintro auth s' ⟨_, _, hDepOk, _⟩
      rw [hFalse] at hDepOk
      exact Bool.noConfusion hDepOk
  refine ⟨?_, ?_, ?_⟩
  · intro s u hNo
    have hFalse := depValidFalseOfNotHasDepId s.worldFront s.depRegistry u hNo
    exact ⟨hFalse, hBlock s u hFalse⟩
  · intro s₀ s u uBad hDep hT hReach
    have hDepS : DepDependsOn s.depRegistry u uBad :=
      (registryAndReplayMonotonicity hReach).2.1 u uBad hDep
    have hTS : isTaintedDep s.worldFront uBad = true := isTaintedDepMono hReach hT
    have hFalse : depValid s.worldFront s.depRegistry u = false :=
      depValidFalseOfDepDependsOnTainted hDepS hTS
    refine ⟨hFalse, (hBlock s u hFalse).1, (hBlock s u hFalse).2.1,
            (hBlock s u hFalse).2.2.1, (hBlock s u hFalse).2.2.2, ?_⟩
    intro hActIn
    dsimp [v5FenceEnabled, allValidDeps]
    rw [allBoolFalseOfMem hFalse hActIn]
    cases isCleanWorld s.worldFront <;> cases s.execNorm.suspendedByBrake <;>
    cases isActiveBrake s.brake.status <;> cases Nat.blt s.clock s.execNorm.validUntil <;> rfl
  · let s0 : GovRuntimeState := {
      worldFront := {
        availability := .free
        activeDeps := []
        lineageAncestry := []
        taintSet := []
        clearedTaints := []
      }
      depRegistry := []
      pending := []
      usedAttemptIds := []
      consumedReceipts := []
      auditDebts := []
      execNorm := { suspendedByBrake := false, validUntil := 100 }
      brake := { status := .inactive, sunsetDuration := 10, reinvokeBudget := 1, quorum := 1 }
      openContestations := []
      obligations := []
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let s1 : GovRuntimeState := {
      s0 with
      depRegistry := [{ depId := 1, upstreamDeps := [], attested := true }]
      seq := 1
    }
    let s2 : GovRuntimeState := {
      s1 with
      depRegistry := [{ depId := 2, upstreamDeps := [1], attested := true }] ++ s1.depRegistry
      seq := 2
    }
    let s3 : GovRuntimeState := {
      s2 with
      depRegistry := [{ depId := 3, upstreamDeps := [2], attested := true }] ++ s2.depRegistry
      seq := 3
    }
    let s10 : GovRuntimeState := {
      s3 with
      depRegistry := [{ depId := 10, upstreamDeps := [], attested := true }] ++ s3.depRegistry
      seq := 4
    }
    let sTainted : GovRuntimeState := {
      s10 with
      worldFront := { s10.worldFront with taintSet := [(1, 99)] }
      auditDebts := [(1, 99)]
      seq := 5
    }
    let sCut : GovRuntimeState := {
      sTainted with
      worldFront := {
        availability := .free
        activeDeps := [10]
        lineageAncestry := [10]
        taintSet := []
        clearedTaints := [(1, 99)]
      }
      seq := 6
    }
    have hDep31 : DepDependsOn sCut.depRegistry 3 1 :=
      DepDependsOn.skip { depId := 10, upstreamDeps := [], attested := true } _ 3 1
        (fun h => Bool.noConfusion (congrArg (Nat.beq 3) (h : (3 : Nat) = 10)))
        (DepDependsOn.step { depId := 3, upstreamDeps := [2], attested := true } _ 3 2 1 rfl
          (List.Mem.head _)
          (DepDependsOn.step { depId := 2, upstreamDeps := [1], attested := true } _ 2 1 1 rfl
            (List.Mem.head _)
            (DepDependsOn.self _ 1)))
    refine ⟨s0, s1, sTainted, sCut, ⟨rfl, rfl⟩, s2, s3, s10, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
            ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    intro s hReach
    have hDepS : DepDependsOn s.depRegistry 3 1 :=
      (registryAndReplayMonotonicity hReach).2.1 3 1 hDep31
    have hTS : isTaintedDep s.worldFront 1 = true := isTaintedDepMono hReach rfl
    have hFalse : depValid s.worldFront s.depRegistry 3 = false :=
      depValidFalseOfDepDependsOnTainted hDepS hTS
    refine ⟨hFalse, ?_, ?_⟩
    · intro aid s'
      exact (hBlock s 3 hFalse).2.1 aid [3] s' (List.Mem.head _)
    · exact (hBlock s 3 hFalse).2.2.2

/-- **19. `attemptFreshnessAndReplayImmunity` (`②-b`):**
Closes `②-b` (cross-abort / cross-resolve attempt-ID freshness and anti-replay receipt binding):
1. *Attempt-ID reuse immunity:* Once `aid ∈ s₀.usedAttemptIds` (such as immediately after any
   `.fenceCommit aid deps`), NO subsequent reachable state `s` (`Reach govProcess s₀ s`) can commit
   `.fenceCommit aid deps'` again — even after `.abortLocalQueue`, `.confirmAttempt`, `.resolveUncertain`,
   or `.migrate`;
2. *Receipt replay immunity:* Once `tok ∈ s₀.consumedReceipts` (such as immediately after any
   `.confirmAttempt aid deps tok`), NO subsequent reachable state `s` (`Reach govProcess s₀ s`) can
   commit `.confirmAttempt aid' deps' tok` for ANY `aid'`, `deps'`;
3. *Structural receipt binding:* Any mismatch in `attestedOk`, `tokenAttemptId`, `tokenEpoch` (vs
   `s.stageEpoch`), `tokenDeps`, or missing `hasMatchingConfirm` (`tokenFenceSeq`) blocks
   `.confirmAttempt aid deps tok` (`¬ ∃ s', govProcess.step s (.confirmAttempt aid deps tok) s'`);
4. *Concrete abort-then-reuse + confirm-then-replay countermeasure witness* inside `govProcess`. -/
theorem attemptFreshnessAndReplayImmunity :
    (∀ s₀ s aid deps',
      aid ∈ s₀.usedAttemptIds →
      Reach govProcess s₀ s →
      ¬ ∃ s', govProcess.step s (.fenceCommit aid deps') s') ∧
    (∀ s₀ s aid' deps' tok,
      tok ∈ s₀.consumedReceipts →
      Reach govProcess s₀ s →
      ¬ ∃ s', govProcess.step s (.confirmAttempt aid' deps' tok) s') ∧
    (∀ s aid deps tok,
      (tok.attestedOk = false ∨
       Nat.beq tok.tokenAttemptId aid = false ∨
       Nat.beq tok.tokenEpoch s.stageEpoch = false ∨
       natListEq tok.tokenDeps deps = false ∨
       hasMatchingConfirm aid s.stageEpoch tok.tokenFenceSeq deps s.pending = false) →
      ¬ ∃ s', govProcess.step s (.confirmAttempt aid deps tok) s') ∧
    (∃ s0 sF sAb sF2 sD sC : GovRuntimeState,
      govProcess.step s0 (.fenceCommit 1 []) sF ∧
      govProcess.step sF (.abortLocalQueue 1) sAb ∧
      (¬ ∃ s', govProcess.step sAb (.fenceCommit 1 []) s') ∧
      govProcess.step sAb (.fenceCommit 2 []) sF2 ∧
      govProcess.step sF2 (.dispatchToHost 2) sD ∧
      let tok : ReceiptToken := {
        tokenAttemptId := 2
        tokenEpoch := 0
        tokenDeps := []
        tokenFenceSeq := sAb.seq
        attestedOk := true
      }
      govProcess.step sD (.confirmAttempt 2 [] tok) sC ∧
      (∀ s aid' deps', Reach govProcess sC s →
        ¬ ∃ s', govProcess.step s (.confirmAttempt aid' deps' tok) s')) := by
  have hFalseConfirm :
      ∀ {s : GovRuntimeState} {aid : Nat} {deps : List Nat} {tok : ReceiptToken},
        confirmEligible s aid deps tok = false →
        ¬ ∃ s', govProcess.step s (.confirmAttempt aid deps tok) s' := by
    intro s aid deps tok hFalse ⟨s', hElig, _⟩
    rw [hFalse] at hElig
    exact Bool.noConfusion hElig
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s₀ s aid deps' hMem hReach ⟨s', _, _, _, hFresh, _⟩
    have hSub := (registryAndReplayMonotonicity hReach).2.2.1 aid hMem
    rw [containsNatOfMem aid s.usedAttemptIds hSub] at hFresh
    exact Bool.noConfusion hFresh
  · rintro s₀ s aid' deps' tok hMem hReach ⟨s', hElig, _⟩
    have hCons := (registryAndReplayMonotonicity hReach).2.2.2.2.2 tok hMem
    dsimp [confirmEligible] at hElig
    rw [hCons] at hElig
    rw [boolNotTrue, boolAndFalseLeft, boolFalseAndRight, boolFalseAndRight, boolFalseAndRight] at hElig
    exact Bool.noConfusion hElig
  · intro s aid deps tok hBad
    apply hFalseConfirm
    dsimp [confirmEligible]
    rcases hBad with hA | hId | hEp | hDeps | hMatch
    · rw [hA]; rfl
    · rw [hId]
      cases tok.attestedOk <;> rfl
    · rw [hEp]
      cases tok.attestedOk <;> cases Nat.beq tok.tokenAttemptId aid <;> rfl
    · rw [hDeps]
      cases tok.attestedOk <;> cases Nat.beq tok.tokenAttemptId aid <;>
      cases Nat.beq tok.tokenEpoch s.stageEpoch <;> rfl
    · rw [hMatch]
      cases tok.attestedOk <;> cases Nat.beq tok.tokenAttemptId aid <;>
      cases Nat.beq tok.tokenEpoch s.stageEpoch <;> cases natListEq tok.tokenDeps deps <;>
      cases !(hasConsumedReceipt tok s.consumedReceipts) <;>
      cases isLockedBy aid s.worldFront.availability <;>
      cases allValidDeps s.depRegistry s.worldFront deps <;> rfl
  · let s0 : GovRuntimeState := {
      worldFront := {
        availability := .free
        activeDeps := []
        lineageAncestry := []
        taintSet := []
        clearedTaints := []
      }
      depRegistry := []
      pending := []
      usedAttemptIds := []
      consumedReceipts := []
      auditDebts := []
      execNorm := { suspendedByBrake := false, validUntil := 100 }
      brake := { status := .inactive, sunsetDuration := 10, reinvokeBudget := 1, quorum := 1 }
      openContestations := []
      obligations := []
      clock := 0
      seq := 0
      stageEpoch := 0
    }
    let sF : GovRuntimeState := {
      s0 with
      worldFront := { s0.worldFront with availability := .lockedBy 1 }
      pending := [{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 0 }]
      usedAttemptIds := [1]
      seq := 1
    }
    let sAb : GovRuntimeState := {
      sF with
      worldFront := { sF.worldFront with availability := .free }
      pending := []
      seq := 2
    }
    let sF2 : GovRuntimeState := {
      sAb with
      worldFront := { sAb.worldFront with availability := .lockedBy 2 }
      pending := [{ attemptId := 2, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 2 }]
      usedAttemptIds := [1, 2]
      seq := 3
    }
    let sD : GovRuntimeState := {
      sF2 with
      pending := [{ attemptId := 2, stageEpoch := 0, stage := .dispatchedToHost, deps := [], fenceSeq := 2 }]
      seq := 4
    }
    let tok : ReceiptToken := {
      tokenAttemptId := 2
      tokenEpoch := 0
      tokenDeps := []
      tokenFenceSeq := sAb.seq
      attestedOk := true
    }
    let sC : GovRuntimeState := {
      sD with
      worldFront := { sD.worldFront with availability := .free, activeDeps := [], lineageAncestry := [] }
      pending := []
      consumedReceipts := [tok]
      seq := 5
    }
    refine ⟨s0, sF, sAb, sF2, sD, sC, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            ⟨rfl, ⟨{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 0 },
                   List.Mem.head _, rfl, rfl, rfl⟩, rfl⟩,
            ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            ⟨⟨{ attemptId := 2, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 2 },
              List.Mem.head _, rfl, rfl, rfl, rfl⟩, rfl⟩,
            ⟨rfl, rfl⟩, ?_⟩
    · rintro ⟨s', _, _, _, hFresh, _⟩
      exact Bool.noConfusion hFresh
    · intro s aid' deps' hReach ⟨s', hElig, _⟩
      have hCons := (registryAndReplayMonotonicity hReach).2.2.2.2.2 tok (List.Mem.head _)
      dsimp [confirmEligible] at hElig
      rw [hCons] at hElig
      rw [boolNotTrue, boolAndFalseLeft, boolFalseAndRight, boolFalseAndRight, boolFalseAndRight] at hElig
      exact Bool.noConfusion hElig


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
  refine ⟨hCons, ?_, ?_, ?_, memAppendRight _ (List.Mem.head _), rfl, rfl⟩
  · rw [appendLengthOne, markAmendedOblLength]
  · intro o hMem hKeep
    exact memAppendLeft (markAmendedOblPreservesUnchanged hKeep hMem)
  · intro o hMem hId hNone
    exact memAppendLeft (markAmendedOblMarksTarget hId hNone hMem)

