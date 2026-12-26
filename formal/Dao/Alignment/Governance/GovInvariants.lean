import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Governance.GovState

set_option genInjectivity false

/-!
# Universal invariants and sovereignty boundaries for governance

**Main theorem.** `humanSovereigntyBoundary`: From any brake-suspended state, the non-human governance sub-process cannot leave the suspended region.

**Proved inside this model:**
`DepDependsOn`, universal reachability invariants, clock-pumping immunity, ledger monotonicity,
and sovereignty boundary theorems over `GovState`.

**External assumptions & scope:**
Holds along reachable transitions of `govProcess`; external host obedience to action guards is
assumed.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovInvariants

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Governance.GovState

/-! ## 3. Universal Invariant & Sovereignty Theorems -/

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

theorem beqSelf : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqSelf n

theorem eqOfBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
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

theorem boolAndLeft : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem boolAndRight : ∀ {a b : Bool}, (a && b) = true → b = true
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

theorem hasConsumedReceiptOfMem {tok : ReceiptToken} :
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

theorem allBoolFalseOfMem {p : Nat → Bool} {x : Nat} (hx : p x = false) :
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

theorem depValidFalseOfDepDependsOnTainted {w : WorldNode} {reg : List DepEntry}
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

theorem pairHasFirstOfMem {u r : Nat} :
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

theorem taintUnionTraceMonotonicity {u r : Nat} {s₀ s : GovRuntimeState}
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


end Dao.Alignment.Governance.GovInvariants
