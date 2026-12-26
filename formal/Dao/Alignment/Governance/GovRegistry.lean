import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovInvariants

set_option genInjectivity false

/-!
# Governance dependency registry and anti-replay checks

**Main theorem.** `attemptFreshnessAndReplayImmunity`: Previously used attempt identifiers cannot be replayed along any reachable governance transition.

**Proved inside this model:**
Positive transitive dependency registry (`②-a`) and structural attempt-ID freshness / anti-replay
receipt binding (`②-b`).

**External assumptions & scope:**
Models structural receipt tokens; assumes faithful transport of `attemptId` and `stageEpoch`.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovRegistry

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants

private theorem boolNotTrue : (!true) = false := rfl
private theorem boolAndFalseLeft : ∀ a : Bool, (a && false) = false
  | false => rfl
  | true => rfl
private theorem boolFalseAndRight (a : Bool) : (false && a) = false := rfl

/-! ## 5. Positive Transitive Dependency Registry & Structural Anti-Replay (`②-a` & `②-b`)

*(External-boundary note: `registerDep.registerAuth` and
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



end Dao.Alignment.Governance.GovRegistry
