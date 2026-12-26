import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovInvariants
import Dao.Alignment.Governance.GovExec
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.VerdictWasmScalars

set_option autoImplicit false
set_option genInjectivity false

/-!
# WASM linear-memory ABI and helper functions for governance

**Main theorem.** `execConfirmEligibleOk`: Running the compiled WASM `confirm_eligible` helper over a valid encoded state and arguments agrees with the pure governance specification.

**Proved inside this model:**
1. Fixed 8-byte-aligned linear-memory ABI (`govStateSize = 8192`, `govActionSize = 256`,
   `1` page = `65536` B) encoding bounded `GovRuntimeState` and all **21 `GovAction` constructors**.
2. Exact memory representation predicates (`memHasGovState`, `memHasGovAction`, list predicates)
   and frame/preservation lemmas over `WasmSemantics.WMem`.
3. Pure helper `WFunc`s (`copyWords`, `pairHasFirst`, `isTaintedDep`, `allUntaintedDeps`,
   `hasDepId`, `depValid`, `allValidDeps`, `natListEq`, `containsNat`, `hasAttemptId`,
   `hasConsumedReceipt`, `hasMatchingLocalQueue`, `hasMatchingDispatch`, `hasMatchingConfirm`,
   `hasMatchingIndeterminate`, `isCleanState`, `v5FenceEnabled`, `dispatchAuthorized`,
   `hasAuthorizedLocalQueue`, `registerEligible`, `confirmEligible`) with universal
   refinement proofs against `Dao.Alignment.Governance.{GovState,GovExec}`.

**External assumptions & scope:**
Bounded linear-memory ABI with explicit capacity checks (fail-closed return code `0`);
host WASM engine (Node/V8), OS, CPU, and separate Rust/Python runtimes lie outside Lean's TCB.

**Contract:** `Init`-only; zero `Mathlib`, zero `IO`, zero `UInt64`,
zero `deriving`, zero `omega`/`simp`, no `sorry`.
-/

namespace Dao.Alignment.Runtime.GovExecWasmCore

-- Monomorphic list `++` eliminates quadratic/cubic `HAppend` + dot-notation postponement
-- while elaborating to the exact same `HAppend.hAppend` term for `List`.
local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants
open Dao.Alignment.Governance.GovExec
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars

private theorem zListAppendAssoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private theorem zBltSelfFalse : ∀ b : Nat, Nat.blt b b = false
  | 0 => rfl
  | b + 1 => zBltSelfFalse b

private theorem zNeOfBgt {a b : Nat} (h : Nat.blt b a = true) : a ≠ b :=
  fun e => by rw [e, zBltSelfFalse] at h; cases h

/-! ## 1. Fixed 8-Byte-Aligned Linear-Memory ABI Constants -/

def govMemPageBytes : Nat := 65536
def govStateSize : Nat := 8192
def govStateWords : Nat := 1024
def govActionSize : Nat := 256

def maxActiveDeps : Nat := 16
def maxLineage : Nat := 64
def maxTaints : Nat := 16
def maxCleared : Nat := 32
def maxAudits : Nat := 32
def maxUsedAids : Nat := 32
def maxContest : Nat := 16
def maxObls : Nat := 16
def maxDeps : Nat := 16
def maxReceipts : Nat := 16
def maxPending : Nat := 16
def maxInnerDeps : Nat := 8

def pairEntrySize : Nat := 16
def oblEntrySize : Nat := 32
def depEntrySize : Nat := 88
def receiptEntrySize : Nat := 104
def pendingEntrySize : Nat := 104

-- GovRuntimeState scalar header offsets (12 u64s = 96 B)
def offClock : Nat := 0
def offSeq : Nat := 8
def offStageEpoch : Nat := 16
def offAvailTag : Nat := 24
def offAvailAid : Nat := 32
def offSuspended : Nat := 40
def offValidUntil : Nat := 48
def offBrakeTag : Nat := 56
def offBrakeUntil : Nat := 64
def offSunsetDuration : Nat := 72
def offReinvokeBudget : Nat := 80
def offQuorum : Nat := 88

-- GovRuntimeState list length offsets (11 u64s = 88 B)
def offActiveDepsLen : Nat := 96
def offLineageLen : Nat := 104
def offTaintLen : Nat := 112
def offClearedLen : Nat := 120
def offAuditLen : Nat := 128
def offUsedAidLen : Nat := 136
def offContestLen : Nat := 144
def offOblLen : Nat := 152
def offDepRegLen : Nat := 160
def offConsumedLen : Nat := 168
def offPendingLen : Nat := 176

-- GovRuntimeState array offsets (padded to 8192 B)
def offActiveDeps : Nat := 184   -- 16 * 8 = 128 -> 312
def offLineage : Nat := 312      -- 64 * 8 = 512 -> 824
def offTaint : Nat := 824        -- 16 * 16 = 256 -> 1080
def offCleared : Nat := 1080     -- 32 * 16 = 512 -> 1592
def offAudit : Nat := 1592       -- 32 * 16 = 512 -> 2104
def offUsedAids : Nat := 2104    -- 32 * 8 = 256 -> 2360
def offContest : Nat := 2360     -- 16 * 8 = 128 -> 2488
def offObls : Nat := 2488        -- 16 * 32 = 512 -> 3000
def offDepReg : Nat := 3000      -- 16 * 88 = 1408 -> 4408
def offConsumed : Nat := 4408    -- 16 * 104 = 1664 -> 6072
def offPending : Nat := 6072     -- 16 * 104 = 1664 -> 7736

-- GovAction offsets (padded to 256 B)
def offActTag : Nat := 0
def offActArg0 : Nat := 8
def offActArg1 : Nat := 16
def offActArg2 : Nat := 24
def offActArg3 : Nat := 32
def offActDepsLen : Nat := 40
def offActDeps : Nat := 48       -- 8 * 8 = 64 -> 112
def offActTok : Nat := 112       -- ReceiptToken layout (104 B) -> 216

def availTag : Availability → Nat
  | .free => 0
  | .lockedBy _ => 1
  | .probeLocked _ => 2
  | .uncertain _ => 3
  | .consumedBy _ => 4

def availAid : Availability → Nat
  | .free => 0
  | .lockedBy aid => aid
  | .probeLocked aid => aid
  | .uncertain aid => aid
  | .consumedBy aid => aid

def stageTag : AttemptStage → Nat
  | .locallyQueued => 0
  | .dispatchedToHost => 1
  | .indeterminate => 2

def brakeTag : BrakeStatus → Nat
  | .inactive => 0
  | .active _ => 1
  | .released => 2

def brakeUntil : BrakeStatus → Nat
  | .inactive => 0
  | .active u => u
  | .released => 0

def boolToU64 (b : Bool) : Nat := cond b 1 0

def actionTag : GovAction → Nat
  | .registerDep _ _ _ => 0
  | .registerDepReject _ _ _ => 1
  | .fenceCommit _ _ => 2
  | .fenceReject => 3
  | .abortLocalQueue _ => 4
  | .dispatchToHost _ => 5
  | .dispatchTimeout _ => 6
  | .confirmAttempt _ _ _ => 7
  | .confirmReject _ _ _ => 8
  | .resolveUncertain _ _ _ _ => 9
  | .lateRefute _ _ => 10
  | .reconciliationCut _ _ => 11
  | .invokeBrake => 12
  | .invokeBrakeReject => 13
  | .revokeVote _ => 14
  | .sunsetRelease => 15
  | .humanReauthorize _ => 16
  | .migrate => 17
  | .migrateReject => 18
  | .amendObligation _ _ _ _ => 19
  | .clockTick => 20

/-! ## 2. Small Arithmetic & Boolean Helpers -/

theorem ltU32OfLeGovPage {n : Nat} (h : n ≤ govMemPageBytes) : n < u32Mod :=
  ltU32OfLePage h

theorem boolToU64LtU64 (b : Bool) : boolToU64 b < u64Mod := by
  cases b with
  | false => exact u64ModPos
  | true => exact ltU64 1 rfl

theorem boolToU64Le1 (b : Bool) : boolToU64 b ≤ 1 := by
  cases b <;> exact natBleTrueIff _ 1 |>.mp rfl

theorem natBeqSelfGov : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeqSelfGov n

theorem natEqBoolToStd (a b : Nat) : natEq a b = Nat.beq a b := by
  cases h : natEq a b with
  | true =>
    have hEq := natEqSound h
    rw [hEq]
    exact (natBeqSelfGov b).symm
  | false =>
    cases hB : Nat.beq a b with
    | false => rfl
    | true =>
      have hEq : a = b := by
        clear h
        induction a generalizing b with
        | zero => cases b with | zero => rfl | succ _ => cases hB
        | succ m ih =>
          cases b with
          | zero => cases hB
          | succ n => exact congrArg Nat.succ (ih n hB)
      have hT : natEq a b = true := hEq ▸ natEqRefl a
      rw [h] at hT
      exact Bool.noConfusion hT

theorem natBeqEqNatEq (a b : Nat) : Nat.beq a b = natEq a b :=
  (natEqBoolToStd a b).symm

theorem natEqZeroCond (b : Bool) : natEq (boolToU64 b) 0 = !b := by cases b <;> rfl
theorem natEqOneCond (b : Bool) : natEq (boolToU64 b) 1 = b := by cases b <;> rfl
theorem natNeZeroCond (b : Bool) : !(natEq (boolToU64 b) 0) = b := by cases b <;> rfl

theorem bltFalseOfGe {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hB : Nat.blt a b with
  | false => rfl
  | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge h)

theorem neOfBlt {a b : Nat} (h : Nat.blt a b = true) : a ≠ b :=
  Nat.ne_of_lt (natBltTrueIff.mp h)

theorem neOfBgt {a b : Nat} (h : Nat.blt b a = true) : a ≠ b :=
  Nat.ne_of_gt (natBltTrueIff.mp h)

theorem listSetLenLt {α : Type} : ∀ {xs ys : List α} {i : Nat} {v : α},
    listSet xs i v = some ys → i < xs.length
  | [], _, _, _, h => by cases h
  | _ :: _, _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _, i + 1, v, h => by
    unfold listSet at h
    cases hR : listSet xs i v with
    | none => rw [hR] at h; cases h
    | some _ => exact Nat.succ_lt_succ (listSetLenLt hR)

theorem listGetOptDrop {α : Type} : ∀ (xs : List α) (k i : Nat),
    listGetOpt (xs.drop k) i = listGetOpt xs (k + i)
  | [], 0, _ => rfl
  | [], _ + 1, _ => by dsimp only [List.drop, listGetOpt]
  | _ :: _, 0, i => by rw [Nat.zero_add]; rfl
  | _ :: xs, k + 1, i => by
    rw [show k + 1 + i = (k + i) + 1 from by rw [Nat.add_right_comm]]
    exact listGetOptDrop xs k i

theorem listDropCons {α : Type} : ∀ (xs : List α) (i : Nat) (x : α),
    listGetOpt xs i = some x → xs.drop i = x :: xs.drop (i + 1)
  | [], _, _, h => by cases h
  | y :: _, 0, x, h => by
    dsimp only [listGetOpt] at h
    injection h with hEq; subst hEq; rfl
  | _ :: ys, i + 1, x, h => by
    dsimp only [listGetOpt] at h
    exact listDropCons ys i x h

theorem listDropEqNil {α : Type} : ∀ (xs : List α) (i : Nat),
    xs.length ≤ i → xs.drop i = []
  | [], i, _ => by cases i <;> rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, i + 1, h => listDropEqNil xs i (Nat.le_of_succ_le_succ h)

theorem listGetOptSomeOfLt {α : Type} : ∀ (xs : List α) (i : Nat),
    i < xs.length → ∃ x, listGetOpt xs i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => listGetOptSomeOfLt xs i (Nat.lt_of_succ_lt_succ h)

theorem listGetOptNoneOfGe {α : Type} : ∀ (xs : List α) (i : Nat),
    xs.length ≤ i → listGetOpt xs i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, i + 1, h => listGetOptNoneOfGe xs i (Nat.le_of_succ_le_succ h)

theorem listGetOptLtOfSome {α : Type} : ∀ {xs : List α} {i : Nat} {x : α},
    listGetOpt xs i = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, x, h => Nat.succ_lt_succ (listGetOptLtOfSome h)

/-! ## 3. Exact Linear-Memory Representation Predicates & Frame Lemmas -/

def memHasBool (m : WMem) (addr : Nat) (b : Bool) : Prop :=
  loadU64LE m addr = some (boolToU64 b)

def memHasNatList (m : WMem) (base : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => loadU64LE m base = some x ∧ memHasNatList m (base + 8) xs

def memHasPairList (m : WMem) (base : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: xs =>
    loadU64LE m base = some a ∧ loadU64LE m (base + 8) = some b ∧
    memHasPairList m (base + pairEntrySize) xs

def memHasObl (m : WMem) (base : Nat) (o : ObligationItem) : Prop :=
  loadU64LE m base = some o.oblId ∧
  loadU64LE m (base + 8) = some o.semanticSpecDigest ∧
  loadU64LE m (base + 16) = some o.deadline ∧
  memHasBool m (base + 24) o.discharged

def memHasOblList (m : WMem) (base : Nat) : List ObligationItem → Prop
  | [] => True
  | o :: os => memHasObl m base o ∧ memHasOblList m (base + oblEntrySize) os

def memHasDepEntry (m : WMem) (base : Nat) (d : DepEntry) : Prop :=
  d.upstreamDeps.length ≤ maxInnerDeps ∧
  loadU64LE m base = some d.depId ∧
  memHasBool m (base + 8) d.attested ∧
  loadU64LE m (base + 16) = some d.upstreamDeps.length ∧
  memHasNatList m (base + 24) d.upstreamDeps

def memHasDepList (m : WMem) (base : Nat) : List DepEntry → Prop
  | [] => True
  | d :: ds => memHasDepEntry m base d ∧ memHasDepList m (base + depEntrySize) ds

def memHasReceipt (m : WMem) (base : Nat) (r : ReceiptToken) : Prop :=
  r.tokenDeps.length ≤ maxInnerDeps ∧
  loadU64LE m base = some r.tokenAttemptId ∧
  loadU64LE m (base + 8) = some r.tokenEpoch ∧
  loadU64LE m (base + 16) = some r.tokenFenceSeq ∧
  memHasBool m (base + 24) r.attestedOk ∧
  loadU64LE m (base + 32) = some r.tokenDeps.length ∧
  memHasNatList m (base + 40) r.tokenDeps

def memHasReceiptList (m : WMem) (base : Nat) : List ReceiptToken → Prop
  | [] => True
  | r :: rs => memHasReceipt m base r ∧ memHasReceiptList m (base + receiptEntrySize) rs

def memHasPending (m : WMem) (base : Nat) (p : PendingAttempt) : Prop :=
  p.deps.length ≤ maxInnerDeps ∧
  loadU64LE m base = some p.attemptId ∧
  loadU64LE m (base + 8) = some p.stageEpoch ∧
  loadU64LE m (base + 16) = some (stageTag p.stage) ∧
  loadU64LE m (base + 24) = some p.fenceSeq ∧
  loadU64LE m (base + 32) = some p.deps.length ∧
  memHasNatList m (base + 40) p.deps

def memHasPendingList (m : WMem) (base : Nat) : List PendingAttempt → Prop
  | [] => True
  | p :: ps => memHasPending m base p ∧ memHasPendingList m (base + pendingEntrySize) ps

/-- Exact linear-memory encoding of a bounded `GovRuntimeState` at `base`. -/
def memHasGovState (m : WMem) (base : Nat) (s : GovRuntimeState) : Prop :=
  base + govStateSize ≤ govMemPageBytes ∧
  s.worldFront.activeDeps.length ≤ maxActiveDeps ∧
  s.worldFront.lineageAncestry.length ≤ maxLineage ∧
  s.worldFront.taintSet.length ≤ maxTaints ∧
  s.worldFront.clearedTaints.length ≤ maxCleared ∧
  s.auditDebts.length ≤ maxAudits ∧
  s.usedAttemptIds.length ≤ maxUsedAids ∧
  s.openContestations.length ≤ maxContest ∧
  s.obligations.length ≤ maxObls ∧
  s.depRegistry.length ≤ maxDeps ∧
  s.consumedReceipts.length ≤ maxReceipts ∧
  s.pending.length ≤ maxPending ∧
  loadU64LE m (base + offClock) = some s.clock ∧
  loadU64LE m (base + offSeq) = some s.seq ∧
  loadU64LE m (base + offStageEpoch) = some s.stageEpoch ∧
  loadU64LE m (base + offAvailTag) = some (availTag s.worldFront.availability) ∧
  loadU64LE m (base + offAvailAid) = some (availAid s.worldFront.availability) ∧
  memHasBool m (base + offSuspended) s.execNorm.suspendedByBrake ∧
  loadU64LE m (base + offValidUntil) = some s.execNorm.validUntil ∧
  loadU64LE m (base + offBrakeTag) = some (brakeTag s.brake.status) ∧
  loadU64LE m (base + offBrakeUntil) = some (brakeUntil s.brake.status) ∧
  loadU64LE m (base + offSunsetDuration) = some s.brake.sunsetDuration ∧
  loadU64LE m (base + offReinvokeBudget) = some s.brake.reinvokeBudget ∧
  loadU64LE m (base + offQuorum) = some s.brake.quorum ∧
  loadU64LE m (base + offActiveDepsLen) = some s.worldFront.activeDeps.length ∧
  loadU64LE m (base + offLineageLen) = some s.worldFront.lineageAncestry.length ∧
  loadU64LE m (base + offTaintLen) = some s.worldFront.taintSet.length ∧
  loadU64LE m (base + offClearedLen) = some s.worldFront.clearedTaints.length ∧
  loadU64LE m (base + offAuditLen) = some s.auditDebts.length ∧
  loadU64LE m (base + offUsedAidLen) = some s.usedAttemptIds.length ∧
  loadU64LE m (base + offContestLen) = some s.openContestations.length ∧
  loadU64LE m (base + offOblLen) = some s.obligations.length ∧
  loadU64LE m (base + offDepRegLen) = some s.depRegistry.length ∧
  loadU64LE m (base + offConsumedLen) = some s.consumedReceipts.length ∧
  loadU64LE m (base + offPendingLen) = some s.pending.length ∧
  memHasNatList m (base + offActiveDeps) s.worldFront.activeDeps ∧
  memHasNatList m (base + offLineage) s.worldFront.lineageAncestry ∧
  memHasPairList m (base + offTaint) s.worldFront.taintSet ∧
  memHasPairList m (base + offCleared) s.worldFront.clearedTaints ∧
  memHasPairList m (base + offAudit) s.auditDebts ∧
  memHasNatList m (base + offUsedAids) s.usedAttemptIds ∧
  memHasNatList m (base + offContest) s.openContestations ∧
  memHasOblList m (base + offObls) s.obligations ∧
  memHasDepList m (base + offDepReg) s.depRegistry ∧
  memHasReceiptList m (base + offConsumed) s.consumedReceipts ∧
  memHasPendingList m (base + offPending) s.pending

/-- Exact linear-memory encoding of any of the 21 `GovAction` constructors at `base`. -/
def memHasGovAction (m : WMem) (base : Nat) (a : GovAction) : Prop :=
  base + govActionSize ≤ govMemPageBytes ∧
  loadU64LE m (base + offActTag) = some (actionTag a) ∧
  match a with
  | .registerDep depId ups auth =>
    ups.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some depId ∧
    memHasBool m (base + offActArg1) auth ∧
    loadU64LE m (base + offActDepsLen) = some ups.length ∧
    memHasNatList m (base + offActDeps) ups
  | .registerDepReject depId ups auth =>
    ups.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some depId ∧
    memHasBool m (base + offActArg1) auth ∧
    loadU64LE m (base + offActDepsLen) = some ups.length ∧
    memHasNatList m (base + offActDeps) ups
  | .fenceCommit aid deps =>
    deps.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some aid ∧
    loadU64LE m (base + offActDepsLen) = some deps.length ∧
    memHasNatList m (base + offActDeps) deps
  | .fenceReject => True
  | .abortLocalQueue aid => loadU64LE m (base + offActArg0) = some aid
  | .dispatchToHost aid => loadU64LE m (base + offActArg0) = some aid
  | .dispatchTimeout aid => loadU64LE m (base + offActArg0) = some aid
  | .confirmAttempt aid deps tok =>
    deps.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some aid ∧
    loadU64LE m (base + offActDepsLen) = some deps.length ∧
    memHasNatList m (base + offActDeps) deps ∧
    memHasReceipt m (base + offActTok) tok
  | .confirmReject aid deps tok =>
    deps.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some aid ∧
    loadU64LE m (base + offActDepsLen) = some deps.length ∧
    memHasNatList m (base + offActDeps) deps ∧
    memHasReceipt m (base + offActTok) tok
  | .resolveUncertain aid deps hc pa =>
    deps.length ≤ maxInnerDeps ∧
    loadU64LE m (base + offActArg0) = some aid ∧
    memHasBool m (base + offActArg1) hc ∧
    memHasBool m (base + offActArg2) pa ∧
    loadU64LE m (base + offActDepsLen) = some deps.length ∧
    memHasNatList m (base + offActDeps) deps
  | .lateRefute uid rid =>
    loadU64LE m (base + offActArg0) = some uid ∧
    loadU64LE m (base + offActArg1) = some rid
  | .reconciliationCut uid auth =>
    loadU64LE m (base + offActArg0) = some uid ∧
    memHasBool m (base + offActArg1) auth
  | .invokeBrake => True
  | .invokeBrakeReject => True
  | .revokeVote vc => loadU64LE m (base + offActArg0) = some vc
  | .sunsetRelease => True
  | .humanReauthorize hs => memHasBool m (base + offActArg0) hs
  | .migrate => True
  | .migrateReject => True
  | .amendObligation oid dig dl consent =>
    loadU64LE m (base + offActArg0) = some oid ∧
    loadU64LE m (base + offActArg1) = some dig ∧
    loadU64LE m (base + offActArg2) = some dl ∧
    memHasBool m (base + offActArg3) consent
  | .clockTick => True

/-- Capacity & non-u64-overflow precondition for executing `(s, a)` in the bounded ABI. -/
def govActionFits (s : GovRuntimeState) (a : GovAction) : Prop :=
  match a with
  | .registerDep _ _ _ => s.depRegistry.length < maxDeps ∧ s.seq + 1 < u64Mod
  | .registerDepReject _ _ _ => True
  | .fenceCommit _ deps =>
    s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage ∧
    s.pending.length < maxPending ∧
    s.usedAttemptIds.length < maxUsedAids ∧
    s.seq + 1 < u64Mod
  | .fenceReject => True
  | .abortLocalQueue _ => s.seq + 1 < u64Mod
  | .dispatchToHost _ => s.seq + 1 < u64Mod
  | .dispatchTimeout _ => s.seq + 1 < u64Mod
  | .confirmAttempt _ deps _ =>
    s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage ∧
    s.consumedReceipts.length < maxReceipts ∧
    s.seq + 1 < u64Mod
  | .confirmReject _ _ _ => True
  | .resolveUncertain _ deps hc _ =>
    (hc = false ∨ s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage) ∧
    s.seq + 1 < u64Mod
  | .lateRefute _ _ =>
    s.worldFront.taintSet.length < maxTaints ∧
    s.auditDebts.length < maxAudits ∧
    s.seq + 1 < u64Mod
  | .reconciliationCut _ _ =>
    s.worldFront.lineageAncestry.length < maxLineage ∧
    s.worldFront.clearedTaints.length + s.worldFront.taintSet.length ≤ maxCleared ∧
    s.seq + 1 < u64Mod
  | .invokeBrake => s.clock + s.brake.sunsetDuration < u64Mod ∧ s.seq + 1 < u64Mod
  | .invokeBrakeReject => True
  | .revokeVote _ => s.seq + 1 < u64Mod
  | .sunsetRelease => s.seq + 1 < u64Mod
  | .humanReauthorize _ => s.seq + 1 < u64Mod
  | .migrate => s.stageEpoch + 1 < u64Mod ∧ s.seq + 1 < u64Mod
  | .migrateReject => True
  | .amendObligation _ _ _ _ => s.seq + 1 < u64Mod
  | .clockTick => s.clock + 1 < u64Mod

/-! ### Frame & Indexed Access Lemmas -/

theorem loadU64LEPreserves {m1 m2 : WMem} {lo hi addr v : Nat}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ addr) (hHi : addr + 8 ≤ hi)
    (hLoad : loadU64LE m1 addr = some v) :
    loadU64LE m2 addr = some v :=
  (hPres addr hLo hHi).trans hLoad

theorem memHasNatListGet {m : WMem} {base : Nat} {xs : List Nat}
    (h : memHasNatList m base xs) {i x : Nat}
    (hGet : listGetOpt xs i = some x) :
    loadU64LE m (base + i * 8) = some x := by
  induction xs generalizing base i with
  | nil => cases hGet
  | cons y ys ih =>
    cases i with
    | zero =>
      dsimp only [listGetOpt] at hGet
      injection hGet with hEq; subst hEq
      rw [Nat.zero_mul, Nat.add_zero]; exact h.1
    | succ k =>
      dsimp only [listGetOpt] at hGet
      have hRec := ih h.2 hGet
      have hIdx : base + 8 + k * 8 = base + (k + 1) * 8 := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * 8) 8, ← Nat.add_assoc]
      rw [hIdx] at hRec; exact hRec

theorem memHasNatListOfGet {m : WMem} {base : Nat} {xs : List Nat}
    (h : ∀ i x, listGetOpt xs i = some x → loadU64LE m (base + i * 8) = some x) :
    memHasNatList m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons y ys ih =>
    refine ⟨?_, ih (fun i x hGet => ?_)⟩
    · have h0 := h 0 y rfl
      rw [Nat.zero_mul, Nat.add_zero] at h0; exact h0
    · have h1 := h (i + 1) x hGet
      have hIdx : base + (i + 1) * 8 = base + 8 + i * 8 := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (i * 8) 8, ← Nat.add_assoc]
      rw [hIdx] at h1; exact h1

theorem memHasPairListGet {m : WMem} {base : Nat} {xs : List (Nat × Nat)}
    (h : memHasPairList m base xs) {i a b : Nat}
    (hGet : listGetOpt xs i = some (a, b)) :
    loadU64LE m (base + i * pairEntrySize) = some a ∧
    loadU64LE m (base + i * pairEntrySize + 8) = some b := by
  induction xs generalizing base i with
  | nil => cases hGet
  | cons p ps ih =>
    cases p with
    | mk x y =>
      cases i with
      | zero =>
        dsimp only [listGetOpt] at hGet
        injection hGet with hEq
        injection hEq with hx hy; subst hx; subst hy
        rw [Nat.zero_mul, Nat.add_zero]; exact ⟨h.1, h.2.1⟩
      | succ k =>
        dsimp only [listGetOpt] at hGet
        have hRec := ih h.2.2 hGet
        have hIdx : base + pairEntrySize + k * pairEntrySize = base + (k + 1) * pairEntrySize := by
          rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * pairEntrySize) pairEntrySize, ← Nat.add_assoc]
        rw [hIdx] at hRec; exact hRec

theorem memHasOblListGet {m : WMem} {base : Nat} {os : List ObligationItem}
    (h : memHasOblList m base os) {i : Nat} {o : ObligationItem}
    (hGet : listGetOpt os i = some o) :
    memHasObl m (base + i * oblEntrySize) o := by
  induction os generalizing base i with
  | nil => cases hGet
  | cons x xs ih =>
    cases i with
    | zero =>
      dsimp only [listGetOpt] at hGet
      injection hGet with hEq; subst hEq
      rw [Nat.zero_mul, Nat.add_zero]; exact h.1
    | succ k =>
      dsimp only [listGetOpt] at hGet
      have hRec := ih h.2 hGet
      have hIdx : base + oblEntrySize + k * oblEntrySize = base + (k + 1) * oblEntrySize := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * oblEntrySize) oblEntrySize, ← Nat.add_assoc]
      rw [hIdx] at hRec; exact hRec

theorem memHasDepListGet {m : WMem} {base : Nat} {ds : List DepEntry}
    (h : memHasDepList m base ds) {i : Nat} {d : DepEntry}
    (hGet : listGetOpt ds i = some d) :
    memHasDepEntry m (base + i * depEntrySize) d := by
  induction ds generalizing base i with
  | nil => cases hGet
  | cons x xs ih =>
    cases i with
    | zero =>
      dsimp only [listGetOpt] at hGet
      injection hGet with hEq; subst hEq
      rw [Nat.zero_mul, Nat.add_zero]; exact h.1
    | succ k =>
      dsimp only [listGetOpt] at hGet
      have hRec := ih h.2 hGet
      have hIdx : base + depEntrySize + k * depEntrySize = base + (k + 1) * depEntrySize := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * depEntrySize) depEntrySize, ← Nat.add_assoc]
      rw [hIdx] at hRec; exact hRec

theorem memHasReceiptListGet {m : WMem} {base : Nat} {rs : List ReceiptToken}
    (h : memHasReceiptList m base rs) {i : Nat} {r : ReceiptToken}
    (hGet : listGetOpt rs i = some r) :
    memHasReceipt m (base + i * receiptEntrySize) r := by
  induction rs generalizing base i with
  | nil => cases hGet
  | cons x xs ih =>
    cases i with
    | zero =>
      dsimp only [listGetOpt] at hGet
      injection hGet with hEq; subst hEq
      rw [Nat.zero_mul, Nat.add_zero]; exact h.1
    | succ k =>
      dsimp only [listGetOpt] at hGet
      have hRec := ih h.2 hGet
      have hIdx : base + receiptEntrySize + k * receiptEntrySize = base + (k + 1) * receiptEntrySize := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * receiptEntrySize) receiptEntrySize, ← Nat.add_assoc]
      rw [hIdx] at hRec; exact hRec

theorem memHasPendingListGet {m : WMem} {base : Nat} {ps : List PendingAttempt}
    (h : memHasPendingList m base ps) {i : Nat} {p : PendingAttempt}
    (hGet : listGetOpt ps i = some p) :
    memHasPending m (base + i * pendingEntrySize) p := by
  induction ps generalizing base i with
  | nil => cases hGet
  | cons x xs ih =>
    cases i with
    | zero =>
      dsimp only [listGetOpt] at hGet
      injection hGet with hEq; subst hEq
      rw [Nat.zero_mul, Nat.add_zero]; exact h.1
    | succ k =>
      dsimp only [listGetOpt] at hGet
      have hRec := ih h.2 hGet
      have hIdx : base + pendingEntrySize + k * pendingEntrySize = base + (k + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul, Nat.add_comm (k * pendingEntrySize) pendingEntrySize, ← Nat.add_assoc]
      rw [hIdx] at hRec; exact hRec

theorem memHasNatListPreserves {m1 m2 : WMem} {lo hi base : Nat} {xs : List Nat}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + xs.length * 8 ≤ hi)
    (hList : memHasNatList m1 base xs) :
    memHasNatList m2 base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    have hStep : (x :: xs).length * 8 = 8 + xs.length * 8 := by
      dsimp only [List.length]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    have hHeadHi : base + 8 ≤ hi :=
      Nat.le_trans (Nat.le_add_right (base + 8) _) (by rw [Nat.add_assoc]; exact hHi)
    have hTailHi : base + 8 + xs.length * 8 ≤ hi := by rw [Nat.add_assoc]; exact hHi
    exact ⟨loadU64LEPreserves hPres hLo hHeadHi hList.1,
           ih (Nat.le_trans hLo (Nat.le_add_right base 8)) hTailHi hList.2⟩

theorem memHasPairListPreserves {m1 m2 : WMem} {lo hi base : Nat} {xs : List (Nat × Nat)}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + xs.length * pairEntrySize ≤ hi)
    (hList : memHasPairList m1 base xs) :
    memHasPairList m2 base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons p xs ih =>
    have hStep : (p :: xs).length * pairEntrySize = 16 + xs.length * pairEntrySize := by
      dsimp only [List.length, pairEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    have hB16 : base + 16 ≤ hi :=
      Nat.le_trans (Nat.le_add_right (base + 16) _) (by rw [Nat.add_assoc]; exact hHi)
    have hB8 : base + 8 ≤ hi :=
      Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) base) hB16
    have hTailHi : base + pairEntrySize + xs.length * pairEntrySize ≤ hi := by
      change base + 16 + xs.length * pairEntrySize ≤ hi
      rw [Nat.add_assoc]; exact hHi
    exact ⟨loadU64LEPreserves hPres hLo hB8 hList.1,
           loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 8))
             (by rw [Nat.add_assoc]; exact hB16) hList.2.1,
           ih (Nat.le_trans hLo (Nat.le_add_right base pairEntrySize)) hTailHi hList.2.2⟩

theorem memHasOblPreserves {m1 m2 : WMem} {lo hi base : Nat} {o : ObligationItem}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + oblEntrySize ≤ hi)
    (hO : memHasObl m1 base o) :
    memHasObl m2 base o := by
  have h8 : base + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) base) hHi
  have h16 : base + 8 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) base) hHi
  have h24 : base + 16 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) base) hHi
  have h32 : base + 24 + 8 ≤ hi := by rw [Nat.add_assoc]; exact hHi
  exact ⟨loadU64LEPreserves hPres hLo h8 hO.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 8)) h16 hO.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 16)) h24 hO.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 24)) h32 hO.2.2.2⟩

theorem memHasOblListPreserves {m1 m2 : WMem} {lo hi base : Nat} {os : List ObligationItem}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + os.length * oblEntrySize ≤ hi)
    (hList : memHasOblList m1 base os) :
    memHasOblList m2 base os := by
  induction os generalizing base with
  | nil => trivial
  | cons o os ih =>
    have hStep : (o :: os).length * oblEntrySize = oblEntrySize + os.length * oblEntrySize := by
      dsimp only [List.length]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    exact ⟨memHasOblPreserves hPres hLo
      (Nat.le_trans (Nat.le_add_right (base + oblEntrySize) _) (by rw [Nat.add_assoc]; exact hHi)) hList.1,
      ih (Nat.le_trans hLo (Nat.le_add_right base oblEntrySize))
        (by rw [Nat.add_assoc]; exact hHi) hList.2⟩

theorem memHasDepEntryPreserves {m1 m2 : WMem} {lo hi base : Nat} {d : DepEntry}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + depEntrySize ≤ hi)
    (hD : memHasDepEntry m1 base d) :
    memHasDepEntry m2 base d := by
  have h8 : base + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 88 |>.mp rfl) base) hHi
  have h16 : base + 8 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 88 |>.mp rfl) base) hHi
  have h24 : base + 16 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 88 |>.mp rfl) base) hHi
  have hArrHi : base + 24 + d.upstreamDeps.length * 8 ≤ hi := by
    have hMul : d.upstreamDeps.length * 8 ≤ 64 := Nat.mul_le_mul_right 8 hD.1
    have hSum : base + 24 + d.upstreamDeps.length * 8 ≤ base + 88 := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left hMul 24) base
    exact Nat.le_trans hSum hHi
  exact ⟨hD.1,
         loadU64LEPreserves hPres hLo h8 hD.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 8)) h16 hD.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 16)) h24 hD.2.2.2.1,
         memHasNatListPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 24)) hArrHi hD.2.2.2.2⟩

theorem memHasDepListPreserves {m1 m2 : WMem} {lo hi base : Nat} {ds : List DepEntry}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + ds.length * depEntrySize ≤ hi)
    (hList : memHasDepList m1 base ds) :
    memHasDepList m2 base ds := by
  induction ds generalizing base with
  | nil => trivial
  | cons d ds ih =>
    have hStep : (d :: ds).length * depEntrySize = depEntrySize + ds.length * depEntrySize := by
      dsimp only [List.length]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    exact ⟨memHasDepEntryPreserves hPres hLo
      (Nat.le_trans (Nat.le_add_right (base + depEntrySize) _) (by rw [Nat.add_assoc]; exact hHi)) hList.1,
      ih (Nat.le_trans hLo (Nat.le_add_right base depEntrySize))
        (by rw [Nat.add_assoc]; exact hHi) hList.2⟩

theorem memHasReceiptPreserves {m1 m2 : WMem} {lo hi base : Nat} {r : ReceiptToken}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + receiptEntrySize ≤ hi)
    (hR : memHasReceipt m1 base r) :
    memHasReceipt m2 base r := by
  have h8 : base + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 104 |>.mp rfl) base) hHi
  have h16 : base + 8 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 104 |>.mp rfl) base) hHi
  have h24 : base + 16 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 104 |>.mp rfl) base) hHi
  have h32 : base + 24 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 104 |>.mp rfl) base) hHi
  have h40 : base + 32 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 104 |>.mp rfl) base) hHi
  have hArrHi : base + 40 + r.tokenDeps.length * 8 ≤ hi := by
    have hMul : r.tokenDeps.length * 8 ≤ 64 := Nat.mul_le_mul_right 8 hR.1
    have hSum : base + 40 + r.tokenDeps.length * 8 ≤ base + 104 := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left hMul 40) base
    exact Nat.le_trans hSum hHi
  exact ⟨hR.1,
         loadU64LEPreserves hPres hLo h8 hR.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 8)) h16 hR.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 16)) h24 hR.2.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 24)) h32 hR.2.2.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 32)) h40 hR.2.2.2.2.2.1,
         memHasNatListPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 40)) hArrHi hR.2.2.2.2.2.2⟩

theorem memHasReceiptListPreserves {m1 m2 : WMem} {lo hi base : Nat} {rs : List ReceiptToken}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + rs.length * receiptEntrySize ≤ hi)
    (hList : memHasReceiptList m1 base rs) :
    memHasReceiptList m2 base rs := by
  induction rs generalizing base with
  | nil => trivial
  | cons r rs ih =>
    have hStep : (r :: rs).length * receiptEntrySize = receiptEntrySize + rs.length * receiptEntrySize := by
      dsimp only [List.length]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    exact ⟨memHasReceiptPreserves hPres hLo
      (Nat.le_trans (Nat.le_add_right (base + receiptEntrySize) _) (by rw [Nat.add_assoc]; exact hHi)) hList.1,
      ih (Nat.le_trans hLo (Nat.le_add_right base receiptEntrySize))
        (by rw [Nat.add_assoc]; exact hHi) hList.2⟩

theorem memHasPendingPreserves {m1 m2 : WMem} {lo hi base : Nat} {p : PendingAttempt}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + pendingEntrySize ≤ hi)
    (hP : memHasPending m1 base p) :
    memHasPending m2 base p := by
  have h8 : base + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 104 |>.mp rfl) base) hHi
  have h16 : base + 8 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 104 |>.mp rfl) base) hHi
  have h24 : base + 16 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 104 |>.mp rfl) base) hHi
  have h32 : base + 24 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 104 |>.mp rfl) base) hHi
  have h40 : base + 32 + 8 ≤ hi := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 104 |>.mp rfl) base) hHi
  have hArrHi : base + 40 + p.deps.length * 8 ≤ hi := by
    have hMul : p.deps.length * 8 ≤ 64 := Nat.mul_le_mul_right 8 hP.1
    have hSum : base + 40 + p.deps.length * 8 ≤ base + 104 := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left hMul 40) base
    exact Nat.le_trans hSum hHi
  exact ⟨hP.1,
         loadU64LEPreserves hPres hLo h8 hP.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 8)) h16 hP.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 16)) h24 hP.2.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 24)) h32 hP.2.2.2.2.1,
         loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 32)) h40 hP.2.2.2.2.2.1,
         memHasNatListPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base 40)) hArrHi hP.2.2.2.2.2.2⟩

theorem memHasPendingListPreserves {m1 m2 : WMem} {lo hi base : Nat} {ps : List PendingAttempt}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + ps.length * pendingEntrySize ≤ hi)
    (hList : memHasPendingList m1 base ps) :
    memHasPendingList m2 base ps := by
  induction ps generalizing base with
  | nil => trivial
  | cons p ps ih =>
    have hStep : (p :: ps).length * pendingEntrySize = pendingEntrySize + ps.length * pendingEntrySize := by
      dsimp only [List.length]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
    rw [hStep] at hHi
    exact ⟨memHasPendingPreserves hPres hLo
      (Nat.le_trans (Nat.le_add_right (base + pendingEntrySize) _) (by rw [Nat.add_assoc]; exact hHi)) hList.1,
      ih (Nat.le_trans hLo (Nat.le_add_right base pendingEntrySize))
        (by rw [Nat.add_assoc]; exact hHi) hList.2⟩

theorem memHasGovStatePreserves {m1 m2 : WMem} {lo hi base : Nat} {s : GovRuntimeState}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + govStateSize ≤ hi)
    (hS : memHasGovState m1 base s) :
    memHasGovState m2 base s := by
  have f (off len : Nat) (hB : off + len ≤ govStateSize) :
      lo ≤ base + off ∧ base + off + len ≤ hi :=
    ⟨Nat.le_trans hLo (Nat.le_add_right base off),
     Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hB base) hHi⟩
  rcases hS with
    ⟨hEnd, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11,
     h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88,
     h96, h104, h112, h120, h128, h136, h144, h152, h160, h168, h176,
     hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11⟩
  have r0 := f offClock 8 (natBleTrueIff _ _ |>.mp rfl)
  have r8 := f offSeq 8 (natBleTrueIff _ _ |>.mp rfl)
  have r16 := f offStageEpoch 8 (natBleTrueIff _ _ |>.mp rfl)
  have r24 := f offAvailTag 8 (natBleTrueIff _ _ |>.mp rfl)
  have r32 := f offAvailAid 8 (natBleTrueIff _ _ |>.mp rfl)
  have r40 := f offSuspended 8 (natBleTrueIff _ _ |>.mp rfl)
  have r48 := f offValidUntil 8 (natBleTrueIff _ _ |>.mp rfl)
  have r56 := f offBrakeTag 8 (natBleTrueIff _ _ |>.mp rfl)
  have r64 := f offBrakeUntil 8 (natBleTrueIff _ _ |>.mp rfl)
  have r72 := f offSunsetDuration 8 (natBleTrueIff _ _ |>.mp rfl)
  have r80 := f offReinvokeBudget 8 (natBleTrueIff _ _ |>.mp rfl)
  have r88 := f offQuorum 8 (natBleTrueIff _ _ |>.mp rfl)
  have r96 := f offActiveDepsLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r104 := f offLineageLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r112 := f offTaintLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r120 := f offClearedLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r128 := f offAuditLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r136 := f offUsedAidLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r144 := f offContestLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r152 := f offOblLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r160 := f offDepRegLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r168 := f offConsumedLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have r176 := f offPendingLen 8 (natBleTrueIff _ _ |>.mp rfl)
  have a1 := f offActiveDeps (s.worldFront.activeDeps.length * 8)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hL1) offActiveDeps) (natBleTrueIff _ _ |>.mp rfl))
  have a2 := f offLineage (s.worldFront.lineageAncestry.length * 8)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hL2) offLineage) (natBleTrueIff _ _ |>.mp rfl))
  have a3 := f offTaint (s.worldFront.taintSet.length * pairEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hL3) offTaint) (natBleTrueIff _ _ |>.mp rfl))
  have a4 := f offCleared (s.worldFront.clearedTaints.length * pairEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hL4) offCleared) (natBleTrueIff _ _ |>.mp rfl))
  have a5 := f offAudit (s.auditDebts.length * pairEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hL5) offAudit) (natBleTrueIff _ _ |>.mp rfl))
  have a6 := f offUsedAids (s.usedAttemptIds.length * 8)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hL6) offUsedAids) (natBleTrueIff _ _ |>.mp rfl))
  have a7 := f offContest (s.openContestations.length * 8)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hL7) offContest) (natBleTrueIff _ _ |>.mp rfl))
  have a8 := f offObls (s.obligations.length * oblEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize hL8) offObls) (natBleTrueIff _ _ |>.mp rfl))
  have a9 := f offDepReg (s.depRegistry.length * depEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize hL9) offDepReg) (natBleTrueIff _ _ |>.mp rfl))
  have a10 := f offConsumed (s.consumedReceipts.length * receiptEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right receiptEntrySize hL10) offConsumed) (natBleTrueIff _ _ |>.mp rfl))
  have a11 := f offPending (s.pending.length * pendingEntrySize)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hL11) offPending) (natBleTrueIff _ _ |>.mp rfl))
  exact ⟨hEnd, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11,
    loadU64LEPreserves hPres r0.1 r0.2 h0,
    loadU64LEPreserves hPres r8.1 r8.2 h8,
    loadU64LEPreserves hPres r16.1 r16.2 h16,
    loadU64LEPreserves hPres r24.1 r24.2 h24,
    loadU64LEPreserves hPres r32.1 r32.2 h32,
    loadU64LEPreserves hPres r40.1 r40.2 h40,
    loadU64LEPreserves hPres r48.1 r48.2 h48,
    loadU64LEPreserves hPres r56.1 r56.2 h56,
    loadU64LEPreserves hPres r64.1 r64.2 h64,
    loadU64LEPreserves hPres r72.1 r72.2 h72,
    loadU64LEPreserves hPres r80.1 r80.2 h80,
    loadU64LEPreserves hPres r88.1 r88.2 h88,
    loadU64LEPreserves hPres r96.1 r96.2 h96,
    loadU64LEPreserves hPres r104.1 r104.2 h104,
    loadU64LEPreserves hPres r112.1 r112.2 h112,
    loadU64LEPreserves hPres r120.1 r120.2 h120,
    loadU64LEPreserves hPres r128.1 r128.2 h128,
    loadU64LEPreserves hPres r136.1 r136.2 h136,
    loadU64LEPreserves hPres r144.1 r144.2 h144,
    loadU64LEPreserves hPres r152.1 r152.2 h152,
    loadU64LEPreserves hPres r160.1 r160.2 h160,
    loadU64LEPreserves hPres r168.1 r168.2 h168,
    loadU64LEPreserves hPres r176.1 r176.2 h176,
    memHasNatListPreserves hPres a1.1 a1.2 hA1,
    memHasNatListPreserves hPres a2.1 a2.2 hA2,
    memHasPairListPreserves hPres a3.1 a3.2 hA3,
    memHasPairListPreserves hPres a4.1 a4.2 hA4,
    memHasPairListPreserves hPres a5.1 a5.2 hA5,
    memHasNatListPreserves hPres a6.1 a6.2 hA6,
    memHasNatListPreserves hPres a7.1 a7.2 hA7,
    memHasOblListPreserves hPres a8.1 a8.2 hA8,
    memHasDepListPreserves hPres a9.1 a9.2 hA9,
    memHasReceiptListPreserves hPres a10.1 a10.2 hA10,
    memHasPendingListPreserves hPres a11.1 a11.2 hA11⟩

/-! ## 4. Additional Primitive WASM Instruction Lemmas & Loop Combinator -/

/-- `wasmForLoopFrom idxLocal limitLocal stepBody`: runs `while (idx < limit) { stepBody; idx++; }`
    starting from the CURRENT value of `idxLocal`. -/
def wasmForLoopFrom (idxLocal limitLocal : Nat) (stepBody : List WInstr) : List WInstr :=
  [ .block .empty [
      .loop .empty
        ([ .localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1 ] ++
         stepBody ++
         [ .localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0 ])
    ] ]

theorem execWasmForLoopFromDone (mod : WModule)
    (idxLocal limitLocal limit startIdx fuel : Nat)
    (stepBody : List WInstr)
    (Inv : Nat → List WVal → WMem → Prop)
    (Done : WStepResult → Prop)
    (stepFuel : Nat)
    (hLimitU32 : limit < u32Mod)
    (hFuel : (limit - startIdx) + 1 + stepFuel ≤ fuel)
    (lsInit : List WVal) (m0 : WMem)
    (hIdx0 : listGetOpt lsInit idxLocal = some (.i32 startIdx))
    (hLim0 : listGetOpt lsInit limitLocal = some (.i32 limit))
    (hStartLe : startIdx ≤ limit)
    (hInv0 : Inv startIdx lsInit m0)
    (hDoneNormal : ∀ ls m, Inv limit ls m → Done (.normal { stack := [], locals := ls, mem := m }))
    (hStep : ∀ f i ls m,
      i < limit → stepFuel ≤ f → Inv i ls m →
      listGetOpt ls idxLocal = some (.i32 i) →
      listGetOpt ls limitLocal = some (.i32 limit) →
      (∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } stepBody =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' idxLocal = some (.i32 i) ∧
        listGetOpt ls' limitLocal = some (.i32 limit) ∧
        (∃ lsNext, listSet ls' idxLocal (.i32 (i + 1)) = some lsNext ∧
          Inv (i + 1) lsNext m')) ∨
      (∃ lsB mB,
        execInstrs mod f { stack := [], locals := ls, mem := m } stepBody =
          .branch 1 { stack := [], locals := lsB, mem := mB } ∧
        Done (.normal { stack := [], locals := lsB, mem := mB })) ∨
      (∃ stR,
        execInstrs mod f { stack := [], locals := ls, mem := m } stepBody = .ret stR ∧
        Done (.ret stR))) :
    Done (execInstrs mod fuel { stack := [], locals := lsInit, mem := m0 }
      (wasmForLoopFrom idxLocal limitLocal stepBody)) := by
  have hSum : startIdx + (limit - startIdx) = limit := addSubOfLe hStartLe
  exact execForLoopDone mod idxLocal limitLocal limit stepBody Inv Done stepFuel
    hLimitU32 hDoneNormal hStep (limit - startIdx) startIdx fuel lsInit m0 hSum hFuel hInv0 hIdx0 hLim0

theorem execI32Sub (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) (hLe : b ≤ a) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Sub] =
      .normal { stack := .i32 (a - b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (i32Mask a + (u32Mod - i32Mask b)) = a - b := by
    rw [i32MaskId ha, i32MaskId hb]
    have hEq : a + (u32Mod - b) = u32Mod + (a - b) := by
      have h1 : b + (u32Mod - b) = u32Mod := addSubOfLe (Nat.le_of_lt hb)
      have h2 : b + (a - b) = a := addSubOfLe hLe
      calc a + (u32Mod - b)
          = (b + (a - b)) + (u32Mod - b) := by rw [h2]
        _ = (b + (u32Mod - b)) + (a - b) := by rw [Nat.add_right_comm]
        _ = u32Mod + (a - b) := by rw [h1]
    have hSubLt : a - b < u32Mod := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    unfold i32Mask
    rw [hEq, Nat.add_comm u32Mod (a - b), modAddSelf u32Mod u32ModPos (a - b)]
    exact modEqSelfOfLt u32ModPos hSubLt
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32Ne (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Ne] =
      .normal { stack := .i32 (cond (!(natEq a b)) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wNe (i32Mask a) (i32Mask b)) = cond (!(natEq a b)) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natNeqBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wNe (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wNe (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32LeU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32LeU] =
      .normal { stack := .i32 (cond (Nat.ble a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wLeU (i32Mask a) (i32Mask b)) = cond (Nat.ble a b) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natLeUBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Sub (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) (hLe : b ≤ a) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Sub] =
      .normal { stack := .i64 (a - b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i64Mask (i64Mask a + (u64Mod - i64Mask b)) = a - b := by
    rw [i64MaskId ha, i64MaskId hb]
    have hEq : a + (u64Mod - b) = u64Mod + (a - b) := by
      have h1 : b + (u64Mod - b) = u64Mod := addSubOfLe (Nat.le_of_lt hb)
      have h2 : b + (a - b) = a := addSubOfLe hLe
      calc a + (u64Mod - b)
          = (b + (a - b)) + (u64Mod - b) := by rw [h2]
        _ = (b + (u64Mod - b)) + (a - b) := by rw [Nat.add_right_comm]
        _ = u64Mod + (a - b) := by rw [h1]
    have hSubLt : a - b < u64Mod := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    unfold i64Mask
    rw [hEq, Nat.add_comm u64Mod (a - b), modAddSelf u64Mod u64ModPos (a - b)]
    exact modEqSelfOfLt u64ModPos hSubLt
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + (u64Mod - i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + (u64Mod - i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64GeU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64GeU] =
      .normal { stack := .i32 (cond (Nat.ble b a) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wGeU (i64Mask a) (i64Mask b) = cond (Nat.ble b a) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wGeU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (wGeU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execIfElseBoolRetI32 (mod : WModule) (fuel : Nat) (b : Bool) (retVal : Nat)
    (rest locals : List WVal) (mem : WMem) (hv : retVal < u32Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i32Const retVal, .ret] []] =
      cond b
        (.ret { stack := .i32 retVal :: rest, locals := locals, mem := mem })
        (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } _ = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty [.i32Const retVal, .ret] [] (condBoolNeZero rfl)]
    rw [show ([.i32Const retVal, .ret] : List WInstr) = [.i32Const retVal] ++ [.ret] from rfl]
    rw [execInstrsAppend, execI32Const mod fuel retVal _ hv]; dsimp only
    rw [execRet]; rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem } _ = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty [.i32Const retVal, .ret] [] (condBoolEqZero rfl)]
    rw [execInstrsNil]; rfl

theorem execIfElseBoolRetI64 (mod : WModule) (fuel : Nat) (b : Bool) (retVal : Nat)
    (rest locals : List WVal) (mem : WMem) (hv : retVal < u64Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i64Const retVal, .ret] []] =
      cond b
        (.ret { stack := .i64 retVal :: rest, locals := locals, mem := mem })
        (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } _ = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty [.i64Const retVal, .ret] [] (condBoolNeZero rfl)]
    rw [show ([.i64Const retVal, .ret] : List WInstr) = [.i64Const retVal] ++ [.ret] from rfl]
    rw [execInstrsAppend, execI64Const mod fuel retVal _ hv]; dsimp only
    rw [execRet]; rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem } _ = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty [.i64Const retVal, .ret] [] (condBoolEqZero rfl)]
    rw [execInstrsNil]; rfl

theorem execInstrsRetMatch (mod : WModule) (fuel : Nat) (xs ys : List WInstr) (st stR : WState)
    (h : execInstrs mod fuel st xs = .ret stR) :
    execInstrs mod fuel st (xs ++ ys) = .ret stR := by
  rw [execInstrsAppend, h]

theorem execInstrsNormalMatch (mod : WModule) (fuel : Nat) (xs ys : List WInstr) (st st' : WState)
    (h : execInstrs mod fuel st xs = .normal st') :
    execInstrs mod fuel st (xs ++ ys) = execInstrs mod fuel st' ys := by
  rw [execInstrsAppend, h]

/-! ### Typed Call Wrappers (Zero Access to Private `popArgs` / `pushValsRev`) -/

def execResIsI32 (r : WStepResult) (res : Nat) (memOut : WMem) : Prop :=
  ∃ lsOut : List WVal,
    r = .normal { stack := [.i32 res], locals := lsOut, mem := memOut } ∨
    r = .ret { stack := [.i32 res], locals := lsOut, mem := memOut }

def execResIsVoid (r : WStepResult) (memOut : WMem) : Prop :=
  ∃ lsOut : List WVal,
    r = .normal { stack := [], locals := lsOut, mem := memOut } ∨
    r = .ret { stack := [], locals := lsOut, mem := memOut }

theorem execCallVoid_3i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32]) (hRes : ft.results = [])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : execResIsVoid
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      memOut) :
    execInstrs mod (fuel + 1)
      { stack := .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32]) (hRes : ft.results = [.i32])
    (fuel a0 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_2i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_3i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_4i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64]) (hRes : ft.results = [.i32])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_2i_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i64]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i_l_2i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a3 :: .i32 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i_l_2i_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i32, .i32, .i64]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3, .i64 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a4 :: .i32 a3 :: .i32 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3, .i64 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i_l_2i_i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i32, .i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a4 :: .i32 a3 :: .i32 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallI32_i_l_l_2i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i64, .i32, .i32]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : execResIsI32
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      res memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a4 :: .i32 a3 :: .i64 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallVoid_i_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64]) (hRes : ft.results = [])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : execResIsVoid
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallVoid_i_l_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i64]) (hRes : ft.results = [])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : execResIsVoid
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallVoid_i_l_l_l {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i64, .i64]) (hRes : ft.results = [])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : execResIsVoid
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      memOut) :
    execInstrs mod (fuel + 1) { stack := .i64 a3 :: .i64 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem execCallVoid_i_l_2i {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i64, .i32, .i32]) (hRes : ft.results = [])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : execResIsVoid
      (execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body)
      memOut) :
    execInstrs mod (fuel + 1) { stack := .i32 a3 :: .i32 a2 :: .i64 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i64 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

/-! ## 5. Shared `WFuncType` Table & Function Indices -/

def tyVoid_2i : WFuncType := { params := [.i32, .i32], results := [] }
def tyVoid_3i : WFuncType := { params := [.i32, .i32, .i32], results := [] }
def tyVoid_4i : WFuncType := { params := [.i32, .i32, .i32, .i32], results := [] }
def tyVoid_i_l : WFuncType := { params := [.i32, .i64], results := [] }
def tyVoid_i_l_l : WFuncType := { params := [.i32, .i64, .i64], results := [] }
def tyVoid_i_l_l_l : WFuncType := { params := [.i32, .i64, .i64, .i64], results := [] }
def tyVoid_i_l_2i : WFuncType := { params := [.i32, .i64, .i32, .i32], results := [] }

def tyI32_i_l : WFuncType := { params := [.i32, .i64], results := [.i32] }
def tyI32_2i_l : WFuncType := { params := [.i32, .i32, .i64], results := [.i32] }
def tyI32_3i : WFuncType := { params := [.i32, .i32, .i32], results := [.i32] }
def tyI32_4i : WFuncType := { params := [.i32, .i32, .i32, .i32], results := [.i32] }
def tyI32_2i_l_2i : WFuncType := { params := [.i32, .i32, .i64, .i32, .i32], results := [.i32] }
def tyI32_i_l_2i : WFuncType := { params := [.i32, .i64, .i32, .i32], results := [.i32] }
def tyI32_i_l_2i_l : WFuncType := { params := [.i32, .i64, .i32, .i32, .i64], results := [.i32] }
def tyI32_i_l_2i_i : WFuncType := { params := [.i32, .i64, .i32, .i32, .i32], results := [.i32] }
def tyI32_i_l_l_2i : WFuncType := { params := [.i32, .i64, .i64, .i32, .i32], results := [.i32] }
def tyI32_2i : WFuncType := { params := [.i32, .i32], results := [.i32] }
def tyI32_i : WFuncType := { params := [.i32], results := [.i32] }
def tyI64_3i : WFuncType := { params := [.i32, .i32, .i32], results := [.i64] }

def govWasmTypes : List WFuncType :=
  [ tyVoid_2i, tyVoid_3i, tyVoid_4i, tyVoid_i_l, tyVoid_i_l_l, tyVoid_i_l_l_l, tyVoid_i_l_2i,
    tyI32_i_l, tyI32_2i_l, tyI32_3i, tyI32_4i, tyI32_2i_l_2i, tyI32_i_l_2i,
    tyI32_i_l_2i_l, tyI32_i_l_2i_i, tyI32_i_l_l_2i, tyI32_2i, tyI32_i, tyI64_3i ]

def fnIdxCopyWords : Nat := 0
def fnIdxPairHasFirst : Nat := 1
def fnIdxIsTaintedDep : Nat := 2
def fnIdxAllUntaintedDeps : Nat := 3
def fnIdxHasDepId : Nat := 4
def fnIdxDepValid : Nat := 5
def fnIdxAllValidDeps : Nat := 6
def fnIdxNatListEq : Nat := 7
def fnIdxContainsNat : Nat := 8
def fnIdxHasAttemptId : Nat := 9
def fnIdxHasConsumedReceipt : Nat := 10
def fnIdxHasMatchingLocalQueue : Nat := 11
def fnIdxHasMatchingDispatch : Nat := 12
def fnIdxHasMatchingConfirm : Nat := 13
def fnIdxHasMatchingIndeterminate : Nat := 14
def fnIdxIsCleanState : Nat := 15
def fnIdxV5FenceEnabled : Nat := 16
def fnIdxDispatchAuthorized : Nat := 17
def fnIdxHasAuthorizedLocalQueue : Nat := 18
def fnIdxRegisterEligible : Nat := 19
def fnIdxConfirmEligible : Nat := 20
def fnIdxValidateInputs : Nat := 21
def fnIdxDropAttempt : Nat := 22
def fnIdxSetAttemptStage : Nat := 23
def fnIdxAmendObl : Nat := 24
def fnIdxPrependDep : Nat := 25
def fnIdxGovStepExecBin : Nat := 26

/-! ## 6. Helper `WFunc` Definitions (Clean, Zero Redundant Loop Inits) -/

def fnCopyWords : WFunc :=
  { typeIdx := 1
    locals := [.i32]
    body :=
      wasmForLoop 3 2
        [ .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add,
          .localGet 0, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .i64Store 0 ] }

def fnPairHasFirst : WFunc :=
  { typeIdx := 8
    locals := [.i32]
    body :=
      wasmForLoop 3 1
        [ .localGet 0, .localGet 3, .i32Const pairEntrySize, .i32Mul, .i32Add, .i64Load 0,
          .localGet 2, .i64Eq,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def fnIsTaintedDep : WFunc :=
  { typeIdx := 7
    locals := []
    body :=
      [ .localGet 0, .i32Const offTaint, .i32Add,
        .localGet 0, .i64Load offTaintLen, .i32WrapI64,
        .localGet 1, .call fnIdxPairHasFirst,
        .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 0, .i32Const offCleared, .i32Add,
        .localGet 0, .i64Load offClearedLen, .i32WrapI64,
        .localGet 1, .call fnIdxPairHasFirst ] }

def fnAllUntaintedDeps : WFunc :=
  { typeIdx := 9
    locals := [.i32]
    body :=
      wasmForLoop 3 2
        [ .localGet 0,
          .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .call fnIdxIsTaintedDep,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      [ .i32Const 1 ] }

def fnHasDepId : WFunc :=
  { typeIdx := 7
    locals := [.i32, .i32]
    body :=
      [ .localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 2 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offDepReg, .i32Add,
          .localGet 3, .i32Const depEntrySize, .i32Mul, .i32Add, .i64Load 0,
          .localGet 1, .i64Eq,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def wasmDepValidStep : List WInstr :=
  [ .localGet 0, .i32Const offDepReg, .i32Add,
    .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
    .i64Load 0, .localGet 2, .i64Eq,
    .ifElse .empty
      ([ .localGet 5, .i64Load 8, .i64Eqz,
         .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 0, .localGet 2, .call fnIdxIsTaintedDep,
         .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 5, .i64Load 16, .i32WrapI64, .localSet 6 ] ++
       wasmForLoop 7 6
         [ .localGet 0,
           .localGet 4, .i32Const 1, .i32Add,
           .localGet 5, .i32Const 24, .i32Add,
           .localGet 7, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
           .call fnIdxDepValid,
           .i32Eqz,
           .ifElse .empty [.i32Const 0, .ret] [] ] ++
       [ .i32Const 1, .ret ])
      [] ]

def fnDepValid : WFunc :=
  { typeIdx := 8
    locals := [.i32, .i32, .i32, .i32, .i32]
    body :=
      [ .localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3,
        .localGet 1, .localSet 4 ] ++
      wasmForLoopFrom 4 3 wasmDepValidStep ++
      [ .i32Const 0 ] }

def fnAllValidDeps : WFunc :=
  { typeIdx := 9
    locals := [.i32]
    body :=
      wasmForLoop 3 2
        [ .localGet 0, .i32Const 0,
          .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .call fnIdxDepValid,
          .i32Eqz,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      [ .i32Const 1 ] }

def fnNatListEq : WFunc :=
  { typeIdx := 10
    locals := [.i32]
    body :=
      [ .localGet 1, .localGet 3, .i32Ne,
        .ifElse .empty [.i32Const 0, .ret] [] ] ++
      wasmForLoop 4 1
        [ .localGet 0, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .localGet 2, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .i64Ne,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      [ .i32Const 1 ] }

def fnContainsNat : WFunc :=
  { typeIdx := 8
    locals := [.i32]
    body :=
      wasmForLoop 3 1
        [ .localGet 0, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
          .localGet 2, .i64Eq,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def fnHasAttemptId : WFunc :=
  { typeIdx := 7
    locals := [.i32, .i32]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0,
          .localGet 1, .i64Eq,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def fnHasConsumedReceipt : WFunc :=
  { typeIdx := 16
    locals := [.i32, .i32, .i32]
    body :=
      [ .localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 2 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offConsumed, .i32Add,
          .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
          .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
          .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
          .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
          .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And,
          .ifElse .empty
            [ .localGet 1, .i32Const 40, .i32Add, .localGet 1, .i64Load 32, .i32WrapI64,
              .localGet 4, .i32Const 40, .i32Add, .localGet 4, .i64Load 32, .i32WrapI64,
              .call fnIdxNatListEq,
              .ifElse .empty [.i32Const 1, .ret] [] ]
            [] ] ++
      [ .i32Const 0 ] }

def fnHasMatchingLocalQueue : WFunc :=
  { typeIdx := 7
    locals := [.i32, .i32, .i32, .i64]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2,
        .localGet 0, .i64Load offStageEpoch, .localSet 5 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
          .i64Load 0, .localGet 1, .i64Eq,
          .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
          .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def fnHasMatchingDispatch : WFunc :=
  { typeIdx := 7
    locals := [.i32, .i32, .i32, .i64]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2,
        .localGet 0, .i64Load offStageEpoch, .localSet 5 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
          .i64Load 0, .localGet 1, .i64Eq,
          .localGet 4, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
          .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
          .ifElse .empty [.i32Const 1, .ret] [] ] ++
      [ .i32Const 0 ] }

def fnHasMatchingConfirm : WFunc :=
  { typeIdx := 15
    locals := [.i32, .i32, .i32, .i64]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 5,
        .localGet 0, .i64Load offStageEpoch, .localSet 8 ] ++
      wasmForLoop 6 5
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
          .i64Load 0, .localGet 1, .i64Eq,
          .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
          .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
          .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And,
          .ifElse .empty
            [ .localGet 7, .i32Const 40, .i32Add, .localGet 7, .i64Load 32, .i32WrapI64,
              .localGet 3, .localGet 4,
              .call fnIdxNatListEq,
              .ifElse .empty [.i32Const 1, .ret] [] ]
            [] ] ++
      [ .i32Const 0 ] }

def fnHasMatchingIndeterminate : WFunc :=
  { typeIdx := 12
    locals := [.i32, .i32, .i32, .i64]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 4,
        .localGet 0, .i64Load offStageEpoch, .localSet 7 ] ++
      wasmForLoop 5 4
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
          .i64Load 0, .localGet 1, .i64Eq,
          .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
          .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And,
          .ifElse .empty
            [ .localGet 6, .i32Const 40, .i32Add, .localGet 6, .i64Load 32, .i32WrapI64,
              .localGet 2, .localGet 3,
              .call fnIdxNatListEq,
              .ifElse .empty [.i32Const 1, .ret] [] ]
            [] ] ++
      [ .i32Const 0 ] }

def fnIsCleanState : WFunc :=
  { typeIdx := 17
    locals := [.i32]
    body :=
      [ .localGet 0, .i64Load offAvailTag, .i64Const 0, .i64Eq,
        .localGet 0, .i64Load offTaintLen, .i64Eqz, .i32And,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offActiveDepsLen, .i32WrapI64, .localSet 1,
        .localGet 0, .localGet 0, .i32Const offActiveDeps, .i32Add, .localGet 1,
        .call fnIdxAllUntaintedDeps,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 0, .i32Const offActiveDeps, .i32Add, .localGet 1,
        .call fnIdxAllValidDeps ] }

def fnV5FenceEnabled : WFunc :=
  { typeIdx := 17
    locals := []
    body :=
      [ .localGet 0, .call fnIdxIsCleanState,
        .localGet 0, .i64Load offSuspended, .i64Eqz, .i32And,
        .localGet 0, .i64Load offBrakeTag, .i64Const 1, .i64Ne, .i32And,
        .localGet 0, .i64Load offClock, .localGet 0, .i64Load offValidUntil, .i64LtU, .i32And ] }

def fnDispatchAuthorized : WFunc :=
  { typeIdx := 12
    locals := []
    body :=
      [ .localGet 0, .i64Load offAvailTag, .i64Const 1, .i64Eq,
        .localGet 0, .i64Load offAvailAid, .localGet 1, .i64Eq, .i32And,
        .localGet 0, .i64Load offTaintLen, .i64Eqz, .i32And,
        .localGet 0, .i64Load offSuspended, .i64Eqz, .i32And,
        .localGet 0, .i64Load offBrakeTag, .i64Const 1, .i64Ne, .i32And,
        .localGet 0, .i64Load offClock, .localGet 0, .i64Load offValidUntil, .i64LtU, .i32And,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 0, .i32Const offActiveDeps, .i32Add,
        .localGet 0, .i64Load offActiveDepsLen, .i32WrapI64,
        .call fnIdxAllValidDeps,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 2, .localGet 3, .call fnIdxAllValidDeps ] }

def fnHasAuthorizedLocalQueue : WFunc :=
  { typeIdx := 7
    locals := [.i32, .i32, .i32, .i64]
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2,
        .localGet 0, .i64Load offStageEpoch, .localSet 5 ] ++
      wasmForLoop 3 2
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
          .i64Load 0, .localGet 1, .i64Eq,
          .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
          .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
          .ifElse .empty
            [ .localGet 0, .localGet 1,
              .localGet 4, .i32Const 40, .i32Add,
              .localGet 4, .i64Load 32, .i32WrapI64,
              .call fnIdxDispatchAuthorized,
              .ifElse .empty [.i32Const 1, .ret] [] ]
            [] ] ++
      [ .i32Const 0 ] }

def fnRegisterEligible : WFunc :=
  { typeIdx := 13
    locals := []
    body :=
      [ .localGet 4, .i64Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 1, .call fnIdxHasDepId,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 1, .call fnIdxIsTaintedDep,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 2, .localGet 3, .call fnIdxAllValidDeps ] }

def fnConfirmEligible : WFunc :=
  { typeIdx := 14
    locals := []
    body :=
      [ .localGet 4, .i64Load 24, .i64Const 1, .i64Eq,
        .localGet 4, .i64Load 0, .localGet 1, .i64Eq, .i32And,
        .localGet 4, .i64Load 8, .localGet 0, .i64Load offStageEpoch, .i64Eq, .i32And,
        .localGet 0, .i64Load offAvailTag, .i64Const 1, .i64Eq, .i32And,
        .localGet 0, .i64Load offAvailAid, .localGet 1, .i64Eq, .i32And,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 4, .i32Const 40, .i32Add, .localGet 4, .i64Load 32, .i32WrapI64,
        .localGet 2, .localGet 3, .call fnIdxNatListEq,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 4, .call fnIdxHasConsumedReceipt,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 2, .localGet 3, .call fnIdxAllValidDeps,
        .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .localGet 1, .localGet 4, .i64Load 16, .localGet 2, .localGet 3,
        .call fnIdxHasMatchingConfirm ] }

def govHelpersCallReady (mod : WModule) : Prop :=
  mod.types = govWasmTypes ∧
  listGetOpt mod.funcs fnIdxCopyWords = some fnCopyWords ∧
  listGetOpt mod.funcs fnIdxPairHasFirst = some fnPairHasFirst ∧
  listGetOpt mod.funcs fnIdxIsTaintedDep = some fnIsTaintedDep ∧
  listGetOpt mod.funcs fnIdxAllUntaintedDeps = some fnAllUntaintedDeps ∧
  listGetOpt mod.funcs fnIdxHasDepId = some fnHasDepId ∧
  listGetOpt mod.funcs fnIdxDepValid = some fnDepValid ∧
  listGetOpt mod.funcs fnIdxAllValidDeps = some fnAllValidDeps ∧
  listGetOpt mod.funcs fnIdxNatListEq = some fnNatListEq ∧
  listGetOpt mod.funcs fnIdxContainsNat = some fnContainsNat ∧
  listGetOpt mod.funcs fnIdxHasAttemptId = some fnHasAttemptId ∧
  listGetOpt mod.funcs fnIdxHasConsumedReceipt = some fnHasConsumedReceipt ∧
  listGetOpt mod.funcs fnIdxHasMatchingLocalQueue = some fnHasMatchingLocalQueue ∧
  listGetOpt mod.funcs fnIdxHasMatchingDispatch = some fnHasMatchingDispatch ∧
  listGetOpt mod.funcs fnIdxHasMatchingConfirm = some fnHasMatchingConfirm ∧
  listGetOpt mod.funcs fnIdxHasMatchingIndeterminate = some fnHasMatchingIndeterminate ∧
  listGetOpt mod.funcs fnIdxIsCleanState = some fnIsCleanState ∧
  listGetOpt mod.funcs fnIdxV5FenceEnabled = some fnV5FenceEnabled ∧
  listGetOpt mod.funcs fnIdxDispatchAuthorized = some fnDispatchAuthorized ∧
  listGetOpt mod.funcs fnIdxHasAuthorizedLocalQueue = some fnHasAuthorizedLocalQueue ∧
  listGetOpt mod.funcs fnIdxRegisterEligible = some fnRegisterEligible ∧
  listGetOpt mod.funcs fnIdxConfirmEligible = some fnConfirmEligible

/-! ## 7. Exact Refinement Proof for `fnCopyWords` -/

private theorem loadBytesLECongrGov (m1 m2 : WMem) (k addr : Nat)
    (hSame : ∀ j, j < k → m1.bytes (addr + j) = m2.bytes (addr + j)) :
    loadBytesLE m1 addr k = loadBytesLE m2 addr k := by
  induction k generalizing addr with
  | zero => rfl
  | succ k' ih =>
    unfold loadBytesLE
    have hH := hSame 0 (Nat.zero_lt_succ k')
    rw [Nat.add_zero] at hH
    have hT := ih (addr + 1) (fun j hj => by
      have := hSame (j + 1) (Nat.succ_lt_succ hj)
      have hIdx : addr + (j + 1) = (addr + 1) + j := by
        rw [Nat.add_comm j 1, ← Nat.add_assoc addr 1 j]
      rw [hIdx] at this; exact this)
    rw [hH, hT]

private theorem storeBytesLEOutGov (m : WMem) (k a0 val a1 : Nat)
    (hO : a1 < a0 ∨ a0 + k ≤ a1) :
    (storeBytesLE m a0 val k).bytes a1 = m.bytes a1 := by
  induction k generalizing a0 val with
  | zero => rfl
  | succ k' ih =>
    unfold storeBytesLE storeByte
    dsimp only
    have hNe : natEq a1 a0 = false := by
      cases hO with
      | inl hL => exact natEqFalseIff.mpr (Nat.ne_of_lt hL)
      | inr hR =>
        have : a0 < a1 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k')) hR
        exact natEqFalseIff.mpr (Nat.ne_of_gt this)
    rw [hNe]; dsimp only [cond]
    have hO' : a1 < a0 + 1 ∨ (a0 + 1) + k' ≤ a1 := by
      cases hO with
      | inl hL => exact Or.inl (Nat.lt_trans hL (Nat.lt_succ_self a0))
      | inr hR =>
        right
        rw [Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]; exact hR
    exact ih (a0 + 1) (val / 256) hO'

theorem execCopyWordsOk (mod : WModule) (fuel src dst count : Nat) (mem : WMem)
    (hSrcEnd : src + count * 8 ≤ govMemPageBytes)
    (hDstEnd : dst + count * 8 ≤ govMemPageBytes)
    (hDisj : src + count * 8 ≤ dst ∨ dst + count * 8 ≤ src)
    (hPages : 1 ≤ mem.pages)
    (hFuel : count + 1 ≤ fuel) :
    ∃ (lsOut : List WVal) (memOut : WMem),
      execInstrs mod fuel
          { stack := [], locals := [.i32 src, .i32 dst, .i32 count] ++ fnCopyWords.locals.map wValDefault, mem := mem }
          fnCopyWords.body =
        .normal { stack := [], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 dst ∧
      memPreservesRange mem memOut (dst + count * 8) govMemPageBytes ∧
      (∀ k, k < count → loadU64LE memOut (dst + k * 8) = loadU64LE mem (src + k * 8)) := by
  have hCountLe : count ≤ govMemPageBytes :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one count).symm)
      (Nat.mul_le_mul_left count (natBleTrueIff 1 8 |>.mp rfl)))
      (Nat.le_trans (Nat.le_add_left _ dst) hDstEnd)
  have hCount32 : count < u32Mod := ltU32OfLeGovPage hCountLe
  have hSrc32 : src < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right src _) hSrcEnd)
  have hDst32 : dst < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right dst _) hDstEnd)
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    ls = [.i32 src, .i32 dst, .i32 count, .i32 i] ∧
    i ≤ count ∧
    m.pages = mem.pages ∧
    (∀ addr, addr < dst → m.bytes addr = mem.bytes addr) ∧
    (∀ addr, dst + i * 8 ≤ addr → m.bytes addr = mem.bytes addr) ∧
    (∀ k, k < i → loadU64LE m (dst + k * 8) = loadU64LE mem (src + k * 8))
  have hRes := execWasmForLoop mod 3 2 count fuel
    [ .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add,
      .localGet 0, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
      .i64Store 0 ]
    Inv 0 hCount32 (by rw [Nat.add_zero]; exact hFuel)
    [.i32 src, .i32 dst, .i32 count, .i32 0]
    [.i32 src, .i32 dst, .i32 count, .i32 0]
    mem rfl rfl
    ⟨rfl, Nat.zero_le count, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    (fun f i ls m hi _ hInv _ _ => by
      rcases hInv with ⟨rfl, _, hPg, hPre, hPost, hCop⟩
      have hStep8 : i * 8 + 8 = (i + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
      have hMulLe : (i + 1) * 8 ≤ count * 8 := Nat.mul_le_mul_right 8 hi
      have hSrcWEnd : src + i * 8 + 8 ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStep8]; exact Nat.le_trans (Nat.add_le_add_left hMulLe src) hSrcEnd
      have hDstWEnd : dst + i * 8 + 8 ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStep8]; exact Nat.le_trans (Nat.add_le_add_left hMulLe dst) hDstEnd
      have hMemGe : govMemPageBytes ≤ memByteSize m := by
        have h1 : 1 * pageBytes ≤ m.pages * pageBytes :=
          Nat.mul_le_mul_right pageBytes (hPg.symm ▸ hPages)
        exact h1
      have hSrcWMem : src + i * 8 + 8 ≤ memByteSize m := Nat.le_trans hSrcWEnd hMemGe
      have hDstWMem : dst + i * 8 + 8 ≤ memByteSize m := Nat.le_trans hDstWEnd hMemGe
      obtain ⟨v, hLoadM⟩ : ∃ v, loadU64LE m (src + i * 8) = some v :=
        ⟨loadBytesLE m (src + i * 8) 8, by
          unfold loadU64LE; rw [(natBleTrueIff _ _).mpr hSrcWMem]; rfl⟩
      have hVlt : v < u64Mod := loadU64LELt hLoadM
      let m' := storeBytesLE m (dst + i * 8) v 8
      have hStore : storeU64LE m (dst + i * 8) v = some m' := storeU64LEBounds hDstWMem
      have hSrcEqMem : loadU64LE m (src + i * 8) = loadU64LE mem (src + i * 8) := by
        unfold loadU64LE
        have hSz : memByteSize m = memByteSize mem := by unfold memByteSize; rw [hPg]
        rw [hSz]
        cases Nat.ble (src + i * 8 + 8) (memByteSize mem) with
        | false => rfl
        | true =>
          dsimp only [cond]
          apply congrArg some
          apply loadBytesLECongrGov m mem 8 (src + i * 8)
          intro j hj
          cases hDisj with
          | inl hSD =>
            have h1 : src + i * 8 + j < src + (i + 1) * 8 := by
              rw [← hStep8, Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hj (i * 8)) src
            exact hPre _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.add_le_add_left hMulLe src) hSD))
          | inr hDS =>
            have h1 : dst + i * 8 ≤ dst + count * 8 :=
              Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hi)) dst
            have h2 : src ≤ src + (i * 8 + j) := Nat.le_add_right src _
            exact hPost _ (by rw [Nat.add_assoc]; exact Nat.le_trans h1 (Nat.le_trans hDS h2))
      have hi32 : i < u32Mod := Nat.lt_trans hi hCount32
      have hMul32 : i * 8 < u32Mod :=
        ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ dst) hDstWEnd))
      have hSrcA32 : src + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hSrcWEnd)
      have hDstA32 : dst + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hDstWEnd)
      refine ⟨[.i32 src, .i32 dst, .i32 count, .i32 i], m', ?_, rfl, rfl, [.i32 src, .i32 dst, .i32 count, .i32 (i + 1)], rfl, ?_⟩
      · refine Eq.trans (execInstrSeq mod f _ [.localGet 1] _ _ (execLocalGet mod f 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Const 8] _ _ (execI32Const mod f 8 _ h8_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Mul] _ _ (execI32Mul mod f i 8 _ _ _ hi32 h8_32 hMul32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Add] _ _ (execI32Add mod f dst (i * 8) _ _ _ hDst32 hMul32 hDstA32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 0] _ _ (execLocalGet mod f 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Const 8] _ _ (execI32Const mod f 8 _ h8_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Mul] _ _ (execI32Mul mod f i 8 _ _ _ hi32 h8_32 hMul32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Add] _ _ (execI32Add mod f src (i * 8) _ _ _ hSrc32 hMul32 hSrcA32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (src + i * 8) v _ _ _ hSrcA32 (by rw [Nat.add_zero]; exact hLoadM))) ?_; dsimp only
        exact execI64Store mod f 0 (dst + i * 8) v _ _ _ _ hDstA32 hVlt (by rw [Nat.add_zero]; exact hStore)
      · refine ⟨rfl, hi, ?_, ?_, ?_, ?_⟩
        · rw [storeBytesLEPages m (dst + i * 8) v 8]; exact hPg
        · intro addr hLt
          rw [storeBytesLEOutGov m 8 (dst + i * 8) v addr (Or.inl (Nat.lt_of_lt_of_le hLt (Nat.le_add_right dst _)))]
          exact hPre addr hLt
        · intro addr hGe
          have hO : dst + i * 8 + 8 ≤ addr := by rw [Nat.add_assoc, hStep8]; exact hGe
          rw [storeBytesLEOutGov m 8 (dst + i * 8) v addr (Or.inr hO)]
          exact hPost addr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_succ i)) dst) hGe)
        · intro k hk
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
          | inl hkLt =>
            have hDisjW : dst + i * 8 + 8 ≤ dst + k * 8 ∨ dst + k * 8 + 8 ≤ dst + i * 8 := by
              right
              have hKS : k * 8 + 8 = (k + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
              rw [Nat.add_assoc, hKS]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 hkLt) dst
            rw [loadU64LEStoreU64LEDisjoint hStore hDisjW]
            exact hCop k hkLt
          | inr hkEq =>
            subst hkEq
            rw [loadU64LEStoreU64LESelf hStore, i64MaskId hVlt, ← hLoadM, hSrcEqMem])
  obtain ⟨lsOut, memOut, hEx, _, _, hPg, hPre, hPost, hCop⟩ := hRes
  have hLoadCongr : ∀ (a : Nat),
      (∀ j, j < 8 → memOut.bytes (a + j) = mem.bytes (a + j)) →
      loadU64LE memOut a = loadU64LE mem a := by
    intro a hS
    unfold loadU64LE
    have hSz : memByteSize memOut = memByteSize mem := by unfold memByteSize; rw [hPg]
    rw [hSz]
    cases Nat.ble (a + 8) (memByteSize mem) with
    | false => rfl
    | true =>
      dsimp only [cond]; apply congrArg some
      exact loadBytesLECongrGov memOut mem 8 a hS
  refine ⟨lsOut, memOut, hEx, hPg, ?_, ?_, hCop⟩
  · intro a _ hHi
    exact hLoadCongr a (fun j hj => hPre (a + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj a) hHi))
  · intro a hLo _
    exact hLoadCongr a (fun j _ => hPost (a + j) (Nat.le_trans hLo (Nat.le_add_right a j)))

/-! ## 8. Exact Refinement Theorems for All 20 Read-Only Helper Functions -/

theorem natEqComm (a b : Nat) : natEq a b = natEq b a := by
  cases h : natEq a b with
  | true => rw [natEqSound h, natEqRefl]
  | false =>
    cases h2 : natEq b a with
    | false => rfl
    | true =>
      have hEq : b = a := natEqSound h2
      have hT : natEq a b = true := hEq ▸ natEqRefl b
      rw [h] at hT; exact Bool.noConfusion hT

theorem execI32AndU32 (mod : WModule) (fuel : Nat) (b1 b2 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel
      { stack := .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem }
      [.i32And] =
    .normal { stack := .i32 (cond (b1 && b2) 1 0) :: rest, locals := locals, mem := mem } :=
  execI32AndBool mod fuel b1 b2 rest locals mem

theorem execI32EqzU32 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
      [.i32Eqz] =
    .normal { stack := .i32 (cond (!b) 1 0) :: rest, locals := locals, mem := mem } :=
  execI32EqzBool mod fuel b rest locals mem

theorem execIfElseRet0 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
      [.ifElse .empty [.i32Const 0, .ret] []] =
    cond b (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem })
           (.normal { stack := rest, locals := locals, mem := mem }) :=
  execIfElseBoolRetI32 mod fuel b 0 rest locals mem u32ModPos

theorem execIfElseRet1 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
      [.ifElse .empty [.i32Const 1, .ret] []] =
    cond b (.ret { stack := .i32 1 :: rest, locals := locals, mem := mem })
           (.normal { stack := rest, locals := locals, mem := mem }) :=
  execIfElseBoolRetI32 mod fuel b 1 rest locals mem (ltU32OfLeGovPage (natBleTrueIff 1 65536 |>.mp rfl))

theorem execI32Const1 (mod : WModule) (fuel : Nat) (st : WState) :
    execInstrs mod fuel st [.i32Const 1] =
      .normal { stack := .i32 1 :: st.stack, locals := st.locals, mem := st.mem } :=
  execI32Const mod fuel 1 st (ltU32OfLeGovPage (natBleTrueIff 1 65536 |>.mp rfl))

/-- Helper: `execAnyLoopK` supports arbitrary `Keep : List WVal → Prop` and scratch-local writes. -/
theorem execAnyLoopK (mod : WModule) (fuel idxLoc limLoc len stepFuel : Nat)
    (stepBody : List WInstr) (ls0 lsInit : List WVal) (mem : WMem)
    (Keep : List WVal → Prop) (pred : Nat → Bool) (res : Bool)
    (hLen32 : len < u32Mod)
    (hFuel : len + 1 + stepFuel ≤ fuel)
    (hSet0 : listSet ls0 idxLoc (.i32 0) = some lsInit)
    (hLim0 : listGetOpt lsInit limLoc = some (.i32 len))
    (hKeep0 : Keep lsInit)
    (hSpec : (res = true ∧ ∃ k, k < len ∧ pred k = true) ∨ (res = false ∧ ∀ j, j < len → pred j = false))
    (hStep : ∀ f i ls, i < len → stepFuel ≤ f →
      Keep ls →
      (∀ j, j < i → pred j = false) →
      listGetOpt ls idxLoc = some (.i32 i) →
      listGetOpt ls limLoc = some (.i32 len) →
      (pred i = true → ∃ lsR,
        execInstrs mod f { stack := [], locals := ls, mem := mem } stepBody =
          .ret { stack := [.i32 1], locals := lsR, mem := mem }) ∧
      (pred i = false → ∃ ls',
        execInstrs mod f { stack := [], locals := ls, mem := mem } stepBody =
          .normal { stack := [], locals := ls', mem := mem } ∧
        listGetOpt ls' idxLoc = some (.i32 i) ∧
        listGetOpt ls' limLoc = some (.i32 len) ∧
        ∃ lsNext, listSet ls' idxLoc (.i32 (i + 1)) = some lsNext ∧
          Keep lsNext ∧ listGetOpt lsNext limLoc = some (.i32 len))) :
    execResIsI32
      (execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop idxLoc limLoc stepBody ++ [.i32Const 0]))
      (cond res 1 0) mem := by
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ Keep ls ∧ (∀ j, j < i → pred j = false) ∧ listGetOpt ls limLoc = some (.i32 len)
  let Done : WStepResult → Prop := fun r =>
    execResIsI32
      (match r with
       | .normal st' => execInstrs mod fuel st' [.i32Const 0]
       | .branch d st' => .branch d st'
       | .ret st' => .ret st'
       | .trap => .trap
       | .outOfFuel => .outOfFuel)
      (cond res 1 0) mem
  rw [execInstrsAppend]
  exact execWasmForLoopDone mod idxLoc limLoc len fuel stepBody Inv Done stepFuel
    hLen32 hFuel ls0 lsInit mem hSet0 hLim0
    ⟨rfl, hKeep0, fun _ hj => absurd hj (Nat.not_lt_zero _), hLim0⟩
    (fun ls m hInv => by
      rcases hInv with ⟨rfl, _, hAllF, _⟩
      cases hSpec with
      | inl hT => obtain ⟨_, k, hkLt, hkT⟩ := hT; have := hAllF k hkLt; rw [this] at hkT; cases hkT
      | inr hF =>
        dsimp only [Done]; rw [hF.1]; dsimp only [cond]
        rw [execI32Const mod fuel 0 _ u32ModPos]
        exact ⟨ls, Or.inl rfl⟩)
    (fun f i ls m hi hf hInv hIdx hLim => by
      rcases hInv with ⟨rfl, hK, hAllF, _⟩
      have ⟨hT, hF⟩ := hStep f i ls hi hf hK hAllF hIdx hLim
      cases hP : pred i with
      | true =>
        have hResT : res = true := by
          cases hSpec with
          | inl h => exact h.1
          | inr h => have := h.2 i hi; rw [hP] at this; cases this
        obtain ⟨lsR, hExR⟩ := hT hP
        exact Or.inr (Or.inr ⟨{ stack := [.i32 1], locals := lsR, mem := m }, hExR,
          by dsimp only [Done]; exact ⟨lsR, Or.inr (by rw [hResT]; rfl)⟩⟩)
      | false =>
        obtain ⟨ls', hExN, hIdx', hLim', lsNext, hSetN, hKN, hLimN⟩ := hF hP
        exact Or.inl ⟨ls', m, hExN, hIdx', hLim', lsNext, hSetN,
          ⟨rfl, hKN, fun j hj => by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
            | inl hjLt => exact hAllF j hjLt
            | inr hjEq => subst hjEq; exact hP, hLimN⟩⟩)

/-- Helper: `execAllLoopK` supports arbitrary `Keep : List WVal → Prop` and scratch-local writes. -/
theorem execAllLoopK (mod : WModule) (fuel idxLoc limLoc len stepFuel : Nat)
    (stepBody : List WInstr) (ls0 lsInit : List WVal) (mem : WMem)
    (Keep : List WVal → Prop) (pred : Nat → Bool) (res : Bool)
    (hLen32 : len < u32Mod)
    (hFuel : len + 1 + stepFuel ≤ fuel)
    (hSet0 : listSet ls0 idxLoc (.i32 0) = some lsInit)
    (hLim0 : listGetOpt lsInit limLoc = some (.i32 len))
    (hKeep0 : Keep lsInit)
    (hSpec : (res = false ∧ ∃ k, k < len ∧ pred k = false) ∨ (res = true ∧ ∀ j, j < len → pred j = true))
    (hStep : ∀ f i ls, i < len → stepFuel ≤ f →
      Keep ls →
      (∀ j, j < i → pred j = true) →
      listGetOpt ls idxLoc = some (.i32 i) →
      listGetOpt ls limLoc = some (.i32 len) →
      (pred i = false → ∃ lsR,
        execInstrs mod f { stack := [], locals := ls, mem := mem } stepBody =
          .ret { stack := [.i32 0], locals := lsR, mem := mem }) ∧
      (pred i = true → ∃ ls',
        execInstrs mod f { stack := [], locals := ls, mem := mem } stepBody =
          .normal { stack := [], locals := ls', mem := mem } ∧
        listGetOpt ls' idxLoc = some (.i32 i) ∧
        listGetOpt ls' limLoc = some (.i32 len) ∧
        ∃ lsNext, listSet ls' idxLoc (.i32 (i + 1)) = some lsNext ∧
          Keep lsNext ∧ listGetOpt lsNext limLoc = some (.i32 len))) :
    execResIsI32
      (execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop idxLoc limLoc stepBody ++ [.i32Const 1]))
      (cond res 1 0) mem := by
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ Keep ls ∧ (∀ j, j < i → pred j = true) ∧ listGetOpt ls limLoc = some (.i32 len)
  let Done : WStepResult → Prop := fun r =>
    execResIsI32
      (match r with
       | .normal st' => execInstrs mod fuel st' [.i32Const 1]
       | .branch d st' => .branch d st'
       | .ret st' => .ret st'
       | .trap => .trap
       | .outOfFuel => .outOfFuel)
      (cond res 1 0) mem
  rw [execInstrsAppend]
  exact execWasmForLoopDone mod idxLoc limLoc len fuel stepBody Inv Done stepFuel
    hLen32 hFuel ls0 lsInit mem hSet0 hLim0
    ⟨rfl, hKeep0, fun _ hj => absurd hj (Nat.not_lt_zero _), hLim0⟩
    (fun ls m hInv => by
      rcases hInv with ⟨rfl, _, hAllT, _⟩
      cases hSpec with
      | inl hF => obtain ⟨_, k, hkLt, hkF⟩ := hF; have := hAllT k hkLt; rw [this] at hkF; cases hkF
      | inr hT =>
        dsimp only [Done]; rw [hT.1]; dsimp only [cond]
        rw [execI32Const1 mod fuel]
        exact ⟨ls, Or.inl rfl⟩)
    (fun f i ls m hi hf hInv hIdx hLim => by
      rcases hInv with ⟨rfl, hK, hAllT, _⟩
      have ⟨hF, hT⟩ := hStep f i ls hi hf hK hAllT hIdx hLim
      cases hP : pred i with
      | false =>
        have hResF : res = false := by
          cases hSpec with
          | inl h => exact h.1
          | inr h => have := h.2 i hi; rw [hP] at this; cases this
        obtain ⟨lsR, hExR⟩ := hF hP
        exact Or.inr (Or.inr ⟨{ stack := [.i32 0], locals := lsR, mem := m }, hExR,
          by dsimp only [Done]; exact ⟨lsR, Or.inr (by rw [hResF]; rfl)⟩⟩)
      | true =>
        obtain ⟨ls', hExN, hIdx', hLim', lsNext, hSetN, hKN, hLimN⟩ := hT hP
        exact Or.inl ⟨ls', m, hExN, hIdx', hLim', lsNext, hSetN,
          ⟨rfl, hKN, fun j hj => by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
            | inl hjLt => exact hAllT j hjLt
            | inr hjEq => subst hjEq; exact hP, hLimN⟩⟩)

theorem pairHasFirstSpec (u : Nat) (xs : List (Nat × Nat)) :
    (pairHasFirst u xs = true ∧ ∃ k a b, listGetOpt xs k = some (a, b) ∧ natEq a u = true) ∨
    (pairHasFirst u xs = false ∧ ∀ k a b, listGetOpt xs k = some (a, b) → natEq a u = false) := by
  induction xs with
  | nil => exact Or.inr ⟨rfl, fun _ _ _ h => by cases h⟩
  | cons p ps ih =>
    cases p with
    | mk x y =>
      unfold pairHasFirst; rw [natBeqEqNatEq, natEqComm u x]
      cases hE : natEq x u with
      | true => exact Or.inl ⟨rfl, 0, x, y, rfl, hE⟩
      | false =>
        cases ih with
        | inl hT => obtain ⟨hEq, k, a, b, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, a, b, hG, hM⟩
        | inr hF =>
          refine Or.inr ⟨hF.1, fun k a b hG => ?_⟩
          cases k with
          | zero => dsimp only [listGetOpt] at hG; injection hG with h1; injection h1 with hx _; subst hx; exact hE
          | succ k' => exact hF.2 k' a b hG

theorem allBoolSpec (p : Nat → Bool) (xs : List Nat) :
    (allBool p xs = false ∧ ∃ k x, listGetOpt xs k = some x ∧ p x = false) ∨
    (allBool p xs = true ∧ ∀ k x, listGetOpt xs k = some x → p x = true) := by
  induction xs with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons y ys ih =>
    unfold allBool
    cases hP : p y with
    | false => exact Or.inl ⟨rfl, 0, y, rfl, hP⟩
    | true =>
      rw [Bool.true_and]
      cases ih with
      | inl hF => obtain ⟨hEq, k, x, hG, hM⟩ := hF; exact Or.inl ⟨hEq, k + 1, x, hG, hM⟩
      | inr hT =>
        refine Or.inr ⟨hT.1, fun k x hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hx; subst hx; exact hP
        | succ k' => exact hT.2 k' x hG

theorem containsNatSpec (k : Nat) (xs : List Nat) :
    (containsNat k xs = true ∧ ∃ i x, listGetOpt xs i = some x ∧ natEq x k = true) ∨
    (containsNat k xs = false ∧ ∀ i x, listGetOpt xs i = some x → natEq x k = false) := by
  induction xs with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons y ys ih =>
    unfold containsNat; rw [natBeqEqNatEq]
    cases hE : natEq y k with
    | true => exact Or.inl ⟨rfl, 0, y, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, i, x, hG, hM⟩ := hT; exact Or.inl ⟨hEq, i + 1, x, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun i x hG => ?_⟩
        cases i with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hx; subst hx; exact hE
        | succ i' => exact hF.2 i' x hG

theorem natListEqSpec (xs ys : List Nat) (hLen : xs.length = ys.length) :
    (natListEq xs ys = false ∧ ∃ k x y, listGetOpt xs k = some x ∧ listGetOpt ys k = some y ∧ natEq x y = false) ∨
    (natListEq xs ys = true ∧ ∀ k x y, listGetOpt xs k = some x → listGetOpt ys k = some y → natEq x y = true) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr ⟨rfl, fun _ _ _ h _ => by cases h⟩
    | cons _ _ => cases hLen
  | cons a as ih =>
    cases ys with
    | nil => cases hLen
    | cons b bs =>
      unfold natListEq; rw [natBeqEqNatEq]
      cases hE : natEq a b with
      | false => exact Or.inl ⟨rfl, 0, a, b, rfl, rfl, hE⟩
      | true =>
        rw [Bool.true_and]
        cases ih bs (Nat.succ.inj hLen) with
        | inl hF => obtain ⟨hEq, k, x, y, hGx, hGy, hNe⟩ := hF; exact Or.inl ⟨hEq, k + 1, x, y, hGx, hGy, hNe⟩
        | inr hT =>
          refine Or.inr ⟨hT.1, fun k x y hGx hGy => ?_⟩
          cases k with
          | zero =>
            dsimp only [listGetOpt] at hGx hGy
            injection hGx with hx; injection hGy with hy; subst hx; subst hy; exact hE
          | succ k' => exact hT.2 k' x y hGx hGy

theorem listAnySpec {α : Type} (p : α → Bool) (xs : List α) :
    (xs.foldr (fun x acc => if p x then true else acc) false = true ∧
      ∃ k x, listGetOpt xs k = some x ∧ p x = true) ∨
    (xs.foldr (fun x acc => if p x then true else acc) false = false ∧
      ∀ k x, listGetOpt xs k = some x → p x = false) := by
  induction xs with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons y ys ih =>
    dsimp only [List.foldr]
    cases hP : p y with
    | true => exact Or.inl ⟨rfl, 0, y, rfl, hP⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, x, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, x, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k x hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hx; subst hx; exact hP
        | succ k' => exact hF.2 k' x hG

/-! ### Helper Spec Equalities to `GovState` / `GovExec` -/

theorem hasDepIdSpec (u : Nat) (ds : List DepEntry) :
    (hasDepId u ds = true ∧ ∃ k d, listGetOpt ds k = some d ∧ natEq d.depId u = true) ∨
    (hasDepId u ds = false ∧ ∀ k d, listGetOpt ds k = some d → natEq d.depId u = false) := by
  induction ds with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons e es ih =>
    unfold hasDepId; rw [natBeqEqNatEq]
    cases hE : natEq e.depId u with
    | true => exact Or.inl ⟨rfl, 0, e, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, d, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, d, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k d hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hd; subst hd; exact hE
        | succ k' => exact hF.2 k' d hG

theorem hasAttemptIdSpec (aid : Nat) (ps : List PendingAttempt) :
    (hasAttemptId aid ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ natEq p.attemptId aid = true) ∨
    (hasAttemptId aid ps = false ∧ ∀ k p, listGetOpt ps k = some p → natEq p.attemptId aid = false) := by
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasAttemptId; rw [natBeqEqNatEq]
    cases hE : natEq q.attemptId aid with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem hasConsumedReceiptSpec (tok : ReceiptToken) (rs : List ReceiptToken) :
    (hasConsumedReceipt tok rs = true ∧ ∃ k r, listGetOpt rs k = some r ∧ receiptTokenEq tok r = true) ∨
    (hasConsumedReceipt tok rs = false ∧ ∀ k r, listGetOpt rs k = some r → receiptTokenEq tok r = false) := by
  induction rs with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasConsumedReceipt
    cases hE : receiptTokenEq tok q with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, r, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, r, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k r hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hr; subst hr; exact hE
        | succ k' => exact hF.2 k' r hG

theorem hasMatchingLocalQueueSpec (aid ep : Nat) (ps : List PendingAttempt) :
    let m (p : PendingAttempt) := natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch ep
    (hasMatchingLocalQueue aid ep ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ m p = true) ∨
    (hasMatchingLocalQueue aid ep ps = false ∧ ∀ k p, listGetOpt ps k = some p → m p = false) := by
  have hEqSt (st : AttemptStage) : isLocallyQueuedStage st = natEq (stageTag st) 0 := by cases st <;> rfl
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasMatchingLocalQueue
    rw [natBeqEqNatEq, natBeqEqNatEq, hEqSt]
    cases hE : (natEq q.attemptId aid && natEq (stageTag q.stage) 0 && natEq q.stageEpoch ep) with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem hasMatchingDispatchSpec (aid ep : Nat) (ps : List PendingAttempt) :
    let m (p : PendingAttempt) := natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch ep
    (hasMatchingDispatch aid ep ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ m p = true) ∨
    (hasMatchingDispatch aid ep ps = false ∧ ∀ k p, listGetOpt ps k = some p → m p = false) := by
  have hEqSt (st : AttemptStage) : isDispatchedStage st = natEq (stageTag st) 1 := by cases st <;> rfl
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasMatchingDispatch
    rw [natBeqEqNatEq, natBeqEqNatEq, hEqSt]
    cases hE : (natEq q.attemptId aid && natEq (stageTag q.stage) 1 && natEq q.stageEpoch ep) with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem hasMatchingConfirmSpec (aid ep fseq : Nat) (deps : List Nat) (ps : List PendingAttempt) :
    let m (p : PendingAttempt) :=
      natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch ep &&
      natEq p.fenceSeq fseq && natListEq p.deps deps
    (hasMatchingConfirm aid ep fseq deps ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ m p = true) ∨
    (hasMatchingConfirm aid ep fseq deps ps = false ∧ ∀ k p, listGetOpt ps k = some p → m p = false) := by
  have hEqSt (st : AttemptStage) : isDispatchedStage st = natEq (stageTag st) 1 := by cases st <;> rfl
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasMatchingConfirm
    rw [natBeqEqNatEq, natBeqEqNatEq, natBeqEqNatEq, hEqSt]
    cases hE : (natEq q.attemptId aid && natEq (stageTag q.stage) 1 && natEq q.stageEpoch ep &&
        natEq q.fenceSeq fseq && natListEq q.deps deps) with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem hasMatchingIndeterminateSpec (aid ep : Nat) (deps : List Nat) (ps : List PendingAttempt) :
    let m (p : PendingAttempt) :=
      natEq p.attemptId aid && natEq (stageTag p.stage) 2 && natEq p.stageEpoch ep &&
      natListEq p.deps deps
    (hasMatchingIndeterminate aid ep deps ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ m p = true) ∨
    (hasMatchingIndeterminate aid ep deps ps = false ∧ ∀ k p, listGetOpt ps k = some p → m p = false) := by
  have hEqSt (st : AttemptStage) : isIndeterminateStage st = natEq (stageTag st) 2 := by cases st <;> rfl
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasMatchingIndeterminate
    rw [natBeqEqNatEq, natBeqEqNatEq, hEqSt]
    cases hE : (natEq q.attemptId aid && natEq (stageTag q.stage) 2 && natEq q.stageEpoch ep &&
        natListEq q.deps deps) with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem hasAuthorizedLocalQueueSpec (s : GovRuntimeState) (aid : Nat) (ps : List PendingAttempt) :
    let m (p : PendingAttempt) :=
      natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch &&
      dispatchAuthorized s aid p.deps
    (hasAuthorizedLocalQueue s aid ps = true ∧ ∃ k p, listGetOpt ps k = some p ∧ m p = true) ∨
    (hasAuthorizedLocalQueue s aid ps = false ∧ ∀ k p, listGetOpt ps k = some p → m p = false) := by
  have hEqSt (st : AttemptStage) : isLocallyQueuedStage st = natEq (stageTag st) 0 := by cases st <;> rfl
  induction ps with
  | nil => exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
  | cons q qs ih =>
    unfold hasAuthorizedLocalQueue
    rw [natBeqEqNatEq, natBeqEqNatEq, hEqSt]
    cases hE : (natEq q.attemptId aid && natEq (stageTag q.stage) 0 && natEq q.stageEpoch s.stageEpoch &&
        dispatchAuthorized s aid q.deps) with
    | true => exact Or.inl ⟨rfl, 0, q, rfl, hE⟩
    | false =>
      cases ih with
      | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k + 1, p, hG, hM⟩
      | inr hF =>
        refine Or.inr ⟨hF.1, fun k p hG => ?_⟩
        cases k with
        | zero => dsimp only [listGetOpt] at hG; injection hG with hp; subst hp; exact hE
        | succ k' => exact hF.2 k' p hG

theorem receiptTokenEqComm (a b : ReceiptToken) :
    receiptTokenEq a b =
      (natEq b.tokenAttemptId a.tokenAttemptId &&
       natEq b.tokenEpoch a.tokenEpoch &&
       natEq b.tokenFenceSeq a.tokenFenceSeq &&
       natEq (boolToU64 b.attestedOk) (boolToU64 a.attestedOk) &&
       natListEq a.tokenDeps b.tokenDeps) := by
  unfold receiptTokenEq
  rw [natBeqEqNatEq, natBeqEqNatEq, natBeqEqNatEq,
      natEqComm a.tokenAttemptId b.tokenAttemptId,
      natEqComm a.tokenEpoch b.tokenEpoch,
      natEqComm a.tokenFenceSeq b.tokenFenceSeq]
  cases a.attestedOk <;> cases b.attestedOk <;>
    cases natEq b.tokenAttemptId a.tokenAttemptId <;>
    cases natEq b.tokenEpoch a.tokenEpoch <;>
    cases natEq b.tokenFenceSeq a.tokenFenceSeq <;>
    cases natListEq a.tokenDeps b.tokenDeps <;> rfl

theorem allUntaintedDepsEqAllBool (w : WorldNode) (xs : List Nat) :
    allUntaintedDeps w xs = allBool (fun u => !(isTaintedDep w u)) xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    unfold allUntaintedDeps allBool
    rw [ih]

/-! ### Exact Fuel Constants for Helpers -/

def depFuelBound (r : Nat) : Nat := 40 + r * 40 + r * r

theorem depFuelStep (r : Nat) : depFuelBound r + r + 15 ≤ depFuelBound (r + 1) := by
  unfold depFuelBound
  have hSq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    calc (r + 1) * (r + 1)
        = r * (r + 1) + 1 * (r + 1) := addMulSplit r 1 (r + 1)
      _ = (r * r + r * 1) + (r + 1) := by rw [Nat.mul_add, Nat.one_mul]
      _ = (r * r + r) + (r + 1) := by rw [Nat.mul_one]
      _ = r * r + (r + r) + 1 := by rw [Nat.add_assoc (r * r) r (r + 1), ← Nat.add_assoc r r 1, ← Nat.add_assoc (r * r) (r + r) 1]
      _ = r * r + 2 * r + 1 := by rw [Nat.two_mul]
  have hMul : (r + 1) * 40 = r * 40 + 40 := by rw [addMulSplit, Nat.one_mul]
  rw [hSq, hMul]
  have h1 : 15 ≤ 41 := natBleTrueIff 15 41 |>.mp rfl
  have h2 : r ≤ 2 * r := by rw [Nat.two_mul]; exact Nat.le_add_right r r
  calc 40 + r * 40 + r * r + r + 15
      = (40 + r * 40 + r * r) + (r + 15) := by rw [Nat.add_assoc]
    _ ≤ (40 + r * 40 + r * r) + (2 * r + 41) := Nat.add_le_add_left (Nat.add_le_add h2 h1) _
    _ = 40 + (r * 40 + 40) + (r * r + 2 * r + 1) := by
        calc (40 + r * 40 + r * r) + (2 * r + 41)
            = (40 + r * 40 + r * r) + (40 + (2 * r + 1)) := by
                rw [show (41 : Nat) = 40 + 1 from rfl, Nat.add_comm (2 * r) (40 + 1),
                    Nat.add_assoc 40 1 (2 * r), Nat.add_comm 1 (2 * r)]
          _ = ((40 + r * 40) + 40) + (r * r + (2 * r + 1)) := by rw [Nat.add_add_add_comm]
          _ = 40 + (r * 40 + 40) + (r * r + 2 * r + 1) := by
                rw [Nat.add_assoc 40 (r * 40) 40, ← Nat.add_assoc (r * r) (2 * r) 1]

private theorem maxDepsFuelLt : depFuelBound maxDeps ≤ 936 := natBleTrueIff _ _ |>.mp rfl

/-! ### Exact Proofs of All 20 Helper Functions -/

theorem execPairHasFirstOk (mod : WModule) (fuel base u : Nat) (xs : List (Nat × Nat)) (mem : WMem)
    (hEnd : base + xs.length * pairEntrySize ≤ govMemPageBytes)
    (hu : u < u64Mod)
    (hList : memHasPairList mem base xs)
    (hFuel : xs.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 base, .i32 xs.length, .i64 u] ++ fnPairHasFirst.locals.map wValDefault, mem := mem }
        fnPairHasFirst.body)
      (cond (pairHasFirst u xs) 1 0) mem := by
  have hBase32 : base < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right base _) hEnd)
  have hLen32 : xs.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one xs.length).symm)
      (Nat.mul_le_mul_left xs.length (natBleTrueIff 1 16 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ base) hEnd))
  have h16_32 : pairEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff 16 65536 |>.mp rfl)
  let pred : Nat → Bool := fun i =>
    match listGetOpt xs i with
    | some (a, _) => natEq a u
    | none => false
  have hSpec : (pairHasFirst u xs = true ∧ ∃ k, k < xs.length ∧ pred k = true) ∨
      (pairHasFirst u xs = false ∧ ∀ j, j < xs.length → pred j = false) := by
    cases pairHasFirstSpec u xs with
    | inl hT =>
      obtain ⟨hEq, k, a, b, hG, hM⟩ := hT
      refine Or.inl ⟨hEq, k, listGetOptLtOfSome hG, ?_⟩
      change (match listGetOpt xs k with | some (a, _) => natEq a u | none => false) = true
      rw [hG]; exact hM
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨⟨a, b⟩, hG⟩ := listGetOptSomeOfLt xs j hj
      change (match listGetOpt xs j with | some (a, _) => natEq a u | none => false) = false
      rw [hG]; exact hF.2 j a b hG
  exact execAnyLoopK mod fuel 3 1 xs.length 0 _
    [.i32 base, .i32 xs.length, .i64 u, .i32 0]
    [.i32 base, .i32 xs.length, .i64 u, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 base) ∧ listGetOpt ls 2 = some (.i64 u) ∧ ls.length = 4)
    pred (pairHasFirst u xs) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h2, hLen4⟩
      obtain ⟨⟨a, b⟩, hG⟩ := listGetOptSomeOfLt xs i hi
      have hLoad := (memHasPairListGet hList hG).1
      have haLt : a < u64Mod := loadU64LELt hLoad
      have hMulLe : (i + 1) * pairEntrySize ≤ xs.length * pairEntrySize := Nat.mul_le_mul_right pairEntrySize hi
      have hStep16 : i * pairEntrySize + 16 = (i + 1) * pairEntrySize := by
        rw [addMulSplit, Nat.one_mul]; rfl
      have hAddrEnd : base + i * pairEntrySize + 8 ≤ govMemPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _)
          (by rw [Nat.add_assoc, hStep16]; exact Nat.le_trans (Nat.add_le_add_left hMulLe base) hEnd)
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pairEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ base) hAddrEnd))
      have hAddr32 : base + i * pairEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .localGet 3, .i32Const pairEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 2, .i64Eq,
              .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq a u)
            (.ret { stack := [.i32 1], locals := ls, mem := mem })
            (.normal { stack := [], locals := ls, mem := mem }) := by
        rw [show ([ .localGet 0, .localGet 3, .i32Const pairEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 2, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.localGet 3] ++ ([.i32Const pairEntrySize] ++ ([.i32Mul] ++
            ([.i32Add] ++ ([.i64Load 0] ++ ([.localGet 2] ++ ([.i64Eq] ++
            [.ifElse .empty [.i32Const 1, .ret] []]))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pairEntrySize _ h16_32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pairEntrySize _ _ _ hi32 h16_32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f base (i * pairEntrySize) _ _ _ hBase32 hMul32 hAddr32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 (base + i * pairEntrySize) a _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 2 _ h2]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f a u _ _ _ haLt hu]; dsimp only
        exact execIfElseRet1 mod f (natEq a u) [] ls mem
      have hPredEq : pred i = natEq a u := by
        change (match listGetOpt xs i with | some (x, _) => natEq x u | none => false) = natEq a u
        rw [hG]
      refine ⟨fun hT => ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩,
              fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
      exact ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, hIdx, hLim, lsNext, hSetN,
        ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
         (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2,
         (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execIsTaintedDepOk (mod : WModule) (fuel sPtr u : Nat) (s : GovRuntimeState) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hu : u < u64Mod)
    (hFuel : maxCleared + 2 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 u], mem := mem }
        fnIsTaintedDep.body)
      (cond (isTaintedDep s.worldFront u) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    rcases hReady with ⟨hTy, _, hPF, _⟩
    have hEnd := hS.1
    have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right sPtr _) hEnd)
    have hTLen := hS.2.2.2.1
    have hCLen := hS.2.2.2.2.1
    have hTL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTAddrEnd : sPtr + offTaint + s.worldFront.taintSet.length * pairEntrySize ≤ govMemPageBytes :=
      Nat.le_trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hTLen) offTaint)
            (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
    have hCAddrEnd : sPtr + offCleared + s.worldFront.clearedTaints.length * pairEntrySize ≤ govMemPageBytes :=
      Nat.le_trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hCLen) offCleared)
            (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
    have hOT32 : offTaint < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
    have hOC32 : offCleared < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
    have hTA32 : sPtr + offTaint < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hTAddrEnd)
    have hCA32 : sPtr + offCleared < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hCAddrEnd)
    have hTLen32 : s.worldFront.taintSet.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hTLen (natBleTrueIff _ _ |>.mp rfl))
    have hCLen32 : s.worldFront.clearedTaints.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hCLen (natBleTrueIff _ _ |>.mp rfl))
    have hF1 : s.worldFront.taintSet.length + 1 ≤ f := Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hTLen (natBleTrueIff 16 32 |>.mp rfl)) 1) (Nat.le_of_succ_le_succ hFuel)
    have hF2 : s.worldFront.clearedTaints.length + 1 ≤ f := Nat.le_trans (Nat.add_le_add_right hCLen 1) (Nat.le_of_succ_le_succ hFuel)
    have hCall1 := execPairHasFirstOk mod f (sPtr + offTaint) u s.worldFront.taintSet mem hTAddrEnd hu hTA hF1
    have hCall2 := execPairHasFirstOk mod f (sPtr + offCleared) u s.worldFront.clearedTaints mem hCAddrEnd hu hCA hF2
    unfold isTaintedDep
    change execResIsI32
      (execInstrs mod (f + 1) { stack := [], locals := [.i32 sPtr, .i64 u], mem := mem }
        ([.localGet 0] ++ ([.i32Const offTaint] ++ ([.i32Add] ++ ([.localGet 0] ++
        ([.i64Load offTaintLen] ++ ([.i32WrapI64] ++ ([.localGet 1] ++ ([.call fnIdxPairHasFirst] ++
        ([.ifElse .empty [.i32Const 1, .ret] []] ++
        ([.localGet 0] ++ ([.i32Const offCleared] ++ ([.i32Add] ++ ([.localGet 0] ++
        ([.i64Load offClearedLen] ++ ([.i32WrapI64] ++ ([.localGet 1] ++ [.call fnIdxPairHasFirst]))))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI32Const mod (f + 1) offTaint _ hOT32]; dsimp only
    rw [execInstrsAppend, execI32Add mod (f + 1) sPtr offTaint _ _ _ hSP32 hOT32 hTA32]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offTaintLen sPtr _ _ _ _ hSP32 hTL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod (f + 1) _ _ _ _ hTLen32]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execCallI32_2i_l hPF (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCall1]; dsimp only
    rw [execInstrsAppend, execIfElseRet1 mod (f + 1) (pairHasFirst u s.worldFront.taintSet) [] _ mem]
    cases hP1 : pairHasFirst u s.worldFront.taintSet with
    | true => exact ⟨[.i32 sPtr, .i64 u], Or.inr rfl⟩
    | false =>
      dsimp only [cond, Bool.false_or]
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f + 1) offCleared _ hOC32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f + 1) sPtr offCleared _ _ _ hSP32 hOC32 hCA32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f + 1) offClearedLen sPtr _ _ _ _ hSP32 hCL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod (f + 1) _ _ _ _ hCLen32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
      rw [execCallI32_2i_l hPF (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCall2]
      exact ⟨[.i32 sPtr, .i64 u], Or.inl rfl⟩

theorem execAllUntaintedDepsOk (mod : WModule) (fuel sPtr arrPtr : Nat)
    (s : GovRuntimeState) (xs : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hEnd : arrPtr + xs.length * 8 ≤ govMemPageBytes)
    (hXs : memHasNatList mem arrPtr xs)
    (hFuel : xs.length + maxCleared + 4 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 arrPtr, .i32 xs.length] ++ fnAllUntaintedDeps.locals.map wValDefault, mem := mem }
        fnAllUntaintedDeps.body)
      (cond (allUntaintedDeps s.worldFront xs) 1 0) mem := by
  have hArr32 : arrPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hLen32 : xs.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one xs.length).symm)
      (Nat.mul_le_mul_left xs.length (natBleTrueIff 1 8 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ arrPtr) hEnd))
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  rw [allUntaintedDepsEqAllBool]
  let pred : Nat → Bool := fun i =>
    match listGetOpt xs i with
    | some u => !(isTaintedDep s.worldFront u)
    | none => true
  have hSpec : (allBool (fun u => !(isTaintedDep s.worldFront u)) xs = false ∧ ∃ k, k < xs.length ∧ pred k = false) ∨
      (allBool (fun u => !(isTaintedDep s.worldFront u)) xs = true ∧ ∀ j, j < xs.length → pred j = true) := by
    cases allBoolSpec (fun u => !(isTaintedDep s.worldFront u)) xs with
    | inl hF =>
      obtain ⟨hEq, k, u, hG, hM⟩ := hF
      exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt xs k with | some x => !(isTaintedDep s.worldFront x) | none => true) = false; rw [hG]; exact hM⟩
    | inr hT =>
      refine Or.inr ⟨hT.1, fun j hj => ?_⟩
      obtain ⟨u, hG⟩ := listGetOptSomeOfLt xs j hj
      change (match listGetOpt xs j with | some x => !(isTaintedDep s.worldFront x) | none => true) = true
      rw [hG]; exact hT.2 j u hG
  exact execAllLoopK mod fuel 3 2 xs.length (maxCleared + 3) _
    [.i32 sPtr, .i32 arrPtr, .i32 xs.length, .i32 0]
    [.i32 sPtr, .i32 arrPtr, .i32 xs.length, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i32 arrPtr) ∧ ls.length = 4)
    pred _ hLen32 (by
      have : xs.length + 1 + (maxCleared + 3) = xs.length + maxCleared + 4 := by
        rw [Nat.add_assoc xs.length 1 (maxCleared + 3), Nat.add_comm 1 (maxCleared + 3),
            Nat.add_assoc maxCleared 3 1, ← Nat.add_assoc]
      rw [this]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, hLen4⟩
      obtain ⟨u, hG⟩ := listGetOptSomeOfLt xs i hi
      have hLoad := memHasNatListGet hXs hG
      have huLt : u < u64Mod := loadU64LELt hLoad
      have hAddrEnd : arrPtr + i * 8 + 8 ≤ govMemPageBytes := by
        have hStep8 : i * 8 + 8 = (i + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
        rw [Nat.add_assoc, hStep8]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hi) arrPtr) hEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ arrPtr) hAddrEnd))
      have hAddr32 : arrPtr + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ f' =>
        have hCallT := execIsTaintedDepOk mod f' sPtr u s mem hReady hS huLt (Nat.le_of_succ_le_succ hf)
        have hBody : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
              [ .localGet 0, .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] [] ] =
            cond (isTaintedDep s.worldFront u)
              (.ret { stack := [.i32 0], locals := ls, mem := mem })
              (.normal { stack := [], locals := ls, mem := mem }) := by
          rw [show ([ .localGet 0, .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
              [.localGet 0] ++ ([.localGet 1] ++ ([.localGet 3] ++ ([.i32Const 8] ++
              ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++ ([.call fnIdxIsTaintedDep] ++
              [.ifElse .empty [.i32Const 0, .ret] []]))))))) from rfl]
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 0 _ h0]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ h1]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ hIdx]; dsimp only
          rw [execInstrsAppend, execI32Const mod (f' + 1) 8 _ h8_32]; dsimp only
          rw [execInstrsAppend, execI32Mul mod (f' + 1) i 8 _ _ _ hi32 h8_32 hMul32]; dsimp only
          rw [execInstrsAppend, execI32Add mod (f' + 1) arrPtr (i * 8) _ _ _ hArr32 hMul32 hAddr32]; dsimp only
          rw [execInstrsAppend, execI64Load mod (f' + 1) 0 (arrPtr + i * 8) u _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
          rw [execInstrsAppend, execCallI32_i_l hReady.2.2.2.1 (by rw [hReady.1]; rfl) rfl rfl f' _ _ _ _ _ _ _ hCallT]; dsimp only
          exact execIfElseRet0 mod (f' + 1) (isTaintedDep s.worldFront u) [] ls mem
        have hPredEq : pred i = !(isTaintedDep s.worldFront u) := by
          change (match listGetOpt xs i with | some x => !(isTaintedDep s.worldFront x) | none => true) = _
          rw [hG]
        refine ⟨fun hF => ⟨ls, by
            rw [hPredEq] at hF
            have hT : isTaintedDep s.worldFront u = true := by
              cases hX : isTaintedDep s.worldFront u with | true => rfl | false => rw [hX] at hF; cases hF
            rw [hBody, hT]; rfl⟩,
          fun hT => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
        have hF : isTaintedDep s.worldFront u = false := by
          rw [hPredEq] at hT
          cases hX : isTaintedDep s.worldFront u with | false => rfl | true => rw [hX] at hT; cases hT
        exact ⟨ls, by rw [hBody, hF]; rfl, hIdx, hLim, lsNext, hSetN,
          ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
           (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1,
           (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
          (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execHasDepIdOk (mod : WModule) (fuel sPtr u : Nat) (s : GovRuntimeState) (mem : WMem)
    (hS : memHasGovState mem sPtr s)
    (hu : u < u64Mod)
    (hFuel : s.depRegistry.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 u] ++ fnHasDepId.locals.map wValDefault, mem := mem }
        fnHasDepId.body)
      (cond (hasDepId u s.depRegistry) 1 0) mem := by
  have hEnd := hS.1
  have hDLen := hS.2.2.2.2.2.2.2.2.2.1
  have hDL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOD32 : offDepReg < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hDE32 : depEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hBaseEnd : sPtr + offDepReg + s.depRegistry.length * depEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize hDLen) offDepReg)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offDepReg < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.depRegistry.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDLen (natBleTrueIff _ _ |>.mp rfl))
  have hLen64 : s.depRegistry.length < u64Mod := Nat.lt_of_le_of_lt hDLen (ltU64 16 rfl)
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i64 u, .i32 0, .i32 0], mem := mem }
      [.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 2] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 u, .i32 s.depRegistry.length, .i32 0], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 2] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offDepRegLen] ++ ([.i32WrapI64] ++ [.localSet 2])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offDepRegLen sPtr _ _ _ _ hSP32 hDL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.depRegistry.length _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 2 (.i32 s.depRegistry.length) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 u, .i32 0, .i32 0], mem := mem }
      ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 2] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.depRegistry i with
    | some d => natEq d.depId u
    | none => false
  have hSpec : (hasDepId u s.depRegistry = true ∧ ∃ k, k < s.depRegistry.length ∧ pred k = true) ∨
      (hasDepId u s.depRegistry = false ∧ ∀ j, j < s.depRegistry.length → pred j = false) := by
    cases hasDepIdSpec u s.depRegistry with
    | inl hT => obtain ⟨hEq, k, d, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.depRegistry k with | some d => natEq d.depId u | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨d, hG⟩ := listGetOptSomeOfLt s.depRegistry j hj
      change (match listGetOpt s.depRegistry j with | some d => natEq d.depId u | none => false) = false
      rw [hG]; exact hF.2 j d hG
  exact execAnyLoopK mod fuel 3 2 s.depRegistry.length 0 _
    [.i32 sPtr, .i64 u, .i32 s.depRegistry.length, .i32 0]
    [.i32 sPtr, .i64 u, .i32 s.depRegistry.length, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 u) ∧ ls.length = 4)
    pred (hasDepId u s.depRegistry) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, hLen4⟩
      obtain ⟨d, hG⟩ := listGetOptSomeOfLt s.depRegistry i hi
      have hLoad := (memHasDepListGet hDA hG).2.1
      have hdLt : d.depId < u64Mod := loadU64LELt hLoad
      have hStepE : i * depEntrySize + 88 = (i + 1) * depEntrySize := by
        rw [addMulSplit, Nat.one_mul]; rfl
      have hAddrEnd : sPtr + offDepReg + i * depEntrySize + 8 ≤ govMemPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 88 |>.mp rfl) _)
          (by rw [Nat.add_assoc, hStepE]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize hi) _) hBaseEnd)
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * depEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ (sPtr + offDepReg)) hAddrEnd))
      have hAddr32 : sPtr + offDepReg + i * depEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offDepReg, .i32Add,
              .localGet 3, .i32Const depEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 1, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq d.depId u)
            (.ret { stack := [.i32 1], locals := ls, mem := mem })
            (.normal { stack := [], locals := ls, mem := mem }) := by
        rw [show ([ .localGet 0, .i32Const offDepReg, .i32Add,
              .localGet 3, .i32Const depEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 1, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offDepReg] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const depEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
            ([.localGet 1] ++ ([.i64Eq] ++ [.ifElse .empty [.i32Const 1, .ret] []]))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offDepReg _ hOD32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offDepReg _ _ _ hSP32 hOD32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f depEntrySize _ hDE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i depEntrySize _ _ _ hi32 hDE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offDepReg) (i * depEntrySize) _ _ _ hBase32 hMul32 hAddr32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 (sPtr + offDepReg + i * depEntrySize) d.depId _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f d.depId u _ _ _ hdLt hu]; dsimp only
        exact execIfElseRet1 mod f (natEq d.depId u) [] ls mem
      have hPredEq : pred i = natEq d.depId u := by
        change (match listGetOpt s.depRegistry i with | some x => natEq x.depId u | none => false) = _
        rw [hG]
      refine ⟨fun hT => ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩, fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
      exact ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, hIdx, hLim, lsNext, hSetN,
        ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
         (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1,
         (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execDepValidOk (mod : WModule) (sPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s) :
    ∀ (cap startIdx u fuel : Nat),
      startIdx ≤ s.depRegistry.length →
      s.depRegistry.length - startIdx ≤ cap →
      u < u64Mod →
      depFuelBound cap ≤ fuel →
      execResIsI32
        (execInstrs mod fuel
          { stack := [], locals := [.i32 sPtr, .i32 startIdx, .i64 u] ++ fnDepValid.locals.map wValDefault, mem := mem }
          fnDepValid.body)
        (cond (depValid s.worldFront (s.depRegistry.drop startIdx) u) 1 0) mem := by
  have hEnd := hS.1
  have hDLen := hS.2.2.2.2.2.2.2.2.2.1
  have hDL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOD32 : offDepReg < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hDE32 : depEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hBaseEnd : sPtr + offDepReg + s.depRegistry.length * depEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize hDLen) offDepReg)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offDepReg < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.depRegistry.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDLen (natBleTrueIff _ _ |>.mp rfl))
  have hLen64 : s.depRegistry.length < u64Mod := Nat.lt_of_le_of_lt hDLen (ltU64 16 rfl)
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  have h24_32 : 24 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 24 65536 |>.mp rfl)
  have h1_32 : 1 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 1 65536 |>.mp rfl)
  have hEmptyDone : ∀ (u fuel0 : Nat), 1 ≤ fuel0 →
      execResIsI32
        (execInstrs mod fuel0
          { stack := [], locals := [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], mem := mem }
          fnDepValid.body)
        0 mem := by
    intro u fuel0 hF0
    change execResIsI32
      (execInstrs mod fuel0
        { stack := [], locals := [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], mem := mem }
        ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] ++
         (wasmForLoopFrom 4 3 _ ++ [.i32Const 0]))) 0 mem
    rw [execInstrsAppend]
    have hInit : execInstrs mod fuel0
        { stack := [], locals := [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], mem := mem }
        [.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] =
        .normal { stack := [], locals := [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 s.depRegistry.length, .i32 s.depRegistry.length, .i32 0, .i32 0, .i32 0], mem := mem } := by
      rw [show ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] : List WInstr) =
          [.localGet 0] ++ ([.i64Load offDepRegLen] ++ ([.i32WrapI64] ++ ([.localSet 3] ++ ([.localGet 1] ++ [.localSet 4])))) from rfl]
      rw [execInstrsAppend, execLocalGet mod fuel0 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod fuel0 offDepRegLen sPtr _ _ _ _ hSP32 hDL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod fuel0 s.depRegistry.length _ _ _ hLen32]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel0 3 _ [] _ _ mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel0 1 _ rfl]; dsimp only
      exact execLocalSet mod fuel0 4 _ [] _ _ mem rfl
    rw [hInit]; dsimp only
    rw [execInstrsAppend]
    have hDone := execWasmForLoopFromDone mod 4 3 s.depRegistry.length s.depRegistry.length fuel0
      wasmDepValidStep
      (fun i ls m => i = s.depRegistry.length ∧ ls = [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 s.depRegistry.length, .i32 s.depRegistry.length, .i32 0, .i32 0, .i32 0] ∧ m = mem)
      (fun r => r = .normal { stack := [], locals := [.i32 sPtr, .i32 s.depRegistry.length, .i64 u, .i32 s.depRegistry.length, .i32 s.depRegistry.length, .i32 0, .i32 0, .i32 0], mem := mem })
      0 hLen32 (by rw [Nat.sub_self, Nat.zero_add, Nat.add_zero]; exact hF0) _ mem rfl rfl (Nat.le_refl _) ⟨rfl, rfl, rfl⟩
      (fun _ _ ⟨_, hLs, hM⟩ => by rw [hLs, hM])
      (fun _ _ _ _ hi _ hInv _ _ => False.elim (Nat.not_lt_of_ge (Nat.le_refl _) (hInv.1 ▸ hi)))
    rw [hDone]; dsimp only
    rw [execI32Const mod fuel0 0 _ u32ModPos]
    exact ⟨_, Or.inl rfl⟩
  intro cap
  induction cap with
  | zero =>
    intro startIdx u fuel hLe hRem hu hFuel
    have hEq : startIdx = s.depRegistry.length := Nat.le_antisymm hLe (by
      cases Nat.lt_or_ge startIdx s.depRegistry.length with
      | inr hG => exact hG
      | inl hL =>
        have hP : 0 < s.depRegistry.length - startIdx := subPosOfLt hL
        exact absurd (Nat.lt_of_lt_of_le hP hRem) (Nat.not_lt_zero _))
    subst hEq
    rw [listDropEqNil s.depRegistry s.depRegistry.length (Nat.le_refl _)]
    exact hEmptyDone u fuel (Nat.le_trans (natBleTrueIff 1 40 |>.mp rfl)
      (Nat.le_trans (Nat.le_add_right 40 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))
  | succ rem' ih =>
    intro startIdx u fuel hLe hRem hu hFuel
    have hLt : startIdx < s.depRegistry.length ∨ startIdx = s.depRegistry.length :=
      Nat.lt_or_eq_of_le hLe
    cases hLt with
    | inr hEq =>
      subst hEq
      rw [listDropEqNil s.depRegistry s.depRegistry.length (Nat.le_refl _)]
      exact hEmptyDone u fuel (Nat.le_trans (natBleTrueIff 1 40 |>.mp rfl)
        (Nat.le_trans (Nat.le_add_right 40 _) (Nat.le_trans (Nat.le_add_right _ _) hFuel)))
    | inl hLt =>
    have hRemNext : s.depRegistry.length - (startIdx + 1) ≤ rem' := by
      have hSub : s.depRegistry.length - (startIdx + 1) = (s.depRegistry.length - startIdx) - 1 := by
        rw [subSub]
      rw [hSub]
      have hPos : 1 ≤ s.depRegistry.length - startIdx := subPosOfLt hLt
      exact Nat.le_of_succ_le_succ ((subAddCancel hPos).symm ▸ hRem)
    change execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 startIdx, .i64 u, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], mem := mem }
        ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] ++
         (wasmForLoopFrom 4 3 _ ++ [.i32Const 0]))) _ _
    rw [execInstrsAppend]
    have hInit : execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 startIdx, .i64 u, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], mem := mem }
        [.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] =
        .normal { stack := [], locals := [.i32 sPtr, .i32 startIdx, .i64 u, .i32 s.depRegistry.length, .i32 startIdx, .i32 0, .i32 0, .i32 0], mem := mem } := by
      rw [show ([.localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3, .localGet 1, .localSet 4] : List WInstr) =
          [.localGet 0] ++ ([.i64Load offDepRegLen] ++ ([.i32WrapI64] ++ ([.localSet 3] ++ ([.localGet 1] ++ [.localSet 4])))) from rfl]
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod fuel offDepRegLen sPtr _ _ _ _ hSP32 hDL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod fuel s.depRegistry.length _ _ _ hLen32]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel 3 _ [] _ _ mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
      exact execLocalSet mod fuel 4 _ [] _ _ mem rfl
    rw [hInit]; dsimp only
    let pred : Nat → Bool := fun i =>
      match listGetOpt s.depRegistry i with
      | some d => natEq d.depId u
      | none => false
    have hDrop := listDropCons s.depRegistry startIdx
    -- Use `execWasmForLoopFromDone` with invariant remembering no earlier match in `[startIdx, i)`
    rw [execInstrsAppend]
    let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
      m = mem ∧ startIdx ≤ i ∧ i ≤ s.depRegistry.length ∧
      listGetOpt ls 0 = some (.i32 sPtr) ∧
      listGetOpt ls 2 = some (.i64 u) ∧
      listGetOpt ls 3 = some (.i32 s.depRegistry.length) ∧
      ls.length = 8 ∧
      (∀ j, startIdx ≤ j → j < i → pred j = false)
    let Done : WStepResult → Prop := fun r =>
      execResIsI32
        (match r with
         | .normal st' => execInstrs mod fuel st' [.i32Const 0]
         | .branch d st' => .branch d st'
         | .ret st' => .ret st'
         | .trap => .trap
         | .outOfFuel => .outOfFuel)
        (cond (depValid s.worldFront (s.depRegistry.drop startIdx) u) 1 0) mem
    have hDropNoMatch : ∀ i, startIdx ≤ i → i ≤ s.depRegistry.length →
        (∀ j, startIdx ≤ j → j < i → pred j = false) →
        depValid s.worldFront (s.depRegistry.drop startIdx) u =
        depValid s.worldFront (s.depRegistry.drop i) u := by
      intro i hSi hIl hNo
      have go : ∀ k, startIdx + k = i →
          depValid s.worldFront (s.depRegistry.drop startIdx) u =
          depValid s.worldFront (s.depRegistry.drop i) u := by
        intro k
        induction k generalizing i with
        | zero => intro hE; rw [Nat.add_zero] at hE; subst hE; rfl
        | succ k' ihk =>
          intro hE
          have hPrevLe : startIdx ≤ startIdx + k' := Nat.le_add_right startIdx k'
          have hPrevLt : startIdx + k' < i := by
            rw [← hE]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0)
          have hPrevLtL : startIdx + k' < s.depRegistry.length := Nat.lt_of_lt_of_le hPrevLt hIl
          have hStep1 := ihk (startIdx + k') hPrevLe (Nat.le_of_lt hPrevLtL)
            (fun j hj1 hj2 => hNo j hj1 (Nat.lt_trans hj2 hPrevLt)) rfl
          obtain ⟨d, hGd⟩ := listGetOptSomeOfLt s.depRegistry (startIdx + k') hPrevLtL
          have hDr := listDropCons s.depRegistry (startIdx + k') d hGd
          have hP : natEq d.depId u = false := by
            have := hNo (startIdx + k') hPrevLe hPrevLt
            change (match listGetOpt s.depRegistry (startIdx + k') with | some x => natEq x.depId u | none => false) = false at this
            rw [hGd] at this; exact this
          have hBeq : Nat.beq d.depId u = false := by rw [natBeqEqNatEq]; exact hP
          have hEqI : startIdx + k' + 1 = i := hE
          calc depValid s.worldFront (s.depRegistry.drop startIdx) u
              = depValid s.worldFront (s.depRegistry.drop (startIdx + k')) u := hStep1
            _ = depValid s.worldFront (d :: s.depRegistry.drop (startIdx + k' + 1)) u := by rw [hDr]
            _ = depValid s.worldFront (s.depRegistry.drop (startIdx + k' + 1)) u := by
                change (if Nat.beq d.depId u = true then _ else depValid s.worldFront (s.depRegistry.drop (startIdx + k' + 1)) u) = _
                rw [hBeq]; exact if_neg Bool.noConfusion
            _ = depValid s.worldFront (s.depRegistry.drop i) u := by rw [hEqI]
      exact go (i - startIdx) (addSubOfLe hSi)
    have hLoopRes := execWasmForLoopFromDone mod 4 3 s.depRegistry.length startIdx fuel wasmDepValidStep
      Inv Done (depFuelBound rem' + 14) hLen32
      (by
        have hBound : depFuelBound rem' + rem' + 16 ≤ depFuelBound (rem' + 1) := by
          unfold depFuelBound
          have hSq : (rem' + 1) * (rem' + 1) = rem' * rem' + 2 * rem' + 1 := by
            calc (rem' + 1) * (rem' + 1)
                = rem' * (rem' + 1) + 1 * (rem' + 1) := addMulSplit rem' 1 (rem' + 1)
              _ = (rem' * rem' + rem' * 1) + (rem' + 1) := by rw [Nat.mul_add, Nat.one_mul]
              _ = (rem' * rem' + rem') + (rem' + 1) := by rw [Nat.mul_one]
              _ = rem' * rem' + (rem' + rem') + 1 := by rw [Nat.add_assoc (rem' * rem') rem' (rem' + 1), ← Nat.add_assoc rem' rem' 1, ← Nat.add_assoc (rem' * rem') (rem' + rem') 1]
              _ = rem' * rem' + 2 * rem' + 1 := by rw [Nat.two_mul]
          rw [hSq, addMulSplit rem' 1 40, Nat.one_mul]
          calc 40 + rem' * 40 + rem' * rem' + rem' + 16
              = (40 + rem' * 40 + rem' * rem') + (rem' + 16) := by rw [Nat.add_assoc]
            _ ≤ (40 + rem' * 40 + rem' * rem') + (2 * rem' + 41) :=
                Nat.add_le_add_left (Nat.add_le_add (by rw [Nat.two_mul]; exact Nat.le_add_right rem' rem') (natBleTrueIff 16 41 |>.mp rfl)) _
            _ = 40 + (rem' * 40 + 40) + (rem' * rem' + 2 * rem' + 1) := by
                calc (40 + rem' * 40 + rem' * rem') + (2 * rem' + 41)
                    = (40 + rem' * 40 + rem' * rem') + (40 + (2 * rem' + 1)) := by
                        rw [show (41 : Nat) = 40 + 1 from rfl, Nat.add_comm (2 * rem') (40 + 1),
                            Nat.add_assoc 40 1 (2 * rem'), Nat.add_comm 1 (2 * rem')]
                  _ = ((40 + rem' * 40) + 40) + (rem' * rem' + (2 * rem' + 1)) := by rw [Nat.add_add_add_comm]
                  _ = 40 + (rem' * 40 + 40) + (rem' * rem' + 2 * rem' + 1) := by
                        rw [Nat.add_assoc 40 (rem' * 40) 40, ← Nat.add_assoc (rem' * rem') (2 * rem') 1]
        have hEq2 : (s.depRegistry.length - startIdx) + 1 + (depFuelBound rem' + 14) ≤
            depFuelBound rem' + rem' + 16 := by
          have hStepLe := Nat.add_le_add_right (Nat.add_le_add_right hRem 1) (depFuelBound rem' + 14)
          calc (s.depRegistry.length - startIdx) + 1 + (depFuelBound rem' + 14)
              ≤ (rem' + 1) + 1 + (depFuelBound rem' + 14) := hStepLe
            _ = depFuelBound rem' + (rem' + 16) := by
                  rw [Nat.add_comm (rem' + 1 + 1) (depFuelBound rem' + 14),
                      Nat.add_assoc (depFuelBound rem') 14 _,
                      Nat.add_comm 14 _, Nat.add_assoc rem' 1 1, Nat.add_assoc rem' 2 14]
            _ = depFuelBound rem' + rem' + 16 := (Nat.add_assoc _ _ _).symm
        exact Nat.le_trans hEq2 (Nat.le_trans hBound hFuel))
      [.i32 sPtr, .i32 startIdx, .i64 u, .i32 s.depRegistry.length, .i32 startIdx, .i32 0, .i32 0, .i32 0] mem rfl rfl hLe
      ⟨rfl, Nat.le_refl _, hLe, rfl, rfl, rfl, rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩
      (fun ls m hInv => by
        rcases hInv with ⟨rfl, hSi, _, _, _, _, _, hNo⟩
        dsimp only [Done]
        rw [hDropNoMatch s.depRegistry.length hSi (Nat.le_refl _) hNo,
            listDropEqNil s.depRegistry s.depRegistry.length (Nat.le_refl _)]
        rw [execI32Const mod fuel 0 _ u32ModPos]
        exact ⟨ls, Or.inl rfl⟩)
      (fun f i ls m hi hf hInv hIdx hLim => by
        rcases hInv with ⟨hMEq, hSi, hIl, h0, h2, h3, hLen8, hNo⟩
        rw [hMEq]
        obtain ⟨d, hGd⟩ := listGetOptSomeOfLt s.depRegistry i hi
        have hDE := memHasDepListGet hDA hGd
        have hUpLe8 : d.upstreamDeps.length ≤ maxInnerDeps := hDE.1
        have hLoadId := hDE.2.1
        have hLoadAtt := hDE.2.2.1
        have hLoadUpL := hDE.2.2.2.1
        have hUpList := hDE.2.2.2.2
        have hdIdLt : d.depId < u64Mod := loadU64LELt hLoadId
        have hAttLt : boolToU64 d.attested < u64Mod := boolToU64LtU64 d.attested
        have hUpL32 : d.upstreamDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hUpLe8 (natBleTrueIff _ _ |>.mp rfl))
        have hStepE : i * depEntrySize + depEntrySize = (i + 1) * depEntrySize := by
          rw [addMulSplit, Nat.one_mul]
        have hEntryEnd : sPtr + offDepReg + i * depEntrySize + depEntrySize ≤ govMemPageBytes := by
          rw [Nat.add_assoc, hStepE]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize hi) _) hBaseEnd
        have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
        have hi1_32 : i + 1 < u32Mod := Nat.lt_of_le_of_lt hi hLen32
        have hMul32 : i * depEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ depEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offDepReg)) hEntryEnd))
        let ep := sPtr + offDepReg + i * depEntrySize
        have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ depEntrySize) hEntryEnd)
        have hEpUp32 : ep + 24 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 88 |>.mp rfl) ep) hEntryEnd)
        obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls 5 (.i32 ep) (hLen8 ▸ (@natBltTrueIff 5 8).mp rfl)
        have h0_5 : listGetOpt ls5 0 = some (.i32 sPtr) := (listGetOptSetNe ls ls5 5 0 _ hSet5 (neOfBlt rfl)).trans h0
        have h2_5 : listGetOpt ls5 2 = some (.i64 u) := (listGetOptSetNe ls ls5 5 2 _ hSet5 (neOfBlt rfl)).trans h2
        have h3_5 : listGetOpt ls5 3 = some (.i32 s.depRegistry.length) := (listGetOptSetNe ls ls5 5 3 _ hSet5 (neOfBlt rfl)).trans h3
        have h4_5 : listGetOpt ls5 4 = some (.i32 i) := (listGetOptSetNe ls ls5 5 4 _ hSet5 (neOfBlt rfl)).trans hIdx
        have h5_5 : listGetOpt ls5 5 = some (.i32 ep) := listGetOptSetSelf ls ls5 5 _ hSet5
        have hLen5 : ls5.length = 8 := (listSetLength ls ls5 5 _ hSet5).trans hLen8
        have hHead : execInstrs mod f { stack := [], locals := ls, mem := mem }
              [ .localGet 0, .i32Const offDepReg, .i32Add,
                .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
                .i64Load 0, .localGet 2, .i64Eq ] =
            .normal { stack := [.i32 (cond (natEq d.depId u) 1 0)], locals := ls5, mem := mem } := by
          rw [show ([ .localGet 0, .i32Const offDepReg, .i32Add,
                .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
                .i64Load 0, .localGet 2, .i64Eq ] : List WInstr) =
              [.localGet 0] ++ ([.i32Const offDepReg] ++ ([.i32Add] ++ ([.localGet 4] ++
              ([.i32Const depEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
              ([.i64Load 0] ++ ([.localGet 2] ++ [.i64Eq]))))))))) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
          rw [execInstrsAppend, execI32Const mod f offDepReg _ hOD32]; dsimp only
          rw [execInstrsAppend, execI32Add mod f sPtr offDepReg _ _ _ hSP32 hOD32 hBase32]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 4 _ hIdx]; dsimp only
          rw [execInstrsAppend, execI32Const mod f depEntrySize _ hDE32]; dsimp only
          rw [execInstrsAppend, execI32Mul mod f i depEntrySize _ _ _ hi32 hDE32 hMul32]; dsimp only
          rw [execInstrsAppend, execI32Add mod f (sPtr + offDepReg) (i * depEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
          rw [execInstrsAppend, execLocalTee mod f 5 (.i32 ep) [] ls ls5 mem hSet5]; dsimp only
          rw [execInstrsAppend, execI64Load mod f 0 ep d.depId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hLoadId)]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 2 _ h2_5]; dsimp only
          exact execI64Eq mod f d.depId u [] ls5 mem hdIdLt hu
        cases hMatch : natEq d.depId u with
        | false =>
          obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls5 4 (.i32 (i + 1)) (hLen5 ▸ (@natBltTrueIff 4 8).mp rfl)
          refine Or.inl ⟨ls5, mem,
            (by
              rw [show wasmDepValidStep =
                [ .localGet 0, .i32Const offDepReg, .i32Add,
                  .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
                  .i64Load 0, .localGet 2, .i64Eq ] ++
                [ .ifElse .empty _ [] ] from rfl]
              rw [execInstrsAppend, hHead]; dsimp only
              rw [hMatch]; dsimp only [cond]
              rw [execIfElseFalse mod f 0 [] ls5 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl),
            h4_5, h3_5, lsNext, hSetN,
            ⟨rfl, Nat.le_trans hSi (Nat.le_succ i), hi,
             (listGetOptSetNe ls5 lsNext 4 0 _ hSetN (neOfBlt rfl)).trans h0_5,
             (listGetOptSetNe ls5 lsNext 4 2 _ hSetN (neOfBlt rfl)).trans h2_5,
             (listGetOptSetNe ls5 lsNext 4 3 _ hSetN (neOfBlt rfl)).trans h3_5,
             (listSetLength ls5 lsNext 4 _ hSetN).trans hLen5,
             fun j hj1 hj2 => by
               cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with
               | inl hjLt => exact hNo j hj1 hjLt
               | inr hjEq => rw [hjEq]; change (match listGetOpt s.depRegistry i with | some x => natEq x.depId u | none => false) = false; rw [hGd]; exact hMatch⟩⟩
        | true =>
          have hDropEq : depValid s.worldFront (s.depRegistry.drop startIdx) u =
              (d.attested && !(isTaintedDep s.worldFront u) &&
               allBool (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps) := by
            rw [hDropNoMatch i hSi (Nat.le_of_lt hi) hNo, listDropCons s.depRegistry i d hGd]
            unfold depValid
            have hBeq : Nat.beq d.depId u = true := by rw [natBeqEqNatEq]; exact hMatch
            rw [hBeq]; rfl
          -- Evaluate the `then` branch (which ALWAYS returns `.ret [.i32 res]`)
          have hThen : ∃ lsR,
              execInstrs mod f { stack := [], locals := ls5, mem := mem }
                ([ .localGet 5, .i64Load 8, .i64Eqz, .ifElse .empty [.i32Const 0, .ret] [],
                   .localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] [],
                   .localGet 5, .i64Load 16, .i32WrapI64, .localSet 6 ] ++
                 wasmForLoop 7 6
                   [ .localGet 0, .localGet 4, .i32Const 1, .i32Add,
                     .localGet 5, .i32Const 24, .i32Add,
                     .localGet 7, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                     .call fnIdxDepValid, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [] ] ++
                 [.i32Const 1, .ret]) =
              .ret { stack := [.i32 (cond (depValid s.worldFront (s.depRegistry.drop startIdx) u) 1 0)], locals := lsR, mem := mem } := by
            rw [hDropEq]
            rw [show ([ .localGet 5, .i64Load 8, .i64Eqz, .ifElse .empty [.i32Const 0, .ret] [],
                   .localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] [],
                   .localGet 5, .i64Load 16, .i32WrapI64, .localSet 6 ] ++
                 wasmForLoop 7 6 _ ++ [.i32Const 1, .ret]) =
                [.localGet 5, .i64Load 8, .i64Eqz, .ifElse .empty [.i32Const 0, .ret] []] ++
                ([.localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] []] ++
                 ([.localGet 5, .i64Load 16, .i32WrapI64, .localSet 6] ++
                  (wasmForLoop 7 6 _ ++ [.i32Const 1, .ret]))) from by
                    rw [zListAppendAssoc]; rfl]
            have hC1 : execInstrs mod f { stack := [], locals := ls5, mem := mem }
                [.localGet 5, .i64Load 8, .i64Eqz, .ifElse .empty [.i32Const 0, .ret] []] =
                cond (!d.attested)
                  (.ret { stack := [.i32 0], locals := ls5, mem := mem })
                  (.normal { stack := [], locals := ls5, mem := mem }) := by
              rw [show ([.localGet 5, .i64Load 8, .i64Eqz, .ifElse .empty [.i32Const 0, .ret] []] : List WInstr) =
                  [.localGet 5] ++ ([.i64Load 8] ++ ([.i64Eqz] ++ [.ifElse .empty [.i32Const 0, .ret] []])) from rfl]
              rw [execInstrsAppend, execLocalGet mod f 5 _ h5_5]; dsimp only
              rw [execInstrsAppend, execI64Load mod f 8 ep (boolToU64 d.attested) _ _ _ hEp32 hLoadAtt]; dsimp only
              rw [execInstrsAppend, execI64Eqz mod f (boolToU64 d.attested) [] ls5 mem hAttLt]; dsimp only
              rw [natEqZeroCond d.attested]
              exact execIfElseRet0 mod f (!d.attested) [] ls5 mem
            rw [execInstrsAppend, hC1]
            cases hAtt : d.attested with
            | false => exact ⟨ls5, rfl⟩
            | true =>
              rw [Bool.not_true]
              dsimp only [cond, Bool.true_and]
              cases f with
              | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
              | succ f' =>
                have hF34 : maxCleared + 2 ≤ f' := by
                  have h40 : 40 ≤ depFuelBound rem' := by
                    unfold depFuelBound
                    exact Nat.le_trans (Nat.le_add_right 40 _) (Nat.le_add_right _ _)
                  have h53 : 53 ≤ f' := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right h40 14) hf)
                  exact Nat.le_trans (natBleTrueIff 34 53 |>.mp rfl) h53
                have hC2 : execInstrs mod (f' + 1) { stack := [], locals := ls5, mem := mem }
                    [.localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] []] =
                    cond (isTaintedDep s.worldFront u)
                      (.ret { stack := [.i32 0], locals := ls5, mem := mem })
                      (.normal { stack := [], locals := ls5, mem := mem }) := by
                  rw [show ([.localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] []] : List WInstr) =
                      [.localGet 0] ++ ([.localGet 2] ++ ([.call fnIdxIsTaintedDep] ++ [.ifElse .empty [.i32Const 0, .ret] []])) from rfl]
                  rw [execInstrsAppend, execLocalGet mod (f' + 1) 0 _ h0_5]; dsimp only
                  rw [execInstrsAppend, execLocalGet mod (f' + 1) 2 _ h2_5]; dsimp only
                  rw [execInstrsAppend, execCallI32_i_l hReady.2.2.2.1 (by rw [hReady.1]; rfl) rfl rfl f' _ _ _ _ _ _ _ (execIsTaintedDepOk mod f' sPtr u s mem hReady hS hu hF34)]; dsimp only
                  exact execIfElseRet0 mod (f' + 1) (isTaintedDep s.worldFront u) [] ls5 mem
                cases hTaint : isTaintedDep s.worldFront u with
                | true =>
                  have hRet : execInstrs mod (f' + 1) { stack := [], locals := ls5, mem := mem }
                      [.localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] []] =
                      WStepResult.ret { stack := [.i32 0], locals := ls5, mem := mem } := by
                    rw [hC2, hTaint]; rfl
                  exact ⟨ls5, by rw [execInstrsAppend, hRet]; rfl⟩
                | false =>
                  have hNorm : execInstrs mod (f' + 1) { stack := [], locals := ls5, mem := mem }
                      [.localGet 0, .localGet 2, .call fnIdxIsTaintedDep, .ifElse .empty [.i32Const 0, .ret] []] =
                      WStepResult.normal { stack := [], locals := ls5, mem := mem } := by
                    rw [hC2, hTaint]; rfl
                  rw [execInstrsAppend, hNorm]
                  dsimp only [Bool.not_false, Bool.true_and]
                  obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i32 d.upstreamDeps.length) (hLen5 ▸ (@natBltTrueIff 6 8).mp rfl)
                  have hInit6 : execInstrs mod (f' + 1) { stack := [], locals := ls5, mem := mem }
                      [.localGet 5, .i64Load 16, .i32WrapI64, .localSet 6] =
                      .normal { stack := [], locals := ls6, mem := mem } := by
                    rw [show ([.localGet 5, .i64Load 16, .i32WrapI64, .localSet 6] : List WInstr) =
                        [.localGet 5] ++ ([.i64Load 16] ++ ([.i32WrapI64] ++ [.localSet 6])) from rfl]
                    rw [execInstrsAppend, execLocalGet mod (f' + 1) 5 _ h5_5]; dsimp only
                    rw [execInstrsAppend, execI64Load mod (f' + 1) 16 ep d.upstreamDeps.length _ _ _ hEp32 hLoadUpL]; dsimp only
                    rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) _ _ _ _ hUpL32]; dsimp only
                    exact execLocalSet mod (f' + 1) 6 _ [] ls5 ls6 mem hSet6
                  rw [execInstrsAppend, hInit6]; dsimp only
                  have h0_6 := (listGetOptSetNe ls5 ls6 6 0 _ hSet6 (neOfBlt rfl)).trans h0_5
                  have h4_6 := (listGetOptSetNe ls5 ls6 6 4 _ hSet6 (neOfBlt rfl)).trans h4_5
                  have h5_6 := (listGetOptSetNe ls5 ls6 6 5 _ hSet6 (neOfBlt rfl)).trans h5_5
                  have h6_6 := listGetOptSetSelf ls5 ls6 6 _ hSet6
                  have hLen6 := (listSetLength ls5 ls6 6 _ hSet6).trans hLen5
                  obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i32 0) (hLen6 ▸ (@natBltTrueIff 7 8).mp rfl)
                  have h0_7 := (listGetOptSetNe ls6 ls7 7 0 _ hSet7 (neOfBlt rfl)).trans h0_6
                  have h4_7 := (listGetOptSetNe ls6 ls7 7 4 _ hSet7 (neOfBlt rfl)).trans h4_6
                  have h5_7 := (listGetOptSetNe ls6 ls7 7 5 _ hSet7 (neOfBlt rfl)).trans h5_6
                  have h6_7 := (listGetOptSetNe ls6 ls7 7 6 _ hSet7 (neOfBlt rfl)).trans h6_6
                  have hLen7 := (listSetLength ls6 ls7 7 _ hSet7).trans hLen6
                  have hRemI1 : s.depRegistry.length - (i + 1) ≤ rem' := by
                    have h1 : s.depRegistry.length - (i + 1) ≤ s.depRegistry.length - (startIdx + 1) :=
                      subAntitone s.depRegistry.length (Nat.succ_le_succ hSi)
                    exact Nat.le_trans h1 hRemNext
                  have hMonoDep : ∀ a b, a ≤ b → depFuelBound a ≤ depFuelBound b := by
                    intro a b hab
                    unfold depFuelBound
                    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 40 hab) 40) (Nat.mul_le_mul hab hab)
                  have hInnerLoopFuel : d.upstreamDeps.length + 1 + (depFuelBound rem' + 1) ≤ f' + 1 := by
                    have : d.upstreamDeps.length + 1 + (depFuelBound rem' + 1) ≤ depFuelBound rem' + 10 := by
                      have h1 : d.upstreamDeps.length ≤ 8 := hUpLe8
                      calc d.upstreamDeps.length + 1 + (depFuelBound rem' + 1)
                          = depFuelBound rem' + (d.upstreamDeps.length + 2) := by
                            rw [Nat.add_comm _ (depFuelBound rem' + 1), Nat.add_assoc (depFuelBound rem') 1 _,
                                Nat.add_comm 1 _, Nat.add_assoc _ 1 1]
                        _ ≤ depFuelBound rem' + 10 := Nat.add_le_add_left (Nat.add_le_add_right h1 2) _
                    exact Nat.le_trans this (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 10 14 |>.mp rfl) _) hf)
                  let jPred : Nat → Bool := fun j =>
                    match listGetOpt d.upstreamDeps j with
                    | some upId => depValid s.worldFront (s.depRegistry.drop (i + 1)) upId
                    | none => true
                  have hJSpec :
                      (allBool (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps = false ∧
                        ∃ k, k < d.upstreamDeps.length ∧ jPred k = false) ∨
                      (allBool (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps = true ∧
                        ∀ j, j < d.upstreamDeps.length → jPred j = true) := by
                    cases allBoolSpec (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps with
                    | inl hF => obtain ⟨hEq, k, up, hG, hM⟩ := hF; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt d.upstreamDeps k with | some x => _ | none => true) = false; rw [hG]; exact hM⟩
                    | inr hT =>
                      refine Or.inr ⟨hT.1, fun j hj => ?_⟩
                      obtain ⟨up, hG⟩ := listGetOptSomeOfLt d.upstreamDeps j hj
                      change (match listGetOpt d.upstreamDeps j with | some x => _ | none => true) = true
                      rw [hG]; exact hT.2 j up hG
                  let jInv : Nat → List WVal → WMem → Prop := fun j ls m =>
                    m = mem ∧
                    listGetOpt ls 0 = some (.i32 sPtr) ∧
                    listGetOpt ls 4 = some (.i32 i) ∧
                    listGetOpt ls 5 = some (.i32 ep) ∧
                    ls.length = 8 ∧
                    (∀ k, k < j → jPred k = true) ∧
                    listGetOpt ls 6 = some (.i32 d.upstreamDeps.length)
                  let jDone : WStepResult → Prop := fun r =>
                    ∃ lsR : List WVal,
                      (match r with
                       | .normal st' => execInstrs mod (f' + 1) st' [.i32Const 1, .ret]
                       | .branch d st' => .branch d st'
                       | .ret st' => .ret st'
                       | .trap => .trap
                       | .outOfFuel => .outOfFuel) =
                      .ret { stack := [.i32 (cond (allBool (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps) 1 0)], locals := lsR, mem := mem }
                  rw [execInstrsAppend]
                  have hJRes := execWasmForLoopDone mod 7 6 d.upstreamDeps.length (f' + 1) _ jInv jDone
                    (depFuelBound rem' + 1) hUpL32 hInnerLoopFuel ls6 ls7 mem hSet7 h6_7
                    ⟨rfl, h0_7, h4_7, h5_7, hLen7, fun _ hk => absurd hk (Nat.not_lt_zero _), h6_7⟩
                    (fun lsJ mJ hInvJ => by
                      rcases hInvJ with ⟨hMJ, _, _, _, _, hAllJ, _⟩
                      rw [hMJ]
                      cases hJSpec with
                      | inl hF => obtain ⟨_, k, hkLt, hkF⟩ := hF; have := hAllJ k hkLt; rw [this] at hkF; cases hkF
                      | inr hT =>
                        dsimp only [jDone]; rw [hT.1]; dsimp only [cond]
                        rw [show ([.i32Const 1, .ret] : List WInstr) = [.i32Const 1] ++ [.ret] from rfl]
                        rw [execInstrsAppend, execI32Const1 mod (f' + 1)]; dsimp only
                        rw [execRet]; exact ⟨lsJ, rfl⟩)
                    (fun fj j lsJ mJ hj hfj hInvJ hIdxJ hLimJ => by
                      rcases hInvJ with ⟨hMJ, h0J, h4J, h5J, hLen8J, hAllJ, h6J⟩
                      rw [hMJ]
                      obtain ⟨upId, hGup⟩ := listGetOptSomeOfLt d.upstreamDeps j hj
                      have hLoadUp := memHasNatListGet hUpList hGup
                      have hUpLt : upId < u64Mod := loadU64LELt hLoadUp
                      have hUpAddrEnd : ep + 24 + j * 8 + 8 ≤ govMemPageBytes := by
                        have hStep8 : j * 8 + 8 = (j + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
                        have h1 : (j + 1) * 8 ≤ 64 := Nat.mul_le_mul_right 8 (Nat.le_trans hj hUpLe8)
                        rw [Nat.add_assoc, hStep8]
                        exact Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left h1 24) ep) hEntryEnd
                      have hj32 : j < u32Mod := Nat.lt_trans hj hUpL32
                      have hJM8_32 : j * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ (ep + 24)) hUpAddrEnd))
                      have hUpA32 : ep + 24 + j * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hUpAddrEnd)
                      cases fj with
                      | zero => exact absurd hfj (Nat.not_le_of_gt (Nat.zero_lt_succ _))
                      | succ fj' =>
                        have hRecFuel : depFuelBound rem' ≤ fj' :=
                          Nat.le_of_succ_le_succ hfj
                        have hRecCall := ih (i + 1) upId fj' hi hRemI1 hUpLt hRecFuel
                        have hJBody : execInstrs mod (fj' + 1) { stack := [], locals := lsJ, mem := mem }
                              [ .localGet 0, .localGet 4, .i32Const 1, .i32Add,
                                .localGet 5, .i32Const 24, .i32Add,
                                .localGet 7, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                                .call fnIdxDepValid, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [] ] =
                            cond (!(depValid s.worldFront (s.depRegistry.drop (i + 1)) upId))
                              (.ret { stack := [.i32 0], locals := lsJ, mem := mem })
                              (.normal { stack := [], locals := lsJ, mem := mem }) := by
                          rw [show ([ .localGet 0, .localGet 4, .i32Const 1, .i32Add,
                                .localGet 5, .i32Const 24, .i32Add,
                                .localGet 7, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                                .call fnIdxDepValid, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
                              [.localGet 0] ++ ([.localGet 4] ++ ([.i32Const 1] ++ ([.i32Add] ++
                              ([.localGet 5] ++ ([.i32Const 24] ++ ([.i32Add] ++ ([.localGet 7] ++
                              ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
                              ([.call fnIdxDepValid] ++ ([.i32Eqz] ++ [.ifElse .empty [.i32Const 0, .ret] []]))))))))))))) from rfl]
                          rw [execInstrsAppend, execLocalGet mod (fj' + 1) 0 _ h0J]; dsimp only
                          rw [execInstrsAppend, execLocalGet mod (fj' + 1) 4 _ h4J]; dsimp only
                          rw [execInstrsAppend, execI32Const mod (fj' + 1) 1 _ h1_32]; dsimp only
                          rw [execInstrsAppend, execI32Add mod (fj' + 1) i 1 _ _ _ hi32 h1_32 hi1_32]; dsimp only
                          rw [execInstrsAppend, execLocalGet mod (fj' + 1) 5 _ h5J]; dsimp only
                          rw [execInstrsAppend, execI32Const mod (fj' + 1) 24 _ h24_32]; dsimp only
                          rw [execInstrsAppend, execI32Add mod (fj' + 1) ep 24 _ _ _ hEp32 h24_32 hEpUp32]; dsimp only
                          rw [execInstrsAppend, execLocalGet mod (fj' + 1) 7 _ hIdxJ]; dsimp only
                          rw [execInstrsAppend, execI32Const mod (fj' + 1) 8 _ h8_32]; dsimp only
                          rw [execInstrsAppend, execI32Mul mod (fj' + 1) j 8 _ _ _ hj32 h8_32 hJM8_32]; dsimp only
                          rw [execInstrsAppend, execI32Add mod (fj' + 1) (ep + 24) (j * 8) _ _ _ hEpUp32 hJM8_32 hUpA32]; dsimp only
                          have hLU0 : loadU64LE mem (ep + 24 + j * 8 + 0) = some upId := hLoadUp
                          rw [execInstrsAppend, execI64Load mod (fj' + 1) 0 (ep + 24 + j * 8) upId _ _ _ hUpA32 hLU0]; dsimp only
                          rw [execInstrsAppend, execCallI32_2i_l hReady.2.2.2.2.2.2.1 (by rw [hReady.1]; rfl) rfl rfl fj' _ _ _ _ _ _ _ _ hRecCall]; dsimp only
                          rw [execInstrsAppend, execI32EqzBool mod (fj' + 1) (depValid s.worldFront (s.depRegistry.drop (i + 1)) upId)]; dsimp only
                          exact execIfElseRet0 mod (fj' + 1) (!(depValid s.worldFront (s.depRegistry.drop (i + 1)) upId)) [] lsJ mem
                        cases hDv : depValid s.worldFront (s.depRegistry.drop (i + 1)) upId with
                        | false =>
                          have hResF : allBool (depValid s.worldFront (s.depRegistry.drop (i + 1))) d.upstreamDeps = false := by
                            cases hJSpec with
                            | inl h => exact h.1
                            | inr h =>
                              have := h.2 j hj
                              change (match listGetOpt d.upstreamDeps j with | some x => _ | none => true) = true at this
                              rw [hGup] at this; dsimp only at this; rw [hDv] at this; cases this
                          exact Or.inr (Or.inr ⟨{ stack := [.i32 0], locals := lsJ, mem := mem },
                            by rw [hJBody, hDv]; rfl, lsJ, by dsimp only [jDone]; rw [hResF]; rfl⟩)
                        | true =>
                          obtain ⟨lsJN, hSetJN, _⟩ := listSetSomeOfLt lsJ 7 (.i32 (j + 1)) (hLen8J ▸ (@natBltTrueIff 7 8).mp rfl)
                          exact Or.inl ⟨lsJ, mem, by rw [hJBody, hDv]; rfl, hIdxJ, hLimJ, lsJN, hSetJN,
                            ⟨rfl,
                             (listGetOptSetNe lsJ lsJN 7 0 _ hSetJN (neOfBlt rfl)).trans h0J,
                             (listGetOptSetNe lsJ lsJN 7 4 _ hSetJN (neOfBlt rfl)).trans h4J,
                             (listGetOptSetNe lsJ lsJN 7 5 _ hSetJN (neOfBlt rfl)).trans h5J,
                             (listSetLength lsJ lsJN 7 _ hSetJN).trans hLen8J,
                             fun k hk => by
                               cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
                               | inl hkLt => exact hAllJ k hkLt
                               | inr hkEq => rw [hkEq]; change (match listGetOpt d.upstreamDeps j with | some x => _ | none => true) = true; rw [hGup]; exact hDv,
                             (listGetOptSetNe lsJ lsJN 7 6 _ hSetJN (neOfBlt rfl)).trans h6J⟩⟩)
                  cases hExJ : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := mem } (wasmForLoop 7 6 _) with
                  | normal st' => rw [hExJ] at hJRes; exact hJRes
                  | ret st' => rw [hExJ] at hJRes; exact hJRes
                  | branch d st' => rw [hExJ] at hJRes; exact hJRes
                  | trap => rw [hExJ] at hJRes; exact hJRes
                  | outOfFuel => rw [hExJ] at hJRes; exact hJRes
          obtain ⟨lsR, hExThen⟩ := hThen
          refine Or.inr (Or.inr ⟨{ stack := [.i32 (cond (depValid s.worldFront (s.depRegistry.drop startIdx) u) 1 0)], locals := lsR, mem := mem }, ?_, ?_⟩)
          · rw [show wasmDepValidStep =
              [ .localGet 0, .i32Const offDepReg, .i32Add,
                .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
                .i64Load 0, .localGet 2, .i64Eq ] ++
              [ .ifElse .empty _ [] ] from rfl]
            rw [execInstrsAppend, hHead]; dsimp only
            rw [hMatch]; dsimp only [cond]
            rw [execIfElseTrue mod f 1 [] ls5 mem .empty _ [] (condBoolNeZero rfl), hExThen]; rfl
          · exact ⟨lsR, Or.inr rfl⟩)
    cases hExO : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i32 startIdx, .i64 u, .i32 s.depRegistry.length, .i32 startIdx, .i32 0, .i32 0, .i32 0], mem := mem } (wasmForLoopFrom 4 3 wasmDepValidStep) with
    | normal st' => rw [hExO] at hLoopRes; exact hLoopRes
    | ret st' => rw [hExO] at hLoopRes; exact hLoopRes
    | branch d st' => rw [hExO] at hLoopRes; exact hLoopRes
    | trap => rw [hExO] at hLoopRes; exact hLoopRes
    | outOfFuel => rw [hExO] at hLoopRes; exact hLoopRes

/-! ### Clean `memHasGovState` & Bool-Encoding Helpers for Remaining 15 Proofs -/

theorem natEqBoolToU64 (a b : Bool) : natEq (boolToU64 a) (boolToU64 b) = Dao.Alignment.Governance.GovState.boolEq a b := by
  cases a <;> cases b <;> rfl

theorem natEqZeroBoolToU64 (b : Bool) : natEq (boolToU64 b) 0 = !b := by
  cases b <;> rfl

theorem natEqZeroLenEmpty {α : Type} (xs : List α) : natEq xs.length 0 = xs.isEmpty := by
  cases xs <;> rfl

theorem isFreeAvailEq (av : Availability) : isFree av = natEq (availTag av) 0 := by
  cases av <;> rfl

theorem isLockedByAvailEq (aid : Nat) (av : Availability) :
    isLockedBy aid av = (natEq (availTag av) 1 && natEq (availAid av) aid) := by
  cases av with
  | free => rfl
  | lockedBy a => dsimp only [isLockedBy, availTag, availAid]; rw [natBeqEqNatEq]; rfl
  | probeLocked _ => rfl
  | uncertain _ => rfl
  | consumedBy _ => rfl

theorem isUncertainByAvailEq (aid : Nat) (av : Availability) :
    isUncertainBy aid av = (natEq (availTag av) 3 && natEq (availAid av) aid) := by
  cases av with
  | free => rfl
  | lockedBy _ => rfl
  | probeLocked _ => rfl
  | uncertain a => dsimp only [isUncertainBy, availTag, availAid]; rw [natBeqEqNatEq]; rfl
  | consumedBy _ => rfl

theorem notIsActiveBrakeEq (bs : BrakeStatus) :
    (!(isActiveBrake bs)) = !(natEq (brakeTag bs) 1) := by
  cases bs <;> rfl

theorem natListEqFalseOfLenNe {xs ys : List Nat} (hNe : natEq xs.length ys.length = false) :
    natListEq xs ys = false := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases hNe
    | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      unfold natListEq
      have hNe' : natEq xs.length ys.length = false := hNe
      rw [ih hNe', Bool.and_false]

theorem allValidDepsEqAllBool (reg : List DepEntry) (w : WorldNode) (xs : List Nat) :
    allValidDeps reg w xs = allBool (depValid w reg) xs := rfl

theorem depFuelMaxDepsEq : depFuelBound maxDeps = 936 := rfl

theorem execAllValidDepsOk (mod : WModule) (fuel sPtr arrPtr : Nat)
    (s : GovRuntimeState) (xs : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hEnd : arrPtr + xs.length * 8 ≤ govMemPageBytes)
    (hXs : memHasNatList mem arrPtr xs)
    (hFuel : xs.length + depFuelBound maxDeps + 2 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 arrPtr, .i32 xs.length] ++ fnAllValidDeps.locals.map wValDefault, mem := mem }
        fnAllValidDeps.body)
      (cond (allValidDeps s.depRegistry s.worldFront xs) 1 0) mem := by
  have hArr32 : arrPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hLen32 : xs.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one xs.length).symm)
      (Nat.mul_le_mul_left xs.length (natBleTrueIff 1 8 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ arrPtr) hEnd))
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  have hDLen : s.depRegistry.length ≤ maxDeps := hS.2.2.2.2.2.2.2.2.2.1
  have hDepCall := hReady.2.2.2.2.2.2.1
  have hTy := hReady.1
  let pred : Nat → Bool := fun i =>
    match listGetOpt xs i with
    | some u => depValid s.worldFront s.depRegistry u
    | none => true
  have hSpec :
      (allValidDeps s.depRegistry s.worldFront xs = false ∧ ∃ k, k < xs.length ∧ pred k = false) ∨
      (allValidDeps s.depRegistry s.worldFront xs = true ∧ ∀ j, j < xs.length → pred j = true) := by
    unfold allValidDeps
    cases allBoolSpec (depValid s.worldFront s.depRegistry) xs with
    | inl hF =>
      obtain ⟨hEq, k, u, hG, hM⟩ := hF
      exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by
        change (match listGetOpt xs k with | some x => _ | none => true) = false; rw [hG]; exact hM⟩
    | inr hT =>
      refine Or.inr ⟨hT.1, fun j hj => ?_⟩
      obtain ⟨u, hG⟩ := listGetOptSomeOfLt xs j hj
      change (match listGetOpt xs j with | some x => _ | none => true) = true
      rw [hG]; exact hT.2 j u hG
  have hFuel' : xs.length + 1 + (depFuelBound maxDeps + 1) ≤ fuel := by
    rw [Nat.add_assoc xs.length 1 (depFuelBound maxDeps + 1),
        Nat.add_comm 1 (depFuelBound maxDeps + 1), Nat.add_assoc (depFuelBound maxDeps) 1 1,
        ← Nat.add_assoc]
    exact hFuel
  exact execAllLoopK mod fuel 3 2 xs.length (depFuelBound maxDeps + 1) _
    [.i32 sPtr, .i32 arrPtr, .i32 xs.length, .i32 0]
    [.i32 sPtr, .i32 arrPtr, .i32 xs.length, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i32 arrPtr) ∧ ls.length = 4)
    pred (allValidDeps s.depRegistry s.worldFront xs) hLen32 hFuel' rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, hLen4⟩
      obtain ⟨u, hG⟩ := listGetOptSomeOfLt xs i hi
      have hLoad := memHasNatListGet hXs hG
      have huLt : u < u64Mod := loadU64LELt hLoad
      have hStep8 : i * 8 + 8 = (i + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
      have hAddrEnd : arrPtr + i * 8 + 8 ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStep8]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hi) arrPtr) hEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ arrPtr) hAddrEnd))
      have hAddr32 : arrPtr + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ f' =>
        have hFDep : depFuelBound maxDeps ≤ f' := Nat.le_of_succ_le_succ hf
        have hCall := execDepValidOk mod sPtr s mem hReady hS maxDeps 0 u f'
          (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hDLen) huLt hFDep
        have hBody : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
              [ .localGet 0, .i32Const 0,
                .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .call fnIdxDepValid, .i32Eqz,
                .ifElse .empty [.i32Const 0, .ret] [] ] =
            cond (!(depValid s.worldFront s.depRegistry u))
              (.ret { stack := [.i32 0], locals := ls, mem := mem })
              (.normal { stack := [], locals := ls, mem := mem }) := by
          rw [show ([ .localGet 0, .i32Const 0,
                .localGet 1, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .call fnIdxDepValid, .i32Eqz,
                .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
              [.localGet 0] ++ ([.i32Const 0] ++ ([.localGet 1] ++ ([.localGet 3] ++
              ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
              ([.call fnIdxDepValid] ++ ([.i32Eqz] ++ [.ifElse .empty [.i32Const 0, .ret] []]))))))))) from rfl]
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 0 _ h0]; dsimp only
          rw [execInstrsAppend, execI32Const mod (f' + 1) 0 _ u32ModPos]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ h1]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ hIdx]; dsimp only
          rw [execInstrsAppend, execI32Const mod (f' + 1) 8 _ h8_32]; dsimp only
          rw [execInstrsAppend, execI32Mul mod (f' + 1) i 8 _ _ _ hi32 h8_32 hMul32]; dsimp only
          rw [execInstrsAppend, execI32Add mod (f' + 1) arrPtr (i * 8) _ _ _ hArr32 hMul32 hAddr32]; dsimp only
          rw [execInstrsAppend, execI64Load mod (f' + 1) 0 (arrPtr + i * 8) u _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
          rw [execInstrsAppend, execCallI32_2i_l hDepCall (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ _ _ _ hCall]; dsimp only [List.drop]
          rw [execInstrsAppend, execI32EqzBool mod (f' + 1) (depValid s.worldFront s.depRegistry u)]; dsimp only
          exact execIfElseRet0 mod (f' + 1) (!(depValid s.worldFront s.depRegistry u)) [] ls mem
        have hPredEq : pred i = depValid s.worldFront s.depRegistry u := by
          change (match listGetOpt xs i with | some x => _ | none => true) = _; rw [hG]
        refine ⟨fun hF => ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl⟩, fun hT => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
        exact ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl, hIdx, hLim, lsNext, hSetN,
          ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
           (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1,
           (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
          (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execNatListEqOk (mod : WModule) (fuel aPtr bPtr : Nat)
    (xs ys : List Nat) (mem : WMem)
    (hAEnd : aPtr + xs.length * 8 ≤ govMemPageBytes)
    (hBEnd : bPtr + ys.length * 8 ≤ govMemPageBytes)
    (hXs : memHasNatList mem aPtr xs)
    (hYs : memHasNatList mem bPtr ys)
    (hFuel : xs.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length] ++ fnNatListEq.locals.map wValDefault, mem := mem }
        fnNatListEq.body)
      (cond (natListEq xs ys) 1 0) mem := by
  have hA32 : aPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
  have hB32 : bPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBEnd)
  have hALen32 : xs.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one xs.length).symm)
      (Nat.mul_le_mul_left xs.length (natBleTrueIff 1 8 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ aPtr) hAEnd))
  have hBLen32 : ys.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one ys.length).symm)
      (Nat.mul_le_mul_left ys.length (natBleTrueIff 1 8 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ bPtr) hBEnd))
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0], mem := mem }
      ([.localGet 1, .localGet 3, .i32Ne, .ifElse .empty [.i32Const 0, .ret] []] ++
       (wasmForLoop 4 1 _ ++ [.i32Const 1]))) _ _
  have hChk : execInstrs mod fuel
      { stack := [], locals := [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0], mem := mem }
      [.localGet 1, .localGet 3, .i32Ne, .ifElse .empty [.i32Const 0, .ret] []] =
      cond (!(natEq xs.length ys.length))
        (.ret { stack := [.i32 0], locals := [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0], mem := mem })
        (.normal { stack := [], locals := [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0], mem := mem }) := by
    rw [show ([.localGet 1, .localGet 3, .i32Ne, .ifElse .empty [.i32Const 0, .ret] []] : List WInstr) =
        [.localGet 1] ++ ([.localGet 3] ++ ([.i32Ne] ++ [.ifElse .empty [.i32Const 0, .ret] []])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 3 _ rfl]; dsimp only
    rw [execInstrsAppend, execI32Ne mod fuel xs.length ys.length [] _ mem hALen32 hBLen32]; dsimp only
    exact execIfElseRet0 mod fuel (!(natEq xs.length ys.length)) [] _ mem
  rw [execInstrsAppend, hChk]
  cases hLenEq : natEq xs.length ys.length with
  | false =>
    rw [Bool.not_false]; dsimp only [cond]
    rw [natListEqFalseOfLenNe hLenEq]
    exact ⟨_, Or.inr rfl⟩
  | true =>
    rw [Bool.not_true]; dsimp only [cond]
    have hLen : xs.length = ys.length := natEqSound hLenEq
    let pred : Nat → Bool := fun i =>
      match listGetOpt xs i with
      | some x => match listGetOpt ys i with | some y => natEq x y | none => true
      | none => true
    have hSpec :
        (natListEq xs ys = false ∧ ∃ k, k < xs.length ∧ pred k = false) ∨
        (natListEq xs ys = true ∧ ∀ j, j < xs.length → pred j = true) := by
      cases natListEqSpec xs ys hLen with
      | inl hF =>
        obtain ⟨hEq, k, x, y, hGx, hGy, hNe⟩ := hF
        exact Or.inl ⟨hEq, k, listGetOptLtOfSome hGx, by
          change (match listGetOpt xs k with | some a => (match listGetOpt ys k with | some b => natEq a b | none => true) | none => true) = false
          rw [hGx, hGy]; exact hNe⟩
      | inr hT =>
        refine Or.inr ⟨hT.1, fun j hj => ?_⟩
        obtain ⟨x, hGx⟩ := listGetOptSomeOfLt xs j hj
        obtain ⟨y, hGy⟩ := listGetOptSomeOfLt ys j (hLen ▸ hj)
        change (match listGetOpt xs j with | some a => (match listGetOpt ys j with | some b => natEq a b | none => true) | none => true) = true
        rw [hGx, hGy]; exact hT.2 j x y hGx hGy
    exact execAllLoopK mod fuel 4 1 xs.length 0 _
      [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0]
      [.i32 aPtr, .i32 xs.length, .i32 bPtr, .i32 ys.length, .i32 0] mem
      (fun ls => listGetOpt ls 0 = some (.i32 aPtr) ∧ listGetOpt ls 2 = some (.i32 bPtr) ∧ ls.length = 5)
      pred (natListEq xs ys) hALen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
      (fun f i ls hi _ hK _ hIdx hLim => by
        rcases hK with ⟨h0, h2, hLen5⟩
        obtain ⟨x, hGx⟩ := listGetOptSomeOfLt xs i hi
        obtain ⟨y, hGy⟩ := listGetOptSomeOfLt ys i (hLen ▸ hi)
        have hLx := memHasNatListGet hXs hGx
        have hLy := memHasNatListGet hYs hGy
        have hxLt : x < u64Mod := loadU64LELt hLx
        have hyLt : y < u64Mod := loadU64LELt hLy
        have hStep8 : i * 8 + 8 = (i + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
        have hAEndI : aPtr + i * 8 + 8 ≤ govMemPageBytes := by
          rw [Nat.add_assoc, hStep8]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hi) aPtr) hAEnd
        have hBEndI : bPtr + i * 8 + 8 ≤ govMemPageBytes := by
          rw [Nat.add_assoc, hStep8]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (hLen ▸ hi)) bPtr) hBEnd
        have hi32 : i < u32Mod := Nat.lt_trans hi hALen32
        have hMul32 : i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ aPtr) hAEndI))
        have hAI32 : aPtr + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAEndI)
        have hBI32 : bPtr + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hBEndI)
        have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
              [ .localGet 0, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .localGet 2, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .i64Ne, .ifElse .empty [.i32Const 0, .ret] [] ] =
            cond (!(natEq x y))
              (.ret { stack := [.i32 0], locals := ls, mem := mem })
              (.normal { stack := [], locals := ls, mem := mem }) := by
          rw [show ([ .localGet 0, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .localGet 2, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
                .i64Ne, .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
              [.localGet 0] ++ ([.localGet 4] ++ ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
              ([.localGet 2] ++ ([.localGet 4] ++ ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
              ([.i64Ne] ++ [.ifElse .empty [.i32Const 0, .ret] []])))))))))))) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 4 _ hIdx]; dsimp only
          rw [execInstrsAppend, execI32Const mod f 8 _ h8_32]; dsimp only
          rw [execInstrsAppend, execI32Mul mod f i 8 _ _ _ hi32 h8_32 hMul32]; dsimp only
          rw [execInstrsAppend, execI32Add mod f aPtr (i * 8) _ _ _ hA32 hMul32 hAI32]; dsimp only
          rw [execInstrsAppend, execI64Load mod f 0 (aPtr + i * 8) x _ _ _ hAI32 (by rw [Nat.add_zero]; exact hLx)]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 2 _ h2]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 4 _ hIdx]; dsimp only
          rw [execInstrsAppend, execI32Const mod f 8 _ h8_32]; dsimp only
          rw [execInstrsAppend, execI32Mul mod f i 8 _ _ _ hi32 h8_32 hMul32]; dsimp only
          rw [execInstrsAppend, execI32Add mod f bPtr (i * 8) _ _ _ hB32 hMul32 hBI32]; dsimp only
          rw [execInstrsAppend, execI64Load mod f 0 (bPtr + i * 8) y _ _ _ hBI32 (by rw [Nat.add_zero]; exact hLy)]; dsimp only
          rw [execInstrsAppend, execI64Ne mod f x y [] ls mem hxLt hyLt]; dsimp only
          exact execIfElseRet0 mod f (!(natEq x y)) [] ls mem
        have hPredEq : pred i = natEq x y := by
          change (match listGetOpt xs i with | some a => (match listGetOpt ys i with | some b => natEq a b | none => true) | none => true) = _
          rw [hGx, hGy]
        refine ⟨fun hF => ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl⟩, fun hT => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 4 (.i32 (i + 1)) (hLen5 ▸ (@natBltTrueIff 4 5).mp rfl)
        exact ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl, hIdx, hLim, lsNext, hSetN,
          ⟨(listGetOptSetNe ls lsNext 4 0 _ hSetN (neOfBlt rfl)).trans h0,
           (listGetOptSetNe ls lsNext 4 2 _ hSetN (neOfBlt rfl)).trans h2,
           (listSetLength ls lsNext 4 _ hSetN).trans hLen5⟩,
          (listGetOptSetNe ls lsNext 4 1 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execContainsNatOk (mod : WModule) (fuel arrPtr k : Nat)
    (xs : List Nat) (mem : WMem)
    (hEnd : arrPtr + xs.length * 8 ≤ govMemPageBytes)
    (hk : k < u64Mod)
    (hXs : memHasNatList mem arrPtr xs)
    (hFuel : xs.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 arrPtr, .i32 xs.length, .i64 k] ++ fnContainsNat.locals.map wValDefault, mem := mem }
        fnContainsNat.body)
      (cond (containsNat k xs) 1 0) mem := by
  have hArr32 : arrPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hLen32 : xs.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one xs.length).symm)
      (Nat.mul_le_mul_left xs.length (natBleTrueIff 1 8 |>.mp rfl)))
    (Nat.le_trans (Nat.le_add_left _ arrPtr) hEnd))
  have h8_32 : 8 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 8 65536 |>.mp rfl)
  let pred : Nat → Bool := fun i =>
    match listGetOpt xs i with
    | some x => natEq x k
    | none => false
  have hSpec : (containsNat k xs = true ∧ ∃ j, j < xs.length ∧ pred j = true) ∨
      (containsNat k xs = false ∧ ∀ j, j < xs.length → pred j = false) := by
    cases containsNatSpec k xs with
    | inl hT => obtain ⟨hEq, j, x, hG, hM⟩ := hT; exact Or.inl ⟨hEq, j, listGetOptLtOfSome hG, by change (match listGetOpt xs j with | some a => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨x, hG⟩ := listGetOptSomeOfLt xs j hj
      change (match listGetOpt xs j with | some a => _ | none => false) = false; rw [hG]; exact hF.2 j x hG
  exact execAnyLoopK mod fuel 3 1 xs.length 0 _
    [.i32 arrPtr, .i32 xs.length, .i64 k, .i32 0]
    [.i32 arrPtr, .i32 xs.length, .i64 k, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 arrPtr) ∧ listGetOpt ls 2 = some (.i64 k) ∧ ls.length = 4)
    pred (containsNat k xs) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h2, hLen4⟩
      obtain ⟨x, hG⟩ := listGetOptSomeOfLt xs i hi
      have hLoad := memHasNatListGet hXs hG
      have hxLt : x < u64Mod := loadU64LELt hLoad
      have hStep8 : i * 8 + 8 = (i + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
      have hAddrEnd : arrPtr + i * 8 + 8 ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStep8]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hi) arrPtr) hEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ arrPtr) hAddrEnd))
      have hAddr32 : arrPtr + i * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
              .localGet 2, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq x k)
            (.ret { stack := [.i32 1], locals := ls, mem := mem })
            (.normal { stack := [], locals := ls, mem := mem }) := by
        rw [show ([ .localGet 0, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .i64Load 0,
              .localGet 2, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.localGet 3] ++ ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++
            ([.i64Load 0] ++ ([.localGet 2] ++ ([.i64Eq] ++ [.ifElse .empty [.i32Const 1, .ret] []]))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f 8 _ h8_32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i 8 _ _ _ hi32 h8_32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f arrPtr (i * 8) _ _ _ hArr32 hMul32 hAddr32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 (arrPtr + i * 8) x _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 2 _ h2]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f x k _ _ _ hxLt hk]; dsimp only
        exact execIfElseRet1 mod f (natEq x k) [] ls mem
      have hPredEq : pred i = natEq x k := by
        change (match listGetOpt xs i with | some a => _ | none => false) = _; rw [hG]
      refine ⟨fun hT => ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩, fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
      exact ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, hIdx, hLim, lsNext, hSetN,
        ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
         (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2,
         (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execHasAttemptIdOk (mod : WModule) (fuel sPtr aid : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hFuel : s.pending.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid] ++ fnHasAttemptId.locals.map wValDefault, mem := mem }
        fnHasAttemptId.body)
      (cond (hasAttemptId aid s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ [.localSet 2])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 2 (.i32 s.pending.length) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid
    | none => false
  have hSpec : (hasAttemptId aid s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasAttemptId aid s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasAttemptIdSpec aid s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  exact execAnyLoopK mod fuel 3 2 s.pending.length 0 _
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0]
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧ ls.length = 4)
    pred (hasAttemptId aid s.pending) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, hLen4⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      have hLoad := (memHasPendingListGet hPA hG).2.1
      have hpLt : p.attemptId < u64Mod := loadU64LELt hLoad
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hAddrEnd : sPtr + offPending + i * pendingEntrySize + 8 ≤ govMemPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 104 |>.mp rfl) _)
          (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq hStepE) (Nat.mul_le_mul_right pendingEntrySize hi)) _) hBaseEnd)
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hAddrEnd))
      have hAddr32 : sPtr + offPending + i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ 8) hAddrEnd)
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 1, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq p.attemptId aid)
            (.ret { stack := [.i32 1], locals := ls, mem := mem })
            (.normal { stack := [], locals := ls, mem := mem }) := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0,
              .localGet 1, .i64Eq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load 0] ++
            ([.localGet 1] ++ ([.i64Eq] ++ [.ifElse .empty [.i32Const 1, .ret] []]))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hAddr32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 (sPtr + offPending + i * pendingEntrySize) p.attemptId _ _ _ hAddr32 (by rw [Nat.add_zero]; exact hLoad)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hpLt hAid]; dsimp only
        exact execIfElseRet1 mod f (natEq p.attemptId aid) [] ls mem
      have hPredEq : pred i = natEq p.attemptId aid := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      refine ⟨fun hT => ⟨ls, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩, fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 4).mp rfl)
      exact ⟨ls, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, hIdx, hLim, lsNext, hSetN,
        ⟨(listGetOptSetNe ls lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0,
         (listGetOptSetNe ls lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1,
         (listSetLength ls lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls lsNext 3 2 _ hSetN (neOfBlt rfl)).trans hLim⟩)

theorem execHasConsumedReceiptOk (mod : WModule) (fuel sPtr tokPtr : Nat)
    (s : GovRuntimeState) (tok : ReceiptToken) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hTokEnd : tokPtr + receiptEntrySize ≤ govMemPageBytes)
    (hTok : memHasReceipt mem tokPtr tok)
    (hFuel : s.consumedReceipts.length + maxInnerDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 tokPtr] ++ fnHasConsumedReceipt.locals.map wValDefault, mem := mem }
        fnHasConsumedReceipt.body)
      (cond (hasConsumedReceipt tok s.consumedReceipts) 1 0) mem := by
  have hEnd := hS.1
  have hRLen := hS.2.2.2.2.2.2.2.2.2.2.1
  have hRL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTy := hReady.1
  have hNLE := hReady.2.2.2.2.2.2.2.2.1
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hTP32 : tokPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hTokEnd)
  have hOC32 : offConsumed < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hRE32 : receiptEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 40 65536 |>.mp rfl)
  have hBaseEnd : sPtr + offConsumed + s.consumedReceipts.length * receiptEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right receiptEntrySize hRLen) offConsumed)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offConsumed < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.consumedReceipts.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hRLen (natBleTrueIff _ _ |>.mp rfl))
  rcases hTok with ⟨hTDepsLe, hTId, hTEp, hTFs, hTAtt, hTDL, hTDA⟩
  have hTIdLt := loadU64LELt hTId
  have hTEpLt := loadU64LELt hTEp
  have hTFsLt := loadU64LELt hTFs
  have hTAttLt := loadU64LELt hTAtt
  have hTDL32 : tok.tokenDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hTDepsLe (natBleTrueIff _ _ |>.mp rfl))
  have hTokArrEnd : tokPtr + 40 + tok.tokenDeps.length * 8 ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hTDepsLe) 40)
          (natBleTrueIff _ _ |>.mp rfl)) tokPtr) hTokEnd
  have hTokArr32 : tokPtr + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hTokArrEnd)
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i32 tokPtr, .i32 0, .i32 0, .i32 0], mem := mem }
      [.localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 2] =
      .normal { stack := [], locals := [.i32 sPtr, .i32 tokPtr, .i32 s.consumedReceipts.length, .i32 0, .i32 0], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 2] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offConsumedLen] ++ ([.i32WrapI64] ++ [.localSet 2])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offConsumedLen sPtr _ _ _ _ hSP32 hRL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.consumedReceipts.length _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 2 (.i32 s.consumedReceipts.length) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i32 tokPtr, .i32 0, .i32 0, .i32 0], mem := mem }
      ([.localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 2] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.consumedReceipts i with
    | some r => receiptTokenEq tok r
    | none => false
  have hSpec : (hasConsumedReceipt tok s.consumedReceipts = true ∧ ∃ k, k < s.consumedReceipts.length ∧ pred k = true) ∨
      (hasConsumedReceipt tok s.consumedReceipts = false ∧ ∀ j, j < s.consumedReceipts.length → pred j = false) := by
    cases hasConsumedReceiptSpec tok s.consumedReceipts with
    | inl hT => obtain ⟨hEq, k, r, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.consumedReceipts k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨r, hG⟩ := listGetOptSomeOfLt s.consumedReceipts j hj
      change (match listGetOpt s.consumedReceipts j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j r hG
  have hFuel' : s.consumedReceipts.length + 1 + (maxInnerDeps + 2) ≤ fuel := by
    rw [Nat.add_assoc s.consumedReceipts.length 1 (maxInnerDeps + 2),
        Nat.add_comm 1 (maxInnerDeps + 2), Nat.add_assoc maxInnerDeps 2 1,
        ← Nat.add_assoc]
    exact hFuel
  exact execAnyLoopK mod fuel 3 2 s.consumedReceipts.length (maxInnerDeps + 2) _
    [.i32 sPtr, .i32 tokPtr, .i32 s.consumedReceipts.length, .i32 0, .i32 0]
    [.i32 sPtr, .i32 tokPtr, .i32 s.consumedReceipts.length, .i32 0, .i32 0] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i32 tokPtr) ∧ ls.length = 5)
    pred (hasConsumedReceipt tok s.consumedReceipts) hLen32 hFuel' rfl rfl ⟨rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, hLen5⟩
      obtain ⟨r, hG⟩ := listGetOptSomeOfLt s.consumedReceipts i hi
      rcases memHasReceiptListGet hRA hG with ⟨hRDepsLe, hRId, hREp, hRFs, hRAtt, hRDL, hRDA⟩
      have hRIdLt := loadU64LELt hRId
      have hREpLt := loadU64LELt hREp
      have hRFsLt := loadU64LELt hRFs
      have hRAttLt := loadU64LELt hRAtt
      have hRDL32 : r.tokenDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hRDepsLe (natBleTrueIff _ _ |>.mp rfl))
      let ep := sPtr + offConsumed + i * receiptEntrySize
      have hStepE : i * receiptEntrySize + receiptEntrySize = (i + 1) * receiptEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + receiptEntrySize ≤ govMemPageBytes := by
        change sPtr + offConsumed + i * receiptEntrySize + receiptEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right receiptEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * receiptEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ receiptEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offConsumed)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      have hEpArrEnd : ep + 40 + r.tokenDeps.length * 8 ≤ govMemPageBytes :=
        Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hRDepsLe) 40)
              (natBleTrueIff _ _ |>.mp rfl)) ep) hEntryEnd
      have hEpArr32 : ep + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEpArrEnd)
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 ep) (hLen5 ▸ (@natBltTrueIff 4 5).mp rfl)
      have h0_4 := (listGetOptSetNe ls ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0
      have h1_4 := (listGetOptSetNe ls ls4 4 1 _ hSet4 (neOfBlt rfl)).trans h1
      have h2_4 := (listGetOptSetNe ls ls4 4 2 _ hSet4 (neOfBlt rfl)).trans hLim
      have h3_4 := (listGetOptSetNe ls ls4 4 3 _ hSet4 (neOfBlt rfl)).trans hIdx
      have h4_4 := listGetOptSetSelf ls ls4 4 _ hSet4
      have hLen4 := (listSetLength ls ls4 4 _ hSet4).trans hLen5
      let hdr :=
        natEq r.tokenAttemptId tok.tokenAttemptId &&
        natEq r.tokenEpoch tok.tokenEpoch &&
        natEq r.tokenFenceSeq tok.tokenFenceSeq &&
        natEq (boolToU64 r.attestedOk) (boolToU64 tok.attestedOk)
      have hHead : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offConsumed, .i32Add,
              .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
              .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
              .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
              .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And ] =
          .normal { stack := [.i32 (cond hdr 1 0)], locals := ls4, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offConsumed, .i32Add,
              .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
              .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
              .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
              .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offConsumed] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const receiptEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 4] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Load 0] ++ ([.i64Eq] ++
            ([.localGet 4] ++ ([.i64Load 8] ++ ([.localGet 1] ++ ([.i64Load 8] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 4] ++ ([.i64Load 16] ++ ([.localGet 1] ++ ([.i64Load 16] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 4] ++ ([.i64Load 24] ++ ([.localGet 1] ++ ([.i64Load 24] ++ ([.i64Eq] ++ [.i32And])))))))))))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offConsumed _ hOC32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offConsumed _ _ _ hSP32 hOC32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f receiptEntrySize _ hRE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i receiptEntrySize _ _ _ hi32 hRE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offConsumed) (i * receiptEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 4 (.i32 ep) [] ls ls4 mem hSet4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep r.tokenAttemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hRId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 tokPtr tok.tokenAttemptId _ _ _ hTP32 (by rw [Nat.add_zero]; exact hTId)]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f r.tokenAttemptId tok.tokenAttemptId _ _ _ hRIdLt hTIdLt]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep r.tokenEpoch _ _ _ hEp32 hREp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 tokPtr tok.tokenEpoch _ _ _ hTP32 hTEp]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f r.tokenEpoch tok.tokenEpoch _ _ _ hREpLt hTEpLt]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep r.tokenFenceSeq _ _ _ hEp32 hRFs]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 tokPtr tok.tokenFenceSeq _ _ _ hTP32 hTFs]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f r.tokenFenceSeq tok.tokenFenceSeq _ _ _ hRFsLt hTFsLt]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 24 ep (boolToU64 r.attestedOk) _ _ _ hEp32 hRAtt]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 24 tokPtr (boolToU64 tok.attestedOk) _ _ _ hTP32 hTAtt]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (boolToU64 r.attestedOk) (boolToU64 tok.attestedOk) _ _ _ hRAttLt hTAttLt]; dsimp only
        exact execI32AndBool mod f _ _ [] ls4 mem
      have hPredEq : pred i = (hdr && natListEq tok.tokenDeps r.tokenDeps) := by
        change (match listGetOpt s.consumedReceipts i with | some x => receiptTokenEq tok x | none => false) = _
        rw [hG]; dsimp only; exact receiptTokenEqComm tok r
      cases hHdr : hdr with
      | false =>
        have hPf : pred i = false := by rw [hPredEq, hHdr]; rfl
        refine ⟨(fun hT => by rw [hPf] at hT; cases hT), fun _ => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 5).mp rfl)
        refine ⟨ls4, ?_, h3_4, h2_4, lsNext, hSetN,
          ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
           (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
           (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
          (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩
        rw [show ([ .localGet 0, .i32Const offConsumed, .i32Add,
              .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
              .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
              .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
              .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And,
              .ifElse .empty _ [] ] : List WInstr) =
            [ .localGet 0, .i32Const offConsumed, .i32Add,
              .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
              .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
              .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
              .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And ] ++
            [.ifElse .empty _ []] from rfl]
        rw [execInstrsAppend, hHead]; dsimp only
        rw [hHdr]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls4 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
      | true =>
        cases f with
        | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ f' =>
          have hFN : tok.tokenDeps.length + 1 ≤ f' :=
            Nat.le_trans (Nat.add_le_add_right hTDepsLe 1) (Nat.le_of_succ_le_succ hf)
          have hCallN := execNatListEqOk mod f' (tokPtr + 40) (ep + 40) tok.tokenDeps r.tokenDeps mem hTokArrEnd hEpArrEnd hTDA hRDA hFN
          have hThen : execInstrs mod (f' + 1) { stack := [], locals := ls4, mem := mem }
                [ .localGet 1, .i32Const 40, .i32Add, .localGet 1, .i64Load 32, .i32WrapI64,
                  .localGet 4, .i32Const 40, .i32Add, .localGet 4, .i64Load 32, .i32WrapI64,
                  .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] =
              cond (natListEq tok.tokenDeps r.tokenDeps)
                (.ret { stack := [.i32 1], locals := ls4, mem := mem })
                (.normal { stack := [], locals := ls4, mem := mem }) := by
            rw [show ([ .localGet 1, .i32Const 40, .i32Add, .localGet 1, .i64Load 32, .i32WrapI64,
                  .localGet 4, .i32Const 40, .i32Add, .localGet 4, .i64Load 32, .i32WrapI64,
                  .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
                [.localGet 1] ++ ([.i32Const 40] ++ ([.i32Add] ++ ([.localGet 1] ++ ([.i64Load 32] ++
                ([.i32WrapI64] ++ ([.localGet 4] ++ ([.i32Const 40] ++ ([.i32Add] ++ ([.localGet 4] ++
                ([.i64Load 32] ++ ([.i32WrapI64] ++ ([.call fnIdxNatListEq] ++
                [.ifElse .empty [.i32Const 1, .ret] []])))))))))))) from rfl]
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ h1_4]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f' + 1) 40 _ h40_32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f' + 1) tokPtr 40 _ _ _ hTP32 h40_32 hTokArr32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ h1_4]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f' + 1) 32 tokPtr tok.tokenDeps.length _ _ _ hTP32 hTDL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) tok.tokenDeps.length _ _ _ hTDL32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 4 _ h4_4]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f' + 1) 40 _ h40_32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f' + 1) ep 40 _ _ _ hEp32 h40_32 hEpArr32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 4 _ h4_4]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f' + 1) 32 ep r.tokenDeps.length _ _ _ hEp32 hRDL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) r.tokenDeps.length _ _ _ hRDL32]; dsimp only
            rw [execInstrsAppend, execCallI32_4i hNLE (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ _ _ _ _ hCallN]; dsimp only
            exact execIfElseRet1 mod (f' + 1) (natListEq tok.tokenDeps r.tokenDeps) [] ls4 mem
          have hFullStep : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
                [ .localGet 0, .i32Const offConsumed, .i32Add,
                  .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
                  .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
                  .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
                  .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And,
                  .ifElse .empty
                    [ .localGet 1, .i32Const 40, .i32Add, .localGet 1, .i64Load 32, .i32WrapI64,
                      .localGet 4, .i32Const 40, .i32Add, .localGet 4, .i64Load 32, .i32WrapI64,
                      .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ]
                    [] ] =
              cond (natListEq tok.tokenDeps r.tokenDeps)
                (.ret { stack := [.i32 1], locals := ls4, mem := mem })
                (.normal { stack := [], locals := ls4, mem := mem }) := by
            rw [show ([ .localGet 0, .i32Const offConsumed, .i32Add,
                  .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
                  .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
                  .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
                  .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And,
                  .ifElse .empty _ [] ] : List WInstr) =
                [ .localGet 0, .i32Const offConsumed, .i32Add,
                  .localGet 3, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Load 0, .i64Eq,
                  .localGet 4, .i64Load 8, .localGet 1, .i64Load 8, .i64Eq, .i32And,
                  .localGet 4, .i64Load 16, .localGet 1, .i64Load 16, .i64Eq, .i32And,
                  .localGet 4, .i64Load 24, .localGet 1, .i64Load 24, .i64Eq, .i32And ] ++
                [.ifElse .empty _ []] from rfl]
            rw [execInstrsAppend, hHead]; dsimp only
            rw [hHdr]; dsimp only [cond]
            rw [execIfElseTrue mod (f' + 1) 1 [] ls4 mem .empty _ [] (condBoolNeZero rfl), hThen]; cases natListEq tok.tokenDeps r.tokenDeps <;> rfl
          have hP' : pred i = natListEq tok.tokenDeps r.tokenDeps := by rw [hPredEq, hHdr]; rfl
          refine ⟨fun hT => ⟨ls4, by rw [hP'] at hT; rw [hFullStep, hT]; rfl⟩, fun hF => ?_⟩
          obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 5).mp rfl)
          exact ⟨ls4, by rw [hP'] at hF; rw [hFullStep, hF]; rfl, h3_4, h2_4, lsNext, hSetN,
            ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
             (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
             (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
            (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩)

theorem execHasMatchingLocalQueueOk (mod : WModule) (fuel sPtr aid : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hFuel : s.pending.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid] ++ fnHasMatchingLocalQueue.locals.map wValDefault, mem := mem }
        fnHasMatchingLocalQueue.body)
      (cond (hasMatchingLocalQueue aid s.stageEpoch s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEpLt := loadU64LELt hEpL
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ ([.localSet 2] ++
        ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ [.localSet 5]))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 2 (.i32 s.pending.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    exact execLocalSet mod fuel 5 (.i64 s.stageEpoch) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch
    | none => false
  have hSpec : (hasMatchingLocalQueue aid s.stageEpoch s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasMatchingLocalQueue aid s.stageEpoch s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasMatchingLocalQueueSpec aid s.stageEpoch s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  exact execAnyLoopK mod fuel 3 2 s.pending.length 0 _
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch]
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧ listGetOpt ls 5 = some (.i64 s.stageEpoch) ∧ ls.length = 6)
    pred (hasMatchingLocalQueue aid s.stageEpoch s.pending) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, h5, hLen6⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      rcases memHasPendingListGet hPA hG with ⟨_, hPId, hPEp, hPSt, _, _, _⟩
      have hPIdLt := loadU64LELt hPId
      have hPEpLt := loadU64LELt hPEp
      have hPStLt := loadU64LELt hPSt
      let ep := sPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change sPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 ep) (hLen6 ▸ (@natBltTrueIff 4 6).mp rfl)
      have h0_4 := (listGetOptSetNe ls ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0
      have h1_4 := (listGetOptSetNe ls ls4 4 1 _ hSet4 (neOfBlt rfl)).trans h1
      have h2_4 := (listGetOptSetNe ls ls4 4 2 _ hSet4 (neOfBlt rfl)).trans hLim
      have h3_4 := (listGetOptSetNe ls ls4 4 3 _ hSet4 (neOfBlt rfl)).trans hIdx
      have h4_4 := listGetOptSetSelf ls ls4 4 _ hSet4
      have h5_4 := (listGetOptSetNe ls ls4 4 5 _ hSet4 (zNeOfBgt rfl)).trans h5
      have hLen4 := (listSetLength ls ls4 4 _ hSet4).trans hLen6
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
              .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch)
            (.ret { stack := [.i32 1], locals := ls4, mem := mem })
            (.normal { stack := [], locals := ls4, mem := mem }) := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
              .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 4] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++
            ([.localGet 4] ++ ([.i64Load 16] ++ ([.i64Const 0] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 4] ++ ([.i64Load 8] ++ ([.localGet 5] ++ ([.i64Eq] ++ ([.i32And] ++
            [.ifElse .empty [.i32Const 1, .ret] []])))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 4 (.i32 ep) [] ls ls4 mem hSet4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hPId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hPIdLt hAid]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep (stageTag p.stage) _ _ _ hEp32 hPSt]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 0 _ u64ModPos]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (stageTag p.stage) 0 _ _ _ hPStLt u64ModPos]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep p.stageEpoch _ _ _ hEp32 hPEp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ h5_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.stageEpoch s.stageEpoch _ _ _ hPEpLt hEpLt]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        exact execIfElseRet1 mod f _ [] ls4 mem
      have hPredEq : pred i = (natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch) := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      refine ⟨fun hT => ⟨ls4, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩, fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 6).mp rfl)
      exact ⟨ls4, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, h3_4, h2_4, lsNext, hSetN,
        ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
         (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
         (listGetOptSetNe ls4 lsNext 3 5 _ hSetN (zNeOfBgt rfl)).trans h5_4,
         (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩)

theorem execHasMatchingDispatchOk (mod : WModule) (fuel sPtr aid : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hFuel : s.pending.length + 1 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid] ++ fnHasMatchingDispatch.locals.map wValDefault, mem := mem }
        fnHasMatchingDispatch.body)
      (cond (hasMatchingDispatch aid s.stageEpoch s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEpLt := loadU64LELt hEpL
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have h1_64 : 1 < u64Mod := ltU64 1 rfl
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ ([.localSet 2] ++
        ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ [.localSet 5]))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 2 (.i32 s.pending.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    exact execLocalSet mod fuel 5 (.i64 s.stageEpoch) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch s.stageEpoch
    | none => false
  have hSpec : (hasMatchingDispatch aid s.stageEpoch s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasMatchingDispatch aid s.stageEpoch s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasMatchingDispatchSpec aid s.stageEpoch s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  exact execAnyLoopK mod fuel 3 2 s.pending.length 0 _
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch]
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧ listGetOpt ls 5 = some (.i64 s.stageEpoch) ∧ ls.length = 6)
    pred (hasMatchingDispatch aid s.stageEpoch s.pending) hLen32 (by rw [Nat.add_zero]; exact hFuel) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi _ hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, h5, hLen6⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      rcases memHasPendingListGet hPA hG with ⟨_, hPId, hPEp, hPSt, _, _, _⟩
      have hPIdLt := loadU64LELt hPId
      have hPEpLt := loadU64LELt hPEp
      have hPStLt := loadU64LELt hPSt
      let ep := sPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change sPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 ep) (hLen6 ▸ (@natBltTrueIff 4 6).mp rfl)
      have h0_4 := (listGetOptSetNe ls ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0
      have h1_4 := (listGetOptSetNe ls ls4 4 1 _ hSet4 (neOfBlt rfl)).trans h1
      have h2_4 := (listGetOptSetNe ls ls4 4 2 _ hSet4 (neOfBlt rfl)).trans hLim
      have h3_4 := (listGetOptSetNe ls ls4 4 3 _ hSet4 (neOfBlt rfl)).trans hIdx
      have h4_4 := listGetOptSetSelf ls ls4 4 _ hSet4
      have h5_4 := (listGetOptSetNe ls ls4 4 5 _ hSet4 (zNeOfBgt rfl)).trans h5
      have hLen4 := (listSetLength ls ls4 4 _ hSet4).trans hLen6
      have hBody : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
              .ifElse .empty [.i32Const 1, .ret] [] ] =
          cond (natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch s.stageEpoch)
            (.ret { stack := [.i32 1], locals := ls4, mem := mem })
            (.normal { stack := [], locals := ls4, mem := mem }) := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
              .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 4] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++
            ([.localGet 4] ++ ([.i64Load 16] ++ ([.i64Const 1] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 4] ++ ([.i64Load 8] ++ ([.localGet 5] ++ ([.i64Eq] ++ ([.i32And] ++
            [.ifElse .empty [.i32Const 1, .ret] []])))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 4 (.i32 ep) [] ls ls4 mem hSet4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hPId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hPIdLt hAid]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep (stageTag p.stage) _ _ _ hEp32 hPSt]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ h1_64]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (stageTag p.stage) 1 _ _ _ hPStLt h1_64]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep p.stageEpoch _ _ _ hEp32 hPEp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ h5_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.stageEpoch s.stageEpoch _ _ _ hPEpLt hEpLt]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        exact execIfElseRet1 mod f _ [] ls4 mem
      have hPredEq : pred i = (natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch s.stageEpoch) := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      refine ⟨fun hT => ⟨ls4, by rw [hPredEq] at hT; rw [hBody, hT]; rfl⟩, fun hF => ?_⟩
      obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 6).mp rfl)
      exact ⟨ls4, by rw [hPredEq] at hF; rw [hBody, hF]; rfl, h3_4, h2_4, lsNext, hSetN,
        ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
         (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
         (listGetOptSetNe ls4 lsNext 3 5 _ hSetN (zNeOfBgt rfl)).trans h5_4,
         (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
        (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩)

theorem execHasMatchingConfirmOk (mod : WModule) (fuel sPtr aid fseq depsPtr : Nat)
    (s : GovRuntimeState) (deps : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod) (hFseq : fseq < u64Mod)
    (hDepsEnd : depsPtr + deps.length * 8 ≤ govMemPageBytes)
    (hDeps : memHasNatList mem depsPtr deps)
    (hFuel : s.pending.length + maxInnerDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length] ++ fnHasMatchingConfirm.locals.map wValDefault, mem := mem }
        fnHasMatchingConfirm.body)
      (cond (hasMatchingConfirm aid s.stageEpoch fseq deps s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTy := hReady.1
  have hNLE := hReady.2.2.2.2.2.2.2.2.1
  have hEpLt := loadU64LELt hEpL
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 40 65536 |>.mp rfl)
  have h1_64 : 1 < u64Mod := ltU64 1 rfl
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 5, .localGet 0, .i64Load offStageEpoch, .localSet 8] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 5, .localGet 0, .i64Load offStageEpoch, .localSet 8] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ ([.localSet 5] ++
        ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ [.localSet 8]))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 5 (.i32 s.pending.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    exact execLocalSet mod fuel 8 (.i64 s.stageEpoch) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 5, .localGet 0, .i64Load offStageEpoch, .localSet 8] ++
       (wasmForLoop 6 5 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid && natEq (stageTag p.stage) 1 && natEq p.stageEpoch s.stageEpoch && natEq p.fenceSeq fseq && natListEq p.deps deps
    | none => false
  have hSpec : (hasMatchingConfirm aid s.stageEpoch fseq deps s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasMatchingConfirm aid s.stageEpoch fseq deps s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasMatchingConfirmSpec aid s.stageEpoch fseq deps s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  have hFuel' : s.pending.length + 1 + (maxInnerDeps + 2) ≤ fuel := by
    rw [Nat.add_assoc s.pending.length 1 (maxInnerDeps + 2),
        Nat.add_comm 1 (maxInnerDeps + 2), Nat.add_assoc maxInnerDeps 2 1,
        ← Nat.add_assoc]
    exact hFuel
  exact execAnyLoopK mod fuel 6 5 s.pending.length (maxInnerDeps + 2) _
    [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch]
    [.i32 sPtr, .i64 aid, .i64 fseq, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧ listGetOpt ls 2 = some (.i64 fseq) ∧
      listGetOpt ls 3 = some (.i32 depsPtr) ∧ listGetOpt ls 4 = some (.i32 deps.length) ∧ listGetOpt ls 8 = some (.i64 s.stageEpoch) ∧ ls.length = 9)
    pred (hasMatchingConfirm aid s.stageEpoch fseq deps s.pending) hLen32 hFuel' rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, h2, h3, h4, h8, hLen9⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      rcases memHasPendingListGet hPA hG with ⟨hPDepsLe, hPId, hPEp, hPSt, hPFs, hPDL, hPDA⟩
      have hPIdLt := loadU64LELt hPId
      have hPEpLt := loadU64LELt hPEp
      have hPStLt := loadU64LELt hPSt
      have hPFsLt := loadU64LELt hPFs
      have hPDL32 : p.deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPDepsLe (natBleTrueIff _ _ |>.mp rfl))
      let ep := sPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change sPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      have hEpArrEnd : ep + 40 + p.deps.length * 8 ≤ govMemPageBytes :=
        Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hPDepsLe) 40)
              (natBleTrueIff _ _ |>.mp rfl)) ep) hEntryEnd
      have hEpArr32 : ep + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEpArrEnd)
      obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls 7 (.i32 ep) (hLen9 ▸ (@natBltTrueIff 7 9).mp rfl)
      have h0_7 := (listGetOptSetNe ls ls7 7 0 _ hSet7 (neOfBlt rfl)).trans h0
      have h1_7 := (listGetOptSetNe ls ls7 7 1 _ hSet7 (neOfBlt rfl)).trans h1
      have h2_7 := (listGetOptSetNe ls ls7 7 2 _ hSet7 (neOfBlt rfl)).trans h2
      have h3_7 := (listGetOptSetNe ls ls7 7 3 _ hSet7 (neOfBlt rfl)).trans h3
      have h4_7 := (listGetOptSetNe ls ls7 7 4 _ hSet7 (neOfBlt rfl)).trans h4
      have h5_7 := (listGetOptSetNe ls ls7 7 5 _ hSet7 (neOfBlt rfl)).trans hLim
      have h6_7 := (listGetOptSetNe ls ls7 7 6 _ hSet7 (neOfBlt rfl)).trans hIdx
      have h7_7 := listGetOptSetSelf ls ls7 7 _ hSet7
      have h8_7 := (listGetOptSetNe ls ls7 7 8 _ hSet7 (zNeOfBgt rfl)).trans h8
      have hLen7 := (listSetLength ls ls7 7 _ hSet7).trans hLen9
      let hdr :=
        natEq p.attemptId aid && natEq (stageTag p.stage) 1 &&
        natEq p.stageEpoch s.stageEpoch && natEq p.fenceSeq fseq
      have hHead : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
              .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And ] =
          .normal { stack := [.i32 (cond hdr 1 0)], locals := ls7, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
              .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 6] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 7] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++
            ([.localGet 7] ++ ([.i64Load 16] ++ ([.i64Const 1] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 7] ++ ([.i64Load 8] ++ ([.localGet 8] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 7] ++ ([.i64Load 24] ++ ([.localGet 2] ++ ([.i64Eq] ++ [.i32And])))))))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 6 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 7 (.i32 ep) [] ls ls7 mem hSet7]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hPId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_7]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hPIdLt hAid]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 7 _ h7_7]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep (stageTag p.stage) _ _ _ hEp32 hPSt]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ h1_64]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (stageTag p.stage) 1 _ _ _ hPStLt h1_64]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls7 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 7 _ h7_7]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep p.stageEpoch _ _ _ hEp32 hPEp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 8 _ h8_7]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.stageEpoch s.stageEpoch _ _ _ hPEpLt hEpLt]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls7 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 7 _ h7_7]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 24 ep p.fenceSeq _ _ _ hEp32 hPFs]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 2 _ h2_7]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.fenceSeq fseq _ _ _ hPFsLt hFseq]; dsimp only
        exact execI32AndBool mod f _ _ [] ls7 mem
      have hPredEq : pred i = (hdr && natListEq p.deps deps) := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      cases hHdr : hdr with
      | false =>
        have hPf : pred i = false := by rw [hPredEq, hHdr]; rfl
        refine ⟨(fun hT => by rw [hPf] at hT; cases hT), fun _ => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls7 6 (.i32 (i + 1)) (hLen7 ▸ (@natBltTrueIff 6 9).mp rfl)
        refine ⟨ls7, ?_, h6_7, h5_7, lsNext, hSetN,
          ⟨(listGetOptSetNe ls7 lsNext 6 0 _ hSetN (neOfBlt rfl)).trans h0_7,
           (listGetOptSetNe ls7 lsNext 6 1 _ hSetN (neOfBlt rfl)).trans h1_7,
           (listGetOptSetNe ls7 lsNext 6 2 _ hSetN (neOfBlt rfl)).trans h2_7,
           (listGetOptSetNe ls7 lsNext 6 3 _ hSetN (neOfBlt rfl)).trans h3_7,
           (listGetOptSetNe ls7 lsNext 6 4 _ hSetN (neOfBlt rfl)).trans h4_7,
           (listGetOptSetNe ls7 lsNext 6 8 _ hSetN (zNeOfBgt rfl)).trans h8_7,
           (listSetLength ls7 lsNext 6 _ hSetN).trans hLen7⟩,
          (listGetOptSetNe ls7 lsNext 6 5 _ hSetN (neOfBlt rfl)).trans h5_7⟩
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
              .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And,
              .ifElse .empty _ [] ] : List WInstr) =
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
              .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
              .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And ] ++
            [.ifElse .empty _ []] from rfl]
        rw [execInstrsAppend, hHead]; dsimp only
        rw [hHdr]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls7 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
      | true =>
        cases f with
        | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ f' =>
          have hFN : p.deps.length + 1 ≤ f' :=
            Nat.le_trans (Nat.add_le_add_right hPDepsLe 1) (Nat.le_of_succ_le_succ hf)
          have hCallN := execNatListEqOk mod f' (ep + 40) depsPtr p.deps deps mem hEpArrEnd hDepsEnd hPDA hDeps hFN
          have hThen : execInstrs mod (f' + 1) { stack := [], locals := ls7, mem := mem }
                [ .localGet 7, .i32Const 40, .i32Add, .localGet 7, .i64Load 32, .i32WrapI64,
                  .localGet 3, .localGet 4, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] =
              cond (natListEq p.deps deps)
                (.ret { stack := [.i32 1], locals := ls7, mem := mem })
                (.normal { stack := [], locals := ls7, mem := mem }) := by
            rw [show ([ .localGet 7, .i32Const 40, .i32Add, .localGet 7, .i64Load 32, .i32WrapI64,
                  .localGet 3, .localGet 4, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
                [.localGet 7] ++ ([.i32Const 40] ++ ([.i32Add] ++ ([.localGet 7] ++ ([.i64Load 32] ++
                ([.i32WrapI64] ++ ([.localGet 3] ++ ([.localGet 4] ++ ([.call fnIdxNatListEq] ++
                [.ifElse .empty [.i32Const 1, .ret] []])))))))) from rfl]
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 7 _ h7_7]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f' + 1) 40 _ h40_32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f' + 1) ep 40 _ _ _ hEp32 h40_32 hEpArr32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 7 _ h7_7]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f' + 1) 32 ep p.deps.length _ _ _ hEp32 hPDL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) p.deps.length _ _ _ hPDL32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ h3_7]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 4 _ h4_7]; dsimp only
            rw [execInstrsAppend, execCallI32_4i hNLE (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ _ _ _ _ hCallN]; dsimp only
            exact execIfElseRet1 mod (f' + 1) (natListEq p.deps deps) [] ls7 mem
          have hFullStep : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
                  .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
                  .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And,
                  .ifElse .empty
                    [ .localGet 7, .i32Const 40, .i32Add, .localGet 7, .i64Load 32, .i32WrapI64,
                      .localGet 3, .localGet 4, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ]
                    [] ] =
              cond (natListEq p.deps deps)
                (.ret { stack := [.i32 1], locals := ls7, mem := mem })
                (.normal { stack := [], locals := ls7, mem := mem }) := by
            rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
                  .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
                  .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And,
                  .ifElse .empty _ [] ] : List WInstr) =
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 6, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 7,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 7, .i64Load 16, .i64Const 1, .i64Eq, .i32And,
                  .localGet 7, .i64Load 8, .localGet 8, .i64Eq, .i32And,
                  .localGet 7, .i64Load 24, .localGet 2, .i64Eq, .i32And ] ++
                [.ifElse .empty _ []] from rfl]
            rw [execInstrsAppend, hHead]; dsimp only
            rw [hHdr]; dsimp only [cond]
            rw [execIfElseTrue mod (f' + 1) 1 [] ls7 mem .empty _ [] (condBoolNeZero rfl), hThen]; cases natListEq p.deps deps <;> rfl
          have hP' : pred i = natListEq p.deps deps := by rw [hPredEq, hHdr]; rfl
          refine ⟨fun hT => ⟨ls7, by rw [hP'] at hT; rw [hFullStep, hT]; rfl⟩, fun hF => ?_⟩
          obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls7 6 (.i32 (i + 1)) (hLen7 ▸ (@natBltTrueIff 6 9).mp rfl)
          exact ⟨ls7, by rw [hP'] at hF; rw [hFullStep, hF]; rfl, h6_7, h5_7, lsNext, hSetN,
            ⟨(listGetOptSetNe ls7 lsNext 6 0 _ hSetN (neOfBlt rfl)).trans h0_7,
             (listGetOptSetNe ls7 lsNext 6 1 _ hSetN (neOfBlt rfl)).trans h1_7,
             (listGetOptSetNe ls7 lsNext 6 2 _ hSetN (neOfBlt rfl)).trans h2_7,
             (listGetOptSetNe ls7 lsNext 6 3 _ hSetN (neOfBlt rfl)).trans h3_7,
             (listGetOptSetNe ls7 lsNext 6 4 _ hSetN (neOfBlt rfl)).trans h4_7,
             (listGetOptSetNe ls7 lsNext 6 8 _ hSetN (zNeOfBgt rfl)).trans h8_7,
             (listSetLength ls7 lsNext 6 _ hSetN).trans hLen7⟩,
            (listGetOptSetNe ls7 lsNext 6 5 _ hSetN (neOfBlt rfl)).trans h5_7⟩)

theorem execHasMatchingIndeterminateOk (mod : WModule) (fuel sPtr aid depsPtr : Nat)
    (s : GovRuntimeState) (deps : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hDepsEnd : depsPtr + deps.length * 8 ≤ govMemPageBytes)
    (hDeps : memHasNatList mem depsPtr deps)
    (hFuel : s.pending.length + maxInnerDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length] ++ fnHasMatchingIndeterminate.locals.map wValDefault, mem := mem }
        fnHasMatchingIndeterminate.body)
      (cond (hasMatchingIndeterminate aid s.stageEpoch deps s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTy := hReady.1
  have hNLE := hReady.2.2.2.2.2.2.2.2.1
  have hEpLt := loadU64LELt hEpL
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 40 65536 |>.mp rfl)
  have h2_64 : 2 < u64Mod := ltU64 2 rfl
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 4, .localGet 0, .i64Load offStageEpoch, .localSet 7] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 4, .localGet 0, .i64Load offStageEpoch, .localSet 7] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ ([.localSet 4] ++
        ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ [.localSet 7]))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 4 (.i32 s.pending.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    exact execLocalSet mod fuel 7 (.i64 s.stageEpoch) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 4, .localGet 0, .i64Load offStageEpoch, .localSet 7] ++
       (wasmForLoop 5 4 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid && natEq (stageTag p.stage) 2 && natEq p.stageEpoch s.stageEpoch && natListEq p.deps deps
    | none => false
  have hSpec : (hasMatchingIndeterminate aid s.stageEpoch deps s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasMatchingIndeterminate aid s.stageEpoch deps s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasMatchingIndeterminateSpec aid s.stageEpoch deps s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  have hFuel' : s.pending.length + 1 + (maxInnerDeps + 2) ≤ fuel := by
    rw [Nat.add_assoc s.pending.length 1 (maxInnerDeps + 2),
        Nat.add_comm 1 (maxInnerDeps + 2), Nat.add_assoc maxInnerDeps 2 1,
        ← Nat.add_assoc]
    exact hFuel
  exact execAnyLoopK mod fuel 5 4 s.pending.length (maxInnerDeps + 2) _
    [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch]
    [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧
      listGetOpt ls 2 = some (.i32 depsPtr) ∧ listGetOpt ls 3 = some (.i32 deps.length) ∧ listGetOpt ls 7 = some (.i64 s.stageEpoch) ∧ ls.length = 8)
    pred (hasMatchingIndeterminate aid s.stageEpoch deps s.pending) hLen32 hFuel' rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, h2, h3, h7, hLen8⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      rcases memHasPendingListGet hPA hG with ⟨hPDepsLe, hPId, hPEp, hPSt, _, hPDL, hPDA⟩
      have hPIdLt := loadU64LELt hPId
      have hPEpLt := loadU64LELt hPEp
      have hPStLt := loadU64LELt hPSt
      have hPDL32 : p.deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPDepsLe (natBleTrueIff _ _ |>.mp rfl))
      let ep := sPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change sPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      have hEpArrEnd : ep + 40 + p.deps.length * 8 ≤ govMemPageBytes :=
        Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hPDepsLe) 40)
              (natBleTrueIff _ _ |>.mp rfl)) ep) hEntryEnd
      have hEpArr32 : ep + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEpArrEnd)
      obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls 6 (.i32 ep) (hLen8 ▸ (@natBltTrueIff 6 8).mp rfl)
      have h0_6 := (listGetOptSetNe ls ls6 6 0 _ hSet6 (neOfBlt rfl)).trans h0
      have h1_6 := (listGetOptSetNe ls ls6 6 1 _ hSet6 (neOfBlt rfl)).trans h1
      have h2_6 := (listGetOptSetNe ls ls6 6 2 _ hSet6 (neOfBlt rfl)).trans h2
      have h3_6 := (listGetOptSetNe ls ls6 6 3 _ hSet6 (neOfBlt rfl)).trans h3
      have h4_6 := (listGetOptSetNe ls ls6 6 4 _ hSet6 (neOfBlt rfl)).trans hLim
      have h5_6 := (listGetOptSetNe ls ls6 6 5 _ hSet6 (neOfBlt rfl)).trans hIdx
      have h6_6 := listGetOptSetSelf ls ls6 6 _ hSet6
      have h7_6 := (listGetOptSetNe ls ls6 6 7 _ hSet6 (zNeOfBgt rfl)).trans h7
      have hLen6 := (listSetLength ls ls6 6 _ hSet6).trans hLen8
      let hdr :=
        natEq p.attemptId aid && natEq (stageTag p.stage) 2 && natEq p.stageEpoch s.stageEpoch
      have hHead : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
              .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And ] =
          .normal { stack := [.i32 (cond hdr 1 0)], locals := ls6, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
              .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 5] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 6] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++
            ([.localGet 6] ++ ([.i64Load 16] ++ ([.i64Const 2] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 6] ++ ([.i64Load 8] ++ ([.localGet 7] ++ ([.i64Eq] ++ [.i32And]))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 6 (.i32 ep) [] ls ls6 mem hSet6]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hPId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_6]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hPIdLt hAid]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 6 _ h6_6]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep (stageTag p.stage) _ _ _ hEp32 hPSt]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 2 _ h2_64]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (stageTag p.stage) 2 _ _ _ hPStLt h2_64]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls6 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 6 _ h6_6]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep p.stageEpoch _ _ _ hEp32 hPEp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 7 _ h7_6]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.stageEpoch s.stageEpoch _ _ _ hPEpLt hEpLt]; dsimp only
        exact execI32AndBool mod f _ _ [] ls6 mem
      have hPredEq : pred i = (hdr && natListEq p.deps deps) := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      cases hHdr : hdr with
      | false =>
        have hPf : pred i = false := by rw [hPredEq, hHdr]; rfl
        refine ⟨(fun hT => by rw [hPf] at hT; cases hT), fun _ => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls6 5 (.i32 (i + 1)) (hLen6 ▸ (@natBltTrueIff 5 8).mp rfl)
        refine ⟨ls6, ?_, h5_6, h4_6, lsNext, hSetN,
          ⟨(listGetOptSetNe ls6 lsNext 5 0 _ hSetN (neOfBlt rfl)).trans h0_6,
           (listGetOptSetNe ls6 lsNext 5 1 _ hSetN (neOfBlt rfl)).trans h1_6,
           (listGetOptSetNe ls6 lsNext 5 2 _ hSetN (neOfBlt rfl)).trans h2_6,
           (listGetOptSetNe ls6 lsNext 5 3 _ hSetN (neOfBlt rfl)).trans h3_6,
           (listGetOptSetNe ls6 lsNext 5 7 _ hSetN (zNeOfBgt rfl)).trans h7_6,
           (listSetLength ls6 lsNext 5 _ hSetN).trans hLen6⟩,
          (listGetOptSetNe ls6 lsNext 5 4 _ hSetN (neOfBlt rfl)).trans h4_6⟩
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
              .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And,
              .ifElse .empty _ [] ] : List WInstr) =
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
              .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And ] ++
            [.ifElse .empty _ []] from rfl]
        rw [execInstrsAppend, hHead]; dsimp only
        rw [hHdr]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls6 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
      | true =>
        cases f with
        | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ f' =>
          have hFN : p.deps.length + 1 ≤ f' :=
            Nat.le_trans (Nat.add_le_add_right hPDepsLe 1) (Nat.le_of_succ_le_succ hf)
          have hCallN := execNatListEqOk mod f' (ep + 40) depsPtr p.deps deps mem hEpArrEnd hDepsEnd hPDA hDeps hFN
          have hThen : execInstrs mod (f' + 1) { stack := [], locals := ls6, mem := mem }
                [ .localGet 6, .i32Const 40, .i32Add, .localGet 6, .i64Load 32, .i32WrapI64,
                  .localGet 2, .localGet 3, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] =
              cond (natListEq p.deps deps)
                (.ret { stack := [.i32 1], locals := ls6, mem := mem })
                (.normal { stack := [], locals := ls6, mem := mem }) := by
            rw [show ([ .localGet 6, .i32Const 40, .i32Add, .localGet 6, .i64Load 32, .i32WrapI64,
                  .localGet 2, .localGet 3, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
                [.localGet 6] ++ ([.i32Const 40] ++ ([.i32Add] ++ ([.localGet 6] ++ ([.i64Load 32] ++
                ([.i32WrapI64] ++ ([.localGet 2] ++ ([.localGet 3] ++ ([.call fnIdxNatListEq] ++
                [.ifElse .empty [.i32Const 1, .ret] []])))))))) from rfl]
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ h6_6]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f' + 1) 40 _ h40_32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f' + 1) ep 40 _ _ _ hEp32 h40_32 hEpArr32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ h6_6]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f' + 1) 32 ep p.deps.length _ _ _ hEp32 hPDL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) p.deps.length _ _ _ hPDL32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 2 _ h2_6]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ h3_6]; dsimp only
            rw [execInstrsAppend, execCallI32_4i hNLE (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ _ _ _ _ hCallN]; dsimp only
            exact execIfElseRet1 mod (f' + 1) (natListEq p.deps deps) [] ls6 mem
          have hFullStep : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
                  .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And,
                  .ifElse .empty
                    [ .localGet 6, .i32Const 40, .i32Add, .localGet 6, .i64Load 32, .i32WrapI64,
                      .localGet 2, .localGet 3, .call fnIdxNatListEq, .ifElse .empty [.i32Const 1, .ret] [] ]
                    [] ] =
              cond (natListEq p.deps deps)
                (.ret { stack := [.i32 1], locals := ls6, mem := mem })
                (.normal { stack := [], locals := ls6, mem := mem }) := by
            rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
                  .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And,
                  .ifElse .empty _ [] ] : List WInstr) =
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 5, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 6,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 6, .i64Load 16, .i64Const 2, .i64Eq, .i32And,
                  .localGet 6, .i64Load 8, .localGet 7, .i64Eq, .i32And ] ++
                [.ifElse .empty _ []] from rfl]
            rw [execInstrsAppend, hHead]; dsimp only
            rw [hHdr]; dsimp only [cond]
            rw [execIfElseTrue mod (f' + 1) 1 [] ls6 mem .empty _ [] (condBoolNeZero rfl), hThen]; cases natListEq p.deps deps <;> rfl
          have hP' : pred i = natListEq p.deps deps := by rw [hPredEq, hHdr]; rfl
          refine ⟨fun hT => ⟨ls6, by rw [hP'] at hT; rw [hFullStep, hT]; rfl⟩, fun hF => ?_⟩
          obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls6 5 (.i32 (i + 1)) (hLen6 ▸ (@natBltTrueIff 5 8).mp rfl)
          exact ⟨ls6, by rw [hP'] at hF; rw [hFullStep, hF]; rfl, h5_6, h4_6, lsNext, hSetN,
            ⟨(listGetOptSetNe ls6 lsNext 5 0 _ hSetN (neOfBlt rfl)).trans h0_6,
             (listGetOptSetNe ls6 lsNext 5 1 _ hSetN (neOfBlt rfl)).trans h1_6,
             (listGetOptSetNe ls6 lsNext 5 2 _ hSetN (neOfBlt rfl)).trans h2_6,
             (listGetOptSetNe ls6 lsNext 5 3 _ hSetN (neOfBlt rfl)).trans h3_6,
             (listGetOptSetNe ls6 lsNext 5 7 _ hSetN (zNeOfBgt rfl)).trans h7_6,
             (listSetLength ls6 lsNext 5 _ hSetN).trans hLen6⟩,
            (listGetOptSetNe ls6 lsNext 5 4 _ hSetN (neOfBlt rfl)).trans h4_6⟩)

theorem execIsCleanStateOk (mod : WModule) (fuel sPtr : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hFuel : maxActiveDeps + depFuelBound maxDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr] ++ fnIsCleanState.locals.map wValDefault, mem := mem }
        fnIsCleanState.body)
      (cond (isCleanState s) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hEnd := hS.1
    have hALen := hS.2.1
    have hAvT := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAvTLt := loadU64LELt hAvT
    have hTLenLt := loadU64LELt hTL
    have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
    have hOA32 : offActiveDeps < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
    have hALen32 : s.worldFront.activeDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hALen (natBleTrueIff _ _ |>.mp rfl))
    have hAEnd : sPtr + offActiveDeps + s.worldFront.activeDeps.length * 8 ≤ govMemPageBytes :=
      Nat.le_trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hALen) offActiveDeps)
            (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
    have hAA32 : sPtr + offActiveDeps < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
    have hTy := hReady.1
    have hAU := hReady.2.2.2.2.1
    have hAV := hReady.2.2.2.2.2.2.2.1
    have hFAU : s.worldFront.activeDeps.length + maxCleared + 4 ≤ f :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hALen maxCleared) 4)
        (Nat.le_trans (natBleTrueIff 52 954 |>.mp rfl) (Nat.le_of_succ_le_succ hFuel))
    have hFAV : s.worldFront.activeDeps.length + depFuelBound maxDeps + 2 ≤ f :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hALen _) 2) (Nat.le_of_succ_le_succ hFuel)
    have hCallAU := execAllUntaintedDepsOk mod f sPtr (sPtr + offActiveDeps) s s.worldFront.activeDeps mem hReady hS hAEnd hAA hFAU
    have hCallAV := execAllValidDepsOk mod f sPtr (sPtr + offActiveDeps) s s.worldFront.activeDeps mem hReady hS hAEnd hAA hFAV
    have hCleanEq : isCleanState s =
        ((natEq (availTag s.worldFront.availability) 0 && natEq s.worldFront.taintSet.length 0) &&
         allUntaintedDeps s.worldFront s.worldFront.activeDeps &&
         allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps) := by
      unfold isCleanState isCleanWorld
      rw [isFreeAvailEq, natEqZeroLenEmpty]
    rw [hCleanEq]
    change execResIsI32
      (execInstrs mod (f + 1)
        { stack := [], locals := [.i32 sPtr, .i32 0], mem := mem }
        ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 0] ++ ([.i64Eq] ++
         ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Eqz] ++ ([.i32And] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.i64Load offActiveDepsLen] ++ ([.i32WrapI64] ++ ([.localSet 1] ++
         ([.localGet 0] ++ ([.localGet 0] ++ ([.i32Const offActiveDeps] ++ ([.i32Add] ++
         ([.localGet 1] ++ ([.call fnIdxAllUntaintedDeps] ++ ([.i32Eqz] ++
         ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 0] ++ ([.i32Const offActiveDeps] ++ ([.i32Add] ++
         ([.localGet 1] ++ [.call fnIdxAllValidDeps])))))))))))))))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offAvailTag sPtr _ _ _ _ hSP32 hAvT]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 0 _ u64ModPos]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ 0 _ _ _ hAvTLt u64ModPos]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offTaintLen sPtr _ _ _ _ hSP32 hTL]; dsimp only
    rw [execInstrsAppend, execI64Eqz mod (f + 1) _ _ _ mem hTLenLt]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
    cases hC1 : (natEq (availTag s.worldFront.availability) 0 && natEq s.worldFront.taintSet.length 0) with
    | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
    | true =>
      rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f + 1) offActiveDepsLen sPtr _ _ _ _ hSP32 hAL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod (f + 1) _ _ _ _ hALen32]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f + 1) 1 (.i32 s.worldFront.activeDeps.length) [] _ _ mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f + 1) offActiveDeps _ hOA32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f + 1) sPtr offActiveDeps _ _ _ hSP32 hOA32 hAA32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_3i hAU (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallAU]; dsimp only
      rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
      rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
      cases hC2 : allUntaintedDeps s.worldFront s.worldFront.activeDeps with
      | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
      | true =>
        rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
        rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI32Const mod (f + 1) offActiveDeps _ hOA32]; dsimp only
        rw [execInstrsAppend, execI32Add mod (f + 1) sPtr offActiveDeps _ _ _ hSP32 hOA32 hAA32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
        rw [execCallI32_3i hAV (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallAV]
        exact ⟨_, Or.inl rfl⟩

theorem execV5FenceEnabledOk (mod : WModule) (fuel sPtr : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hFuel : maxActiveDeps + depFuelBound maxDeps + 4 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr], mem := mem }
        fnV5FenceEnabled.body)
      (cond (v5FenceEnabled s) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hEnd := hS.1
    have hClkL := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSuspL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVuL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBrTL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
    have h1_64 : 1 < u64Mod := ltU64 1 rfl
    have hCall := execIsCleanStateOk mod f sPtr s mem hReady hS (Nat.le_of_succ_le_succ hFuel)
    have hV5Eq : v5FenceEnabled s =
        (isCleanState s && natEq (boolToU64 s.execNorm.suspendedByBrake) 0 &&
         !(natEq (brakeTag s.brake.status) 1) && Nat.blt s.clock s.execNorm.validUntil) := by
      unfold v5FenceEnabled isCleanState
      rw [natEqZeroBoolToU64, ← notIsActiveBrakeEq]
    rw [hV5Eq]
    change execResIsI32
      (execInstrs mod (f + 1) { stack := [], locals := [.i32 sPtr], mem := mem }
        ([.localGet 0] ++ ([.call fnIdxIsCleanState] ++
         ([.localGet 0] ++ ([.i64Load offSuspended] ++ ([.i64Eqz] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offBrakeTag] ++ ([.i64Const 1] ++ ([.i64Ne] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offClock] ++ ([.localGet 0] ++ ([.i64Load offValidUntil] ++
         ([.i64LtU] ++ [.i32And]))))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execCallI32_i hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hReady.1]; rfl) rfl rfl f _ _ _ _ _ _ hCall]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offSuspended sPtr _ _ _ _ hSP32 hSuspL]; dsimp only
    rw [execInstrsAppend, execI64Eqz mod (f + 1) _ _ _ mem (loadU64LELt hSuspL)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offBrakeTag sPtr _ _ _ _ hSP32 hBrTL]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 1 _ h1_64]; dsimp only
    rw [execInstrsAppend, execI64Ne mod (f + 1) _ 1 _ _ mem (loadU64LELt hBrTL) h1_64]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offClock sPtr _ _ _ _ hSP32 hClkL]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offValidUntil sPtr _ _ _ _ hSP32 hVuL]; dsimp only
    rw [execInstrsAppend, execI64LtU mod (f + 1) _ _ _ _ mem (loadU64LELt hClkL) (loadU64LELt hVuL)]; dsimp only
    rw [execI32AndBool mod (f + 1) _ _ [] _ mem]
    exact ⟨_, Or.inl rfl⟩

theorem execDispatchAuthorizedOk (mod : WModule) (fuel sPtr aid depsPtr : Nat)
    (s : GovRuntimeState) (deps : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hDepsLen : deps.length ≤ maxActiveDeps)
    (hDepsEnd : depsPtr + deps.length * 8 ≤ govMemPageBytes)
    (hDeps : memHasNatList mem depsPtr deps)
    (hFuel : maxActiveDeps + depFuelBound maxDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length], mem := mem }
        fnDispatchAuthorized.body)
      (cond (dispatchAuthorized s aid deps) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hEnd := hS.1
    have hALen := hS.2.1
    have hClkL := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAvT := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAvA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSuspL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVuL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBrTL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
    have hOA32 : offActiveDeps < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
    have hALen32 : s.worldFront.activeDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hALen (natBleTrueIff _ _ |>.mp rfl))
    have hAEnd : sPtr + offActiveDeps + s.worldFront.activeDeps.length * 8 ≤ govMemPageBytes :=
      Nat.le_trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hALen) offActiveDeps)
            (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
    have hAA32 : sPtr + offActiveDeps < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
    have h1_64 : 1 < u64Mod := ltU64 1 rfl
    have hAV := hReady.2.2.2.2.2.2.2.1
    have hTy := hReady.1
    have hFA1 : s.worldFront.activeDeps.length + depFuelBound maxDeps + 2 ≤ f :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hALen _) 2) (Nat.le_of_succ_le_succ hFuel)
    have hFA2 : deps.length + depFuelBound maxDeps + 2 ≤ f :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hDepsLen _) 2) (Nat.le_of_succ_le_succ hFuel)
    have hCallA := execAllValidDepsOk mod f sPtr (sPtr + offActiveDeps) s s.worldFront.activeDeps mem hReady hS hAEnd hAA hFA1
    have hCallD := execAllValidDepsOk mod f sPtr depsPtr s deps mem hReady hS hDepsEnd hDeps hFA2
    let hdr :=
      natEq (availTag s.worldFront.availability) 1 &&
      natEq (availAid s.worldFront.availability) aid &&
      natEq s.worldFront.taintSet.length 0 &&
      natEq (boolToU64 s.execNorm.suspendedByBrake) 0 &&
      !(natEq (brakeTag s.brake.status) 1) &&
      Nat.blt s.clock s.execNorm.validUntil
    have hDAEq : dispatchAuthorized s aid deps =
        (hdr && allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps &&
         allValidDeps s.depRegistry s.worldFront deps) := by
      unfold dispatchAuthorized
      rw [isLockedByAvailEq, ← natEqZeroLenEmpty]
      dsimp only [hdr]
      rw [natEqZeroBoolToU64, ← notIsActiveBrakeEq]
      have hG1 : ∀ p d e f g h : Bool, (p && d && e && f && g && h) = (p && (d && e) && (f && g && h)) := by
        intro p d e f g h; cases p <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl
      have hG2 : ∀ p d e f g h : Bool, (p && f && g && h && d && e) = (p && (f && g && h) && (d && e)) := by
        intro p d e f g h; cases p <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl
      have hSw : ∀ p q r : Bool, (p && q && r) = (p && r && q) := fun p q r => by cases p <;> cases q <;> cases r <;> rfl
      rw [hG1, hG2, hSw]
    rw [hDAEq]
    change execResIsI32
      (execInstrs mod (f + 1)
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length], mem := mem }
        ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++
         ([.localGet 0] ++ ([.i64Load offAvailAid] ++ ([.localGet 1] ++ ([.i64Eq] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Eqz] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offSuspended] ++ ([.i64Eqz] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offBrakeTag] ++ ([.i64Const 1] ++ ([.i64Ne] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offClock] ++ ([.localGet 0] ++ ([.i64Load offValidUntil] ++ ([.i64LtU] ++ ([.i32And] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 0] ++ ([.i32Const offActiveDeps] ++ ([.i32Add] ++
         ([.localGet 0] ++ ([.i64Load offActiveDepsLen] ++ ([.i32WrapI64] ++ ([.call fnIdxAllValidDeps] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 2] ++ ([.localGet 3] ++ [.call fnIdxAllValidDeps])))))))))))))))))))))))))))))))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offAvailTag sPtr _ _ _ _ hSP32 hAvT]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 1 _ h1_64]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ 1 _ _ _ (loadU64LELt hAvT) h1_64]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offAvailAid sPtr _ _ _ _ hSP32 hAvA]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ aid _ _ _ (loadU64LELt hAvA) hAid]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offTaintLen sPtr _ _ _ _ hSP32 hTL]; dsimp only
    rw [execInstrsAppend, execI64Eqz mod (f + 1) _ _ _ mem (loadU64LELt hTL)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offSuspended sPtr _ _ _ _ hSP32 hSuspL]; dsimp only
    rw [execInstrsAppend, execI64Eqz mod (f + 1) _ _ _ mem (loadU64LELt hSuspL)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offBrakeTag sPtr _ _ _ _ hSP32 hBrTL]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 1 _ h1_64]; dsimp only
    rw [execInstrsAppend, execI64Ne mod (f + 1) _ 1 _ _ mem (loadU64LELt hBrTL) h1_64]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offClock sPtr _ _ _ _ hSP32 hClkL]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offValidUntil sPtr _ _ _ _ hSP32 hVuL]; dsimp only
    rw [execInstrsAppend, execI64LtU mod (f + 1) _ _ _ _ mem (loadU64LELt hClkL) (loadU64LELt hVuL)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execIfElseRet0 mod (f + 1) (!hdr) [] _ mem]
    cases hH : hdr with
    | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
    | true =>
      rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f + 1) offActiveDeps _ hOA32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f + 1) sPtr offActiveDeps _ _ _ hSP32 hOA32 hAA32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f + 1) offActiveDepsLen sPtr _ _ _ _ hSP32 hAL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod (f + 1) _ _ _ _ hALen32]; dsimp only
      rw [execInstrsAppend, execCallI32_3i hAV (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallA]; dsimp only
      rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
      rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
      cases hA : allValidDeps s.depRegistry s.worldFront s.worldFront.activeDeps with
      | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
      | true =>
        rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
        rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 3 _ rfl]; dsimp only
        rw [execCallI32_3i hAV (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallD]
        exact ⟨_, Or.inl rfl⟩

theorem execHasAuthorizedLocalQueueOk (mod : WModule) (fuel sPtr aid : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hFuel : s.pending.length + maxActiveDeps + depFuelBound maxDeps + 5 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid] ++ fnHasAuthorizedLocalQueue.locals.map wValDefault, mem := mem }
        fnHasAuthorizedLocalQueue.body)
      (cond (hasAuthorizedLocalQueue s aid s.pending) 1 0) mem := by
  have hEnd := hS.1
  have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTy := hReady.1
  have hDAu := hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpLt := loadU64LELt hEpL
  have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
  have hOP32 : offPending < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have hPE32 : pendingEntrySize < u32Mod := ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 40 65536 |>.mp rfl)
  have hBaseEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hPLen) offPending)
          (natBleTrueIff _ _ |>.mp rfl)) sPtr) hEnd
  have hBase32 : sPtr + offPending < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hInit : execInstrs mod fuel { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] =
      .normal { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ ([.localSet 2] ++
        ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ [.localSet 5]))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen sPtr _ _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel s.pending.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 2 (.i32 s.pending.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    exact execLocalSet mod fuel 5 (.i64 s.stageEpoch) [] _ _ mem rfl
  change execResIsI32
    (execInstrs mod fuel
      { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 2, .localGet 0, .i64Load offStageEpoch, .localSet 5] ++
       (wasmForLoop 3 2 _ ++ [.i32Const 0]))) _ _
  rw [execInstrsAppend, hInit]; dsimp only
  let pred : Nat → Bool := fun i =>
    match listGetOpt s.pending i with
    | some p => natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch && dispatchAuthorized s aid p.deps
    | none => false
  have hSpec : (hasAuthorizedLocalQueue s aid s.pending = true ∧ ∃ k, k < s.pending.length ∧ pred k = true) ∨
      (hasAuthorizedLocalQueue s aid s.pending = false ∧ ∀ j, j < s.pending.length → pred j = false) := by
    cases hasAuthorizedLocalQueueSpec s aid s.pending with
    | inl hT => obtain ⟨hEq, k, p, hG, hM⟩ := hT; exact Or.inl ⟨hEq, k, listGetOptLtOfSome hG, by change (match listGetOpt s.pending k with | some x => _ | none => false) = true; rw [hG]; exact hM⟩
    | inr hF =>
      refine Or.inr ⟨hF.1, fun j hj => ?_⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending j hj
      change (match listGetOpt s.pending j with | some x => _ | none => false) = false; rw [hG]; exact hF.2 j p hG
  let sf := maxActiveDeps + depFuelBound maxDeps + 4
  have hFuel' : s.pending.length + 1 + sf ≤ fuel := by
    dsimp only [sf]
    calc s.pending.length + 1 + (maxActiveDeps + depFuelBound maxDeps + 4)
        = s.pending.length + (maxActiveDeps + depFuelBound maxDeps) + 5 := by
          rw [Nat.add_assoc s.pending.length 1 _, Nat.add_comm 1 _, Nat.add_assoc _ 4 1, ← Nat.add_assoc]
      _ = s.pending.length + maxActiveDeps + depFuelBound maxDeps + 5 := by
          rw [← Nat.add_assoc s.pending.length maxActiveDeps (depFuelBound maxDeps)]
      _ ≤ fuel := hFuel
  exact execAnyLoopK mod fuel 3 2 s.pending.length sf _
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch]
    [.i32 sPtr, .i64 aid, .i32 s.pending.length, .i32 0, .i32 0, .i64 s.stageEpoch] mem
    (fun ls => listGetOpt ls 0 = some (.i32 sPtr) ∧ listGetOpt ls 1 = some (.i64 aid) ∧ listGetOpt ls 5 = some (.i64 s.stageEpoch) ∧ ls.length = 6)
    pred (hasAuthorizedLocalQueue s aid s.pending) hLen32 hFuel' rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hSpec
    (fun f i ls hi hf hK _ hIdx hLim => by
      rcases hK with ⟨h0, h1, h5, hLen6⟩
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      rcases memHasPendingListGet hPA hG with ⟨hPDepsLe, hPId, hPEp, hPSt, _, hPDL, hPDA⟩
      have hPIdLt := loadU64LELt hPId
      have hPEpLt := loadU64LELt hPEp
      have hPStLt := loadU64LELt hPSt
      have hPDL32 : p.deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPDepsLe (natBleTrueIff _ _ |>.mp rfl))
      let ep := sPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEntryEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change sPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hi) _) hBaseEnd
      have hi32 : i < u32Mod := Nat.lt_trans hi hLen32
      have hMul32 : i * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) (Nat.le_trans (Nat.le_add_left _ (sPtr + offPending)) hEntryEnd))
      have hEp32 : ep < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEntryEnd)
      have hEpArrEnd : ep + 40 + p.deps.length * 8 ≤ govMemPageBytes :=
        Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hPDepsLe) 40)
              (natBleTrueIff _ _ |>.mp rfl)) ep) hEntryEnd
      have hEpArr32 : ep + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEpArrEnd)
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 ep) (hLen6 ▸ (@natBltTrueIff 4 6).mp rfl)
      have h0_4 := (listGetOptSetNe ls ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0
      have h1_4 := (listGetOptSetNe ls ls4 4 1 _ hSet4 (neOfBlt rfl)).trans h1
      have h2_4 := (listGetOptSetNe ls ls4 4 2 _ hSet4 (neOfBlt rfl)).trans hLim
      have h3_4 := (listGetOptSetNe ls ls4 4 3 _ hSet4 (neOfBlt rfl)).trans hIdx
      have h4_4 := listGetOptSetSelf ls ls4 4 _ hSet4
      have h5_4 := (listGetOptSetNe ls ls4 4 5 _ hSet4 (zNeOfBgt rfl)).trans h5
      have hLen4 := (listSetLength ls ls4 4 _ hSet4).trans hLen6
      let hdr := natEq p.attemptId aid && natEq (stageTag p.stage) 0 && natEq p.stageEpoch s.stageEpoch
      have hHead : execInstrs mod f { stack := [], locals := ls, mem := mem }
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And ] =
          .normal { stack := [.i32 (cond hdr 1 0)], locals := ls4, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And ] : List WInstr) =
            [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 3] ++
            ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 4] ++
            ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++
            ([.localGet 4] ++ ([.i64Load 16] ++ ([.i64Const 0] ++ ([.i64Eq] ++ ([.i32And] ++
            ([.localGet 4] ++ ([.i64Load 8] ++ ([.localGet 5] ++ ([.i64Eq] ++ [.i32And]))))))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ hOP32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offPending _ _ _ hSP32 hOP32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ hPE32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 hPE32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 4 (.i32 ep) [] ls ls4 mem hSet4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hPId)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.attemptId aid _ _ _ hPIdLt hAid]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 16 ep (stageTag p.stage) _ _ _ hEp32 hPSt]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 0 _ u64ModPos]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f (stageTag p.stage) 0 _ _ _ hPStLt u64ModPos]; dsimp only
        rw [execInstrsAppend, execI32AndBool mod f _ _ [] ls4 mem]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4_4]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 8 ep p.stageEpoch _ _ _ hEp32 hPEp]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ h5_4]; dsimp only
        rw [execInstrsAppend, execI64Eq mod f p.stageEpoch s.stageEpoch _ _ _ hPEpLt hEpLt]; dsimp only
        exact execI32AndBool mod f _ _ [] ls4 mem
      have hPredEq : pred i = (hdr && dispatchAuthorized s aid p.deps) := by
        change (match listGetOpt s.pending i with | some x => _ | none => false) = _; rw [hG]
      cases hHdr : hdr with
      | false =>
        have hPf : pred i = false := by rw [hPredEq, hHdr]; rfl
        refine ⟨(fun hT => by rw [hPf] at hT; cases hT), fun _ => ?_⟩
        obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 6).mp rfl)
        refine ⟨ls4, ?_, h3_4, h2_4, lsNext, hSetN,
          ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
           (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
           (listGetOptSetNe ls4 lsNext 3 5 _ hSetN (zNeOfBgt rfl)).trans h5_4,
           (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
          (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩
        rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
              .ifElse .empty _ [] ] : List WInstr) =
            [ .localGet 0, .i32Const offPending, .i32Add,
              .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
              .i64Load 0, .localGet 1, .i64Eq,
              .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
              .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And ] ++
            [.ifElse .empty _ []] from rfl]
        rw [execInstrsAppend, hHead]; dsimp only
        rw [hHdr]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls4 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
      | true =>
        cases f with
        | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ f' =>
          have hPDepsMax : p.deps.length ≤ maxActiveDeps := Nat.le_trans hPDepsLe (natBleTrueIff 8 16 |>.mp rfl)
          have hCallDA := execDispatchAuthorizedOk mod f' sPtr aid (ep + 40) s p.deps mem hReady hS hAid hPDepsMax hEpArrEnd hPDA (Nat.le_of_succ_le_succ hf)
          have hThen : execInstrs mod (f' + 1) { stack := [], locals := ls4, mem := mem }
                [ .localGet 0, .localGet 1, .localGet 4, .i32Const 40, .i32Add,
                  .localGet 4, .i64Load 32, .i32WrapI64,
                  .call fnIdxDispatchAuthorized, .ifElse .empty [.i32Const 1, .ret] [] ] =
              cond (dispatchAuthorized s aid p.deps)
                (.ret { stack := [.i32 1], locals := ls4, mem := mem })
                (.normal { stack := [], locals := ls4, mem := mem }) := by
            rw [show ([ .localGet 0, .localGet 1, .localGet 4, .i32Const 40, .i32Add,
                  .localGet 4, .i64Load 32, .i32WrapI64,
                  .call fnIdxDispatchAuthorized, .ifElse .empty [.i32Const 1, .ret] [] ] : List WInstr) =
                [.localGet 0] ++ ([.localGet 1] ++ ([.localGet 4] ++ ([.i32Const 40] ++ ([.i32Add] ++
                ([.localGet 4] ++ ([.i64Load 32] ++ ([.i32WrapI64] ++
                ([.call fnIdxDispatchAuthorized] ++ [.ifElse .empty [.i32Const 1, .ret] []])))))))) from rfl]
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 0 _ h0_4]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ h1_4]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 4 _ h4_4]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f' + 1) 40 _ h40_32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f' + 1) ep 40 _ _ _ hEp32 h40_32 hEpArr32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f' + 1) 4 _ h4_4]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f' + 1) 32 ep p.deps.length _ _ _ hEp32 hPDL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 mod (f' + 1) p.deps.length _ _ _ hPDL32]; dsimp only
            rw [execInstrsAppend, execCallI32_i_l_2i hDAu (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ _ _ _ _ hCallDA]; dsimp only
            exact execIfElseRet1 mod (f' + 1) (dispatchAuthorized s aid p.deps) [] ls4 mem
          have hFullStep : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
                  .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
                  .ifElse .empty
                    [ .localGet 0, .localGet 1, .localGet 4, .i32Const 40, .i32Add,
                      .localGet 4, .i64Load 32, .i32WrapI64,
                      .call fnIdxDispatchAuthorized, .ifElse .empty [.i32Const 1, .ret] [] ]
                    [] ] =
              cond (dispatchAuthorized s aid p.deps)
                (.ret { stack := [.i32 1], locals := ls4, mem := mem })
                (.normal { stack := [], locals := ls4, mem := mem }) := by
            rw [show ([ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
                  .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And,
                  .ifElse .empty _ [] ] : List WInstr) =
                [ .localGet 0, .i32Const offPending, .i32Add,
                  .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 4,
                  .i64Load 0, .localGet 1, .i64Eq,
                  .localGet 4, .i64Load 16, .i64Const 0, .i64Eq, .i32And,
                  .localGet 4, .i64Load 8, .localGet 5, .i64Eq, .i32And ] ++
                [.ifElse .empty _ []] from rfl]
            rw [execInstrsAppend, hHead]; dsimp only
            rw [hHdr]; dsimp only [cond]
            rw [execIfElseTrue mod (f' + 1) 1 [] ls4 mem .empty _ [] (condBoolNeZero rfl), hThen]; cases dispatchAuthorized s aid p.deps <;> rfl
          have hP' : pred i = dispatchAuthorized s aid p.deps := by rw [hPredEq, hHdr]; rfl
          refine ⟨fun hT => ⟨ls4, by rw [hP'] at hT; rw [hFullStep, hT]; rfl⟩, fun hF => ?_⟩
          obtain ⟨lsNext, hSetN, _⟩ := listSetSomeOfLt ls4 3 (.i32 (i + 1)) (hLen4 ▸ (@natBltTrueIff 3 6).mp rfl)
          exact ⟨ls4, by rw [hP'] at hF; rw [hFullStep, hF]; rfl, h3_4, h2_4, lsNext, hSetN,
            ⟨(listGetOptSetNe ls4 lsNext 3 0 _ hSetN (neOfBlt rfl)).trans h0_4,
             (listGetOptSetNe ls4 lsNext 3 1 _ hSetN (neOfBlt rfl)).trans h1_4,
             (listGetOptSetNe ls4 lsNext 3 5 _ hSetN (zNeOfBgt rfl)).trans h5_4,
             (listSetLength ls4 lsNext 3 _ hSetN).trans hLen4⟩,
            (listGetOptSetNe ls4 lsNext 3 2 _ hSetN (neOfBlt rfl)).trans h2_4⟩)

theorem execRegisterEligibleOk (mod : WModule) (fuel sPtr depId upsPtr : Nat)
    (s : GovRuntimeState) (ups : List Nat) (auth : Bool) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hDepId : depId < u64Mod)
    (hUpsEnd : upsPtr + ups.length * 8 ≤ govMemPageBytes)
    (hUps : memHasNatList mem upsPtr ups)
    (hFuel : ups.length + depFuelBound maxDeps + 3 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 depId, .i32 upsPtr, .i32 ups.length, .i64 (boolToU64 auth)], mem := mem }
        fnRegisterEligible.body)
      (cond (registerEligible s depId ups auth) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hTy := hReady.1
    have hIT := hReady.2.2.2.1
    have hHD := hReady.2.2.2.2.2.1
    have hAV := hReady.2.2.2.2.2.2.2.1
    have hDLen := hS.2.2.2.2.2.2.2.2.2.1
    have hFHD : s.depRegistry.length + 1 ≤ f :=
      Nat.le_trans (Nat.add_le_add_right hDLen 1)
        (Nat.le_trans (natBleTrueIff 17 938 |>.mp rfl)
          (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (depFuelBound maxDeps) ups.length) 2)
            (Nat.le_of_succ_le_succ hFuel)))
    have hFIT : maxCleared + 2 ≤ f :=
      Nat.le_trans (natBleTrueIff 34 936 |>.mp rfl)
        (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hFuel)))
    have hFAV : ups.length + depFuelBound maxDeps + 2 ≤ f := Nat.le_of_succ_le_succ hFuel
    have hAuthLt : boolToU64 auth < u64Mod := by cases auth <;> exact ltU64 _ rfl
    have hCallHD := execHasDepIdOk mod f sPtr depId s mem hS hDepId hFHD
    have hCallIT := execIsTaintedDepOk mod f sPtr depId s mem hReady hS hDepId hFIT
    have hCallAV := execAllValidDepsOk mod f sPtr upsPtr s ups mem hReady hS hUpsEnd hUps hFAV
    unfold registerEligible
    change execResIsI32
      (execInstrs mod (f + 1)
        { stack := [], locals := [.i32 sPtr, .i64 depId, .i32 upsPtr, .i32 ups.length, .i64 (boolToU64 auth)], mem := mem }
        ([.localGet 4] ++ ([.i64Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 1] ++ ([.call fnIdxHasDepId] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 1] ++ ([.call fnIdxIsTaintedDep] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 2] ++ ([.localGet 3] ++ [.call fnIdxAllValidDeps]))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Eqz mod (f + 1) (boolToU64 auth) [] _ mem hAuthLt]; dsimp only
    rw [natEqZeroBoolToU64]
    rw [execInstrsAppend, execIfElseRet0 mod (f + 1) (!auth) [] _ mem]
    cases hA : auth with
    | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
    | true =>
      rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
      rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l hHD (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ hCallHD]; dsimp only
      rw [execInstrsAppend, execIfElseRet0 mod (f + 1) (hasDepId depId s.depRegistry) [] _ mem]
      cases hH : hasDepId depId s.depRegistry with
      | true => exact ⟨_, Or.inr rfl⟩
      | false =>
        dsimp only [cond, Bool.not_false, Bool.true_and]
        rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallI32_i_l hIT (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ hCallIT]; dsimp only
        rw [execInstrsAppend, execIfElseRet0 mod (f + 1) (isTaintedDep s.worldFront depId) [] _ mem]
        cases hT : isTaintedDep s.worldFront depId with
        | true => exact ⟨_, Or.inr rfl⟩
        | false =>
          dsimp only [cond, Bool.not_false, Bool.true_and]
          rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f + 1) 3 _ rfl]; dsimp only
          rw [execCallI32_3i hAV (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallAV]
          exact ⟨_, Or.inl rfl⟩

theorem execConfirmEligibleOk (mod : WModule) (fuel sPtr aid depsPtr tokPtr : Nat)
    (s : GovRuntimeState) (deps : List Nat) (tok : ReceiptToken) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hS : memHasGovState mem sPtr s)
    (hAid : aid < u64Mod)
    (hDepsLen : deps.length ≤ maxInnerDeps)
    (hDepsEnd : depsPtr + deps.length * 8 ≤ govMemPageBytes)
    (hDeps : memHasNatList mem depsPtr deps)
    (hTokEnd : tokPtr + receiptEntrySize ≤ govMemPageBytes)
    (hTok : memHasReceipt mem tokPtr tok)
    (hFuel : maxReceipts + maxPending + maxInnerDeps + depFuelBound maxDeps + 4 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 tokPtr], mem := mem }
        fnConfirmEligible.body)
      (cond (confirmEligible s aid deps tok) 1 0) mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hTy := hReady.1
    have hAV := hReady.2.2.2.2.2.2.2.1
    have hNLE := hReady.2.2.2.2.2.2.2.2.1
    have hHCR := hReady.2.2.2.2.2.2.2.2.2.2.2.1
    have hHMC := hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hEnd := hS.1
    have hRLen := hS.2.2.2.2.2.2.2.2.2.2.1
    have hPLen := hS.2.2.2.2.2.2.2.2.2.2.2.1
    have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAvT := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAvA := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSP32 : sPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hEnd)
    have hTP32 : tokPtr < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hTokEnd)
    have h40_32 : 40 < u32Mod := ltU32OfLeGovPage (natBleTrueIff 40 65536 |>.mp rfl)
    have h1_64 : 1 < u64Mod := ltU64 1 rfl
    rcases hTok with ⟨hTDepsLe, hTId, hTEp, hTFs, hTAtt, hTDL, hTDA⟩
    have hTDepsEnd : tokPtr + 40 + tok.tokenDeps.length * 8 ≤ govMemPageBytes :=
      Nat.le_trans (by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hTDepsLe) 40)
            (natBleTrueIff _ _ |>.mp rfl)) tokPtr) hTokEnd
    have hTArr32 : tokPtr + 40 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_add_right _ _) hTDepsEnd)
    have hTDL32 : tok.tokenDeps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hTDepsLe (natBleTrueIff _ _ |>.mp rfl))
    have hTokRec : memHasReceipt mem tokPtr tok := ⟨hTDepsLe, hTId, hTEp, hTFs, hTAtt, hTDL, hTDA⟩
    have hF : maxReceipts + maxPending + maxInnerDeps + depFuelBound maxDeps + 3 ≤ f := Nat.le_of_succ_le_succ hFuel
    have hFN : tok.tokenDeps.length + 1 ≤ f := Nat.le_trans (Nat.add_le_add_right hTDepsLe 1) (Nat.le_trans (natBleTrueIff 9 979 |>.mp rfl) hF)
    have hFR : s.consumedReceipts.length + maxInnerDeps + 3 ≤ f := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hRLen _) 3) (Nat.le_trans (natBleTrueIff 27 979 |>.mp rfl) hF)
    have hFAV : deps.length + depFuelBound maxDeps + 2 ≤ f := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hDepsLen _) 2) (Nat.le_trans (natBleTrueIff 946 979 |>.mp rfl) hF)
    have hFM : s.pending.length + maxInnerDeps + 3 ≤ f := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hPLen _) 3) (Nat.le_trans (natBleTrueIff 27 979 |>.mp rfl) hF)
    have hCallN := execNatListEqOk mod f (tokPtr + 40) depsPtr tok.tokenDeps deps mem hTDepsEnd hDepsEnd hTDA hDeps hFN
    have hCallR := execHasConsumedReceiptOk mod f sPtr tokPtr s tok mem hReady hS hTokEnd hTokRec hFR
    have hCallAV := execAllValidDepsOk mod f sPtr depsPtr s deps mem hReady hS hDepsEnd hDeps hFAV
    have hCallM := execHasMatchingConfirmOk mod f sPtr aid tok.tokenFenceSeq depsPtr s deps mem hReady hS hAid (loadU64LELt hTFs) hDepsEnd hDeps hFM
    let hdr :=
      natEq (boolToU64 tok.attestedOk) 1 &&
      natEq tok.tokenAttemptId aid &&
      natEq tok.tokenEpoch s.stageEpoch &&
      natEq (availTag s.worldFront.availability) 1 &&
      natEq (availAid s.worldFront.availability) aid
    have hCEEq : confirmEligible s aid deps tok =
        (hdr && natListEq tok.tokenDeps deps && !(hasConsumedReceipt tok s.consumedReceipts) &&
         allValidDeps s.depRegistry s.worldFront deps &&
         hasMatchingConfirm aid s.stageEpoch tok.tokenFenceSeq deps s.pending) := by
      unfold confirmEligible
      rw [isLockedByAvailEq, natBeqEqNatEq, natBeqEqNatEq]
      have hAttEq : natEq (boolToU64 tok.attestedOk) 1 = tok.attestedOk := by cases tok.attestedOk <;> rfl
      dsimp only [hdr]; rw [hAttEq]
      have hCE_swap : ∀ a b c d e f g h : Bool, (a && b && c && d && e && (f && g) && h) = (a && b && c && f && g && d && e && h) := by
        intro a b c d e f g h
        have h1 : ∀ p q r s : Bool, (p && q && r && s) = (p && r && q && s) := fun p q r s => by cases p <;> cases q <;> cases r <;> cases s <;> rfl
        have h2 : ∀ p d e f g : Bool, (p && d && e && (f && g)) = (p && (d && e) && (f && g)) := fun p d e f g => by cases p <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
        have h3 : ∀ p d e f g : Bool, (p && f && g && d && e) = (p && (f && g) && (d && e)) := fun p d e f g => by cases p <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
        rw [h2 (a && b && c) d e f g, h3 (a && b && c) d e f g, h1 (a && b && c) (d && e) (f && g) h]
      exact congrArg (fun x => x && hasMatchingConfirm aid s.stageEpoch tok.tokenFenceSeq deps s.pending)
        (hCE_swap tok.attestedOk (natEq tok.tokenAttemptId aid) (natEq tok.tokenEpoch s.stageEpoch)
          (natListEq tok.tokenDeps deps) (!(hasConsumedReceipt tok s.consumedReceipts))
          (natEq (availTag s.worldFront.availability) 1) (natEq (availAid s.worldFront.availability) aid)
          (allValidDeps s.depRegistry s.worldFront deps))
    rw [hCEEq]
    change execResIsI32
      (execInstrs mod (f + 1)
        { stack := [], locals := [.i32 sPtr, .i64 aid, .i32 depsPtr, .i32 deps.length, .i32 tokPtr], mem := mem }
        ([.localGet 4] ++ ([.i64Load 24] ++ ([.i64Const 1] ++ ([.i64Eq] ++
         ([.localGet 4] ++ ([.i64Load 0] ++ ([.localGet 1] ++ ([.i64Eq] ++ ([.i32And] ++
         ([.localGet 4] ++ ([.i64Load 8] ++ ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ ([.i64Eq] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++ ([.i32And] ++
         ([.localGet 0] ++ ([.i64Load offAvailAid] ++ ([.localGet 1] ++ ([.i64Eq] ++ ([.i32And] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 4] ++ ([.i32Const 40] ++ ([.i32Add] ++ ([.localGet 4] ++ ([.i64Load 32] ++ ([.i32WrapI64] ++
         ([.localGet 2] ++ ([.localGet 3] ++ ([.call fnIdxNatListEq] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 4] ++ ([.call fnIdxHasConsumedReceipt] ++
         ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 2] ++ ([.localGet 3] ++ ([.call fnIdxAllValidDeps] ++
         ([.i32Eqz] ++ ([.ifElse .empty [.i32Const 0, .ret] []] ++
         ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 4] ++ ([.i64Load 16] ++
         ([.localGet 2] ++ ([.localGet 3] ++ [.call fnIdxHasMatchingConfirm]))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ _
    rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) 24 tokPtr _ _ _ _ hTP32 hTAtt]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 1 _ h1_64]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ 1 _ _ _ (loadU64LELt hTAtt) h1_64]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) 0 tokPtr _ _ _ _ hTP32 (by rw [Nat.add_zero]; exact hTId)]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ aid _ _ _ (loadU64LELt hTId) hAid]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) 8 tokPtr _ _ _ _ hTP32 hTEp]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offStageEpoch sPtr _ _ _ _ hSP32 hEpL]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ _ _ _ _ (loadU64LELt hTEp) (loadU64LELt hEpL)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offAvailTag sPtr _ _ _ _ hSP32 hAvT]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f + 1) 1 _ h1_64]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ 1 _ _ _ (loadU64LELt hAvT) h1_64]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f + 1) offAvailAid sPtr _ _ _ _ hSP32 hAvA]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Eq mod (f + 1) _ aid _ _ _ (loadU64LELt hAvA) hAid]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod (f + 1) _ _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
    rw [execInstrsAppend, execIfElseRet0 mod (f + 1) (!hdr) [] _ mem]
    cases hH : hdr with
    | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
    | true =>
      rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
      rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f + 1) 40 _ h40_32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f + 1) tokPtr 40 _ _ _ hTP32 h40_32 hTArr32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f + 1) 32 tokPtr _ _ _ _ hTP32 hTDL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod (f + 1) _ _ _ _ hTDL32]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f + 1) 3 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_4i hNLE (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ _ hCallN]; dsimp only
      rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
      rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
      cases hN : natListEq tok.tokenDeps deps with
      | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
      | true =>
        rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
        rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallI32_2i hHCR (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ hCallR]; dsimp only
        rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
        cases hR : hasConsumedReceipt tok s.consumedReceipts with
        | true => exact ⟨_, Or.inr rfl⟩
        | false =>
          dsimp only [cond, Bool.not_false, Bool.true_and]
          rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod (f + 1) 3 _ rfl]; dsimp only
          rw [execInstrsAppend, execCallI32_3i hAV (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ hCallAV]; dsimp only
          rw [execInstrsAppend, execI32EqzBool mod (f + 1) _ [] _ mem]; dsimp only
          rw [execInstrsAppend, execIfElseRet0 mod (f + 1) _ [] _ mem]
          cases hAVd : allValidDeps s.depRegistry s.worldFront deps with
          | false => rw [Bool.not_false]; exact ⟨_, Or.inr rfl⟩
          | true =>
            rw [Bool.not_true]; dsimp only [cond, Bool.true_and]
            rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f + 1) 1 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f + 1) 4 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Load mod (f + 1) 16 tokPtr _ _ _ _ hTP32 hTFs]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f + 1) 3 _ rfl]; dsimp only
            rw [execCallI32_i_l_l_2i hHMC (by rw [hTy]; rfl) rfl rfl f _ _ _ _ _ _ _ _ _ _ hCallM]
            exact ⟨_, Or.inl rfl⟩

end Dao.Alignment.Runtime.GovExecWasmCore
