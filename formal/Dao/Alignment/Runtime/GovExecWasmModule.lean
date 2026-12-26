import Dao.Alignment.Runtime.GovExecWasmCore

set_option autoImplicit false
set_option genInjectivity false

/-!
# Verified WASM governance stepper module

**Main theorem.** `verifiedGovExecWasm_refines_govStepExec`: Executing the compiled WASM governance stepper over valid linear-memory encodings refines the executable governance stepper.

**Proved inside this model :**
1. Complete WASM 1.0 module `verifiedGovExecWasmModule` (`verifiedGovExecWasmBytes`) exporting
   `memory` (1 page = 65536 B), `dep_valid`, `is_clean_state`, `v5_fence_enabled`,
   `register_eligible`, `confirm_eligible`, `validate_inputs`, and `gov_step_exec_bin`
   covering **ALL 21 `GovAction` constructors**.
2. Structural & codec theorems:
   - `verifiedGovExecWasm_zero_imports`
   - `verifiedGovExecWasm_zero_floats`
   - `verifiedGovExecWasm_roundtrip`
3. Operational refinement & safety theorems:
   - `verifiedGovExecWasm_overflow_fails_closed`
   - `verifiedGovExecWasm_refines_govStepExec`
   - `verifiedGovExecWasm_clockPumpingImmunity`
   - `verifiedGovExecWasm_humanSovereigntyBoundary`

**External assumptions & scope:**
Bounded linear-memory ABI (explicit fail-closed return code `0` with zero memory writes on any
capacity overflow, invalid tag/bool, overlap, OOB pointer, or u64 overflow); host WASM runtime
(Node/V8), OS, CPU, and separate Rust/Python binaries lie outside Lean's TCB.

**Contract:** strict `Init`-only; zero `Mathlib`, zero `IO`, zero `UInt64`, zero `deriving`,
zero `omega`/`simp`, no `sorry`.
-/

namespace Dao.Alignment.Runtime.GovExecWasmModule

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
open Dao.Alignment.Runtime.GovExecWasmCore

private theorem zModSelf {n : Nat} (hn : 0 < n) : n % n = 0 := by
  have h := modAddSelf n hn 0
  rw [Nat.zero_add] at h
  exact h.trans (Nat.zero_mod n)

private theorem zMul8Mod8 : ∀ k : Nat, (k * 8) % 8 = 0
  | 0 => Nat.zero_mod 8
  | k + 1 => by
    have h8 : 0 < 8 := natBltTrueIff.mp (rfl : Nat.blt 0 8 = true)
    rw [addMulSplit k 1 8, Nat.one_mul, modAddSelf 8 h8 (k * 8)]
    exact zMul8Mod8 k

private theorem zAddMod8Zero {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a + b) % 8 = 0 := by
  have h8 : 0 < 8 := natBltTrueIff.mp (rfl : Nat.blt 0 8 = true)
  have hA := (divModDecompBound 8 h8 (a + 1) a (Nat.lt_succ_self a)).1
  have hB := (divModDecompBound 8 h8 (b + 1) b (Nat.lt_succ_self b)).1
  rw [ha, Nat.add_zero] at hA
  rw [hb, Nat.add_zero] at hB
  rw [hA, hB, ← addMulSplit]
  exact zMul8Mod8 (a / 8 + b / 8)

private theorem zEqMul8OfMod8Zero {a : Nat} (ha : a % 8 = 0) : a = (a / 8) * 8 := by
  have h8 : 0 < 8 := natBltTrueIff.mp (rfl : Nat.blt 0 8 = true)
  have h := (divModDecompBound 8 h8 (a + 1) a (Nat.lt_succ_self a)).1
  rw [ha, Nat.add_zero] at h
  exact h

private def zExtractI64 (d : Nat) : WExecResult → Nat
  | .ok vs _ => match vs with
    | .i64 v :: _ => v
    | .i32 _ :: _ => d
    | [] => d
  | .trap => d
  | .outOfFuel => d

private theorem zExecResOkNe {v1 v2 : Nat} {m1 m2 : WMem} (hNe : v1 ≠ v2)
    (h : WExecResult.ok [.i64 v1] m1 = WExecResult.ok [.i64 v2] m2) : False :=
  hNe (congrArg (zExtractI64 v1) h)

/-! ## 1. Function Definitions: Validation, Mutators & All 21 `GovAction` Handlers -/

def maxStatePtr : Nat := 57344   -- 65536 - 8192
def maxActionPtr : Nat := 65280  -- 65536 - 256

def depEntryWords : Nat := 11      -- 88 / 8
def receiptEntryWords : Nat := 13  -- 104 / 8
def pendingEntryWords : Nat := 13  -- 104 / 8

/-- `validate_inputs(sPtr, aPtr, oPtr) -> i32`:
    returns `1` iff pointers are in bounds and non-overlapping, tags/bools are valid,
    all 11 state list lengths fit capacities, and every entry's bool/tag/innerLen is valid.
    Performs ZERO memory writes. -/
def fnValidateInputs : WFunc :=
  { typeIdx := 9  -- (i32, i32, i32) -> i32
    locals := [.i32, .i32, .i32]  -- 3=len, 4=i, 5=ep
    body :=
      -- Pointer bounds (prevents u32 wraparound before adding sizes)
      [ .localGet 0, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const maxActionPtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 2, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        -- Disjointness: state vs out, action vs out
        .localGet 0, .i32Const govStateSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 0, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const govActionSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 1, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        -- State scalar tags & bools
        .localGet 0, .i64Load offAvailTag, .i64Const 4, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offSuspended, .i64Const 1, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offBrakeTag, .i64Const 2, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        -- All 11 state list length bounds (checked at u64 width before wrap!)
        .localGet 0, .i64Load offActiveDepsLen, .i64Const maxActiveDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offClearedLen, .i64Const maxCleared, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offContestLen, .i64Const maxContest, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offOblLen, .i64Const maxObls, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        -- Action tag bound (0..20)
        .localGet 1, .i64Load offActTag, .i64Const 20, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        -- Validate obligation entries: discharged ≤ 1
        .localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 3 ] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offObls, .i32Add,
          .localGet 4, .i32Const oblEntrySize, .i32Mul, .i32Add,
          .i64Load 24, .i64Const 1, .i64GtU,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      -- Validate depRegistry entries: attested ≤ 1 && upLen ≤ 8
      [ .localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3 ] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offDepReg, .i32Add,
          .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
          .i64Load 8, .i64Const 1, .i64GtU,
          .localGet 5, .i64Load 16, .i64Const maxInnerDeps, .i64GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      -- Validate consumedReceipts entries: attestedOk ≤ 1 && depsLen ≤ 8
      [ .localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 3 ] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offConsumed, .i32Add,
          .localGet 4, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 5,
          .i64Load 24, .i64Const 1, .i64GtU,
          .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      -- Validate pending entries: stage ≤ 2 && depsLen ≤ 8
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3 ] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
          .i64Load 16, .i64Const 2, .i64GtU,
          .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] [] ] ++
      [ .i32Const 1 ] }

/-- `drop_attempt(oPtr, aid)`: drops FIRST matching pending entry in-place (matches `GovState.dropAttempt`). -/
def fnDropAttemptClean : WFunc :=
  { typeIdx := 3  -- (i32, i64) -> ()
    locals := [.i32, .i32, .i32, .i32, .i64]  -- 2=len, 3=i, 4=j, 5=base, 6=len64
    body :=
      [ .localGet 0, .i64Load offPendingLen, .localTee 6, .i32WrapI64, .localSet 2,
        .localGet 0, .i32Const offPending, .i32Add, .localSet 5 ] ++
      wasmForLoop 3 2
        [ .localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty
            ([ .localGet 3, .localSet 4,
               .localGet 2, .i32Const 1, .i32Sub, .localSet 2 ] ++
             wasmForLoopFrom 4 2
               [ .localGet 5, .localGet 4, .i32Const 1, .i32Add,
                 .i32Const pendingEntrySize, .i32Mul, .i32Add,
                 .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                 .i32Const pendingEntryWords,
                 .call fnIdxCopyWords ] ++
             [ .localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen,
               .ret ])
            [] ] }

/-- `set_attempt_stage(oPtr, aid, newStage)`: updates FIRST matching pending entry's stage in-place. -/
def fnSetAttemptStage : WFunc :=
  { typeIdx := 4  -- (i32, i64, i64) -> ()
    locals := [.i32, .i32, .i32]  -- 3=len, 4=i, 5=ep
    body :=
      [ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3 ] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty
            [ .localGet 5, .localGet 2, .i64Store 16, .ret ]
            [] ] }

/-- `amend_obl(oPtr, oblId, newDigest, newDeadline)`: updates FIRST matching obligation entry in-place. -/
def fnAmendObl : WFunc :=
  { typeIdx := 5  -- (i32, i64, i64, i64) -> ()
    locals := [.i32, .i32, .i32]  -- 4=len, 5=i, 6=ep
    body :=
      [ .localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 4 ] ++
      wasmForLoop 5 4
        [ .localGet 0, .i32Const offObls, .i32Add,
          .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty
            [ .localGet 6, .localGet 2, .i64Store 8,
              .localGet 6, .localGet 3, .i64Store 16, .ret ]
            [] ] }

/-- `prepend_dep(oPtr, depId, depsPtr, depsLen)`: shifts `depRegistry` right by 1 (descending loop,
    zero overlap) and writes `{depId, attested=1, upLen=depsLen, ups}` at index 0. -/
def fnPrependDep : WFunc :=
  { typeIdx := 6  -- (i32, i64, i32, i32) -> ()
    locals := [.i32, .i32, .i32, .i64]  -- 4=len, 5=i, 6=base, 7=len64
    body :=
      [ .localGet 0, .i64Load offDepRegLen, .localTee 7, .i32WrapI64, .localSet 4,
        .localGet 0, .i32Const offDepReg, .i32Add, .localSet 6,
        .localGet 4, .localSet 5,
        .block .empty [
          .loop .empty
            [ .localGet 5, .i32Eqz, .brIf 1,
              .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
              .localGet 6, .localGet 5, .i32Const depEntrySize, .i32Mul, .i32Add,
              .localGet 6, .localGet 5, .i32Const 1, .i32Add, .i32Const depEntrySize, .i32Mul, .i32Add,
              .i32Const depEntryWords,
              .call fnIdxCopyWords,
              .br 0 ] ],
        .localGet 6, .localGet 1, .i64Store 0,
        .localGet 6, .i64Const 1, .i64Store 8,
        -- Store upstream deps length as u64 via reading from action offset? Here depsPtr = aPtr + 48,
        -- so depsLen64 sits at depsPtr - 8 (offActDepsLen = 40 = 48 - 8)!
        .localGet 6, .localGet 2, .i32Const 8, .i32Sub, .i64Load 0, .i64Store 16,
        .localGet 2, .localGet 6, .i32Const 24, .i32Add, .localGet 3, .call fnIdxCopyWords,
        .localGet 0, .localGet 7, .i64Const 1, .i64Add, .i64Store offDepRegLen ] }

/-! ### Reusable `gov_step_exec_bin` Codegen Fragments
Locals of `fnGovStepExecBin` (`typeIdx = 18`: `(sPtr, aPtr, oPtr : i32) -> i64`):
- `0 = sPtr : i32`, `1 = aPtr : i32`, `2 = oPtr : i32`
- `3 = tag64 : i64`, `4 = depsLen : i32`, `5 = tmpI32 : i32`, `6 = tmpI32b : i32`
- `7 = arg0 : i64`, `8 = arg1 : i64`, `9 = arg2 : i64`, `10 = tmp64 : i64` -/

def wasmSeqOverflowCheck : List WInstr :=
  [ .localGet 0, .i64Load offSeq, .i64Const 1, .i64Add, .i64Eqz,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmBumpSeq : List WInstr :=
  [ .localGet 2, .localGet 0, .i64Load offSeq, .i64Const 1, .i64Add, .i64Store offSeq ]

def wasmCopyState : List WInstr :=
  [ .localGet 0, .localGet 2, .i32Const govStateWords, .call fnIdxCopyWords ]

def wasmRejectCopy : List WInstr :=
  wasmCopyState ++ [ .i64Const 1, .ret ]

def wasmCheckActionDepsLen : List WInstr :=
  [ .localGet 1, .i64Load offActDepsLen, .i64Const maxInnerDeps, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmCheckActionArgBool (off : Nat) : List WInstr :=
  [ .localGet 1, .i64Load off, .i64Const 1, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmAppendLineageFromActDeps : List WInstr :=
  [ .localGet 0, .i64Load offLineageLen, .localTee 10, .i32WrapI64, .localSet 5,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64, .localSet 4,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 2, .i32Const offLineage, .i32Add,
    .localGet 5, .i32Const 8, .i32Mul, .i32Add,
    .localGet 4, .call fnIdxCopyWords,
    .localGet 2, .localGet 10, .localGet 1, .i64Load offActDepsLen, .i64Add,
    .i64Store offLineageLen ]

def wasmReplaceActiveDepsFromAct : List WInstr :=
  [ .localGet 1, .i64Load offActDepsLen, .i32WrapI64, .localSet 4,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 2, .i32Const offActiveDeps, .i32Add,
    .localGet 4, .call fnIdxCopyWords,
    .localGet 2, .localGet 1, .i64Load offActDepsLen, .i64Store offActiveDepsLen ]

def wasmAct0 : List WInstr :=  -- registerDep(depId=arg0, auth=arg1, ups=deps)
  wasmCheckActionArgBool offActArg1 ++
  wasmCheckActionDepsLen ++
  [ .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 0, .localGet 1, .i64Load offActArg0,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .localGet 1, .i64Load offActArg1,
    .call fnIdxRegisterEligible,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .localGet 1, .i64Load offActArg0,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .call fnIdxPrependDep ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct1 : List WInstr :=  -- registerDepReject
  wasmCheckActionArgBool offActArg1 ++
  wasmCheckActionDepsLen ++
  [ .localGet 0, .localGet 1, .i64Load offActArg0,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .localGet 1, .i64Load offActArg1,
    .call fnIdxRegisterEligible,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmRejectCopy

def wasmAct2 : List WInstr :=  -- fenceCommit(attemptId=arg0, deps)
  wasmCheckActionDepsLen ++
  [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
    .i64Const maxLineage, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64, .localSet 4,
    .localGet 0, .call fnIdxV5FenceEnabled,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .localGet 1, .i32Const offActDeps, .i32Add, .localGet 4,
    .call fnIdxAllValidDeps,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .localGet 7, .call fnIdxHasAttemptId,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i32Const offUsedAids, .i32Add,
    .localGet 0, .i64Load offUsedAidLen, .i32WrapI64,
    .localGet 7, .call fnIdxContainsNat,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 1, .i64Store offAvailTag,
    .localGet 2, .localGet 7, .i64Store offAvailAid ] ++
  wasmAppendLineageFromActDeps ++
  [ -- Append pending entry at oPtr + offPending + pendingLen * pendingEntrySize
    .localGet 2, .i32Const offPending, .i32Add,
    .localGet 0, .i64Load offPendingLen, .localTee 10, .i32WrapI64,
    .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
    .localGet 7, .i64Store 0,
    .localGet 5, .localGet 0, .i64Load offStageEpoch, .i64Store 8,
    .localGet 5, .i64Const 0, .i64Store 16,
    .localGet 5, .localGet 0, .i64Load offSeq, .i64Store 24,
    .localGet 5, .localGet 1, .i64Load offActDepsLen, .i64Store 32,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 5, .i32Const 40, .i32Add,
    .localGet 4, .call fnIdxCopyWords,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offPendingLen,
    -- Append attemptId to usedAttemptIds
    .localGet 2, .i32Const offUsedAids, .i32Add,
    .localGet 0, .i64Load offUsedAidLen, .localTee 10, .i32WrapI64,
    .i32Const 8, .i32Mul, .i32Add,
    .localGet 7, .i64Store 0,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offUsedAidLen ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct3 : List WInstr :=  -- fenceReject
  [ .localGet 0, .call fnIdxV5FenceEnabled,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmRejectCopy

def wasmAct4 : List WInstr :=  -- abortLocalQueue(aid=arg0)
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 0, .i64Load offAvailTag, .i64Const 1, .i64Eq,
    .localGet 0, .i64Load offAvailAid, .localGet 7, .i64Eq, .i32And,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .localGet 7, .call fnIdxHasMatchingLocalQueue,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 0, .i64Store offAvailTag,
    .localGet 2, .i64Const 0, .i64Store offAvailAid,
    .localGet 2, .localGet 7, .call fnIdxDropAttempt ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct5 : List WInstr :=  -- dispatchToHost(aid=arg0)
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 0, .localGet 7, .call fnIdxHasAuthorizedLocalQueue,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .localGet 7, .i64Const 1, .call fnIdxSetAttemptStage ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct6 : List WInstr :=  -- dispatchTimeout(aid=arg0)
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 0, .i64Load offAvailTag, .i64Const 1, .i64Eq,
    .localGet 0, .i64Load offAvailAid, .localGet 7, .i64Eq, .i32And,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .localGet 7, .call fnIdxHasMatchingDispatch,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 3, .i64Store offAvailTag,
    .localGet 2, .localGet 7, .i64Store offAvailAid,
    .localGet 2, .localGet 7, .i64Const 2, .call fnIdxSetAttemptStage ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmCheckActionTok : List WInstr :=
  [ .localGet 1, .i32Const offActTok, .i32Add, .localTee 6,
    .i64Load 24, .i64Const 1, .i64GtU,
    .localGet 6, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmAct7 : List WInstr :=  -- confirmAttempt(aid=arg0, deps, tok)
  wasmCheckActionDepsLen ++
  wasmCheckActionTok ++
  [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
    .i64Const maxLineage, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 0, .localGet 7,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .localGet 6, .call fnIdxConfirmEligible,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 0, .i64Store offAvailTag,
    .localGet 2, .i64Const 0, .i64Store offAvailAid ] ++
  wasmReplaceActiveDepsFromAct ++
  wasmAppendLineageFromActDeps ++
  [ .localGet 2, .localGet 7, .call fnIdxDropAttempt,
    .localGet 6,
    .localGet 2, .i32Const offConsumed, .i32Add,
    .localGet 0, .i64Load offConsumedLen, .localTee 10, .i32WrapI64,
    .i32Const receiptEntrySize, .i32Mul, .i32Add,
    .i32Const receiptEntryWords, .call fnIdxCopyWords,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offConsumedLen ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct8 : List WInstr :=  -- confirmReject
  wasmCheckActionDepsLen ++
  wasmCheckActionTok ++
  [ .localGet 0, .localGet 1, .i64Load offActArg0,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .localGet 6, .call fnIdxConfirmEligible,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmRejectCopy

def wasmAct9 : List WInstr :=  -- resolveUncertain(aid=arg0, hc=arg1, pa=arg2, deps)
  wasmCheckActionArgBool offActArg1 ++
  wasmCheckActionArgBool offActArg2 ++
  wasmCheckActionDepsLen ++
  [ .localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
    .ifElse .empty
      [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
        .i64Const maxLineage, .i64GtU,
        .ifElse .empty [.i64Const 0, .ret] [] ]
      [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 1, .i64Load offActArg2, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i64Load offAvailTag, .i64Const 3, .i64Eq,
    .localGet 0, .i64Load offAvailAid, .localGet 7, .i64Eq, .i32And,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .localGet 7,
    .localGet 1, .i32Const offActDeps, .i32Add,
    .localGet 1, .i64Load offActDepsLen, .i32WrapI64,
    .call fnIdxHasMatchingIndeterminate,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 0, .i64Store offAvailTag,
    .localGet 2, .i64Const 0, .i64Store offAvailAid,
    .localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
    .ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) [],
    .localGet 2, .localGet 7, .call fnIdxDropAttempt ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct10 : List WInstr :=  -- lateRefute(uid=arg0, rid=arg1)
  [ .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  wasmCopyState ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 1, .i64Load offActArg1, .localSet 8,
    .localGet 2, .i32Const offTaint, .i32Add,
    .localGet 0, .i64Load offTaintLen, .localTee 10, .i32WrapI64,
    .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
    .localGet 7, .i64Store 0,
    .localGet 5, .localGet 8, .i64Store 8,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offTaintLen,
    .localGet 2, .i32Const offAudit, .i32Add,
    .localGet 0, .i64Load offAuditLen, .localTee 10, .i32WrapI64,
    .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
    .localGet 7, .i64Store 0,
    .localGet 5, .localGet 8, .i64Store 8,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offAuditLen ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct11 : List WInstr :=  -- reconciliationCut(uid=arg0, auth=arg1)
  wasmCheckActionArgBool offActArg1 ++
  [ .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GeU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load offClearedLen, .localGet 0, .i64Load offTaintLen, .i64Add,
    .i64Const maxCleared, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .localSet 7,
    .localGet 1, .i64Load offActArg1, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i64Load offPendingLen, .i64Const 0, .i64Ne,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i32Const 0, .localGet 7, .call fnIdxDepValid,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 0, .i64Store offAvailTag,
    .localGet 2, .i64Const 0, .i64Store offAvailAid,
    .localGet 2, .i64Const 1, .i64Store offActiveDepsLen,
    .localGet 2, .localGet 7, .i64Store offActiveDeps,
    -- Append [uid] to lineage
    .localGet 2, .i32Const offLineage, .i32Add,
    .localGet 0, .i64Load offLineageLen, .localTee 10, .i32WrapI64,
    .i32Const 8, .i32Mul, .i32Add, .localGet 7, .i64Store 0,
    .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offLineageLen,
    -- Append taintSet to clearedTaints (taintLen * 2 u64 words)
    .localGet 0, .i32Const offTaint, .i32Add,
    .localGet 2, .i32Const offCleared, .i32Add,
    .localGet 0, .i64Load offClearedLen, .localTee 10, .i32WrapI64,
    .i32Const pairEntrySize, .i32Mul, .i32Add,
    .localGet 0, .i64Load offTaintLen, .i32WrapI64, .i32Const 2, .i32Mul,
    .call fnIdxCopyWords,
    .localGet 2, .localGet 10, .localGet 0, .i64Load offTaintLen, .i64Add,
    .i64Store offClearedLen,
    .localGet 2, .i64Const 0, .i64Store offTaintLen ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct12 : List WInstr :=  -- invokeBrake
  [ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
    .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 0, .i64Load offReinvokeBudget, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 1, .i64Store offSuspended,
    .localGet 2, .i64Const 1, .i64Store offBrakeTag,
    .localGet 2, .localGet 10, .i64Store offBrakeUntil,
    .localGet 2, .localGet 0, .i64Load offReinvokeBudget, .i64Const 1, .i64Sub,
    .i64Store offReinvokeBudget ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct13 : List WInstr :=  -- invokeBrakeReject
  [ .localGet 0, .i64Load offReinvokeBudget, .i64Const 0, .i64Ne,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmRejectCopy

def wasmAct14 : List WInstr :=  -- revokeVote(vc=arg0)
  wasmSeqOverflowCheck ++
  [ .localGet 0, .i64Load offBrakeTag, .i64Const 1, .i64Eq,
    .localGet 0, .i64Load offClock, .localGet 0, .i64Load offBrakeUntil, .i64LtU, .i32And,
    .localGet 0, .i64Load offQuorum, .localGet 1, .i64Load offActArg0, .i64LeU, .i32And,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 2, .i64Store offBrakeTag,
    .localGet 2, .i64Const 0, .i64Store offBrakeUntil ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct15 : List WInstr :=  -- sunsetRelease
  wasmSeqOverflowCheck ++
  [ .localGet 0, .i64Load offBrakeTag, .i64Const 1, .i64Eq,
    .localGet 0, .i64Load offBrakeUntil, .localGet 0, .i64Load offClock, .i64LeU, .i32And,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 2, .i64Store offBrakeTag,
    .localGet 2, .i64Const 0, .i64Store offBrakeUntil ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct16 : List WInstr :=  -- humanReauthorize(hs=arg0)
  wasmCheckActionArgBool offActArg0 ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg0, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i64Load offBrakeTag, .i64Const 1, .i64Eq,
    .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .call fnIdxIsCleanState,
    .i32Eqz, .ifElse .empty [.i64Const 2, .ret] [],
    .localGet 0, .i64Load offContestLen, .i64Const 0, .i64Ne,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .i64Const 0, .i64Store offSuspended,
    .localGet 2, .i64Const 1, .i64Store offReinvokeBudget ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct17 : List WInstr :=  -- migrate
  [ .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add, .i64Eqz,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmSeqOverflowCheck ++
  [ .localGet 0, .i64Load offPendingLen, .i64Const 0, .i64Ne,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add,
    .i64Store offStageEpoch ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct18 : List WInstr :=  -- migrateReject
  [ .localGet 0, .i64Load offPendingLen, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmRejectCopy

def wasmAct19 : List WInstr :=  -- amendObligation(oid=arg0, dig=arg1, dl=arg2, consent=arg3)
  wasmCheckActionArgBool offActArg3 ++
  wasmSeqOverflowCheck ++
  [ .localGet 1, .i64Load offActArg3, .i64Eqz,
    .ifElse .empty [.i64Const 2, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2,
    .localGet 1, .i64Load offActArg0,
    .localGet 1, .i64Load offActArg1,
    .localGet 1, .i64Load offActArg2,
    .call fnIdxAmendObl ] ++
  wasmBumpSeq ++
  [ .i64Const 1, .ret ]

def wasmAct20 : List WInstr :=  -- clockTick
  [ .localGet 0, .i64Load offClock, .i64Const 1, .i64Add, .i64Eqz,
    .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmCopyState ++
  [ .localGet 2, .localGet 0, .i64Load offClock, .i64Const 1, .i64Add,
    .i64Store offClock,
    .i64Const 1, .ret ]

private def wasmCase (tag : Nat) (body : List WInstr) : List WInstr :=
  [ .localGet 3, .i64Const tag, .i64Eq, .ifElse .empty body [] ]

def fnGovStepExecBin : WFunc :=
  { typeIdx := 18  -- (i32, i32, i32) -> i64
    locals := [.i64, .i32, .i32, .i32, .i64, .i64, .i64, .i64]  -- 3=tag, 4..6=i32, 7..10=i64
    body :=
      [ .localGet 0, .localGet 1, .localGet 2, .call fnIdxValidateInputs,
        .i32Eqz, .ifElse .empty [.i64Const 0, .ret] [],
        .localGet 1, .i64Load offActTag, .localSet 3 ] ++
      wasmCase 0 wasmAct0 ++
      wasmCase 1 wasmAct1 ++
      wasmCase 2 wasmAct2 ++
      wasmCase 3 wasmAct3 ++
      wasmCase 4 wasmAct4 ++
      wasmCase 5 wasmAct5 ++
      wasmCase 6 wasmAct6 ++
      wasmCase 7 wasmAct7 ++
      wasmCase 8 wasmAct8 ++
      wasmCase 9 wasmAct9 ++
      wasmCase 10 wasmAct10 ++
      wasmCase 11 wasmAct11 ++
      wasmCase 12 wasmAct12 ++
      wasmCase 13 wasmAct13 ++
      wasmCase 14 wasmAct14 ++
      wasmCase 15 wasmAct15 ++
      wasmCase 16 wasmAct16 ++
      wasmCase 17 wasmAct17 ++
      wasmCase 18 wasmAct18 ++
      wasmCase 19 wasmAct19 ++
      wasmCase 20 wasmAct20 ++
      [ .i64Const 0 ] }

/-! ## 2. Module Definition, Exports & Encoded WASM Bytes -/

def verifiedGovExecWasmFuncs : List WFunc :=
  [ fnCopyWords, fnPairHasFirst, fnIsTaintedDep, fnAllUntaintedDeps, fnHasDepId,
    fnDepValid, fnAllValidDeps, fnNatListEq, fnContainsNat, fnHasAttemptId,
    fnHasConsumedReceipt, fnHasMatchingLocalQueue, fnHasMatchingDispatch,
    fnHasMatchingConfirm, fnHasMatchingIndeterminate, fnIsCleanState,
    fnV5FenceEnabled, fnDispatchAuthorized, fnHasAuthorizedLocalQueue,
    fnRegisterEligible, fnConfirmEligible,
    fnValidateInputs, fnDropAttemptClean, fnSetAttemptStage, fnAmendObl, fnPrependDep,
    fnGovStepExecBin ]

def expBytesMemory : List Nat := [109, 101, 109, 111, 114, 121]
def expBytesDepValid : List Nat := [100, 101, 112, 95, 118, 97, 108, 105, 100]
def expBytesIsCleanState : List Nat := [105, 115, 95, 99, 108, 101, 97, 110, 95, 115, 116, 97, 116, 101]
def expBytesV5FenceEnabled : List Nat := [118, 53, 95, 102, 101, 110, 99, 101, 95, 101, 110, 97, 98, 108, 101, 100]
def expBytesRegisterEligible : List Nat := [114, 101, 103, 105, 115, 116, 101, 114, 95, 101, 108, 105, 103, 105, 98, 108, 101]
def expBytesConfirmEligible : List Nat := [99, 111, 110, 102, 105, 114, 109, 95, 101, 108, 105, 103, 105, 98, 108, 101]
def expBytesValidateInputs : List Nat := [118, 97, 108, 105, 100, 97, 116, 101, 95, 105, 110, 112, 117, 116, 115]
def expBytesGovStepExecBin : List Nat := [103, 111, 118, 95, 115, 116, 101, 112, 95, 101, 120, 101, 99, 95, 98, 105, 110]

def verifiedGovExecWasmModule : WModule :=
  { types := govWasmTypes
    funcs := verifiedGovExecWasmFuncs
    memMinPages := 1
    memMaxPages := some 1
    exports :=
      [ { name := expBytesMemory, desc := .memory 0 },
        { name := expBytesDepValid, desc := .func fnIdxDepValid },
        { name := expBytesIsCleanState, desc := .func fnIdxIsCleanState },
        { name := expBytesV5FenceEnabled, desc := .func fnIdxV5FenceEnabled },
        { name := expBytesRegisterEligible, desc := .func fnIdxRegisterEligible },
        { name := expBytesConfirmEligible, desc := .func fnIdxConfirmEligible },
        { name := expBytesValidateInputs, desc := .func fnIdxValidateInputs },
        { name := expBytesGovStepExecBin, desc := .func fnIdxGovStepExecBin } ] }

def verifiedGovExecWasmBytes : List Nat :=
  encodeModule verifiedGovExecWasmModule

/-! ## 3. Well-Formedness, Zero-Import, Zero-Float & Codec Roundtrip -/

private def smallBound : Nat := 1000000

private theorem smallBoundLtPow2_112 : smallBound < pow2 112 :=
  natBltTrueIff.mp rfl

private theorem ltPow2_112OfBlt {n : Nat} (h : Nat.blt n smallBound = true) : n < pow2 112 :=
  Nat.lt_trans (natBltTrueIff.mp h) smallBoundLtPow2_112

mutual
  private def instrWfBool : WInstr → Bool
    | .block _ body => instrListWfBool body
    | .loop _ body => instrListWfBool body
    | .ifElse _ tb eb => instrListWfBool tb && instrListWfBool eb
    | .br d => Nat.blt d smallBound
    | .brIf d => Nat.blt d smallBound
    | .call fIdx => Nat.blt fIdx smallBound
    | .localGet idx => Nat.blt idx smallBound
    | .localSet idx => Nat.blt idx smallBound
    | .localTee idx => Nat.blt idx smallBound
    | .i32Load off => Nat.blt off smallBound
    | .i64Load off => Nat.blt off smallBound
    | .i32Store off => Nat.blt off smallBound
    | .i64Store off => Nat.blt off smallBound
    | .i32Const v => Nat.blt v u32Mod
    | .i64Const v => Nat.blt v u64Mod
    | .unreachable => true | .nop => true | .ret => true | .drop => true | .select => true
    | .i32Eqz => true | .i32Eq => true | .i32Ne => true | .i32LtU => true | .i32GtU => true | .i32LeU => true | .i32GeU => true
    | .i64Eqz => true | .i64Eq => true | .i64Ne => true | .i64LtU => true | .i64GtU => true | .i64LeU => true | .i64GeU => true
    | .i32Add => true | .i32Sub => true | .i32Mul => true | .i32And => true | .i32Or => true | .i32Xor => true | .i32Shl => true | .i32ShrU => true
    | .i64Add => true | .i64Sub => true | .i64Mul => true | .i64DivU => true | .i64RemU => true | .i64And => true | .i64Or => true | .i64Xor => true | .i64Shl => true | .i64ShrU => true
    | .i32WrapI64 => true

  private def instrListWfBool : List WInstr → Bool
    | [] => true
    | i :: rest => instrWfBool i && instrListWfBool rest
end

mutual
  private theorem instrWfOfBool : ∀ i : WInstr, instrWfBool i = true → instrWf i
    | .block _ body, h => instrListWfOfBool body h
    | .loop _ body, h => instrListWfOfBool body h
    | .ifElse _ tb eb, h => by
      unfold instrWfBool at h
      cases hT : instrListWfBool tb with
      | false => rw [hT] at h; cases h
      | true =>
        rw [hT, Bool.true_and] at h
        exact ⟨instrListWfOfBool tb hT, instrListWfOfBool eb h⟩
    | .br d, h => ltPow2_112OfBlt h
    | .brIf d, h => ltPow2_112OfBlt h
    | .call fIdx, h => ltPow2_112OfBlt h
    | .localGet idx, h => ltPow2_112OfBlt h
    | .localSet idx, h => ltPow2_112OfBlt h
    | .localTee idx, h => ltPow2_112OfBlt h
    | .i32Load off, h => ltPow2_112OfBlt h
    | .i64Load off, h => ltPow2_112OfBlt h
    | .i32Store off, h => ltPow2_112OfBlt h
    | .i64Store off, h => ltPow2_112OfBlt h
    | .i32Const v, h => natBltTrueIff.mp h
    | .i64Const v, h => natBltTrueIff.mp h
    | .unreachable, _ => trivial | .nop, _ => trivial | .ret, _ => trivial | .drop, _ => trivial | .select, _ => trivial
    | .i32Eqz, _ => trivial | .i32Eq, _ => trivial | .i32Ne, _ => trivial | .i32LtU, _ => trivial | .i32GtU, _ => trivial | .i32LeU, _ => trivial | .i32GeU, _ => trivial
    | .i64Eqz, _ => trivial | .i64Eq, _ => trivial | .i64Ne, _ => trivial | .i64LtU, _ => trivial | .i64GtU, _ => trivial | .i64LeU, _ => trivial | .i64GeU, _ => trivial
    | .i32Add, _ => trivial | .i32Sub, _ => trivial | .i32Mul, _ => trivial | .i32And, _ => trivial | .i32Or, _ => trivial | .i32Xor, _ => trivial | .i32Shl, _ => trivial | .i32ShrU, _ => trivial
    | .i64Add, _ => trivial | .i64Sub, _ => trivial | .i64Mul, _ => trivial | .i64DivU, _ => trivial | .i64RemU, _ => trivial | .i64And, _ => trivial | .i64Or, _ => trivial | .i64Xor, _ => trivial | .i64Shl, _ => trivial | .i64ShrU, _ => trivial
    | .i32WrapI64, _ => trivial

  private theorem instrListWfOfBool : ∀ xs : List WInstr, instrListWfBool xs = true → instrListWf xs
    | [], _ => trivial
    | i :: rest, h => by
      unfold instrListWfBool at h
      cases hI : instrWfBool i with
      | false => rw [hI] at h; cases h
      | true =>
        rw [hI, Bool.true_and] at h
        exact ⟨instrWfOfBool i hI, instrListWfOfBool rest h⟩
end

private def listAllBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAllBool p xs

private theorem listAllOfBool {α : Type} {p : α → Bool} {P : α → Prop}
    (hImpl : ∀ x, p x = true → P x) :
    ∀ xs, listAllBool p xs = true → ∀ x, x ∈ xs → P x
  | [], _, _, hMem => nomatch hMem
  | a :: as, hAll, x, hMem => by
    unfold listAllBool at hAll
    cases hA : p a with
    | false => rw [hA] at hAll; cases hAll
    | true =>
      rw [hA, Bool.true_and] at hAll
      cases hMem with
      | head => exact hImpl a hA
      | tail _ hT => exact listAllOfBool hImpl as hAll x hT

private def funcTypeWfBool (ft : WFuncType) : Bool :=
  Nat.blt ft.params.length smallBound && Nat.blt ft.results.length smallBound

private theorem funcTypeWfOfBool (ft : WFuncType) (h : funcTypeWfBool ft = true) : funcTypeWf ft := by
  unfold funcTypeWfBool at h
  cases hP : Nat.blt ft.params.length smallBound with
  | false => rw [hP] at h; cases h
  | true =>
    rw [hP, Bool.true_and] at h
    exact ⟨ltPow2_112OfBlt hP, ltPow2_112OfBlt h⟩

private theorem encodeUlebAuxLen : ∀ (fuel n : Nat), (encodeUlebAux fuel n).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, n => by
    unfold encodeUlebAux
    cases Nat.blt n 128 with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false =>
      dsimp only [cond, List.length]
      exact Nat.succ_le_succ (encodeUlebAuxLen fuel (n / 128))

private theorem encodeUlebLen (n : Nat) : (encodeUleb n).length ≤ 17 :=
  encodeUlebAuxLen 16 n

private theorem encodeSlebNonNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNonNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNonNegAux
    dsimp only
    cases (natEq (v / 128) 0 && Nat.blt (v % 128) 64) with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false =>
      dsimp only [cond, List.length]
      exact Nat.succ_le_succ (encodeSlebNonNegAuxLen fuel (v / 128))

private theorem encodeSlebNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNegAux
    dsimp only
    cases (natEq (v / 128) 0 && Nat.blt (v % 128) 64) with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false =>
      dsimp only [cond, List.length]
      exact Nat.succ_le_succ (encodeSlebNegAuxLen fuel (v / 128))

private theorem encodeSleb32Len (n : Nat) : (encodeSleb32 n).length ≤ 13 := by
  unfold encodeSleb32; dsimp only
  cases Nat.blt (i32Mask n) i32SignThreshold with
  | true => dsimp only [cond]; exact encodeSlebNonNegAuxLen 12 _
  | false => dsimp only [cond]; exact encodeSlebNegAuxLen 12 _

private theorem encodeSleb64Len (n : Nat) : (encodeSleb64 n).length ≤ 13 := by
  unfold encodeSleb64; dsimp only
  cases Nat.blt (i64Mask n) i64SignThreshold with
  | true => dsimp only [cond]; exact encodeSlebNonNegAuxLen 12 _
  | false => dsimp only [cond]; exact encodeSlebNegAuxLen 12 _

mutual
  private def instrMaxBytes : WInstr → Nat
    | .block _ body => 3 + instrsMaxBytes body
    | .loop _ body => 3 + instrsMaxBytes body
    | .ifElse _ tb eb => 4 + instrsMaxBytes tb + instrsMaxBytes eb
    | .unreachable => 20 | .nop => 20 | .br _ => 20 | .brIf _ => 20 | .ret => 20
    | .call _ => 20 | .drop => 20 | .select => 20 | .localGet _ => 20 | .localSet _ => 20 | .localTee _ => 20
    | .i32Load _ => 20 | .i64Load _ => 20 | .i32Store _ => 20 | .i64Store _ => 20
    | .i32Const _ => 20 | .i64Const _ => 20
    | .i32Eqz => 20 | .i32Eq => 20 | .i32Ne => 20 | .i32LtU => 20 | .i32GtU => 20 | .i32LeU => 20 | .i32GeU => 20
    | .i64Eqz => 20 | .i64Eq => 20 | .i64Ne => 20 | .i64LtU => 20 | .i64GtU => 20 | .i64LeU => 20 | .i64GeU => 20
    | .i32Add => 20 | .i32Sub => 20 | .i32Mul => 20 | .i32And => 20 | .i32Or => 20 | .i32Xor => 20 | .i32Shl => 20 | .i32ShrU => 20
    | .i64Add => 20 | .i64Sub => 20 | .i64Mul => 20 | .i64DivU => 20 | .i64RemU => 20 | .i64And => 20 | .i64Or => 20 | .i64Xor => 20 | .i64Shl => 20 | .i64ShrU => 20
    | .i32WrapI64 => 20

  private def instrsMaxBytes : List WInstr → Nat
    | [] => 0
    | i :: rest => instrMaxBytes i + instrsMaxBytes rest
end

mutual
  private theorem encodeInstrLen : ∀ i : WInstr, (encodeInstr i).length ≤ instrMaxBytes i
    | .unreachable => natBleTrueIff 1 20 |>.mp rfl
    | .nop => natBleTrueIff 1 20 |>.mp rfl
    | .block _ body => by
      unfold encodeInstr instrMaxBytes
      rw [lengthAppend, lengthAppend, List.length_cons, List.length_cons, List.length_nil, List.length_singleton]
      rw [Nat.add_assoc 2 _ 1, Nat.add_comm _ 1, ← Nat.add_assoc 2 1 _]
      exact Nat.add_le_add_left (encodeInstrsLen body) 3
    | .loop _ body => by
      unfold encodeInstr instrMaxBytes
      rw [lengthAppend, lengthAppend, List.length_cons, List.length_cons, List.length_nil, List.length_singleton]
      rw [Nat.add_assoc 2 _ 1, Nat.add_comm _ 1, ← Nat.add_assoc 2 1 _]
      exact Nat.add_le_add_left (encodeInstrsLen body) 3
    | .ifElse _ tb eb => by
      unfold encodeInstr instrMaxBytes
      cases eb.isEmpty with
      | true =>
        dsimp only [cond]
        rw [lengthAppend, lengthAppend, List.length_cons, List.length_cons, List.length_nil, List.length_singleton]
        have h1 : 2 + (encodeInstrs tb).length + 1 ≤ 3 + instrsMaxBytes tb := by
          rw [Nat.add_assoc 2 _ 1, Nat.add_comm _ 1, ← Nat.add_assoc 2 1 _]
          exact Nat.add_le_add_left (encodeInstrsLen tb) 3
        exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (natBleTrueIff 3 4 |>.mp rfl) _) (Nat.le_add_right _ _))
      | false =>
        dsimp only [cond]
        rw [lengthAppend, lengthAppend, lengthAppend, lengthAppend,
            List.length_cons, List.length_cons, List.length_nil, List.length_singleton, List.length_singleton]
        have hsum : 2 + (encodeInstrs tb).length + 1 + (encodeInstrs eb).length + 1 =
            4 + (encodeInstrs tb).length + (encodeInstrs eb).length := by
          rw [Nat.add_assoc (2 + (encodeInstrs tb).length + 1) (encodeInstrs eb).length 1,
              Nat.add_comm (encodeInstrs eb).length 1, ← Nat.add_assoc (2 + (encodeInstrs tb).length + 1) 1 _,
              Nat.add_assoc (2 + (encodeInstrs tb).length) 1 1,
              Nat.add_assoc 2 (encodeInstrs tb).length 2, Nat.add_comm (encodeInstrs tb).length 2,
              ← Nat.add_assoc 2 2 (encodeInstrs tb).length]
        rw [hsum]
        exact Nat.add_le_add (Nat.add_le_add_left (encodeInstrsLen tb) 4) (encodeInstrsLen eb)
    | .br d => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen d) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .brIf d => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen d) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .ret => natBleTrueIff 1 20 |>.mp rfl
    | .call fIdx => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen fIdx) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .drop => natBleTrueIff 1 20 |>.mp rfl
    | .select => natBleTrueIff 1 20 |>.mp rfl
    | .localGet idx => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen idx) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .localSet idx => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen idx) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .localTee idx => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen idx) 1) (natBleTrueIff 18 20 |>.mp rfl)
    | .i32Load off => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_cons, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen off) 2) (natBleTrueIff 19 20 |>.mp rfl)
    | .i64Load off => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_cons, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen off) 2) (natBleTrueIff 19 20 |>.mp rfl)
    | .i32Store off => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_cons, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen off) 2) (natBleTrueIff 19 20 |>.mp rfl)
    | .i64Store off => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_cons, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeUlebLen off) 2) (natBleTrueIff 19 20 |>.mp rfl)
    | .i32Const v => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeSleb32Len v) 1) (natBleTrueIff 14 20 |>.mp rfl)
    | .i64Const v => by unfold encodeInstr instrMaxBytes; rw [lengthAppend, List.length_singleton]; exact Nat.le_trans (Nat.add_le_add_left (encodeSleb64Len v) 1) (natBleTrueIff 14 20 |>.mp rfl)
    | .i32Eqz => natBleTrueIff 1 20 |>.mp rfl | .i32Eq => natBleTrueIff 1 20 |>.mp rfl
    | .i32Ne => natBleTrueIff 1 20 |>.mp rfl | .i32LtU => natBleTrueIff 1 20 |>.mp rfl
    | .i32GtU => natBleTrueIff 1 20 |>.mp rfl | .i32LeU => natBleTrueIff 1 20 |>.mp rfl
    | .i32GeU => natBleTrueIff 1 20 |>.mp rfl | .i64Eqz => natBleTrueIff 1 20 |>.mp rfl
    | .i64Eq => natBleTrueIff 1 20 |>.mp rfl | .i64Ne => natBleTrueIff 1 20 |>.mp rfl
    | .i64LtU => natBleTrueIff 1 20 |>.mp rfl | .i64GtU => natBleTrueIff 1 20 |>.mp rfl
    | .i64LeU => natBleTrueIff 1 20 |>.mp rfl | .i64GeU => natBleTrueIff 1 20 |>.mp rfl
    | .i32Add => natBleTrueIff 1 20 |>.mp rfl | .i32Sub => natBleTrueIff 1 20 |>.mp rfl
    | .i32Mul => natBleTrueIff 1 20 |>.mp rfl | .i32And => natBleTrueIff 1 20 |>.mp rfl
    | .i32Or => natBleTrueIff 1 20 |>.mp rfl | .i32Xor => natBleTrueIff 1 20 |>.mp rfl
    | .i32Shl => natBleTrueIff 1 20 |>.mp rfl | .i32ShrU => natBleTrueIff 1 20 |>.mp rfl
    | .i64Add => natBleTrueIff 1 20 |>.mp rfl | .i64Sub => natBleTrueIff 1 20 |>.mp rfl
    | .i64Mul => natBleTrueIff 1 20 |>.mp rfl | .i64DivU => natBleTrueIff 1 20 |>.mp rfl
    | .i64RemU => natBleTrueIff 1 20 |>.mp rfl | .i64And => natBleTrueIff 1 20 |>.mp rfl
    | .i64Or => natBleTrueIff 1 20 |>.mp rfl | .i64Xor => natBleTrueIff 1 20 |>.mp rfl
    | .i64Shl => natBleTrueIff 1 20 |>.mp rfl | .i64ShrU => natBleTrueIff 1 20 |>.mp rfl
    | .i32WrapI64 => natBleTrueIff 1 20 |>.mp rfl

  private theorem encodeInstrsLen : ∀ xs : List WInstr, (encodeInstrs xs).length ≤ instrsMaxBytes xs
    | [] => Nat.le_refl 0
    | i :: rest => by
      unfold encodeInstrs instrsMaxBytes
      rw [lengthAppend]
      exact Nat.add_le_add (encodeInstrLen i) (encodeInstrsLen rest)
end

private theorem encodeLocalsLen (ls : List WValType) : (encodeLocals ls).length ≤ 17 + ls.length * 2 := by
  have hEq : encodeLocals ls = encodeUleb ls.length ++ ls.flatMap (fun t => [1, encodeValType t]) := by
    unfold encodeLocals
    apply congrArg (encodeUleb ls.length ++ ·)
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg ([1, encodeValType x] ++ ·) ih
  rw [hEq, lengthAppend]
  have hAux : ∀ xs : List WValType, (xs.flatMap (fun t => [1, encodeValType t])).length ≤ xs.length * 2 := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons _ ys ih =>
      rw [show (_ :: _).flatMap _ = _ ++ _ from rfl, lengthAppend]
      change 2 + (ys.flatMap _).length ≤ (ys.length + 1) * 2
      rw [addMulSplit, Nat.one_mul, Nat.add_comm (ys.length * 2) 2]
      exact Nat.add_le_add_left ih 2
  exact Nat.add_le_add (encodeUlebLen ls.length) (hAux ls)

private def funcBodyMaxBytes (fn : WFunc) : Nat :=
  17 + (17 + fn.locals.length * 2) + instrsMaxBytes fn.body + 1

private theorem encodeFuncBodyLen (fn : WFunc) : (encodeFuncBody fn).length ≤ funcBodyMaxBytes fn := by
  unfold encodeFuncBody funcBodyMaxBytes
  rw [lengthAppend, lengthAppend, lengthAppend, List.length_singleton]
  have hLoc := encodeLocalsLen fn.locals
  have hIns := encodeInstrsLen fn.body
  have hBody := Nat.add_le_add_right (Nat.add_le_add hLoc hIns) 1
  have hUleb := encodeUlebLen ((encodeLocals fn.locals).length + (encodeInstrs fn.body).length + 1)
  have hRes := Nat.add_le_add hUleb hBody
  have hRe : 17 + (17 + fn.locals.length * 2 + instrsMaxBytes fn.body + 1) =
      17 + (17 + fn.locals.length * 2) + instrsMaxBytes fn.body + 1 := by
    rw [← Nat.add_assoc 17 (17 + fn.locals.length * 2 + instrsMaxBytes fn.body) 1,
        ← Nat.add_assoc 17 (17 + fn.locals.length * 2) (instrsMaxBytes fn.body)]
  rw [hRe] at hRes
  exact hRes

private def funcBodiesMaxBytes : List WFunc → Nat
  | [] => 17
  | fn :: fns => funcBodyMaxBytes fn + funcBodiesMaxBytes fns

private theorem encodeVecFuncBodyLen (fns : List WFunc) :
    (encodeVec encodeFuncBody fns).length ≤ funcBodiesMaxBytes fns := by
  have hEq : encodeVec encodeFuncBody fns = encodeUleb fns.length ++ fns.flatMap encodeFuncBody := by
    unfold encodeVec
    apply congrArg (encodeUleb fns.length ++ ·)
    induction fns with
    | nil => rfl
    | cons x xs ih =>
      exact congrArg (encodeFuncBody x ++ ·) ih
  rw [hEq, lengthAppend]
  have hList : ∀ xs : List WFunc, (xs.flatMap encodeFuncBody).length + 17 ≤ funcBodiesMaxBytes xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 17
    | cons f fs ih =>
      rw [show (_ :: _).flatMap _ = _ ++ _ from rfl, lengthAppend, Nat.add_assoc]
      exact Nat.add_le_add (encodeFuncBodyLen f) ih
  calc (encodeUleb fns.length).length + (fns.flatMap encodeFuncBody).length
      ≤ 17 + (fns.flatMap encodeFuncBody).length := Nat.add_le_add_right (encodeUlebLen _) _
    _ = (fns.flatMap encodeFuncBody).length + 17 := Nat.add_comm _ _
    _ ≤ funcBodiesMaxBytes fns := hList fns

private def funcWfBool (fn : WFunc) : Bool :=
  Nat.blt fn.typeIdx smallBound &&
  Nat.blt fn.locals.length smallBound &&
  Nat.blt (funcBodyMaxBytes fn) smallBound &&
  instrListWfBool fn.body

private theorem funcWfOfBool (fn : WFunc) (h : funcWfBool fn = true) : funcWf fn := by
  unfold funcWfBool at h
  cases h1 : Nat.blt fn.typeIdx smallBound with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1, Bool.true_and] at h
    cases h2 : Nat.blt fn.locals.length smallBound with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, Bool.true_and] at h
      cases h3 : Nat.blt (funcBodyMaxBytes fn) smallBound with
      | false => rw [h3] at h; cases h
      | true =>
        rw [h3, Bool.true_and] at h
        have hBody : (encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]).length ≤ funcBodyMaxBytes fn := by
          unfold funcBodyMaxBytes
          rw [lengthAppend, lengthAppend, List.length_singleton]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (encodeLocalsLen fn.locals) (encodeInstrsLen fn.body)) 1)
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ 17) _) 1)
        exact ⟨ltPow2_112OfBlt h1, ltPow2_112OfBlt h2, Nat.lt_of_le_of_lt hBody (ltPow2_112OfBlt h3), instrListWfOfBool fn.body h⟩

private def exportWfBool (e : WExport) : Bool :=
  Nat.blt e.name.length smallBound &&
  listAllBool (fun b => Nat.blt b 256) e.name &&
  match e.desc with
  | .func idx => Nat.blt idx smallBound
  | .memory idx => Nat.blt idx smallBound

private theorem exportWfOfBool (e : WExport) (h : exportWfBool e = true) : exportWf e := by
  unfold exportWfBool at h
  cases h1 : Nat.blt e.name.length smallBound with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1, Bool.true_and] at h
    cases h2 : listAllBool (fun b => Nat.blt b 256) e.name with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, Bool.true_and] at h
      refine ⟨ltPow2_112OfBlt h1, listAllOfBool (fun _ hb => natBltTrueIff.mp hb) e.name h2, ?_⟩
      cases hD : e.desc with
      | func idx => rw [hD] at h; exact ltPow2_112OfBlt h
      | memory idx => rw [hD] at h; exact ltPow2_112OfBlt h

set_option maxRecDepth 8192 in
private theorem verifiedGovExecWasm_encode_lens_wf :
    (encodeVec encodeFuncType verifiedGovExecWasmModule.types).length < pow2 112 ∧
    (encodeVec (fun fn => encodeUleb fn.typeIdx) verifiedGovExecWasmModule.funcs).length < pow2 112 ∧
    (encodeUleb 1 ++ encodeLimits verifiedGovExecWasmModule.memMinPages verifiedGovExecWasmModule.memMaxPages).length < pow2 112 ∧
    (encodeVec encodeExport verifiedGovExecWasmModule.exports).length < pow2 112 ∧
    (encodeVec encodeFuncBody verifiedGovExecWasmModule.funcs).length < pow2 112 :=
  ⟨ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl,
   Nat.lt_of_le_of_lt (encodeVecFuncBodyLen verifiedGovExecWasmModule.funcs) (ltPow2_112OfBlt rfl)⟩

set_option maxRecDepth 8192 in
theorem verifiedGovExecWasm_wf : moduleWf verifiedGovExecWasmModule :=
  ⟨ltPow2_112OfBlt rfl,
   ltPow2_112OfBlt rfl,
   ltPow2_112OfBlt rfl,
   ltPow2_112OfBlt rfl,
   ltPow2_112OfBlt rfl,
   verifiedGovExecWasm_encode_lens_wf.1,
   verifiedGovExecWasm_encode_lens_wf.2.1,
   verifiedGovExecWasm_encode_lens_wf.2.2.1,
   verifiedGovExecWasm_encode_lens_wf.2.2.2.1,
   verifiedGovExecWasm_encode_lens_wf.2.2.2.2,
   listAllOfBool funcTypeWfOfBool verifiedGovExecWasmModule.types rfl,
   listAllOfBool funcWfOfBool verifiedGovExecWasmModule.funcs rfl,
   listAllOfBool exportWfOfBool verifiedGovExecWasmModule.exports rfl⟩

theorem verifiedGovExecWasm_zero_imports :
    ∃ ids, decodeModuleSections verifiedGovExecWasmBytes = some ids ∧ ¬ (2 ∈ ids) :=
  (encodeModuleZeroFloatAndNoImports verifiedGovExecWasmModule verifiedGovExecWasm_wf).1

theorem verifiedGovExecWasm_roundtrip :
    decodeModule verifiedGovExecWasmBytes = some verifiedGovExecWasmModule :=
  (encodeModuleZeroFloatAndNoImports verifiedGovExecWasmModule verifiedGovExecWasm_wf).2.1

theorem verifiedGovExecWasm_zero_floats :
    scanWasmZeroFloat verifiedGovExecWasmBytes = true :=
  (encodeModuleZeroFloatAndNoImports verifiedGovExecWasmModule verifiedGovExecWasm_wf).2.2

/-! ## 4. Operational Infrastructure: Ready Proofs, Arithmetic & Mutator Refinements -/

def govStepExecFuelBound : Nat := 2500

theorem govHelpersReady : govHelpersCallReady verifiedGovExecWasmModule :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fnValIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxValidateInputs = some fnValidateInputs := rfl
theorem fnDropIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxDropAttempt = some fnDropAttemptClean := rfl
theorem fnSetStIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxSetAttemptStage = some fnSetAttemptStage := rfl
theorem fnAmendIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxAmendObl = some fnAmendObl := rfl
theorem fnPrependIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxPrependDep = some fnPrependDep := rfl
theorem fnStepIdxReady : listGetOpt verifiedGovExecWasmModule.funcs fnIdxGovStepExecBin = some fnGovStepExecBin := rfl

private theorem u32LeOfLePage {n : Nat} (h : n ≤ govMemPageBytes) : n < u32Mod :=
  ltU32OfLeGovPage h

private theorem constLtU32 (k : Nat) (hk : Nat.blt k 65537 = true) : k < u32Mod :=
  ltU32OfLeGovPage (Nat.le_of_lt_succ (natBltTrueIff.mp hk))

private theorem u64SuccZeroIff (a : Nat) (ha : a < u64Mod) :
    natEq (i64Mask (i64Mask a + i64Mask 1)) 0 = natEq (a + 1) u64Mod := by
  have h1 : i64Mask 1 = 1 := i64MaskId (ltU64 1 rfl)
  rw [i64MaskId ha, h1]
  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ha) with
  | inl hLt =>
    have hId : i64Mask (a + 1) = a + 1 := i64MaskId hLt
    rw [hId]
    have hNe1 : natEq (a + 1) 0 = false := natEqFalseIff.mpr (succNeZero a)
    have hNe2 : natEq (a + 1) u64Mod = false := natEqFalseIff.mpr (Nat.ne_of_lt hLt)
    rw [hNe1, hNe2]
  | inr hEq =>
    rw [show a + 1 = u64Mod from hEq]
    have hZero : i64Mask u64Mod = 0 := by unfold i64Mask; exact zModSelf u64ModPos
    rw [hZero, natEqRefl, natEqRefl]

private theorem u64AddLtIffGe (a b : Nat) (ha : a < u64Mod) (hb : b < u64Mod) :
    Nat.blt (i64Mask (i64Mask a + i64Mask b)) a = Nat.ble u64Mod (a + b) := by
  rw [i64MaskId ha, i64MaskId hb]
  cases Nat.lt_or_ge (a + b) u64Mod with
  | inl hLt =>
    rw [i64MaskId hLt]
    have hF1 : Nat.blt (a + b) a = false := by
      cases h : Nat.blt (a + b) a with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right a b) (natBltTrueIff.mp h))
    have hF2 : Nat.ble u64Mod (a + b) = false := by
      cases h : Nat.ble u64Mod (a + b) with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hLt)
    rw [hF1, hF2]
  | inr hGe =>
    have hSumLt : a + b < u64Mod + u64Mod := Nat.add_lt_add ha hb
    have hSubLt : (a + b) - u64Mod < u64Mod := by
      have h1 : u64Mod + ((a + b) - u64Mod) = a + b := addSubOfLe hGe
      exact Nat.lt_of_add_lt_add_left (h1.symm ▸ hSumLt)
    have hMod : i64Mask (a + b) = (a + b) - u64Mod := by
      unfold i64Mask
      have h1 : a + b = ((a + b) - u64Mod) + u64Mod :=
        (addSubOfLe hGe).symm.trans (Nat.add_comm u64Mod ((a + b) - u64Mod))
      exact (congrArg (fun x => x % u64Mod) h1).trans
        ((modAddSelf u64Mod u64ModPos ((a + b) - u64Mod)).trans (modEqSelfOfLt u64ModPos hSubLt))
    rw [hMod]
    have hSubLtA : (a + b) - u64Mod < a := by
      have h1 : u64Mod + ((a + b) - u64Mod) = a + b := addSubOfLe hGe
      have h2 : u64Mod + ((a + b) - u64Mod) < u64Mod + a := by
        rw [h1, Nat.add_comm u64Mod a]; exact Nat.add_lt_add_left hb a
      exact Nat.lt_of_add_lt_add_left h2
    have hT1 : Nat.blt ((a + b) - u64Mod) a = true := natBltTrueIff.mpr hSubLtA
    have hT2 : Nat.ble u64Mod (a + b) = true := (natBleTrueIff _ _).mpr hGe
    rw [hT1, hT2]

private theorem execI64AddWrap (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Add] =
      .normal { stack := .i64 (i64Mask (i64Mask a + i64Mask b)) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

private theorem execI64StoreAt (mod : WModule) (fuel off addr v : Nat) (rest locals : List WVal) (mem : WMem)
    (hAddr : addr < u32Mod) (hIn : addr + off + 8 ≤ memByteSize mem) :
    ∃ mem',
      execInstrs mod fuel { stack := .i64 v :: .i32 addr :: rest, locals := locals, mem := mem } [.i64Store off] =
        .normal { stack := rest, locals := locals, mem := mem' } ∧
      mem'.pages = mem.pages ∧
      storeU64LE mem (addr + off) (i64Mask v) = some mem' := by
  have hBle : Nat.ble (addr + off + 8) (memByteSize mem) = true := (natBleTrueIff _ _).mpr hIn
  have hStore : storeU64LE mem (addr + off) (i64Mask v) = some (storeBytesLE mem (addr + off) (i64Mask v) 8) := by
    unfold storeU64LE; rw [hBle]; rfl
  refine ⟨storeBytesLE mem (addr + off) (i64Mask v) 8, ?_, rfl, hStore⟩
  rw [execInstrsSingleton]
  have hAux : ∀ rnf, execInstrAux mod rnf (.i64Store off)
      { stack := .i64 v :: .i32 addr :: rest, locals := locals, mem := mem } =
      .normal { stack := rest, locals := locals, mem := storeBytesLE mem (addr + off) (i64Mask v) 8 } := fun _ => by
    unfold execInstrAux
    dsimp only [WState.stack, WState.locals, WState.mem]
    change (match storeU64LE mem (i32Mask addr + off) (i64Mask v) with
      | some m' => WStepResult.normal { stack := rest, locals := locals, mem := m' } | none => WStepResult.trap) = _
    rw [i32MaskId hAddr, hStore]
  cases fuel with
  | zero => exact hAux _
  | succ _ => exact hAux _

private theorem storeU64LEPreservesOutside {m m' : WMem} {a0 v : Nat}
    (hStore : storeU64LE m a0 v = some m') :
    memPreservesRange m m' 0 a0 ∧ (∀ a, a0 + 8 ≤ a → loadU64LE m' a = loadU64LE m a) := by
  have hSz : memByteSize m' = memByteSize m := by
    unfold memByteSize; rw [storeU64LEPages hStore]
  have hEqOfOut : ∀ a, (a + 8 ≤ a0 ∨ a0 + 8 ≤ a) → loadU64LE m' a = loadU64LE m a := by
    intro a hO
    have hDisj : a0 + 8 ≤ a ∨ a + 8 ≤ a0 := by
      cases hO with | inl h => exact Or.inr h | inr h => exact Or.inl h
    exact loadU64LEStoreU64LEDisjoint hStore hDisj
  exact ⟨fun a _ hHi => hEqOfOut a (Or.inl hHi), fun a hLo => hEqOfOut a (Or.inr hLo)⟩

private theorem execIfElseBoolRetI32OrNorm (mod : WModule) (fuel : Nat) (b : Bool) (retVal : Nat)
    (rest locals : List WVal) (mem : WMem) (hv : retVal < u32Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
      [.ifElse .empty [.i32Const retVal, .ret] []] =
      cond b (.ret { stack := .i32 retVal :: rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) :=
  execIfElseBoolRetI32 mod fuel b retVal rest locals mem hv

private theorem execIfElseBoolRetI64Val (mod : WModule) (fuel : Nat) (b : Bool) (retVal : Nat)
    (rest locals : List WVal) (mem : WMem) (hv : retVal < u64Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
      [.ifElse .empty [.i64Const retVal, .ret] []] =
      cond b (.ret { stack := .i64 retVal :: rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) :=
  execIfElseBoolRetI64 mod fuel b retVal rest locals mem hv

private theorem execWasmCaseSkip (mod : WModule) (fuel tag k : Nat) (body : List WInstr)
    (ls : List WVal) (mem : WMem)
    (hTag3 : listGetOpt ls 3 = some (.i64 tag))
    (hTagLt : tag < u64Mod) (hkLt : k < u64Mod) (hNe : natEq tag k = false) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem } (wasmCase k body) =
      .normal { stack := [], locals := ls, mem := mem } := by
  rw [show wasmCase k body = [.localGet 3] ++ ([.i64Const k] ++ ([.i64Eq] ++ [.ifElse .empty body []])) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 3 _ hTag3]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel k _ hkLt]; dsimp only
  rw [execInstrsAppend, execI64Eq mod fuel tag k [] ls mem hTagLt hkLt]; dsimp only
  rw [hNe]; dsimp only [cond]
  rw [execIfElseFalse mod fuel 0 [] ls mem .empty body [] (condBoolEqZero rfl), execInstrsNil]; rfl

private theorem execWasmCaseTake (mod : WModule) (fuel tag : Nat) (body : List WInstr)
    (ls : List WVal) (mem : WMem) (res : WStepResult)
    (hTag3 : listGetOpt ls 3 = some (.i64 tag))
    (hTagLt : tag < u64Mod)
    (hBody : execInstrs mod fuel { stack := [], locals := ls, mem := mem } body = res)
    (hRetOrNorm : (∃ st, res = .ret st) ∨ (∃ st, res = .normal st)) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem } (wasmCase tag body) = res := by
  rw [show wasmCase tag body = [.localGet 3] ++ ([.i64Const tag] ++ ([.i64Eq] ++ [.ifElse .empty body []])) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 3 _ hTag3]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel tag _ hTagLt]; dsimp only
  rw [execInstrsAppend, execI64Eq mod fuel tag tag [] ls mem hTagLt hTagLt]; dsimp only
  rw [natEqRefl tag]; dsimp only [cond]
  rw [execIfElseTrue mod fuel 1 [] ls mem .empty body [] (condBoolNeZero rfl), hBody]
  cases hRetOrNorm with
  | inl h => obtain ⟨st, rfl⟩ := h; rfl
  | inr h => obtain ⟨st, rfl⟩ := h; rfl

/-! ### `memHasGovState` Copy Frame Lemma -/

private theorem memHasGovStateCopy (m mOut : WMem) (sPtr oPtr : Nat) (s : GovRuntimeState)
    (hS : memHasGovState m sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (_hPages : mOut.pages = m.pages)
    (hCopied : ∀ k, k < govStateWords → loadU64LE mOut (oPtr + k * 8) = loadU64LE m (sPtr + k * 8)) :
    memHasGovState mOut oPtr s := by
  have hCopyOff : ∀ off v, off + 8 ≤ govStateSize → off % 8 = 0 →
      loadU64LE m (sPtr + off) = some v → loadU64LE mOut (oPtr + off) = some v := by
    intro off v hLe hMod hL
    have hK : off = (off / 8) * 8 := by
      exact zEqMul8OfMod8Zero hMod
    have hKLt : off / 8 < govStateWords := by
      have h1 : (off / 8) * 8 + 8 ≤ 1024 * 8 := hK ▸ hLe
      have h2 : (off / 8 + 1) * 8 ≤ 1024 * 8 := by rw [addMulSplit, Nat.one_mul]; exact h1
      exact Nat.le_of_mul_le_mul_right h2 (natBltTrueIff.mp (rfl : Nat.blt 0 8 = true))
    have := hCopied (off / 8) hKLt
    rw [← hK] at this; exact this.trans hL
  have hCopyOffAdd : ∀ base off v, base + off + 8 ≤ govStateSize → base % 8 = 0 → off % 8 = 0 →
      loadU64LE m (sPtr + base + off) = some v → loadU64LE mOut (oPtr + base + off) = some v := by
    intro base off v hLe hMB hMO hL
    have hM : (base + off) % 8 = 0 := zAddMod8Zero hMB hMO
    have hLe' : (base + off) + 8 ≤ govStateSize := hLe
    have hL' : loadU64LE m (sPtr + (base + off)) = some v := by rw [← Nat.add_assoc]; exact hL
    have hR := hCopyOff (base + off) v hLe' hM hL'
    rw [← Nat.add_assoc] at hR; exact hR
  have hModAdd : ∀ a b, a % 8 = 0 → b % 8 = 0 → (a + b) % 8 = 0 := by
    intro a b ha hb; exact zAddMod8Zero ha hb
  have hNatCopy : ∀ base len xs, base + len * 8 ≤ govStateSize → base % 8 = 0 →
      xs.length ≤ len → memHasNatList m (sPtr + base) xs → memHasNatList mOut (oPtr + base) xs := by
    intro base len xs hEnd hMod hLen hL
    induction xs generalizing base len with
    | nil => trivial
    | cons x xs ih =>
      have hLen1 : xs.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * 8 = 8 + l' * 8 := by rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hTailEnd : (base + 8) + l' * 8 ≤ govStateSize := by rw [Nat.add_assoc]; exact hEnd
        refine ⟨hCopyOff base x hB8 hMod hL.1, ?_⟩
        have hRec := ih (base + 8) l' hTailEnd (hModAdd base 8 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  have hPairCopy : ∀ base len xs, base + len * pairEntrySize ≤ govStateSize → base % 8 = 0 →
      xs.length ≤ len → memHasPairList m (sPtr + base) xs → memHasPairList mOut (oPtr + base) xs := by
    intro base len xs hEnd hMod hLen hL
    induction xs generalizing base len with
    | nil => trivial
    | cons p xs ih =>
      have hLen1 : xs.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * pairEntrySize = 16 + l' * pairEntrySize := by
          dsimp only [pairEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB16 : base + 16 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) base) hB16
        refine ⟨hCopyOff base p.1 hB8 hMod hL.1,
                hCopyOffAdd base 8 p.2 hB16 hMod rfl hL.2.1,
                ?_⟩
        have hRec := ih (base + 16) l' (by rw [Nat.add_assoc]; exact hEnd) (hModAdd base 16 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  have hOblCopy : ∀ base len os, base + len * oblEntrySize ≤ govStateSize → base % 8 = 0 →
      os.length ≤ len → memHasOblList m (sPtr + base) os → memHasOblList mOut (oPtr + base) os := by
    intro base len os hEnd hMod hLen hL
    induction os generalizing base len with
    | nil => trivial
    | cons o os ih =>
      have hLen1 : os.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * oblEntrySize = 32 + l' * oblEntrySize := by
          dsimp only [oblEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB32 : base + 32 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) base) hB32
        have hB16 : base + 8 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) base) hB32
        have hB24 : base + 16 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) base) hB32
        have hB32' : base + 24 + 8 ≤ govStateSize := hB32
        refine ⟨⟨hCopyOff base o.oblId hB8 hMod hL.1.1,
                 hCopyOffAdd base 8 o.semanticSpecDigest hB16 hMod rfl hL.1.2.1,
                 hCopyOffAdd base 16 o.deadline hB24 hMod rfl hL.1.2.2.1,
                 hCopyOffAdd base 24 (boolToU64 o.discharged) hB32' hMod rfl hL.1.2.2.2⟩,
                ?_⟩
        have hRec := ih (base + 32) l' (by rw [Nat.add_assoc]; exact hEnd) (hModAdd base 32 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  have hDepCopy : ∀ base len ds, base + len * depEntrySize ≤ govStateSize → base % 8 = 0 →
      ds.length ≤ len → memHasDepList m (sPtr + base) ds → memHasDepList mOut (oPtr + base) ds := by
    intro base len ds hEnd hMod hLen hL
    induction ds generalizing base len with
    | nil => trivial
    | cons d ds ih =>
      have hLen1 : ds.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * depEntrySize = 88 + l' * depEntrySize := by
          dsimp only [depEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB88 : base + 88 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 88 |>.mp rfl) base) hB88
        have hB16 : base + 8 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 88 |>.mp rfl) base) hB88
        have hB24 : base + 16 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 88 |>.mp rfl) base) hB88
        have hBArr : (base + 24) + maxInnerDeps * 8 ≤ govStateSize := hB88
        refine ⟨⟨hL.1.1,
                 hCopyOff base d.depId hB8 hMod hL.1.2.1,
                 hCopyOffAdd base 8 (boolToU64 d.attested) hB16 hMod rfl hL.1.2.2.1,
                 hCopyOffAdd base 16 d.upstreamDeps.length hB24 hMod rfl hL.1.2.2.2.1,
                 by have hR := hNatCopy (base + 24) maxInnerDeps d.upstreamDeps hBArr (hModAdd base 24 hMod rfl) hL.1.1 (by rw [← Nat.add_assoc]; exact hL.1.2.2.2.2); rw [← Nat.add_assoc] at hR; exact hR⟩,
                ?_⟩
        have hRec := ih (base + 88) l' (by rw [Nat.add_assoc]; exact hEnd) (hModAdd base 88 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  have hRcptCopy : ∀ base len rs, base + len * receiptEntrySize ≤ govStateSize → base % 8 = 0 →
      rs.length ≤ len → memHasReceiptList m (sPtr + base) rs → memHasReceiptList mOut (oPtr + base) rs := by
    intro base len rs hEnd hMod hLen hL
    induction rs generalizing base len with
    | nil => trivial
    | cons r rs ih =>
      have hLen1 : rs.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * receiptEntrySize = 104 + l' * receiptEntrySize := by
          dsimp only [receiptEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB104 : base + 104 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 104 |>.mp rfl) base) hB104
        have hB16 : base + 8 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 104 |>.mp rfl) base) hB104
        have hB24 : base + 16 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 104 |>.mp rfl) base) hB104
        have hB32 : base + 24 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 104 |>.mp rfl) base) hB104
        have hB40 : base + 32 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 104 |>.mp rfl) base) hB104
        have hBArr : (base + 40) + maxInnerDeps * 8 ≤ govStateSize := hB104
        refine ⟨⟨hL.1.1,
                 hCopyOff base r.tokenAttemptId hB8 hMod hL.1.2.1,
                 hCopyOffAdd base 8 r.tokenEpoch hB16 hMod rfl hL.1.2.2.1,
                 hCopyOffAdd base 16 r.tokenFenceSeq hB24 hMod rfl hL.1.2.2.2.1,
                 hCopyOffAdd base 24 (boolToU64 r.attestedOk) hB32 hMod rfl hL.1.2.2.2.2.1,
                 hCopyOffAdd base 32 r.tokenDeps.length hB40 hMod rfl hL.1.2.2.2.2.2.1,
                 by have hR := hNatCopy (base + 40) maxInnerDeps r.tokenDeps hBArr (hModAdd base 40 hMod rfl) hL.1.1 (by rw [← Nat.add_assoc]; exact hL.1.2.2.2.2.2.2); rw [← Nat.add_assoc] at hR; exact hR⟩,
                ?_⟩
        have hRec := ih (base + 104) l' (by rw [Nat.add_assoc]; exact hEnd) (hModAdd base 104 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  have hPendCopy : ∀ base len ps, base + len * pendingEntrySize ≤ govStateSize → base % 8 = 0 →
      ps.length ≤ len → memHasPendingList m (sPtr + base) ps → memHasPendingList mOut (oPtr + base) ps := by
    intro base len ps hEnd hMod hLen hL
    induction ps generalizing base len with
    | nil => trivial
    | cons p ps ih =>
      have hLen1 : ps.length + 1 ≤ len := hLen
      cases len with
      | zero => exact absurd hLen1 (Nat.not_succ_le_zero _)
      | succ l' =>
        have hStep : (l' + 1) * pendingEntrySize = 104 + l' * pendingEntrySize := by
          dsimp only [pendingEntrySize]; rw [addMulSplit, Nat.one_mul, Nat.add_comm]
        rw [hStep] at hEnd
        have hB104 : base + 104 ≤ govStateSize := Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hEnd)
        have hB8 : base + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 104 |>.mp rfl) base) hB104
        have hB16 : base + 8 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 104 |>.mp rfl) base) hB104
        have hB24 : base + 16 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 104 |>.mp rfl) base) hB104
        have hB32 : base + 24 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 104 |>.mp rfl) base) hB104
        have hB40 : base + 32 + 8 ≤ govStateSize := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 104 |>.mp rfl) base) hB104
        have hBArr : (base + 40) + maxInnerDeps * 8 ≤ govStateSize := hB104
        refine ⟨⟨hL.1.1,
                 hCopyOff base p.attemptId hB8 hMod hL.1.2.1,
                 hCopyOffAdd base 8 p.stageEpoch hB16 hMod rfl hL.1.2.2.1,
                 hCopyOffAdd base 16 (stageTag p.stage) hB24 hMod rfl hL.1.2.2.2.1,
                 hCopyOffAdd base 24 p.fenceSeq hB32 hMod rfl hL.1.2.2.2.2.1,
                 hCopyOffAdd base 32 p.deps.length hB40 hMod rfl hL.1.2.2.2.2.2.1,
                 by have hR := hNatCopy (base + 40) maxInnerDeps p.deps hBArr (hModAdd base 40 hMod rfl) hL.1.1 (by rw [← Nat.add_assoc]; exact hL.1.2.2.2.2.2.2); rw [← Nat.add_assoc] at hR; exact hR⟩,
                ?_⟩
        have hRec := ih (base + 104) l' (by rw [Nat.add_assoc]; exact hEnd) (hModAdd base 104 hMod rfl) (Nat.le_of_succ_le_succ hLen1) (by rw [← Nat.add_assoc]; exact hL.2)
        rw [← Nat.add_assoc] at hRec; exact hRec
  rcases hS with
    ⟨_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hOEnd, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hCopyOff offClock _ (natBleTrueIff _ _ |>.mp rfl) rfl l0,
    hCopyOff offSeq _ (natBleTrueIff _ _ |>.mp rfl) rfl l8,
    hCopyOff offStageEpoch _ (natBleTrueIff _ _ |>.mp rfl) rfl l16,
    hCopyOff offAvailTag _ (natBleTrueIff _ _ |>.mp rfl) rfl l24,
    hCopyOff offAvailAid _ (natBleTrueIff _ _ |>.mp rfl) rfl l32,
    hCopyOff offSuspended _ (natBleTrueIff _ _ |>.mp rfl) rfl l40,
    hCopyOff offValidUntil _ (natBleTrueIff _ _ |>.mp rfl) rfl l48,
    hCopyOff offBrakeTag _ (natBleTrueIff _ _ |>.mp rfl) rfl l56,
    hCopyOff offBrakeUntil _ (natBleTrueIff _ _ |>.mp rfl) rfl l64,
    hCopyOff offSunsetDuration _ (natBleTrueIff _ _ |>.mp rfl) rfl l72,
    hCopyOff offReinvokeBudget _ (natBleTrueIff _ _ |>.mp rfl) rfl l80,
    hCopyOff offQuorum _ (natBleTrueIff _ _ |>.mp rfl) rfl l88,
    hCopyOff offActiveDepsLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l96,
    hCopyOff offLineageLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l104,
    hCopyOff offTaintLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l112,
    hCopyOff offClearedLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l120,
    hCopyOff offAuditLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l128,
    hCopyOff offUsedAidLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l136,
    hCopyOff offContestLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l144,
    hCopyOff offOblLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l152,
    hCopyOff offDepRegLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l160,
    hCopyOff offConsumedLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l168,
    hCopyOff offPendingLen _ (natBleTrueIff _ _ |>.mp rfl) rfl l176,
    hNatCopy offActiveDeps maxActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) rfl b1 a1,
    hNatCopy offLineage maxLineage _ (natBleTrueIff _ _ |>.mp rfl) rfl b2 a2,
    hPairCopy offTaint maxTaints _ (natBleTrueIff _ _ |>.mp rfl) rfl b3 a3,
    hPairCopy offCleared maxCleared _ (natBleTrueIff _ _ |>.mp rfl) rfl b4 a4,
    hPairCopy offAudit maxAudits _ (natBleTrueIff _ _ |>.mp rfl) rfl b5 a5,
    hNatCopy offUsedAids maxUsedAids _ (natBleTrueIff _ _ |>.mp rfl) rfl b6 a6,
    hNatCopy offContest maxContest _ (natBleTrueIff _ _ |>.mp rfl) rfl b7 a7,
    hOblCopy offObls maxObls _ (natBleTrueIff _ _ |>.mp rfl) rfl b8 a8,
    hDepCopy offDepReg maxDeps _ (natBleTrueIff _ _ |>.mp rfl) rfl b9 a9,
    hRcptCopy offConsumed maxReceipts _ (natBleTrueIff _ _ |>.mp rfl) rfl b10 a10,
    hPendCopy offPending maxPending _ (natBleTrueIff _ _ |>.mp rfl) rfl b11 a11⟩

/-! ### `fnValidateInputs` Exact Proofs (Valid & Fail-Closed) -/

private theorem availTagLe4 (av : Availability) : availTag av ≤ 4 := by
  cases av <;> exact (natBleTrueIff _ 4).mp rfl

private theorem boolToU64Le1 (b : Bool) : boolToU64 b ≤ 1 := by
  cases b <;> exact (natBleTrueIff _ 1).mp rfl

private theorem brakeTagLe2 (bs : BrakeStatus) : brakeTag bs ≤ 2 := by
  cases bs <;> exact (natBleTrueIff _ 2).mp rfl

private theorem stageTagLe2 (st : AttemptStage) : stageTag st ≤ 2 := by
  cases st <;> exact (natBleTrueIff _ 2).mp rfl

private theorem actionTagLe20 (a : GovAction) : actionTag a ≤ 20 := by
  cases a <;> exact (natBleTrueIff _ 20).mp rfl

private theorem memByteSizeGePage {mem : WMem} (hPages : 1 ≤ mem.pages) : govMemPageBytes ≤ memByteSize mem := by
  unfold memByteSize govMemPageBytes
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul 65536).symm) (Nat.mul_le_mul_right 65536 hPages)

private theorem loadU64LESomeOfInBounds {mem : WMem} {addr : Nat}
    (hPages : 1 ≤ mem.pages) (hEnd : addr + 8 ≤ govMemPageBytes) :
    ∃ v, loadU64LE mem addr = some v ∧ v < u64Mod := by
  have hBle : Nat.ble (addr + 8) (memByteSize mem) = true :=
    (natBleTrueIff _ _).mpr (Nat.le_trans hEnd (memByteSizeGePage hPages))
  have hL : loadU64LE mem addr = some (loadBytesLE mem addr 8) := by
    unfold loadU64LE; rw [hBle]; rfl
  exact ⟨loadBytesLE mem addr 8, hL, loadU64LELt hL⟩

private theorem execI32GtURet0 (mod : WModule) (fuel idx bound : Nat) (ls : List WVal) (mem : WMem)
    (v : Nat) (hGet : listGetOpt ls idx = some (.i32 v))
    (hv : v < u32Mod) (hb : bound < u32Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet idx, .i32Const bound, .i32GtU, .ifElse .empty [.i32Const 0, .ret] []] =
      cond (Nat.blt bound v)
        (.ret { stack := [.i32 0], locals := ls, mem := mem })
        (.normal { stack := [], locals := ls, mem := mem }) := by
  rw [show ([.localGet idx, .i32Const bound, .i32GtU, .ifElse .empty [.i32Const 0, .ret] []] : List WInstr) =
      [.localGet idx] ++ ([.i32Const bound] ++ ([.i32GtU] ++ [.ifElse .empty [.i32Const 0, .ret] []])) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel idx _ hGet]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel bound _ hb]; dsimp only
  rw [execInstrsAppend, execI32GtU mod fuel v bound [] ls mem hv hb]; dsimp only
  exact execIfElseRet0 mod fuel (Nat.blt bound v) [] ls mem

private theorem execI64LoadGtURet0 (mod : WModule) (fuel idx off bound v : Nat) (ls : List WVal) (mem : WMem)
    (ptr : Nat) (hGet : listGetOpt ls idx = some (.i32 ptr))
    (hPtr32 : ptr < u32Mod) (hLoad : loadU64LE mem (ptr + off) = some v) (hb : bound < u64Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet idx, .i64Load off, .i64Const bound, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] =
      cond (Nat.blt bound v)
        (.ret { stack := [.i32 0], locals := ls, mem := mem })
        (.normal { stack := [], locals := ls, mem := mem }) := by
  rw [show ([.localGet idx, .i64Load off, .i64Const bound, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] : List WInstr) =
      [.localGet idx] ++ ([.i64Load off] ++ ([.i64Const bound] ++ ([.i64GtU] ++ [.ifElse .empty [.i32Const 0, .ret] []]))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel idx _ hGet]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off ptr v _ _ _ hPtr32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel bound _ hb]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel v bound [] ls mem (loadU64LELt hLoad) hb]; dsimp only
  exact execIfElseRet0 mod fuel (Nat.blt bound v) [] ls mem

private theorem execI64LoadGtURet0_i64 (mod : WModule) (fuel idx off bound v : Nat) (ls : List WVal) (mem : WMem)
    (ptr : Nat) (hGet : listGetOpt ls idx = some (.i32 ptr))
    (hPtr32 : ptr < u32Mod) (hLoad : loadU64LE mem (ptr + off) = some v) (hb : bound < u64Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet idx, .i64Load off, .i64Const bound, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []] =
      cond (Nat.blt bound v)
        (.ret { stack := [.i64 0], locals := ls, mem := mem })
        (.normal { stack := [], locals := ls, mem := mem }) := by
  rw [show ([.localGet idx, .i64Load off, .i64Const bound, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []] : List WInstr) =
      [.localGet idx] ++ ([.i64Load off] ++ ([.i64Const bound] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel idx _ hGet]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off ptr v _ _ _ hPtr32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel bound _ hb]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel v bound [] ls mem (loadU64LELt hLoad) hb]; dsimp only
  exact execIfElseBoolRetI64Val mod fuel (Nat.blt bound v) 0 [] ls mem u64ModPos

private theorem execI64LoadGeURet0_i64 (mod : WModule) (fuel idx off bound v : Nat) (ls : List WVal) (mem : WMem)
    (ptr : Nat) (hGet : listGetOpt ls idx = some (.i32 ptr))
    (hPtr32 : ptr < u32Mod) (hLoad : loadU64LE mem (ptr + off) = some v) (hb : bound < u64Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet idx, .i64Load off, .i64Const bound, .i64GeU, .ifElse .empty [.i64Const 0, .ret] []] =
      cond (Nat.ble bound v)
        (.ret { stack := [.i64 0], locals := ls, mem := mem })
        (.normal { stack := [], locals := ls, mem := mem }) := by
  rw [show ([.localGet idx, .i64Load off, .i64Const bound, .i64GeU, .ifElse .empty [.i64Const 0, .ret] []] : List WInstr) =
      [.localGet idx] ++ ([.i64Load off] ++ ([.i64Const bound] ++ ([.i64GeU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel idx _ hGet]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off ptr v _ _ _ hPtr32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel bound _ hb]; dsimp only
  rw [execInstrsAppend, execI64GeU mod fuel v bound [] ls mem (loadU64LELt hLoad) hb]; dsimp only
  exact execIfElseBoolRetI64Val mod fuel (Nat.ble bound v) 0 [] ls mem u64ModPos

private theorem execDisjCheck (mod : WModule) (fuel pIdx oIdx pSz oSz p o : Nat)
    (ls : List WVal) (mem : WMem)
    (hGetP : listGetOpt ls pIdx = some (.i32 p))
    (hGetO : listGetOpt ls oIdx = some (.i32 o))
    (hP32 : p < u32Mod) (hO32 : o < u32Mod)
    (hPSz32 : pSz < u32Mod) (hOSz32 : oSz < u32Mod)
    (hPSum32 : p + pSz < u32Mod) (hOSum32 : o + oSz < u32Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet pIdx, .i32Const pSz, .i32Add, .localGet oIdx, .i32LeU,
        .localGet oIdx, .i32Const oSz, .i32Add, .localGet pIdx, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [] ] =
      cond (!(Nat.ble (p + pSz) o || Nat.ble (o + oSz) p))
        (.ret { stack := [.i32 0], locals := ls, mem := mem })
        (.normal { stack := [], locals := ls, mem := mem }) := by
  rw [show ([ .localGet pIdx, .i32Const pSz, .i32Add, .localGet oIdx, .i32LeU,
        .localGet oIdx, .i32Const oSz, .i32Add, .localGet pIdx, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
      [.localGet pIdx] ++ ([.i32Const pSz] ++ ([.i32Add] ++ ([.localGet oIdx] ++ ([.i32LeU] ++
      ([.localGet oIdx] ++ ([.i32Const oSz] ++ ([.i32Add] ++ ([.localGet pIdx] ++ ([.i32LeU] ++
      ([.i32Or] ++ ([.i32Eqz] ++ [.ifElse .empty [.i32Const 0, .ret] []]))))))))))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel pIdx _ hGetP]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel pSz _ hPSz32]; dsimp only
  rw [execInstrsAppend, execI32Add mod fuel p pSz [] ls mem hP32 hPSz32 hPSum32]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel oIdx _ hGetO]; dsimp only
  rw [execInstrsAppend, execI32LeU mod fuel (p + pSz) o [] ls mem hPSum32 hO32]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel oIdx _ hGetO]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel oSz _ hOSz32]; dsimp only
  rw [execInstrsAppend, execI32Add mod fuel o oSz _ ls mem hO32 hOSz32 hOSum32]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel pIdx _ hGetP]; dsimp only
  rw [execInstrsAppend, execI32LeU mod fuel (o + oSz) p _ ls mem hOSum32 hP32]; dsimp only
  rw [execInstrsAppend, execI32OrBool mod fuel _ _ [] ls mem]; dsimp only
  rw [execInstrsAppend, execI32EqzBool mod fuel _ [] ls mem]; dsimp only
  exact execIfElseRet0 mod fuel _ [] ls mem

private theorem bltFalseOfLe {a b : Nat} (h : a ≤ b) : Nat.blt b a = false := by
  cases hB : Nat.blt b a with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (natBltTrueIff.mp hB))

private theorem bltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  natBltTrueIff.mpr h

private theorem leOfBltFalse {a b : Nat} (h : Nat.blt b a = false) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | Or.inl hLt => False.elim (by rw [bltTrueOfLt hLt] at h; cases h)
  | Or.inr hGe => hGe

private theorem execValidateInputsHeaderFailOrPass (mod : WModule) (fuel sPtr aPtr oPtr : Nat)
    (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hSP32 : sPtr < u32Mod) (hAP32 : aPtr < u32Mod) (hOP32 : oPtr < u32Mod) :
    let hdr :=
      [ .localGet 0, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const maxActionPtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 2, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i32Const govStateSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 0, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const govActionSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 1, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offAvailTag, .i64Const 4, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offSuspended, .i64Const 1, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offBrakeTag, .i64Const 2, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offActiveDepsLen, .i64Const maxActiveDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offClearedLen, .i64Const maxCleared, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offContestLen, .i64Const maxContest, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offOblLen, .i64Const maxObls, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i64Load offActTag, .i64Const 20, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [] ]
    let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i32 0, .i32 0, .i32 0]
    let validHdr : Prop :=
      sPtr + govStateSize ≤ govMemPageBytes ∧
      aPtr + govActionSize ≤ govMemPageBytes ∧
      oPtr + govStateSize ≤ govMemPageBytes ∧
      (sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr) ∧
      (aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr) ∧
      (∀ v, loadU64LE mem (sPtr + offAvailTag) = some v → v ≤ 4) ∧
      (∀ v, loadU64LE mem (sPtr + offSuspended) = some v → v ≤ 1) ∧
      (∀ v, loadU64LE mem (sPtr + offBrakeTag) = some v → v ≤ 2) ∧
      (∀ v, loadU64LE mem (sPtr + offActiveDepsLen) = some v → v ≤ maxActiveDeps) ∧
      (∀ v, loadU64LE mem (sPtr + offLineageLen) = some v → v ≤ maxLineage) ∧
      (∀ v, loadU64LE mem (sPtr + offTaintLen) = some v → v ≤ maxTaints) ∧
      (∀ v, loadU64LE mem (sPtr + offClearedLen) = some v → v ≤ maxCleared) ∧
      (∀ v, loadU64LE mem (sPtr + offAuditLen) = some v → v ≤ maxAudits) ∧
      (∀ v, loadU64LE mem (sPtr + offUsedAidLen) = some v → v ≤ maxUsedAids) ∧
      (∀ v, loadU64LE mem (sPtr + offContestLen) = some v → v ≤ maxContest) ∧
      (∀ v, loadU64LE mem (sPtr + offOblLen) = some v → v ≤ maxObls) ∧
      (∀ v, loadU64LE mem (sPtr + offDepRegLen) = some v → v ≤ maxDeps) ∧
      (∀ v, loadU64LE mem (sPtr + offConsumedLen) = some v → v ≤ maxReceipts) ∧
      (∀ v, loadU64LE mem (sPtr + offPendingLen) = some v → v ≤ maxPending) ∧
      (∀ v, loadU64LE mem (aPtr + offActTag) = some v → v ≤ 20)
    (validHdr → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } hdr =
      .normal { stack := [], locals := ls0, mem := mem }) ∧
    (¬ validHdr → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } hdr =
      .ret { stack := [.i32 0], locals := ls0, mem := mem }) := by
  intro hdr ls0 validHdr
  have hCheck : ∀ (tail : List WInstr) (p : Bool) (P : Prop)
      (hE : (p = false ↔ P))
      (hNext : P → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } tail =
        .normal { stack := [], locals := ls0, mem := mem })
      (hFail : ¬ P → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } tail =
        .ret { stack := [.i32 0], locals := ls0, mem := mem }),
      (P → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } tail =
        .normal { stack := [], locals := ls0, mem := mem }) := fun _ _ _ _ hN _ => hN
  have hStep : ∀ (a b : List WInstr) (flag : Bool),
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem } a =
        cond flag (.ret { stack := [.i32 0], locals := ls0, mem := mem })
                  (.normal { stack := [], locals := ls0, mem := mem }) →
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem } (a ++ b) =
        cond flag (.ret { stack := [.i32 0], locals := ls0, mem := mem })
                  (execInstrs mod fuel { stack := [], locals := ls0, mem := mem } b) := by
    intro a b flag hA
    rw [execInstrsAppend, hA]
    cases flag <;> rfl
  have hMS32 := constLtU32 maxStatePtr rfl
  have hMA32 := constLtU32 maxActionPtr rfl
  have hGS32 := constLtU32 govStateSize rfl
  have hGA32 := constLtU32 govActionSize rfl
  have h1 := execI32GtURet0 mod fuel 0 maxStatePtr ls0 mem sPtr rfl hSP32 hMS32
  have h2 := execI32GtURet0 mod fuel 1 maxActionPtr ls0 mem aPtr rfl hAP32 hMA32
  have h3 := execI32GtURet0 mod fuel 2 maxStatePtr ls0 mem oPtr rfl hOP32 hMS32
  have hAddBound : ∀ {p sz mx : Nat}, p ≤ mx → mx + sz = govMemPageBytes → p + sz ≤ govMemPageBytes := by
    intro p sz mx hp hsum; rw [← hsum]; exact Nat.add_le_add_right hp sz
  have hHdrSplit : hdr =
      [.localGet 0, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 1, .i32Const maxActionPtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 2, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i32Const govStateSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 0, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 1, .i32Const govActionSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 1, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offAvailTag, .i64Const 4, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offSuspended, .i64Const 1, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offBrakeTag, .i64Const 2, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offActiveDepsLen, .i64Const maxActiveDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offClearedLen, .i64Const maxCleared, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offContestLen, .i64Const maxContest, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offOblLen, .i64Const maxObls, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      ([.localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++
      [.localGet 1, .i64Load offActTag, .i64Const 20, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []])))))))))))))))))) := rfl
  -- Helper: evaluate a single u64 bound check against `loadU64LESomeOfInBounds`
  have hU64Fail : ∀ (idx off bound : Nat) (ptr : Nat) (rest : List WInstr),
      listGetOpt ls0 idx = some (.i32 ptr) → ptr < u32Mod →
      ptr + off + 8 ≤ govMemPageBytes → bound < u64Mod →
      ∃ v, loadU64LE mem (ptr + off) = some v ∧
        execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([.localGet idx, .i64Load off, .i64Const bound, .i64GtU, .ifElse .empty [.i32Const 0, .ret] []] ++ rest) =
          cond (Nat.blt bound v)
            (.ret { stack := [.i32 0], locals := ls0, mem := mem })
            (execInstrs mod fuel { stack := [], locals := ls0, mem := mem } rest) := by
    intro idx off bound ptr rest hG hP32 hEnd hB
    obtain ⟨v, hL, _⟩ := loadU64LESomeOfInBounds hPages hEnd
    exact ⟨v, hL, hStep _ rest _ (execI64LoadGtURet0 mod fuel idx off bound v ls0 mem ptr hG hP32 hL hB)⟩
  have hBoth : (validHdr → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } hdr =
      .normal { stack := [], locals := ls0, mem := mem }) ∧
    (¬ validHdr → execInstrs mod fuel { stack := [], locals := ls0, mem := mem } hdr =
      .ret { stack := [.i32 0], locals := ls0, mem := mem }) := by
    rw [hHdrSplit]
    rw [hStep _ _ _ h1]
    cases hS1 : Nat.blt maxStatePtr sPtr with
    | true =>
      exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (leOfAddLeAddRight _ hV.1) (natBltTrueIff.mp hS1)),
             fun _ => rfl⟩
    | false =>
      have hSL : sPtr ≤ maxStatePtr := by
        exact leOfBltFalse hS1
      have hSEnd : sPtr + govStateSize ≤ govMemPageBytes := hAddBound hSL rfl
      rw [hStep _ _ _ h2]
      cases hA1 : Nat.blt maxActionPtr aPtr with
      | true =>
        exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (leOfAddLeAddRight _ hV.2.1) (natBltTrueIff.mp hA1)),
               fun _ => rfl⟩
      | false =>
        have hAL : aPtr ≤ maxActionPtr := by
          exact leOfBltFalse hA1
        have hAEnd : aPtr + govActionSize ≤ govMemPageBytes := hAddBound hAL rfl
        rw [hStep _ _ _ h3]
        cases hO1 : Nat.blt maxStatePtr oPtr with
        | true =>
          exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (leOfAddLeAddRight _ hV.2.2.1) (natBltTrueIff.mp hO1)),
                 fun _ => rfl⟩
        | false =>
          have hOL : oPtr ≤ maxStatePtr := by
            exact leOfBltFalse hO1
          have hOEnd : oPtr + govStateSize ≤ govMemPageBytes := hAddBound hOL rfl
          have hD1 := execDisjCheck mod fuel 0 2 govStateSize govStateSize sPtr oPtr ls0 mem rfl rfl hSP32 hOP32 hGS32 hGS32 (u32LeOfLePage hSEnd) (u32LeOfLePage hOEnd)
          rw [hStep _ _ _ hD1]
          cases hDSO : (Nat.ble (sPtr + govStateSize) oPtr || Nat.ble (oPtr + govStateSize) sPtr) with
          | false =>
            rw [Bool.not_false]; dsimp only [cond]
            have hNotSO : ¬ (sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr) := by
              intro h; cases h with
              | inl hl => rw [(natBleTrueIff _ _).mpr hl] at hDSO; cases hDSO
              | inr hr => rw [(natBleTrueIff _ _).mpr hr, Bool.or_true] at hDSO; cases hDSO
            exact ⟨fun hV => False.elim (hNotSO hV.2.2.2.1), fun _ => rfl⟩
          | true =>
            rw [Bool.not_true]; dsimp only [cond]
            have hSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr := by
              cases hL : Nat.ble (sPtr + govStateSize) oPtr with
              | true => exact Or.inl ((natBleTrueIff _ _).mp hL)
              | false =>
                rw [hL, Bool.false_or] at hDSO
                exact Or.inr ((natBleTrueIff _ _).mp hDSO)
            have hD2 := execDisjCheck mod fuel 1 2 govActionSize govStateSize aPtr oPtr ls0 mem rfl rfl hAP32 hOP32 hGA32 hGS32 (u32LeOfLePage hAEnd) (u32LeOfLePage hOEnd)
            rw [hStep _ _ _ hD2]
            cases hDAO : (Nat.ble (aPtr + govActionSize) oPtr || Nat.ble (oPtr + govStateSize) aPtr) with
            | false =>
              rw [Bool.not_false]; dsimp only [cond]
              have hNotAO : ¬ (aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr) := by
                intro h; cases h with
                | inl hl => rw [(natBleTrueIff _ _).mpr hl] at hDAO; cases hDAO
                | inr hr => rw [(natBleTrueIff _ _).mpr hr, Bool.or_true] at hDAO; cases hDAO
              exact ⟨fun hV => False.elim (hNotAO hV.2.2.2.2.1), fun _ => rfl⟩
            | true =>
              rw [Bool.not_true]; dsimp only [cond]
              have hAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr := by
                cases hL : Nat.ble (aPtr + govActionSize) oPtr with
                | true => exact Or.inl ((natBleTrueIff _ _).mp hL)
                | false =>
                  rw [hL, Bool.false_or] at hDAO
                  exact Or.inr ((natBleTrueIff _ _).mp hDAO)
              have hSOff : ∀ off, off + 8 ≤ govStateSize → sPtr + off + 8 ≤ govMemPageBytes :=
                fun off hO => Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hO sPtr) hSEnd
              have hAOff : ∀ off, off + 8 ≤ govActionSize → aPtr + off + 8 ≤ govMemPageBytes :=
                fun off hO => Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hO aPtr) hAEnd
              obtain ⟨v24, hL24, hR24⟩ := hU64Fail 0 offAvailTag 4 sPtr _ rfl hSP32 (hSOff offAvailTag (natBleTrueIff _ _ |>.mp rfl)) (ltU64 4 rfl)
              rw [hR24]
              cases h24 : Nat.blt 4 v24 with
              | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.1 v24 hL24) (natBltTrueIff.mp h24)), fun _ => rfl⟩
              | false =>
                have h24Le : ∀ v, loadU64LE mem (sPtr + offAvailTag) = some v → v ≤ 4 := fun v hL => by
                  rw [hL24] at hL; injection hL with hv; subst hv
                  exact leOfBltFalse h24
                obtain ⟨v40, hL40, hR40⟩ := hU64Fail 0 offSuspended 1 sPtr _ rfl hSP32 (hSOff offSuspended (natBleTrueIff _ _ |>.mp rfl)) (ltU64 1 rfl)
                rw [hR40]
                cases h40 : Nat.blt 1 v40 with
                | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.1 v40 hL40) (natBltTrueIff.mp h40)), fun _ => rfl⟩
                | false =>
                  have h40Le : ∀ v, loadU64LE mem (sPtr + offSuspended) = some v → v ≤ 1 := fun v hL => by
                    rw [hL40] at hL; injection hL with hv; subst hv
                    exact leOfBltFalse h40
                  obtain ⟨v56, hL56, hR56⟩ := hU64Fail 0 offBrakeTag 2 sPtr _ rfl hSP32 (hSOff offBrakeTag (natBleTrueIff _ _ |>.mp rfl)) (ltU64 2 rfl)
                  rw [hR56]
                  cases h56 : Nat.blt 2 v56 with
                  | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.1 v56 hL56) (natBltTrueIff.mp h56)), fun _ => rfl⟩
                  | false =>
                    have h56Le : ∀ v, loadU64LE mem (sPtr + offBrakeTag) = some v → v ≤ 2 := fun v hL => by
                      rw [hL56] at hL; injection hL with hv; subst hv
                      exact leOfBltFalse h56
                    obtain ⟨v96, hL96, hR96⟩ := hU64Fail 0 offActiveDepsLen maxActiveDeps sPtr _ rfl hSP32 (hSOff offActiveDepsLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxActiveDeps rfl)
                    rw [hR96]
                    cases h96 : Nat.blt maxActiveDeps v96 with
                    | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.1 v96 hL96) (natBltTrueIff.mp h96)), fun _ => rfl⟩
                    | false =>
                      have h96Le : ∀ v, loadU64LE mem (sPtr + offActiveDepsLen) = some v → v ≤ maxActiveDeps := fun v hL => by
                        rw [hL96] at hL; injection hL with hv; subst hv
                        exact leOfBltFalse h96
                      obtain ⟨v104, hL104, hR104⟩ := hU64Fail 0 offLineageLen maxLineage sPtr _ rfl hSP32 (hSOff offLineageLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxLineage rfl)
                      rw [hR104]
                      cases h104 : Nat.blt maxLineage v104 with
                      | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.1 v104 hL104) (natBltTrueIff.mp h104)), fun _ => rfl⟩
                      | false =>
                        have h104Le : ∀ v, loadU64LE mem (sPtr + offLineageLen) = some v → v ≤ maxLineage := fun v hL => by
                          rw [hL104] at hL; injection hL with hv; subst hv
                          exact leOfBltFalse h104
                        obtain ⟨v112, hL112, hR112⟩ := hU64Fail 0 offTaintLen maxTaints sPtr _ rfl hSP32 (hSOff offTaintLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxTaints rfl)
                        rw [hR112]
                        cases h112 : Nat.blt maxTaints v112 with
                        | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.1 v112 hL112) (natBltTrueIff.mp h112)), fun _ => rfl⟩
                        | false =>
                          have h112Le : ∀ v, loadU64LE mem (sPtr + offTaintLen) = some v → v ≤ maxTaints := fun v hL => by
                            rw [hL112] at hL; injection hL with hv; subst hv
                            exact leOfBltFalse h112
                          obtain ⟨v120, hL120, hR120⟩ := hU64Fail 0 offClearedLen maxCleared sPtr _ rfl hSP32 (hSOff offClearedLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxCleared rfl)
                          rw [hR120]
                          cases h120 : Nat.blt maxCleared v120 with
                          | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.1 v120 hL120) (natBltTrueIff.mp h120)), fun _ => rfl⟩
                          | false =>
                            have h120Le : ∀ v, loadU64LE mem (sPtr + offClearedLen) = some v → v ≤ maxCleared := fun v hL => by
                              rw [hL120] at hL; injection hL with hv; subst hv
                              exact leOfBltFalse h120
                            obtain ⟨v128, hL128, hR128⟩ := hU64Fail 0 offAuditLen maxAudits sPtr _ rfl hSP32 (hSOff offAuditLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxAudits rfl)
                            rw [hR128]
                            cases h128 : Nat.blt maxAudits v128 with
                            | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.1 v128 hL128) (natBltTrueIff.mp h128)), fun _ => rfl⟩
                            | false =>
                              have h128Le : ∀ v, loadU64LE mem (sPtr + offAuditLen) = some v → v ≤ maxAudits := fun v hL => by
                                rw [hL128] at hL; injection hL with hv; subst hv
                                exact leOfBltFalse h128
                              obtain ⟨v136, hL136, hR136⟩ := hU64Fail 0 offUsedAidLen maxUsedAids sPtr _ rfl hSP32 (hSOff offUsedAidLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxUsedAids rfl)
                              rw [hR136]
                              cases h136 : Nat.blt maxUsedAids v136 with
                              | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v136 hL136) (natBltTrueIff.mp h136)), fun _ => rfl⟩
                              | false =>
                                have h136Le : ∀ v, loadU64LE mem (sPtr + offUsedAidLen) = some v → v ≤ maxUsedAids := fun v hL => by
                                  rw [hL136] at hL; injection hL with hv; subst hv
                                  exact leOfBltFalse h136
                                obtain ⟨v144, hL144, hR144⟩ := hU64Fail 0 offContestLen maxContest sPtr _ rfl hSP32 (hSOff offContestLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxContest rfl)
                                rw [hR144]
                                cases h144 : Nat.blt maxContest v144 with
                                | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v144 hL144) (natBltTrueIff.mp h144)), fun _ => rfl⟩
                                | false =>
                                  have h144Le : ∀ v, loadU64LE mem (sPtr + offContestLen) = some v → v ≤ maxContest := fun v hL => by
                                    rw [hL144] at hL; injection hL with hv; subst hv
                                    exact leOfBltFalse h144
                                  obtain ⟨v152, hL152, hR152⟩ := hU64Fail 0 offOblLen maxObls sPtr _ rfl hSP32 (hSOff offOblLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxObls rfl)
                                  rw [hR152]
                                  cases h152 : Nat.blt maxObls v152 with
                                  | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v152 hL152) (natBltTrueIff.mp h152)), fun _ => rfl⟩
                                  | false =>
                                    have h152Le : ∀ v, loadU64LE mem (sPtr + offOblLen) = some v → v ≤ maxObls := fun v hL => by
                                      rw [hL152] at hL; injection hL with hv; subst hv
                                      exact leOfBltFalse h152
                                    obtain ⟨v160, hL160, hR160⟩ := hU64Fail 0 offDepRegLen maxDeps sPtr _ rfl hSP32 (hSOff offDepRegLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxDeps rfl)
                                    rw [hR160]
                                    cases h160 : Nat.blt maxDeps v160 with
                                    | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v160 hL160) (natBltTrueIff.mp h160)), fun _ => rfl⟩
                                    | false =>
                                      have h160Le : ∀ v, loadU64LE mem (sPtr + offDepRegLen) = some v → v ≤ maxDeps := fun v hL => by
                                        rw [hL160] at hL; injection hL with hv; subst hv
                                        exact leOfBltFalse h160
                                      obtain ⟨v168, hL168, hR168⟩ := hU64Fail 0 offConsumedLen maxReceipts sPtr _ rfl hSP32 (hSOff offConsumedLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxReceipts rfl)
                                      rw [hR168]
                                      cases h168 : Nat.blt maxReceipts v168 with
                                      | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v168 hL168) (natBltTrueIff.mp h168)), fun _ => rfl⟩
                                      | false =>
                                        have h168Le : ∀ v, loadU64LE mem (sPtr + offConsumedLen) = some v → v ≤ maxReceipts := fun v hL => by
                                          rw [hL168] at hL; injection hL with hv; subst hv
                                          exact leOfBltFalse h168
                                        obtain ⟨v176, hL176, hR176⟩ := hU64Fail 0 offPendingLen maxPending sPtr _ rfl hSP32 (hSOff offPendingLen (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxPending rfl)
                                        rw [hR176]
                                        cases h176 : Nat.blt maxPending v176 with
                                        | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v176 hL176) (natBltTrueIff.mp h176)), fun _ => rfl⟩
                                        | false =>
                                          have h176Le : ∀ v, loadU64LE mem (sPtr + offPendingLen) = some v → v ≤ maxPending := fun v hL => by
                                            rw [hL176] at hL; injection hL with hv; subst hv
                                            exact leOfBltFalse h176
                                          obtain ⟨vAct, hLAct, hRAct⟩ := hU64Fail 1 offActTag 20 aPtr [] rfl hAP32 (hAOff offActTag (natBleTrueIff _ _ |>.mp rfl)) (ltU64 20 rfl)
                                          have hLast := execI64LoadGtURet0 mod fuel 1 offActTag 20 vAct ls0 mem aPtr rfl hAP32 hLAct (ltU64 20 rfl)
                                          rw [hLast]
                                          cases hAct : Nat.blt 20 vAct with
                                          | true => exact ⟨fun hV => False.elim (Nat.not_lt_of_ge (hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vAct hLAct) (natBltTrueIff.mp hAct)), fun _ => rfl⟩
                                          | false =>
                                            have hActLe : ∀ v, loadU64LE mem (aPtr + offActTag) = some v → v ≤ 20 := fun v hL => by
                                              rw [hLAct] at hL; injection hL with hv; subst hv
                                              exact leOfBltFalse hAct
                                            exact ⟨fun _ => rfl, fun hNot => False.elim (hNot ⟨hSEnd, hAEnd, hOEnd, hSO, hAO, h24Le, h40Le, h56Le, h96Le, h104Le, h112Le, h120Le, h128Le, h136Le, h144Le, h152Le, h160Le, h168Le, h176Le, hActLe⟩)⟩
  exact hBoth

/-! ### Full `fnValidateInputs` Proofs & `verifiedGovExecWasm_overflow_fails_closed` -/

private theorem execCheckLoop1 (mod : WModule) (fuel sPtr offArr offLen len entrySz offField bound : Nat)
    (ls : List WVal) (mem : WMem)
    (hSP32 : sPtr < u32Mod) (hOA32 : offArr < u32Mod) (hES32 : entrySz < u32Mod)
    (hBaseEnd : sPtr + offArr + len * entrySz ≤ govMemPageBytes)
    (hLenLoad : loadU64LE mem (sPtr + offLen) = some len)
    (hLen32 : len < u32Mod) (hB64 : bound < u64Mod) (_hOffLe : offField + 8 ≤ entrySz)
    (hLs0 : listGetOpt ls 0 = some (.i32 sPtr)) (hLsLen : ls.length = 6)
    (hFuel : len + 1 ≤ fuel)
    (hAll : ∀ i, i < len → ∃ v, loadU64LE mem (sPtr + offArr + i * entrySz + offField) = some v ∧ v ≤ bound) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([ .localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3 ] ++
         wasmForLoop 4 3
           [ .localGet 0, .i32Const offArr, .i32Add,
             .localGet 4, .i32Const entrySz, .i32Mul, .i32Add,
             .i64Load offField, .i64Const bound, .i64GtU,
             .ifElse .empty [.i32Const 0, .ret] [] ]) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      listGetOpt lsOut 0 = some (.i32 sPtr) ∧ lsOut.length = 6 := by
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls 3 (.i32 len) (hLsLen ▸ (@natBltTrueIff 3 6).mp rfl)
  have hInit : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3] =
      .normal { stack := [], locals := ls3, mem := mem } := by
    rw [show ([.localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offLen] ++ ([.i32WrapI64] ++ [.localSet 3])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ hLs0]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offLen sPtr len _ _ _ hSP32 hLenLoad]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel len _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 3 (.i32 len) [] ls ls3 mem hSet3
  have h0_3 := (listGetOptSetNe ls ls3 3 0 _ hSet3 (neOfBlt rfl)).trans hLs0
  have h3_3 := listGetOptSetSelf ls ls3 3 _ hSet3
  have hLen3 := (listSetLength ls ls3 3 _ hSet3).trans hLsLen
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i32 0) (hLen3 ▸ (@natBltTrueIff 4 6).mp rfl)
  have h0_4 := (listGetOptSetNe ls3 ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0_3
  have h3_4 := (listGetOptSetNe ls3 ls4 4 3 _ hSet4 (neOfBlt rfl)).trans h3_3
  have hLen4 := (listSetLength ls3 ls4 4 _ hSet4).trans hLen3
  rw [execInstrsAppend, hInit]; dsimp only
  let Inv : Nat → List WVal → WMem → Prop := fun _ l m =>
    m = mem ∧ listGetOpt l 0 = some (.i32 sPtr) ∧ l.length = 6
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut, r = .normal { stack := [], locals := lsOut, mem := mem } ∧
      listGetOpt lsOut 0 = some (.i32 sPtr) ∧ lsOut.length = 6
  exact execWasmForLoopDone mod 4 3 len fuel _ Inv Done 0 hLen32 (by rw [Nat.add_zero]; exact hFuel)
    ls3 ls4 mem hSet4 h3_4 ⟨rfl, h0_4, hLen4⟩
    (fun l m hInv => by rcases hInv with ⟨rfl, h0, hL⟩; exact ⟨l, rfl, h0, hL⟩)
    (fun f i l m hi _ hInv hIdx hLim => by
      rcases hInv with ⟨hMEq, h0, hL⟩; rw [hMEq]
      obtain ⟨v, hLv, hvLe⟩ := hAll i hi
      have hStepE : i * entrySz + entrySz = (i + 1) * entrySz := by rw [addMulSplit, Nat.one_mul]
      have hEntEnd : sPtr + offArr + i * entrySz + entrySz ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right entrySz hi) _) hBaseEnd
      have hi32 := Nat.lt_trans hi hLen32
      have hMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left (i * entrySz) (sPtr + offArr)) (Nat.le_trans (Nat.le_add_right _ entrySz) hEntEnd))
      have hEp32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ entrySz) hEntEnd)
      have hBody : execInstrs mod f { stack := [], locals := l, mem := mem }
          [ .localGet 0, .i32Const offArr, .i32Add,
            .localGet 4, .i32Const entrySz, .i32Mul, .i32Add,
            .i64Load offField, .i64Const bound, .i64GtU,
            .ifElse .empty [.i32Const 0, .ret] [] ] =
          .normal { stack := [], locals := l, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offArr, .i32Add,
            .localGet 4, .i32Const entrySz, .i32Mul, .i32Add,
            .i64Load offField, .i64Const bound, .i64GtU,
            .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
          [.localGet 0] ++ ([.i32Const offArr] ++ ([.i32Add] ++ ([.localGet 4] ++
          ([.i32Const entrySz] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i64Load offField] ++
          ([.i64Const bound] ++ ([.i64GtU] ++ [.ifElse .empty [.i32Const 0, .ret] []]))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offArr _ hOA32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offArr _ _ _ hSP32 hOA32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f entrySz _ hES32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i entrySz _ _ _ hi32 hES32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offArr) (i * entrySz) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f offField (sPtr + offArr + i * entrySz) v _ _ _ hEp32 hLv]; dsimp only
        rw [execInstrsAppend, execI64Const mod f bound _ hB64]; dsimp only
        rw [execInstrsAppend, execI64GtU mod f v bound [] l mem (loadU64LELt hLv) hB64]; dsimp only
        rw [bltFalseOfLe hvLe]; exact execIfElseRet0 mod f false [] l mem
      obtain ⟨lNext, hSetN, _⟩ := listSetSomeOfLt l 4 (.i32 (i + 1)) (hL ▸ (@natBltTrueIff 4 6).mp rfl)
      exact Or.inl ⟨l, mem, hBody, hIdx, hLim, lNext, hSetN,
        ⟨rfl, (listGetOptSetNe l lNext 4 0 _ hSetN (neOfBlt rfl)).trans h0,
         (listSetLength l lNext 4 _ hSetN).trans hL⟩⟩)

private theorem execCheckLoop2 (mod : WModule) (fuel sPtr offArr offLen len entrySz offF1 b1 offF2 b2 : Nat)
    (ls : List WVal) (mem : WMem)
    (hSP32 : sPtr < u32Mod) (hOA32 : offArr < u32Mod) (hES32 : entrySz < u32Mod)
    (hBaseEnd : sPtr + offArr + len * entrySz ≤ govMemPageBytes)
    (hLenLoad : loadU64LE mem (sPtr + offLen) = some len)
    (hLen32 : len < u32Mod) (hB1 : b1 < u64Mod) (hB2 : b2 < u64Mod)
    (hLs0 : listGetOpt ls 0 = some (.i32 sPtr)) (hLsLen : ls.length = 6)
    (hFuel : len + 1 ≤ fuel)
    (hAll : ∀ i, i < len →
      (∃ v1, loadU64LE mem (sPtr + offArr + i * entrySz + offF1) = some v1 ∧ v1 ≤ b1) ∧
      (∃ v2, loadU64LE mem (sPtr + offArr + i * entrySz + offF2) = some v2 ∧ v2 ≤ b2)) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([ .localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3 ] ++
         wasmForLoop 4 3
           [ .localGet 0, .i32Const offArr, .i32Add,
             .localGet 4, .i32Const entrySz, .i32Mul, .i32Add, .localTee 5,
             .i64Load offF1, .i64Const b1, .i64GtU,
             .localGet 5, .i64Load offF2, .i64Const b2, .i64GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] [] ]) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      listGetOpt lsOut 0 = some (.i32 sPtr) ∧ lsOut.length = 6 := by
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls 3 (.i32 len) (hLsLen ▸ (@natBltTrueIff 3 6).mp rfl)
  have hInit : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3] =
      .normal { stack := [], locals := ls3, mem := mem } := by
    rw [show ([.localGet 0, .i64Load offLen, .i32WrapI64, .localSet 3] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offLen] ++ ([.i32WrapI64] ++ [.localSet 3])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ hLs0]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offLen sPtr len _ _ _ hSP32 hLenLoad]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel len _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 3 (.i32 len) [] ls ls3 mem hSet3
  have h0_3 := (listGetOptSetNe ls ls3 3 0 _ hSet3 (neOfBlt rfl)).trans hLs0
  have h3_3 := listGetOptSetSelf ls ls3 3 _ hSet3
  have hLen3 := (listSetLength ls ls3 3 _ hSet3).trans hLsLen
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i32 0) (hLen3 ▸ (@natBltTrueIff 4 6).mp rfl)
  have h0_4 := (listGetOptSetNe ls3 ls4 4 0 _ hSet4 (neOfBlt rfl)).trans h0_3
  have h3_4 := (listGetOptSetNe ls3 ls4 4 3 _ hSet4 (neOfBlt rfl)).trans h3_3
  have hLen4 := (listSetLength ls3 ls4 4 _ hSet4).trans hLen3
  rw [execInstrsAppend, hInit]; dsimp only
  let Inv : Nat → List WVal → WMem → Prop := fun _ l m =>
    m = mem ∧ listGetOpt l 0 = some (.i32 sPtr) ∧ l.length = 6
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut, r = .normal { stack := [], locals := lsOut, mem := mem } ∧
      listGetOpt lsOut 0 = some (.i32 sPtr) ∧ lsOut.length = 6
  exact execWasmForLoopDone mod 4 3 len fuel _ Inv Done 0 hLen32 (by rw [Nat.add_zero]; exact hFuel)
    ls3 ls4 mem hSet4 h3_4 ⟨rfl, h0_4, hLen4⟩
    (fun l m hInv => by rcases hInv with ⟨rfl, h0, hL⟩; exact ⟨l, rfl, h0, hL⟩)
    (fun f i l m hi _ hInv hIdx hLim => by
      rcases hInv with ⟨hMEq, h0, hL⟩; rw [hMEq]
      obtain ⟨⟨v1, hL1, h1Le⟩, ⟨v2, hL2, h2Le⟩⟩ := hAll i hi
      let ep := sPtr + offArr + i * entrySz
      have hStepE : i * entrySz + entrySz = (i + 1) * entrySz := by rw [addMulSplit, Nat.one_mul]
      have hEntEnd : ep + entrySz ≤ govMemPageBytes := by
        change sPtr + offArr + i * entrySz + entrySz ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right entrySz hi) _) hBaseEnd
      have hi32 := Nat.lt_trans hi hLen32
      have hMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left (i * entrySz) (sPtr + offArr)) (Nat.le_trans (Nat.le_add_right _ entrySz) hEntEnd))
      have hEp32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ entrySz) hEntEnd)
      obtain ⟨l5, hSet5, _⟩ := listSetSomeOfLt l 5 (.i32 ep) (hL ▸ (@natBltTrueIff 5 6).mp rfl)
      have h0_5 := (listGetOptSetNe l l5 5 0 _ hSet5 (neOfBlt rfl)).trans h0
      have h3_5 := (listGetOptSetNe l l5 5 3 _ hSet5 (neOfBlt rfl)).trans hLim
      have h4_5 := (listGetOptSetNe l l5 5 4 _ hSet5 (neOfBlt rfl)).trans hIdx
      have h5_5 := listGetOptSetSelf l l5 5 _ hSet5
      have hL5 := (listSetLength l l5 5 _ hSet5).trans hL
      have hBody : execInstrs mod f { stack := [], locals := l, mem := mem }
          [ .localGet 0, .i32Const offArr, .i32Add,
            .localGet 4, .i32Const entrySz, .i32Mul, .i32Add, .localTee 5,
            .i64Load offF1, .i64Const b1, .i64GtU,
            .localGet 5, .i64Load offF2, .i64Const b2, .i64GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] [] ] =
          .normal { stack := [], locals := l5, mem := mem } := by
        rw [show ([ .localGet 0, .i32Const offArr, .i32Add,
            .localGet 4, .i32Const entrySz, .i32Mul, .i32Add, .localTee 5,
            .i64Load offF1, .i64Const b1, .i64GtU,
            .localGet 5, .i64Load offF2, .i64Const b2, .i64GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] [] ] : List WInstr) =
          [.localGet 0] ++ ([.i32Const offArr] ++ ([.i32Add] ++ ([.localGet 4] ++
          ([.i32Const entrySz] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
          ([.i64Load offF1] ++ ([.i64Const b1] ++ ([.i64GtU] ++
          ([.localGet 5] ++ ([.i64Load offF2] ++ ([.i64Const b2] ++ ([.i64GtU] ++
          ([.i32Or] ++ [.ifElse .empty [.i32Const 0, .ret] []]))))))))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offArr _ hOA32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f sPtr offArr _ _ _ hSP32 hOA32 hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ hIdx]; dsimp only
        rw [execInstrsAppend, execI32Const mod f entrySz _ hES32]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i entrySz _ _ _ hi32 hES32 hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (sPtr + offArr) (i * entrySz) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 5 (.i32 ep) [] l l5 mem hSet5]; dsimp only
        rw [execInstrsAppend, execI64Load mod f offF1 ep v1 _ _ _ hEp32 hL1]; dsimp only
        rw [execInstrsAppend, execI64Const mod f b1 _ hB1]; dsimp only
        rw [execInstrsAppend, execI64GtU mod f v1 b1 [] l5 mem (loadU64LELt hL1) hB1]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ h5_5]; dsimp only
        rw [execInstrsAppend, execI64Load mod f offF2 ep v2 _ _ _ hEp32 hL2]; dsimp only
        rw [execInstrsAppend, execI64Const mod f b2 _ hB2]; dsimp only
        rw [execInstrsAppend, execI64GtU mod f v2 b2 _ l5 mem (loadU64LELt hL2) hB2]; dsimp only
        rw [execInstrsAppend, execI32OrBool mod f _ _ [] l5 mem]; dsimp only
        rw [bltFalseOfLe h1Le, bltFalseOfLe h2Le]
        exact execIfElseRet0 mod f false [] l5 mem
      obtain ⟨lNext, hSetN, _⟩ := listSetSomeOfLt l5 4 (.i32 (i + 1)) (hL5 ▸ (@natBltTrueIff 4 6).mp rfl)
      exact Or.inl ⟨l5, mem, hBody, h4_5, h3_5, lNext, hSetN,
        ⟨rfl, (listGetOptSetNe l5 lNext 4 0 _ hSetN (neOfBlt rfl)).trans h0_5,
         (listSetLength l5 lNext 4 _ hSetN).trans hL5⟩⟩)

theorem execValidateInputsOk (mod : WModule) (fuel sPtr aPtr oPtr : Nat)
    (s : GovRuntimeState) (a : GovAction) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : 20 ≤ fuel) :
    execResIsI32
      (execInstrs mod fuel
        { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnValidateInputs.locals.map wValDefault, mem := mem }
        fnValidateInputs.body)
      1 mem := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hHdr := (execValidateInputsHeaderFailOrPass mod fuel sPtr aPtr oPtr mem hPages hSP32 hAP32 hOP32).1
  rcases hS with
    ⟨hSEnd, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     _, _, _, l24, _, l40, _, l56, _, _, _, _,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     _, _, _, _, _, _, _, aObl, aDep, aRcpt, aPend⟩
  have hHdrPass := hHdr ⟨hSEnd, hA.1, hOEnd, hDisjSO, hDisjAO,
    fun v h => by rw [l24] at h; injection h with hv; subst hv; exact availTagLe4 _,
    fun v h => by rw [l40] at h; injection h with hv; subst hv; exact boolToU64Le1 _,
    fun v h => by rw [l56] at h; injection h with hv; subst hv; exact brakeTagLe2 _,
    fun v h => by rw [l96] at h; injection h with hv; subst hv; exact b1,
    fun v h => by rw [l104] at h; injection h with hv; subst hv; exact b2,
    fun v h => by rw [l112] at h; injection h with hv; subst hv; exact b3,
    fun v h => by rw [l120] at h; injection h with hv; subst hv; exact b4,
    fun v h => by rw [l128] at h; injection h with hv; subst hv; exact b5,
    fun v h => by rw [l136] at h; injection h with hv; subst hv; exact b6,
    fun v h => by rw [l144] at h; injection h with hv; subst hv; exact b7,
    fun v h => by rw [l152] at h; injection h with hv; subst hv; exact b8,
    fun v h => by rw [l160] at h; injection h with hv; subst hv; exact b9,
    fun v h => by rw [l168] at h; injection h with hv; subst hv; exact b10,
    fun v h => by rw [l176] at h; injection h with hv; subst hv; exact b11,
    fun v h => by rw [hA.2.1] at h; injection h with hv; subst hv; exact actionTagLe20 _⟩
  have hOblEnd : sPtr + offObls + s.obligations.length * oblEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize b8) offObls) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hSEnd
  have hDepEnd : sPtr + offDepReg + s.depRegistry.length * depEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize b9) offDepReg) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hSEnd
  have hRcptEnd : sPtr + offConsumed + s.consumedReceipts.length * receiptEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right receiptEntrySize b10) offConsumed) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hSEnd
  have hPendEnd : sPtr + offPending + s.pending.length * pendingEntrySize ≤ govMemPageBytes :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize b11) offPending) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hSEnd
  have hF17 : 17 ≤ fuel := Nat.le_trans (natBleTrueIff 17 20 |>.mp rfl) hFuel
  have hObl := execCheckLoop1 mod fuel sPtr offObls offOblLen s.obligations.length oblEntrySize 24 1
    [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i32 0, .i32 0, .i32 0] mem
    hSP32 (constLtU32 offObls rfl) (constLtU32 oblEntrySize rfl) hOblEnd l152
    (ltU32OfLeGovPage (Nat.le_trans b8 (natBleTrueIff _ _ |>.mp rfl))) (ltU64 1 rfl)
    (natBleTrueIff _ _ |>.mp rfl) rfl rfl
    (Nat.le_trans (Nat.add_le_add_right b8 1) hF17)
    (fun i hi => by
      obtain ⟨o, hG⟩ := listGetOptSomeOfLt s.obligations i hi
      exact ⟨boolToU64 o.discharged, (memHasOblListGet aObl hG).2.2.2, boolToU64Le1 _⟩)
  obtain ⟨lsA, hExObl, hA0, hAL⟩ := hObl
  have hDep := execCheckLoop2 mod fuel sPtr offDepReg offDepRegLen s.depRegistry.length depEntrySize 8 1 16 maxInnerDeps
    lsA mem hSP32 (constLtU32 offDepReg rfl) (constLtU32 depEntrySize rfl) hDepEnd l160
    (ltU32OfLeGovPage (Nat.le_trans b9 (natBleTrueIff _ _ |>.mp rfl))) (ltU64 1 rfl) (ltU64 maxInnerDeps rfl)
    hA0 hAL (Nat.le_trans (Nat.add_le_add_right b9 1) hF17)
    (fun i hi => by
      obtain ⟨d, hG⟩ := listGetOptSomeOfLt s.depRegistry i hi
      have hD := memHasDepListGet aDep hG
      exact ⟨⟨boolToU64 d.attested, hD.2.2.1, boolToU64Le1 _⟩, ⟨d.upstreamDeps.length, hD.2.2.2.1, hD.1⟩⟩)
  obtain ⟨lsB, hExDep, hB0, hBL⟩ := hDep
  have hRcpt := execCheckLoop2 mod fuel sPtr offConsumed offConsumedLen s.consumedReceipts.length receiptEntrySize 24 1 32 maxInnerDeps
    lsB mem hSP32 (constLtU32 offConsumed rfl) (constLtU32 receiptEntrySize rfl) hRcptEnd l168
    (ltU32OfLeGovPage (Nat.le_trans b10 (natBleTrueIff _ _ |>.mp rfl))) (ltU64 1 rfl) (ltU64 maxInnerDeps rfl)
    hB0 hBL (Nat.le_trans (Nat.add_le_add_right b10 1) hF17)
    (fun i hi => by
      obtain ⟨r, hG⟩ := listGetOptSomeOfLt s.consumedReceipts i hi
      have hR := memHasReceiptListGet aRcpt hG
      exact ⟨⟨boolToU64 r.attestedOk, hR.2.2.2.2.1, boolToU64Le1 _⟩, ⟨r.tokenDeps.length, hR.2.2.2.2.2.1, hR.1⟩⟩)
  obtain ⟨lsC, hExRcpt, hC0, hCL⟩ := hRcpt
  have hPend := execCheckLoop2 mod fuel sPtr offPending offPendingLen s.pending.length pendingEntrySize 16 2 32 maxInnerDeps
    lsC mem hSP32 (constLtU32 offPending rfl) (constLtU32 pendingEntrySize rfl) hPendEnd l176
    (ltU32OfLeGovPage (Nat.le_trans b11 (natBleTrueIff _ _ |>.mp rfl))) (ltU64 2 rfl) (ltU64 maxInnerDeps rfl)
    hC0 hCL (Nat.le_trans (Nat.add_le_add_right b11 1) hF17)
    (fun i hi => by
      obtain ⟨p, hG⟩ := listGetOptSomeOfLt s.pending i hi
      have hP := memHasPendingListGet aPend hG
      exact ⟨⟨stageTag p.stage, hP.2.2.2.1, stageTagLe2 _⟩, ⟨p.deps.length, hP.2.2.2.2.2.1, hP.1⟩⟩)
  obtain ⟨lsD, hExPend, _, _⟩ := hPend
  have hBodySplit : fnValidateInputs.body =
      [ .localGet 0, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const maxActionPtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 2, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i32Const govStateSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 0, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i32Const govActionSize, .i32Add, .localGet 2, .i32LeU,
        .localGet 2, .i32Const govStateSize, .i32Add, .localGet 1, .i32LeU, .i32Or,
        .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offAvailTag, .i64Const 4, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offSuspended, .i64Const 1, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offBrakeTag, .i64Const 2, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offActiveDepsLen, .i64Const maxActiveDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offClearedLen, .i64Const maxCleared, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offContestLen, .i64Const maxContest, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offOblLen, .i64Const maxObls, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .i64Load offActTag, .i64Const 20, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [] ] ++
      (([ .localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 3 ] ++
        wasmForLoop 4 3
          [ .localGet 0, .i32Const offObls, .i32Add,
            .localGet 4, .i32Const oblEntrySize, .i32Mul, .i32Add,
            .i64Load 24, .i64Const 1, .i64GtU,
            .ifElse .empty [.i32Const 0, .ret] [] ]) ++
       (([ .localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3 ] ++
         wasmForLoop 4 3
           [ .localGet 0, .i32Const offDepReg, .i32Add,
             .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
             .i64Load 8, .i64Const 1, .i64GtU,
             .localGet 5, .i64Load 16, .i64Const maxInnerDeps, .i64GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] [] ]) ++
        (([ .localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 3 ] ++
          wasmForLoop 4 3
            [ .localGet 0, .i32Const offConsumed, .i32Add,
              .localGet 4, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 5,
              .i64Load 24, .i64Const 1, .i64GtU,
              .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
              .ifElse .empty [.i32Const 0, .ret] [] ]) ++
         (([ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3 ] ++
           wasmForLoop 4 3
             [ .localGet 0, .i32Const offPending, .i32Add,
               .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
               .i64Load 16, .i64Const 2, .i64GtU,
               .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
               .ifElse .empty [.i32Const 0, .ret] [] ]) ++
          [ .i32Const 1 ])))) := rfl
  rw [hBodySplit]
  rw [show ([.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnValidateInputs.locals.map wValDefault : List WVal) =
        [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i32 0, .i32 0, .i32 0] from rfl]
  rw [execInstrsAppend]
  have hHP := hHdrPass
  dsimp only at hHP
  rw [hHP]; dsimp only
  rw [execInstrsAppend, hExObl]; dsimp only
  rw [execInstrsAppend, hExDep]; dsimp only
  rw [execInstrsAppend, hExRcpt]; dsimp only
  rw [execInstrsAppend, hExPend]; dsimp only
  rw [execI32Const1 mod fuel]
  exact ⟨lsD, Or.inl rfl⟩

theorem verifiedGovExecWasm_overflow_fails_closed
    (fuel sPtr aPtr oPtr : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hSP32 : sPtr < u32Mod) (hAP32 : aPtr < u32Mod) (hOP32 : oPtr < u32Mod)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hFail :
      maxStatePtr < sPtr ∨ maxActionPtr < aPtr ∨ maxStatePtr < oPtr ∨
      ¬ (sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr) ∨
      ¬ (aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr) ∨
      (∃ v, loadU64LE mem (sPtr + offAvailTag) = some v ∧ 4 < v) ∨
      (∃ v, loadU64LE mem (sPtr + offSuspended) = some v ∧ 1 < v) ∨
      (∃ v, loadU64LE mem (sPtr + offBrakeTag) = some v ∧ 2 < v) ∨
      (∃ v, loadU64LE mem (sPtr + offActiveDepsLen) = some v ∧ maxActiveDeps < v) ∨
      (∃ v, loadU64LE mem (sPtr + offLineageLen) = some v ∧ maxLineage < v) ∨
      (∃ v, loadU64LE mem (sPtr + offTaintLen) = some v ∧ maxTaints < v) ∨
      (∃ v, loadU64LE mem (sPtr + offClearedLen) = some v ∧ maxCleared < v) ∨
      (∃ v, loadU64LE mem (sPtr + offAuditLen) = some v ∧ maxAudits < v) ∨
      (∃ v, loadU64LE mem (sPtr + offUsedAidLen) = some v ∧ maxUsedAids < v) ∨
      (∃ v, loadU64LE mem (sPtr + offContestLen) = some v ∧ maxContest < v) ∨
      (∃ v, loadU64LE mem (sPtr + offOblLen) = some v ∧ maxObls < v) ∨
      (∃ v, loadU64LE mem (sPtr + offDepRegLen) = some v ∧ maxDeps < v) ∨
      (∃ v, loadU64LE mem (sPtr + offConsumedLen) = some v ∧ maxReceipts < v) ∨
      (∃ v, loadU64LE mem (sPtr + offPendingLen) = some v ∧ maxPending < v) ∨
      (∃ v, loadU64LE mem (aPtr + offActTag) = some v ∧ 20 < v)) :
    execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem := by
  have hNotValid : ¬ (
      sPtr + govStateSize ≤ govMemPageBytes ∧
      aPtr + govActionSize ≤ govMemPageBytes ∧
      oPtr + govStateSize ≤ govMemPageBytes ∧
      (sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr) ∧
      (aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr) ∧
      (∀ v, loadU64LE mem (sPtr + offAvailTag) = some v → v ≤ 4) ∧
      (∀ v, loadU64LE mem (sPtr + offSuspended) = some v → v ≤ 1) ∧
      (∀ v, loadU64LE mem (sPtr + offBrakeTag) = some v → v ≤ 2) ∧
      (∀ v, loadU64LE mem (sPtr + offActiveDepsLen) = some v → v ≤ maxActiveDeps) ∧
      (∀ v, loadU64LE mem (sPtr + offLineageLen) = some v → v ≤ maxLineage) ∧
      (∀ v, loadU64LE mem (sPtr + offTaintLen) = some v → v ≤ maxTaints) ∧
      (∀ v, loadU64LE mem (sPtr + offClearedLen) = some v → v ≤ maxCleared) ∧
      (∀ v, loadU64LE mem (sPtr + offAuditLen) = some v → v ≤ maxAudits) ∧
      (∀ v, loadU64LE mem (sPtr + offUsedAidLen) = some v → v ≤ maxUsedAids) ∧
      (∀ v, loadU64LE mem (sPtr + offContestLen) = some v → v ≤ maxContest) ∧
      (∀ v, loadU64LE mem (sPtr + offOblLen) = some v → v ≤ maxObls) ∧
      (∀ v, loadU64LE mem (sPtr + offDepRegLen) = some v → v ≤ maxDeps) ∧
      (∀ v, loadU64LE mem (sPtr + offConsumedLen) = some v → v ≤ maxReceipts) ∧
      (∀ v, loadU64LE mem (sPtr + offPendingLen) = some v → v ≤ maxPending) ∧
      (∀ v, loadU64LE mem (aPtr + offActTag) = some v → v ≤ 20)) := by
    intro hV
    rcases hV with ⟨hSE, hAE, hOE, hSO, hAO, h24, h40, h56, h96, h104, h112, h120, h128, h136, h144, h152, h160, h168, h176, hAct⟩
    rcases hFail with h | h | h | h | h | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩ | ⟨v, hl, hgt⟩
    · exact Nat.not_lt_of_ge (leOfAddLeAddRight _ hSE) h
    · exact Nat.not_lt_of_ge (leOfAddLeAddRight _ hAE) h
    · exact Nat.not_lt_of_ge (leOfAddLeAddRight _ hOE) h
    · exact h hSO
    · exact h hAO
    · exact Nat.not_lt_of_ge (h24 v hl) hgt
    · exact Nat.not_lt_of_ge (h40 v hl) hgt
    · exact Nat.not_lt_of_ge (h56 v hl) hgt
    · exact Nat.not_lt_of_ge (h96 v hl) hgt
    · exact Nat.not_lt_of_ge (h104 v hl) hgt
    · exact Nat.not_lt_of_ge (h112 v hl) hgt
    · exact Nat.not_lt_of_ge (h120 v hl) hgt
    · exact Nat.not_lt_of_ge (h128 v hl) hgt
    · exact Nat.not_lt_of_ge (h136 v hl) hgt
    · exact Nat.not_lt_of_ge (h144 v hl) hgt
    · exact Nat.not_lt_of_ge (h152 v hl) hgt
    · exact Nat.not_lt_of_ge (h160 v hl) hgt
    · exact Nat.not_lt_of_ge (h168 v hl) hgt
    · exact Nat.not_lt_of_ge (h176 v hl) hgt
    · exact Nat.not_lt_of_ge (hAct v hl) hgt
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f1 =>
    cases f1 with
    | zero => exact absurd hFuel (Nat.not_le_of_gt (natBltTrueIff.mp (by rfl : Nat.blt 1 govStepExecFuelBound = true)))
    | succ f2 =>
      unfold execModule
      change execFunc verifiedGovExecWasmModule (f2 + 2) fnIdxGovStepExecBin [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem
      have hStepVal : execInstrs verifiedGovExecWasmModule (f2 + 2)
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem }
          fnGovStepExecBin.body =
          .ret { stack := [.i64 0], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem } := by
        have hSplit : fnGovStepExecBin.body =
            ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.call fnIdxValidateInputs] ++
             ([.i32Eqz] ++ [.ifElse .empty [.i64Const 0, .ret] []]))))) ++
            (([.localGet 1, .i64Load offActTag, .localSet 3] ++
              wasmCase 0 wasmAct0 ++ wasmCase 1 wasmAct1 ++ wasmCase 2 wasmAct2 ++
              wasmCase 3 wasmAct3 ++ wasmCase 4 wasmAct4 ++ wasmCase 5 wasmAct5 ++
              wasmCase 6 wasmAct6 ++ wasmCase 7 wasmAct7 ++ wasmCase 8 wasmAct8 ++
              wasmCase 9 wasmAct9 ++ wasmCase 10 wasmAct10 ++ wasmCase 11 wasmAct11 ++
              wasmCase 12 wasmAct12 ++ wasmCase 13 wasmAct13 ++ wasmCase 14 wasmAct14 ++
              wasmCase 15 wasmAct15 ++ wasmCase 16 wasmAct16 ++ wasmCase 17 wasmAct17 ++
              wasmCase 18 wasmAct18 ++ wasmCase 19 wasmAct19 ++ wasmCase 20 wasmAct20) ++
             [.i64Const 0]) := rfl
        rw [hSplit]
        have hCallPre : execInstrs verifiedGovExecWasmModule (f2 + 2)
            { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem }
            ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.call fnIdxValidateInputs] ++
             ([.i32Eqz] ++ [.ifElse .empty [.i64Const 0, .ret] []]))))) =
            .ret { stack := [.i64 0], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem } := by
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f2 + 2) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f2 + 2) 1 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f2 + 2) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execCallI32_3i fnValIdxReady rfl rfl rfl (f2 + 1) _ _ _ _ _ _ _ _ (by
            have hH := (execValidateInputsHeaderFailOrPass verifiedGovExecWasmModule (f2 + 1) sPtr aPtr oPtr mem hPages hSP32 hAP32 hOP32).2 hNotValid
            have hBS : fnValidateInputs.body =
                [ .localGet 0, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 1, .i32Const maxActionPtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 2, .i32Const maxStatePtr, .i32GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i32Const govStateSize, .i32Add, .localGet 2, .i32LeU,
                  .localGet 2, .i32Const govStateSize, .i32Add, .localGet 0, .i32LeU, .i32Or,
                  .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 1, .i32Const govActionSize, .i32Add, .localGet 2, .i32LeU,
                  .localGet 2, .i32Const govStateSize, .i32Add, .localGet 1, .i32LeU, .i32Or,
                  .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offAvailTag, .i64Const 4, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offSuspended, .i64Const 1, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offBrakeTag, .i64Const 2, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offActiveDepsLen, .i64Const maxActiveDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offClearedLen, .i64Const maxCleared, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offContestLen, .i64Const maxContest, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offOblLen, .i64Const maxObls, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [],
                  .localGet 1, .i64Load offActTag, .i64Const 20, .i64GtU, .ifElse .empty [.i32Const 0, .ret] [] ] ++
                (([ .localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 3 ] ++
                  wasmForLoop 4 3
                    [ .localGet 0, .i32Const offObls, .i32Add,
                      .localGet 4, .i32Const oblEntrySize, .i32Mul, .i32Add,
                      .i64Load 24, .i64Const 1, .i64GtU,
                      .ifElse .empty [.i32Const 0, .ret] [] ]) ++
                 (([ .localGet 0, .i64Load offDepRegLen, .i32WrapI64, .localSet 3 ] ++
                   wasmForLoop 4 3
                     [ .localGet 0, .i32Const offDepReg, .i32Add,
                       .localGet 4, .i32Const depEntrySize, .i32Mul, .i32Add, .localTee 5,
                       .i64Load 8, .i64Const 1, .i64GtU,
                       .localGet 5, .i64Load 16, .i64Const maxInnerDeps, .i64GtU, .i32Or,
                       .ifElse .empty [.i32Const 0, .ret] [] ]) ++
                  (([ .localGet 0, .i64Load offConsumedLen, .i32WrapI64, .localSet 3 ] ++
                    wasmForLoop 4 3
                      [ .localGet 0, .i32Const offConsumed, .i32Add,
                        .localGet 4, .i32Const receiptEntrySize, .i32Mul, .i32Add, .localTee 5,
                        .i64Load 24, .i64Const 1, .i64GtU,
                        .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
                        .ifElse .empty [.i32Const 0, .ret] [] ]) ++
                   (([ .localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3 ] ++
                     wasmForLoop 4 3
                       [ .localGet 0, .i32Const offPending, .i32Add,
                         .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
                         .i64Load 16, .i64Const 2, .i64GtU,
                         .localGet 5, .i64Load 32, .i64Const maxInnerDeps, .i64GtU, .i32Or,
                         .ifElse .empty [.i32Const 0, .ret] [] ]) ++
                    [ .i32Const 1 ])))) := rfl
            rw [hBS]; exact ⟨_, Or.inr (execInstrsRetMatch verifiedGovExecWasmModule (f2 + 1) _ _ _ _ hH)⟩)]; dsimp only
          rw [execInstrsAppend, show execInstrs verifiedGovExecWasmModule (f2 + 2)
            { stack := [.i32 0], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem }
            [.i32Eqz] =
            .normal { stack := [.i32 1], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ fnGovStepExecBin.locals.map wValDefault, mem := mem }
            from by rw [execInstrsSingleton]; rfl]; dsimp only
          exact execIfElseBoolRetI64Val verifiedGovExecWasmModule (f2 + 2) true 0 [] _ mem u64ModPos
        exact execInstrsRetMatch verifiedGovExecWasmModule (f2 + 2) _ _ _ _ hCallPre
      unfold execFunc
      rw [fnStepIdxReady]; dsimp only
      rw [show listGetOpt verifiedGovExecWasmModule.types fnGovStepExecBin.typeIdx =
            some { params := [.i32, .i32, .i32], results := [.i64] } from rfl]
      dsimp only
      change (match execInstrs verifiedGovExecWasmModule (f2 + 2)
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr] ++ List.map wValDefault fnGovStepExecBin.locals, mem := mem }
          fnGovStepExecBin.body with
        | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
      rw [hStepVal]; rfl

/-! ## 4. Memory Update Helpers & In-Place Mutator Refinement Proofs -/

private theorem listGetOptLtSome {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGetOpt xs i = some x → i < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (listGetOptLtSome h)

private theorem memHasNatListAppend {m : WMem} {base : Nat} {xs ys : List Nat}
    (hX : memHasNatList m base xs)
    (hY : memHasNatList m (base + xs.length * 8) ys) :
    memHasNatList m base (xs ++ ys) := by
  induction xs generalizing base with
  | nil =>
    change memHasNatList m base ys
    rw [show base + ([] : List Nat).length * 8 = base from Nat.add_zero base] at hY; exact hY
  | cons x xs ih =>
    refine ⟨hX.1, ih hX.2 ?_⟩
    have hEq : base + 8 + xs.length * 8 = base + (x :: xs).length * 8 := by
      change base + 8 + xs.length * 8 = base + (xs.length + 1) * 8
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm 8 (xs.length * 8)]
    rw [hEq]; exact hY

private theorem memHasNatListCopy {m1 m2 : WMem} {src dst : Nat} {xs : List Nat}
    (hSrc : memHasNatList m1 src xs)
    (hCop : ∀ k, k < xs.length → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8)) :
    memHasNatList m2 dst xs := by
  refine memHasNatListOfGet (fun i x hG => ?_)
  have hi : i < xs.length := listGetOptLtSome hG
  exact (hCop i hi).trans (memHasNatListGet hSrc hG)

private theorem memHasPairListAppend {m : WMem} {base : Nat} {xs ys : List (Nat × Nat)}
    (hX : memHasPairList m base xs)
    (hY : memHasPairList m (base + xs.length * pairEntrySize) ys) :
    memHasPairList m base (xs ++ ys) := by
  induction xs generalizing base with
  | nil =>
    change memHasPairList m base ys
    rw [show base + ([] : List (Nat × Nat)).length * pairEntrySize = base from Nat.add_zero base] at hY; exact hY
  | cons p xs ih =>
    refine ⟨hX.1, hX.2.1, ih hX.2.2 ?_⟩
    have hEq : base + pairEntrySize + xs.length * pairEntrySize = base + (p :: xs).length * pairEntrySize := by
      change base + pairEntrySize + xs.length * pairEntrySize = base + (xs.length + 1) * pairEntrySize
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm pairEntrySize (xs.length * pairEntrySize)]
    rw [hEq]; exact hY

private theorem memHasPairListCopy {m1 m2 : WMem} {src dst : Nat} {xs : List (Nat × Nat)}
    (hSrc : memHasPairList m1 src xs)
    (hCop : ∀ k, k < xs.length * 2 → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8)) :
    memHasPairList m2 dst xs := by
  induction xs generalizing src dst with
  | nil => trivial
  | cons p xs ih =>
    have h0 : loadU64LE m2 dst = some p.1 := by
      have := hCop 0 (natBltTrueIff.mp rfl)
      rw [Nat.zero_mul, Nat.add_zero] at this; exact this.trans hSrc.1
    have h1 : loadU64LE m2 (dst + 8) = some p.2 := by
      have hLt1 : 1 < (p :: xs).length * 2 := by
        change 1 < (xs.length + 1) * 2
        rw [addMulSplit, Nat.one_mul]
        exact Nat.lt_of_lt_of_le (natBltTrueIff.mp (rfl : Nat.blt 1 2 = true)) (Nat.le_add_left 2 _)
      have := hCop 1 hLt1
      rw [Nat.one_mul] at this; exact this.trans hSrc.2.1
    refine ⟨h0, h1, ih hSrc.2.2 (fun k hk => ?_)⟩
    have hLt : k + 2 < (xs.length + 1) * 2 := by
      rw [addMulSplit, Nat.one_mul]; exact Nat.add_lt_add_right hk 2
    have hC := hCop (k + 2) hLt
    have hL : dst + (k + 2) * 8 = dst + 16 + k * 8 := by
      rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 16, ← Nat.add_assoc]
    have hR : src + (k + 2) * 8 = src + 16 + k * 8 := by
      rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 16, ← Nat.add_assoc]
    rw [hL, hR] at hC; exact hC

private theorem memHasPendingCopy {m1 m2 : WMem} {src dst : Nat} {p : PendingAttempt}
    (hSrc : memHasPending m1 src p)
    (hCop : ∀ k, k < pendingEntryWords → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8)) :
    memHasPending m2 dst p := by
  rcases hSrc with ⟨hLen, h0, h8, h16, h24, h32, hDeps⟩
  have hAt : ∀ k, k < 13 → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8) := hCop
  refine ⟨hLen,
    (by have := hAt 0 (natBltTrueIff.mp rfl); rw [Nat.zero_mul, Nat.add_zero] at this; exact this.trans h0),
    (hAt 1 (natBltTrueIff.mp rfl)).trans h8,
    (hAt 2 (natBltTrueIff.mp rfl)).trans h16,
    (hAt 3 (natBltTrueIff.mp rfl)).trans h24,
    (hAt 4 (natBltTrueIff.mp rfl)).trans h32,
    memHasNatListCopy hDeps (fun k hk => by
      have hk13 : k + 5 < 13 := by
        have h8k : k < 8 := Nat.lt_of_lt_of_le hk hLen
        exact Nat.add_lt_add_right h8k 5
      have hC := hAt (k + 5) hk13
      have hL : dst + (k + 5) * 8 = dst + 40 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 40, ← Nat.add_assoc]
      have hR : src + (k + 5) * 8 = src + 40 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 40, ← Nat.add_assoc]
      rw [hL, hR] at hC; exact hC)⟩

private theorem memHasReceiptCopy {m1 m2 : WMem} {src dst : Nat} {r : ReceiptToken}
    (hSrc : memHasReceipt m1 src r)
    (hCop : ∀ k, k < receiptEntryWords → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8)) :
    memHasReceipt m2 dst r := by
  rcases hSrc with ⟨hLen, h0, h8, h16, h24, h32, hDeps⟩
  have hAt : ∀ k, k < 13 → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8) := hCop
  refine ⟨hLen,
    (by have := hAt 0 (natBltTrueIff.mp rfl); rw [Nat.zero_mul, Nat.add_zero] at this; exact this.trans h0),
    (hAt 1 (natBltTrueIff.mp rfl)).trans h8,
    (hAt 2 (natBltTrueIff.mp rfl)).trans h16,
    (hAt 3 (natBltTrueIff.mp rfl)).trans h24,
    (hAt 4 (natBltTrueIff.mp rfl)).trans h32,
    memHasNatListCopy hDeps (fun k hk => by
      have hk13 : k + 5 < 13 := by
        have h8k : k < 8 := Nat.lt_of_lt_of_le hk hLen
        exact Nat.add_lt_add_right h8k 5
      have hC := hAt (k + 5) hk13
      have hL : dst + (k + 5) * 8 = dst + 40 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 40, ← Nat.add_assoc]
      have hR : src + (k + 5) * 8 = src + 40 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 40, ← Nat.add_assoc]
      rw [hL, hR] at hC; exact hC)⟩

private theorem memHasReceiptListAppend {m : WMem} {base : Nat} {rs : List ReceiptToken} {r : ReceiptToken}
    (hR : memHasReceiptList m base rs)
    (hOne : memHasReceipt m (base + rs.length * receiptEntrySize) r) :
    memHasReceiptList m base (rs ++ [r]) := by
  induction rs generalizing base with
  | nil =>
    refine ⟨?_, trivial⟩
    rw [show base + ([] : List ReceiptToken).length * receiptEntrySize = base from Nat.add_zero base] at hOne; exact hOne
  | cons x rs ih =>
    refine ⟨hR.1, ih hR.2 ?_⟩
    have hEq : base + receiptEntrySize + rs.length * receiptEntrySize = base + (x :: rs).length * receiptEntrySize := by
      change base + receiptEntrySize + rs.length * receiptEntrySize = base + (rs.length + 1) * receiptEntrySize
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm receiptEntrySize (rs.length * receiptEntrySize)]
    rw [hEq]; exact hOne

private theorem memHasPendingListAppend {m : WMem} {base : Nat} {ps : List PendingAttempt} {p : PendingAttempt}
    (hP : memHasPendingList m base ps)
    (hOne : memHasPending m (base + ps.length * pendingEntrySize) p) :
    memHasPendingList m base (ps ++ [p]) := by
  induction ps generalizing base with
  | nil =>
    refine ⟨?_, trivial⟩
    rw [show base + ([] : List PendingAttempt).length * pendingEntrySize = base from Nat.add_zero base] at hOne; exact hOne
  | cons x ps ih =>
    refine ⟨hP.1, ih hP.2 ?_⟩
    have hEq : base + pendingEntrySize + ps.length * pendingEntrySize = base + (x :: ps).length * pendingEntrySize := by
      change base + pendingEntrySize + ps.length * pendingEntrySize = base + (ps.length + 1) * pendingEntrySize
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm pendingEntrySize (ps.length * pendingEntrySize)]
    rw [hEq]; exact hOne

private theorem memHasPendingListOfGet {m : WMem} {base : Nat} {ps : List PendingAttempt}
    (h : ∀ i p, listGetOpt ps i = some p → memHasPending m (base + i * pendingEntrySize) p) :
    memHasPendingList m base ps := by
  induction ps generalizing base with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨by have := h 0 p rfl; rw [Nat.zero_mul, Nat.add_zero] at this; exact this, ih (fun i q hG => ?_)⟩
    have := h (i + 1) q hG
    have hEq : base + (i + 1) * pendingEntrySize = base + pendingEntrySize + i * pendingEntrySize := by
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm (i * pendingEntrySize) pendingEntrySize, ← Nat.add_assoc]
    rw [hEq] at this; exact this

private theorem memHasOblListOfGet {m : WMem} {base : Nat} {os : List ObligationItem}
    (h : ∀ i o, listGetOpt os i = some o → memHasObl m (base + i * oblEntrySize) o) :
    memHasOblList m base os := by
  induction os generalizing base with
  | nil => trivial
  | cons o os ih =>
    refine ⟨by have := h 0 o rfl; rw [Nat.zero_mul, Nat.add_zero] at this; exact this, ih (fun i q hG => ?_)⟩
    have := h (i + 1) q hG
    have hEq : base + (i + 1) * oblEntrySize = base + oblEntrySize + i * oblEntrySize := by
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm (i * oblEntrySize) oblEntrySize, ← Nat.add_assoc]
    rw [hEq] at this; exact this

private theorem memHasDepListOfGet {m : WMem} {base : Nat} {ds : List DepEntry}
    (h : ∀ i d, listGetOpt ds i = some d → memHasDepEntry m (base + i * depEntrySize) d) :
    memHasDepList m base ds := by
  induction ds generalizing base with
  | nil => trivial
  | cons d ds ih =>
    refine ⟨by have := h 0 d rfl; rw [Nat.zero_mul, Nat.add_zero] at this; exact this, ih (fun i q hG => ?_)⟩
    have := h (i + 1) q hG
    have hEq : base + (i + 1) * depEntrySize = base + depEntrySize + i * depEntrySize := by
      rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm (i * depEntrySize) depEntrySize, ← Nat.add_assoc]
    rw [hEq] at this; exact this

private theorem memPreservesRangeTrans {m1 m2 m3 : WMem} {lo hi : Nat}
    (h1 : memPreservesRange m1 m2 lo hi) (h2 : memPreservesRange m2 m3 lo hi) :
    memPreservesRange m1 m3 lo hi :=
  fun a hLo hHi => (h2 a hLo hHi).trans (h1 a hLo hHi)

private theorem memPreservesRangeSub {m1 m2 : WMem} {lo hi lo' hi' : Nat}
    (h : memPreservesRange m1 m2 lo hi) (hLo : lo ≤ lo') (hHi : hi' ≤ hi) :
    memPreservesRange m1 m2 lo' hi' :=
  fun a ha hb => h a (Nat.le_trans hLo ha) (Nat.le_trans hb hHi)

private theorem memHasPreservesPair {m1 m2 : WMem} {a0 : Nat}
    (hEq : ∀ a, (a + 8 ≤ a0 ∨ a0 + 8 ≤ a) → loadU64LE m2 a = loadU64LE m1 a) :
    memPreservesRange m1 m2 0 a0 ∧ memPreservesRange m1 m2 (a0 + 8) govMemPageBytes :=
  ⟨fun a _ hHi => hEq a (Or.inl hHi), fun a hLo _ => hEq a (Or.inr hLo)⟩

private theorem memPreservesOutsideOfStore {m m' : WMem} {a0 v : Nat}
    (hStore : storeU64LE m a0 v = some m') :
    memPreservesRange m m' 0 a0 ∧ memPreservesRange m m' (a0 + 8) govMemPageBytes := by
  have hP := storeU64LEPreservesOutside hStore
  exact ⟨hP.1, fun a hLo _ => hP.2 a hLo⟩

private def dropFirst {α : Type} (pred : α → Bool) : List α → List α
  | [] => []
  | y :: ys => if pred y then ys else y :: dropFirst pred ys

private theorem listGetOptDropFirst {α : Type} (pred : α → Bool) (xs : List α) :
    ∀ {k : Nat},
      (∀ j, j < k → ∀ x, listGetOpt xs j = some x → pred x = false) →
      (∀ x, listGetOpt xs k = some x → pred x = true) →
      k < xs.length →
      (∀ j, j < k → listGetOpt (dropFirst pred xs) j = listGetOpt xs j) ∧
      (∀ j, k ≤ j → listGetOpt (dropFirst pred xs) j = listGetOpt xs (j + 1)) ∧
      (dropFirst pred xs).length = xs.length - 1 := by
  induction xs with
  | nil => intro k _ _ hk; exact absurd hk (Nat.not_lt_zero k)
  | cons y ys ih =>
    intro k hPre hHit hk
    cases k with
    | zero =>
      have hPy : pred y = true := hHit y rfl
      refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j _ => ?_, ?_⟩
      · dsimp only [dropFirst]; rw [hPy]; rfl
      · dsimp only [dropFirst]; rw [hPy]; rfl
    | succ k' =>
      have hPy : pred y = false := hPre 0 (Nat.zero_lt_succ k') y rfl
      have hRec := ih (k := k')
        (fun j hj x hG => hPre (j + 1) (Nat.succ_lt_succ hj) x hG)
        (fun x hG => hHit x hG)
        (Nat.lt_of_succ_lt_succ hk)
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · dsimp only [dropFirst]; rw [hPy]
        cases j with
        | zero => rfl
        | succ j' => exact hRec.1 j' (Nat.lt_of_succ_lt_succ hj)
      · dsimp only [dropFirst]; rw [hPy]
        cases j with
        | zero => exact absurd hj (Nat.not_succ_le_zero k')
        | succ j' => exact hRec.2.1 j' (Nat.le_of_succ_le_succ hj)
      · dsimp only [dropFirst]; rw [hPy]
        change (y :: dropFirst pred ys).length = ys.length + 1 - 1
        dsimp only [List.length]
        rw [hRec.2.2]
        have hPos : 1 ≤ ys.length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k') (Nat.lt_of_succ_lt_succ hk))
        cases hL : ys.length with
        | zero => rw [hL] at hPos; exact absurd hPos (Nat.not_succ_le_zero 0)
        | succ n => rfl

private theorem dropAttemptEqDropFirst (aid : Nat) :
    ∀ ps : List PendingAttempt,
      dropAttempt aid ps = dropFirst (fun p => Nat.beq p.attemptId aid) ps
  | [] => rfl
  | p :: ps => by
    unfold dropAttempt dropFirst
    cases Nat.beq p.attemptId aid with
    | false => exact congrArg (List.cons p) (dropAttemptEqDropFirst aid ps)
    | true => rfl

private def setFirst {α : Type} (pred : α → Bool) (f : α → α) : List α → List α
  | [] => []
  | y :: ys => if pred y then f y :: ys else y :: setFirst pred f ys

private theorem listGetOptSetFirst {α : Type} (pred : α → Bool) (f : α → α) (xs : List α) :
    ∀ {k : Nat},
      (∀ j, j < k → ∀ x, listGetOpt xs j = some x → pred x = false) →
      (∀ x, listGetOpt xs k = some x → pred x = true) →
      k < xs.length →
      (∀ j, j ≠ k → listGetOpt (setFirst pred f xs) j = listGetOpt xs j) ∧
      (∀ x, listGetOpt xs k = some x → listGetOpt (setFirst pred f xs) k = some (f x)) ∧
      (setFirst pred f xs).length = xs.length := by
  induction xs with
  | nil => intro k _ _ hk; exact absurd hk (Nat.not_lt_zero k)
  | cons y ys ih =>
    intro k hPre hHit hk
    cases k with
    | zero =>
      have hPy : pred y = true := hHit y rfl
      refine ⟨fun j hj => ?_, fun x hG => ?_, ?_⟩
      · cases j with
        | zero => exact absurd rfl hj
        | succ j' => dsimp only [setFirst]; rw [hPy]; rfl
      · injection hG with hy; subst hy
        dsimp only [setFirst]; rw [hPy]; rfl
      · dsimp only [setFirst]; rw [hPy]; rfl
    | succ k' =>
      have hPy : pred y = false := hPre 0 (Nat.zero_lt_succ k') y rfl
      have hRec := ih (k := k')
        (fun j hj x hG => hPre (j + 1) (Nat.succ_lt_succ hj) x hG)
        (fun x hG => hHit x hG)
        (Nat.lt_of_succ_lt_succ hk)
      refine ⟨fun j hj => ?_, fun x hG => ?_, ?_⟩
      · dsimp only [setFirst]; rw [hPy]
        cases j with
        | zero => rfl
        | succ j' => exact hRec.1 j' (fun he => hj (congrArg Nat.succ he))
      · dsimp only [setFirst]; rw [hPy]
        exact hRec.2.1 x hG
      · dsimp only [setFirst]; rw [hPy]
        change (y :: setFirst pred f ys).length = ys.length + 1
        dsimp only [List.length]; rw [hRec.2.2]

private theorem setAttemptStageEqSetFirst (aid : Nat) (newSt : AttemptStage) :
    ∀ ps : List PendingAttempt,
      setAttemptStage aid newSt ps =
        setFirst (fun p => Nat.beq p.attemptId aid) (fun p => { p with stage := newSt }) ps
  | [] => rfl
  | p :: ps => by
    unfold setAttemptStage setFirst
    cases Nat.beq p.attemptId aid with
    | false => exact congrArg (List.cons p) (setAttemptStageEqSetFirst aid newSt ps)
    | true => rfl

private theorem amendOblListEqSetFirst (oid dig dl : Nat) :
    ∀ os : List ObligationItem,
      amendOblList oid dig dl os =
        setFirst (fun o => Nat.beq o.oblId oid)
          (fun o => { oblId := o.oblId, semanticSpecDigest := dig, deadline := dl, discharged := o.discharged }) os
  | [] => rfl
  | o :: os => by
    unfold amendOblList setFirst
    cases Nat.beq o.oblId oid with
    | false => exact congrArg (List.cons o) (amendOblListEqSetFirst oid dig dl os)
    | true => rfl

private theorem dropAttemptNoMatch (aid : Nat) :
    ∀ ps : List PendingAttempt,
      (∀ j, j < ps.length → ∀ p, listGetOpt ps j = some p → Nat.beq p.attemptId aid = false) →
      dropAttempt aid ps = ps
  | [], _ => rfl
  | p :: ps, hAll => by
    unfold dropAttempt
    rw [hAll 0 (Nat.zero_lt_succ _) p rfl]
    exact congrArg (List.cons p) (dropAttemptNoMatch aid ps (fun j hj q hG => hAll (j + 1) (Nat.succ_lt_succ hj) q hG))

private theorem setAttemptStageNoMatch (aid : Nat) (newSt : AttemptStage) :
    ∀ ps : List PendingAttempt,
      (∀ j, j < ps.length → ∀ p, listGetOpt ps j = some p → Nat.beq p.attemptId aid = false) →
      setAttemptStage aid newSt ps = ps
  | [], _ => rfl
  | p :: ps, hAll => by
    unfold setAttemptStage
    rw [hAll 0 (Nat.zero_lt_succ _) p rfl]
    exact congrArg (List.cons p) (setAttemptStageNoMatch aid newSt ps (fun j hj q hG => hAll (j + 1) (Nat.succ_lt_succ hj) q hG))

private theorem amendOblListNoMatch (oid dig dl : Nat) :
    ∀ os : List ObligationItem,
      (∀ j, j < os.length → ∀ o, listGetOpt os j = some o → Nat.beq o.oblId oid = false) →
      amendOblList oid dig dl os = os
  | [], _ => rfl
  | o :: os, hAll => by
    unfold amendOblList
    rw [hAll 0 (Nat.zero_lt_succ _) o rfl]
    exact congrArg (List.cons o) (amendOblListNoMatch oid dig dl os (fun j hj q hG => hAll (j + 1) (Nat.succ_lt_succ hj) q hG))

private theorem mulStep2 (x d : Nat) : (x + 1) * d + d = (x + 2) * d := by
  have h : (x + 2) * d = (x + 1) * d + 1 * d := addMulSplit (x + 1) 1 d
  rw [Nat.one_mul] at h; exact h.symm

private theorem execDropAttemptCleanOk (mod : WModule) (fuel oPtr aid : Nat)
    (ps : List PendingAttempt) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hPages : 1 ≤ mem.pages)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hAid64 : aid < u64Mod)
    (hPLen : ps.length ≤ maxPending)
    (hPLenLoad : loadU64LE mem (oPtr + offPendingLen) = some ps.length)
    (hPList : memHasPendingList mem (oPtr + offPending) ps)
    (hFuel : 300 ≤ fuel) :
    ∃ memOut,
      execResIsVoid
        (execInstrs mod fuel
          { stack := [], locals := [.i32 oPtr, .i64 aid] ++ fnDropAttemptClean.locals.map wValDefault, mem := mem }
          fnDropAttemptClean.body)
        memOut ∧
      memOut.pages = mem.pages ∧
      loadU64LE memOut (oPtr + offPendingLen) = some (dropAttempt aid ps).length ∧
      memHasPendingList memOut (oPtr + offPending) (dropAttempt aid ps) ∧
      memPreservesRange mem memOut 0 (oPtr + offPendingLen) ∧
      memPreservesRange mem memOut (oPtr + offPendingLen + 8) (oPtr + offPending) ∧
      memPreservesRange mem memOut (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes := by
  have hCopyReady := hReady.2.1
  have hTy := hReady.1
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hBaseEnd : oPtr + offPending + maxPending * pendingEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : ps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hLen64 : ps.length < u64Mod := ltU64 maxPending rfl |> Nat.lt_of_le_of_lt hPLen
  have hLenOffEnd : oPtr + offPendingLen + 8 ≤ memByteSize mem :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPages)
  have hHdr : execInstrs mod fuel
      { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [ .localGet 0, .i64Load offPendingLen, .localTee 6, .i32WrapI64, .localSet 2,
        .localGet 0, .i32Const offPending, .i32Add, .localSet 5 ] =
      .normal { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 0, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .localTee 6, .i32WrapI64, .localSet 2,
        .localGet 0, .i32Const offPending, .i32Add, .localSet 5] : List WInstr) =
      [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.localTee 6] ++ ([.i32WrapI64] ++
      ([.localSet 2] ++ ([.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ [.localSet 5]))))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen oPtr ps.length _ _ _ hOP32 hPLenLoad]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 6 (.i64 ps.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel ps.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 2 (.i32 ps.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel offPending _ (constLtU32 offPending rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel oPtr offPending _ _ _ hOP32 (constLtU32 offPending rfl) hBase32]; dsimp only
    exact execLocalSet mod fuel 5 (.i32 (oPtr + offPending)) [] _ _ mem rfl
  let lsH : List WVal := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 0, .i32 0, .i32 (oPtr + offPending), .i64 ps.length]
  have hBodyEq : fnDropAttemptClean.body =
      [ .localGet 0, .i64Load offPendingLen, .localTee 6, .i32WrapI64, .localSet 2,
        .localGet 0, .i32Const offPending, .i32Add, .localSet 5 ] ++
      wasmForLoop 3 2
        [ .localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty
            ([ .localGet 3, .localSet 4,
               .localGet 2, .i32Const 1, .i32Sub, .localSet 2 ] ++
             wasmForLoopFrom 4 2
               [ .localGet 5, .localGet 4, .i32Const 1, .i32Add,
                 .i32Const pendingEntrySize, .i32Mul, .i32Add,
                 .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                 .i32Const pendingEntryWords,
                 .call fnIdxCopyWords ] ++
             [ .localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen,
               .ret ])
            [] ] := rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i l m =>
    m = mem ∧ l = [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length] ∧
    (∀ j, j < i → ∀ p, listGetOpt ps j = some p → Nat.beq p.attemptId aid = false)
  let Done : WStepResult → Prop := fun r =>
    ∃ memOut, execResIsVoid r memOut ∧
      memOut.pages = mem.pages ∧
      loadU64LE memOut (oPtr + offPendingLen) = some (dropAttempt aid ps).length ∧
      memHasPendingList memOut (oPtr + offPending) (dropAttempt aid ps) ∧
      memPreservesRange mem memOut 0 (oPtr + offPendingLen) ∧
      memPreservesRange mem memOut (oPtr + offPendingLen + 8) (oPtr + offPending) ∧
      memPreservesRange mem memOut (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes
  have hRun := execWasmForLoopDone mod 3 2 ps.length fuel _ Inv Done 280 hLen32
    (by
      have h1 : ps.length - 0 + 1 + 280 ≤ 16 + 1 + 280 := Nat.add_le_add_right (Nat.add_le_add_right hPLen 1) 280
      exact Nat.le_trans h1 (Nat.le_trans (natBleTrueIff 297 300 |>.mp rfl) hFuel))
    lsH lsH mem rfl rfl
    ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun l m hInv => by
      rcases hInv with ⟨hMEq, rfl, hNo⟩; rw [hMEq]
      dsimp only [Done]
      rw [dropAttemptNoMatch aid ps hNo]
      exact ⟨mem, ⟨_, Or.inl rfl⟩, rfl, hPLenLoad, hPList,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun f i l m hi hf hInv _ _ => by
      rcases hInv with ⟨hMEq, rfl, hPre⟩; rw [hMEq]
      obtain ⟨p, hGp⟩ := listGetOptSomeOfLt ps i hi
      have hP := memHasPendingListGet hPList hGp
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEpEnd : oPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes := by
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans hi hPLen)) _) hBaseEnd
      have hMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hEpEnd))
      have hEp32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hEpEnd)
      have hi32 := Nat.lt_trans hi hLen32
      have hCondEval : execInstrs mod f
          { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem }
          [.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq] =
          .normal { stack := [.i32 (cond (Nat.beq p.attemptId aid) 1 0)],
                    locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem } := by
        rw [show ([.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq] : List WInstr) =
          [.localGet 5] ++ ([.localGet 3] ++ ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++
          ([.i32Add] ++ ([.i64Load 0] ++ ([.localGet 1] ++ [.i64Eq])))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 5 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 3 _ rfl]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ (constLtU32 pendingEntrySize rfl)]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 (constLtU32 pendingEntrySize rfl) hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (oPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 (oPtr + offPending + i * pendingEntrySize) p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hP.2.1)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ rfl]; dsimp only
        rw [execI64Eq mod f p.attemptId aid [] _ mem (loadU64LELt hP.2.1) hAid64, natEqBoolToStd]
      cases hEq : Nat.beq p.attemptId aid with
      | false =>
        let thenB : List WInstr :=
          [ .localGet 3, .localSet 4,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2 ] ++
          wasmForLoopFrom 4 2
            [ .localGet 5, .localGet 4, .i32Const 1, .i32Add,
              .i32Const pendingEntrySize, .i32Mul, .i32Add,
              .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
              .i32Const pendingEntryWords,
              .call fnIdxCopyWords ] ++
          [ .localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen,
            .ret ]
        have hBodyF : execInstrs mod f
            { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem }
            [.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq,
             .ifElse .empty thenB []] =
            .normal { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem } := by
          rw [show ([.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq,
              .ifElse .empty thenB []] : List WInstr) =
            [.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq] ++
            [.ifElse .empty thenB []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseFalse mod f 0 [] _ mem .empty thenB [] (condBoolEqZero rfl), execInstrsNil]; rfl
        exact Or.inl ⟨_, mem, hBodyF, rfl, rfl, _, rfl,
          ⟨rfl, rfl, fun j hj q hGq => by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
            | inl hLt => exact hPre j hLt q hGq
            | inr hJ => subst hJ; rw [hGp] at hGq; injection hGq with hq; subst hq; exact hEq⟩⟩
      | true =>
        have hHit : ∀ q, listGetOpt ps i = some q → Nat.beq q.attemptId aid = true := by
          intro q hGq; rw [hGp] at hGq; injection hGq with hq; subst hq; exact hEq
        have hDF := listGetOptDropFirst (fun q : PendingAttempt => Nat.beq q.attemptId aid) ps hPre hHit hi
        rw [← dropAttemptEqDropFirst aid ps] at hDF
        have hLenPos : 1 ≤ ps.length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
        have hSub1 : ps.length - 1 < u32Mod := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLen32
        have hInit2 : execInstrs mod f
            { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem }
            [.localGet 3, .localSet 4, .localGet 2, .i32Const 1, .i32Sub, .localSet 2] =
            .normal { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 (ps.length - 1), .i32 i, .i32 i, .i32 (oPtr + offPending), .i64 ps.length], mem := mem } := by
          rw [show ([.localGet 3, .localSet 4, .localGet 2, .i32Const 1, .i32Sub, .localSet 2] : List WInstr) =
            [.localGet 3] ++ ([.localSet 4] ++ ([.localGet 2] ++ ([.i32Const 1] ++ ([.i32Sub] ++ [.localSet 2])))) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 3 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalSet mod f 4 (.i32 i) [] _ _ mem rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI32Const mod f 1 _ (constLtU32 1 rfl)]; dsimp only
          rw [execInstrsAppend, execI32Sub mod f ps.length 1 _ _ _ hLen32 (constLtU32 1 rfl) hLenPos]; dsimp only
          exact execLocalSet mod f 2 (.i32 (ps.length - 1)) [] _ _ mem rfl
        let lim := ps.length - 1
        let Inv2 : Nat → List WVal → WMem → Prop := fun j lj mj =>
          lj = [.i32 oPtr, .i64 aid, .i32 lim, .i32 i, .i32 j, .i32 (oPtr + offPending), .i64 ps.length] ∧
          (i ≤ j) ∧
          mj.pages = mem.pages ∧
          memPreservesRange mem mj 0 (oPtr + offPending + i * pendingEntrySize) ∧
          memPreservesRange mem mj (oPtr + offPending + j * pendingEntrySize) govMemPageBytes ∧
          (∀ k, i ≤ k → k < j →
            ∀ w, w < pendingEntryWords →
              loadU64LE mj (oPtr + offPending + k * pendingEntrySize + w * 8) =
              loadU64LE mem (oPtr + offPending + (k + 1) * pendingEntrySize + w * 8))
        let Done2 : WStepResult → Prop := fun r =>
          ∃ mj lj, r = .normal { stack := [], locals := lj, mem := mj } ∧ Inv2 lim lj mj
        have hShift := execWasmForLoopFromDone mod 4 2 lim i f _ Inv2 Done2 15 hSub1
          (by
            have h1 : (lim - i) + 1 + 15 ≤ 16 + 1 + 15 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (Nat.sub_le lim i) (Nat.le_trans (Nat.sub_le _ _) hPLen)) 1) 15
            exact Nat.le_trans h1 (Nat.le_trans (natBleTrueIff 32 280 |>.mp rfl) hf))
          [.i32 oPtr, .i64 aid, .i32 lim, .i32 i, .i32 i, .i32 (oPtr + offPending), .i64 ps.length]
          mem rfl rfl (Nat.le_sub_one_of_lt hi)
          ⟨rfl, Nat.le_refl i, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩
          (fun lj mj hI => ⟨mj, lj, rfl, hI⟩)
          (fun f2 j lj mj hj hf2 hI _ _ => by
            rcases hI with ⟨rfl, hIleJ, hPg, hPreM, hPostM, hSh⟩
            have hj1Lt : j + 1 < ps.length := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hj) (by
              have := addSubOfLe hLenPos; rw [Nat.add_comm] at this; exact Nat.le_of_eq this)
            have hj1End : oPtr + offPending + (j + 1) * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes := by
              rw [Nat.add_assoc, mulStep2 j pendingEntrySize]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.succ_le_of_lt hj1Lt) hPLen)) _) hBaseEnd
            have hjEnd : oPtr + offPending + j * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes := by
              have hStep : j * pendingEntrySize + pendingEntrySize = (j + 1) * pendingEntrySize := by
                rw [addMulSplit, Nat.one_mul]
              rw [Nat.add_assoc, hStep]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.le_of_lt hj1Lt) hPLen)) _) hBaseEnd
            have hSrc32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hj1End)
            have hDst32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hjEnd)
            have hSrcMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hj1End))
            have hDstMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hjEnd))
            have hj32 := Nat.lt_trans hj hSub1
            have hj132 := Nat.lt_trans hj1Lt hLen32
            have hDisjSD : (oPtr + offPending + (j + 1) * pendingEntrySize) + pendingEntryWords * 8 ≤
                (oPtr + offPending + j * pendingEntrySize) ∨
                (oPtr + offPending + j * pendingEntrySize) + pendingEntryWords * 8 ≤
                (oPtr + offPending + (j + 1) * pendingEntrySize) :=
              Or.inr (by
                show oPtr + offPending + j * pendingEntrySize + pendingEntrySize ≤ oPtr + offPending + (j + 1) * pendingEntrySize
                rw [Nat.add_assoc, show (j + 1) * pendingEntrySize = j * pendingEntrySize + pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]
                exact Nat.le_refl _)
            cases f2 with
            | zero => exact absurd hf2 (Nat.not_le_of_gt (Nat.zero_lt_succ _))
            | succ f2' =>
              obtain ⟨_, mNext, hCw, hPgN, hPreN, hPostN, hCopN⟩ :=
                execCopyWordsOk mod f2'
                  (oPtr + offPending + (j + 1) * pendingEntrySize)
                  (oPtr + offPending + j * pendingEntrySize)
                  pendingEntryWords mj
                  hj1End hjEnd hDisjSD (hPg.symm ▸ hPages)
                  (Nat.le_of_succ_le_succ hf2)
              have hStepB : execInstrs mod (f2' + 1)
                  { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 lim, .i32 i, .i32 j, .i32 (oPtr + offPending), .i64 ps.length], mem := mj }
                  [ .localGet 5, .localGet 4, .i32Const 1, .i32Add, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                    .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                    .i32Const pendingEntryWords, .call fnIdxCopyWords ] =
                  .normal { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 lim, .i32 i, .i32 j, .i32 (oPtr + offPending), .i64 ps.length], mem := mNext } := by
                rw [show ([.localGet 5, .localGet 4, .i32Const 1, .i32Add, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                    .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                    .i32Const pendingEntryWords, .call fnIdxCopyWords] : List WInstr) =
                  [.localGet 5] ++ ([.localGet 4] ++ ([.i32Const 1] ++ ([.i32Add] ++
                  ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++
                  ([.localGet 5] ++ ([.localGet 4] ++ ([.i32Const pendingEntrySize] ++
                  ([.i32Mul] ++ ([.i32Add] ++ ([.i32Const pendingEntryWords] ++ [.call fnIdxCopyWords])))))))))))) from rfl]
                rw [execInstrsAppend, execLocalGet mod (f2' + 1) 5 _ rfl]; dsimp only
                rw [execInstrsAppend, execLocalGet mod (f2' + 1) 4 _ rfl]; dsimp only
                rw [execInstrsAppend, execI32Const mod (f2' + 1) 1 _ (constLtU32 1 rfl)]; dsimp only
                rw [execInstrsAppend, execI32Add mod (f2' + 1) j 1 _ _ _ hj32 (constLtU32 1 rfl) hj132]; dsimp only
                rw [execInstrsAppend, execI32Const mod (f2' + 1) pendingEntrySize _ (constLtU32 pendingEntrySize rfl)]; dsimp only
                rw [execInstrsAppend, execI32Mul mod (f2' + 1) (j + 1) pendingEntrySize _ _ _ hj132 (constLtU32 pendingEntrySize rfl) hSrcMul32]; dsimp only
                rw [execInstrsAppend, execI32Add mod (f2' + 1) (oPtr + offPending) ((j + 1) * pendingEntrySize) _ _ _ hBase32 hSrcMul32 hSrc32]; dsimp only
                rw [execInstrsAppend, execLocalGet mod (f2' + 1) 5 _ rfl]; dsimp only
                rw [execInstrsAppend, execLocalGet mod (f2' + 1) 4 _ rfl]; dsimp only
                rw [execInstrsAppend, execI32Const mod (f2' + 1) pendingEntrySize _ (constLtU32 pendingEntrySize rfl)]; dsimp only
                rw [execInstrsAppend, execI32Mul mod (f2' + 1) j pendingEntrySize _ _ _ hj32 (constLtU32 pendingEntrySize rfl) hDstMul32]; dsimp only
                rw [execInstrsAppend, execI32Add mod (f2' + 1) (oPtr + offPending) (j * pendingEntrySize) _ _ _ hBase32 hDstMul32 hDst32]; dsimp only
                rw [execInstrsAppend, execI32Const mod (f2' + 1) pendingEntryWords _ (constLtU32 pendingEntryWords rfl)]; dsimp only
                exact execCallVoid_3i hCopyReady (by rw [hTy]; rfl) rfl rfl f2' _ _ _ _ _ mj mNext ⟨_, Or.inl hCw⟩
              exact Or.inl ⟨_, mNext, hStepB, rfl, rfl, _, rfl,
                ⟨rfl, Nat.le_trans hIleJ (Nat.le_succ j), hPgN.trans hPg,
                 memPreservesRangeTrans hPreM (memPreservesRangeSub hPreN (Nat.le_refl 0)
                   (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hIleJ) _)),
                 memPreservesRangeTrans
                   (memPreservesRangeSub hPostM
                     (by show oPtr + offPending + j * pendingEntrySize ≤ oPtr + offPending + (j + 1) * pendingEntrySize
                         rw [show (j + 1) * pendingEntrySize = j * pendingEntrySize + pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]
                         exact Nat.add_le_add_left (Nat.le_add_right _ _) _) (Nat.le_refl _))
                   (by show memPreservesRange mj mNext (oPtr + offPending + (j + 1) * pendingEntrySize) govMemPageBytes
                       rw [addMulSplit, Nat.one_mul, ← Nat.add_assoc]
                       exact hPostN),
                 fun k hki hkj1 w hw => by
                   cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkj1) with
                   | inl hLt =>
                     have hBound : oPtr + offPending + k * pendingEntrySize + w * 8 + 8 ≤
                         oPtr + offPending + j * pendingEntrySize := by
                       have hW : w * 8 + 8 ≤ pendingEntrySize := by
                         have : (w + 1) * 8 ≤ 13 * 8 := Nat.mul_le_mul_right 8 hw
                         rw [addMulSplit, Nat.one_mul] at this; exact this
                       have hK : k * pendingEntrySize + pendingEntrySize ≤ j * pendingEntrySize := by
                         have h1 : (k + 1) * pendingEntrySize ≤ j * pendingEntrySize := Nat.mul_le_mul_right pendingEntrySize hLt
                         rw [addMulSplit, Nat.one_mul] at h1; exact h1
                       rw [Nat.add_assoc]
                       exact Nat.le_trans (Nat.add_le_add_left hW _) (Nat.le_trans (Nat.add_le_add_left hK _) (Nat.le_refl _))
                     exact (hPreN _ (Nat.zero_le _) hBound).trans (hSh k hki hLt w hw)
                   | inr hEqK =>
                     subst hEqK
                     exact (hCopN w hw).trans (hPostM _
                       (by rw [show (k + 1) * pendingEntrySize = k * pendingEntrySize + pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]
                           exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (Nat.le_add_right _ _))
                       (by
                         have hW : w * 8 + 8 ≤ pendingEntrySize := by
                           have : (w + 1) * 8 ≤ 13 * 8 := Nat.mul_le_mul_right 8 hw
                           rw [addMulSplit, Nat.one_mul] at this; exact this
                         rw [Nat.add_assoc]
                         exact Nat.le_trans (Nat.add_le_add_left hW _) hj1End))⟩⟩)
        obtain ⟨mSh, ljSh, hShRes, hLjEq, _, hPgSh, hPreSh, hPostSh, hShCop⟩ := hShift
        have hStoreEnd : oPtr + offPendingLen + 8 ≤ memByteSize mSh :=
          Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd)
            (memByteSizeGePage (hPgSh.symm ▸ hPages))
        obtain ⟨mOut, hStInstr, hPgOut, hStore⟩ := execI64StoreAt mod f offPendingLen oPtr (ps.length - 1) [] _ mSh hOP32 hStoreEnd
        rw [i64MaskId (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLen64)] at hStore
        have hStVal : execInstrs mod f
            { stack := [], locals := ljSh, mem := mSh }
            [.localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen, .ret] =
            .ret { stack := [], locals := ljSh, mem := mOut } := by
          rcases hLjEq with rfl
          rw [show ([.localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen, .ret] : List WInstr) =
            [.localGet 0] ++ ([.localGet 6] ++ ([.i64Const 1] ++ ([.i64Sub] ++ ([.i64Store offPendingLen] ++ [.ret])))) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 6 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
          rw [execInstrsAppend, execI64Sub mod f ps.length 1 [.i32 oPtr] _ mSh hLen64 (ltU64 1 rfl) hLenPos]; dsimp only
          rw [execInstrsAppend, hStInstr]; dsimp only
          cases f <;> rfl
        have hStPres := memPreservesOutsideOfStore hStore
        have hNewLen : loadU64LE mOut (oPtr + offPendingLen) = some (dropAttempt aid ps).length := by
          rw [hDF.2.2, loadU64LEStoreU64LESelf hStore, i64MaskId (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLen64)]
        have hNewPList : memHasPendingList mOut (oPtr + offPending) (dropAttempt aid ps) := by
          refine memHasPendingListOfGet (fun j q hGq => ?_)
          have hOutP : memPreservesRange mSh mOut (oPtr + offPending) govMemPageBytes :=
            memPreservesRangeSub hStPres.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) offPending |>.mp rfl) oPtr) (Nat.le_refl _)
          cases Nat.lt_or_ge j i with
          | inl hJi =>
            rw [hDF.1 j hJi] at hGq
            have hOrig := memHasPendingListGet hPList hGq
            have hBound : oPtr + offPending + j * pendingEntrySize + pendingEntrySize ≤
                oPtr + offPending + i * pendingEntrySize := by
              rw [Nat.add_assoc, show j * pendingEntrySize + pendingEntrySize = (j + 1) * pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hJi) _
            exact memHasPendingPreserves
              (memPreservesRangeTrans
                (memPreservesRangeSub hPreSh (Nat.zero_le (oPtr + offPending)) (Nat.le_refl _))
                (memPreservesRangeSub hOutP (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.le_of_lt hi) hPLen)) _) hBaseEnd)))
              (Nat.le_add_right (oPtr + offPending) _) hBound hOrig
          | inr hGe =>
            rw [hDF.2.1 j hGe] at hGq
            have hJLim : j < lim := by
              have hLenD := hDF.2.2
              have hLt := listGetOptLtSome hGq
              exact Nat.lt_of_succ_lt_succ (by
                have := addSubOfLe hLenPos
                rw [Nat.add_comm] at this; exact Nat.lt_of_lt_of_le hLt (Nat.le_of_eq this.symm))
            have hOrig := memHasPendingListGet hPList hGq
            have hCopied := memHasPendingCopy hOrig (fun w hw => hShCop j hGe hJLim w hw)
            exact memHasPendingPreserves hOutP (Nat.le_add_right _ _)
              (by
                have hStep : j * pendingEntrySize + pendingEntrySize = (j + 1) * pendingEntrySize := by
                  rw [addMulSplit, Nat.one_mul]
                rw [Nat.add_assoc, hStep]
                exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.succ_le_of_lt hJLim) (Nat.le_trans (Nat.sub_le _ _) hPLen))) _) hBaseEnd)
              hCopied
        let thenBT : List WInstr :=
          [ .localGet 3, .localSet 4,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2 ] ++
          wasmForLoopFrom 4 2
            [ .localGet 5, .localGet 4, .i32Const 1, .i32Add,
              .i32Const pendingEntrySize, .i32Mul, .i32Add,
              .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
              .i32Const pendingEntryWords,
              .call fnIdxCopyWords ] ++
          [ .localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen,
            .ret ]
        have hBodyT : execInstrs mod f
            { stack := [], locals := [.i32 oPtr, .i64 aid, .i32 ps.length, .i32 i, .i32 0, .i32 (oPtr + offPending), .i64 ps.length], mem := mem }
            [.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq,
             .ifElse .empty thenBT []] =
            .ret { stack := [], locals := ljSh, mem := mOut } := by
          rw [show ([.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq,
              .ifElse .empty thenBT []] : List WInstr) =
            [.localGet 5, .localGet 3, .i32Const pendingEntrySize, .i32Mul, .i32Add, .i64Load 0, .localGet 1, .i64Eq] ++
            [.ifElse .empty thenBT []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseTrue mod f 1 [] _ mem .empty thenBT [] (condBoolNeZero rfl)]
          rw [show thenBT =
            [.localGet 3, .localSet 4, .localGet 2, .i32Const 1, .i32Sub, .localSet 2] ++
            (wasmForLoopFrom 4 2
              [ .localGet 5, .localGet 4, .i32Const 1, .i32Add,
                .i32Const pendingEntrySize, .i32Mul, .i32Add,
                .localGet 5, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add,
                .i32Const pendingEntryWords,
                .call fnIdxCopyWords ] ++
            [ .localGet 0, .localGet 6, .i64Const 1, .i64Sub, .i64Store offPendingLen, .ret ]) from rfl]
          rw [execInstrsAppend, hInit2]; dsimp only
          rw [execInstrsAppend, hShRes]; dsimp only
          rw [hStVal]; rfl
        exact Or.inr (Or.inr ⟨_, hBodyT, mOut, ⟨ljSh, Or.inr rfl⟩, hPgOut.trans hPgSh, hNewLen, hNewPList,
          memPreservesRangeTrans
            (memPreservesRangeSub hPreSh (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offPendingLen offPending |>.mp rfl) oPtr) (Nat.le_add_right _ _)))
            (memPreservesRangeSub hStPres.1 (Nat.le_refl 0) (Nat.le_refl _)),
          memPreservesRangeTrans
            (memPreservesRangeSub hPreSh (Nat.zero_le _) (Nat.le_add_right _ _))
            (memPreservesRangeSub hStPres.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offPending govStateSize |>.mp rfl) oPtr) hOEnd)),
          memPreservesRangeTrans
            (memPreservesRangeSub hPostSh (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.sub_le _ _) hPLen)) _) (Nat.le_refl _))
            (memPreservesRangeSub hStPres.2
              (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) offPending |>.mp rfl) oPtr) (Nat.le_add_right _ _))
              (Nat.le_refl _))⟩))
  rw [hBodyEq]
  rw [show ([.i32 oPtr, .i64 aid] ++ fnDropAttemptClean.locals.map wValDefault : List WVal) =
        [.i32 oPtr, .i64 aid, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0] from rfl]
  rw [execInstrsAppend, hHdr]; dsimp only
  exact hRun

private theorem execSetAttemptStageOk (mod : WModule) (fuel oPtr aid newStTag : Nat)
    (newSt : AttemptStage) (ps : List PendingAttempt) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hAid64 : aid < u64Mod)
    (hTagEq : newStTag = stageTag newSt)
    (hPLen : ps.length ≤ maxPending)
    (hPLenLoad : loadU64LE mem (oPtr + offPendingLen) = some ps.length)
    (hPList : memHasPendingList mem (oPtr + offPending) ps)
    (hFuel : 25 ≤ fuel) :
    ∃ memOut,
      execResIsVoid
        (execInstrs mod fuel
          { stack := [], locals := [.i32 oPtr, .i64 aid, .i64 newStTag] ++ fnSetAttemptStage.locals.map wValDefault, mem := mem }
          fnSetAttemptStage.body)
        memOut ∧
      memOut.pages = mem.pages ∧
      memHasPendingList memOut (oPtr + offPending) (setAttemptStage aid newSt ps) ∧
      memPreservesRange mem memOut 0 (oPtr + offPending) ∧
      memPreservesRange mem memOut (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes := by
  subst hTagEq
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hBaseEnd : oPtr + offPending + maxPending * pendingEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : ps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hPLen (natBleTrueIff _ _ |>.mp rfl))
  have hSt64 : stageTag newSt < u64Mod := Nat.lt_of_le_of_lt (stageTagLe2 newSt) (ltU64 2 rfl)
  have hHdr : execInstrs mod fuel
      { stack := [], locals := [.i32 oPtr, .i64 aid, .i64 (stageTag newSt), .i32 0, .i32 0, .i32 0], mem := mem }
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3] =
      .normal { stack := [], locals := [.i32 oPtr, .i64 aid, .i64 (stageTag newSt), .i32 ps.length, .i32 0, .i32 0], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3] : List WInstr) =
      [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i32WrapI64] ++ [.localSet 3])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offPendingLen oPtr ps.length _ _ _ hOP32 hPLenLoad]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel ps.length _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 3 (.i32 ps.length) [] _ _ mem rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i l m =>
    m = mem ∧
    listGetOpt l 0 = some (.i32 oPtr) ∧ listGetOpt l 1 = some (.i64 aid) ∧
    listGetOpt l 2 = some (.i64 (stageTag newSt)) ∧ listGetOpt l 3 = some (.i32 ps.length) ∧
    listGetOpt l 4 = some (.i32 i) ∧ l.length = 6 ∧
    (∀ j, j < i → ∀ p, listGetOpt ps j = some p → Nat.beq p.attemptId aid = false)
  let Done : WStepResult → Prop := fun r =>
    ∃ memOut, execResIsVoid r memOut ∧
      memOut.pages = mem.pages ∧
      memHasPendingList memOut (oPtr + offPending) (setAttemptStage aid newSt ps) ∧
      memPreservesRange mem memOut 0 (oPtr + offPending) ∧
      memPreservesRange mem memOut (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes
  have hBodyEq : fnSetAttemptStage.body =
      [.localGet 0, .i64Load offPendingLen, .i32WrapI64, .localSet 3] ++
      wasmForLoop 4 3
        [ .localGet 0, .i32Const offPending, .i32Add,
          .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty [ .localGet 5, .localGet 2, .i64Store 16, .ret ] [] ] := rfl
  rw [hBodyEq]
  rw [show ([.i32 oPtr, .i64 aid, .i64 (stageTag newSt)] ++ fnSetAttemptStage.locals.map wValDefault : List WVal) =
        [.i32 oPtr, .i64 aid, .i64 (stageTag newSt), .i32 0, .i32 0, .i32 0] from rfl]
  rw [execInstrsAppend, hHdr]; dsimp only
  exact execWasmForLoopDone mod 4 3 ps.length fuel _ Inv Done 0 hLen32
    (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add_right hPLen 1) (Nat.le_trans (natBleTrueIff 17 25 |>.mp rfl) hFuel))
    [.i32 oPtr, .i64 aid, .i64 (stageTag newSt), .i32 ps.length, .i32 0, .i32 0]
    [.i32 oPtr, .i64 aid, .i64 (stageTag newSt), .i32 ps.length, .i32 0, .i32 0]
    mem rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun l m hI => by
      rcases hI with ⟨hMEq, _, _, _, _, _, _, hNo⟩; rw [hMEq]
      dsimp only [Done]
      rw [setAttemptStageNoMatch aid newSt ps hNo]
      exact ⟨mem, ⟨l, Or.inl rfl⟩, rfl, hPList, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun f i l m hi _ hI _ _ => by
      rcases hI with ⟨hMEq, h0, h1, h2, h3, h4, hL, hPre⟩; rw [hMEq]
      obtain ⟨p, hGp⟩ := listGetOptSomeOfLt ps i hi
      have hP := memHasPendingListGet hPList hGp
      let ep := oPtr + offPending + i * pendingEntrySize
      have hStepE : i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEpEnd : ep + pendingEntrySize ≤ govMemPageBytes := by
        change oPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans hi hPLen)) _) hBaseEnd
      have hMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hEpEnd))
      have hEp32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ pendingEntrySize) hEpEnd)
      have hi32 := Nat.lt_trans hi hLen32
      obtain ⟨l5, hSet5, _⟩ := listSetSomeOfLt l 5 (.i32 ep) (hL ▸ (@natBltTrueIff 5 6).mp rfl)
      have h0_5 := (listGetOptSetNe l l5 5 0 _ hSet5 (neOfBlt rfl)).trans h0
      have h1_5 := (listGetOptSetNe l l5 5 1 _ hSet5 (neOfBlt rfl)).trans h1
      have h2_5 := (listGetOptSetNe l l5 5 2 _ hSet5 (neOfBlt rfl)).trans h2
      have h3_5 := (listGetOptSetNe l l5 5 3 _ hSet5 (neOfBlt rfl)).trans h3
      have h4_5 := (listGetOptSetNe l l5 5 4 _ hSet5 (neOfBlt rfl)).trans h4
      have h5_5 := listGetOptSetSelf l l5 5 _ hSet5
      have hL5 := (listSetLength l l5 5 _ hSet5).trans hL
      have hCondEval : execInstrs mod f { stack := [], locals := l, mem := mem }
          [.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
           .i64Load 0, .localGet 1, .i64Eq] =
          .normal { stack := [.i32 (cond (Nat.beq p.attemptId aid) 1 0)], locals := l5, mem := mem } := by
        rw [show ([.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
            .i64Load 0, .localGet 1, .i64Eq] : List WInstr) =
          [.localGet 0] ++ ([.i32Const offPending] ++ ([.i32Add] ++ ([.localGet 4] ++
          ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
          ([.i64Load 0] ++ ([.localGet 1] ++ [.i64Eq]))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offPending _ (constLtU32 offPending rfl)]; dsimp only
        rw [execInstrsAppend, execI32Add mod f oPtr offPending _ _ _ hOP32 (constLtU32 offPending rfl) hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 4 _ h4]; dsimp only
        rw [execInstrsAppend, execI32Const mod f pendingEntrySize _ (constLtU32 pendingEntrySize rfl)]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i pendingEntrySize _ _ _ hi32 (constLtU32 pendingEntrySize rfl) hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (oPtr + offPending) (i * pendingEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 5 (.i32 ep) [] l l5 mem hSet5]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep p.attemptId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hP.2.1)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_5]; dsimp only
        rw [execI64Eq mod f p.attemptId aid [] l5 mem (loadU64LELt hP.2.1) hAid64, natEqBoolToStd]
      cases hEq : Nat.beq p.attemptId aid with
      | false =>
        have hBodyF : execInstrs mod f { stack := [], locals := l, mem := mem }
            [.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
             .i64Load 0, .localGet 1, .i64Eq, .ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] =
            .normal { stack := [], locals := l5, mem := mem } := by
          rw [show ([.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
              .i64Load 0, .localGet 1, .i64Eq, .ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] : List WInstr) =
            [.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
             .i64Load 0, .localGet 1, .i64Eq] ++ [.ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseFalse mod f 0 [] l5 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
        obtain ⟨lNext, hSetN, _⟩ := listSetSomeOfLt l5 4 (.i32 (i + 1)) (hL5 ▸ (@natBltTrueIff 4 6).mp rfl)
        exact Or.inl ⟨l5, mem, hBodyF, h4_5, h3_5, lNext, hSetN,
          ⟨rfl,
           (listGetOptSetNe l5 lNext 4 0 _ hSetN (neOfBlt rfl)).trans h0_5,
           (listGetOptSetNe l5 lNext 4 1 _ hSetN (neOfBlt rfl)).trans h1_5,
           (listGetOptSetNe l5 lNext 4 2 _ hSetN (neOfBlt rfl)).trans h2_5,
           (listGetOptSetNe l5 lNext 4 3 _ hSetN (neOfBlt rfl)).trans h3_5,
           listGetOptSetSelf l5 lNext 4 _ hSetN,
           (listSetLength l5 lNext 4 _ hSetN).trans hL5,
           fun j hj q hGq => by
             cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
             | inl hLt => exact hPre j hLt q hGq
             | inr hJ => subst hJ; rw [hGp] at hGq; injection hGq with hq; subst hq; exact hEq⟩⟩
      | true =>
        have hHit : ∀ q, listGetOpt ps i = some q → Nat.beq q.attemptId aid = true := by
          intro q hGq; rw [hGp] at hGq; injection hGq with hq; subst hq; exact hEq
        have hSF := listGetOptSetFirst (fun q : PendingAttempt => Nat.beq q.attemptId aid) (fun q => { q with stage := newSt }) ps hPre hHit hi
        rw [← setAttemptStageEqSetFirst aid newSt ps] at hSF
        have hStEnd : ep + 16 + 8 ≤ memByteSize mem :=
          Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 pendingEntrySize |>.mp rfl) ep) hEpEnd) (memByteSizeGePage hPages)
        obtain ⟨mOut, hStI, hPgOut, hStore⟩ := execI64StoreAt mod f 16 ep (stageTag newSt) [] l5 mem hEp32 hStEnd
        rw [i64MaskId hSt64] at hStore
        have hBodyT : execInstrs mod f { stack := [], locals := l, mem := mem }
            [.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
             .i64Load 0, .localGet 1, .i64Eq, .ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] =
            .ret { stack := [], locals := l5, mem := mOut } := by
          rw [show ([.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
              .i64Load 0, .localGet 1, .i64Eq, .ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] : List WInstr) =
            [.localGet 0, .i32Const offPending, .i32Add, .localGet 4, .i32Const pendingEntrySize, .i32Mul, .i32Add, .localTee 5,
             .i64Load 0, .localGet 1, .i64Eq] ++ [.ifElse .empty [.localGet 5, .localGet 2, .i64Store 16, .ret] []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseTrue mod f 1 [] l5 mem .empty _ [] (condBoolNeZero rfl)]
          rw [show ([.localGet 5, .localGet 2, .i64Store 16, .ret] : List WInstr) =
            [.localGet 5] ++ ([.localGet 2] ++ ([.i64Store 16] ++ [.ret])) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 5 _ h5_5]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 2 _ h2_5]; dsimp only
          rw [execInstrsAppend, hStI]; dsimp only
          cases f <;> rfl
        have hPres := memPreservesOutsideOfStore hStore
        have hNewP : memHasPendingList mOut (oPtr + offPending) (setAttemptStage aid newSt ps) := by
          refine memHasPendingListOfGet (fun j q hGq => ?_)
          cases Nat.lt_or_ge j i with
          | inl hLt =>
            rw [hSF.1 j (Nat.ne_of_lt hLt)] at hGq
            have hOrig := memHasPendingListGet hPList hGq
            have hHi : oPtr + offPending + j * pendingEntrySize + pendingEntrySize ≤ ep + 16 := by
              change _ ≤ oPtr + offPending + i * pendingEntrySize + 16
              rw [Nat.add_assoc, show j * pendingEntrySize + pendingEntrySize = (j + 1) * pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hLt) _) (Nat.le_add_right _ 16)
            exact memHasPendingPreserves hPres.1 (Nat.zero_le _) hHi hOrig
          | inr hGe =>
            cases Nat.lt_or_eq_of_le hGe with
            | inl hGt =>
              rw [hSF.1 j (Nat.ne_of_gt hGt)] at hGq
              have hOrig := memHasPendingListGet hPList hGq
              have hLo : ep + 16 + 8 ≤ oPtr + offPending + j * pendingEntrySize := by
                change oPtr + offPending + i * pendingEntrySize + 24 ≤ _
                exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 pendingEntrySize |>.mp rfl) _)
                  (by rw [Nat.add_assoc, show i * pendingEntrySize + pendingEntrySize = (i + 1) * pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]; exact Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize hGt) _)
              exact memHasPendingPreserves hPres.2 hLo
                (Nat.le_trans (by rw [Nat.add_assoc, show j * pendingEntrySize + pendingEntrySize = (j + 1) * pendingEntrySize from by rw [addMulSplit, Nat.one_mul]]; exact Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans (Nat.succ_le_of_lt (listGetOptLtSome hGq)) hPLen)) _) hBaseEnd) hOrig
            | inr hEqJ =>
              subst hEqJ
              have hSet := hSF.2.1 p hGp
              rw [hSet] at hGq; injection hGq with hq; subst hq
              have hL0 := hPres.1 ep (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) ep)
              have hL8 := hPres.1 (ep + 8) (Nat.zero_le _) (Nat.le_refl (ep + 16))
              have hL16 : loadU64LE mOut (ep + 16) = some (stageTag newSt) := by
                rw [loadU64LEStoreU64LESelf hStore, i64MaskId hSt64]
              have hL24 := hPres.2 (ep + 24) (Nat.le_refl (ep + 24)) (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 32 pendingEntrySize |>.mp rfl) ep) hEpEnd)
              have hL32 := hPres.2 (ep + 32) (Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) ep) (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 40 pendingEntrySize |>.mp rfl) ep) hEpEnd)
              have hLDeps := memHasNatListPreserves hPres.2 (Nat.add_le_add_left (natBleTrueIff 24 40 |>.mp rfl) ep)
                (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hP.1) 40) (natBleTrueIff (40 + maxInnerDeps * 8) pendingEntrySize |>.mp rfl)) ep) hEpEnd) hP.2.2.2.2.2.2
              exact ⟨hP.1, hL0.trans hP.2.1, hL8.trans hP.2.2.1, hL16, hL24.trans hP.2.2.2.2.1, hL32.trans hP.2.2.2.2.2.1, hLDeps⟩
        exact Or.inr (Or.inr ⟨_, hBodyT, mOut, ⟨l5, Or.inr rfl⟩, hPgOut, hNewP,
          memPreservesRangeSub hPres.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 16)),
          memPreservesRangeSub hPres.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 pendingEntrySize |>.mp rfl) ep)
            (by change oPtr + offPending + i * pendingEntrySize + pendingEntrySize ≤ _
                rw [Nat.add_assoc, hStepE]; exact Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.le_trans hi hPLen)) _)) (Nat.le_refl _)⟩))

private theorem execAmendOblOk (mod : WModule) (fuel oPtr oid dig dl : Nat)
    (os : List ObligationItem) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hOid64 : oid < u64Mod) (hDig64 : dig < u64Mod) (hDl64 : dl < u64Mod)
    (hOLen : os.length ≤ maxObls)
    (hOLenLoad : loadU64LE mem (oPtr + offOblLen) = some os.length)
    (hOList : memHasOblList mem (oPtr + offObls) os)
    (hFuel : 25 ≤ fuel) :
    ∃ memOut,
      execResIsVoid
        (execInstrs mod fuel
          { stack := [], locals := [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl] ++ fnAmendObl.locals.map wValDefault, mem := mem }
          fnAmendObl.body)
        memOut ∧
      memOut.pages = mem.pages ∧
      memHasOblList memOut (oPtr + offObls) (amendOblList oid dig dl os) ∧
      memPreservesRange mem memOut 0 (oPtr + offObls) ∧
      memPreservesRange mem memOut (oPtr + offObls + maxObls * oblEntrySize) govMemPageBytes := by
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hBaseEnd : oPtr + offObls + maxObls * oblEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offObls + maxObls * oblEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : os.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hOLen (natBleTrueIff _ _ |>.mp rfl))
  have hHdr : execInstrs mod fuel
      { stack := [], locals := [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl, .i32 0, .i32 0, .i32 0], mem := mem }
      [.localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 4] =
      .normal { stack := [], locals := [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl, .i32 os.length, .i32 0, .i32 0], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 4] : List WInstr) =
      [.localGet 0] ++ ([.i64Load offOblLen] ++ ([.i32WrapI64] ++ [.localSet 4])) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offOblLen oPtr os.length _ _ _ hOP32 hOLenLoad]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel os.length _ _ _ hLen32]; dsimp only
    exact execLocalSet mod fuel 4 (.i32 os.length) [] _ _ mem rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i l m =>
    m = mem ∧
    listGetOpt l 0 = some (.i32 oPtr) ∧ listGetOpt l 1 = some (.i64 oid) ∧
    listGetOpt l 2 = some (.i64 dig) ∧ listGetOpt l 3 = some (.i64 dl) ∧
    listGetOpt l 4 = some (.i32 os.length) ∧ listGetOpt l 5 = some (.i32 i) ∧ l.length = 7 ∧
    (∀ j, j < i → ∀ o, listGetOpt os j = some o → Nat.beq o.oblId oid = false)
  let Done : WStepResult → Prop := fun r =>
    ∃ memOut, execResIsVoid r memOut ∧
      memOut.pages = mem.pages ∧
      memHasOblList memOut (oPtr + offObls) (amendOblList oid dig dl os) ∧
      memPreservesRange mem memOut 0 (oPtr + offObls) ∧
      memPreservesRange mem memOut (oPtr + offObls + maxObls * oblEntrySize) govMemPageBytes
  have hBodyEq : fnAmendObl.body =
      [.localGet 0, .i64Load offOblLen, .i32WrapI64, .localSet 4] ++
      wasmForLoop 5 4
        [ .localGet 0, .i32Const offObls, .i32Add,
          .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
          .i64Load 0, .localGet 1, .i64Eq,
          .ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] [] ] := rfl
  rw [hBodyEq]
  rw [show ([.i32 oPtr, .i64 oid, .i64 dig, .i64 dl] ++ fnAmendObl.locals.map wValDefault : List WVal) =
        [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl, .i32 0, .i32 0, .i32 0] from rfl]
  rw [execInstrsAppend, hHdr]; dsimp only
  exact execWasmForLoopDone mod 5 4 os.length fuel _ Inv Done 0 hLen32
    (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add_right hOLen 1) (Nat.le_trans (natBleTrueIff 17 25 |>.mp rfl) hFuel))
    [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl, .i32 os.length, .i32 0, .i32 0]
    [.i32 oPtr, .i64 oid, .i64 dig, .i64 dl, .i32 os.length, .i32 0, .i32 0]
    mem rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun l m hI => by
      rcases hI with ⟨hMEq, _, _, _, _, _, _, _, hNo⟩; rw [hMEq]
      dsimp only [Done]
      rw [amendOblListNoMatch oid dig dl os hNo]
      exact ⟨mem, ⟨l, Or.inl rfl⟩, rfl, hOList, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun f i l m hi _ hI _ _ => by
      rcases hI with ⟨hMEq, h0, h1, h2, h3, h4, h5, hL, hPre⟩; rw [hMEq]
      obtain ⟨o, hGo⟩ := listGetOptSomeOfLt os i hi
      have hO := memHasOblListGet hOList hGo
      let ep := oPtr + offObls + i * oblEntrySize
      have hStepE : i * oblEntrySize + oblEntrySize = (i + 1) * oblEntrySize := by
        rw [addMulSplit, Nat.one_mul]
      have hEpEnd : ep + oblEntrySize ≤ govMemPageBytes := by
        change oPtr + offObls + i * oblEntrySize + oblEntrySize ≤ govMemPageBytes
        rw [Nat.add_assoc, hStepE]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize (Nat.le_trans hi hOLen)) _) hBaseEnd
      have hMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ oblEntrySize) hEpEnd))
      have hEp32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ oblEntrySize) hEpEnd)
      have hi32 := Nat.lt_trans hi hLen32
      obtain ⟨l6, hSet6, _⟩ := listSetSomeOfLt l 6 (.i32 ep) (hL ▸ (@natBltTrueIff 6 7).mp rfl)
      have h0_6 := (listGetOptSetNe l l6 6 0 _ hSet6 (neOfBlt rfl)).trans h0
      have h1_6 := (listGetOptSetNe l l6 6 1 _ hSet6 (neOfBlt rfl)).trans h1
      have h2_6 := (listGetOptSetNe l l6 6 2 _ hSet6 (neOfBlt rfl)).trans h2
      have h3_6 := (listGetOptSetNe l l6 6 3 _ hSet6 (neOfBlt rfl)).trans h3
      have h4_6 := (listGetOptSetNe l l6 6 4 _ hSet6 (neOfBlt rfl)).trans h4
      have h5_6 := (listGetOptSetNe l l6 6 5 _ hSet6 (neOfBlt rfl)).trans h5
      have h6_6 := listGetOptSetSelf l l6 6 _ hSet6
      have hL6 := (listSetLength l l6 6 _ hSet6).trans hL
      have hCondEval : execInstrs mod f { stack := [], locals := l, mem := mem }
          [.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
           .i64Load 0, .localGet 1, .i64Eq] =
          .normal { stack := [.i32 (cond (Nat.beq o.oblId oid) 1 0)], locals := l6, mem := mem } := by
        rw [show ([.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
            .i64Load 0, .localGet 1, .i64Eq] : List WInstr) =
          [.localGet 0] ++ ([.i32Const offObls] ++ ([.i32Add] ++ ([.localGet 5] ++
          ([.i32Const oblEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 6] ++
          ([.i64Load 0] ++ ([.localGet 1] ++ [.i64Eq]))))))))) from rfl]
        rw [execInstrsAppend, execLocalGet mod f 0 _ h0]; dsimp only
        rw [execInstrsAppend, execI32Const mod f offObls _ (constLtU32 offObls rfl)]; dsimp only
        rw [execInstrsAppend, execI32Add mod f oPtr offObls _ _ _ hOP32 (constLtU32 offObls rfl) hBase32]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 5 _ h5]; dsimp only
        rw [execInstrsAppend, execI32Const mod f oblEntrySize _ (constLtU32 oblEntrySize rfl)]; dsimp only
        rw [execInstrsAppend, execI32Mul mod f i oblEntrySize _ _ _ hi32 (constLtU32 oblEntrySize rfl) hMul32]; dsimp only
        rw [execInstrsAppend, execI32Add mod f (oPtr + offObls) (i * oblEntrySize) _ _ _ hBase32 hMul32 hEp32]; dsimp only
        rw [execInstrsAppend, execLocalTee mod f 6 (.i32 ep) [] l l6 mem hSet6]; dsimp only
        rw [execInstrsAppend, execI64Load mod f 0 ep o.oblId _ _ _ hEp32 (by rw [Nat.add_zero]; exact hO.1)]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 1 _ h1_6]; dsimp only
        rw [execI64Eq mod f o.oblId oid [] l6 mem (loadU64LELt hO.1) hOid64, natEqBoolToStd]
      cases hEq : Nat.beq o.oblId oid with
      | false =>
        have hBodyF : execInstrs mod f { stack := [], locals := l, mem := mem }
            [.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
             .i64Load 0, .localGet 1, .i64Eq,
             .ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] =
            .normal { stack := [], locals := l6, mem := mem } := by
          rw [show ([.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] : List WInstr) =
            [.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
             .i64Load 0, .localGet 1, .i64Eq] ++
            [.ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseFalse mod f 0 [] l6 mem .empty _ [] (condBoolEqZero rfl), execInstrsNil]; rfl
        obtain ⟨lNext, hSetN, _⟩ := listSetSomeOfLt l6 5 (.i32 (i + 1)) (hL6 ▸ (@natBltTrueIff 5 7).mp rfl)
        exact Or.inl ⟨l6, mem, hBodyF, h5_6, h4_6, lNext, hSetN,
          ⟨rfl,
           (listGetOptSetNe l6 lNext 5 0 _ hSetN (neOfBlt rfl)).trans h0_6,
           (listGetOptSetNe l6 lNext 5 1 _ hSetN (neOfBlt rfl)).trans h1_6,
           (listGetOptSetNe l6 lNext 5 2 _ hSetN (neOfBlt rfl)).trans h2_6,
           (listGetOptSetNe l6 lNext 5 3 _ hSetN (neOfBlt rfl)).trans h3_6,
           (listGetOptSetNe l6 lNext 5 4 _ hSetN (neOfBlt rfl)).trans h4_6,
           listGetOptSetSelf l6 lNext 5 _ hSetN,
           (listSetLength l6 lNext 5 _ hSetN).trans hL6,
           fun j hj q hGq => by
             cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
             | inl hLt => exact hPre j hLt q hGq
             | inr hJ => subst hJ; rw [hGo] at hGq; injection hGq with hq; subst hq; exact hEq⟩⟩
      | true =>
        have hHit : ∀ q, listGetOpt os i = some q → Nat.beq q.oblId oid = true := by
          intro q hGq; rw [hGo] at hGq; injection hGq with hq; subst hq; exact hEq
        have hSF := listGetOptSetFirst (fun q : ObligationItem => Nat.beq q.oblId oid)
          (fun q => { oblId := q.oblId, semanticSpecDigest := dig, deadline := dl, discharged := q.discharged }) os hPre hHit hi
        rw [← amendOblListEqSetFirst oid dig dl os] at hSF
        have hSt1End : ep + 8 + 8 ≤ memByteSize mem :=
          Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 oblEntrySize |>.mp rfl) ep) hEpEnd) (memByteSizeGePage hPages)
        obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt mod f 8 ep dig [] l6 mem hEp32 hSt1End
        rw [i64MaskId hDig64] at hStore1
        have hSt2End : ep + 16 + 8 ≤ memByteSize m1 :=
          Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 oblEntrySize |>.mp rfl) ep) hEpEnd) (memByteSizeGePage (hPg1.symm ▸ hPages))
        obtain ⟨mOut, hSt2, hPg2, hStore2⟩ := execI64StoreAt mod f 16 ep dl [] l6 m1 hEp32 hSt2End
        rw [i64MaskId hDl64] at hStore2
        have hBodyT : execInstrs mod f { stack := [], locals := l, mem := mem }
            [.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
             .i64Load 0, .localGet 1, .i64Eq,
             .ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] =
            .ret { stack := [], locals := l6, mem := mOut } := by
          rw [show ([.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
              .i64Load 0, .localGet 1, .i64Eq,
              .ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] : List WInstr) =
            [.localGet 0, .i32Const offObls, .i32Add, .localGet 5, .i32Const oblEntrySize, .i32Mul, .i32Add, .localTee 6,
             .i64Load 0, .localGet 1, .i64Eq] ++
            [.ifElse .empty [.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] []] from rfl]
          rw [execInstrsAppend, hCondEval, hEq]; dsimp only [cond]
          rw [execIfElseTrue mod f 1 [] l6 mem .empty _ [] (condBoolNeZero rfl)]
          rw [show ([.localGet 6, .localGet 2, .i64Store 8, .localGet 6, .localGet 3, .i64Store 16, .ret] : List WInstr) =
            [.localGet 6] ++ ([.localGet 2] ++ ([.i64Store 8] ++ ([.localGet 6] ++ ([.localGet 3] ++ ([.i64Store 16] ++ [.ret]))))) from rfl]
          rw [execInstrsAppend, execLocalGet mod f 6 _ h6_6]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 2 _ h2_6]; dsimp only
          rw [execInstrsAppend, hSt1]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 6 _ h6_6]; dsimp only
          rw [execInstrsAppend, execLocalGet mod f 3 _ h3_6]; dsimp only
          rw [execInstrsAppend, hSt2]; dsimp only
          cases f <;> rfl
        have hP1 := memPreservesOutsideOfStore hStore1
        have hP2 := memPreservesOutsideOfStore hStore2
        have hPresPre : memPreservesRange mem mOut 0 (ep + 8) :=
          memPreservesRangeTrans hP1.1 (memPreservesRangeSub hP2.1 (Nat.le_refl 0) (Nat.le_add_right _ 8))
        have hPresPost : memPreservesRange mem mOut (ep + 24) govMemPageBytes :=
          memPreservesRangeTrans (memPreservesRangeSub hP1.2 (Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) ep) (Nat.le_refl _)) hP2.2
        have hNewO : memHasOblList mOut (oPtr + offObls) (amendOblList oid dig dl os) := by
          refine memHasOblListOfGet (fun j q hGq => ?_)
          cases Nat.lt_or_ge j i with
          | inl hLt =>
            rw [hSF.1 j (Nat.ne_of_lt hLt)] at hGq
            have hOrig := memHasOblListGet hOList hGq
            have hHi : oPtr + offObls + j * oblEntrySize + oblEntrySize ≤ ep + 8 := by
              change _ ≤ oPtr + offObls + i * oblEntrySize + 8
              rw [Nat.add_assoc, show j * oblEntrySize + oblEntrySize = (j + 1) * oblEntrySize from by rw [addMulSplit, Nat.one_mul]]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize hLt) _) (Nat.le_add_right _ 8)
            exact memHasOblPreserves hPresPre (Nat.zero_le _) hHi hOrig
          | inr hGe =>
            cases Nat.lt_or_eq_of_le hGe with
            | inl hGt =>
              rw [hSF.1 j (Nat.ne_of_gt hGt)] at hGq
              have hOrig := memHasOblListGet hOList hGq
              have hLo : ep + 24 ≤ oPtr + offObls + j * oblEntrySize := by
                change oPtr + offObls + i * oblEntrySize + 24 ≤ _
                exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 oblEntrySize |>.mp rfl) _)
                  (by rw [Nat.add_assoc, show i * oblEntrySize + oblEntrySize = (i + 1) * oblEntrySize from by rw [addMulSplit, Nat.one_mul]]; exact Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize hGt) _)
              exact memHasOblPreserves hPresPost hLo
                (Nat.le_trans (by rw [Nat.add_assoc, show j * oblEntrySize + oblEntrySize = (j + 1) * oblEntrySize from by rw [addMulSplit, Nat.one_mul]]; exact Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize (Nat.le_trans (Nat.succ_le_of_lt (listGetOptLtSome hGq)) hOLen)) _) hBaseEnd) hOrig
            | inr hEqJ =>
              subst hEqJ
              have hSet := hSF.2.1 o hGo
              have hEqQ : q = { oblId := o.oblId, semanticSpecDigest := dig, deadline := dl, discharged := o.discharged } :=
                Option.some.inj (hGq.symm.trans hSet)
              rw [hEqQ]
              have hL0 := (hPresPre ep (Nat.zero_le _) (Nat.le_refl (ep + 8))).trans hO.1
              have hL8 := (hP2.1 (ep + 8) (Nat.zero_le _) (Nat.le_refl (ep + 16))).trans (by rw [loadU64LEStoreU64LESelf hStore1, i64MaskId hDig64])
              have hL16 : loadU64LE mOut (ep + 16) = some dl := by
                rw [loadU64LEStoreU64LESelf hStore2, i64MaskId hDl64]
              have hL24 := (hPresPost (ep + 24) (Nat.le_refl (ep + 24)) hEpEnd).trans hO.2.2.2
              exact ⟨hL0, hL8, hL16, hL24⟩
        exact Or.inr (Or.inr ⟨_, hBodyT, mOut, ⟨l6, Or.inr rfl⟩, hPg2.trans hPg1, hNewO,
          memPreservesRangeSub hPresPre (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 8)),
          memPreservesRangeSub hPresPost (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 oblEntrySize |>.mp rfl) ep)
            (by change oPtr + offObls + i * oblEntrySize + oblEntrySize ≤ _
                rw [Nat.add_assoc, hStepE]; exact Nat.add_le_add_left (Nat.mul_le_mul_right oblEntrySize (Nat.le_trans hi hOLen)) _)) (Nat.le_refl _)⟩))

private theorem memHasDepEntryCopy {m1 m2 : WMem} {src dst : Nat} {d : DepEntry}
    (hSrc : memHasDepEntry m1 src d)
    (hCop : ∀ k, k < depEntryWords → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8)) :
    memHasDepEntry m2 dst d := by
  rcases hSrc with ⟨hLen, h0, h8, h16, hUps⟩
  have hAt : ∀ k, k < 11 → loadU64LE m2 (dst + k * 8) = loadU64LE m1 (src + k * 8) := hCop
  refine ⟨hLen,
    (by have := hAt 0 (natBltTrueIff.mp rfl); rw [Nat.zero_mul, Nat.add_zero] at this; exact this.trans h0),
    (hAt 1 (natBltTrueIff.mp rfl)).trans h8,
    (hAt 2 (natBltTrueIff.mp rfl)).trans h16,
    memHasNatListCopy hUps (fun k hk => by
      have hk11 : k + 3 < 11 := Nat.add_lt_add_right (Nat.lt_of_lt_of_le hk hLen) 3
      have hC := hAt (k + 3) hk11
      have hL : dst + (k + 3) * 8 = dst + 24 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 24, ← Nat.add_assoc]
      have hR : src + (k + 3) * 8 = src + 24 + k * 8 := by
        rw [addMulSplit, Nat.add_assoc, Nat.add_comm (k * 8) 24, ← Nat.add_assoc]
      rw [hL, hR] at hC; exact hC)⟩

private theorem execPrependDepOk (mod : WModule) (fuel oPtr depId depsPtr : Nat)
    (ds : List DepEntry) (ups : List Nat) (mem : WMem)
    (hReady : govHelpersCallReady mod)
    (hPages : 1 ≤ mem.pages)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDepId64 : depId < u64Mod)
    (hDLenLt : ds.length < maxDeps)
    (hDLenLoad : loadU64LE mem (oPtr + offDepRegLen) = some ds.length)
    (hDList : memHasDepList mem (oPtr + offDepReg) ds)
    (hUpsLen : ups.length ≤ maxInnerDeps)
    (hDepsGe8 : 8 ≤ depsPtr)
    (hDepsEnd : depsPtr + maxInnerDeps * 8 ≤ govMemPageBytes)
    (hDepsDisj : depsPtr + maxInnerDeps * 8 ≤ oPtr + offDepReg ∨ oPtr + offDepReg + maxDeps * depEntrySize ≤ depsPtr)
    (hUpsLenLoad : loadU64LE mem (depsPtr - 8) = some ups.length)
    (hUpsLenDisj : (depsPtr - 8) + 8 ≤ oPtr + offDepReg ∨ oPtr + offDepReg + maxDeps * depEntrySize ≤ depsPtr - 8)
    (hUps : memHasNatList mem depsPtr ups)
    (hFuel : 260 ≤ fuel) :
    ∃ memOut,
      execResIsVoid
        (execInstrs mod fuel
          { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length] ++ fnPrependDep.locals.map wValDefault, mem := mem }
          fnPrependDep.body)
        memOut ∧
      memOut.pages = mem.pages ∧
      loadU64LE memOut (oPtr + offDepRegLen) = some (ds.length + 1) ∧
      memHasDepList memOut (oPtr + offDepReg) ({ depId := depId, upstreamDeps := ups, attested := true } :: ds) ∧
      memPreservesRange mem memOut 0 (oPtr + offDepRegLen) ∧
      memPreservesRange mem memOut (oPtr + offDepRegLen + 8) (oPtr + offDepReg) ∧
      memPreservesRange mem memOut (oPtr + offDepReg + maxDeps * depEntrySize) govMemPageBytes := by
  have hCopyReady := hReady.2.1
  have hTy := hReady.1
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hBaseEnd : oPtr + offDepReg + maxDeps * depEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offDepReg + maxDeps * depEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hDeps32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd)
  have hLen32 : ds.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_of_lt hDLenLt) (natBleTrueIff _ _ |>.mp rfl))
  have hLen1_64 : ds.length + 1 < u64Mod := Nat.lt_of_le_of_lt hDLenLt (ltU64 maxDeps rfl)
  have hUps64 : ups.length < u64Mod := Nat.lt_of_le_of_lt hUpsLen (ltU64 maxInnerDeps rfl)
  have hUpsArrEnd : depsPtr + ups.length * 8 ≤ govMemPageBytes :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) depsPtr) hDepsEnd
  have hInit : execInstrs mod fuel
      { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 0, .i32 0, .i32 0, .i64 0], mem := mem }
      [ .localGet 0, .i64Load offDepRegLen, .localTee 7, .i32WrapI64, .localSet 4,
        .localGet 0, .i32Const offDepReg, .i32Add, .localSet 6,
        .localGet 4, .localSet 5 ] =
      .normal { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 ds.length, .i32 (oPtr + offDepReg), .i64 ds.length], mem := mem } := by
    rw [show ([.localGet 0, .i64Load offDepRegLen, .localTee 7, .i32WrapI64, .localSet 4,
        .localGet 0, .i32Const offDepReg, .i32Add, .localSet 6, .localGet 4, .localSet 5] : List WInstr) =
      [.localGet 0] ++ ([.i64Load offDepRegLen] ++ ([.localTee 7] ++ ([.i32WrapI64] ++
      ([.localSet 4] ++ ([.localGet 0] ++ ([.i32Const offDepReg] ++ ([.i32Add] ++
      ([.localSet 6] ++ ([.localGet 4] ++ [.localSet 5]))))))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offDepRegLen oPtr ds.length _ _ _ hOP32 hDLenLoad]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 7 (.i64 ds.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 mod fuel ds.length _ _ _ hLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 4 (.i32 ds.length) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel offDepReg _ (constLtU32 offDepReg rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel oPtr offDepReg _ _ _ hOP32 (constLtU32 offDepReg rfl) hBase32]; dsimp only
    rw [execInstrsAppend, execLocalSet mod fuel 6 (.i32 (oPtr + offDepReg)) [] _ _ mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 4 _ rfl]; dsimp only
    exact execLocalSet mod fuel 5 (.i32 ds.length) [] _ _ mem rfl
  let shiftBody : List WInstr :=
    [ .localGet 5, .i32Eqz, .brIf 1,
      .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
      .localGet 6, .localGet 5, .i32Const depEntrySize, .i32Mul, .i32Add,
      .localGet 6, .localGet 5, .i32Const 1, .i32Add, .i32Const depEntrySize, .i32Mul, .i32Add,
      .i32Const depEntryWords,
      .call fnIdxCopyWords,
      .br 0 ]
  have hShiftLoop : ∀ (n f : Nat) (m : WMem),
      n ≤ ds.length →
      n * 14 + 2 ≤ f →
      m.pages = mem.pages →
      memPreservesRange mem m 0 (oPtr + offDepReg + n * depEntrySize) →
      memPreservesRange mem m (oPtr + offDepReg + (ds.length + 1) * depEntrySize) govMemPageBytes →
      (∀ k, n ≤ k → k < ds.length →
        ∀ w, w < depEntryWords →
          loadU64LE m (oPtr + offDepReg + (k + 1) * depEntrySize + w * 8) =
          loadU64LE mem (oPtr + offDepReg + k * depEntrySize + w * 8)) →
      ∃ mSh,
        execInstrs mod f
          { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 n, .i32 (oPtr + offDepReg), .i64 ds.length], mem := m }
          [.loop .empty shiftBody] =
        .branch 0 { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 (oPtr + offDepReg), .i64 ds.length], mem := mSh } ∧
        mSh.pages = mem.pages ∧
        memPreservesRange mem mSh 0 (oPtr + offDepReg) ∧
        memPreservesRange mem mSh (oPtr + offDepReg + (ds.length + 1) * depEntrySize) govMemPageBytes ∧
        (∀ k, k < ds.length →
          ∀ w, w < depEntryWords →
            loadU64LE mSh (oPtr + offDepReg + (k + 1) * depEntrySize + w * 8) =
            loadU64LE mem (oPtr + offDepReg + k * depEntrySize + w * 8)) := by
    intro n
    induction n with
    | zero =>
      intro f m _ hf hPg hPre hPost hSh
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ f' =>
        refine ⟨m, ?_, hPg, by rw [Nat.zero_mul, Nat.add_zero] at hPre; exact hPre, hPost, fun k hk => hSh k (Nat.zero_le k) hk⟩
        rw [execLoopUnroll]
        change (match execInstrs mod f' _ shiftBody with
          | .normal _ => _ | .branch 0 _ => _ | .branch (d + 1) st => WStepResult.branch d st | .ret _ => _ | .trap => _ | .outOfFuel => _) = _
        have hB : execInstrs mod f'
            { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 (oPtr + offDepReg), .i64 ds.length], mem := m }
            shiftBody =
            WStepResult.branch 1 { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 (oPtr + offDepReg), .i64 ds.length], mem := m } := by
          let ls0 : List WVal := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 (oPtr + offDepReg), .i64 ds.length]
          have hS : shiftBody = [.localGet 5] ++ ([.i32Eqz] ++ ([.brIf 1] ++
            [ .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
              .localGet 6, .localGet 5, .i32Const depEntrySize, .i32Mul, .i32Add,
              .localGet 6, .localGet 5, .i32Const 1, .i32Add, .i32Const depEntrySize, .i32Mul, .i32Add,
              .i32Const depEntryWords, .call fnIdxCopyWords, .br 0 ])) := rfl
          rw [hS]
          rw [execInstrsAppend, execLocalGet mod f' 5 _ rfl]; dsimp only
          rw [execInstrsAppend, show execInstrs mod f' { stack := [.i32 0], locals := ls0, mem := m } [.i32Eqz] =
              .normal { stack := [.i32 1], locals := ls0, mem := m } from by rw [execInstrsSingleton]; cases f' <;> rfl]; dsimp only
          rw [execInstrsAppend]
          rw [show execInstrs mod f' { stack := [.i32 1], locals := ls0, mem := m } [.brIf 1] =
              WStepResult.branch 1 { stack := [], locals := ls0, mem := m } from by rw [execInstrsSingleton]; cases f' <;> rfl]
        rw [hB]
    | succ n ih =>
      intro f m hNLe hf hPg hPre hPost hSh
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ f' =>
        have hStep14 : n * 14 + 14 + 2 = (n + 1) * 14 + 2 := by rw [addMulSplit, Nat.one_mul]
        have hf' : n * 14 + 14 + 1 ≤ f' := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq hStep14) hf)
        have hSubFuel : n * 14 + 2 ≤ f' :=
          Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 2 15 |>.mp rfl) (n * 14)) hf'
        have hSrcEnd : oPtr + offDepReg + n * depEntrySize + depEntrySize ≤ govMemPageBytes := by
          have hStep : n * depEntrySize + depEntrySize = (n + 1) * depEntrySize := by rw [addMulSplit, Nat.one_mul]
          rw [Nat.add_assoc, hStep]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_trans hNLe (Nat.le_of_lt hDLenLt))) _) hBaseEnd
        have hDstEnd : oPtr + offDepReg + (n + 1) * depEntrySize + depEntrySize ≤ govMemPageBytes := by
          rw [Nat.add_assoc, mulStep2 n depEntrySize]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_trans (Nat.succ_le_succ hNLe) (Nat.succ_le_of_lt hDLenLt))) _) hBaseEnd
        have hSrc32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ depEntrySize) hSrcEnd)
        have hDst32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ depEntrySize) hDstEnd)
        have hSrcMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ depEntrySize) hSrcEnd))
        have hDstMul32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ depEntrySize) hDstEnd))
        have hn32 : n < u32Mod := Nat.lt_of_le_of_lt (Nat.le_of_succ_le hNLe) hLen32
        have hn1_32 : n + 1 < u32Mod := Nat.lt_of_le_of_lt hNLe hLen32
        have hDisjSD : (oPtr + offDepReg + n * depEntrySize) + depEntryWords * 8 ≤
            (oPtr + offDepReg + (n + 1) * depEntrySize) ∨
            (oPtr + offDepReg + (n + 1) * depEntrySize) + depEntryWords * 8 ≤
            (oPtr + offDepReg + n * depEntrySize) :=
          Or.inl (by
            show oPtr + offDepReg + n * depEntrySize + depEntrySize ≤ oPtr + offDepReg + (n + 1) * depEntrySize
            rw [Nat.add_assoc, show (n + 1) * depEntrySize = n * depEntrySize + depEntrySize from by rw [addMulSplit, Nat.one_mul]]
            exact Nat.le_refl _)
        cases f' with
        | zero => exact absurd hf' (Nat.not_le_of_gt (Nat.zero_lt_succ _))
        | succ f'' =>
          obtain ⟨_, m1, hCw, hPg1, hPre1, hPost1, hCop1⟩ :=
            execCopyWordsOk mod f''
              (oPtr + offDepReg + n * depEntrySize)
              (oPtr + offDepReg + (n + 1) * depEntrySize)
              depEntryWords m hSrcEnd hDstEnd hDisjSD (hPg.symm ▸ hPages)
              (by
                have : 14 ≤ f'' + 1 := Nat.le_trans (Nat.le_add_left 14 _) (Nat.le_trans (Nat.le_add_right _ 1) hf')
                have : 13 ≤ f'' := Nat.le_of_succ_le_succ this
                exact Nat.le_trans (natBleTrueIff 12 13 |>.mp rfl) this)
          have hStepB : execInstrs mod (f'' + 1)
              { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 (n + 1), .i32 (oPtr + offDepReg), .i64 ds.length], mem := m }
              shiftBody =
              .branch 0 { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 n, .i32 (oPtr + offDepReg), .i64 ds.length], mem := m1 } := by
            let lsN1 : List WVal := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 (n + 1), .i32 (oPtr + offDepReg), .i64 ds.length]
            let lsN : List WVal := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 n, .i32 (oPtr + offDepReg), .i64 ds.length]
            have hSBEq : shiftBody =
              [.localGet 5] ++ ([.i32Eqz] ++ ([.brIf 1] ++ ([.localGet 5] ++ ([.i32Const 1] ++ ([.i32Sub] ++
              ([.localSet 5] ++ ([.localGet 6] ++ ([.localGet 5] ++ ([.i32Const depEntrySize] ++ ([.i32Mul] ++
              ([.i32Add] ++ ([.localGet 6] ++ ([.localGet 5] ++ ([.i32Const 1] ++ ([.i32Add] ++
              ([.i32Const depEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.i32Const depEntryWords] ++
              ([.call fnIdxCopyWords] ++ [.br 0])))))))))))))))))))) := rfl
            rw [hSBEq]
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 5 _ rfl]; dsimp only
            rw [execInstrsAppend, show execInstrs mod (f'' + 1) { stack := [.i32 (n + 1)], locals := lsN1, mem := m } [.i32Eqz] =
                .normal { stack := [.i32 0], locals := lsN1, mem := m }
                from by
                  rw [execInstrsSingleton]
                  change WStepResult.normal { stack := [.i32 (cond (natEq (i32Mask (n + 1)) 0) 1 0)], locals := lsN1, mem := m } = _
                  rw [i32MaskId hn1_32, show natEq (n + 1) 0 = false from natEqFalseIff.mpr (succNeZero n)]; rfl]; dsimp only
            rw [execInstrsAppend, show execInstrs mod (f'' + 1) { stack := [.i32 0], locals := lsN1, mem := m } [.brIf 1] =
                .normal { stack := [], locals := lsN1, mem := m } from by rw [execInstrsSingleton]; rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 5 _ rfl]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f'' + 1) 1 _ (constLtU32 1 rfl)]; dsimp only
            rw [execInstrsAppend, execI32Sub mod (f'' + 1) (n + 1) 1 [] lsN1 m hn1_32 (constLtU32 1 rfl) (Nat.succ_le_succ (Nat.zero_le n))]; dsimp only
            rw [addSubCancel]
            rw [execInstrsAppend, execLocalSet mod (f'' + 1) 5 (.i32 n) [] lsN1 lsN m rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 6 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 5 _ rfl]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f'' + 1) depEntrySize _ (constLtU32 depEntrySize rfl)]; dsimp only
            rw [execInstrsAppend, execI32Mul mod (f'' + 1) n depEntrySize _ lsN m hn32 (constLtU32 depEntrySize rfl) hSrcMul32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f'' + 1) (oPtr + offDepReg) (n * depEntrySize) _ lsN m hBase32 hSrcMul32 hSrc32]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 6 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet mod (f'' + 1) 5 _ rfl]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f'' + 1) 1 _ (constLtU32 1 rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f'' + 1) n 1 _ lsN m hn32 (constLtU32 1 rfl) hn1_32]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f'' + 1) depEntrySize _ (constLtU32 depEntrySize rfl)]; dsimp only
            rw [execInstrsAppend, execI32Mul mod (f'' + 1) (n + 1) depEntrySize _ lsN m hn1_32 (constLtU32 depEntrySize rfl) hDstMul32]; dsimp only
            rw [execInstrsAppend, execI32Add mod (f'' + 1) (oPtr + offDepReg) ((n + 1) * depEntrySize) _ lsN m hBase32 hDstMul32 hDst32]; dsimp only
            rw [execInstrsAppend, execI32Const mod (f'' + 1) depEntryWords _ (constLtU32 depEntryWords rfl)]; dsimp only
            rw [execInstrsAppend, execCallVoid_3i hCopyReady (by rw [hTy]; rfl) rfl rfl f'' _ _ _ _ lsN m m1 ⟨_, Or.inl hCw⟩]; dsimp only
            rw [execInstrsSingleton]; rfl
          have hIH := ih (f'' + 1) m1 (Nat.le_of_succ_le hNLe) hSubFuel (hPg1.trans hPg)
            (memPreservesRangeTrans
              (memPreservesRangeSub hPre (Nat.le_refl 0) (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_succ n)) _))
              (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_succ n)) _)))
            (memPreservesRangeTrans hPost
              (memPreservesRangeSub hPost1 (by
                show oPtr + offDepReg + (n + 1) * depEntrySize + depEntrySize ≤ oPtr + offDepReg + (ds.length + 1) * depEntrySize
                rw [Nat.add_assoc, mulStep2 n depEntrySize]
                exact Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.succ_le_succ hNLe)) _) (Nat.le_refl _)))
            (fun k hkLo hkHi w hw => by
              cases Nat.lt_or_eq_of_le hkLo with
              | inl hGt =>
                have hLo : oPtr + offDepReg + (n + 1) * depEntrySize + depEntrySize ≤
                    oPtr + offDepReg + (k + 1) * depEntrySize + w * 8 := by
                  rw [Nat.add_assoc, mulStep2 n depEntrySize]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.succ_le_succ hGt)) _) (Nat.le_add_right _ _)
                have hHi : oPtr + offDepReg + (k + 1) * depEntrySize + w * 8 + 8 ≤ govMemPageBytes := by
                  have hW : w * 8 + 8 ≤ depEntrySize := by
                    have : (w + 1) * 8 ≤ 11 * 8 := Nat.mul_le_mul_right 8 hw
                    rw [addMulSplit, Nat.one_mul] at this; exact this
                  rw [Nat.add_assoc]
                  exact Nat.le_trans (Nat.add_le_add_left hW _)
                    (by rw [Nat.add_assoc (oPtr + offDepReg), mulStep2 k depEntrySize]
                        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_of_lt hkHi)) (Nat.succ_le_of_lt hDLenLt))) _) hBaseEnd)
                exact (hPost1 _ hLo hHi).trans (hSh k hGt hkHi w hw)
              | inr hEqK =>
                subst hEqK
                have hW : w * 8 + 8 ≤ depEntrySize := by
                  have : (w + 1) * 8 ≤ 11 * 8 := Nat.mul_le_mul_right 8 hw
                  rw [addMulSplit, Nat.one_mul] at this; exact this
                have hPreHi : oPtr + offDepReg + n * depEntrySize + w * 8 + 8 ≤ oPtr + offDepReg + (n + 1) * depEntrySize := by
                  rw [Nat.add_assoc (oPtr + offDepReg + n * depEntrySize),
                      Nat.add_assoc (oPtr + offDepReg),
                      show (n + 1) * depEntrySize = n * depEntrySize + depEntrySize from by rw [addMulSplit, Nat.one_mul]]
                  exact Nat.add_le_add_left (Nat.add_le_add_left hW _) _
                exact (hCop1 w hw).trans (hPre _ (Nat.zero_le _) hPreHi))
          obtain ⟨mSh, hShR, hPgS, hPreS, hPostS, hShS⟩ := hIH
          refine ⟨mSh, ?_, hPgS, hPreS, hPostS, hShS⟩
          rw [execLoopUnroll, hStepB]; exact hShR
  have hBodyEq : fnPrependDep.body =
      [ .localGet 0, .i64Load offDepRegLen, .localTee 7, .i32WrapI64, .localSet 4,
        .localGet 0, .i32Const offDepReg, .i32Add, .localSet 6,
        .localGet 4, .localSet 5 ] ++
      ([ .block .empty [ .loop .empty shiftBody ] ] ++
       [ .localGet 6, .localGet 1, .i64Store 0,
         .localGet 6, .i64Const 1, .i64Store 8,
         .localGet 6, .localGet 2, .i32Const 8, .i32Sub, .i64Load 0, .i64Store 16,
         .localGet 2, .localGet 6, .i32Const 24, .i32Add, .localGet 3, .call fnIdxCopyWords,
         .localGet 0, .localGet 7, .i64Const 1, .i64Add, .i64Store offDepRegLen ]) := rfl
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f' =>
    obtain ⟨mSh, hShExec, hPgSh, hPreSh, hPostSh, hShCop⟩ :=
      hShiftLoop ds.length (f' + 1) mem (Nat.le_refl _)
        (by
          have h1 : ds.length * 14 + 2 ≤ 16 * 14 + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right 14 (Nat.le_of_lt hDLenLt)) 2
          exact Nat.le_trans h1 (Nat.le_trans (natBleTrueIff 226 260 |>.mp rfl) hFuel))
        rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1))
    let base := oPtr + offDepReg
    have hD0End : base + depEntrySize ≤ govMemPageBytes :=
      Nat.le_trans (Nat.add_le_add_left (natBleTrueIff depEntrySize (maxDeps * depEntrySize) |>.mp rfl) base) hBaseEnd
    have hS0End : base + 0 + 8 ≤ memByteSize mSh :=
      Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 depEntrySize |>.mp rfl) base) hD0End) (memByteSizeGePage (hPgSh.symm ▸ hPages))
    obtain ⟨m1, hSt0, hPg1, hStore0⟩ := execI64StoreAt mod (f' + 1) 0 base depId [] _ mSh hBase32 hS0End
    rw [Nat.add_zero, i64MaskId hDepId64] at hStore0
    have hS1End : base + 8 + 8 ≤ memByteSize m1 :=
      Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 depEntrySize |>.mp rfl) base) hD0End) (memByteSizeGePage ((hPg1.trans hPgSh).symm ▸ hPages))
    obtain ⟨m2, hSt1, hPg2, hStore1⟩ := execI64StoreAt mod (f' + 1) 8 base 1 [] _ m1 hBase32 hS1End
    rw [i64MaskId (ltU64 1 rfl)] at hStore1
    have hPresShTo2 : ∀ a, (a + 8 ≤ base ∨ base + 16 ≤ a) → loadU64LE m2 a = loadU64LE mSh a := by
      intro a hO
      have hP0 := storeU64LEPreservesOutside hStore0
      have hP1 := storeU64LEPreservesOutside hStore1
      cases hO with
      | inl hL => exact (hP1.1 a (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right base 8))).trans (hP0.1 a (Nat.zero_le _) hL)
      | inr hR => exact (hP1.2 a hR).trans (hP0.2 a (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) base) hR))
    have hShPresUpsLen : loadU64LE mSh (depsPtr - 8) = some ups.length := by
      cases hUpsLenDisj with
      | inl hL => exact (hPreSh _ (Nat.zero_le _) hL).trans hUpsLenLoad
      | inr hR => exact (hPostSh _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.succ_le_of_lt hDLenLt)) _) hR)
        (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_comm (depsPtr - 8) 8, addSubOfLe hDepsGe8]))
          (Nat.le_trans (Nat.le_add_right depsPtr _) hDepsEnd))).trans hUpsLenLoad
    have hM2UpsLen : loadU64LE m2 (depsPtr - 8) = some ups.length := by
      have hDisj16 : (depsPtr - 8) + 8 ≤ base ∨ base + 16 ≤ depsPtr - 8 := by
        cases hUpsLenDisj with
        | inl hL => exact Or.inl hL
        | inr hR => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 (maxDeps * depEntrySize) |>.mp rfl) base) hR)
      exact (hPresShTo2 (depsPtr - 8) hDisj16).trans hShPresUpsLen
    have hS2End : base + 16 + 8 ≤ memByteSize m2 :=
      Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 depEntrySize |>.mp rfl) base) hD0End) (memByteSizeGePage ((hPg2.trans (hPg1.trans hPgSh)).symm ▸ hPages))
    obtain ⟨m3, hSt2, hPg3, hStore2⟩ := execI64StoreAt mod (f' + 1) 16 base ups.length [] _ m2 hBase32 hS2End
    rw [i64MaskId hUps64] at hStore2
    have hPresShTo3 : ∀ a, (a + 8 ≤ base ∨ base + 24 ≤ a) → loadU64LE m3 a = loadU64LE mSh a := by
      intro a hO
      have hP2 := storeU64LEPreservesOutside hStore2
      cases hO with
      | inl hL => exact (hP2.1 a (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right base 16))).trans (hPresShTo2 a (Or.inl hL))
      | inr hR => exact (hP2.2 a hR).trans (hPresShTo2 a (Or.inr (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) base) hR)))
    have hM3Ups : memHasNatList m3 depsPtr ups := by
      have hShUps : memHasNatList mSh depsPtr ups := by
        cases hDepsDisj with
        | inl hL => exact memHasNatListPreserves hPreSh (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) depsPtr) hL) hUps
        | inr hR => exact memHasNatListPreserves hPostSh (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.succ_le_of_lt hDLenLt)) _) hR) hUpsArrEnd hUps
      exact memHasNatListPreserves (fun a hLo hHi => by
        cases hDepsDisj with
        | inl hL => exact hPresShTo3 a (Or.inl (Nat.le_trans hHi (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) depsPtr) hL)))
        | inr hR => exact hPresShTo3 a (Or.inr (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 (maxDeps * depEntrySize) |>.mp rfl) base) (Nat.le_trans hR hLo))))
        (Nat.le_refl depsPtr) (Nat.le_refl _) hShUps
    have hDstUpsEnd : base + 24 + ups.length * 8 ≤ govMemPageBytes := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) 24) base)
        (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (24 + maxInnerDeps * 8) depEntrySize |>.mp rfl) base) hD0End)
    have hDisjUps : depsPtr + ups.length * 8 ≤ base + 24 ∨ (base + 24) + ups.length * 8 ≤ depsPtr := by
      cases hDepsDisj with
      | inl hL => exact Or.inl (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) depsPtr) (Nat.le_trans hL (Nat.le_add_right base 24)))
      | inr hR => exact Or.inr (by
          rw [Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) 24) base)
            (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (24 + maxInnerDeps * 8) depEntrySize |>.mp rfl) base)
              (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff depEntrySize (maxDeps * depEntrySize) |>.mp rfl) base) hR)))
    obtain ⟨_, m4, hCwUps, hPg4, hPre4, hPost4, hCop4⟩ :=
      execCopyWordsOk mod f' depsPtr (base + 24) ups.length m3
        hUpsArrEnd hDstUpsEnd hDisjUps ((hPg3.trans (hPg2.trans (hPg1.trans hPgSh))).symm ▸ hPages)
        (Nat.le_trans (Nat.add_le_add_right hUpsLen 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff 10 260 |>.mp rfl) hFuel)))
    have hS3End : oPtr + offDepRegLen + 8 ≤ memByteSize m4 :=
      Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offDepRegLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd)
        (memByteSizeGePage ((hPg4.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgSh)))).symm ▸ hPages))
    obtain ⟨mOut, hStLen, hPgOut, hStoreLen⟩ := execI64StoreAt mod (f' + 1) offDepRegLen oPtr (ds.length + 1) [] _ m4 hOP32 hS3End
    rw [i64MaskId hLen1_64] at hStoreLen
    have hTail : execInstrs mod (f' + 1)
        { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 base, .i64 ds.length], mem := mSh }
        [ .localGet 6, .localGet 1, .i64Store 0,
          .localGet 6, .i64Const 1, .i64Store 8,
          .localGet 6, .localGet 2, .i32Const 8, .i32Sub, .i64Load 0, .i64Store 16,
          .localGet 2, .localGet 6, .i32Const 24, .i32Add, .localGet 3, .call fnIdxCopyWords,
          .localGet 0, .localGet 7, .i64Const 1, .i64Add, .i64Store offDepRegLen ] =
        .normal { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 base, .i64 ds.length], mem := mOut } := by
      have hTEq : ([ .localGet 6, .localGet 1, .i64Store 0,
          .localGet 6, .i64Const 1, .i64Store 8,
          .localGet 6, .localGet 2, .i32Const 8, .i32Sub, .i64Load 0, .i64Store 16,
          .localGet 2, .localGet 6, .i32Const 24, .i32Add, .localGet 3, .call fnIdxCopyWords,
          .localGet 0, .localGet 7, .i64Const 1, .i64Add, .i64Store offDepRegLen ] : List WInstr) =
        [.localGet 6] ++ ([.localGet 1] ++ ([.i64Store 0] ++
        ([.localGet 6] ++ ([.i64Const 1] ++ ([.i64Store 8] ++
        ([.localGet 6] ++ ([.localGet 2] ++ ([.i32Const 8] ++ ([.i32Sub] ++ ([.i64Load 0] ++ ([.i64Store 16] ++
        ([.localGet 2] ++ ([.localGet 6] ++ ([.i32Const 24] ++ ([.i32Add] ++ ([.localGet 3] ++ ([.call fnIdxCopyWords] ++
        ([.localGet 0] ++ ([.localGet 7] ++ ([.i64Const 1] ++ ([.i64Add] ++ [.i64Store offDepRegLen]))))))))))))))))))))) := rfl
      rw [hTEq]
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, hSt0]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, hSt1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f' + 1) 8 _ (constLtU32 8 rfl)]; dsimp only
      rw [execInstrsAppend, execI32Sub mod (f' + 1) depsPtr 8 _ _ _ hDeps32 (constLtU32 8 rfl) hDepsGe8]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f' + 1) 0 (depsPtr - 8) ups.length _ _ _
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hDeps32) (by rw [Nat.add_zero]; exact hM2UpsLen)]; dsimp only
      rw [execInstrsAppend, hSt2]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f' + 1) 24 _ (constLtU32 24 rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f' + 1) base 24 _ _ _ hBase32 (constLtU32 24 rfl)
        (u32LeOfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 depEntrySize |>.mp rfl) base) hD0End))]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallVoid_3i hCopyReady (by rw [hTy]; rfl) rfl rfl f' _ _ _ _ _ m3 m4 ⟨_, Or.inl hCwUps⟩]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64AddWrap mod (f' + 1) ds.length 1]; dsimp only
      rw [i64MaskId (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_lt hDLenLt) (ltU64 maxDeps rfl)) (Nat.le_refl _)),
          i64MaskId (ltU64 1 rfl), i64MaskId hLen1_64]
      exact hStLen
    have hPL := memPreservesOutsideOfStore hStoreLen
    have hOffLeBase : oPtr + offDepRegLen + 8 ≤ base := by
      dsimp only [base]; rw [Nat.add_assoc]
      exact Nat.add_le_add_left (natBleTrueIff (offDepRegLen + 8) offDepReg |>.mp rfl) oPtr
    have hPresPreLen : memPreservesRange mem mOut 0 (oPtr + offDepRegLen) :=
      fun a hLo hHi =>
        (hPL.1 a hLo hHi).trans
          ((hPre4 a hLo (Nat.le_trans hHi (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hOffLeBase (Nat.le_add_right base 24))))).trans
            ((hPresShTo3 a (Or.inl (Nat.le_trans hHi (Nat.le_trans (Nat.le_add_right _ 8) hOffLeBase)))).trans
              (hPreSh a hLo (Nat.le_trans hHi (Nat.le_trans (Nat.le_add_right _ 8) hOffLeBase)))))
    have hPresMid : memPreservesRange mem mOut (oPtr + offDepRegLen + 8) base :=
      fun a hLo hHi =>
        (hPL.2 a hLo (Nat.le_trans hHi (Nat.le_trans (Nat.le_add_right base depEntrySize) hD0End))).trans
          ((hPre4 a (Nat.zero_le _) (Nat.le_trans hHi (Nat.le_add_right base 24))).trans
            ((hPresShTo3 a (Or.inl hHi)).trans (hPreSh a (Nat.zero_le _) hHi)))
    have hPresPostBase : memPreservesRange mSh mOut (base + depEntrySize) govMemPageBytes :=
      fun a hLo hHi =>
        (hPL.2 a (Nat.le_trans hOffLeBase (Nat.le_trans (Nat.le_add_right base depEntrySize) hLo)) hHi).trans
          ((hPost4 a (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUpsLen) 24) base) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (24 + maxInnerDeps * 8) depEntrySize |>.mp rfl) base) hLo)) hHi).trans
            (hPresShTo3 a (Or.inr (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 depEntrySize |>.mp rfl) base) hLo))))
    have hPresPostAll : memPreservesRange mem mOut (base + maxDeps * depEntrySize) govMemPageBytes :=
      fun a hLo hHi =>
        (hPresPostBase a (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff depEntrySize (maxDeps * depEntrySize) |>.mp rfl) base) hLo) hHi).trans
          (hPostSh a (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.succ_le_of_lt hDLenLt)) base) hLo) hHi)
    have hNewD0 : memHasDepEntry mOut base { depId := depId, upstreamDeps := ups, attested := true } := by
      have h0 := (hPL.2 base hOffLeBase (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 depEntrySize |>.mp rfl) base) hD0End)).trans
        ((hPre4 base (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) base)).trans
          (((storeU64LEPreservesOutside hStore2).1 base (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) base)).trans
            (((storeU64LEPreservesOutside hStore1).1 base (Nat.zero_le _) (Nat.le_refl (base + 8))).trans
              (by rw [loadU64LEStoreU64LESelf hStore0, i64MaskId hDepId64]))))
      have h8 := (hPL.2 (base + 8) (Nat.le_trans hOffLeBase (Nat.le_add_right base 8)) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 depEntrySize |>.mp rfl) base) hD0End)).trans
        ((hPre4 (base + 8) (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) base)).trans
          (((storeU64LEPreservesOutside hStore2).1 (base + 8) (Nat.zero_le _) (Nat.le_refl (base + 16))).trans
            (by rw [loadU64LEStoreU64LESelf hStore1, i64MaskId (ltU64 1 rfl)])))
      have h16 := (hPL.2 (base + 16) (Nat.le_trans hOffLeBase (Nat.le_add_right base 16)) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 depEntrySize |>.mp rfl) base) hD0End)).trans
        ((hPre4 (base + 16) (Nat.zero_le _) (Nat.le_refl (base + 24))).trans
          (by rw [loadU64LEStoreU64LESelf hStore2, i64MaskId hUps64]))
      have hUpsOut := memHasNatListPreserves hPL.2 (Nat.le_trans hOffLeBase (Nat.le_add_right base 24)) hDstUpsEnd
        (memHasNatListCopy hM3Ups hCop4)
      exact ⟨hUpsLen, h0, h8, h16, hUpsOut⟩
    have hNewDTail : memHasDepList mOut (base + depEntrySize) ds := by
      refine memHasDepListOfGet (fun k d hGd => ?_)
      have hk : k < ds.length := listGetOptLtSome hGd
      have hOrig := memHasDepListGet hDList hGd
      have hCopied := memHasDepEntryCopy hOrig (fun w hw => hShCop k hk w hw)
      have hLo : base + depEntrySize ≤ base + depEntrySize + k * depEntrySize := Nat.le_add_right _ _
      have hHi : base + depEntrySize + k * depEntrySize + depEntrySize ≤ govMemPageBytes := by
        have hStep : base + depEntrySize + k * depEntrySize = base + (k + 1) * depEntrySize := by
          rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm (k * depEntrySize) depEntrySize, ← Nat.add_assoc]
        rw [hStep, Nat.add_assoc, mulStep2 k depEntrySize]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right depEntrySize (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_of_lt hk)) (Nat.succ_le_of_lt hDLenLt))) _) hBaseEnd
      have hShEntry : memHasDepEntry mSh (base + (k + 1) * depEntrySize) d := hCopied
      have hShiftEq : base + depEntrySize + k * depEntrySize = base + (k + 1) * depEntrySize := by
        rw [addMulSplit, Nat.one_mul, Nat.add_assoc, Nat.add_comm (k * depEntrySize) depEntrySize, ← Nat.add_assoc]
      rw [hShiftEq]
      exact memHasDepEntryPreserves hPresPostBase (hShiftEq ▸ hLo) (hShiftEq ▸ hHi) hShEntry
    refine ⟨mOut, ?_, hPgOut.trans (hPg4.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgSh)))),
      by rw [loadU64LEStoreU64LESelf hStoreLen, i64MaskId hLen1_64],
      ⟨hNewD0, hNewDTail⟩,
      hPresPreLen,
      hPresMid,
      hPresPostAll⟩
    rw [hBodyEq]
    rw [show ([.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length] ++ fnPrependDep.locals.map wValDefault : List WVal) =
          [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 0, .i32 0, .i32 0, .i64 0] from rfl]
    rw [execInstrsAppend, hInit]; dsimp only
    rw [execInstrsAppend]
    have hBlk : execInstrs mod (f' + 1)
        { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 ds.length, .i32 base, .i64 ds.length], mem := mem }
        [.block .empty [.loop .empty shiftBody]] =
        .normal { stack := [], locals := [.i32 oPtr, .i64 depId, .i32 depsPtr, .i32 ups.length, .i32 ds.length, .i32 0, .i32 base, .i64 ds.length], mem := mSh } := by
      rw [execBlock, hShExec]; rfl
    rw [hBlk]; dsimp only
    exact ⟨_, Or.inl hTail⟩

/-! ## 5. Reusable Action Combinators & Universal Refinement -/

private theorem execGovHelpersReady :
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxCopyWords = some fnCopyWords ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxValidateInputs = some fnValidateInputs ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxDropAttempt = some fnDropAttemptClean ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxSetAttemptStage = some fnSetAttemptStage ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxAmendObl = some fnAmendObl ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxPrependDep = some fnPrependDep ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxV5FenceEnabled = some fnV5FenceEnabled ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxIsCleanState = some fnIsCleanState ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxAllValidDeps = some fnAllValidDeps ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxContainsNat = some fnContainsNat ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxHasAttemptId = some fnHasAttemptId ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxHasMatchingLocalQueue = some fnHasMatchingLocalQueue ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxHasAuthorizedLocalQueue = some fnHasAuthorizedLocalQueue ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxHasMatchingDispatch = some fnHasMatchingDispatch ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxHasMatchingIndeterminate = some fnHasMatchingIndeterminate ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxDepValid = some fnDepValid ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxRegisterEligible = some fnRegisterEligible ∧
    listGetOpt verifiedGovExecWasmModule.funcs fnIdxConfirmEligible = some fnConfirmEligible :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execCheckActionArgBoolOk (mod : WModule) (fuel aPtr off : Nat) (b : Bool)
    (ls : List WVal) (mem : WMem)
    (h1 : listGetOpt ls 1 = some (.i32 aPtr))
    (hAP32 : aPtr < u32Mod)
    (hB : memHasBool mem (aPtr + off) b) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem } (wasmCheckActionArgBool off) =
      .normal { stack := [], locals := ls, mem := mem } := by
  have hEq : wasmCheckActionArgBool off =
      [.localGet 1] ++ ([.i64Load off] ++ ([.i64Const 1] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet mod fuel 1 _ h1]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off aPtr (boolToU64 b) _ _ _ hAP32 hB]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel (boolToU64 b) 1 [] ls mem (loadU64LELt hB) (ltU64 1 rfl)]; dsimp only
  rw [bltFalseOfLe (boolToU64Le1 b)]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execCheckActionDepsLenOk (mod : WModule) (fuel aPtr : Nat) (deps : List Nat)
    (ls : List WVal) (mem : WMem)
    (h1 : listGetOpt ls 1 = some (.i32 aPtr))
    (hAP32 : aPtr < u32Mod)
    (hLen : deps.length ≤ maxInnerDeps)
    (hLoad : loadU64LE mem (aPtr + offActDepsLen) = some deps.length) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmCheckActionDepsLen =
      .normal { stack := [], locals := ls, mem := mem } := by
  have hEq : wasmCheckActionDepsLen =
      [.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i64Const maxInnerDeps] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet mod fuel 1 _ h1]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel offActDepsLen aPtr deps.length _ _ _ hAP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel maxInnerDeps _ (ltU64 maxInnerDeps rfl)]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel deps.length maxInnerDeps [] ls mem (loadU64LELt hLoad) (ltU64 maxInnerDeps rfl)]; dsimp only
  rw [bltFalseOfLe hLen]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execCheckActionTokOk (mod : WModule) (fuel aPtr : Nat) (tok : ReceiptToken)
    (ls : List WVal) (mem : WMem)
    (h1 : listGetOpt ls 1 = some (.i32 aPtr))
    (hAEnd : aPtr + govActionSize ≤ govMemPageBytes)
    (hTok : memHasReceipt mem (aPtr + offActTok) tok)
    (hLsLen : ls.length = 11) :
    ∃ ls',
      execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmCheckActionTok =
        .normal { stack := [], locals := ls', mem := mem } ∧
      listSet ls 6 (.i32 (aPtr + offActTok)) = some ls' ∧
      listGetOpt ls' 6 = some (.i32 (aPtr + offActTok)) ∧
      ls'.length = 11 := by
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
  have hTokEnd : aPtr + offActTok + receiptEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offActTok + receiptEntrySize) govActionSize |>.mp rfl) aPtr) hAEnd
  have hTok32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hTokEnd)
  obtain ⟨ls', hSet6, _⟩ := listSetSomeOfLt ls 6 (.i32 (aPtr + offActTok)) (hLsLen ▸ (@natBltTrueIff 6 11).mp rfl)
  have h6 := listGetOptSetSelf ls ls' 6 _ hSet6
  have hL' := (listSetLength ls ls' 6 _ hSet6).trans hLsLen
  refine ⟨ls', ?_, hSet6, h6, hL'⟩
  have hEq : wasmCheckActionTok =
      [.localGet 1] ++ ([.i32Const offActTok] ++ ([.i32Add] ++ ([.localTee 6] ++
      ([.i64Load 24] ++ ([.i64Const 1] ++ ([.i64GtU] ++
      ([.localGet 6] ++ ([.i64Load 32] ++ ([.i64Const maxInnerDeps] ++ ([.i64GtU] ++
      ([.i32Or] ++ [.ifElse .empty [.i64Const 0, .ret] []]))))))))))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet mod fuel 1 _ h1]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel offActTok _ (constLtU32 offActTok rfl)]; dsimp only
  rw [execInstrsAppend, execI32Add mod fuel aPtr offActTok _ _ _ hAP32 (constLtU32 offActTok rfl) hTok32]; dsimp only
  rw [execInstrsAppend, execLocalTee mod fuel 6 (.i32 (aPtr + offActTok)) [] ls ls' mem hSet6]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel 24 (aPtr + offActTok) (boolToU64 tok.attestedOk) _ _ _ hTok32 hTok.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel (boolToU64 tok.attestedOk) 1 [] ls' mem (loadU64LELt hTok.2.2.2.2.1) (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 6 _ h6]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel 32 (aPtr + offActTok) tok.tokenDeps.length _ _ _ hTok32 hTok.2.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel maxInnerDeps _ (ltU64 maxInnerDeps rfl)]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel tok.tokenDeps.length maxInnerDeps _ ls' mem (loadU64LELt hTok.2.2.2.2.2.1) (ltU64 maxInnerDeps rfl)]; dsimp only
  rw [execInstrsAppend, execI32OrBool mod fuel _ _ [] ls' mem]; dsimp only
  rw [bltFalseOfLe (boolToU64Le1 tok.attestedOk), bltFalseOfLe hTok.1]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls' mem u64ModPos

private theorem execSeqOverflowCheckOk (mod : WModule) (fuel sPtr seqVal : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hLoad : loadU64LE mem (sPtr + offSeq) = some seqVal)
    (hFit : seqVal + 1 < u64Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmSeqOverflowCheck =
      .normal { stack := [], locals := ls, mem := mem } := by
  have hSeq64 := loadU64LELt hLoad
  have hEq : wasmSeqOverflowCheck =
      [.localGet 0] ++ ([.i64Load offSeq] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Eqz] ++ [.ifElse .empty [.i64Const 0, .ret] []])))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel offSeq sPtr seqVal _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel seqVal 1]; dsimp only
  rw [execInstrsAppend, show execInstrs mod fuel
      { stack := [.i64 (i64Mask (i64Mask seqVal + i64Mask 1))], locals := ls, mem := mem } [.i64Eqz] =
      .normal { stack := [.i32 (cond (natEq (seqVal + 1) u64Mod) 1 0)], locals := ls, mem := mem }
      from by
        rw [execInstrsSingleton]
        have hZ := u64SuccZeroIff seqVal hSeq64
        have hStep : WStepResult.normal { stack := [.i32 (cond (natEq (i64Mask (i64Mask (i64Mask seqVal + i64Mask 1))) 0) 1 0)], locals := ls, mem := mem } =
            WStepResult.normal { stack := [.i32 (cond (natEq (seqVal + 1) u64Mod) 1 0)], locals := ls, mem := mem } := by
          rw [i64MaskId (by unfold i64Mask; exact Nat.mod_lt _ u64ModPos), hZ]
        cases fuel with
        | zero => exact hStep
        | succ _ => exact hStep]; dsimp only
  rw [natEqFalseIff.mpr (Nat.ne_of_lt hFit)]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execCopyStateOk (mod : WModule) (fuel sPtr oPtr : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hCopy : listGetOpt mod.funcs fnIdxCopyWords = some fnCopyWords)
    (hTy : mod.types = govWasmTypes)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStateWords + 2 ≤ fuel)
    (ls : List WVal)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr)) :
    ∃ memOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmCopyState =
        .normal { stack := [], locals := ls, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memHasGovState memOut oPtr s ∧
      memPreservesRange mem memOut 0 oPtr ∧
      memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    obtain ⟨_, memOut, hCw, hPg, hPre, hPost, hCop⟩ :=
      execCopyWordsOk mod f sPtr oPtr govStateWords mem hS.1 hOEnd hDisjSO hPages (Nat.le_of_succ_le_succ hFuel)
    refine ⟨memOut, ?_, hPg, memHasGovStateCopy mem memOut sPtr oPtr s hS hOEnd hPg hCop, hPre, hPost⟩
    have hEq : wasmCopyState = [.localGet 0] ++ ([.localGet 2] ++ ([.i32Const govStateWords] ++ [.call fnIdxCopyWords])) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet mod (f + 1) 0 _ h0]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f + 1) 2 _ h2]; dsimp only
    rw [execInstrsAppend, execI32Const mod (f + 1) govStateWords _ (constLtU32 govStateWords rfl)]; dsimp only
    exact execCallVoid_3i hCopy (by rw [hTy]; rfl) rfl rfl f _ _ _ _ ls mem memOut ⟨_, Or.inl hCw⟩

private theorem execBumpSeqRet1Ok (mod : WModule) (fuel sPtr oPtr seqVal : Nat)
    (ls : List WVal) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr))
    (hSP32 : sPtr < u32Mod) (hOP32 : oPtr < u32Mod)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hLoad : loadU64LE mem (sPtr + offSeq) = some seqVal)
    (hFit : seqVal + 1 < u64Mod) :
    ∃ memOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem } (wasmBumpSeq ++ [.i64Const 1, .ret]) =
        .ret { stack := [.i64 1], locals := ls, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      storeU64LE mem (oPtr + offSeq) (seqVal + 1) = some memOut ∧
      loadU64LE memOut (oPtr + offSeq) = some (seqVal + 1) := by
  have hSeq64 := loadU64LELt hLoad
  have hStEnd : oPtr + offSeq + 8 ≤ memByteSize mem :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPages)
  obtain ⟨memOut, hSt, hPg, hStore⟩ := execI64StoreAt mod fuel offSeq oPtr (seqVal + 1) [] ls mem hOP32 hStEnd
  rw [i64MaskId hFit] at hStore
  refine ⟨memOut, ?_, hPg, hStore, by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hFit]⟩
  have hEq : wasmBumpSeq ++ [.i64Const 1, .ret] =
      [.localGet 2] ++ ([.localGet 0] ++ ([.i64Load offSeq] ++ ([.i64Const 1] ++ ([.i64Add] ++
      ([.i64Store offSeq] ++ ([.i64Const 1] ++ [.ret])))))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet mod fuel 2 _ h2]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel offSeq sPtr seqVal _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel seqVal 1]; dsimp only
  rw [i64MaskId hSeq64, i64MaskId (ltU64 1 rfl), i64MaskId hFit]
  rw [execInstrsAppend, hSt]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  cases fuel <;> rfl

private theorem execRejectCopyOk (mod : WModule) (fuel sPtr oPtr : Nat)
    (s : GovRuntimeState) (mem : WMem)
    (hCopy : listGetOpt mod.funcs fnIdxCopyWords = some fnCopyWords)
    (hTy : mod.types = govWasmTypes)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStateWords + 2 ≤ fuel)
    (ls : List WVal)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr)) :
    ∃ memOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmRejectCopy =
        .ret { stack := [.i64 1], locals := ls, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memHasGovState memOut oPtr s ∧
      memPreservesRange mem memOut 0 oPtr ∧
      memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes := by
  obtain ⟨memOut, hCp, hPg, hSO, hPre, hPost⟩ :=
    execCopyStateOk mod fuel sPtr oPtr s mem hCopy hTy hPages hS hOEnd hDisjSO hFuel ls h0 h2
  refine ⟨memOut, ?_, hPg, hSO, hPre, hPost⟩
  have hEq : wasmRejectCopy = wasmCopyState ++ ([.i64Const 1] ++ [.ret]) := rfl
  rw [hEq, execInstrsAppend, hCp]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  cases fuel <;> rfl

private theorem memHasGovActionPreserves {m1 m2 : WMem} {lo hi base : Nat} {a : GovAction}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ base) (hHi : base + govActionSize ≤ hi)
    (hA : memHasGovAction m1 base a) :
    memHasGovAction m2 base a := by
  have hS : ∀ off v, off + 8 ≤ govActionSize → loadU64LE m1 (base + off) = some v → loadU64LE m2 (base + off) = some v :=
    fun off _ hFit hL => loadU64LEPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base off))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hFit base) hHi) hL
  have hN : ∀ off xs, off + xs.length * 8 ≤ govActionSize → memHasNatList m1 (base + off) xs → memHasNatList m2 (base + off) xs :=
    fun off _ hFit hL => memHasNatListPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base off))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hFit base) hHi) hL
  have hR : ∀ off r, off + receiptEntrySize ≤ govActionSize → memHasReceipt m1 (base + off) r → memHasReceipt m2 (base + off) r :=
    fun off _ hFit hL => memHasReceiptPreserves hPres (Nat.le_trans hLo (Nat.le_add_right base off))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hFit base) hHi) hL
  refine ⟨hA.1, hS offActTag _ (natBleTrueIff _ _ |>.mp rfl) hA.2.1, ?_⟩
  cases a with
  | registerDep _ ups _ =>
    rcases hA.2.2 with ⟨hl, ha0, ha1, hdl, hd⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) ha1,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps ups (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd⟩
  | registerDepReject _ ups _ =>
    rcases hA.2.2 with ⟨hl, ha0, ha1, hdl, hd⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) ha1,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps ups (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd⟩
  | fenceCommit _ deps =>
    rcases hA.2.2 with ⟨hl, ha0, hdl, hd⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps deps (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd⟩
  | fenceReject => trivial
  | abortLocalQueue _ => exact hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2
  | dispatchToHost _ => exact hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2
  | dispatchTimeout _ => exact hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2
  | confirmAttempt _ deps tok =>
    rcases hA.2.2 with ⟨hl, ha0, hdl, hd, ht⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps deps (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd,
      hR offActTok tok (natBleTrueIff _ _ |>.mp rfl) ht⟩
  | confirmReject _ deps tok =>
    rcases hA.2.2 with ⟨hl, ha0, hdl, hd, ht⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps deps (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd,
      hR offActTok tok (natBleTrueIff _ _ |>.mp rfl) ht⟩
  | resolveUncertain _ deps _ _ =>
    rcases hA.2.2 with ⟨hl, ha0, ha1, ha2, hdl, hd⟩
    exact ⟨hl, hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) ha1,
      hS offActArg2 _ (natBleTrueIff _ _ |>.mp rfl) ha2,
      hS offActDepsLen _ (natBleTrueIff _ _ |>.mp rfl) hdl,
      hN offActDeps deps (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hl) _) (natBleTrueIff _ _ |>.mp rfl)) hd⟩
  | lateRefute _ _ => exact ⟨hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2.1, hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2.2⟩
  | reconciliationCut _ _ => exact ⟨hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2.1, hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2.2⟩
  | invokeBrake => trivial
  | invokeBrakeReject => trivial
  | revokeVote _ => exact hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2
  | sunsetRelease => trivial
  | humanReauthorize _ => exact hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) hA.2.2
  | migrate => trivial
  | migrateReject => trivial
  | amendObligation _ _ _ _ =>
    rcases hA.2.2 with ⟨ha0, ha1, ha2, ha3⟩
    exact ⟨hS offActArg0 _ (natBleTrueIff _ _ |>.mp rfl) ha0,
      hS offActArg1 _ (natBleTrueIff _ _ |>.mp rfl) ha1,
      hS offActArg2 _ (natBleTrueIff _ _ |>.mp rfl) ha2,
      hS offActArg3 _ (natBleTrueIff _ _ |>.mp rfl) ha3⟩
  | clockTick => trivial

private theorem memHasGovStatePreservesAction {m1 m2 : WMem} {aPtr oPtr : Nat} {a : GovAction}
    (hA : memHasGovAction m1 aPtr a)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hPre : memPreservesRange m1 m2 0 oPtr)
    (hPost : memPreservesRange m1 m2 (oPtr + govStateSize) govMemPageBytes) :
    memHasGovAction m2 aPtr a := by
  have hPres : memPreservesRange m1 m2 aPtr (aPtr + govActionSize) := by
    cases hDisjAO with
    | inl hL => exact memPreservesRangeSub hPre (Nat.zero_le aPtr) hL
    | inr hR => exact memPreservesRangeSub hPost hR hA.1
  exact memHasGovActionPreserves hPres (Nat.le_refl _) (Nat.le_refl _) hA

private theorem storeScalarPreservesGovState {m m' : WMem} {oPtr off v : Nat} {s : GovRuntimeState}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + off) v = some m') :
    let keep (f : Nat) : Prop := (f + 8 ≤ off ∨ off + 8 ≤ f) ∧ f + 8 ≤ govStateSize
    let keepRange (f len : Nat) : Prop := (f + len ≤ off ∨ off + 8 ≤ f) ∧ f + len ≤ govStateSize
    (∀ f v0, keep f → loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0) ∧
    (∀ f xs, keepRange f (xs.length * 8) → memHasNatList m (oPtr + f) xs → memHasNatList m' (oPtr + f) xs) ∧
    (∀ f xs, keepRange f (xs.length * pairEntrySize) → memHasPairList m (oPtr + f) xs → memHasPairList m' (oPtr + f) xs) ∧
    (∀ f os, keepRange f (os.length * oblEntrySize) → memHasOblList m (oPtr + f) os → memHasOblList m' (oPtr + f) os) ∧
    (∀ f ds, keepRange f (ds.length * depEntrySize) → memHasDepList m (oPtr + f) ds → memHasDepList m' (oPtr + f) ds) ∧
    (∀ f rs, keepRange f (rs.length * receiptEntrySize) → memHasReceiptList m (oPtr + f) rs → memHasReceiptList m' (oPtr + f) rs) ∧
    (∀ f ps, keepRange f (ps.length * pendingEntrySize) → memHasPendingList m (oPtr + f) ps → memHasPendingList m' (oPtr + f) ps) := by
  have hP := memPreservesOutsideOfStore hStore
  let keepRange (f len : Nat) : Prop := (f + len ≤ off ∨ off + 8 ≤ f) ∧ f + len ≤ govStateSize
  have hR : ∀ f len, keepRange f len → memPreservesRange m m' (oPtr + f) (oPtr + f + len) := by
    intro f len ⟨hDisj, hFit⟩
    cases hDisj with
    | inl hL => exact memPreservesRangeSub hP.1 (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr)
    | inr hR =>
      exact memPreservesRangeSub hP.2
        (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hR oPtr)
        (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hFit oPtr) hS.1)
  refine ⟨fun f v0 hK hL => by
      have hSub := hR f 8 hK
      exact (hSub (oPtr + f) (Nat.le_refl _) (Nat.le_refl _)).trans hL,
    (fun f xs hK hL => memHasNatListPreserves (hR f (xs.length * 8) hK) (Nat.le_refl _) (Nat.le_refl _) hL),
    fun f xs hK hL => memHasPairListPreserves (hR f (xs.length * pairEntrySize) hK) (Nat.le_refl _) (Nat.le_refl _) hL,
    fun f os hK hL => memHasOblListPreserves (hR f (os.length * oblEntrySize) hK) (Nat.le_refl _) (Nat.le_refl _) hL,
    fun f ds hK hL => memHasDepListPreserves (hR f (ds.length * depEntrySize) hK) (Nat.le_refl _) (Nat.le_refl _) hL,
    fun f rs hK hL => memHasReceiptListPreserves (hR f (rs.length * receiptEntrySize) hK) (Nat.le_refl _) (Nat.le_refl _) hL,
    fun f ps hK hL => memHasPendingListPreserves (hR f (ps.length * pendingEntrySize) hK) (Nat.le_refl _) (Nat.le_refl _) hL⟩

private theorem memHasGovStateSetSeq {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {newSeq : Nat}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offSeq) newSeq = some m')
    (hLt : newSeq < u64Mod) :
    memHasGovState m' oPtr { s with seq := newSeq } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : loadU64LE m' (oPtr + offSeq) = some newSeq := by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hLt]
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, _, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hK.1 offClock _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l0,
    hNew,
    hK.1 offStageEpoch _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l16,
    hK.1 offAvailTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l24,
    hK.1 offAvailAid _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l32,
    hK.1 offSuspended _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l40,
    hK.1 offValidUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l48,
    hK.1 offBrakeTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l56,
    hK.1 offBrakeUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l64,
    hK.1 offSunsetDuration _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l72,
    hK.1 offReinvokeBudget _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l80,
    hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l88,
    hK.1 offActiveDepsLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l96,
    hK.1 offLineageLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l104,
    hK.1 offTaintLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l112,
    hK.1 offClearedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l120,
    hK.1 offAuditLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l128,
    hK.1 offUsedAidLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l136,
    hK.1 offContestLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l144,
    hK.1 offOblLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l152,
    hK.1 offDepRegLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l160,
    hK.1 offConsumedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l168,
    hK.1 offPendingLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l176,
    hK.2.1 offActiveDeps _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a1,
    hK.2.1 offLineage _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a2,
    hK.2.2.1 offTaint _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a3,
    hK.2.2.1 offCleared _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a4,
    hK.2.2.1 offAudit _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a5,
    hK.2.1 offUsedAids _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a6,
    hK.2.1 offContest _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a7,
    hK.2.2.2.1 offObls _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a8,
    hK.2.2.2.2.1 offDepReg _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a9,
    hK.2.2.2.2.2.1 offConsumed _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a10,
    hK.2.2.2.2.2.2 offPending _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a11⟩

private theorem memHasGovStateSetClock {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {newClock : Nat}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offClock) newClock = some m')
    (hLt : newClock < u64Mod) :
    memHasGovState m' oPtr { s with clock := newClock } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : loadU64LE m' (oPtr + offClock) = some newClock := by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hLt]
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     _, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hNew,
    hK.1 offSeq _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l8,
    hK.1 offStageEpoch _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l16,
    hK.1 offAvailTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l24,
    hK.1 offAvailAid _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l32,
    hK.1 offSuspended _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l40,
    hK.1 offValidUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l48,
    hK.1 offBrakeTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l56,
    hK.1 offBrakeUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l64,
    hK.1 offSunsetDuration _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l72,
    hK.1 offReinvokeBudget _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l80,
    hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l88,
    hK.1 offActiveDepsLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l96,
    hK.1 offLineageLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l104,
    hK.1 offTaintLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l112,
    hK.1 offClearedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l120,
    hK.1 offAuditLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l128,
    hK.1 offUsedAidLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l136,
    hK.1 offContestLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l144,
    hK.1 offOblLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l152,
    hK.1 offDepRegLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l160,
    hK.1 offConsumedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l168,
    hK.1 offPendingLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l176,
    hK.2.1 offActiveDeps _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a1,
    hK.2.1 offLineage _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a2,
    hK.2.2.1 offTaint _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a3,
    hK.2.2.1 offCleared _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a4,
    hK.2.2.1 offAudit _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a5,
    hK.2.1 offUsedAids _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a6,
    hK.2.1 offContest _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a7,
    hK.2.2.2.1 offObls _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a8,
    hK.2.2.2.2.1 offDepReg _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a9,
    hK.2.2.2.2.2.1 offConsumed _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a10,
    hK.2.2.2.2.2.2 offPending _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a11⟩

private theorem memHasGovStateSetStageEpoch {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {newEp : Nat}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offStageEpoch) newEp = some m')
    (hLt : newEp < u64Mod) :
    memHasGovState m' oPtr { s with stageEpoch := newEp } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : loadU64LE m' (oPtr + offStageEpoch) = some newEp := by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hLt]
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, _, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hK.1 offClock _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l0,
    hK.1 offSeq _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l8,
    hNew,
    hK.1 offAvailTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l24,
    hK.1 offAvailAid _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l32,
    hK.1 offSuspended _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l40,
    hK.1 offValidUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l48,
    hK.1 offBrakeTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l56,
    hK.1 offBrakeUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l64,
    hK.1 offSunsetDuration _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l72,
    hK.1 offReinvokeBudget _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l80,
    hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l88,
    hK.1 offActiveDepsLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l96,
    hK.1 offLineageLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l104,
    hK.1 offTaintLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l112,
    hK.1 offClearedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l120,
    hK.1 offAuditLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l128,
    hK.1 offUsedAidLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l136,
    hK.1 offContestLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l144,
    hK.1 offOblLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l152,
    hK.1 offDepRegLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l160,
    hK.1 offConsumedLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l168,
    hK.1 offPendingLen _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ l176,
    hK.2.1 offActiveDeps _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a1,
    hK.2.1 offLineage _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a2,
    hK.2.2.1 offTaint _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a3,
    hK.2.2.1 offCleared _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a4,
    hK.2.2.1 offAudit _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a5,
    hK.2.1 offUsedAids _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a6,
    hK.2.1 offContest _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a7,
    hK.2.2.2.1 offObls _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a8,
    hK.2.2.2.2.1 offDepReg _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a9,
    hK.2.2.2.2.2.1 offConsumed _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a10,
    hK.2.2.2.2.2.2 offPending _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a11⟩

private def wasmCasesFrom (k : Nat) : List (List WInstr) → List WInstr → List WInstr
  | [], tail => tail
  | b :: bs, tail => wasmCase k b ++ wasmCasesFrom (k + 1) bs tail

private theorem execGovStepDispatch (fuel sPtr aPtr oPtr : Nat)
    (s : GovRuntimeState) (a : GovAction) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (body : List WInstr) (res : WStepResult)
    (hCaseEq : listGetOpt
      [wasmAct0, wasmAct1, wasmAct2, wasmAct3, wasmAct4, wasmAct5, wasmAct6,
       wasmAct7, wasmAct8, wasmAct9, wasmAct10, wasmAct11, wasmAct12, wasmAct13,
       wasmAct14, wasmAct15, wasmAct16, wasmAct17, wasmAct18, wasmAct19, wasmAct20]
      (actionTag a) = some body)
    (hBody : execInstrs verifiedGovExecWasmModule fuel
      { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
      body = res)
    (hRet : ∃ v mOut ls', res = .ret { stack := [.i64 v], locals := ls', mem := mOut }) :
    ∃ v mOut ls', res = .ret { stack := [.i64 v], locals := ls', mem := mOut } ∧
      execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
        [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 v] mOut := by
  obtain ⟨v, mOut, ls', hResEq⟩ := hRet
  refine ⟨v, mOut, ls', hResEq, ?_⟩
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hTagLt : actionTag a < u64Mod := Nat.lt_of_le_of_lt (actionTagLe20 a) (ltU64 20 rfl)
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let lsT : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a), .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hValOk := execValidateInputsOk verifiedGovExecWasmModule f sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO
      (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff 21 govStepExecFuelBound |>.mp rfl) hFuel))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .localGet 2, .call fnIdxValidateInputs,
          .i32Eqz, .ifElse .empty [.i64Const 0, .ret] [],
          .localGet 1, .i64Load offActTag, .localSet 3 ] =
        .normal { stack := [], locals := lsT, mem := mem } := by
      rw [show ([ .localGet 0, .localGet 1, .localGet 2, .call fnIdxValidateInputs,
          .i32Eqz, .ifElse .empty [.i64Const 0, .ret] [],
          .localGet 1, .i64Load offActTag, .localSet 3 ] : List WInstr) =
        [.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.call fnIdxValidateInputs] ++
        ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
        ([.localGet 1] ++ ([.i64Load offActTag] ++ [.localSet 3]))))))) from rfl]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_3i fnValIdxReady rfl rfl rfl f _ _ _ _ ls0 mem mem 1 hValOk]; dsimp only
      rw [execInstrsAppend, show execInstrs verifiedGovExecWasmModule (f + 1) { stack := [.i32 1], locals := ls0, mem := mem } [.i32Eqz] =
          .normal { stack := [.i32 0], locals := ls0, mem := mem } from by rw [execInstrsSingleton]; rfl]; dsimp only
      rw [execInstrsAppend, show execInstrs verifiedGovExecWasmModule (f + 1)
          { stack := [.i32 0], locals := ls0, mem := mem } [.ifElse .empty [.i64Const 0, .ret] []] =
          .normal { stack := [], locals := ls0, mem := mem } from by rw [execInstrsSingleton]; rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActTag aPtr (actionTag a) _ _ _ hAP32 hA.2.1]; dsimp only
      exact execLocalSet verifiedGovExecWasmModule (f + 1) 3 (.i64 (actionTag a)) [] ls0 lsT mem rfl
    have hRun : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := lsT, mem := mem }
        (wasmCase 0 wasmAct0 ++ (wasmCase 1 wasmAct1 ++ (wasmCase 2 wasmAct2 ++ (wasmCase 3 wasmAct3 ++
         (wasmCase 4 wasmAct4 ++ (wasmCase 5 wasmAct5 ++ (wasmCase 6 wasmAct6 ++ (wasmCase 7 wasmAct7 ++
         (wasmCase 8 wasmAct8 ++ (wasmCase 9 wasmAct9 ++ (wasmCase 10 wasmAct10 ++ (wasmCase 11 wasmAct11 ++
         (wasmCase 12 wasmAct12 ++ (wasmCase 13 wasmAct13 ++ (wasmCase 14 wasmAct14 ++ (wasmCase 15 wasmAct15 ++
         (wasmCase 16 wasmAct16 ++ (wasmCase 17 wasmAct17 ++ (wasmCase 18 wasmAct18 ++ (wasmCase 19 wasmAct19 ++
         (wasmCase 20 wasmAct20 ++ [.i64Const 0]))))))))))))))))))))) =
        .ret { stack := [.i64 v], locals := ls', mem := mOut } := by
      have hChain : ∀ (xs : List (List WInstr)) (k : Nat) (tail : List WInstr),
          k + xs.length ≤ 21 →
          k ≤ actionTag a →
          actionTag a < k + xs.length →
          (∀ b, listGetOpt xs (actionTag a - k) = some b →
            execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := lsT, mem := mem } b =
              .ret { stack := [.i64 v], locals := ls', mem := mOut }) →
          execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := lsT, mem := mem }
            (wasmCasesFrom k xs tail) =
            .ret { stack := [.i64 v], locals := ls', mem := mOut } := by
        intro xs
        induction xs with
        | nil =>
          intro k _ _ hGe hLt _
          exact False.elim (Nat.not_lt_of_ge hGe hLt)
        | cons b bs ih =>
          intro k tail hBound hGe hLt hHit
          dsimp only [wasmCasesFrom]
          have hK64 : k < u64Mod := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right k (b :: bs).length) hBound) (ltU64 21 rfl)
          cases Nat.eq_or_lt_of_le hGe with
          | inl hEq =>
            have hEqSub : actionTag a - k = 0 := by rw [hEq, Nat.sub_self]
            have hB : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := lsT, mem := mem } b =
                .ret { stack := [.i64 v], locals := ls', mem := mOut } :=
              hHit b (by rw [hEqSub]; rfl)
            have hT := execWasmCaseTake verifiedGovExecWasmModule (f + 1) k b lsT mem _ (by rw [hEq]; rfl) hK64 hB (Or.inl ⟨_, rfl⟩)
            exact execInstrsRetMatch verifiedGovExecWasmModule (f + 1) _ _ _ _ hT
          | inr hGt =>
            have hNe : natEq (actionTag a) k = false := natEqFalseIff.mpr (Nat.ne_of_gt hGt)
            have hS' := execWasmCaseSkip verifiedGovExecWasmModule (f + 1) (actionTag a) k b lsT mem rfl hTagLt hK64 hNe
            rw [execInstrsAppend, hS']; dsimp only
            have hSub : actionTag a - k = (actionTag a - (k + 1)) + 1 := by
              have h1 : k + (actionTag a - k) = actionTag a := addSubOfLe hGe
              have h2 : (k + 1) + (actionTag a - (k + 1)) = actionTag a := addSubOfLe (Nat.succ_le_of_lt hGt)
              have h3 : k + (actionTag a - k) = k + ((actionTag a - (k + 1)) + 1) := by
                rw [h1]
                calc actionTag a
                    = k + 1 + (actionTag a - (k + 1)) := h2.symm
                  _ = k + (1 + (actionTag a - (k + 1))) := Nat.add_assoc k 1 _
                  _ = k + ((actionTag a - (k + 1)) + 1) := by rw [Nat.add_comm 1 (actionTag a - (k + 1))]
              exact addLeftCancel h3
            exact ih (k + 1) tail
              (by rw [show k + 1 + bs.length = k + (b :: bs).length from by dsimp only [List.length]; rw [Nat.add_assoc, Nat.add_comm 1]]; exact hBound)
              (Nat.succ_le_of_lt hGt)
              (by rw [show k + 1 + bs.length = k + (b :: bs).length from by dsimp only [List.length]; rw [Nat.add_assoc, Nat.add_comm 1]]; exact hLt)
              (fun b' hG => hHit b' (by rw [hSub]; exact hG))
      exact hChain
        [wasmAct0, wasmAct1, wasmAct2, wasmAct3, wasmAct4, wasmAct5, wasmAct6,
         wasmAct7, wasmAct8, wasmAct9, wasmAct10, wasmAct11, wasmAct12, wasmAct13,
         wasmAct14, wasmAct15, wasmAct16, wasmAct17, wasmAct18, wasmAct19, wasmAct20]
        0 [.i64Const 0]
        (Nat.le_refl 21) (Nat.zero_le _)
        (Nat.lt_succ_of_le (actionTagLe20 a))
        (fun b hG => by
          rw [Nat.sub_zero] at hG
          rw [Option.some.inj (hG.symm.trans hCaseEq)]
          exact hBody.trans hResEq)
    have hBSplit : fnGovStepExecBin.body =
        [ .localGet 0, .localGet 1, .localGet 2, .call fnIdxValidateInputs,
          .i32Eqz, .ifElse .empty [.i64Const 0, .ret] [],
          .localGet 1, .i64Load offActTag, .localSet 3 ] ++
        (wasmCase 0 wasmAct0 ++ (wasmCase 1 wasmAct1 ++ (wasmCase 2 wasmAct2 ++ (wasmCase 3 wasmAct3 ++
         (wasmCase 4 wasmAct4 ++ (wasmCase 5 wasmAct5 ++ (wasmCase 6 wasmAct6 ++ (wasmCase 7 wasmAct7 ++
         (wasmCase 8 wasmAct8 ++ (wasmCase 9 wasmAct9 ++ (wasmCase 10 wasmAct10 ++ (wasmCase 11 wasmAct11 ++
         (wasmCase 12 wasmAct12 ++ (wasmCase 13 wasmAct13 ++ (wasmCase 14 wasmAct14 ++ (wasmCase 15 wasmAct15 ++
         (wasmCase 16 wasmAct16 ++ (wasmCase 17 wasmAct17 ++ (wasmCase 18 wasmAct18 ++ (wasmCase 19 wasmAct19 ++
         (wasmCase 20 wasmAct20 ++ [.i64Const 0]))))))))))))))))))))) := rfl
    unfold execModule
    change execFunc verifiedGovExecWasmModule (f + 1) fnIdxGovStepExecBin [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 v] mOut
    unfold execFunc
    rw [fnStepIdxReady]; dsimp only
    rw [show listGetOpt verifiedGovExecWasmModule.types fnGovStepExecBin.typeIdx =
          some { params := [.i32, .i32, .i32], results := [.i64] } from rfl]
    dsimp only
    change (match execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } fnGovStepExecBin.body with
      | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
    rw [hBSplit, execInstrsAppend, hPre]; dsimp only
    rw [hRun]; rfl

/-! ## 6. Action Refinement Helpers, `govActionNoOverflow`, and 21 Action Lemmas -/

/-- Exact minimal capacity and `u64` non-overflow conditions checked fail-closed by `wasmAct0..wasmAct20`. -/
def govActionNoOverflow (s : GovRuntimeState) : GovAction → Prop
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
    (hc = true → s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage) ∧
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

private theorem memHasGovStateSetHeaderField {m m' : WMem} {oPtr off v : Nat} {s s' : GovRuntimeState}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + off) v = some m')
    (hBnd : s'.worldFront.activeDeps.length = s.worldFront.activeDeps.length ∧
            s'.worldFront.lineageAncestry.length = s.worldFront.lineageAncestry.length ∧
            s'.worldFront.taintSet.length = s.worldFront.taintSet.length ∧
            s'.worldFront.clearedTaints.length = s.worldFront.clearedTaints.length ∧
            s'.auditDebts.length = s.auditDebts.length ∧
            s'.usedAttemptIds.length = s.usedAttemptIds.length ∧
            s'.openContestations.length = s.openContestations.length ∧
            s'.obligations.length = s.obligations.length ∧
            s'.depRegistry.length = s.depRegistry.length ∧
            s'.consumedReceipts.length = s.consumedReceipts.length ∧
            s'.pending.length = s.pending.length)
    (hHdr :
      loadU64LE m' (oPtr + offClock) = some s'.clock ∧
      loadU64LE m' (oPtr + offSeq) = some s'.seq ∧
      loadU64LE m' (oPtr + offStageEpoch) = some s'.stageEpoch ∧
      loadU64LE m' (oPtr + offAvailTag) = some (availTag s'.worldFront.availability) ∧
      loadU64LE m' (oPtr + offAvailAid) = some (availAid s'.worldFront.availability) ∧
      memHasBool m' (oPtr + offSuspended) s'.execNorm.suspendedByBrake ∧
      loadU64LE m' (oPtr + offValidUntil) = some s'.execNorm.validUntil ∧
      loadU64LE m' (oPtr + offBrakeTag) = some (brakeTag s'.brake.status) ∧
      loadU64LE m' (oPtr + offBrakeUntil) = some (brakeUntil s'.brake.status) ∧
      loadU64LE m' (oPtr + offSunsetDuration) = some s'.brake.sunsetDuration ∧
      loadU64LE m' (oPtr + offReinvokeBudget) = some s'.brake.reinvokeBudget ∧
      loadU64LE m' (oPtr + offQuorum) = some s'.brake.quorum)
    (hOff : off + 8 ≤ offActiveDepsLen)
    (hArrEq :
      s'.worldFront.activeDeps = s.worldFront.activeDeps ∧
      s'.worldFront.lineageAncestry = s.worldFront.lineageAncestry ∧
      s'.worldFront.taintSet = s.worldFront.taintSet ∧
      s'.worldFront.clearedTaints = s.worldFront.clearedTaints ∧
      s'.auditDebts = s.auditDebts ∧
      s'.usedAttemptIds = s.usedAttemptIds ∧
      s'.openContestations = s.openContestations ∧
      s'.obligations = s.obligations ∧
      s'.depRegistry = s.depRegistry ∧
      s'.consumedReceipts = s.consumedReceipts ∧
      s'.pending = s.pending) :
    memHasGovState m' oPtr s' := by
  have hK := storeScalarPreservesGovState hS hStore
  have hGe : ∀ f, offActiveDepsLen ≤ f → off + 8 ≤ f := fun _ hf => Nat.le_trans hOff hf
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     _, _, _, _, _, _, _, _, _, _, _, _,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rcases hBnd with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩
  rcases hArrEq with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11⟩
  exact ⟨hE, hb1 ▸ b1, hb2 ▸ b2, hb3 ▸ b3, hb4 ▸ b4, hb5 ▸ b5, hb6 ▸ b6, hb7 ▸ b7, hb8 ▸ b8, hb9 ▸ b9, hb10 ▸ b10, hb11 ▸ b11,
    hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2,
    ha1 ▸ hK.1 offActiveDepsLen _ ⟨Or.inr (hGe _ (Nat.le_refl _)), natBleTrueIff _ _ |>.mp rfl⟩ l96,
    ha2 ▸ hK.1 offLineageLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l104,
    ha3 ▸ hK.1 offTaintLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l112,
    ha4 ▸ hK.1 offClearedLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l120,
    ha5 ▸ hK.1 offAuditLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l128,
    ha6 ▸ hK.1 offUsedAidLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l136,
    ha7 ▸ hK.1 offContestLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l144,
    ha8 ▸ hK.1 offOblLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l152,
    ha9 ▸ hK.1 offDepRegLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l160,
    ha10 ▸ hK.1 offConsumedLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l168,
    ha11 ▸ hK.1 offPendingLen _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), natBleTrueIff _ _ |>.mp rfl⟩ l176,
    ha1 ▸ hK.2.1 offActiveDeps _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a1,
    ha2 ▸ hK.2.1 offLineage _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a2,
    ha3 ▸ hK.2.2.1 offTaint _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a3,
    ha4 ▸ hK.2.2.1 offCleared _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a4,
    ha5 ▸ hK.2.2.1 offAudit _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a5,
    ha6 ▸ hK.2.1 offUsedAids _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a6,
    ha7 ▸ hK.2.1 offContest _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a7,
    ha8 ▸ hK.2.2.2.1 offObls _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a8,
    ha9 ▸ hK.2.2.2.2.1 offDepReg _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a9,
    ha10 ▸ hK.2.2.2.2.2.1 offConsumed _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a10,
    ha11 ▸ hK.2.2.2.2.2.2 offPending _ ⟨Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl)), Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl)⟩ a11⟩

private theorem memHasGovStateSetTwoHeader {m m1 m2 : WMem} {oPtr off1 off2 v1 v2 : Nat}
    {s s' : GovRuntimeState}
    (hS : memHasGovState m oPtr s)
    (hSt1 : storeU64LE m (oPtr + off1) v1 = some m1)
    (hSt2 : storeU64LE m1 (oPtr + off2) v2 = some m2)
    (hOrd : off1 + 8 = off2)
    (hOff2 : off2 + 8 ≤ offActiveDepsLen)
    (hBnd : s'.worldFront.activeDeps.length = s.worldFront.activeDeps.length ∧
            s'.worldFront.lineageAncestry.length = s.worldFront.lineageAncestry.length ∧
            s'.worldFront.taintSet.length = s.worldFront.taintSet.length ∧
            s'.worldFront.clearedTaints.length = s.worldFront.clearedTaints.length ∧
            s'.auditDebts.length = s.auditDebts.length ∧
            s'.usedAttemptIds.length = s.usedAttemptIds.length ∧
            s'.openContestations.length = s.openContestations.length ∧
            s'.obligations.length = s.obligations.length ∧
            s'.depRegistry.length = s.depRegistry.length ∧
            s'.consumedReceipts.length = s.consumedReceipts.length ∧
            s'.pending.length = s.pending.length)
    (hArrEq :
      s'.worldFront.activeDeps = s.worldFront.activeDeps ∧
      s'.worldFront.lineageAncestry = s.worldFront.lineageAncestry ∧
      s'.worldFront.taintSet = s.worldFront.taintSet ∧
      s'.worldFront.clearedTaints = s.worldFront.clearedTaints ∧
      s'.auditDebts = s.auditDebts ∧
      s'.usedAttemptIds = s.usedAttemptIds ∧
      s'.openContestations = s.openContestations ∧
      s'.obligations = s.obligations ∧
      s'.depRegistry = s.depRegistry ∧
      s'.consumedReceipts = s.consumedReceipts ∧
      s'.pending = s.pending)
    (hHdr :
      (∀ f v0, (f + 8 ≤ off1 ∨ off2 + 8 ≤ f) → f + 8 ≤ govStateSize →
        loadU64LE m (oPtr + f) = some v0 → loadU64LE m2 (oPtr + f) = some v0) →
      loadU64LE m2 (oPtr + offClock) = some s'.clock ∧
      loadU64LE m2 (oPtr + offSeq) = some s'.seq ∧
      loadU64LE m2 (oPtr + offStageEpoch) = some s'.stageEpoch ∧
      loadU64LE m2 (oPtr + offAvailTag) = some (availTag s'.worldFront.availability) ∧
      loadU64LE m2 (oPtr + offAvailAid) = some (availAid s'.worldFront.availability) ∧
      memHasBool m2 (oPtr + offSuspended) s'.execNorm.suspendedByBrake ∧
      loadU64LE m2 (oPtr + offValidUntil) = some s'.execNorm.validUntil ∧
      loadU64LE m2 (oPtr + offBrakeTag) = some (brakeTag s'.brake.status) ∧
      loadU64LE m2 (oPtr + offBrakeUntil) = some (brakeUntil s'.brake.status) ∧
      loadU64LE m2 (oPtr + offSunsetDuration) = some s'.brake.sunsetDuration ∧
      loadU64LE m2 (oPtr + offReinvokeBudget) = some s'.brake.reinvokeBudget ∧
      loadU64LE m2 (oPtr + offQuorum) = some s'.brake.quorum) :
    memHasGovState m2 oPtr s' := by
  have hP1 := memPreservesOutsideOfStore hSt1
  have hP2 := memPreservesOutsideOfStore hSt2
  have hOff1Lt : off1 ≤ off2 := Nat.le_trans (Nat.le_add_right off1 8) (Nat.le_of_eq hOrd)
  have hPre2 : memPreservesRange m m2 0 (oPtr + off1) :=
    memPreservesRangeTrans hP1.1 (memPreservesRangeSub hP2.1 (Nat.le_refl 0) (Nat.add_le_add_left hOff1Lt oPtr))
  have hPost2 : memPreservesRange m m2 (oPtr + off2 + 8) govMemPageBytes :=
    memPreservesRangeTrans
      (memPreservesRangeSub hP1.2 (by rw [Nat.add_assoc, hOrd]; exact Nat.add_le_add_left (Nat.le_add_right off2 8) oPtr) (Nat.le_refl _))
      hP2.2
  have hPres : ∀ f v0, (f + 8 ≤ off1 ∨ off2 + 8 ≤ f) → f + 8 ≤ govStateSize →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m2 (oPtr + f) = some v0 := by
    intro f v0 hD hFit hLd
    cases hD with
    | inl hL => exact loadU64LEPreserves hPre2 (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | inr hR =>
      exact loadU64LEPreserves hPost2
        (by rw [Nat.add_assoc oPtr off2 8]; exact Nat.add_le_add_left hR oPtr)
        (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hFit oPtr) hS.1) hLd
  have hArr : ∀ f len, offActiveDepsLen ≤ f → f + len ≤ govStateSize → memPreservesRange m m2 (oPtr + f) (oPtr + f + len) := by
    intro f len hLo hHi
    refine memPreservesRangeSub hPost2 ?_ ?_
    · rw [Nat.add_assoc oPtr off2 8]; exact Nat.add_le_add_left (Nat.le_trans hOff2 hLo) oPtr
    · exact Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1
  have hH := hHdr hPres
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     _, _, _, _, _, _, _, _, _, _, _, _,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rcases hBnd with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩
  rcases hArrEq with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11⟩
  have hGe : ∀ f, offActiveDepsLen ≤ f → off2 + 8 ≤ f := fun _ hf => Nat.le_trans hOff2 hf
  exact ⟨hE, hb1 ▸ b1, hb2 ▸ b2, hb3 ▸ b3, hb4 ▸ b4, hb5 ▸ b5, hb6 ▸ b6, hb7 ▸ b7, hb8 ▸ b8, hb9 ▸ b9, hb10 ▸ b10, hb11 ▸ b11,
    hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.1,
    hH.2.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2.2,
    ha1 ▸ hPres offActiveDepsLen _ (Or.inr (hGe _ (Nat.le_refl _))) (natBleTrueIff _ _ |>.mp rfl) l96,
    ha2 ▸ hPres offLineageLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l104,
    ha3 ▸ hPres offTaintLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l112,
    ha4 ▸ hPres offClearedLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l120,
    ha5 ▸ hPres offAuditLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l128,
    ha6 ▸ hPres offUsedAidLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l136,
    ha7 ▸ hPres offContestLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l144,
    ha8 ▸ hPres offOblLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l152,
    ha9 ▸ hPres offDepRegLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l160,
    ha10 ▸ hPres offConsumedLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l168,
    ha11 ▸ hPres offPendingLen _ (Or.inr (hGe _ (natBleTrueIff _ _ |>.mp rfl))) (natBleTrueIff _ _ |>.mp rfl) l176,
    ha1 ▸ memHasNatListPreserves (hArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    ha2 ▸ memHasNatListPreserves (hArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    ha3 ▸ memHasPairListPreserves (hArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    ha4 ▸ memHasPairListPreserves (hArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    ha5 ▸ memHasPairListPreserves (hArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    ha6 ▸ memHasNatListPreserves (hArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    ha7 ▸ memHasNatListPreserves (hArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    ha8 ▸ memHasOblListPreserves (hArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    ha9 ▸ memHasDepListPreserves (hArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    ha10 ▸ memHasReceiptListPreserves (hArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    ha11 ▸ memHasPendingListPreserves (hArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetAvail {m m1 m2 : WMem} {oPtr : Nat} {s : GovRuntimeState} {av : Availability}
    (hS : memHasGovState m oPtr s)
    (hSt1 : storeU64LE m (oPtr + offAvailTag) (availTag av) = some m1)
    (hSt2 : storeU64LE m1 (oPtr + offAvailAid) (availAid av) = some m2)
    (hTagLt : availTag av < u64Mod) (hAidLt : availAid av < u64Mod) :
    memHasGovState m2 oPtr { s with worldFront := { s.worldFront with availability := av } } :=
  memHasGovStateSetTwoHeader hS hSt1 hSt2 rfl (natBleTrueIff _ _ |>.mp rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun hPres =>
      let hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
      let hT1 : loadU64LE m1 (oPtr + offAvailTag) = some (availTag av) := by rw [loadU64LEStoreU64LESelf hSt1, i64MaskId hTagLt]
      let hT2 : loadU64LE m2 (oPtr + offAvailTag) = some (availTag av) :=
        loadU64LEPreserves (memPreservesOutsideOfStore hSt2).1 (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) offAvailAid |>.mp rfl) oPtr) hT1
      let hA2 : loadU64LE m2 (oPtr + offAvailAid) = some (availAid av) := by rw [loadU64LEStoreU64LESelf hSt2, i64MaskId hAidLt]
      ⟨hPres offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.1,
       hPres offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.1,
       hPres offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.1,
       hT2, hA2,
       hPres offSuspended _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.1,
       hPres offValidUntil _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.1,
       hPres offBrakeTag _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.1,
       hPres offBrakeUntil _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.1,
       hPres offSunsetDuration _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.1,
       hPres offReinvokeBudget _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.2.1,
       hPres offQuorum _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.2.2.1⟩)

private theorem memHasGovStateSetSuspended {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {b : Bool}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offSuspended) (boolToU64 b) = some m') :
    memHasGovState m' oPtr { s with execNorm := { s.execNorm with suspendedByBrake := b } } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : memHasBool m' (oPtr + offSuspended) b := by
    unfold memHasBool; rw [loadU64LEStoreU64LESelf hStore, i64MaskId (Nat.lt_of_le_of_lt (boolToU64Le1 b) (ltU64 1 rfl))]
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  exact memHasGovStateSetHeaderField hS hStore
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hK.1 offClock _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.1,
     hK.1 offSeq _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.1,
     hK.1 offStageEpoch _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.1,
     hK.1 offAvailTag _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.1,
     hK.1 offAvailAid _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.1,
     hNew,
     hK.1 offValidUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.1,
     hK.1 offBrakeTag _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.1,
     hK.1 offBrakeUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.1,
     hK.1 offSunsetDuration _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.1,
     hK.1 offReinvokeBudget _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.2.1,
     hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (natBleTrueIff _ _ |>.mp rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memHasGovStateSetBrakeTag {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {st : BrakeStatus}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offBrakeTag) (brakeTag st) = some m')
    (hTagLt : brakeTag st < u64Mod)
    (hUntil : loadU64LE m (oPtr + offBrakeUntil) = some (brakeUntil st)) :
    memHasGovState m' oPtr { s with brake := { s.brake with status := st } } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : loadU64LE m' (oPtr + offBrakeTag) = some (brakeTag st) := by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hTagLt]
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  exact memHasGovStateSetHeaderField hS hStore
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hK.1 offClock _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.1,
     hK.1 offSeq _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.1,
     hK.1 offStageEpoch _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.1,
     hK.1 offAvailTag _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.1,
     hK.1 offAvailAid _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.1,
     hK.1 offSuspended _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.1,
     hK.1 offValidUntil _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.1,
     hNew,
     hK.1 offBrakeUntil _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hUntil,
     hK.1 offSunsetDuration _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.1,
     hK.1 offReinvokeBudget _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.2.1,
     hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (natBleTrueIff _ _ |>.mp rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memHasGovStateSetBrake {m m1 m2 : WMem} {oPtr : Nat} {s : GovRuntimeState} {st : BrakeStatus}
    (hS : memHasGovState m oPtr s)
    (hSt1 : storeU64LE m (oPtr + offBrakeTag) (brakeTag st) = some m1)
    (hSt2 : storeU64LE m1 (oPtr + offBrakeUntil) (brakeUntil st) = some m2)
    (hTagLt : brakeTag st < u64Mod) (hUntilLt : brakeUntil st < u64Mod) :
    memHasGovState m2 oPtr { s with brake := { s.brake with status := st } } :=
  memHasGovStateSetTwoHeader hS hSt1 hSt2 rfl (natBleTrueIff _ _ |>.mp rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun hPres =>
      let hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
      let hT1 : loadU64LE m1 (oPtr + offBrakeTag) = some (brakeTag st) := by rw [loadU64LEStoreU64LESelf hSt1, i64MaskId hTagLt]
      let hT2 : loadU64LE m2 (oPtr + offBrakeTag) = some (brakeTag st) :=
        loadU64LEPreserves (memPreservesOutsideOfStore hSt2).1 (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) offBrakeUntil |>.mp rfl) oPtr) hT1
      let hU2 : loadU64LE m2 (oPtr + offBrakeUntil) = some (brakeUntil st) := by rw [loadU64LEStoreU64LESelf hSt2, i64MaskId hUntilLt]
      ⟨hPres offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.1,
       hPres offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.1,
       hPres offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.1,
       hPres offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.1,
       hPres offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.1,
       hPres offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.1,
       hPres offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.1,
       hT2, hU2,
       hPres offSunsetDuration _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.1,
       hPres offReinvokeBudget _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.2.1,
       hPres offQuorum _ (Or.inr (natBleTrueIff _ _ |>.mp rfl)) (natBleTrueIff _ _ |>.mp rfl) hL.2.2.2.2.2.2.2.2.2.2.2.1⟩)

private theorem memHasGovStateSetReinvokeBudget {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState} {b : Nat}
    (hS : memHasGovState m oPtr s)
    (hStore : storeU64LE m (oPtr + offReinvokeBudget) b = some m')
    (hLt : b < u64Mod) :
    memHasGovState m' oPtr { s with brake := { s.brake with reinvokeBudget := b } } := by
  have hK := storeScalarPreservesGovState hS hStore
  have hNew : loadU64LE m' (oPtr + offReinvokeBudget) = some b := by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hLt]
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  exact memHasGovStateSetHeaderField hS hStore
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hK.1 offClock _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.1,
     hK.1 offSeq _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.1,
     hK.1 offStageEpoch _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.1,
     hK.1 offAvailTag _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.1,
     hK.1 offAvailAid _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.1,
     hK.1 offSuspended _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.1,
     hK.1 offValidUntil _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.1,
     hK.1 offBrakeTag _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.1,
     hK.1 offBrakeUntil _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.1,
     hK.1 offSunsetDuration _ ⟨Or.inl (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.1,
     hNew,
     hK.1 offQuorum _ ⟨Or.inr (natBleTrueIff _ _ |>.mp rfl), natBleTrueIff _ _ |>.mp rfl⟩ hL.2.2.2.2.2.2.2.2.2.2.2.1⟩
    (natBleTrueIff _ _ |>.mp rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Group A: 5 Reject Actions (`1, 3, 8, 13, 18`) -/

private theorem execAct1Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (depId : Nat) (ups : List Nat) (auth : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.registerDepReject depId ups auth))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel) :
    match govStepExec s (.registerDepReject depId ups auth) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 1,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct1 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 1,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct1 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hUpsEnd : aPtr + offActDeps + ups.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hA.2.2.1) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hDep64 := loadU64LELt hA.2.2.2.1
  have hUpsLen64 := loadU64LELt hA.2.2.2.2.2.1
  have hUpsLen32 : ups.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hA.2.2.1 (natBleTrueIff _ _ |>.mp rfl))
  have hH := execGovHelpersReady
  have hBodyEq : wasmAct1 =
      wasmCheckActionArgBool offActArg1 ++ (wasmCheckActionDepsLen ++
      ([.localGet 0] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
      ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
      ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++
      ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.call fnIdxRegisterEligible] ++
      ([.ifElse .empty [.i64Const 2, .ret] []] ++ wasmRejectCopy)))))))))))))) := rfl
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 1, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hReg := execRegisterEligibleOk verifiedGovExecWasmModule f sPtr depId (aPtr + offActDeps) s ups auth mem
      govHelpersReady hS hDep64 hUpsEnd hA.2.2.2.2.2.2
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hA.2.2.1 _) _)
        (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct1 =
        match registerEligible s depId ups auth with
        | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmRejectCopy := by
      rw [hBodyEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg1 auth ls0 mem rfl hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr ups ls0 mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr depId _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUpsEnd))]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr ups.length _ _ _ hAP32 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) ups.length _ _ _ hUpsLen32]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr (boolToU64 auth) _ _ _ hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l_2i_l hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ ls0 mem mem _ hReg]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (registerEligible s depId ups auth) 2 [] ls0 mem (ltU64 2 rfl)]
      cases registerEligible s depId ups auth <;> rfl
    dsimp only [govStepExec]
    cases hC : registerEligible s depId ups auth with
    | true =>
      dsimp only [Bool.not, cond]
      exact ⟨ls0, by rw [hPre, hC]⟩
    | false =>
      dsimp only [Bool.not, cond]
      obtain ⟨memOut, hRej, hPg, hSO, hPreR, hPostR⟩ :=
        execRejectCopyOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
      exact ⟨memOut, ls0, by rw [hPre, hC]; exact hRej, hPg, hSO, hPreR, hPostR⟩

private theorem execAct3Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel) :
    match govStepExec s .fenceReject with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 3,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct3 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 3,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct3 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 3, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hFence := execV5FenceEnabledOk verifiedGovExecWasmModule f sPtr s mem govHelpersReady hS
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct3 =
        match v5FenceEnabled s with
        | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmRejectCopy := by
      have hEq : wasmAct3 = [.localGet 0] ++ ([.call fnIdxV5FenceEnabled] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++ wasmRejectCopy)) := rfl
      rw [hEq]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i hH.2.2.2.2.2.2.1 rfl rfl rfl f _ _ ls0 mem mem _ hFence]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (v5FenceEnabled s) 2 [] ls0 mem (ltU64 2 rfl)]
      cases v5FenceEnabled s <;> rfl
    dsimp only [govStepExec]
    cases hC : v5FenceEnabled s with
    | true => dsimp only [Bool.not, cond]; exact ⟨ls0, by rw [hPre, hC]⟩
    | false =>
      dsimp only [Bool.not, cond]
      obtain ⟨memOut, hRej, hPg, hSO, hPreR, hPostR⟩ :=
        execRejectCopyOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
      exact ⟨memOut, ls0, by rw [hPre, hC]; exact hRej, hPg, hSO, hPreR, hPostR⟩

private theorem execAct8Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (aid : Nat) (deps : List Nat) (tok : ReceiptToken) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.confirmReject aid deps tok))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel) :
    match govStepExec s (.confirmReject aid deps tok) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 8,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct8 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 8,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct8 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hDepsEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hA.2.2.1) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hTokEnd : aPtr + offActTok + receiptEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offActTok + receiptEntrySize) govActionSize |>.mp rfl) aPtr) hA.1
  have hAid64 := loadU64LELt hA.2.2.2.1
  have hDepsLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hA.2.2.1 (natBleTrueIff _ _ |>.mp rfl))
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 8, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 8, .i32 0, .i32 0, .i32 (aPtr + offActTok), .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    obtain ⟨lsT, hTokOk, hSet6, _, _⟩ := execCheckActionTokOk verifiedGovExecWasmModule (f + 1) aPtr tok ls0 mem rfl hA.1 hA.2.2.2.2.2.2 rfl
    have hLsTEq : lsT = ls1 := Option.some.inj (hSet6.symm.trans rfl)
    subst hLsTEq
    have hConf := execConfirmEligibleOk verifiedGovExecWasmModule f sPtr aid (aPtr + offActDeps) (aPtr + offActTok) s deps tok mem
      govHelpersReady hS hAid64 hA.2.2.1 hDepsEnd hA.2.2.2.2.2.1 hTokEnd hA.2.2.2.2.2.2
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct8 =
        match confirmEligible s aid deps tok with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem } wasmRejectCopy := by
      have hEq : wasmAct8 =
          wasmCheckActionDepsLen ++ (wasmCheckActionTok ++
          ([.localGet 0] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
          ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++
          ([.localGet 6] ++ ([.call fnIdxConfirmEligible] ++
          ([.ifElse .empty [.i64Const 2, .ret] []] ++ wasmRejectCopy))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr deps ls0 mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, hTokOk]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd))]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDepsLen32]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l_2i_i hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl rfl f _ _ _ _ _ _ ls1 mem mem _ hConf]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (confirmEligible s aid deps tok) 2 [] ls1 mem (ltU64 2 rfl)]
      cases confirmEligible s aid deps tok <;> rfl
    dsimp only [govStepExec]
    cases hC : confirmEligible s aid deps tok with
    | true => dsimp only [Bool.not, cond]; exact ⟨ls1, by rw [hPre, hC]⟩
    | false =>
      dsimp only [Bool.not, cond]
      obtain ⟨memOut, hRej, hPg, hSO, hPreR, hPostR⟩ :=
        execRejectCopyOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
      exact ⟨memOut, ls1, by rw [hPre, hC]; exact hRej, hPg, hSO, hPreR, hPostR⟩

private theorem execAct13Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel) :
    match govStepExec s .invokeBrakeReject with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 13,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct13 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 13,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct13 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hRbL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRb64 := loadU64LELt hRbL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 13, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct13 =
      match !(natEq s.brake.reinvokeBudget 0) with
      | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmRejectCopy := by
    have hEq : wasmAct13 = [.localGet 0] ++ ([.i64Load offReinvokeBudget] ++ ([.i64Const 0] ++ ([.i64Ne] ++
        ([.ifElse .empty [.i64Const 2, .ret] []] ++ wasmRejectCopy)))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offReinvokeBudget sPtr s.brake.reinvokeBudget _ _ _ hSP32 hRbL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 0 _ (ltU64 0 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Ne verifiedGovExecWasmModule fuel s.brake.reinvokeBudget 0 [] ls0 mem hRb64 (ltU64 0 rfl)]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (!(natEq s.brake.reinvokeBudget 0)) 2 [] ls0 mem (ltU64 2 rfl)]
    cases !(natEq s.brake.reinvokeBudget 0) <;> rfl
  dsimp only [govStepExec]
  rw [natBeqEqNatEq]
  cases hC : natEq s.brake.reinvokeBudget 0 with
  | false =>
    dsimp only [cond, Bool.not] at hPre ⊢
    exact ⟨ls0, by rw [hPre, hC]⟩
  | true =>
    dsimp only [cond, Bool.not] at hPre ⊢
    obtain ⟨memOut, hRej, hPg, hSO, hPreR, hPostR⟩ :=
      execRejectCopyOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
        (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
    exact ⟨memOut, ls0, by rw [hPre, hC]; exact hRej, hPg, hSO, hPreR, hPostR⟩

private theorem execAct18Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel) :
    match govStepExec s .migrateReject with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 18,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct18 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 18,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct18 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL64 := loadU64LELt hPL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 18, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct18 =
      match natEq s.pending.length 0 with
      | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmRejectCopy := by
    have hEq : wasmAct18 = [.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i64Eqz] ++
        ([.ifElse .empty [.i64Const 2, .ret] []] ++ wasmRejectCopy))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offPendingLen sPtr s.pending.length _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule fuel s.pending.length [] ls0 mem hPL64]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (natEq s.pending.length 0) 2 [] ls0 mem (ltU64 2 rfl)]
    cases natEq s.pending.length 0 <;> rfl
  have hNoP : natEq s.pending.length 0 = noUnresolvedPending s.pending := by cases s.pending <;> rfl
  dsimp only [govStepExec]
  rw [← hNoP]
  cases hC : natEq s.pending.length 0 with
  | true => dsimp only [Bool.not, cond]; exact ⟨ls0, by rw [hPre, hC]⟩
  | false =>
    dsimp only [Bool.not, cond]
    obtain ⟨memOut, hRej, hPg, hSO, hPreR, hPostR⟩ :=
      execRejectCopyOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
        (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
    exact ⟨memOut, ls0, by rw [hPre, hC]; exact hRej, hPg, hSO, hPreR, hPostR⟩

/-! ### Group B: 6 Scalar Actions (`12, 14, 15, 16, 17, 20`) -/

private theorem execAct20Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s .clockTick) :
    match govStepExec s .clockTick with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 20,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct20 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none => True := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hCkL := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCk64 := loadU64LELt hCkL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 20, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
    execCopyStateOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
      (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
  have hCkL' : loadU64LE mCp (sPtr + offClock) = some s.clock :=
    loadU64LEPreserves
      (match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1)
      (Nat.le_add_right sPtr offClock) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hCkL
  have hStEnd : oPtr + offClock + 8 ≤ memByteSize mCp :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offClock + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage (hPgCp.symm ▸ hPages))
  obtain ⟨mOut, hSt, hPgSt, hStore⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offClock oPtr (s.clock + 1) [] ls0 mCp hOP32 hStEnd
  rw [i64MaskId hNoOv] at hStore
  have hOutP := memPreservesOutsideOfStore hStore
  have hEq : wasmAct20 =
      [.localGet 0] ++ ([.i64Load offClock] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Eqz] ++
      ([.ifElse .empty [.i64Const 0, .ret] []] ++
      (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 0] ++ ([.i64Load offClock] ++
      ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offClock] ++ ([.i64Const 1] ++ [.ret]))))))))))))) := rfl
  dsimp only [govStepExec]
  refine ⟨mOut, ls0, ?_, hPgSt.trans hPgCp, memHasGovStateSetClock hSCp hStore hNoOv,
    memPreservesRangeTrans hPreCp (memPreservesRangeSub hOutP.1 (Nat.le_refl 0) (Nat.le_add_right oPtr offClock)),
    memPreservesRangeTrans hPostCp (memPreservesRangeSub hOutP.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offClock + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
  rw [hEq]
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel s.clock 1]; dsimp only
  rw [execInstrsAppend, show execInstrs verifiedGovExecWasmModule fuel
      { stack := [.i64 (i64Mask (i64Mask s.clock + i64Mask 1))], locals := ls0, mem := mem } [.i64Eqz] =
      .normal { stack := [.i32 (cond (natEq (s.clock + 1) u64Mod) 1 0)], locals := ls0, mem := mem } from by
        rw [execInstrsSingleton]
        have hStep : WStepResult.normal { stack := [.i32 (cond (natEq (i64Mask (i64Mask (i64Mask s.clock + i64Mask 1))) 0) 1 0)], locals := ls0, mem := mem } =
            WStepResult.normal { stack := [.i32 (cond (natEq (s.clock + 1) u64Mod) 1 0)], locals := ls0, mem := mem } := by
          rw [i64MaskId (by unfold i64Mask; exact Nat.mod_lt _ u64ModPos), u64SuccZeroIff s.clock hCk64]
        cases fuel <;> exact hStep]; dsimp only
  rw [natEqFalseIff.mpr (Nat.ne_of_lt hNoOv)]
  rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
  rw [execInstrsAppend, hCp]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL']; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel s.clock 1]; dsimp only
  rw [i64MaskId hCk64, i64MaskId (ltU64 1 rfl), i64MaskId hNoOv]
  rw [execInstrsAppend, hSt]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
  cases fuel <;> rfl

private theorem execAct17Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s .migrate) :
    match govStepExec s .migrate with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 17,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct17 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 17,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct17 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hSeqL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEpL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEp64 := loadU64LELt hEpL
  have hPL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPL64 := loadU64LELt hPL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 17, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  have hNoP : natEq s.pending.length 0 = noUnresolvedPending s.pending := by cases s.pending <;> rfl
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct17 =
      match !(natEq s.pending.length 0) with
      | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem }
          (wasmCopyState ++ [.localGet 2, .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add, .i64Store offStageEpoch] ++
           wasmBumpSeq ++ [.i64Const 1, .ret]) := by
    have hEq : wasmAct17 =
        [.localGet 0] ++ ([.i64Load offStageEpoch] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Eqz] ++
        ([.ifElse .empty [.i64Const 0, .ret] []] ++ (wasmSeqOverflowCheck ++
        ([.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i64Const 0] ++ ([.i64Ne] ++
        ([.ifElse .empty [.i64Const 2, .ret] []] ++
        (wasmCopyState ++ [.localGet 2, .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add, .i64Store offStageEpoch] ++
         wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offStageEpoch sPtr s.stageEpoch _ _ _ hSP32 hEpL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel s.stageEpoch 1]; dsimp only
    rw [execInstrsAppend, show execInstrs verifiedGovExecWasmModule fuel
        { stack := [.i64 (i64Mask (i64Mask s.stageEpoch + i64Mask 1))], locals := ls0, mem := mem } [.i64Eqz] =
        .normal { stack := [.i32 (cond (natEq (s.stageEpoch + 1) u64Mod) 1 0)], locals := ls0, mem := mem } from by
          rw [execInstrsSingleton]
          have hStep : WStepResult.normal { stack := [.i32 (cond (natEq (i64Mask (i64Mask (i64Mask s.stageEpoch + i64Mask 1))) 0) 1 0)], locals := ls0, mem := mem } =
              WStepResult.normal { stack := [.i32 (cond (natEq (s.stageEpoch + 1) u64Mod) 1 0)], locals := ls0, mem := mem } := by
            rw [i64MaskId (by unfold i64Mask; exact Nat.mod_lt _ u64ModPos), u64SuccZeroIff s.stageEpoch hEp64]
          cases fuel <;> exact hStep]; dsimp only
    rw [natEqFalseIff.mpr (Nat.ne_of_lt hNoOv.1)]
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
    rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule fuel sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv.2]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offPendingLen sPtr s.pending.length _ _ _ hSP32 hPL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 0 _ (ltU64 0 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Ne verifiedGovExecWasmModule fuel s.pending.length 0 [] ls0 mem hPL64 (ltU64 0 rfl)]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (!(natEq s.pending.length 0)) 2 [] ls0 mem (ltU64 2 rfl)]
    cases !(natEq s.pending.length 0) <;> rfl
  dsimp only [govStepExec]
  rw [← hNoP]
  cases hC : natEq s.pending.length 0 with
  | false => dsimp only [cond, Bool.not] at hPre ⊢; exact ⟨ls0, by rw [hPre, hC]⟩
  | true =>
    dsimp only [cond, Bool.not] at hPre ⊢
    obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
      execCopyStateOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
        (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
    have hSrcPres : memPreservesRange mem mCp sPtr (sPtr + govStateSize) :=
      match hDisjSO with
      | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
      | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1
    have hEpL' : loadU64LE mCp (sPtr + offStageEpoch) = some s.stageEpoch :=
      loadU64LEPreserves hSrcPres (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hEpL
    have hStEpEnd : oPtr + offStageEpoch + 8 ≤ memByteSize mCp :=
      Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offStageEpoch + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage (hPgCp.symm ▸ hPages))
    obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offStageEpoch oPtr (s.stageEpoch + 1) [] ls0 mCp hOP32 hStEpEnd
    rw [i64MaskId hNoOv.1] at hStore1
    have hOut1 := memPreservesOutsideOfStore hStore1
    have hS1 := memHasGovStateSetStageEpoch hSCp hStore1 hNoOv.1
    have hSeqL1 : loadU64LE m1 (sPtr + offSeq) = some s.seq :=
      loadU64LEPreserves
        (memPreservesRangeTrans hSrcPres (match hDisjSO with
          | Or.inl hL => memPreservesRangeSub hOut1.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right oPtr offStageEpoch))
          | Or.inr hR => memPreservesRangeSub hOut1.2 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offStageEpoch + 8) govStateSize |>.mp rfl) oPtr) hR) hS.1))
        (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
    obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
      execBumpSeqRet1Ok verifiedGovExecWasmModule fuel sPtr oPtr s.seq ls0 m1 (hPg1.trans hPgCp |>.symm ▸ hPages) rfl rfl hSP32 hOP32 hOEnd hSeqL1 hNoOv.2
    have hOut2 := memPreservesOutsideOfStore hStoreSeq
    refine ⟨mOut, ls0, ?_, hPgOut.trans (hPg1.trans hPgCp), memHasGovStateSetSeq hS1 hStoreSeq hNoOv.2,
      memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hOut1.1 (Nat.le_refl 0) (Nat.le_add_right oPtr offStageEpoch)) (memPreservesRangeSub hOut2.1 (Nat.le_refl 0) (Nat.le_add_right oPtr offSeq))),
      memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hOut1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offStageEpoch + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)) (memPreservesRangeSub hOut2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))⟩
    rw [hPre, hC]
    rw [show (wasmCopyState ++ [.localGet 2, .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add, .i64Store offStageEpoch] ++
        wasmBumpSeq ++ [.i64Const 1, .ret]) =
      wasmCopyState ++ ([.localGet 2] ++ ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ ([.i64Const 1] ++
      ([.i64Add] ++ ([.i64Store offStageEpoch] ++ (wasmBumpSeq ++ [.i64Const 1, .ret]))))))) from rfl]
    rw [execInstrsAppend, hCp]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offStageEpoch sPtr s.stageEpoch _ _ _ hSP32 hEpL']; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel s.stageEpoch 1]; dsimp only
    rw [i64MaskId hEp64, i64MaskId (ltU64 1 rfl), i64MaskId hNoOv.1]
    rw [execInstrsAppend, hSt1]; dsimp only
    exact hBump

private theorem execAct12Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s .invokeBrake) :
    match govStepExec s .invokeBrake with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 12,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct12 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 12,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct12 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hCkL := hL.1; have hSeqL := hL.2.1; have hSunL := hL.2.2.2.2.2.2.2.2.2.1; have hRbL := hL.2.2.2.2.2.2.2.2.2.2.1
  have hCk64 := loadU64LELt hCkL; have hSun64 := loadU64LELt hSunL; have hRb64 := loadU64LELt hRbL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 12, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 12, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 (s.clock + s.brake.sunsetDuration)]
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct12 =
      match natEq s.brake.reinvokeBudget 0 with
      | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls1, mem := mem }
          (wasmCopyState ++ [.localGet 2, .i64Const 1, .i64Store offSuspended,
            .localGet 2, .i64Const 1, .i64Store offBrakeTag,
            .localGet 2, .localGet 10, .i64Store offBrakeUntil,
            .localGet 2, .localGet 0, .i64Load offReinvokeBudget, .i64Const 1, .i64Sub, .i64Store offReinvokeBudget] ++
           wasmBumpSeq ++ [.i64Const 1, .ret]) := by
    have hEq : wasmAct12 =
        [.localGet 0] ++ ([.i64Load offClock] ++ ([.localGet 0] ++ ([.i64Load offSunsetDuration] ++
        ([.i64Add] ++ ([.localTee 10] ++ ([.localGet 0] ++ ([.i64Load offClock] ++ ([.i64LtU] ++
        ([.ifElse .empty [.i64Const 0, .ret] []] ++ (wasmSeqOverflowCheck ++
        ([.localGet 0] ++ ([.i64Load offReinvokeBudget] ++ ([.i64Eqz] ++
        ([.ifElse .empty [.i64Const 2, .ret] []] ++
        (wasmCopyState ++ [.localGet 2, .i64Const 1, .i64Store offSuspended,
          .localGet 2, .i64Const 1, .i64Store offBrakeTag,
          .localGet 2, .localGet 10, .i64Store offBrakeUntil,
          .localGet 2, .localGet 0, .i64Load offReinvokeBudget, .i64Const 1, .i64Sub, .i64Store offReinvokeBudget] ++
         wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offSunsetDuration sPtr s.brake.sunsetDuration _ _ _ hSP32 hSunL]; dsimp only
    rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel s.clock s.brake.sunsetDuration]; dsimp only
    rw [i64MaskId hCk64, i64MaskId hSun64, i64MaskId hNoOv.1]
    rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule fuel 10 (.i64 (s.clock + s.brake.sunsetDuration)) [] ls0 ls1 mem rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL]; dsimp only
    rw [execInstrsAppend, execI64LtU verifiedGovExecWasmModule fuel (s.clock + s.brake.sunsetDuration) s.clock [] ls1 mem hNoOv.1 hCk64]; dsimp only
    rw [bltFalseOfLe (Nat.le_add_right s.clock s.brake.sunsetDuration)]
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel false 0 [] ls1 mem u64ModPos]; dsimp only [cond]
    rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule fuel sPtr s.seq ls1 mem rfl hSP32 hSeqL hNoOv.2]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offReinvokeBudget sPtr s.brake.reinvokeBudget _ _ _ hSP32 hRbL]; dsimp only
    rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule fuel s.brake.reinvokeBudget [] ls1 mem hRb64]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (natEq s.brake.reinvokeBudget 0) 2 [] ls1 mem (ltU64 2 rfl)]
    cases natEq s.brake.reinvokeBudget 0 <;> rfl
  have hRbPos : Nat.blt 0 s.brake.reinvokeBudget = !(natEq s.brake.reinvokeBudget 0) := by
    cases s.brake.reinvokeBudget <;> rfl
  dsimp only [govStepExec]
  rw [hRbPos]
  cases hC : natEq s.brake.reinvokeBudget 0 with
  | true => dsimp only [Bool.not, cond]; exact ⟨ls1, by rw [hPre, hC]⟩
  | false =>
    dsimp only [Bool.not, cond]
    have hPos : 1 ≤ s.brake.reinvokeBudget := by
      cases hR : s.brake.reinvokeBudget with
      | zero => rw [hR] at hC; cases hC
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
      execCopyStateOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
        (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
    have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
    obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offSuspended oPtr 1 [] ls1 mCp hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSuspended + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
    rw [i64MaskId (ltU64 1 rfl)] at hStore1
    have hS1 := memHasGovStateSetSuspended hSCp hStore1 (b := true)
    have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
    obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offBrakeTag oPtr 1 [] ls1 m1 hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
    rw [i64MaskId (ltU64 1 rfl)] at hStore2
    have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
    obtain ⟨m3, hSt3, hPg3, hStore3⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offBrakeUntil oPtr (s.clock + s.brake.sunsetDuration) [] ls1 m2 hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeUntil + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg2'))
    rw [i64MaskId hNoOv.1] at hStore3
    have hS3 := memHasGovStateSetBrake hS1 hStore2 hStore3 (st := .active (s.clock + s.brake.sunsetDuration)) (ltU64 1 rfl) hNoOv.1
    have hPg3' : 1 ≤ m3.pages := hPg3.symm ▸ hPg2'
    have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2; have hO3 := memPreservesOutsideOfStore hStore3
    have hKeepSrc : ∀ (ma mb : WMem) (off : Nat), off + 8 ≤ govStateSize → memPreservesRange ma mb 0 (oPtr + off) → memPreservesRange ma mb (oPtr + off + 8) govMemPageBytes → memPreservesRange ma mb sPtr (sPtr + govStateSize) :=
      fun _ _ off hOff hA hB => match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hA (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right oPtr off))
        | Or.inr hR => memPreservesRangeSub hB (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOff oPtr) hR) hS.1
    have hSrcCp : memPreservesRange mem mCp sPtr (sPtr + govStateSize) :=
      match hDisjSO with
      | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
      | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1
    have hSrc3 : memPreservesRange mem m3 sPtr (sPtr + govStateSize) :=
      memPreservesRangeTrans hSrcCp
        (memPreservesRangeTrans (hKeepSrc mCp m1 offSuspended (natBleTrueIff _ _ |>.mp rfl) hO1.1 hO1.2)
          (memPreservesRangeTrans (hKeepSrc m1 m2 offBrakeTag (natBleTrueIff _ _ |>.mp rfl) hO2.1 hO2.2)
            (hKeepSrc m2 m3 offBrakeUntil (natBleTrueIff _ _ |>.mp rfl) hO3.1 hO3.2)))
    have hRbL3 : loadU64LE m3 (sPtr + offReinvokeBudget) = some s.brake.reinvokeBudget :=
      loadU64LEPreserves hSrc3 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hRbL
    have hSub64 : s.brake.reinvokeBudget - 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hRb64
    obtain ⟨m4, hSt4, hPg4, hStore4⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offReinvokeBudget oPtr (s.brake.reinvokeBudget - 1) [] ls1 m3 hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offReinvokeBudget + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg3'))
    rw [i64MaskId hSub64] at hStore4
    have hS4 := memHasGovStateSetReinvokeBudget hS3 hStore4 hSub64
    have hO4 := memPreservesOutsideOfStore hStore4
    have hSrc4 : memPreservesRange mem m4 sPtr (sPtr + govStateSize) :=
      memPreservesRangeTrans hSrc3 (hKeepSrc m3 m4 offReinvokeBudget (natBleTrueIff _ _ |>.mp rfl) hO4.1 hO4.2)
    have hSeqL4 : loadU64LE m4 (sPtr + offSeq) = some s.seq :=
      loadU64LEPreserves hSrc4 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
    obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
      execBumpSeqRet1Ok verifiedGovExecWasmModule fuel sPtr oPtr s.seq ls1 m4 (hPg4.symm ▸ hPg3') rfl rfl hSP32 hOP32 hOEnd hSeqL4 hNoOv.2
    have hO5 := memPreservesOutsideOfStore hStoreSeq
    refine ⟨mOut, ls1, ?_, hPgOut.trans (hPg4.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgCp)))),
      memHasGovStateSetSeq hS4 hStoreSeq hNoOv.2,
      memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
        (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
          (memPreservesRangeTrans (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
            (memPreservesRangeTrans (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
              (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))))),
      memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSuspended + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
        (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
          (memPreservesRangeTrans (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeUntil + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
            (memPreservesRangeTrans (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offReinvokeBudget + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
              (memPreservesRangeSub hO5.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))))⟩
    rw [hPre, hC]
    rw [show (wasmCopyState ++ [.localGet 2, .i64Const 1, .i64Store offSuspended,
          .localGet 2, .i64Const 1, .i64Store offBrakeTag,
          .localGet 2, .localGet 10, .i64Store offBrakeUntil,
          .localGet 2, .localGet 0, .i64Load offReinvokeBudget, .i64Const 1, .i64Sub, .i64Store offReinvokeBudget] ++
         wasmBumpSeq ++ [.i64Const 1, .ret]) =
      wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offSuspended] ++
      ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offBrakeTag] ++
      ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Store offBrakeUntil] ++
      ([.localGet 2] ++ ([.localGet 0] ++ ([.i64Load offReinvokeBudget] ++
      ([.i64Const 1] ++ ([.i64Sub] ++ ([.i64Store offReinvokeBudget] ++
      (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))))))) from rfl]
    rw [execInstrsAppend, hCp]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, hSt1]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, hSt2]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 10 _ rfl]; dsimp only
    rw [execInstrsAppend, hSt3]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offReinvokeBudget sPtr s.brake.reinvokeBudget _ _ _ hSP32 hRbL3]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Sub verifiedGovExecWasmModule fuel s.brake.reinvokeBudget 1 [.i32 oPtr] ls1 m3 hRb64 (ltU64 1 rfl) hPos]; dsimp only
    rw [execInstrsAppend, hSt4]; dsimp only
    exact hBump

private theorem execReleaseBrakeTailOk (fuel sPtr oPtr : Nat) (s : GovRuntimeState)
    (ls : List WVal) (mem : WMem)
    (hPages : 1 ≤ mem.pages) (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hSeqFit : s.seq + 1 < u64Mod)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr)) :
    ∃ memOut,
      execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls, mem := mem }
        (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
          .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]) =
        .ret { stack := [.i64 1], locals := ls, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memHasGovState memOut oPtr { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } ∧
      memPreservesRange mem memOut 0 oPtr ∧
      memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hSeqL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH := execGovHelpersReady
  obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
    execCopyStateOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
      (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls h0 h2
  have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
  obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offBrakeTag oPtr 2 [] ls mCp hOP32
    (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
  rw [i64MaskId (ltU64 2 rfl)] at hStore1
  have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
  obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offBrakeUntil oPtr 0 [] ls m1 hOP32
    (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeUntil + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
  rw [i64MaskId (ltU64 0 rfl)] at hStore2
  have hS2 := memHasGovStateSetBrake hSCp hStore1 hStore2 (st := .released) (ltU64 2 rfl) (ltU64 0 rfl)
  have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
  have hSrc2 : memPreservesRange mem m2 sPtr (sPtr + govStateSize) :=
    match hDisjSO with
    | Or.inl hL =>
      memPreservesRangeTrans (memPreservesRangeSub hPreCp (Nat.zero_le _) hL)
        (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right _ _)))
          (memPreservesRangeSub hO2.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right _ _))))
    | Or.inr hR =>
      memPreservesRangeTrans (memPreservesRangeSub hPostCp hR hS.1)
        (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) govStateSize |>.mp rfl) oPtr) hR) hS.1)
          (memPreservesRangeSub hO2.2 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeUntil + 8) govStateSize |>.mp rfl) oPtr) hR) hS.1))
  have hSeqL2 : loadU64LE m2 (sPtr + offSeq) = some s.seq :=
    loadU64LEPreserves hSrc2 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
  obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
    execBumpSeqRet1Ok verifiedGovExecWasmModule fuel sPtr oPtr s.seq ls m2 (hPg2.symm ▸ hPg1') h0 h2 hSP32 hOP32 hOEnd hSeqL2 hSeqFit
  have hO3 := memPreservesOutsideOfStore hStoreSeq
  refine ⟨mOut, ?_, hPgOut.trans (hPg2.trans (hPg1.trans hPgCp)), memHasGovStateSetSeq hS2 hStoreSeq hSeqFit,
    memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
      (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
        (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))),
    memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
      (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offBrakeUntil + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
        (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))⟩
  rw [show (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
        .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]) =
      wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 2] ++ ([.i64Store offBrakeTag] ++
      ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offBrakeUntil] ++
      (wasmBumpSeq ++ [.i64Const 1, .ret]))))))) from rfl]
  rw [execInstrsAppend, hCp]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ h2]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 2 _ (ltU64 2 rfl)]; dsimp only
  rw [execInstrsAppend, hSt1]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ h2]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 0 _ (ltU64 0 rfl)]; dsimp only
  rw [execInstrsAppend, hSt2]; dsimp only
  exact hBump

private theorem execAct14Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (vc : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.revokeVote vc))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.revokeVote vc)) :
    match govStepExec s (.revokeVote vc) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 14,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct14 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 14,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct14 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hCkL := hL.1; have hSeqL := hL.2.1; have hBtL := hL.2.2.2.2.2.2.2.1; have hBuL := hL.2.2.2.2.2.2.2.2.1; have hQL := hL.2.2.2.2.2.2.2.2.2.2.2.1
  have hCk64 := loadU64LELt hCkL; have hBt64 := loadU64LELt hBtL; have hBu64 := loadU64LELt hBuL; have hQ64 := loadU64LELt hQL
  have hVc64 := loadU64LELt hA.2.2
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 14, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let guard : Bool := natEq (brakeTag s.brake.status) 1 && Nat.blt s.clock (brakeUntil s.brake.status) && Nat.ble s.brake.quorum vc
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct14 =
      match !guard with
      | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem }
          (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
            .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]) := by
    have hEq : wasmAct14 =
        wasmSeqOverflowCheck ++
        ([.localGet 0] ++ ([.i64Load offBrakeTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++
        ([.localGet 0] ++ ([.i64Load offClock] ++ ([.localGet 0] ++ ([.i64Load offBrakeUntil] ++ ([.i64LtU] ++ ([.i32And] ++
        ([.localGet 0] ++ ([.i64Load offQuorum] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.i64LeU] ++ ([.i32And] ++
        ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
          .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule fuel sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offBrakeTag sPtr (brakeTag s.brake.status) _ _ _ hSP32 hBtL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule fuel (brakeTag s.brake.status) 1 [] ls0 mem hBt64 (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offBrakeUntil sPtr (brakeUntil s.brake.status) _ _ _ hSP32 hBuL]; dsimp only
    rw [execInstrsAppend, execI64LtU verifiedGovExecWasmModule fuel s.clock (brakeUntil s.brake.status) _ ls0 mem hCk64 hBu64]; dsimp only
    rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule fuel _ _ [] ls0 mem]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offQuorum sPtr s.brake.quorum _ _ _ hSP32 hQL]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offActArg0 aPtr vc _ _ _ hAP32 hA.2.2]; dsimp only
    rw [execInstrsAppend, execI64LeU verifiedGovExecWasmModule fuel s.brake.quorum vc _ ls0 mem hQ64 hVc64]; dsimp only
    rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule fuel _ _ [] ls0 mem]; dsimp only
    rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule fuel guard [] ls0 mem]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (!guard) 2 [] ls0 mem (ltU64 2 rfl)]
    cases !guard <;> rfl
  dsimp only [govStepExec]
  cases hSt : s.brake.status with
  | inactive =>
    have hG : guard = false := by dsimp only [guard]; rw [hSt]; rfl
    exact ⟨ls0, by rw [hPre, hG]; rfl⟩
  | released =>
    have hG : guard = false := by dsimp only [guard]; rw [hSt]; rfl
    exact ⟨ls0, by rw [hPre, hG]; rfl⟩
  | active u =>
    have hG : guard = (Nat.blt s.clock u && Nat.ble s.brake.quorum vc) := by
      dsimp only [guard]; rw [hSt]; rfl
    cases hC : (Nat.blt s.clock u && Nat.ble s.brake.quorum vc) with
    | false =>
      dsimp only
      have hIf : (if (Nat.blt s.clock u && Nat.ble s.brake.quorum vc) = true then some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } else none) = none := by rw [hC]; rfl
      rw [hIf]
      exact ⟨ls0, by rw [hPre, hG, hC]; rfl⟩
    | true =>
      dsimp only
      have hIf : (if (Nat.blt s.clock u && Nat.ble s.brake.quorum vc) = true then some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } else none) =
          some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } := by rw [hC]; rfl
      rw [hIf]
      obtain ⟨memOut, hTail, hPg, hSO, hPreR, hPostR⟩ :=
        execReleaseBrakeTailOk fuel sPtr oPtr s ls0 mem hPages hS hOEnd hDisjSO hFuel hNoOv rfl rfl
      exact ⟨memOut, ls0, by rw [hPre, hG, hC]; exact hTail, hPg, hSO, hPreR, hPostR⟩

private theorem execAct15Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s .sunsetRelease) :
    match govStepExec s .sunsetRelease with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 15,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct15 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 15,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct15 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hCkL := hL.1; have hSeqL := hL.2.1; have hBtL := hL.2.2.2.2.2.2.2.1; have hBuL := hL.2.2.2.2.2.2.2.2.1
  have hCk64 := loadU64LELt hCkL; have hBt64 := loadU64LELt hBtL; have hBu64 := loadU64LELt hBuL
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 15, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let guard : Bool := natEq (brakeTag s.brake.status) 1 && Nat.ble (brakeUntil s.brake.status) s.clock
  have hPre : execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem } wasmAct15 =
      match !guard with
      | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
      | false => execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls0, mem := mem }
          (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
            .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]) := by
    have hEq : wasmAct15 =
        wasmSeqOverflowCheck ++
        ([.localGet 0] ++ ([.i64Load offBrakeTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++
        ([.localGet 0] ++ ([.i64Load offBrakeUntil] ++ ([.localGet 0] ++ ([.i64Load offClock] ++ ([.i64LeU] ++ ([.i32And] ++
        ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        (wasmCopyState ++ [.localGet 2, .i64Const 2, .i64Store offBrakeTag,
          .localGet 2, .i64Const 0, .i64Store offBrakeUntil] ++ wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule fuel sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offBrakeTag sPtr (brakeTag s.brake.status) _ _ _ hSP32 hBtL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule fuel (brakeTag s.brake.status) 1 [] ls0 mem hBt64 (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offBrakeUntil sPtr (brakeUntil s.brake.status) _ _ _ hSP32 hBuL]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offClock sPtr s.clock _ _ _ hSP32 hCkL]; dsimp only
    rw [execInstrsAppend, execI64LeU verifiedGovExecWasmModule fuel (brakeUntil s.brake.status) s.clock _ ls0 mem hBu64 hCk64]; dsimp only
    rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule fuel _ _ [] ls0 mem]; dsimp only
    rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule fuel guard [] ls0 mem]; dsimp only
    rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel (!guard) 2 [] ls0 mem (ltU64 2 rfl)]
    cases !guard <;> rfl
  dsimp only [govStepExec]
  cases hSt : s.brake.status with
  | inactive =>
    have hG : guard = false := by dsimp only [guard]; rw [hSt]; rfl
    exact ⟨ls0, by rw [hPre, hG]; rfl⟩
  | released =>
    have hG : guard = false := by dsimp only [guard]; rw [hSt]; rfl
    exact ⟨ls0, by rw [hPre, hG]; rfl⟩
  | active u =>
    have hG : guard = Nat.ble u s.clock := by dsimp only [guard]; rw [hSt]; rfl
    cases hC : Nat.ble u s.clock with
    | false =>
      dsimp only
      have hIf : (if Nat.ble u s.clock = true then some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } else none) = none := by rw [hC]; rfl
      rw [hIf]
      exact ⟨ls0, by rw [hPre, hG, hC]; rfl⟩
    | true =>
      dsimp only
      have hIf : (if Nat.ble u s.clock = true then some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } else none) =
          some { s with brake := { s.brake with status := .released }, seq := s.seq + 1 } := by rw [hC]; rfl
      rw [hIf]
      obtain ⟨memOut, hTail, hPg, hSO, hPreR, hPostR⟩ :=
        execReleaseBrakeTailOk fuel sPtr oPtr s ls0 mem hPages hS hOEnd hDisjSO hFuel hNoOv rfl rfl
      exact ⟨memOut, ls0, by rw [hPre, hG, hC]; exact hTail, hPg, hSO, hPreR, hPostR⟩

private theorem execAct16Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (hs : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.humanReauthorize hs))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.humanReauthorize hs)) :
    match govStepExec s (.humanReauthorize hs) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 16,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct16 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 16,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct16 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hSeqL := hL.2.1; have hBtL := hL.2.2.2.2.2.2.2.1
  have hCL := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBt64 := loadU64LELt hBtL; have hC64 := loadU64LELt hCL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 16, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  have hBrkEq : natEq (brakeTag s.brake.status) 1 = isActiveBrake s.brake.status := by cases s.brake.status <;> rfl
  have hContEq : natEq s.openContestations.length 0 = s.openContestations.isEmpty := by cases s.openContestations <;> rfl
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hCln := execIsCleanStateOk verifiedGovExecWasmModule f sPtr s mem govHelpersReady hS
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel))
    have hEq : wasmAct16 =
        wasmCheckActionArgBool offActArg0 ++ (wasmSeqOverflowCheck ++
        ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.i64Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        ([.localGet 0] ++ ([.i64Load offBrakeTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        ([.localGet 0] ++ ([.call fnIdxIsCleanState] ++ ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        ([.localGet 0] ++ ([.i64Load offContestLen] ++ ([.i64Const 0] ++ ([.i64Ne] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
        (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offSuspended] ++
        ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offReinvokeBudget] ++
        (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))) := rfl
    have hStep1 : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct16 =
        match !hs with
        | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
        | false =>
          match isActiveBrake s.brake.status with
          | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
          | false =>
            match !(isCleanState s) with
            | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
            | false =>
              match !(s.openContestations.isEmpty) with
              | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
              | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem }
                  (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offSuspended] ++
                  ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offReinvokeBudget] ++
                  (wasmBumpSeq ++ [.i64Const 1, .ret])))))))) := by
      rw [hEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg0 hs ls0 mem rfl hAP32 hA.2.2]; dsimp only
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr (boolToU64 hs) _ _ _ hAP32 hA.2.2]; dsimp only
      rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule (f + 1) (boolToU64 hs) [] ls0 mem (Nat.lt_of_le_of_lt (boolToU64Le1 hs) (ltU64 1 rfl))]; dsimp only
      rw [natEqZeroBoolToU64]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!hs) 2 [] ls0 mem (ltU64 2 rfl)]
      cases hs with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offBrakeTag sPtr (brakeTag s.brake.status) _ _ _ hSP32 hBtL]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
        rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (brakeTag s.brake.status) 1 [] ls0 mem hBt64 (ltU64 1 rfl)]; dsimp only
        rw [hBrkEq]
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (isActiveBrake s.brake.status) 2 [] ls0 mem (ltU64 2 rfl)]
        cases isActiveBrake s.brake.status with
        | true => rfl
        | false =>
          dsimp only [cond]
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execCallI32_i hH.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ ls0 mem mem _ hCln]; dsimp only
          rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (isCleanState s) [] ls0 mem]; dsimp only
          rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(isCleanState s)) 2 [] ls0 mem (ltU64 2 rfl)]
          cases isCleanState s with
          | false => rfl
          | true =>
            dsimp only [Bool.not, cond]
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offContestLen sPtr s.openContestations.length _ _ _ hSP32 hCL]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
            rw [execInstrsAppend, execI64Ne verifiedGovExecWasmModule (f + 1) s.openContestations.length 0 [] ls0 mem hC64 (ltU64 0 rfl)]; dsimp only
            rw [hContEq]
            rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(s.openContestations.isEmpty)) 2 [] ls0 mem (ltU64 2 rfl)]
            cases s.openContestations.isEmpty <;> rfl
    dsimp only [govStepExec]
    cases hs with
    | false => exact ⟨ls0, by rw [hStep1]; rfl⟩
    | true =>
      cases hB : isActiveBrake s.brake.status with
      | true => exact ⟨ls0, by rw [hStep1, hB]; rfl⟩
      | false =>
        cases hCl : isCleanState s with
        | false => exact ⟨ls0, by rw [hStep1, hB, hCl]; rfl⟩
        | true =>
          cases hCo : s.openContestations.isEmpty with
          | false => exact ⟨ls0, by rw [hStep1, hB, hCl, hCo]; rfl⟩
          | true =>
            dsimp only [Bool.and, Bool.not, cond]
            obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
              execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
                (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
            have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
            obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offSuspended oPtr 0 [] ls0 mCp hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSuspended + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
            rw [i64MaskId (ltU64 0 rfl)] at hStore1
            have hS1 := memHasGovStateSetSuspended hSCp hStore1 (b := false)
            have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
            obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offReinvokeBudget oPtr 1 [] ls0 m1 hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offReinvokeBudget + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
            rw [i64MaskId (ltU64 1 rfl)] at hStore2
            have hS2 := memHasGovStateSetReinvokeBudget hS1 hStore2 (ltU64 1 rfl)
            have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
            have hSrc2 : memPreservesRange mem m2 sPtr (sPtr + govStateSize) :=
              match hDisjSO with
              | Or.inl hL =>
                memPreservesRangeTrans (memPreservesRangeSub hPreCp (Nat.zero_le _) hL)
                  (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right _ _)))
                    (memPreservesRangeSub hO2.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right _ _))))
              | Or.inr hR =>
                memPreservesRangeTrans (memPreservesRangeSub hPostCp hR hS.1)
                  (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSuspended + 8) govStateSize |>.mp rfl) oPtr) hR) hS.1)
                    (memPreservesRangeSub hO2.2 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offReinvokeBudget + 8) govStateSize |>.mp rfl) oPtr) hR) hS.1))
            have hSeqL2 : loadU64LE m2 (sPtr + offSeq) = some s.seq :=
              loadU64LEPreserves hSrc2 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
            obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
              execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls0 m2 (hPg2.symm ▸ hPg1') rfl rfl hSP32 hOP32 hOEnd hSeqL2 hNoOv
            have hO3 := memPreservesOutsideOfStore hStoreSeq
            refine ⟨mOut, ls0, ?_, hPgOut.trans (hPg2.trans (hPg1.trans hPgCp)), memHasGovStateSetSeq hS2 hStoreSeq hNoOv,
              memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                  (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))),
              memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSuspended + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offReinvokeBudget + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                  (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))⟩
            rw [hStep1, hB, hCl, hCo]; dsimp only [Bool.not]
            rw [execInstrsAppend, hCp]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
            rw [execInstrsAppend, hSt1]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
            rw [execInstrsAppend, hSt2]; dsimp only
            exact hBump

/-! ### Group C: 5 Mutator Actions (`0, 4, 5, 6, 19`) -/

private theorem memHasGovStateSetPendingList {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ps' : List PendingAttempt}
    (hS : memHasGovState m oPtr s)
    (hLenEq : ps'.length = s.pending.length)
    (hNewP : memHasPendingList m' (oPtr + offPending) ps')
    (hPre : memPreservesRange m m' 0 (oPtr + offPending))
    (hPost : memPreservesRange m m' (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with pending := ps' } := by
  have _ := hPost
  have hScl : ∀ f v0, f + 8 ≤ offPending → loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 :=
    fun f _ hF hLd => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hLd
  have hNA : ∀ f xs, f + xs.length * 8 ≤ offPending → memHasNatList m (oPtr + f) xs → memHasNatList m' (oPtr + f) xs :=
    fun f _ hF hL => memHasNatListPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hL
  have hPA : ∀ f xs, f + xs.length * pairEntrySize ≤ offPending → memHasPairList m (oPtr + f) xs → memHasPairList m' (oPtr + f) xs :=
    fun f _ hF hL => memHasPairListPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hL
  have hOA : ∀ f os, f + os.length * oblEntrySize ≤ offPending → memHasOblList m (oPtr + f) os → memHasOblList m' (oPtr + f) os :=
    fun f _ hF hL => memHasOblListPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hL
  have hDA : ∀ f ds, f + ds.length * depEntrySize ≤ offPending → memHasDepList m (oPtr + f) ds → memHasDepList m' (oPtr + f) ds :=
    fun f _ hF hL => memHasDepListPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hL
  have hRA : ∀ f rs, f + rs.length * receiptEntrySize ≤ offPending → memHasReceiptList m (oPtr + f) rs → memHasReceiptList m' (oPtr + f) rs :=
    fun f _ hF hL => memHasReceiptListPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hL
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hLenEq ▸ b11,
    hScl offClock _ (natBleTrueIff _ _ |>.mp rfl) l0,
    hScl offSeq _ (natBleTrueIff _ _ |>.mp rfl) l8,
    hScl offStageEpoch _ (natBleTrueIff _ _ |>.mp rfl) l16,
    hScl offAvailTag _ (natBleTrueIff _ _ |>.mp rfl) l24,
    hScl offAvailAid _ (natBleTrueIff _ _ |>.mp rfl) l32,
    hScl offSuspended _ (natBleTrueIff _ _ |>.mp rfl) l40,
    hScl offValidUntil _ (natBleTrueIff _ _ |>.mp rfl) l48,
    hScl offBrakeTag _ (natBleTrueIff _ _ |>.mp rfl) l56,
    hScl offBrakeUntil _ (natBleTrueIff _ _ |>.mp rfl) l64,
    hScl offSunsetDuration _ (natBleTrueIff _ _ |>.mp rfl) l72,
    hScl offReinvokeBudget _ (natBleTrueIff _ _ |>.mp rfl) l80,
    hScl offQuorum _ (natBleTrueIff _ _ |>.mp rfl) l88,
    hScl offActiveDepsLen _ (natBleTrueIff _ _ |>.mp rfl) l96,
    hScl offLineageLen _ (natBleTrueIff _ _ |>.mp rfl) l104,
    hScl offTaintLen _ (natBleTrueIff _ _ |>.mp rfl) l112,
    hScl offClearedLen _ (natBleTrueIff _ _ |>.mp rfl) l120,
    hScl offAuditLen _ (natBleTrueIff _ _ |>.mp rfl) l128,
    hScl offUsedAidLen _ (natBleTrueIff _ _ |>.mp rfl) l136,
    hScl offContestLen _ (natBleTrueIff _ _ |>.mp rfl) l144,
    hScl offOblLen _ (natBleTrueIff _ _ |>.mp rfl) l152,
    hScl offDepRegLen _ (natBleTrueIff _ _ |>.mp rfl) l160,
    hScl offConsumedLen _ (natBleTrueIff _ _ |>.mp rfl) l168,
    hLenEq ▸ hScl offPendingLen _ (natBleTrueIff _ _ |>.mp rfl) l176,
    hNA offActiveDeps _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl)) a1,
    hNA offLineage _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl)) a2,
    hPA offTaint _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl)) a3,
    hPA offCleared _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl)) a4,
    hPA offAudit _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl)) a5,
    hNA offUsedAids _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl)) a6,
    hNA offContest _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl)) a7,
    hOA offObls _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl)) a8,
    hDA offDepReg _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl)) a9,
    hRA offConsumed _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl)) a10,
    hNewP⟩

private theorem memHasGovStateSetPending {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ps' : List PendingAttempt}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ps'.length ≤ maxPending)
    (hNewLen : loadU64LE m' (oPtr + offPendingLen) = some ps'.length)
    (hNewP : memHasPendingList m' (oPtr + offPending) ps')
    (hPre : memPreservesRange m m' 0 (oPtr + offPendingLen))
    (hMid : memPreservesRange m m' (oPtr + offPendingLen + 8) (oPtr + offPending))
    (hPost : memPreservesRange m m' (oPtr + offPending + maxPending * pendingEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with pending := ps' } := by
  have _ := hPost
  have hScl : ∀ f v0, (f + 8 ≤ offPendingLen ∨ (offPendingLen + 8 ≤ f ∧ f + 8 ≤ offPending)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offPendingLen + 8 ≤ f → f + len ≤ offPending → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, _,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hLenLe,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hScl offClearedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l120,
    hScl offAuditLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l128,
    hScl offUsedAidLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l136,
    hScl offContestLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l144,
    hScl offOblLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l152,
    hScl offDepRegLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l160,
    hScl offConsumedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l168,
    hNewLen,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hMidArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hMidArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hMidArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hMidArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hMidArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hMidArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hMidArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    hNewP⟩

private theorem memHasGovStateSetObls {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {os' : List ObligationItem}
    (hS : memHasGovState m oPtr s)
    (hLenEq : os'.length = s.obligations.length)
    (hNewO : memHasOblList m' (oPtr + offObls) os')
    (hPre : memPreservesRange m m' 0 (oPtr + offObls))
    (hPost : memPreservesRange m m' (oPtr + offObls + maxObls * oblEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with obligations := os' } := by
  have hScl : ∀ f v0, f + 8 ≤ offObls → loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 :=
    fun f _ hF hLd => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr) hLd
  have hPreArr : ∀ f len, f + len ≤ offObls → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hF => memPreservesRangeSub hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hF oPtr)
  have hPostArr : ∀ f len, offObls + maxObls * oblEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offObls]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, _, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, hLenEq ▸ b8, b9, b10, b11,
    hScl offClock _ (natBleTrueIff _ _ |>.mp rfl) l0,
    hScl offSeq _ (natBleTrueIff _ _ |>.mp rfl) l8,
    hScl offStageEpoch _ (natBleTrueIff _ _ |>.mp rfl) l16,
    hScl offAvailTag _ (natBleTrueIff _ _ |>.mp rfl) l24,
    hScl offAvailAid _ (natBleTrueIff _ _ |>.mp rfl) l32,
    hScl offSuspended _ (natBleTrueIff _ _ |>.mp rfl) l40,
    hScl offValidUntil _ (natBleTrueIff _ _ |>.mp rfl) l48,
    hScl offBrakeTag _ (natBleTrueIff _ _ |>.mp rfl) l56,
    hScl offBrakeUntil _ (natBleTrueIff _ _ |>.mp rfl) l64,
    hScl offSunsetDuration _ (natBleTrueIff _ _ |>.mp rfl) l72,
    hScl offReinvokeBudget _ (natBleTrueIff _ _ |>.mp rfl) l80,
    hScl offQuorum _ (natBleTrueIff _ _ |>.mp rfl) l88,
    hScl offActiveDepsLen _ (natBleTrueIff _ _ |>.mp rfl) l96,
    hScl offLineageLen _ (natBleTrueIff _ _ |>.mp rfl) l104,
    hScl offTaintLen _ (natBleTrueIff _ _ |>.mp rfl) l112,
    hScl offClearedLen _ (natBleTrueIff _ _ |>.mp rfl) l120,
    hScl offAuditLen _ (natBleTrueIff _ _ |>.mp rfl) l128,
    hScl offUsedAidLen _ (natBleTrueIff _ _ |>.mp rfl) l136,
    hScl offContestLen _ (natBleTrueIff _ _ |>.mp rfl) l144,
    hLenEq ▸ hScl offOblLen _ (natBleTrueIff _ _ |>.mp rfl) l152,
    hScl offDepRegLen _ (natBleTrueIff _ _ |>.mp rfl) l160,
    hScl offConsumedLen _ (natBleTrueIff _ _ |>.mp rfl) l168,
    hScl offPendingLen _ (natBleTrueIff _ _ |>.mp rfl) l176,
    memHasNatListPreserves (hPreArr offActiveDeps _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hPreArr offLineage _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hPreArr offTaint _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hPreArr offCleared _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hPreArr offAudit _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hPreArr offUsedAids _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPreArr offContest _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    hNewO,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetDepReg {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ds' : List DepEntry}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ds'.length ≤ maxDeps)
    (hNewLen : loadU64LE m' (oPtr + offDepRegLen) = some ds'.length)
    (hNewD : memHasDepList m' (oPtr + offDepReg) ds')
    (hPre : memPreservesRange m m' 0 (oPtr + offDepRegLen))
    (hMid : memPreservesRange m m' (oPtr + offDepRegLen + 8) (oPtr + offDepReg))
    (hPost : memPreservesRange m m' (oPtr + offDepReg + maxDeps * depEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with depRegistry := ds' } := by
  have hScl : ∀ f v0, (f + 8 ≤ offDepRegLen ∨ (offDepRegLen + 8 ≤ f ∧ f + 8 ≤ offDepReg)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offDepRegLen + 8 ≤ f → f + len ≤ offDepReg → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offDepReg + maxDeps * depEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offDepReg]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, _, l168, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, _, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, hLenLe, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hScl offClearedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l120,
    hScl offAuditLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l128,
    hScl offUsedAidLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l136,
    hScl offContestLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l144,
    hScl offOblLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l152,
    hNewLen,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hMidArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hMidArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hMidArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hMidArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hMidArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    hNewD,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem execAct0Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (depId : Nat) (ups : List Nat) (auth : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.registerDep depId ups auth))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.registerDep depId ups auth)) :
    match govStepExec s (.registerDep depId ups auth) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 0,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct0 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 0,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct0 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hSeqL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDrLenL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDrLen64 := loadU64LELt hDrLenL
  have hDep64 := loadU64LELt hA.2.2.2.1
  have hUpsEnd : aPtr + offActDeps + ups.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hA.2.2.1) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hUpsMaxEnd : aPtr + offActDeps + maxInnerDeps * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offActDeps + maxInnerDeps * 8) govActionSize |>.mp rfl) aPtr) hA.1
  have hUpsLen32 : ups.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hA.2.2.1 (natBleTrueIff _ _ |>.mp rfl))
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hReg := execRegisterEligibleOk verifiedGovExecWasmModule f sPtr depId (aPtr + offActDeps) s ups auth mem
      govHelpersReady hS hDep64 hUpsEnd hA.2.2.2.2.2.2
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hA.2.2.1 _) _)
        (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct0 =
        match !(registerEligible s depId ups auth) with
        | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem }
            (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
            ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
            ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++
            ([.call fnIdxPrependDep] ++ (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))) := by
      have hEq : wasmAct0 =
          wasmCheckActionArgBool offActArg1 ++ (wasmCheckActionDepsLen ++
          ([.localGet 0] ++ ([.i64Load offDepRegLen] ++ ([.i64Const maxDeps] ++ ([.i64GeU] ++
          ([.ifElse .empty [.i64Const 0, .ret] []] ++ (wasmSeqOverflowCheck ++
          ([.localGet 0] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
          ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++
          ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.call fnIdxRegisterEligible] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
          ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++
          ([.call fnIdxPrependDep] ++ (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg1 auth ls0 mem rfl hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr ups ls0 mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offDepRegLen sPtr s.depRegistry.length _ _ _ hSP32 hDrLenL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxDeps _ (ltU64 maxDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule (f + 1) s.depRegistry.length maxDeps [] ls0 mem hDrLen64 (ltU64 maxDeps rfl)]; dsimp only
      rw [show Nat.ble maxDeps s.depRegistry.length = false from by
        cases h : Nat.ble maxDeps s.depRegistry.length with
        | false => rfl
        | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hNoOv.1)]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv.2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr depId _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUpsEnd))]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr ups.length _ _ _ hAP32 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) ups.length _ _ _ hUpsLen32]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr (boolToU64 auth) _ _ _ hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l_2i_l hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ ls0 mem mem _ hReg]; dsimp only
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (registerEligible s depId ups auth) [] ls0 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(registerEligible s depId ups auth)) 2 [] ls0 mem (ltU64 2 rfl)]
      cases registerEligible s depId ups auth <;> rfl
    dsimp only [govStepExec]
    cases hC : registerEligible s depId ups auth with
    | false => exact ⟨ls0, by rw [hPre, hC]; rfl⟩
    | true =>
      obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
        execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
      have hACp := memHasGovStatePreservesAction hA hDisjAO hPreCp hPostCp
      have hSrcCp : memPreservesRange mem mCp sPtr (sPtr + govStateSize) :=
        match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1
      have hDepsDisj : aPtr + offActDeps + maxInnerDeps * 8 ≤ oPtr + offDepReg ∨
          oPtr + offDepReg + maxDeps * depEntrySize ≤ aPtr + offActDeps :=
        match hDisjAO with
        | Or.inl hL => Or.inl (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDeps + maxInnerDeps * 8) govActionSize |>.mp rfl) aPtr) (Nat.le_trans hL (Nat.le_add_right oPtr offDepReg)))
        | Or.inr hR => Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offDepReg + maxDeps * depEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_trans hR (Nat.le_add_right aPtr offActDeps)))
      have hSub8 : aPtr + offActDeps - 8 = aPtr + offActDepsLen := by
        rw [show offActDeps = offActDepsLen + 8 from rfl, ← Nat.add_assoc, addSubCancel]
      have hLenDisj : (aPtr + offActDeps - 8) + 8 ≤ oPtr + offDepReg ∨
          oPtr + offDepReg + maxDeps * depEntrySize ≤ aPtr + offActDeps - 8 := by
        rw [hSub8]
        match hDisjAO with
        | Or.inl hL => exact Or.inl (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDepsLen + 8) govActionSize |>.mp rfl) aPtr) (Nat.le_trans hL (Nat.le_add_right oPtr offDepReg)))
        | Or.inr hR => exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offDepReg + maxDeps * depEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_trans hR (Nat.le_add_right aPtr offActDepsLen)))
      have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
      have hSCpL := hSCp.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨m1, hPrep, hPg1, hNewLen, hNewD, hPre1, hMid1, hPost1⟩ :=
        execPrependDepOk verifiedGovExecWasmModule f oPtr depId (aPtr + offActDeps) s.depRegistry ups mCp
          govHelpersReady hPgCp' hOEnd hDep64 hNoOv.1
          hSCpL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSCp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hACp.2.2.1 (Nat.le_trans (natBleTrueIff 8 offActDeps |>.mp rfl) (Nat.le_add_left _ aPtr))
          hUpsMaxEnd hDepsDisj (by rw [hSub8]; exact hACp.2.2.2.2.2.1) hLenDisj hACp.2.2.2.2.2.2
          (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
      have hS1 := memHasGovStateSetDepReg (ds' := { depId := depId, upstreamDeps := ups, attested := true } :: s.depRegistry) hSCp (Nat.succ_le_of_lt hNoOv.1) hNewLen hNewD hPre1 hMid1 hPost1
      have hSrc1 : memPreservesRange mem m1 sPtr (sPtr + govStateSize) :=
        memPreservesRangeTrans hSrcCp (match hDisjSO with
          | Or.inl hL => memPreservesRangeSub hPre1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right oPtr offDepRegLen))
          | Or.inr hR => memPreservesRangeSub hPost1 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offDepReg + maxDeps * depEntrySize) govStateSize |>.mp rfl) oPtr) hR) hS.1)
      have hSeqL1 : loadU64LE m1 (sPtr + offSeq) = some s.seq :=
        loadU64LEPreserves hSrc1 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
      obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
        execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls0 m1 (hPg1.symm ▸ hPgCp') rfl rfl hSP32 hOP32 hOEnd hSeqL1 hNoOv.2
      have hO2 := memPreservesOutsideOfStore hStoreSeq
      refine ⟨mOut, ls0, ?_, hPgOut.trans (hPg1.trans hPgCp), memHasGovStateSetSeq hS1 hStoreSeq hNoOv.2,
        memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))),
        memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hPost1 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offDepReg + maxDeps * depEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)) (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))⟩
      rw [hPre, hC]; dsimp only [Bool.not, cond]
      rw [execInstrsAppend, hCp]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr depId _ _ _ hAP32 hACp.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUpsEnd))]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr ups.length _ _ _ hAP32 hACp.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) ups.length _ _ _ hUpsLen32]; dsimp only
      rw [execInstrsAppend, execCallVoid_i_l_2i hH.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ _ _ hPrep]; dsimp only
      exact hBump

private theorem execAct19Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (oid dig dl : Nat) (consent : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.amendObligation oid dig dl consent))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.amendObligation oid dig dl consent)) :
    match govStepExec s (.amendObligation oid dig dl consent) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 19,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct19 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 19,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct19 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hSeqL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOid64 := loadU64LELt hA.2.2.1; have hDig64 := loadU64LELt hA.2.2.2.1; have hDl64 := loadU64LELt hA.2.2.2.2.1
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 19, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct19 =
        match !consent with
        | true => .ret { stack := [.i64 2], locals := ls0, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem }
            (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
            ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.localGet 1] ++ ([.i64Load offActArg2] ++
            ([.call fnIdxAmendObl] ++ (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))) := by
      have hEq : wasmAct19 =
          wasmCheckActionArgBool offActArg3 ++ (wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg3] ++ ([.i64Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 1] ++ ([.i64Load offActArg0] ++
          ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.localGet 1] ++ ([.i64Load offActArg2] ++
          ([.call fnIdxAmendObl] ++ (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg3 consent ls0 mem rfl hAP32 hA.2.2.2.2.2]; dsimp only
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg3 aPtr (boolToU64 consent) _ _ _ hAP32 hA.2.2.2.2.2]; dsimp only
      rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule (f + 1) (boolToU64 consent) [] ls0 mem (Nat.lt_of_le_of_lt (boolToU64Le1 consent) (ltU64 1 rfl))]; dsimp only
      rw [natEqZeroBoolToU64]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!consent) 2 [] ls0 mem (ltU64 2 rfl)]
      cases consent <;> rfl
    dsimp only [govStepExec]
    cases consent with
    | false => exact ⟨ls0, by rw [hPre]; rfl⟩
    | true =>
      obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
        execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
      have hACp := memHasGovStatePreservesAction hA hDisjAO hPreCp hPostCp
      have hSrcCp : memPreservesRange mem mCp sPtr (sPtr + govStateSize) :=
        match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1
      have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
      have hSCpL := hSCp.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨m1, hAm, hPg1, hNewO, hPre1, hPost1⟩ :=
        execAmendOblOk verifiedGovExecWasmModule f oPtr oid dig dl s.obligations mCp hPgCp' hOEnd hOid64 hDig64 hDl64
          hSCp.2.2.2.2.2.2.2.2.1
          hSCpL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSCp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
      have hLenEq : (amendOblList oid dig dl s.obligations).length = s.obligations.length := by
        induction s.obligations with
        | nil => rfl
        | cons o os ih =>
          dsimp only [amendOblList]
          cases hB : Nat.beq o.oblId oid with
          | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; rw [ih]
          | true => rw [if_pos rfl]; rfl
      have hS1 := memHasGovStateSetObls hSCp hLenEq hNewO hPre1 hPost1
      have hSrc1 : memPreservesRange mem m1 sPtr (sPtr + govStateSize) :=
        memPreservesRangeTrans hSrcCp (match hDisjSO with
          | Or.inl hL => memPreservesRangeSub hPre1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right oPtr offObls))
          | Or.inr hR => memPreservesRangeSub hPost1 (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offObls + maxObls * oblEntrySize) govStateSize |>.mp rfl) oPtr) hR) hS.1)
      have hSeqL1 : loadU64LE m1 (sPtr + offSeq) = some s.seq :=
        loadU64LEPreserves hSrc1 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
      obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
        execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls0 m1 (hPg1.symm ▸ hPgCp') rfl rfl hSP32 hOP32 hOEnd hSeqL1 hNoOv
      have hO2 := memPreservesOutsideOfStore hStoreSeq
      refine ⟨mOut, ls0, ?_, hPgOut.trans (hPg1.trans hPgCp), memHasGovStateSetSeq hS1 hStoreSeq hNoOv,
        memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))),
        memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hPost1 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offObls + maxObls * oblEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)) (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))⟩
      rw [hPre]; dsimp only [Bool.not, cond]
      rw [execInstrsAppend, hCp]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr oid _ _ _ hAP32 hACp.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr dig _ _ _ hAP32 hACp.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg2 aPtr dl _ _ _ hAP32 hACp.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCallVoid_i_l_l_l hH.2.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ _ _ hAm]; dsimp only
      exact hBump

private theorem execAct4Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (aid : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.abortLocalQueue aid))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.abortLocalQueue aid)) :
    match govStepExec s (.abortLocalQueue aid) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 4,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct4 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 4,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct4 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hSeqL := hL.2.1; have hAtL := hL.2.2.2.1; have hAaL := hL.2.2.2.2.1
  have hAt64 := loadU64LELt hAtL; have hAa64 := loadU64LELt hAaL; have hAid64 := loadU64LELt hA.2.2
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 4, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 4, .i32 0, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
  have hLkEq : (natEq (availTag s.worldFront.availability) 1 && natEq (availAid s.worldFront.availability) aid) = isLockedBy aid s.worldFront.availability := by
    cases s.worldFront.availability with
    | lockedBy x => dsimp only [availTag, availAid, isLockedBy]; rw [natEqRefl]; exact natEqBoolToStd x aid
    | _ => rfl
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hMLQ := execHasMatchingLocalQueueOk verifiedGovExecWasmModule f sPtr aid s mem hS hAid64
      (Nat.le_trans (Nat.add_le_add_right hS.2.2.2.2.2.2.2.2.2.2.2.1 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct4 =
        match !(isLockedBy aid s.worldFront.availability) with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false =>
          match !(hasMatchingLocalQueue aid s.stageEpoch s.pending) with
          | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
          | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
              (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
              ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
              ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
              (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))) := by
      have hEq : wasmAct4 =
          wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++
          ([.localGet 0] ++ ([.i64Load offAvailAid] ++ ([.localGet 7] ++ ([.i64Eq] ++ ([.i32And] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.call fnIdxHasMatchingLocalQueue] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
          ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
          (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))))))))))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailTag sPtr (availTag s.worldFront.availability) _ _ _ hSP32 hAtL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availTag s.worldFront.availability) 1 [] ls1 mem hAt64 (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailAid sPtr (availAid s.worldFront.availability) _ _ _ hSP32 hAaL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availAid s.worldFront.availability) aid _ ls1 mem hAa64 hAid64]; dsimp only
      rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule (f + 1) _ _ [] ls1 mem]; dsimp only
      rw [hLkEq]
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (isLockedBy aid s.worldFront.availability) [] ls1 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(isLockedBy aid s.worldFront.availability)) 2 [] ls1 mem (ltU64 2 rfl)]
      cases isLockedBy aid s.worldFront.availability with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallI32_i_l hH.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ ls1 mem mem _ hMLQ]; dsimp only
        rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (hasMatchingLocalQueue aid s.stageEpoch s.pending) [] ls1 mem]; dsimp only
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(hasMatchingLocalQueue aid s.stageEpoch s.pending)) 2 [] ls1 mem (ltU64 2 rfl)]
        cases hasMatchingLocalQueue aid s.stageEpoch s.pending <;> rfl
    dsimp only [govStepExec]
    cases hLk : isLockedBy aid s.worldFront.availability with
    | false => exact ⟨ls1, by rw [hPre, hLk]; rfl⟩
    | true =>
      cases hMq : hasMatchingLocalQueue aid s.stageEpoch s.pending with
      | false => exact ⟨ls1, by rw [hPre, hLk, hMq]; rfl⟩
      | true =>
        dsimp only [Bool.and, cond]
        obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
          execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
            (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
        have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
        obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 0 [] ls1 mCp hOP32
          (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
        rw [i64MaskId (ltU64 0 rfl)] at hStore1
        have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
        obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr 0 [] ls1 m1 hOP32
          (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
        rw [i64MaskId (ltU64 0 rfl)] at hStore2
        have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .free) (ltU64 0 rfl) (ltU64 0 rfl)
        have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
        have hS2L := hS2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨m3, hDr, hPg3, hNewLen, hNewP, hPre3, hMid3, hPost3⟩ :=
          execDropAttemptCleanOk verifiedGovExecWasmModule f oPtr aid s.pending m2 govHelpersReady hPg2' hOEnd hAid64
            hS2.2.2.2.2.2.2.2.2.2.2.2.1
            hS2L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
        have hDropLen : (dropAttempt aid s.pending).length ≤ maxPending := by
          have hLe : ∀ ps : List PendingAttempt, (dropAttempt aid ps).length ≤ ps.length := by
            intro ps; induction ps with
            | nil => exact Nat.le_refl 0
            | cons p ps ih =>
              dsimp only [dropAttempt]
              cases hB : Nat.beq p.attemptId aid with
              | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; exact Nat.succ_le_succ ih
              | true => rw [if_pos rfl]; exact Nat.le_succ ps.length
          exact Nat.le_trans (hLe s.pending) hS2.2.2.2.2.2.2.2.2.2.2.2.1
        have hS3 := memHasGovStateSetPending hS2 hDropLen hNewLen hNewP hPre3 hMid3 hPost3
        have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
        have hPreAll3 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
          (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hPre3 (Nat.le_refl 0) (Nat.le_add_right _ _))))
        have hPostAll3 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
          (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
            (memPreservesRangeSub hPost3 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))
        have hSrc3 : memPreservesRange mem m3 sPtr (sPtr + govStateSize) :=
          match hDisjSO with
          | Or.inl hL => memPreservesRangeSub hPreAll3 (Nat.zero_le _) hL
          | Or.inr hR => memPreservesRangeSub hPostAll3 hR hS.1
        have hSeqL3 : loadU64LE m3 (sPtr + offSeq) = some s.seq :=
          loadU64LEPreserves hSrc3 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
        obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
          execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls1 m3 (hPg3.symm ▸ hPg2') rfl rfl hSP32 hOP32 hOEnd hSeqL3 hNoOv
        have hO4 := memPreservesOutsideOfStore hStoreSeq
        refine ⟨mOut, ls1, ?_, hPgOut.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgCp))), memHasGovStateSetSeq hS3 hStoreSeq hNoOv,
          memPreservesRangeTrans hPreAll3 (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
          memPreservesRangeTrans hPostAll3 (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
        rw [hPre, hLk, hMq]; dsimp only [Bool.not, cond]
        rw [execInstrsAppend, hCp]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
        rw [execInstrsAppend, hSt1]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
        rw [execInstrsAppend, hSt2]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallVoid_i_l hH.2.2.1 rfl rfl rfl f _ _ _ _ _ _ hDr]; dsimp only
        exact hBump

private theorem execAct5Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (aid : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.dispatchToHost aid))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.dispatchToHost aid)) :
    match govStepExec s (.dispatchToHost aid) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 5,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct5 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 5,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct5 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hSeqL := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hAid64 := loadU64LELt hA.2.2
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 5, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 5, .i32 0, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hAuth := execHasAuthorizedLocalQueueOk verifiedGovExecWasmModule f sPtr aid s mem govHelpersReady hS hAid64
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hS.2.2.2.2.2.2.2.2.2.2.2.1 _) _) 5)
        (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff _ _ |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct5 =
        match !(hasAuthorizedLocalQueue s aid s.pending) with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
            (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Const 1] ++
            ([.call fnIdxSetAttemptStage] ++ (wasmBumpSeq ++ [.i64Const 1, .ret])))))) := by
      have hEq : wasmAct5 =
          wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.call fnIdxHasAuthorizedLocalQueue] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Const 1] ++
          ([.call fnIdxSetAttemptStage] ++ (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l hH.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ ls1 mem mem _ hAuth]; dsimp only
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (hasAuthorizedLocalQueue s aid s.pending) [] ls1 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(hasAuthorizedLocalQueue s aid s.pending)) 2 [] ls1 mem (ltU64 2 rfl)]
      cases hasAuthorizedLocalQueue s aid s.pending <;> rfl
    dsimp only [govStepExec]
    cases hAu : hasAuthorizedLocalQueue s aid s.pending with
    | false => exact ⟨ls1, by rw [hPre, hAu]; rfl⟩
    | true =>
      obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
        execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
      have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
      have hSCpL := hSCp.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨m1, hSet, hPg1, hNewP, hPre1, hPost1⟩ :=
        execSetAttemptStageOk verifiedGovExecWasmModule f oPtr aid 1 .dispatchedToHost s.pending mCp hPgCp' hOEnd hAid64 rfl
          hSCp.2.2.2.2.2.2.2.2.2.2.2.1
          hSCpL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSCp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
      have hLenEq : (setAttemptStage aid .dispatchedToHost s.pending).length = s.pending.length := by
        induction s.pending with
        | nil => rfl
        | cons p ps ih =>
          dsimp only [setAttemptStage]
          cases hB : Nat.beq p.attemptId aid with
          | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; rw [ih]
          | true => rw [if_pos rfl]; rfl
      have hS1 := memHasGovStateSetPendingList hSCp hLenEq hNewP hPre1 hPost1
      have hPreAll1 := memPreservesRangeTrans hPreCp (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_add_right _ _))
      have hPostAll1 := memPreservesRangeTrans hPostCp (memPreservesRangeSub hPost1 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
      have hSrc1 : memPreservesRange mem m1 sPtr (sPtr + govStateSize) :=
        match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreAll1 (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostAll1 hR hS.1
      have hSeqL1 : loadU64LE m1 (sPtr + offSeq) = some s.seq :=
        loadU64LEPreserves hSrc1 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
      obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
        execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls1 m1 (hPg1.symm ▸ hPgCp') rfl rfl hSP32 hOP32 hOEnd hSeqL1 hNoOv
      have hO2 := memPreservesOutsideOfStore hStoreSeq
      refine ⟨mOut, ls1, ?_, hPgOut.trans (hPg1.trans hPgCp), memHasGovStateSetSeq hS1 hStoreSeq hNoOv,
        memPreservesRangeTrans hPreAll1 (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
        memPreservesRangeTrans hPostAll1 (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
      rw [hPre, hAu]; dsimp only [Bool.not, cond]
      rw [execInstrsAppend, hCp]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execCallVoid_i_l_l hH.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ _ hSet]; dsimp only
      exact hBump

private theorem execAct6Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (aid : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.dispatchTimeout aid))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.dispatchTimeout aid)) :
    match govStepExec s (.dispatchTimeout aid) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 6,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct6 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 6,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct6 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hL := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hSeqL := hL.2.1; have hAtL := hL.2.2.2.1; have hAaL := hL.2.2.2.2.1
  have hAt64 := loadU64LELt hAtL; have hAa64 := loadU64LELt hAaL; have hAid64 := loadU64LELt hA.2.2
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 6, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 6, .i32 0, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
  have hLkEq : (natEq (availTag s.worldFront.availability) 1 && natEq (availAid s.worldFront.availability) aid) = isLockedBy aid s.worldFront.availability := by
    cases s.worldFront.availability with
    | lockedBy x => dsimp only [availTag, availAid, isLockedBy]; rw [natEqRefl]; exact natEqBoolToStd x aid
    | _ => rfl
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hMD := execHasMatchingDispatchOk verifiedGovExecWasmModule f sPtr aid s mem hS hAid64
      (Nat.le_trans (Nat.add_le_add_right hS.2.2.2.2.2.2.2.2.2.2.2.1 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct6 =
        match !(isLockedBy aid s.worldFront.availability) with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false =>
          match !(hasMatchingDispatch aid s.stageEpoch s.pending) with
          | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
          | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
              (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 3] ++ ([.i64Store offAvailTag] ++
              ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offAvailAid] ++
              ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Const 2] ++ ([.call fnIdxSetAttemptStage] ++
              (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))) := by
      have hEq : wasmAct6 =
          wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 1] ++ ([.i64Eq] ++
          ([.localGet 0] ++ ([.i64Load offAvailAid] ++ ([.localGet 7] ++ ([.i64Eq] ++ ([.i32And] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.call fnIdxHasMatchingDispatch] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 3] ++ ([.i64Store offAvailTag] ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offAvailAid] ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Const 2] ++ ([.call fnIdxSetAttemptStage] ++
          (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailTag sPtr (availTag s.worldFront.availability) _ _ _ hSP32 hAtL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availTag s.worldFront.availability) 1 [] ls1 mem hAt64 (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailAid sPtr (availAid s.worldFront.availability) _ _ _ hSP32 hAaL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availAid s.worldFront.availability) aid _ ls1 mem hAa64 hAid64]; dsimp only
      rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule (f + 1) _ _ [] ls1 mem]; dsimp only
      rw [hLkEq]
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (isLockedBy aid s.worldFront.availability) [] ls1 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(isLockedBy aid s.worldFront.availability)) 2 [] ls1 mem (ltU64 2 rfl)]
      cases isLockedBy aid s.worldFront.availability with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallI32_i_l hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ ls1 mem mem _ hMD]; dsimp only
        rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (hasMatchingDispatch aid s.stageEpoch s.pending) [] ls1 mem]; dsimp only
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(hasMatchingDispatch aid s.stageEpoch s.pending)) 2 [] ls1 mem (ltU64 2 rfl)]
        cases hasMatchingDispatch aid s.stageEpoch s.pending <;> rfl
    dsimp only [govStepExec]
    cases hLk : isLockedBy aid s.worldFront.availability with
    | false => exact ⟨ls1, by rw [hPre, hLk]; rfl⟩
    | true =>
      cases hMd : hasMatchingDispatch aid s.stageEpoch s.pending with
      | false => exact ⟨ls1, by rw [hPre, hLk, hMd]; rfl⟩
      | true =>
        dsimp only [Bool.and, cond]
        obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
          execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
            (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
        have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
        obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 3 [] ls1 mCp hOP32
          (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
        rw [i64MaskId (ltU64 3 rfl)] at hStore1
        have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
        obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr aid [] ls1 m1 hOP32
          (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
        rw [i64MaskId hAid64] at hStore2
        have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .uncertain aid) (ltU64 3 rfl) hAid64
        have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
        have hS2L := hS2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨m3, hSet, hPg3, hNewP, hPre3, hPost3⟩ :=
          execSetAttemptStageOk verifiedGovExecWasmModule f oPtr aid 2 .indeterminate s.pending m2 hPg2' hOEnd hAid64 rfl
            hS2.2.2.2.2.2.2.2.2.2.2.2.1
            hS2L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hS2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
        have hLenEq : (setAttemptStage aid .indeterminate s.pending).length = s.pending.length := by
          induction s.pending with
          | nil => rfl
          | cons p ps ih =>
            dsimp only [setAttemptStage]
            cases hB : Nat.beq p.attemptId aid with
            | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; rw [ih]
            | true => rw [if_pos rfl]; rfl
        have hS3 := memHasGovStateSetPendingList hS2 hLenEq hNewP hPre3 hPost3
        have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
        have hPreAll3 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
          (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hPre3 (Nat.le_refl 0) (Nat.le_add_right _ _))))
        have hPostAll3 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
          (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
            (memPreservesRangeSub hPost3 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))
        have hSrc3 : memPreservesRange mem m3 sPtr (sPtr + govStateSize) :=
          match hDisjSO with
          | Or.inl hL => memPreservesRangeSub hPreAll3 (Nat.zero_le _) hL
          | Or.inr hR => memPreservesRangeSub hPostAll3 hR hS.1
        have hSeqL3 : loadU64LE m3 (sPtr + offSeq) = some s.seq :=
          loadU64LEPreserves hSrc3 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
        obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
          execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls1 m3 (hPg3.symm ▸ hPg2') rfl rfl hSP32 hOP32 hOEnd hSeqL3 hNoOv
        have hO4 := memPreservesOutsideOfStore hStoreSeq
        refine ⟨mOut, ls1, ?_, hPgOut.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgCp))), memHasGovStateSetSeq hS3 hStoreSeq hNoOv,
          memPreservesRangeTrans hPreAll3 (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
          memPreservesRangeTrans hPostAll3 (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
        rw [hPre, hLk, hMd]; dsimp only [Bool.not, cond]
        rw [execInstrsAppend, hCp]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 3 _ (ltU64 3 rfl)]; dsimp only
        rw [execInstrsAppend, hSt1]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, hSt2]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 2 _ (ltU64 2 rfl)]; dsimp only
        rw [execInstrsAppend, execCallVoid_i_l_l hH.2.2.2.1 rfl rfl rfl f _ _ _ _ _ _ _ hSet]; dsimp only
        exact hBump

/-! ### Group D: Reusable Array-Update Helpers & 5 Append Actions (`2, 7, 9, 10, 11`) -/

private theorem memHasGovStateSetActiveDeps {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ds' : List Nat}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ds'.length ≤ maxActiveDeps)
    (hNewLen : loadU64LE m' (oPtr + offActiveDepsLen) = some ds'.length)
    (hNewA : memHasNatList m' (oPtr + offActiveDeps) ds')
    (hPre : memPreservesRange m m' 0 (oPtr + offActiveDepsLen))
    (hMid : memPreservesRange m m' (oPtr + offActiveDepsLen + 8) (oPtr + offActiveDeps))
    (hPost : memPreservesRange m m' (oPtr + offActiveDeps + maxActiveDeps * 8) govMemPageBytes) :
    memHasGovState m' oPtr { s with worldFront := { s.worldFront with activeDeps := ds' } } := by
  have hScl : ∀ f v0, (f + 8 ≤ offActiveDepsLen ∨ (offActiveDepsLen + 8 ≤ f ∧ f + 8 ≤ offActiveDeps)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hPostScl : ∀ f v0, offActiveDeps + maxActiveDeps * 8 ≤ f → f + 8 ≤ govStateSize →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hLo hHi hLd =>
    loadU64LEPreserves hPost (by rw [Nat.add_assoc oPtr offActiveDeps]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1) hLd
  have hPostArr : ∀ f len, offActiveDeps + maxActiveDeps * 8 ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offActiveDeps]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, _, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     _, l104, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     _, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, hLenLe, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hNewLen,
    hScl offLineageLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l104,
    hScl offTaintLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l112,
    hScl offClearedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l120,
    hScl offAuditLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l128,
    hScl offUsedAidLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l136,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    hNewA,
    memHasNatListPreserves (hPostArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hPostArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hPostArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hPostArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hPostArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetLineage {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ls' : List Nat}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ls'.length ≤ maxLineage)
    (hNewLen : loadU64LE m' (oPtr + offLineageLen) = some ls'.length)
    (hNewL : memHasNatList m' (oPtr + offLineage) ls')
    (hPre : memPreservesRange m m' 0 (oPtr + offLineageLen))
    (hMid : memPreservesRange m m' (oPtr + offLineageLen + 8) (oPtr + offLineage))
    (hPost : memPreservesRange m m' (oPtr + offLineage + maxLineage * 8) govMemPageBytes) :
    memHasGovState m' oPtr { s with worldFront := { s.worldFront with lineageAncestry := ls' } } := by
  have hScl : ∀ f v0, (f + 8 ≤ offLineageLen ∨ (offLineageLen + 8 ≤ f ∧ f + 8 ≤ offLineage)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offLineageLen + 8 ≤ f → f + len ≤ offLineage → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offLineage + maxLineage * 8 ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offLineage]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, _, l112, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, hLenLe, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hNewLen,
    hScl offTaintLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l112,
    hScl offClearedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l120,
    hScl offAuditLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l128,
    hScl offUsedAidLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l136,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    hNewL,
    memHasPairListPreserves (hPostArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hPostArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hPostArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hPostArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetTaint {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ts' : List (Nat × Nat)}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ts'.length ≤ maxTaints)
    (hNewLen : loadU64LE m' (oPtr + offTaintLen) = some ts'.length)
    (hNewT : memHasPairList m' (oPtr + offTaint) ts')
    (hPre : memPreservesRange m m' 0 (oPtr + offTaintLen))
    (hMid : memPreservesRange m m' (oPtr + offTaintLen + 8) (oPtr + offTaint))
    (hPost : memPreservesRange m m' (oPtr + offTaint + maxTaints * pairEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with worldFront := { s.worldFront with taintSet := ts' } } := by
  have hScl : ∀ f v0, (f + 8 ≤ offTaintLen ∨ (offTaintLen + 8 ≤ f ∧ f + 8 ≤ offTaint)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offTaintLen + 8 ≤ f → f + len ≤ offTaint → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offTaint + maxTaints * pairEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offTaint]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, _, b4, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, _, l120, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, _, a4, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, hLenLe, b4, b5, b6, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hNewLen,
    hScl offClearedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l120,
    hScl offAuditLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l128,
    hScl offUsedAidLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l136,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    hNewT,
    memHasPairListPreserves (hPostArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hPostArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hPostArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetCleared {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {cs' : List (Nat × Nat)}
    (hS : memHasGovState m oPtr s)
    (hLenLe : cs'.length ≤ maxCleared)
    (hNewLen : loadU64LE m' (oPtr + offClearedLen) = some cs'.length)
    (hNewC : memHasPairList m' (oPtr + offCleared) cs')
    (hPre : memPreservesRange m m' 0 (oPtr + offClearedLen))
    (hMid : memPreservesRange m m' (oPtr + offClearedLen + 8) (oPtr + offCleared))
    (hPost : memPreservesRange m m' (oPtr + offCleared + maxCleared * pairEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with worldFront := { s.worldFront with clearedTaints := cs' } } := by
  have hScl : ∀ f v0, (f + 8 ≤ offClearedLen ∨ (offClearedLen + 8 ≤ f ∧ f + 8 ≤ offCleared)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offClearedLen + 8 ≤ f → f + len ≤ offCleared → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offCleared + maxCleared * pairEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offCleared]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, _, b5, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, _, l128, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, _, a5, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, hLenLe, b5, b6, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hNewLen,
    hScl offAuditLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l128,
    hScl offUsedAidLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l136,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    hNewC,
    memHasPairListPreserves (hPostArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hPostArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetAudit {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {ad' : List (Nat × Nat)}
    (hS : memHasGovState m oPtr s)
    (hLenLe : ad'.length ≤ maxAudits)
    (hNewLen : loadU64LE m' (oPtr + offAuditLen) = some ad'.length)
    (hNewA : memHasPairList m' (oPtr + offAudit) ad')
    (hPre : memPreservesRange m m' 0 (oPtr + offAuditLen))
    (hMid : memPreservesRange m m' (oPtr + offAuditLen + 8) (oPtr + offAudit))
    (hPost : memPreservesRange m m' (oPtr + offAudit + maxAudits * pairEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with auditDebts := ad' } := by
  have hScl : ∀ f v0, (f + 8 ≤ offAuditLen ∨ (offAuditLen + 8 ≤ f ∧ f + 8 ≤ offAudit)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offAuditLen + 8 ≤ f → f + len ≤ offAudit → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offAudit + maxAudits * pairEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offAudit]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, _, b6, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, _, l136, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, _, a6, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, hLenLe, b6, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hScl offClearedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l120,
    hNewLen,
    hScl offUsedAidLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l136,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hMidArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    hNewA,
    memHasNatListPreserves (hPostArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetUsedAids {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {us' : List Nat}
    (hS : memHasGovState m oPtr s)
    (hLenLe : us'.length ≤ maxUsedAids)
    (hNewLen : loadU64LE m' (oPtr + offUsedAidLen) = some us'.length)
    (hNewU : memHasNatList m' (oPtr + offUsedAids) us')
    (hPre : memPreservesRange m m' 0 (oPtr + offUsedAidLen))
    (hMid : memPreservesRange m m' (oPtr + offUsedAidLen + 8) (oPtr + offUsedAids))
    (hPost : memPreservesRange m m' (oPtr + offUsedAids + maxUsedAids * 8) govMemPageBytes) :
    memHasGovState m' oPtr { s with usedAttemptIds := us' } := by
  have hScl : ∀ f v0, (f + 8 ≤ offUsedAidLen ∨ (offUsedAidLen + 8 ≤ f ∧ f + 8 ≤ offUsedAids)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offUsedAidLen + 8 ≤ f → f + len ≤ offUsedAids → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offUsedAids + maxUsedAids * 8 ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offUsedAids]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, _, b7, b8, b9, b10, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, _, l144, l152, l160, l168, l176,
     a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, hLenLe, b7, b8, b9, b10, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hScl offClearedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l120,
    hScl offAuditLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l128,
    hNewLen,
    hScl offContestLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l144,
    hScl offOblLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l152,
    hScl offDepRegLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l160,
    hScl offConsumedLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l168,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hMidArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hMidArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    hNewU,
    memHasNatListPreserves (hPostArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hPostArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hPostArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    memHasReceiptListPreserves (hPostArr offConsumed _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b10) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a10,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem memHasGovStateSetConsumed {m m' : WMem} {oPtr : Nat} {s : GovRuntimeState}
    {rs' : List ReceiptToken}
    (hS : memHasGovState m oPtr s)
    (hLenLe : rs'.length ≤ maxReceipts)
    (hNewLen : loadU64LE m' (oPtr + offConsumedLen) = some rs'.length)
    (hNewR : memHasReceiptList m' (oPtr + offConsumed) rs')
    (hPre : memPreservesRange m m' 0 (oPtr + offConsumedLen))
    (hMid : memPreservesRange m m' (oPtr + offConsumedLen + 8) (oPtr + offConsumed))
    (hPost : memPreservesRange m m' (oPtr + offConsumed + maxReceipts * receiptEntrySize) govMemPageBytes) :
    memHasGovState m' oPtr { s with consumedReceipts := rs' } := by
  have hScl : ∀ f v0, (f + 8 ≤ offConsumedLen ∨ (offConsumedLen + 8 ≤ f ∧ f + 8 ≤ offConsumed)) →
      loadU64LE m (oPtr + f) = some v0 → loadU64LE m' (oPtr + f) = some v0 := fun f _ hD hLd =>
    match hD with
    | Or.inl hL => loadU64LEPreserves hPre (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hL oPtr) hLd
    | Or.inr ⟨hLo, hHi⟩ => loadU64LEPreserves hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hLd
  have hMidArr : ∀ f len, offConsumedLen + 8 ≤ f → f + len ≤ offConsumed → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hMid (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLo oPtr) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr)
  have hPostArr : ∀ f len, offConsumed + maxReceipts * receiptEntrySize ≤ f → f + len ≤ govStateSize → memPreservesRange m m' (oPtr + f) (oPtr + f + len) :=
    fun f len hLo hHi => memPreservesRangeSub hPost (by rw [Nat.add_assoc oPtr offConsumed]; exact Nat.add_le_add_left hLo oPtr)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hHi oPtr) hS.1)
  rcases hS with
    ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, _, b11,
     l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
     l96, l104, l112, l120, l128, l136, l144, l152, l160, _, l176,
     a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11⟩
  exact ⟨hE, b1, b2, b3, b4, b5, b6, b7, b8, b9, hLenLe, b11,
    hScl offClock _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l0,
    hScl offSeq _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l8,
    hScl offStageEpoch _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l16,
    hScl offAvailTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l24,
    hScl offAvailAid _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l32,
    hScl offSuspended _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l40,
    hScl offValidUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l48,
    hScl offBrakeTag _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l56,
    hScl offBrakeUntil _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l64,
    hScl offSunsetDuration _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l72,
    hScl offReinvokeBudget _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l80,
    hScl offQuorum _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l88,
    hScl offActiveDepsLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l96,
    hScl offLineageLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l104,
    hScl offTaintLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l112,
    hScl offClearedLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l120,
    hScl offAuditLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l128,
    hScl offUsedAidLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l136,
    hScl offContestLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l144,
    hScl offOblLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l152,
    hScl offDepRegLen _ (Or.inl (natBleTrueIff _ _ |>.mp rfl)) l160,
    hNewLen,
    hScl offPendingLen _ (Or.inr ⟨natBleTrueIff _ _ |>.mp rfl, natBleTrueIff _ _ |>.mp rfl⟩) l176,
    memHasNatListPreserves (hMidArr offActiveDeps _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b1) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a1,
    memHasNatListPreserves (hMidArr offLineage _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b2) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a2,
    memHasPairListPreserves (hMidArr offTaint _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b3) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a3,
    memHasPairListPreserves (hMidArr offCleared _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a4,
    memHasPairListPreserves (hMidArr offAudit _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b5) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a5,
    memHasNatListPreserves (hMidArr offUsedAids _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b6) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a6,
    memHasNatListPreserves (hMidArr offContest _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b7) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a7,
    memHasOblListPreserves (hMidArr offObls _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b8) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a8,
    memHasDepListPreserves (hMidArr offDepReg _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b9) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a9,
    hNewR,
    memHasPendingListPreserves (hPostArr offPending _ (natBleTrueIff _ _ |>.mp rfl) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b11) _) (natBleTrueIff _ _ |>.mp rfl))) (Nat.le_refl _) (Nat.le_refl _) a11⟩

private theorem execReplaceActiveDepsFromActOk (fuel _sPtr aPtr oPtr : Nat)
    (s : GovRuntimeState) (deps : List Nat) (ls : List WVal) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem oPtr s)
    (hAEnd : aPtr + govActionSize ≤ govMemPageBytes)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hDepsLen : deps.length ≤ maxInnerDeps)
    (hDepsLenL : loadU64LE mem (aPtr + offActDepsLen) = some deps.length)
    (hDeps : memHasNatList mem (aPtr + offActDeps) deps)
    (hFuel : maxInnerDeps + 2 ≤ fuel)
    (h1 : listGetOpt ls 1 = some (.i32 aPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr))
    (hLsLen : ls.length = 11) :
    ∃ ls' memOut,
      execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls, mem := mem }
        wasmReplaceActiveDepsFromAct = .normal { stack := [], locals := ls', mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memHasGovState memOut oPtr { s with worldFront := { s.worldFront with activeDeps := deps } } ∧
      memPreservesRange mem memOut 0 oPtr ∧
      memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes ∧
      (∀ idx, idx ≠ 4 → listGetOpt ls' idx = listGetOpt ls idx) ∧
      ls'.length = 11 := by
  have _ := hS
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hSrcEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hAEnd
  have hDstMaxEnd : oPtr + offActiveDeps + maxActiveDeps * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offActiveDeps + maxActiveDeps * 8) govStateSize |>.mp rfl) oPtr) hS.1
  have hDstEnd : oPtr + offActiveDeps + deps.length * 8 ≤ govMemPageBytes :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_trans hDepsLen (natBleTrueIff maxInnerDeps maxActiveDeps |>.mp rfl))) _) hDstMaxEnd
  have hDisj : aPtr + offActDeps + deps.length * 8 ≤ oPtr + offActiveDeps ∨
      oPtr + offActiveDeps + deps.length * 8 ≤ aPtr + offActDeps :=
    match hDisjAO with
    | Or.inl hL => Or.inl (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) (Nat.le_trans hL (Nat.le_add_right _ _)))
    | Or.inr hR => Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) oPtr) (Nat.le_trans hR (Nat.le_add_right _ _)))
  have hDLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDepsLen (natBleTrueIff _ _ |>.mp rfl))
  have hDLenLeAct : deps.length ≤ maxActiveDeps := Nat.le_trans hDepsLen (natBleTrueIff maxInnerDeps maxActiveDeps |>.mp rfl)
  have hDLen64 : deps.length < u64Mod := Nat.lt_of_le_of_lt hDepsLen (ltU64 maxInnerDeps rfl)
  obtain ⟨ls', hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 deps.length) (hLsLen ▸ natBltTrueIff.mp rfl)
  have hGetOther : ∀ idx, idx ≠ 4 → listGetOpt ls' idx = listGetOpt ls idx :=
    fun idx hNe => listGetOptSetNe ls ls' 4 idx _ hSet4 hNe
  have h1' := (hGetOther 1 (by decide)).trans h1
  have h2' := (hGetOther 2 (by decide)).trans h2
  have h4' := listGetOptSetSelf ls ls' 4 _ hSet4
  have hLs'Len := (listSetLength ls ls' 4 _ hSet4).trans hLsLen
  have hH := execGovHelpersReady
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    obtain ⟨_, m1, hCw, hPg1, hPre1, hPost1, hCop1⟩ :=
      execCopyWordsOk verifiedGovExecWasmModule f (aPtr + offActDeps) (oPtr + offActiveDeps) deps.length mem hSrcEnd hDstEnd hDisj hPages
        (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right hDepsLen 2) hFuel))
    have hNewA : memHasNatList m1 (oPtr + offActiveDeps) deps := memHasNatListCopy hDeps hCop1
    have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPages
    have hALen1 : loadU64LE m1 (aPtr + offActDepsLen) = some deps.length :=
      match hDisjAO with
      | Or.inl hL => loadU64LEPreserves hPre1 (Nat.zero_le _) (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDepsLen + 8) govActionSize |>.mp rfl) aPtr) (Nat.le_trans hL (Nat.le_add_right _ _))) hDepsLenL
      | Or.inr hR => loadU64LEPreserves hPost1
          (by
            rw [Nat.add_assoc oPtr offActiveDeps]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDLenLeAct) _) (natBleTrueIff _ _ |>.mp rfl)) oPtr) (Nat.le_trans hR (Nat.le_add_right _ _)))
          (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDepsLen + 8) govActionSize |>.mp rfl) aPtr) hAEnd) hDepsLenL
    obtain ⟨mOut, hSt, hPgOut, hStore⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offActiveDepsLen oPtr deps.length [] ls' m1 hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) govStateSize |>.mp rfl) oPtr) hS.1) (memByteSizeGePage hPg1'))
    rw [i64MaskId hDLen64] at hStore
    have hO2 := memPreservesOutsideOfStore hStore
    have hPreAll := memPreservesRangeTrans
      (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.add_le_add_left (natBleTrueIff offActiveDepsLen offActiveDeps |>.mp rfl) oPtr))
      (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_refl _))
    have hMidAll := memPreservesRangeTrans
      (memPreservesRangeSub hPre1 (Nat.zero_le _) (Nat.le_refl _))
      (memPreservesRangeSub hO2.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offActiveDeps govStateSize |>.mp rfl) oPtr) hS.1))
    have hPostAll := memPreservesRangeTrans
      (memPreservesRangeSub hPost1 (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDLenLeAct) _) (Nat.le_refl _))
      (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) (offActiveDeps + maxActiveDeps * 8) |>.mp rfl) oPtr) (Nat.le_refl _))
    have hNewAOut := memHasNatListPreserves hO2.2
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) offActiveDeps |>.mp rfl) oPtr)
      hDstEnd hNewA
    have hSOut := memHasGovStateSetActiveDeps hS hDLenLeAct (by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hDLen64]) hNewAOut hPreAll hMidAll hPostAll
    refine ⟨ls', mOut, ?_, hPgOut.trans hPg1, hSOut,
      memPreservesRangeSub hPreAll (Nat.le_refl 0) (Nat.le_add_right _ _),
      memPreservesRangeSub hPostAll (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDeps + maxActiveDeps * 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _),
      hGetOther, hLs'Len⟩
    have hEq : wasmReplaceActiveDepsFromAct =
        [.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++ ([.localSet 4] ++
        ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
        ([.localGet 2] ++ ([.i32Const offActiveDeps] ++ ([.i32Add] ++
        ([.localGet 4] ++ ([.call fnIdxCopyWords] ++
        ([.localGet 2] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ [.i64Store offActiveDepsLen])))))))))))))) := rfl
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 4 (.i32 deps.length) [] ls ls' mem hSet4]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1']; dsimp only
    rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hSrcEnd))]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2']; dsimp only
    rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActiveDeps _ (constLtU32 offActiveDeps rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offActiveDeps _ _ _ hOP32 (constLtU32 offActiveDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDstEnd))]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 4 _ h4']; dsimp only
    rw [execInstrsAppend, execCallVoid_3i hH.1 rfl rfl rfl f _ _ _ _ ls' mem m1 ⟨_, Or.inl hCw⟩]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2']; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1']; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hALen1]; dsimp only
    exact hSt

private theorem execAppendLineageFromActDepsOk (fuel sPtr aPtr oPtr : Nat)
    (sSrc sOut : GovRuntimeState) (deps : List Nat) (ls : List WVal) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hSSrc : memHasGovState mem sPtr sSrc)
    (hSOut : memHasGovState mem oPtr sOut)
    (hLinEq : sOut.worldFront.lineageAncestry = sSrc.worldFront.lineageAncestry)
    (hAEnd : aPtr + govActionSize ≤ govMemPageBytes)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hDepsLen : deps.length ≤ maxInnerDeps)
    (hFitLin : sSrc.worldFront.lineageAncestry.length + deps.length ≤ maxLineage)
    (hDepsLenL : loadU64LE mem (aPtr + offActDepsLen) = some deps.length)
    (hDeps : memHasNatList mem (aPtr + offActDeps) deps)
    (hFuel : maxInnerDeps + 2 ≤ fuel)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h1 : listGetOpt ls 1 = some (.i32 aPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr))
    (hLsLen : ls.length = 11) :
    ∃ ls' memOut,
      execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls, mem := mem }
        wasmAppendLineageFromActDeps = .normal { stack := [], locals := ls', mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memHasGovState memOut oPtr { sOut with worldFront := { sOut.worldFront with lineageAncestry := sOut.worldFront.lineageAncestry ++ deps } } ∧
      memPreservesRange mem memOut 0 oPtr ∧
      memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes ∧
      (∀ idx, idx ≠ 4 → idx ≠ 5 → idx ≠ 10 → listGetOpt ls' idx = listGetOpt ls idx) ∧
      listGetOpt ls' 4 = some (.i32 deps.length) ∧
      ls'.length = 11 := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hSSrc.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hAEnd)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hSOut.1)
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some sSrc.worldFront.lineageAncestry.length := by
    rcases hSSrc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩; exact hL
  have hOldLin : memHasNatList mem (oPtr + offLineage) sOut.worldFront.lineageAncestry := by
    rcases hSOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA, _⟩; exact hA
  let curLen := sSrc.worldFront.lineageAncestry.length
  have hCurLenLe : curLen ≤ maxLineage := Nat.le_trans (Nat.le_add_right _ _) hFitLin
  have hCurLen32 : curLen < u32Mod := ltU32OfLeGovPage (Nat.le_trans hCurLenLe (natBleTrueIff _ _ |>.mp rfl))
  have hCurLen64 : curLen < u64Mod := Nat.lt_of_le_of_lt hCurLenLe (ltU64 maxLineage rfl)
  have hNewLen64 : curLen + deps.length < u64Mod := Nat.lt_of_le_of_lt hFitLin (ltU64 maxLineage rfl)
  have hDLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDepsLen (natBleTrueIff _ _ |>.mp rfl))
  have hDLen64 : deps.length < u64Mod := Nat.lt_of_le_of_lt hDepsLen (ltU64 maxInnerDeps rfl)
  have hSrcEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hAEnd
  have hLinBaseEnd : oPtr + offLineage + maxLineage * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offLineage + maxLineage * 8) govStateSize |>.mp rfl) oPtr) hSOut.1
  have hDstEnd : oPtr + offLineage + curLen * 8 + deps.length * 8 ≤ govMemPageBytes := by
    have hMul : curLen * 8 + deps.length * 8 = (curLen + deps.length) * 8 := (addMulSplit curLen deps.length 8).symm
    rw [Nat.add_assoc (oPtr + offLineage), hMul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hFitLin) _) hLinBaseEnd
  have hDisj : aPtr + offActDeps + deps.length * 8 ≤ oPtr + offLineage + curLen * 8 ∨
      oPtr + offLineage + curLen * 8 + deps.length * 8 ≤ aPtr + offActDeps :=
    match hDisjAO with
    | Or.inl hL => Or.inl (by
        have h1 : aPtr + offActDeps + deps.length * 8 ≤ aPtr + govActionSize := by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr
        exact Nat.le_trans h1 (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    | Or.inr hR => Or.inr (Nat.le_trans (by
        have hMul : curLen * 8 + deps.length * 8 = (curLen + deps.length) * 8 := (addMulSplit curLen deps.length 8).symm
        rw [Nat.add_assoc (oPtr + offLineage), hMul, Nat.add_assoc oPtr offLineage]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hFitLin) _) (natBleTrueIff _ _ |>.mp rfl)) oPtr)
        (Nat.le_trans hR (Nat.le_add_right _ _)))
  obtain ⟨ls1, hS10, _⟩ := listSetSomeOfLt ls 10 (.i64 curLen) (hLsLen ▸ natBltTrueIff.mp rfl)
  have hL1 : ls1.length = 11 := (listSetLength ls ls1 10 _ hS10).trans hLsLen
  obtain ⟨ls2, hS5, _⟩ := listSetSomeOfLt ls1 5 (.i32 curLen) (hL1 ▸ natBltTrueIff.mp rfl)
  have hL2 : ls2.length = 11 := (listSetLength ls1 ls2 5 _ hS5).trans hL1
  obtain ⟨ls3, hS4, _⟩ := listSetSomeOfLt ls2 4 (.i32 deps.length) (hL2 ▸ natBltTrueIff.mp rfl)
  have hL3 : ls3.length = 11 := (listSetLength ls2 ls3 4 _ hS4).trans hL2
  have hGetOther : ∀ idx, idx ≠ 4 → idx ≠ 5 → idx ≠ 10 → listGetOpt ls3 idx = listGetOpt ls idx := fun idx h4 h5 h10 =>
    (listGetOptSetNe ls2 ls3 4 idx _ hS4 h4).trans ((listGetOptSetNe ls1 ls2 5 idx _ hS5 h5).trans (listGetOptSetNe ls ls1 10 idx _ hS10 h10))
  have h1_1 := (listGetOptSetNe ls ls1 10 1 _ hS10 (by decide)).trans h1
  have h1_2 := (listGetOptSetNe ls1 ls2 5 1 _ hS5 (by decide)).trans h1_1
  have h1_3 := (hGetOther 1 (by decide) (by decide) (by decide)).trans h1
  have h2_3 := (hGetOther 2 (by decide) (by decide) (by decide)).trans h2
  have h4_3 := listGetOptSetSelf ls2 ls3 4 _ hS4
  have h5_3 := (listGetOptSetNe ls2 ls3 4 5 _ hS4 (by decide)).trans (listGetOptSetSelf ls1 ls2 5 _ hS5)
  have h10_3 := (listGetOptSetNe ls2 ls3 4 10 _ hS4 (by decide)).trans ((listGetOptSetNe ls1 ls2 5 10 _ hS5 (by decide)).trans (listGetOptSetSelf ls ls1 10 _ hS10))
  have hH := execGovHelpersReady
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    obtain ⟨_, m1, hCw, hPg1, hPre1, hPost1, hCop1⟩ :=
      execCopyWordsOk verifiedGovExecWasmModule f (aPtr + offActDeps) (oPtr + offLineage + curLen * 8) deps.length mem hSrcEnd hDstEnd hDisj hPages
        (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right hDepsLen 2) hFuel))
    have hNewApp : memHasNatList m1 (oPtr + offLineage + curLen * 8) deps := memHasNatListCopy hDeps hCop1
    have hOldKept : memHasNatList m1 (oPtr + offLineage) sOut.worldFront.lineageAncestry :=
      memHasNatListPreserves hPre1 (Nat.zero_le _) (by rw [hLinEq]; exact Nat.le_refl _) hOldLin
    have hJoined : memHasNatList m1 (oPtr + offLineage) (sOut.worldFront.lineageAncestry ++ deps) :=
      memHasNatListAppend hOldKept (by rw [hLinEq]; exact hNewApp)
    have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPages
    have hALen1 : loadU64LE m1 (aPtr + offActDepsLen) = some deps.length :=
      match hDisjAO with
      | Or.inl hL => loadU64LEPreserves hPre1 (Nat.zero_le _) (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDepsLen + 8) govActionSize |>.mp rfl) aPtr) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hDepsLenL
      | Or.inr hR => loadU64LEPreserves hPost1
          (by
            have hMul : curLen * 8 + deps.length * 8 = (curLen + deps.length) * 8 := (addMulSplit curLen deps.length 8).symm
            have hA : oPtr + offLineage + curLen * 8 + deps.length * 8 ≤ oPtr + govStateSize := by
              rw [Nat.add_assoc (oPtr + offLineage), hMul, Nat.add_assoc oPtr offLineage]
              exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hFitLin) _) (natBleTrueIff _ _ |>.mp rfl)) oPtr
            exact Nat.le_trans hA (Nat.le_trans hR (Nat.le_add_right _ _)))
          (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActDepsLen + 8) govActionSize |>.mp rfl) aPtr) hAEnd) hDepsLenL
    obtain ⟨mOut, hSt, hPgOut, hStore⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offLineageLen oPtr (curLen + deps.length) [] ls3 m1 hOP32
      (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) govStateSize |>.mp rfl) oPtr) hSOut.1) (memByteSizeGePage hPg1'))
    rw [i64MaskId hNewLen64] at hStore
    have hO2 := memPreservesOutsideOfStore hStore
    have hPreAll := memPreservesRangeTrans (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offLineageLen offLineage |>.mp rfl) oPtr) (Nat.le_add_right _ _))) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_refl _))
    have hMidAll := memPreservesRangeTrans
      (memPreservesRangeSub hPre1 (Nat.zero_le _) (Nat.le_add_right _ _))
      (memPreservesRangeSub hO2.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offLineage govStateSize |>.mp rfl) oPtr) hSOut.1))
    have hPostAll := memPreservesRangeTrans
      (memPreservesRangeSub hPost1 (by
        have hMul : curLen * 8 + deps.length * 8 = (curLen + deps.length) * 8 := (addMulSplit curLen deps.length 8).symm
        rw [Nat.add_assoc (oPtr + offLineage), hMul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 hFitLin) _) (Nat.le_refl _))
      (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) (offLineage + maxLineage * 8) |>.mp rfl) oPtr) (Nat.le_refl _))
    have hJoinedOut := memHasNatListPreserves hO2.2
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) offLineage |>.mp rfl) oPtr)
      (by
        rw [lengthAppend, hLinEq, addMulSplit, ← Nat.add_assoc]
        exact hDstEnd)
      hJoined
    have hNewLenEq : (sOut.worldFront.lineageAncestry ++ deps).length = curLen + deps.length := by rw [lengthAppend, hLinEq]
    have hSOut' := memHasGovStateSetLineage hSOut (hNewLenEq ▸ hFitLin)
      (by rw [loadU64LEStoreU64LESelf hStore, i64MaskId hNewLen64, ← hNewLenEq]) hJoinedOut hPreAll hMidAll hPostAll
    refine ⟨ls3, mOut, ?_, hPgOut.trans hPg1, hSOut',
      memPreservesRangeSub hPreAll (Nat.le_refl 0) (Nat.le_add_right _ _),
      memPreservesRangeSub hPostAll (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineage + maxLineage * 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _),
      hGetOther, h4_3, hL3⟩
    have hEq : wasmAppendLineageFromActDeps =
        [.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++ ([.localSet 5] ++
        ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++ ([.localSet 4] ++
        ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
        ([.localGet 2] ++ ([.i32Const offLineage] ++ ([.i32Add] ++
        ([.localGet 5] ++ ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++
        ([.localGet 4] ++ ([.call fnIdxCopyWords] ++
        ([.localGet 2] ++ ([.localGet 10] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++
        ([.i64Add] ++ [.i64Store offLineageLen]))))))))))))))))))))))))) := rfl
    have hMul32 : curLen * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right 8 hCurLenLe) (natBleTrueIff _ _ |>.mp rfl))
    have hBase32 : oPtr + offLineage < u32Mod := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hLinBaseEnd)
    rw [hEq]
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr curLen _ _ _ hSP32 hLinLenL]; dsimp only
    rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curLen) [] ls ls1 mem hS10]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curLen _ _ _ hCurLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 5 (.i32 curLen) [] ls1 ls2 mem hS5]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1_2]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
    rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDLen32]; dsimp only
    rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 4 (.i32 deps.length) [] ls2 ls3 mem hS4]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1_3]; dsimp only
    rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hSrcEnd))]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
    rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offLineage _ (constLtU32 offLineage rfl)]; dsimp only
    rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offLineage _ _ _ hOP32 (constLtU32 offLineage rfl) hBase32]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
    rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 8 _ (constLtU32 8 rfl)]; dsimp only
    rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curLen 8 _ _ _ hCurLen32 (constLtU32 8 rfl) hMul32]; dsimp only
    rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) (oPtr + offLineage) (curLen * 8) _ _ _ hBase32 hMul32 (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDstEnd))]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 4 _ h4_3]; dsimp only
    rw [execInstrsAppend, execCallVoid_3i hH.1 rfl rfl rfl f _ _ _ _ ls3 mem m1 ⟨_, Or.inl hCw⟩]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_3]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1_3]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hALen1]; dsimp only
    rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curLen deps.length]; dsimp only
    rw [i64MaskId hCurLen64, i64MaskId hDLen64, i64MaskId hNewLen64]
    exact hSt

private theorem execAppendPairOk (fuel sPtr oPtr offArr offLen maxCap uid rid : Nat)
    (xs : List (Nat × Nat)) (ls : List WVal) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hSP32 : sPtr < u32Mod)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hArrFit : offArr + maxCap * pairEntrySize ≤ govStateSize)
    (hLenFit : offLen + 8 ≤ offArr)
    (hCapFit : xs.length < maxCap)
    (hCap32 : maxCap < u32Mod)
    (hCapMul32 : maxCap * pairEntrySize < u32Mod)
    (hCap64 : maxCap < u64Mod)
    (hUid64 : uid < u64Mod) (hRid64 : rid < u64Mod)
    (hLenL : loadU64LE mem (sPtr + offLen) = some xs.length)
    (hList : memHasPairList mem (oPtr + offArr) xs)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (h2 : listGetOpt ls 2 = some (.i32 oPtr))
    (h7 : listGetOpt ls 7 = some (.i64 uid))
    (h8 : listGetOpt ls 8 = some (.i64 rid))
    (hLsLen : ls.length = 11) :
    ∃ ls' memOut,
      execInstrs verifiedGovExecWasmModule fuel { stack := [], locals := ls, mem := mem }
        [ .localGet 2, .i32Const offArr, .i32Add,
          .localGet 0, .i64Load offLen, .localTee 10, .i32WrapI64,
          .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
          .localGet 7, .i64Store 0,
          .localGet 5, .localGet 8, .i64Store 8,
          .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offLen ] =
        .normal { stack := [], locals := ls', mem := memOut } ∧
      memOut.pages = mem.pages ∧
      loadU64LE memOut (oPtr + offLen) = some (xs ++ [(uid, rid)]).length ∧
      memHasPairList memOut (oPtr + offArr) (xs ++ [(uid, rid)]) ∧
      memPreservesRange mem memOut 0 (oPtr + offLen) ∧
      memPreservesRange mem memOut (oPtr + offLen + 8) (oPtr + offArr) ∧
      memPreservesRange mem memOut (oPtr + offArr + maxCap * pairEntrySize) govMemPageBytes ∧
      (∀ idx, idx ≠ 5 → idx ≠ 10 → listGetOpt ls' idx = listGetOpt ls idx) ∧
      ls'.length = 11 := by
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hBaseEnd : oPtr + offArr + maxCap * pairEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hArrFit oPtr) hOEnd
  have hBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hBaseEnd)
  have hLen32 : xs.length < u32Mod := Nat.lt_trans hCapFit hCap32
  have hLen64 : xs.length < u64Mod := Nat.lt_trans hCapFit hCap64
  have hLen1_64 : xs.length + 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hCapFit) hCap64
  have hMul32 : xs.length * pairEntrySize < u32Mod := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right pairEntrySize (Nat.le_of_lt hCapFit)) hCapMul32
  have hEntryEnd : oPtr + offArr + xs.length * pairEntrySize + pairEntrySize ≤ oPtr + offArr + maxCap * pairEntrySize := by
    have hStep : xs.length * pairEntrySize + pairEntrySize = (xs.length + 1) * pairEntrySize := by rw [addMulSplit, Nat.one_mul]
    rw [Nat.add_assoc, hStep]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize (Nat.succ_le_of_lt hCapFit)) _
  have hEntryEndPg : oPtr + offArr + xs.length * pairEntrySize + pairEntrySize ≤ govMemPageBytes := Nat.le_trans hEntryEnd hBaseEnd
  have hEntry32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hEntryEndPg)
  let ePtr := oPtr + offArr + xs.length * pairEntrySize
  obtain ⟨ls1, hS10, _⟩ := listSetSomeOfLt ls 10 (.i64 xs.length) (hLsLen ▸ natBltTrueIff.mp rfl)
  have hL1 : ls1.length = 11 := (listSetLength ls ls1 10 _ hS10).trans hLsLen
  obtain ⟨ls2, hS5, _⟩ := listSetSomeOfLt ls1 5 (.i32 ePtr) (hL1 ▸ natBltTrueIff.mp rfl)
  have hL2 : ls2.length = 11 := (listSetLength ls1 ls2 5 _ hS5).trans hL1
  have hGetO : ∀ idx, idx ≠ 5 → idx ≠ 10 → listGetOpt ls2 idx = listGetOpt ls idx := fun idx h5 h10 =>
    (listGetOptSetNe ls1 ls2 5 idx _ hS5 h5).trans (listGetOptSetNe ls ls1 10 idx _ hS10 h10)
  have h2_2 := (hGetO 2 (by decide) (by decide)).trans h2
  have h7_2 := (hGetO 7 (by decide) (by decide)).trans h7
  have h8_2 := (hGetO 8 (by decide) (by decide)).trans h8
  have h5_2 := listGetOptSetSelf ls1 ls2 5 _ hS5
  have h10_2 := (listGetOptSetNe ls1 ls2 5 10 _ hS5 (by decide)).trans (listGetOptSetSelf ls ls1 10 _ hS10)
  obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule fuel 0 ePtr uid [] ls2 mem hEntry32
    (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (0 + 8) pairEntrySize |>.mp rfl) ePtr) hEntryEndPg) (memByteSizeGePage hPages))
  rw [Nat.add_zero, i64MaskId hUid64] at hStore1
  have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPages
  obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule fuel 8 ePtr rid [] ls2 m1 hEntry32
    (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (8 + 8) pairEntrySize |>.mp rfl) ePtr) hEntryEndPg) (memByteSizeGePage hPg1'))
  rw [i64MaskId hRid64] at hStore2
  have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
  have hLenEnd : oPtr + offLen + 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hLenFit (Nat.le_trans (Nat.le_add_right offArr _) hArrFit)) oPtr) hOEnd
  obtain ⟨mOut, hSt3, hPg3, hStore3⟩ := execI64StoreAt verifiedGovExecWasmModule fuel offLen oPtr (xs.length + 1) [] ls2 m2 hOP32
    (Nat.le_trans hLenEnd (memByteSizeGePage hPg2'))
  rw [i64MaskId hLen1_64] at hStore3
  have hO1 := memPreservesOutsideOfStore hStore1
  have hO2 := memPreservesOutsideOfStore hStore2
  have hO3 := memPreservesOutsideOfStore hStore3
  have hLenArr : oPtr + offLen + 8 ≤ oPtr + offArr := by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLenFit oPtr
  have hLenE : oPtr + offLen + 8 ≤ ePtr := Nat.le_trans hLenArr (Nat.le_add_right _ _)
  have hOldKept : memHasPairList mOut (oPtr + offArr) xs :=
    memHasPairListPreserves
      (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.zero_le _) (Nat.le_refl _))
        (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.zero_le _) (Nat.le_add_right _ _))
          (memPreservesRangeSub hO3.2 hLenArr (Nat.le_trans (Nat.le_add_right ePtr pairEntrySize) hEntryEndPg))))
      (Nat.le_refl _) (Nat.le_refl _) hList
  have hP1 : loadU64LE mOut ePtr = some uid :=
    loadU64LEPreserves
      (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.zero_le _) (Nat.le_refl (ePtr + 8)))
        (memPreservesRangeSub hO3.2 hLenE (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 pairEntrySize |>.mp rfl) ePtr) hEntryEndPg)))
      (Nat.le_refl _) (Nat.le_refl _) (by rw [loadU64LEStoreU64LESelf hStore1, i64MaskId hUid64])
  have hP2 : loadU64LE mOut (ePtr + 8) = some rid :=
    loadU64LEPreserves (memPreservesRangeSub hO3.2 (Nat.le_trans hLenE (Nat.le_add_right ePtr 8)) (Nat.le_refl _))
      (Nat.le_refl _) (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (8 + 8) pairEntrySize |>.mp rfl) ePtr) hEntryEndPg) (by rw [loadU64LEStoreU64LESelf hStore2, i64MaskId hRid64])
  have hJoined : memHasPairList mOut (oPtr + offArr) (xs ++ [(uid, rid)]) :=
    memHasPairListAppend hOldKept ⟨hP1, hP2, trivial⟩
  have hLenEq : (xs ++ [(uid, rid)]).length = xs.length + 1 := by rw [lengthAppend]; rfl
  refine ⟨ls2, mOut, ?_, hPg3.trans (hPg2.trans hPg1),
    by rw [loadU64LEStoreU64LESelf hStore3, i64MaskId hLen1_64, ← hLenEq],
    hJoined,
    memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) hLenE))
      (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hLenE (Nat.le_add_right _ _)))) hO3.1),
    memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.zero_le _) (Nat.le_add_right _ _))
      (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.zero_le _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (memPreservesRangeSub hO3.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hArrFit) oPtr) hOEnd))),
    memPreservesRangeTrans (memPreservesRangeSub hO1.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 pairEntrySize |>.mp rfl) ePtr) hEntryEnd) (Nat.le_refl _))
      (memPreservesRangeTrans (memPreservesRangeSub hO2.2 hEntryEnd (Nat.le_refl _))
        (memPreservesRangeSub hO3.2 (Nat.le_trans hLenArr (Nat.le_add_right _ _)) (Nat.le_refl _))),
    hGetO, hL2⟩
  rw [show ([ .localGet 2, .i32Const offArr, .i32Add,
      .localGet 0, .i64Load offLen, .localTee 10, .i32WrapI64,
      .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
      .localGet 7, .i64Store 0,
      .localGet 5, .localGet 8, .i64Store 8,
      .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offLen ] : List WInstr) =
    [.localGet 2] ++ ([.i32Const offArr] ++ ([.i32Add] ++
    ([.localGet 0] ++ ([.i64Load offLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
    ([.i32Const pairEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
    ([.localGet 7] ++ ([.i64Store 0] ++
    ([.localGet 5] ++ ([.localGet 8] ++ ([.i64Store 8] ++
    ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ [.i64Store offLen]))))))))))))))))))) from rfl]
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ h2]; dsimp only
  rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule fuel offArr _ (ltU32OfLeGovPage (Nat.le_trans (Nat.le_trans (Nat.le_add_right offArr _) hArrFit) (Nat.le_trans (Nat.le_add_left _ oPtr) hOEnd)))]; dsimp only
  rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule fuel oPtr offArr _ _ _ hOP32 (ltU32OfLeGovPage (Nat.le_trans (Nat.le_trans (Nat.le_add_right offArr _) hArrFit) (Nat.le_trans (Nat.le_add_left _ oPtr) hOEnd))) hBase32]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offLen sPtr xs.length _ _ _ hSP32 hLenL]; dsimp only
  rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule fuel 10 (.i64 xs.length) _ ls ls1 mem hS10]; dsimp only
  rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule fuel xs.length _ _ _ hLen32]; dsimp only
  rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule fuel pairEntrySize _ (constLtU32 pairEntrySize rfl)]; dsimp only
  rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule fuel xs.length pairEntrySize _ _ _ hLen32 (constLtU32 pairEntrySize rfl) hMul32]; dsimp only
  rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule fuel (oPtr + offArr) (xs.length * pairEntrySize) _ _ _ hBase32 hMul32 hEntry32]; dsimp only
  rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule fuel 5 (.i32 ePtr) [] ls1 ls2 mem hS5]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 7 _ h7_2]; dsimp only
  rw [execInstrsAppend, hSt1]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 5 _ h5_2]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 8 _ h8_2]; dsimp only
  rw [execInstrsAppend, hSt2]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 2 _ h2_2]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 10 _ h10_2]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule fuel xs.length 1]; dsimp only
  rw [i64MaskId hLen64, i64MaskId (ltU64 1 rfl), i64MaskId hLen1_64]
  exact hSt3

private theorem execAct10Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (uid rid : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.lateRefute uid rid))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.lateRefute uid rid)) :
    match govStepExec s (.lateRefute uid rid) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 10,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct10 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none => True := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hUid64 := loadU64LELt hA.2.2.1; have hRid64 := loadU64LELt hA.2.2.2
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hTaintLenL : loadU64LE mem (sPtr + offTaintLen) = some s.worldFront.taintSet.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hAuditLenL : loadU64LE mem (sPtr + offAuditLen) = some s.auditDebts.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 10, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 10, .i32 0, .i32 0, .i32 0, .i64 uid, .i64 rid, .i64 0, .i64 0]
  obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
    execCopyStateOk verifiedGovExecWasmModule fuel sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
      (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls0 rfl rfl
  have hACp := memHasGovStatePreservesAction hA hDisjAO hPreCp hPostCp
  have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
  have hSCpTLenS : loadU64LE mCp (sPtr + offTaintLen) = some s.worldFront.taintSet.length :=
    loadU64LEPreserves (match hDisjSO with
      | Or.inl hL => memPreservesRangeSub hPreCp (Nat.zero_le _) hL
      | Or.inr hR => memPreservesRangeSub hPostCp hR hS.1)
      (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hTaintLenL
  have hSCpT : memHasPairList mCp (oPtr + offTaint) s.worldFront.taintSet := by rcases hSCp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  obtain ⟨ls2, m1, hAppT, hPg1, hTLen1, hTList1, hPre1, hMid1, hPost1, hGet1, hL1⟩ :=
    execAppendPairOk fuel sPtr oPtr offTaint offTaintLen maxTaints uid rid s.worldFront.taintSet ls1 mCp
      hPgCp' hSP32 hOEnd (natBleTrueIff _ _ |>.mp rfl) (natBleTrueIff _ _ |>.mp rfl) hNoOv.1
      (ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)) (ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxTaints rfl)
      hUid64 hRid64 hSCpTLenS hSCpT rfl rfl rfl rfl rfl
  have hS1 := memHasGovStateSetTaint hSCp (by rw [lengthAppend]; exact Nat.succ_le_of_lt hNoOv.1) hTLen1 hTList1 hPre1 hMid1 hPost1
  have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
  have hS1ALenS : loadU64LE m1 (sPtr + offAuditLen) = some s.auditDebts.length :=
    loadU64LEPreserves (match hDisjSO with
      | Or.inl hL => memPreservesRangeSub (memPreservesRangeTrans hPreCp (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_add_right _ _))) (Nat.zero_le _) hL
      | Or.inr hR => memPreservesRangeSub (memPreservesRangeTrans hPostCp (memPreservesRangeSub hPost1 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offTaint + maxTaints * pairEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))) hR hS.1)
      (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hAuditLenL
  have hS1A : memHasPairList m1 (oPtr + offAudit) s.auditDebts := by rcases hS1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  obtain ⟨ls3, m2, hAppA, hPg2, hALen2, hAList2, hPre2, hMid2, hPost2, hGet2, _⟩ :=
    execAppendPairOk fuel sPtr oPtr offAudit offAuditLen maxAudits uid rid s.auditDebts ls2 m1
      hPg1' hSP32 hOEnd (natBleTrueIff _ _ |>.mp rfl) (natBleTrueIff _ _ |>.mp rfl) hNoOv.2.1
      (ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)) (ltU32OfLeGovPage (natBleTrueIff _ _ |>.mp rfl)) (ltU64 maxAudits rfl)
      hUid64 hRid64 hS1ALenS hS1A ((hGet1 0 (by decide) (by decide)).trans rfl) ((hGet1 2 (by decide) (by decide)).trans rfl) ((hGet1 7 (by decide) (by decide)).trans rfl) ((hGet1 8 (by decide) (by decide)).trans rfl) hL1
  have hS2 := memHasGovStateSetAudit hS1 (by rw [lengthAppend]; exact Nat.succ_le_of_lt hNoOv.2.1) hALen2 hAList2 hPre2 hMid2 hPost2
  have hPreAll2 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hPre1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hPre2 (Nat.le_refl 0) (Nat.le_add_right _ _)))
  have hPostAll2 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hPost1 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offTaint + maxTaints * pairEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
    (memPreservesRangeSub hPost2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAudit + maxAudits * pairEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
  have hSrc2 : memPreservesRange mem m2 sPtr (sPtr + govStateSize) :=
    match hDisjSO with
    | Or.inl hL => memPreservesRangeSub hPreAll2 (Nat.zero_le _) hL
    | Or.inr hR => memPreservesRangeSub hPostAll2 hR hS.1
  have hSeqL2 : loadU64LE m2 (sPtr + offSeq) = some s.seq :=
    loadU64LEPreserves hSrc2 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
  have h0_3 := (hGet2 0 (by decide) (by decide)).trans ((hGet1 0 (by decide) (by decide)).trans rfl)
  have h2_3 := (hGet2 2 (by decide) (by decide)).trans ((hGet1 2 (by decide) (by decide)).trans rfl)
  obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
    execBumpSeqRet1Ok verifiedGovExecWasmModule fuel sPtr oPtr s.seq ls3 m2 (hPg2.symm ▸ hPg1') h0_3 h2_3 hSP32 hOP32 hOEnd hSeqL2 hNoOv.2.2
  have hO3 := memPreservesOutsideOfStore hStoreSeq
  dsimp only [govStepExec]
  refine ⟨mOut, ls3, ?_, hPgOut.trans (hPg2.trans (hPg1.trans hPgCp)), memHasGovStateSetSeq hS2 hStoreSeq hNoOv.2.2,
    memPreservesRangeTrans hPreAll2 (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
    memPreservesRangeTrans hPostAll2 (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
  have hEq : wasmAct10 =
      [.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Const maxTaints] ++ ([.i64GeU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
      ([.localGet 0] ++ ([.i64Load offAuditLen] ++ ([.i64Const maxAudits] ++ ([.i64GeU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
      (wasmSeqOverflowCheck ++ (wasmCopyState ++
      ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
      ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.localSet 8] ++
      ([ .localGet 2, .i32Const offTaint, .i32Add,
         .localGet 0, .i64Load offTaintLen, .localTee 10, .i32WrapI64,
         .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
         .localGet 7, .i64Store 0,
         .localGet 5, .localGet 8, .i64Store 8,
         .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offTaintLen ] ++
      ([ .localGet 2, .i32Const offAudit, .i32Add,
         .localGet 0, .i64Load offAuditLen, .localTee 10, .i32WrapI64,
         .i32Const pairEntrySize, .i32Mul, .i32Add, .localTee 5,
         .localGet 7, .i64Store 0,
         .localGet 5, .localGet 8, .i64Store 8,
         .localGet 2, .localGet 10, .i64Const 1, .i64Add, .i64Store offAuditLen ] ++
      (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))))))))))) := rfl
  rw [hEq]
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offTaintLen sPtr s.worldFront.taintSet.length _ _ _ hSP32 hTaintLenL]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel maxTaints _ (ltU64 maxTaints rfl)]; dsimp only
  rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule fuel s.worldFront.taintSet.length maxTaints [] ls0 mem (loadU64LELt hTaintLenL) (ltU64 maxTaints rfl)]; dsimp only
  rw [show Nat.ble maxTaints s.worldFront.taintSet.length = false from by cases h : Nat.ble maxTaints s.worldFront.taintSet.length with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hNoOv.1)]
  rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offAuditLen sPtr s.auditDebts.length _ _ _ hSP32 hAuditLenL]; dsimp only
  rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel maxAudits _ (ltU64 maxAudits rfl)]; dsimp only
  rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule fuel s.auditDebts.length maxAudits [] ls0 mem (loadU64LELt hAuditLenL) (ltU64 maxAudits rfl)]; dsimp only
  rw [show Nat.ble maxAudits s.auditDebts.length = false from by cases h : Nat.ble maxAudits s.auditDebts.length with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hNoOv.2.1)]
  rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule fuel false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
  rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule fuel sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv.2.2]; dsimp only
  rw [execInstrsAppend, hCp]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 1 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offActArg0 aPtr uid _ _ _ hAP32 hACp.2.2.1]; dsimp only
  rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule fuel 7 (.i64 uid) [] ls0 _ mCp rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 1 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offActArg1 aPtr rid _ _ _ hAP32 hACp.2.2.2]; dsimp only
  rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule fuel 8 (.i64 rid) [] _ ls1 mCp rfl]; dsimp only
  rw [execInstrsAppend, hAppT]; dsimp only
  rw [execInstrsAppend, hAppA]; dsimp only
  exact hBump

private theorem execAct9Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (aid : Nat) (deps : List Nat) (hc pa : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.resolveUncertain aid deps hc pa))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.resolveUncertain aid deps hc pa)) :
    match govStepExec s (.resolveUncertain aid deps hc pa) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 9,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct9 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 9,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct9 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hAid64 := loadU64LELt hA.2.2.2.1
  have hDepsLen := hA.2.2.1
  have hDepsLenL := hA.2.2.2.2.2.2.1
  have hDeps := hA.2.2.2.2.2.2.2
  have hDepsLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDepsLen (natBleTrueIff _ _ |>.mp rfl))
  have hDepsLen64 : deps.length < u64Mod := Nat.lt_of_le_of_lt hDepsLen (ltU64 maxInnerDeps rfl)
  have hDepsEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hAtL : loadU64LE mem (sPtr + offAvailTag) = some (availTag s.worldFront.availability) := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hAaL : loadU64LE mem (sPtr + offAvailAid) = some (availAid s.worldFront.availability) := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some s.worldFront.lineageAncestry.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLe : s.worldFront.lineageAncestry.length ≤ maxLineage := by rcases hS with ⟨_, _, h, _⟩; exact h
  have hPendLe : s.pending.length ≤ maxPending := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hAt64 := loadU64LELt hAtL; have hAa64 := loadU64LELt hAaL; have hLin64 := loadU64LELt hLinLenL
  have hUncEq : (natEq (availTag s.worldFront.availability) 3 && natEq (availAid s.worldFront.availability) aid) = isUncertainBy aid s.worldFront.availability := by
    cases s.worldFront.availability with
    | uncertain x => dsimp only [availTag, availAid, isUncertainBy]; rw [natEqRefl]; exact natEqBoolToStd x aid
    | _ => rfl
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 9, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 9, .i32 0, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hMI := execHasMatchingIndeterminateOk verifiedGovExecWasmModule f sPtr aid (aPtr + offActDeps) s deps mem
      govHelpersReady hS hAid64 hDepsEnd hDeps
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hPendLe maxInnerDeps) 3) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxPending + maxInnerDeps + 3 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
    have hHcChk : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
          .ifElse .empty
            [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
              .i64Const maxLineage, .i64GtU,
              .ifElse .empty [.i64Const 0, .ret] [] ]
            [] ] = .normal { stack := [], locals := ls0, mem := mem } := by
      rw [show ([ .localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
          .ifElse .empty [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
            .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] [] ] : List WInstr) =
        [.localGet 1] ++ ([.i64Load offActArg1] ++ ([.i64Const 1] ++ ([.i64Eq] ++
        [.ifElse .empty [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
          .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] []]))) from rfl]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr (boolToU64 hc) _ _ _ hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (boolToU64 hc) 1 [] ls0 mem (Nat.lt_of_le_of_lt (boolToU64Le1 hc) (ltU64 1 rfl)) (ltU64 1 rfl)]; dsimp only
      rw [natEqOneCond]
      cases hc with
      | false => dsimp only [cond]; rw [execIfElseFalse verifiedGovExecWasmModule (f + 1) 0 [] ls0 mem .empty _ [] rfl]; rfl
      | true =>
        have hFit := hNoOv.1 rfl
        have hSum64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod := Nat.lt_of_le_of_lt hFit (ltU64 maxLineage rfl)
        dsimp only [cond]
        rw [execIfElseTrue verifiedGovExecWasmModule (f + 1) 1 [] ls0 mem .empty _ [] (by decide)]
        rw [show ([ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
            .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
          [.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++
          ([.i64Add] ++ ([.i64Const maxLineage] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) from rfl]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr _ _ _ _ hSP32 hLinLenL]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
        rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) s.worldFront.lineageAncestry.length deps.length]; dsimp only
        rw [i64MaskId hLin64, i64MaskId hDepsLen64, i64MaskId hSum64]
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxLineage _ (ltU64 maxLineage rfl)]; dsimp only
        rw [execInstrsAppend, execI64GtU verifiedGovExecWasmModule (f + 1) _ maxLineage [] ls0 mem hSum64 (ltU64 maxLineage rfl)]; dsimp only
        rw [bltFalseOfLe hFit, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; rfl
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct9 =
        match !pa with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false =>
          match !(isUncertainBy aid s.worldFront.availability) with
          | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
          | false =>
            match !(hasMatchingIndeterminate aid s.stageEpoch deps s.pending) with
            | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
            | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
                (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
                ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
                ([.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
                  .ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) []] ++
                ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
                (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))) := by
      have hEq : wasmAct9 =
          wasmCheckActionArgBool offActArg1 ++ (wasmCheckActionArgBool offActArg2 ++ (wasmCheckActionDepsLen ++
          ([ .localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
             .ifElse .empty [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
               .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] [] ] ++
          (wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 1] ++ ([.i64Load offActArg2] ++ ([.i64Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offAvailTag] ++ ([.i64Const 3] ++ ([.i64Eq] ++
          ([.localGet 0] ++ ([.i64Load offAvailAid] ++ ([.localGet 7] ++ ([.i64Eq] ++ ([.i32And] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++ ([.call fnIdxHasMatchingIndeterminate] ++
          ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++ ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
          ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
          ([.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
            .ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) []] ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
          (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))))))))))))))) := rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg1 hc ls0 mem rfl hAP32 hA.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg2 pa ls0 mem rfl hAP32 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr deps ls0 mem rfl hAP32 hDepsLen hDepsLenL]; dsimp only
      rw [execInstrsAppend, hHcChk]; dsimp only
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv.2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg2 aPtr (boolToU64 pa) _ _ _ hAP32 hA.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule (f + 1) (boolToU64 pa) [] ls1 mem (Nat.lt_of_le_of_lt (boolToU64Le1 pa) (ltU64 1 rfl))]; dsimp only
      rw [natEqZeroBoolToU64]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!pa) 2 [] ls1 mem (ltU64 2 rfl)]
      cases pa with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailTag sPtr (availTag s.worldFront.availability) _ _ _ hSP32 hAtL]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 3 _ (ltU64 3 rfl)]; dsimp only
        rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availTag s.worldFront.availability) 3 [] ls1 mem hAt64 (ltU64 3 rfl)]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offAvailAid sPtr (availAid s.worldFront.availability) _ _ _ hSP32 hAaL]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule (f + 1) (availAid s.worldFront.availability) aid _ ls1 mem hAa64 hAid64]; dsimp only
        rw [execInstrsAppend, execI32AndBool verifiedGovExecWasmModule (f + 1) _ _ [] ls1 mem]; dsimp only
        rw [hUncEq]
        rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (isUncertainBy aid s.worldFront.availability) [] ls1 mem]; dsimp only
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(isUncertainBy aid s.worldFront.availability)) 2 [] ls1 mem (ltU64 2 rfl)]
        cases isUncertainBy aid s.worldFront.availability with
        | false => rfl
        | true =>
          dsimp only [Bool.not, cond]
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd))]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
          rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDepsLen32]; dsimp only
          rw [execInstrsAppend, execCallI32_i_l_2i hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ _ ls1 mem mem _ hMI]; dsimp only
          rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (hasMatchingIndeterminate aid s.stageEpoch deps s.pending) [] ls1 mem]; dsimp only
          rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(hasMatchingIndeterminate aid s.stageEpoch deps s.pending)) 2 [] ls1 mem (ltU64 2 rfl)]
          cases hasMatchingIndeterminate aid s.stageEpoch deps s.pending <;> rfl
    dsimp only [govStepExec]
    cases pa with
    | false => exact ⟨ls1, by rw [hPre]; rfl⟩
    | true =>
      cases hUn : isUncertainBy aid s.worldFront.availability with
      | false => exact ⟨ls1, by rw [hPre, hUn]; rfl⟩
      | true =>
        cases hMi : hasMatchingIndeterminate aid s.stageEpoch deps s.pending with
        | false => exact ⟨ls1, by rw [hPre, hUn, hMi]; rfl⟩
        | true =>
          dsimp only [Bool.and, cond]
          obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
            execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
              (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
          have hACp := memHasGovStatePreservesAction hA hDisjAO hPreCp hPostCp
          have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
          obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 0 [] ls1 mCp hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
          rw [i64MaskId (ltU64 0 rfl)] at hStore1
          have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
          obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr 0 [] ls1 m1 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
          rw [i64MaskId (ltU64 0 rfl)] at hStore2
          have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .free) (ltU64 0 rfl) (ltU64 0 rfl)
          have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
          have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
          have hPre2 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))
          have hPost2 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
            (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
          have hA2 := memHasGovStatePreservesAction hA hDisjAO hPre2 hPost2
          have hSrc2 : memPreservesRange mem m2 sPtr (sPtr + govStateSize) :=
            match hDisjSO with
            | Or.inl hL => memPreservesRangeSub hPre2 (Nat.zero_le _) hL
            | Or.inr hR => memPreservesRangeSub hPost2 hR hS.1
          have hSSrc2 : memHasGovState m2 sPtr s := memHasGovStatePreserves hSrc2 (Nat.le_refl _) (Nat.le_refl _) hS
          have hBranch : ∃ lsB mB,
              execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := m2 }
                [.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
                 .ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) []] =
                .normal { stack := [], locals := lsB, mem := mB } ∧
              mB.pages = m2.pages ∧
              memHasGovState mB oPtr
                { s with worldFront := { s.worldFront with
                    availability := .free
                    activeDeps := if hc then deps else s.worldFront.activeDeps
                    lineageAncestry := if hc then s.worldFront.lineageAncestry ++ deps else s.worldFront.lineageAncestry } } ∧
              memPreservesRange m2 mB 0 oPtr ∧
              memPreservesRange m2 mB (oPtr + govStateSize) govMemPageBytes ∧
              listGetOpt lsB 0 = some (.i32 sPtr) ∧
              listGetOpt lsB 2 = some (.i32 oPtr) ∧
              listGetOpt lsB 7 = some (.i64 aid) := by
            have hHdr : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := m2 }
                [.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq] =
                .normal { stack := [.i32 (cond hc 1 0)], locals := ls1, mem := m2 } := by
              rw [show ([.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq] : List WInstr) =
                [.localGet 1] ++ ([.i64Load offActArg1] ++ ([.i64Const 1] ++ [.i64Eq])) from rfl]
              rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
              rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr (boolToU64 hc) _ _ _ hAP32 hA2.2.2.2.2.1]; dsimp only
              rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
              rw [execI64Eq verifiedGovExecWasmModule (f + 1) (boolToU64 hc) 1 [] ls1 m2 (Nat.lt_of_le_of_lt (boolToU64Le1 hc) (ltU64 1 rfl)) (ltU64 1 rfl)]
              rw [natEqOneCond]
            rw [show ([.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq,
                .ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) []] : List WInstr) =
              [.localGet 1, .i64Load offActArg1, .i64Const 1, .i64Eq] ++
              [.ifElse .empty (wasmReplaceActiveDepsFromAct ++ wasmAppendLineageFromActDeps) []] from rfl]
            rw [execInstrsAppend, hHdr]; dsimp only
            cases hc with
            | false =>
              refine ⟨ls1, m2, by dsimp only [cond]; rw [execIfElseFalse verifiedGovExecWasmModule (f + 1) 0 [] ls1 m2 .empty _ [] rfl]; rfl,
                rfl, hS2, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, rfl, rfl, rfl⟩
            | true =>
              obtain ⟨lsR, mR, hRep, hPgR, hSR, hPreR, hPostR, hGetR, hLenR⟩ :=
                execReplaceActiveDepsFromActOk (f + 1) sPtr aPtr oPtr _ deps ls1 m2 hPg2' hS2 hA2.1 hDisjAO hDepsLen hA2.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.2
                  (Nat.le_trans (natBleTrueIff (maxInnerDeps + 2) govStepExecFuelBound |>.mp rfl) hFuel) rfl rfl rfl
              have hPgR' : 1 ≤ mR.pages := hPgR.symm ▸ hPg2'
              have hAR := memHasGovStatePreservesAction hA2 hDisjAO hPreR hPostR
              have hSSrcR := memHasGovStatePreserves (match hDisjSO with
                | Or.inl hL => memPreservesRangeSub hPreR (Nat.zero_le _) hL
                | Or.inr hR => memPreservesRangeSub hPostR hR hS.1) (Nat.le_refl _) (Nat.le_refl _) hSSrc2
              obtain ⟨lsL, mL, hApp, hPgL, hSL, hPreL, hPostL, hGetL, _, _⟩ :=
                execAppendLineageFromActDepsOk (f + 1) sPtr aPtr oPtr s _ deps lsR mR hPgR' hSSrcR hSR rfl hAR.1 hDisjAO hDepsLen (hNoOv.1 rfl) hAR.2.2.2.2.2.2.1 hAR.2.2.2.2.2.2.2
                  (Nat.le_trans (natBleTrueIff (maxInnerDeps + 2) govStepExecFuelBound |>.mp rfl) hFuel)
                  ((hGetR 0 (by decide)).trans rfl) ((hGetR 1 (by decide)).trans rfl) ((hGetR 2 (by decide)).trans rfl) hLenR
              refine ⟨lsL, mL, ?_, hPgL.trans hPgR, hSL, memPreservesRangeTrans hPreR hPreL, memPreservesRangeTrans hPostR hPostL,
                (hGetL 0 (by decide) (by decide) (by decide)).trans ((hGetR 0 (by decide)).trans rfl),
                (hGetL 2 (by decide) (by decide) (by decide)).trans ((hGetR 2 (by decide)).trans rfl),
                (hGetL 7 (by decide) (by decide) (by decide)).trans ((hGetR 7 (by decide)).trans rfl)⟩
              dsimp only [cond]
              rw [execIfElseTrue verifiedGovExecWasmModule (f + 1) 1 [] ls1 m2 .empty _ [] (by decide)]
              rw [execInstrsAppend, hRep]; dsimp only
              rw [hApp]; rfl
          obtain ⟨lsB, mB, hBrExec, hPgB, hSB, hPreB, hPostB, h0B, h2B, h7B⟩ := hBranch
          have hPgB' : 1 ≤ mB.pages := hPgB.symm ▸ hPg2'
          have hPendLenB : loadU64LE mB (oPtr + offPendingLen) = some s.pending.length := by rcases hSB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
          have hPendB : memHasPendingList mB (oPtr + offPending) s.pending := by rcases hSB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact h
          obtain ⟨m3, hDr, hPg3, hNewLen, hNewP, hPre3, hMid3, hPost3⟩ :=
            execDropAttemptCleanOk verifiedGovExecWasmModule f oPtr aid s.pending mB govHelpersReady hPgB' hOEnd hAid64 hPendLe hPendLenB hPendB
              (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
          have hDropLen : (dropAttempt aid s.pending).length ≤ maxPending := by
            have hLe : ∀ ps : List PendingAttempt, (dropAttempt aid ps).length ≤ ps.length := by
              intro ps; induction ps with
              | nil => exact Nat.le_refl 0
              | cons p ps ih =>
                dsimp only [dropAttempt]
                cases hB : Nat.beq p.attemptId aid with
                | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; exact Nat.succ_le_succ ih
                | true => rw [if_pos rfl]; exact Nat.le_succ ps.length
            exact Nat.le_trans (hLe s.pending) hPendLe
          have hS3 := memHasGovStateSetPending hSB hDropLen hNewLen hNewP hPre3 hMid3 hPost3
          have hPreAll3 := memPreservesRangeTrans hPre2 (memPreservesRangeTrans hPreB (memPreservesRangeSub hPre3 (Nat.le_refl 0) (Nat.le_add_right _ _)))
          have hPostAll3 := memPreservesRangeTrans hPost2 (memPreservesRangeTrans hPostB (memPreservesRangeSub hPost3 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
          have hSrc3 : memPreservesRange mem m3 sPtr (sPtr + govStateSize) :=
            match hDisjSO with
            | Or.inl hL => memPreservesRangeSub hPreAll3 (Nat.zero_le _) hL
            | Or.inr hR => memPreservesRangeSub hPostAll3 hR hS.1
          have hSeqL3 : loadU64LE m3 (sPtr + offSeq) = some s.seq :=
            loadU64LEPreserves hSrc3 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
          obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
            execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq lsB m3 (hPg3.symm ▸ hPgB') h0B h2B hSP32 hOP32 hOEnd hSeqL3 hNoOv.2
          have hO4 := memPreservesOutsideOfStore hStoreSeq
          refine ⟨mOut, lsB, ?_, hPgOut.trans (hPg3.trans (hPgB.trans (hPg2.trans (hPg1.trans hPgCp)))), memHasGovStateSetSeq hS3 hStoreSeq hNoOv.2,
            memPreservesRangeTrans hPreAll3 (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
            memPreservesRangeTrans hPostAll3 (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
          rw [hPre, hUn, hMi]; dsimp only [Bool.not, cond]
          rw [execInstrsAppend, hCp]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
          rw [execInstrsAppend, hSt1]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
          rw [execInstrsAppend, hSt2]; dsimp only
          rw [execInstrsAppend, hBrExec]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2B]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ h7B]; dsimp only
          rw [execInstrsAppend, execCallVoid_i_l hH.2.2.1 rfl rfl rfl f _ _ _ _ _ _ hDr]; dsimp only
          exact hBump

set_option maxRecDepth 2048 in
private theorem execAct11Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (uid : Nat) (auth : Bool) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.reconciliationCut uid auth))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (_hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.reconciliationCut uid auth)) :
    match govStepExec s (.reconciliationCut uid auth) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 11,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct11 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 11,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct11 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hUid64 := loadU64LELt hA.2.2.1
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some s.worldFront.lineageAncestry.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hTaintLenL : loadU64LE mem (sPtr + offTaintLen) = some s.worldFront.taintSet.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hClearLenL : loadU64LE mem (sPtr + offClearedLen) = some s.worldFront.clearedTaints.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hPendLenL : loadU64LE mem (sPtr + offPendingLen) = some s.pending.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hDepRegLe : s.depRegistry.length ≤ maxDeps := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hTaintLe : s.worldFront.taintSet.length ≤ maxTaints := by rcases hS with ⟨_, _, _, h, _⟩; exact h
  have hClearLe : s.worldFront.clearedTaints.length ≤ maxCleared := by rcases hS with ⟨_, _, _, _, h, _⟩; exact h
  have hLinLe : s.worldFront.lineageAncestry.length ≤ maxLineage := by rcases hS with ⟨_, _, h, _⟩; exact h
  have hNoP : natEq s.pending.length 0 = noUnresolvedPending s.pending := by cases s.pending <;> rfl
  have hLin64 := loadU64LELt hLinLenL; have hTaint64 := loadU64LELt hTaintLenL; have hClear64 := loadU64LELt hClearLenL; have hPend64 := loadU64LELt hPendLenL
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 11, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 11, .i32 0, .i32 0, .i32 0, .i64 uid, .i64 0, .i64 0, .i64 0]
  let curLin := s.worldFront.lineageAncestry.length
  let curClr := s.worldFront.clearedTaints.length
  let curTnt := s.worldFront.taintSet.length
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hDv := execDepValidOk verifiedGovExecWasmModule sPtr s mem govHelpersReady hS maxDeps 0 uid f
      (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hDepRegLe) hUid64
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff (936 + 1) govStepExecFuelBound |>.mp rfl) hFuel))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct11 =
        match !auth with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false =>
          match !(natEq s.pending.length 0) with
          | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
          | false =>
            match !(depValid s.worldFront s.depRegistry uid) with
            | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
            | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
                (wasmCopyState ++
                ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
                ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
                ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offActiveDepsLen] ++
                ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offActiveDeps] ++
                ([.localGet 2] ++ ([.i32Const offLineage] ++ ([.i32Add] ++
                ([.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
                ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localGet 7] ++ ([.i64Store 0] ++
                ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offLineageLen] ++
                ([.localGet 0] ++ ([.i32Const offTaint] ++ ([.i32Add] ++
                ([.localGet 2] ++ ([.i32Const offCleared] ++ ([.i32Add] ++
                ([.localGet 0] ++ ([.i64Load offClearedLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
                ([.i32Const pairEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++
                ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i32WrapI64] ++ ([.i32Const 2] ++ ([.i32Mul] ++
                ([.call fnIdxCopyWords] ++
                ([.localGet 2] ++ ([.localGet 10] ++ ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Add] ++ ([.i64Store offClearedLen] ++
                ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offTaintLen] ++
                (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
      have hSumFit : curClr + curTnt ≤ maxCleared := hNoOv.2.1
      have hSum64 : curClr + curTnt < u64Mod := Nat.lt_of_le_of_lt hSumFit (ltU64 maxCleared rfl)
      have hEq : wasmAct11 =
          wasmCheckActionArgBool offActArg1 ++
          ([.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.i64Const maxLineage] ++ ([.i64GeU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offClearedLen] ++ ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Add] ++
          ([.i64Const maxCleared] ++ ([.i64GtU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
          (wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.i64Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i64Const 0] ++ ([.i64Ne] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.i32Const 0] ++ ([.localGet 7] ++ ([.call fnIdxDepValid] ++ ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++
            ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
            ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
            ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offActiveDepsLen] ++
            ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offActiveDeps] ++
            ([.localGet 2] ++ ([.i32Const offLineage] ++ ([.i32Add] ++
            ([.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
            ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localGet 7] ++ ([.i64Store 0] ++
            ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offLineageLen] ++
            ([.localGet 0] ++ ([.i32Const offTaint] ++ ([.i32Add] ++
            ([.localGet 2] ++ ([.i32Const offCleared] ++ ([.i32Add] ++
            ([.localGet 0] ++ ([.i64Load offClearedLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
            ([.i32Const pairEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++
            ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i32WrapI64] ++ ([.i32Const 2] ++ ([.i32Mul] ++
            ([.call fnIdxCopyWords] ++
            ([.localGet 2] ++ ([.localGet 10] ++ ([.localGet 0] ++ ([.i64Load offTaintLen] ++ ([.i64Add] ++ ([.i64Store offClearedLen] ++
            ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offTaintLen] ++
            (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
        dsimp only [wasmAct11, wasmSeqOverflowCheck, wasmCopyState, wasmBumpSeq]; rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule (f + 1) aPtr offActArg1 auth ls0 mem rfl hAP32 hA.2.2.2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr curLin _ _ _ hSP32 hLinLenL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxLineage _ (ltU64 maxLineage rfl)]; dsimp only
      rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule (f + 1) curLin maxLineage [] ls0 mem hLin64 (ltU64 maxLineage rfl)]; dsimp only
      rw [show Nat.ble maxLineage curLin = false from by cases h : Nat.ble maxLineage curLin with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hNoOv.1)]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offClearedLen sPtr curClr _ _ _ hSP32 hClearLenL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offTaintLen sPtr curTnt _ _ _ hSP32 hTaintLenL]; dsimp only
      rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curClr curTnt]; dsimp only
      rw [i64MaskId hClear64, i64MaskId hTaint64, i64MaskId hSum64]
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxCleared _ (ltU64 maxCleared rfl)]; dsimp only
      rw [execInstrsAppend, execI64GtU verifiedGovExecWasmModule (f + 1) (curClr + curTnt) maxCleared [] ls0 mem hSum64 (ltU64 maxCleared rfl)]; dsimp only
      rw [bltFalseOfLe hSumFit, execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hNoOv.2.2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr uid _ _ _ hAP32 hA.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 uid) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg1 aPtr (boolToU64 auth) _ _ _ hAP32 hA.2.2.2]; dsimp only
      rw [execInstrsAppend, execI64Eqz verifiedGovExecWasmModule (f + 1) (boolToU64 auth) [] ls1 mem (Nat.lt_of_le_of_lt (boolToU64Le1 auth) (ltU64 1 rfl))]; dsimp only
      rw [natEqZeroBoolToU64]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!auth) 2 [] ls1 mem (ltU64 2 rfl)]
      cases auth with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offPendingLen sPtr s.pending.length _ _ _ hSP32 hPendLenL]; dsimp only
        rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
        rw [execInstrsAppend, execI64Ne verifiedGovExecWasmModule (f + 1) s.pending.length 0 [] ls1 mem hPend64 (ltU64 0 rfl)]; dsimp only
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(natEq s.pending.length 0)) 2 [] ls1 mem (ltU64 2 rfl)]
        cases natEq s.pending.length 0 with
        | false => rfl
        | true =>
          dsimp only [Bool.not, cond]
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 0 _ (constLtU32 0 rfl)]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
          rw [execInstrsAppend, execCallI32_2i_l hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ ls1 mem mem _ hDv]; dsimp only [List.drop]
          rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (depValid s.worldFront s.depRegistry uid) [] ls1 mem]; dsimp only
          rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(depValid s.worldFront s.depRegistry uid)) 2 [] ls1 mem (ltU64 2 rfl)]
          cases depValid s.worldFront s.depRegistry uid <;> rfl
    dsimp only [govStepExec]
    rw [← hNoP]
    cases auth with
    | false => exact ⟨ls1, by rw [hPre]; rfl⟩
    | true =>
      cases hPn : natEq s.pending.length 0 with
      | false => exact ⟨ls1, by rw [hPre, hPn]; rfl⟩
      | true =>
        cases hV : depValid s.worldFront s.depRegistry uid with
        | false => exact ⟨ls1, by rw [hPre, hPn, hV]; rfl⟩
        | true =>
          dsimp only [Bool.and, cond]
          have hSumFit : curClr + curTnt ≤ maxCleared := hNoOv.2.1
          have hLin1_64 : curLin + 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hNoOv.1) (ltU64 maxLineage rfl)
          have hSum64 : curClr + curTnt < u64Mod := Nat.lt_of_le_of_lt hSumFit (ltU64 maxCleared rfl)
          have hCurLin32 : curLin < u32Mod := ltU32OfLeGovPage (Nat.le_trans hLinLe (natBleTrueIff _ _ |>.mp rfl))
          have hCurClr32 : curClr < u32Mod := ltU32OfLeGovPage (Nat.le_trans hClearLe (natBleTrueIff _ _ |>.mp rfl))
          have hCurTnt32 : curTnt < u32Mod := ltU32OfLeGovPage (Nat.le_trans hTaintLe (natBleTrueIff _ _ |>.mp rfl))
          have hTnt2_32 : curTnt * 2 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right 2 hTaintLe) (natBleTrueIff _ _ |>.mp rfl))
          have hLinMul32 : curLin * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right 8 hLinLe) (natBleTrueIff _ _ |>.mp rfl))
          have hClrMul32 : curClr * pairEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right pairEntrySize hClearLe) (natBleTrueIff _ _ |>.mp rfl))
          obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
            execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
              (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
          have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
          obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 0 [] ls1 mCp hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
          rw [i64MaskId (ltU64 0 rfl)] at hStore1
          have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
          obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr 0 [] ls1 m1 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
          rw [i64MaskId (ltU64 0 rfl)] at hStore2
          have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .free) (ltU64 0 rfl) (ltU64 0 rfl)
          have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
          -- activeDeps := [uid]
          obtain ⟨m3, hSt3, hPg3, hStore3⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offActiveDepsLen oPtr 1 [] ls1 m2 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg2'))
          rw [i64MaskId (ltU64 1 rfl)] at hStore3
          have hPg3' : 1 ≤ m3.pages := hPg3.symm ▸ hPg2'
          obtain ⟨m4, hSt4, hPg4, hStore4⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offActiveDeps oPtr uid [] ls1 m3 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDeps + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg3'))
          rw [i64MaskId hUid64] at hStore4
          have hPg4' : 1 ≤ m4.pages := hPg4.symm ▸ hPg3'
          have hO3 := memPreservesOutsideOfStore hStore3; have hO4 := memPreservesOutsideOfStore hStore4
          have hS4 := memHasGovStateSetActiveDeps hS2 (ds' := [uid]) (natBleTrueIff 1 maxActiveDeps |>.mp rfl)
            (by rw [show [uid].length = 1 from rfl]; exact loadU64LEPreserves hO4.1 (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) offActiveDeps |>.mp rfl) oPtr) (by rw [loadU64LEStoreU64LESelf hStore3, i64MaskId (ltU64 1 rfl)]))
            ⟨by rw [loadU64LEStoreU64LESelf hStore4, i64MaskId hUid64], trivial⟩
            (memPreservesRangeTrans hO3.1 (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.add_le_add_left (natBleTrueIff offActiveDepsLen offActiveDeps |>.mp rfl) oPtr)))
            (memPreservesRangeTrans (memPreservesRangeSub hO3.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offActiveDeps govStateSize |>.mp rfl) oPtr) hOEnd))
              (memPreservesRangeSub hO4.1 (Nat.zero_le _) (Nat.le_refl _)))
            (memPreservesRangeTrans
              (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) (offActiveDeps + maxActiveDeps * 8) |>.mp rfl) oPtr) (Nat.le_refl _))
              (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDeps + 8) (offActiveDeps + maxActiveDeps * 8) |>.mp rfl) oPtr) (Nat.le_refl _)))
          have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
          have hKeepSrc4 : memPreservesRange mem m4 sPtr (sPtr + govStateSize) :=
            match hDisjSO with
            | Or.inl hL => memPreservesRangeSub (memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))))) (Nat.zero_le _) hL
            | Or.inr hR => memPreservesRangeSub (memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                    (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDeps + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))))) hR hS.1
          -- Append [uid] to lineage
          have hLinLen4 : loadU64LE m4 (sPtr + offLineageLen) = some curLin :=
            loadU64LEPreserves hKeepSrc4 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hLinLenL
          have hLinBaseEnd : oPtr + offLineage + maxLineage * 8 ≤ govMemPageBytes := by
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offLineage + maxLineage * 8) govStateSize |>.mp rfl) oPtr) hOEnd
          have hLinEntryEnd : oPtr + offLineage + curLin * 8 + 8 ≤ oPtr + offLineage + maxLineage * 8 := by
            have hStep : curLin * 8 + 8 = (curLin + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
            rw [Nat.add_assoc, hStep]; exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hNoOv.1)) _
          have hLinEntryEndPg := Nat.le_trans hLinEntryEnd hLinBaseEnd
          have hLinBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hLinBaseEnd)
          have hLinEntry32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hLinEntryEndPg)
          obtain ⟨ls2, hS10_2, _⟩ := listSetSomeOfLt ls1 10 (.i64 curLin) (natBltTrueIff.mp (rfl : Nat.blt 10 11 = true))
          have h0_2 := (listGetOptSetNe ls1 ls2 10 0 _ hS10_2 (by decide)).trans rfl
          have h2_2 := (listGetOptSetNe ls1 ls2 10 2 _ hS10_2 (by decide)).trans rfl
          have h7_2 := (listGetOptSetNe ls1 ls2 10 7 _ hS10_2 (by decide)).trans rfl
          have h10_2 := listGetOptSetSelf ls1 ls2 10 _ hS10_2
          obtain ⟨m5, hSt5, hPg5, hStore5⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 0 (oPtr + offLineage + curLin * 8) uid [] ls2 m4 hLinEntry32
            (Nat.le_trans hLinEntryEndPg (memByteSizeGePage hPg4'))
          rw [Nat.add_zero, i64MaskId hUid64] at hStore5
          have hPg5' : 1 ≤ m5.pages := hPg5.symm ▸ hPg4'
          obtain ⟨m6, hSt6, hPg6, hStore6⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offLineageLen oPtr (curLin + 1) [] ls2 m5 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg5'))
          rw [i64MaskId hLin1_64] at hStore6
          have hPg6' : 1 ≤ m6.pages := hPg6.symm ▸ hPg5'
          have hO5 := memPreservesOutsideOfStore hStore5; have hO6 := memPreservesOutsideOfStore hStore6
          have hOldLin4 : memHasNatList m4 (oPtr + offLineage) s.worldFront.lineageAncestry := by rcases hS4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
          have hLinLenArr : oPtr + offLineageLen + 8 ≤ oPtr + offLineage := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) offLineage |>.mp rfl) oPtr
          have hNewLin6 : memHasNatList m6 (oPtr + offLineage) (s.worldFront.lineageAncestry ++ [uid]) :=
            memHasNatListAppend
              (memHasNatListPreserves (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.zero_le _) (Nat.le_refl _)) (memPreservesRangeSub hO6.2 hLinLenArr (Nat.le_trans (Nat.le_add_right _ _) hLinEntryEndPg))) (Nat.le_refl _) (Nat.le_refl _) hOldLin4)
              ⟨loadU64LEPreserves (memPreservesRangeSub hO6.2 (Nat.le_trans hLinLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)) (Nat.le_refl _) hLinEntryEndPg (by rw [loadU64LEStoreU64LESelf hStore5, i64MaskId hUid64]), trivial⟩
          have hS6 := memHasGovStateSetLineage hS4 (ls' := s.worldFront.lineageAncestry ++ [uid])
            (by rw [lengthAppend]; exact Nat.succ_le_of_lt hNoOv.1)
            (by rw [loadU64LEStoreU64LESelf hStore6, i64MaskId hLin1_64, lengthAppend]; rfl)
            hNewLin6
            (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hLinLenArr (Nat.le_add_right _ _)))) hO6.1)
            (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.zero_le _) (Nat.le_add_right _ _)) (memPreservesRangeSub hO6.2 (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _) hLinBaseEnd)))
            (memPreservesRangeTrans (memPreservesRangeSub hO5.2 hLinEntryEnd (Nat.le_refl _)) (memPreservesRangeSub hO6.2 (Nat.le_trans hLinLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)))
          have hKeepSrc6 : memPreservesRange mem m6 sPtr (sPtr + govStateSize) :=
            memPreservesRangeTrans hKeepSrc4 (match hDisjSO with
              | Or.inl hL => memPreservesRangeSub (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hLinLenArr (Nat.le_add_right _ _)))) hO6.1) (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right _ _))
              | Or.inr hR => memPreservesRangeSub (memPreservesRangeTrans (memPreservesRangeSub hO5.2 hLinEntryEnd (Nat.le_refl _)) (memPreservesRangeSub hO6.2 (Nat.le_trans hLinLenArr (Nat.le_add_right _ _)) (Nat.le_refl _))) (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineage + maxLineage * 8) govStateSize |>.mp rfl) oPtr) hR) hS.1)
          -- Copy taintSet to clearedTaints
          have hClrLen6 : loadU64LE m6 (sPtr + offClearedLen) = some curClr :=
            loadU64LEPreserves hKeepSrc6 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hClearLenL
          have hTntLen6 : loadU64LE m6 (sPtr + offTaintLen) = some curTnt :=
            loadU64LEPreserves hKeepSrc6 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hTaintLenL
          have hSrcTnt6 : memHasPairList m6 (sPtr + offTaint) s.worldFront.taintSet :=
            memHasPairListPreserves hKeepSrc6 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hTaintLe) _) (natBleTrueIff _ _ |>.mp rfl)) sPtr) (by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h)
          have hOldClr6 : memHasPairList m6 (oPtr + offCleared) s.worldFront.clearedTaints := by rcases hS6 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
          obtain ⟨ls3, hS10_3, _⟩ := listSetSomeOfLt ls2 10 (.i64 curClr) (by have hL2 : ls2.length = 11 := (listSetLength ls1 ls2 10 _ hS10_2).trans rfl; rw [hL2]; exact natBltTrueIff.mp (rfl : Nat.blt 10 11 = true))
          have h0_3 := (listGetOptSetNe ls2 ls3 10 0 _ hS10_3 (by decide)).trans h0_2
          have h2_3 := (listGetOptSetNe ls2 ls3 10 2 _ hS10_3 (by decide)).trans h2_2
          have h10_3 := listGetOptSetSelf ls2 ls3 10 _ hS10_3
          have hSrcTntEnd : sPtr + offTaint + (curTnt * 2) * 8 ≤ govMemPageBytes := by
            rw [mulAssocNat, show 2 * 8 = pairEntrySize from rfl, Nat.add_assoc]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hTaintLe) _) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hS.1
          have hClrBaseEnd : oPtr + offCleared + maxCleared * pairEntrySize ≤ govMemPageBytes := by
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offCleared + maxCleared * pairEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
          have hDstClrEnd : oPtr + offCleared + curClr * pairEntrySize + (curTnt * 2) * 8 ≤ oPtr + offCleared + maxCleared * pairEntrySize := by
            rw [mulAssocNat, show 2 * 8 = pairEntrySize from rfl, Nat.add_assoc, ← addMulSplit]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hSumFit) _
          have hDstClrEndPg := Nat.le_trans hDstClrEnd hClrBaseEnd
          have hDisjTC : sPtr + offTaint + (curTnt * 2) * 8 ≤ oPtr + offCleared + curClr * pairEntrySize ∨
              oPtr + offCleared + curClr * pairEntrySize + (curTnt * 2) * 8 ≤ sPtr + offTaint :=
            match hDisjSO with
            | Or.inl hL => Or.inl (Nat.le_trans (by
                rw [mulAssocNat, show 2 * 8 = pairEntrySize from rfl, Nat.add_assoc]
                exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right pairEntrySize hTaintLe) _) (natBleTrueIff _ _ |>.mp rfl)) sPtr) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
            | Or.inr hR => Or.inr (Nat.le_trans (Nat.le_trans hDstClrEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offCleared + maxCleared * pairEntrySize) govStateSize |>.mp rfl) oPtr)) (Nat.le_trans hR (Nat.le_add_right _ _)))
          obtain ⟨_, m7, hCw, hPg7, hPre7, hPost7, hCop7⟩ :=
            execCopyWordsOk verifiedGovExecWasmModule f (sPtr + offTaint) (oPtr + offCleared + curClr * pairEntrySize) (curTnt * 2) m6
              hSrcTntEnd hDstClrEndPg hDisjTC hPg6'
              (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hTaintLe) 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxTaints * 2 + 1 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
          have hPg7' : 1 ≤ m7.pages := hPg7.symm ▸ hPg6'
          have hClrApp7 : memHasPairList m7 (oPtr + offCleared) (s.worldFront.clearedTaints ++ s.worldFront.taintSet) :=
            memHasPairListAppend
              (memHasPairListPreserves hPre7 (Nat.zero_le _) (Nat.le_refl _) hOldClr6)
              (memHasPairListCopy hSrcTnt6 hCop7)
          have hKeepSrc7 : memPreservesRange mem m7 sPtr (sPtr + govStateSize) :=
            memPreservesRangeTrans hKeepSrc6 (match hDisjSO with
              | Or.inl hL => memPreservesRangeSub hPre7 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              | Or.inr hR => memPreservesRangeSub hPost7 (Nat.le_trans (Nat.le_trans hDstClrEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offCleared + maxCleared * pairEntrySize) govStateSize |>.mp rfl) oPtr)) hR) hS.1)
          have hTntLen7 : loadU64LE m7 (sPtr + offTaintLen) = some curTnt :=
            loadU64LEPreserves hKeepSrc7 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hTaintLenL
          obtain ⟨m8, hSt8, hPg8, hStore8⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offClearedLen oPtr (curClr + curTnt) [] ls3 m7 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offClearedLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg7'))
          rw [i64MaskId hSum64] at hStore8
          have hPg8' : 1 ≤ m8.pages := hPg8.symm ▸ hPg7'
          have hO8 := memPreservesOutsideOfStore hStore8
          have hClrLenArr : oPtr + offClearedLen + 8 ≤ oPtr + offCleared := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offClearedLen + 8) offCleared |>.mp rfl) oPtr
          have hS8 := memHasGovStateSetCleared hS6 (cs' := s.worldFront.clearedTaints ++ s.worldFront.taintSet)
            (by rw [lengthAppend]; exact hSumFit)
            (by rw [loadU64LEStoreU64LESelf hStore8, i64MaskId hSum64, lengthAppend])
            (memHasPairListPreserves hO8.2 hClrLenArr (by rw [lengthAppend, addMulSplit, ← Nat.add_assoc]; rw [mulAssocNat, show 2 * 8 = pairEntrySize from rfl] at hDstClrEndPg; exact hDstClrEndPg) hClrApp7)
            (memPreservesRangeTrans (memPreservesRangeSub hPre7 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offClearedLen offCleared |>.mp rfl) oPtr) (Nat.le_add_right _ _))) hO8.1)
            (memPreservesRangeTrans (memPreservesRangeSub hPre7 (Nat.zero_le _) (Nat.le_add_right _ _)) (memPreservesRangeSub hO8.2 (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _) hClrBaseEnd)))
            (memPreservesRangeTrans (memPreservesRangeSub hPost7 hDstClrEnd (Nat.le_refl _)) (memPreservesRangeSub hO8.2 (Nat.le_trans hClrLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)))
          obtain ⟨m9, hSt9, hPg9, hStore9⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offTaintLen oPtr 0 [] ls3 m8 hOP32
            (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offTaintLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg8'))
          rw [i64MaskId (ltU64 0 rfl)] at hStore9
          have hPg9' : 1 ≤ m9.pages := hPg9.symm ▸ hPg8'
          have hO9 := memPreservesOutsideOfStore hStore9
          have hS9 := memHasGovStateSetTaint hS8 (ts' := []) (Nat.zero_le _)
            (by rw [loadU64LEStoreU64LESelf hStore9, i64MaskId (ltU64 0 rfl)]; rfl)
            trivial hO9.1
            (memPreservesRangeSub hO9.2 (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offTaint govStateSize |>.mp rfl) oPtr) hOEnd))
            (memPreservesRangeSub hO9.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offTaintLen + 8) (offTaint + maxTaints * pairEntrySize) |>.mp rfl) oPtr) (Nat.le_refl _))
          have hPreAll9 := memPreservesRangeTrans hPreCp
            (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
              (memPreservesRangeTrans (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                (memPreservesRangeTrans (memPreservesRangeSub hO3.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                    (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right oPtr offLineage) (Nat.le_add_right _ _)))
                      (memPreservesRangeTrans (memPreservesRangeSub hO6.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                        (memPreservesRangeTrans (memPreservesRangeSub hPre7 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                          (memPreservesRangeTrans (memPreservesRangeSub hO8.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                            (memPreservesRangeSub hO9.1 (Nat.le_refl 0) (Nat.le_add_right _ _))))))))))
          have hPostAll9 := memPreservesRangeTrans hPostCp
            (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
              (memPreservesRangeTrans (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                (memPreservesRangeTrans (memPreservesRangeSub hO3.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDepsLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO4.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActiveDeps + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                    (memPreservesRangeTrans (memPreservesRangeSub hO5.2 (Nat.le_trans hLinEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineage + maxLineage * 8) govStateSize |>.mp rfl) oPtr)) (Nat.le_refl _))
                      (memPreservesRangeTrans (memPreservesRangeSub hO6.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offLineageLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                        (memPreservesRangeTrans (memPreservesRangeSub hPost7 (Nat.le_trans hDstClrEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offCleared + maxCleared * pairEntrySize) govStateSize |>.mp rfl) oPtr)) (Nat.le_refl _))
                          (memPreservesRangeTrans (memPreservesRangeSub hO8.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offClearedLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
                            (memPreservesRangeSub hO9.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offTaintLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))))))))
          have hSrc9 : memPreservesRange mem m9 sPtr (sPtr + govStateSize) :=
            match hDisjSO with
            | Or.inl hL => memPreservesRangeSub hPreAll9 (Nat.zero_le _) hL
            | Or.inr hR => memPreservesRangeSub hPostAll9 hR hS.1
          have hSeqL9 : loadU64LE m9 (sPtr + offSeq) = some s.seq :=
            loadU64LEPreserves hSrc9 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
          obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
            execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls3 m9 hPg9' h0_3 h2_3 hSP32 hOP32 hOEnd hSeqL9 hNoOv.2.2
          have hO10 := memPreservesOutsideOfStore hStoreSeq
          refine ⟨mOut, ls3, ?_, hPgOut.trans (hPg9.trans (hPg8.trans (hPg7.trans (hPg6.trans (hPg5.trans (hPg4.trans (hPg3.trans (hPg2.trans (hPg1.trans hPgCp))))))))),
            memHasGovStateSetSeq hS9 hStoreSeq hNoOv.2.2,
            memPreservesRangeTrans hPreAll9 (memPreservesRangeSub hO10.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
            memPreservesRangeTrans hPostAll9 (memPreservesRangeSub hO10.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
          rw [hPre, hPn, hV]; dsimp only [Bool.not, cond]
          rw [execInstrsAppend, hCp]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
          rw [execInstrsAppend, hSt1]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
          rw [execInstrsAppend, hSt2]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
          rw [execInstrsAppend, hSt3]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
          rw [execInstrsAppend, hSt4]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offLineage _ (constLtU32 offLineage rfl)]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offLineage _ _ _ hOP32 (constLtU32 offLineage rfl) hLinBase32]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr curLin _ _ _ hSP32 hLinLen4]; dsimp only
          rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curLin) _ ls1 ls2 m4 hS10_2]; dsimp only
          rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curLin _ _ _ hCurLin32]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 8 _ (constLtU32 8 rfl)]; dsimp only
          rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curLin 8 _ _ _ hCurLin32 (constLtU32 8 rfl) hLinMul32]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) (oPtr + offLineage) (curLin * 8) _ _ _ hLinBase32 hLinMul32 hLinEntry32]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ h7_2]; dsimp only
          rw [execInstrsAppend, hSt5]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_2]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_2]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
          rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curLin 1]; dsimp only
          rw [i64MaskId hLin64, i64MaskId (ltU64 1 rfl), i64MaskId hLin1_64]
          rw [execInstrsAppend, hSt6]; dsimp only
          have hClrBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hClrBaseEnd)
          have hClrEntry32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDstClrEndPg)
          have hSrcTnt32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hSrcTntEnd)
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_2]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offTaint _ (constLtU32 offTaint rfl)]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) sPtr offTaint _ _ _ hSP32 (constLtU32 offTaint rfl) hSrcTnt32]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_2]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offCleared _ (constLtU32 offCleared rfl)]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offCleared _ _ _ hOP32 (constLtU32 offCleared rfl) hClrBase32]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_2]; dsimp only
          rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offClearedLen sPtr curClr _ _ _ hSP32 hClrLen6]; dsimp only
          rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curClr) _ ls2 ls3 m6 hS10_3]; dsimp only
          rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curClr _ _ _ hCurClr32]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) pairEntrySize _ (constLtU32 pairEntrySize rfl)]; dsimp only
          rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curClr pairEntrySize _ _ _ hCurClr32 (constLtU32 pairEntrySize rfl) hClrMul32]; dsimp only
          rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) (oPtr + offCleared) (curClr * pairEntrySize) _ _ _ hClrBase32 hClrMul32 hClrEntry32]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_3]; dsimp only
          rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offTaintLen sPtr curTnt _ _ _ hSP32 hTntLen6]; dsimp only
          rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curTnt _ _ _ hCurTnt32]; dsimp only
          rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 2 _ (constLtU32 2 rfl)]; dsimp only
          rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curTnt 2 _ _ _ hCurTnt32 (constLtU32 2 rfl) hTnt2_32]; dsimp only
          rw [execInstrsAppend, execCallVoid_3i hH.1 rfl rfl rfl f _ _ _ _ ls3 m6 m7 ⟨_, Or.inl hCw⟩]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_3]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_3]; dsimp only
          rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offTaintLen sPtr curTnt _ _ _ hSP32 hTntLen7]; dsimp only
          rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curClr curTnt]; dsimp only
          rw [i64MaskId hClear64, i64MaskId hTaint64, i64MaskId hSum64]
          rw [execInstrsAppend, hSt8]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
          rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
          rw [execInstrsAppend, hSt9]; dsimp only
          exact hBump

set_option maxRecDepth 2048 in
private theorem execAct7Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (aid : Nat) (deps : List Nat) (tok : ReceiptToken) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.confirmAttempt aid deps tok))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.confirmAttempt aid deps tok)) :
    match govStepExec s (.confirmAttempt aid deps tok) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct7 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct7 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hDepsLen := hA.2.2.1
  have hAid64 := loadU64LELt hA.2.2.2.1
  have hDepsLenL := hA.2.2.2.2.1
  have hDeps := hA.2.2.2.2.2.1
  have hTok := hA.2.2.2.2.2.2
  have hDepsLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDepsLen (natBleTrueIff _ _ |>.mp rfl))
  have hDepsLen64 : deps.length < u64Mod := Nat.lt_of_le_of_lt hDepsLen (ltU64 maxInnerDeps rfl)
  have hDepsEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hTokEnd : aPtr + offActTok + receiptEntrySize ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offActTok + receiptEntrySize) govActionSize |>.mp rfl) aPtr) hA.1
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some s.worldFront.lineageAncestry.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hConsLenL : loadU64LE mem (sPtr + offConsumedLen) = some s.consumedReceipts.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hPendLe : s.pending.length ≤ maxPending := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLin64 := loadU64LELt hLinLenL; have hCons64 := loadU64LELt hConsLenL
  have hSumLinFit : s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage := hNoOv.1
  have hSumLin64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod := Nat.lt_of_le_of_lt hSumLinFit (ltU64 maxLineage rfl)
  have hConsLt : s.consumedReceipts.length < maxReceipts := hNoOv.2.1
  have hCons1_64 : s.consumedReceipts.length + 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hConsLt) (ltU64 maxReceipts rfl)
  have hCons32 : s.consumedReceipts.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_of_lt hConsLt) (natBleTrueIff _ _ |>.mp rfl))
  have hConsMul32 : s.consumedReceipts.length * receiptEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right receiptEntrySize (Nat.le_of_lt hConsLt)) (natBleTrueIff _ _ |>.mp rfl))
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let lsT : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7, .i32 0, .i32 0, .i32 (aPtr + offActTok), .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7, .i32 0, .i32 0, .i32 (aPtr + offActTok), .i64 aid, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    obtain ⟨lsT', hTokOk, hSet6, _, _⟩ := execCheckActionTokOk verifiedGovExecWasmModule (f + 1) aPtr tok ls0 mem rfl hA.1 hTok rfl
    have hLsTEq : lsT' = lsT := Option.some.inj (hSet6.symm.trans rfl)
    subst hLsTEq
    have hConf := execConfirmEligibleOk verifiedGovExecWasmModule f sPtr aid (aPtr + offActDeps) (aPtr + offActTok) s deps tok mem
      govHelpersReady hS hAid64 hDepsLen hDepsEnd hDeps hTokEnd hTok
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff (maxReceipts + maxPending + maxInnerDeps + 936 + 4 + 1) govStepExecFuelBound |>.mp rfl) hFuel))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct7 =
        match !(confirmEligible s aid deps tok) with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
            (wasmCopyState ++
            ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
            ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
            (wasmReplaceActiveDepsFromAct ++
            (wasmAppendLineageFromActDeps ++
            ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
            ([.localGet 6] ++
            ([.localGet 2] ++ ([.i32Const offConsumed] ++ ([.i32Add] ++
            ([.localGet 0] ++ ([.i64Load offConsumedLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
            ([.i32Const receiptEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++
            ([.i32Const receiptEntryWords] ++ ([.call fnIdxCopyWords] ++
            ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offConsumedLen] ++
            (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))) := by
      have hEq : wasmAct7 =
          wasmCheckActionDepsLen ++ (wasmCheckActionTok ++
          ([.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i64Add] ++
          ([.i64Const maxLineage] ++ ([.i64GtU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offConsumedLen] ++ ([.i64Const maxReceipts] ++ ([.i64GeU] ++
          ([.ifElse .empty [.i64Const 0, .ret] []] ++
          (wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++ ([.localGet 6] ++
          ([.call fnIdxConfirmEligible] ++ ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++
          ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailTag] ++
          ([.localGet 2] ++ ([.i64Const 0] ++ ([.i64Store offAvailAid] ++
          (wasmReplaceActiveDepsFromAct ++
          (wasmAppendLineageFromActDeps ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.call fnIdxDropAttempt] ++
          ([.localGet 6] ++
          ([.localGet 2] ++ ([.i32Const offConsumed] ++ ([.i32Add] ++
          ([.localGet 0] ++ ([.i64Load offConsumedLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
          ([.i32Const receiptEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++
          ([.i32Const receiptEntryWords] ++ ([.call fnIdxCopyWords] ++
          ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offConsumedLen] ++
          (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
        dsimp only [wasmAct7, wasmSeqOverflowCheck, wasmCopyState, wasmBumpSeq]; rfl
      rw [hEq]
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr deps ls0 mem rfl hAP32 hDepsLen hDepsLenL]; dsimp only
      rw [execInstrsAppend, hTokOk]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr _ _ _ _ hSP32 hLinLenL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
      rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) s.worldFront.lineageAncestry.length deps.length]; dsimp only
      rw [i64MaskId hLin64, i64MaskId hDepsLen64, i64MaskId hSumLin64]
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxLineage _ (ltU64 maxLineage rfl)]; dsimp only
      rw [execInstrsAppend, execI64GtU verifiedGovExecWasmModule (f + 1) _ maxLineage [] lsT mem hSumLin64 (ltU64 maxLineage rfl)]; dsimp only
      rw [bltFalseOfLe hSumLinFit, execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] lsT mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offConsumedLen sPtr s.consumedReceipts.length _ _ _ hSP32 hConsLenL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxReceipts _ (ltU64 maxReceipts rfl)]; dsimp only
      rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule (f + 1) s.consumedReceipts.length maxReceipts [] lsT mem hCons64 (ltU64 maxReceipts rfl)]; dsimp only
      rw [show Nat.ble maxReceipts s.consumedReceipts.length = false from by cases h : Nat.ble maxReceipts s.consumedReceipts.length with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hConsLt)]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] lsT mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq lsT mem rfl hSP32 hSeqL hNoOv.2.2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] lsT ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd))]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDepsLen32]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 6 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i_l_2i_i hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl rfl f _ _ _ _ _ _ ls1 mem mem _ hConf]; dsimp only
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (confirmEligible s aid deps tok) [] ls1 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(confirmEligible s aid deps tok)) 2 [] ls1 mem (ltU64 2 rfl)]
      cases confirmEligible s aid deps tok <;> rfl
    dsimp only [govStepExec]
    cases hC : confirmEligible s aid deps tok with
    | false => exact ⟨ls1, by rw [hPre, hC]; rfl⟩
    | true =>
      obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
        execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
          (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
      have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
      obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 0 [] ls1 mCp hOP32
        (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
      rw [i64MaskId (ltU64 0 rfl)] at hStore1
      have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
      obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr 0 [] ls1 m1 hOP32
        (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
      rw [i64MaskId (ltU64 0 rfl)] at hStore2
      have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .free) (ltU64 0 rfl) (ltU64 0 rfl)
      have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
      have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
      have hPre2 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))
      have hPost2 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
        (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
      have hA2 := memHasGovStatePreservesAction hA hDisjAO hPre2 hPost2
      obtain ⟨lsR, mR, hRep, hPgR, hSR, hPreR, hPostR, hGetR, hLenR⟩ :=
        execReplaceActiveDepsFromActOk (f + 1) sPtr aPtr oPtr _ deps ls1 m2 hPg2' hS2 hA2.1 hDisjAO hDepsLen hA2.2.2.2.2.1 hA2.2.2.2.2.2.1
          (Nat.le_trans (natBleTrueIff (maxInnerDeps + 2) govStepExecFuelBound |>.mp rfl) hFuel) rfl rfl rfl
      have hPgR' : 1 ≤ mR.pages := hPgR.symm ▸ hPg2'
      have hPreAllR := memPreservesRangeTrans hPre2 hPreR
      have hPostAllR := memPreservesRangeTrans hPost2 hPostR
      have hAR := memHasGovStatePreservesAction hA hDisjAO hPreAllR hPostAllR
      have hSSrcR := memHasGovStatePreserves (match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreAllR (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostAllR hR hS.1) (Nat.le_refl _) (Nat.le_refl _) hS
      obtain ⟨lsL, mL, hApp, hPgL, hSL, hPreL, hPostL, hGetL, _, hLenL⟩ :=
        execAppendLineageFromActDepsOk (f + 1) sPtr aPtr oPtr s _ deps lsR mR hPgR' hSSrcR hSR rfl hAR.1 hDisjAO hDepsLen hSumLinFit hAR.2.2.2.2.1 hAR.2.2.2.2.2.1
          (Nat.le_trans (natBleTrueIff (maxInnerDeps + 2) govStepExecFuelBound |>.mp rfl) hFuel)
          ((hGetR 0 (by decide)).trans rfl) ((hGetR 1 (by decide)).trans rfl) ((hGetR 2 (by decide)).trans rfl) hLenR
      have hPgL' : 1 ≤ mL.pages := hPgL.symm ▸ hPgR'
      have hPreAllL := memPreservesRangeTrans hPreAllR hPreL
      have hPostAllL := memPreservesRangeTrans hPostAllR hPostL
      have h0L : listGetOpt lsL 0 = some (.i32 sPtr) := (hGetL 0 (by decide) (by decide) (by decide)).trans ((hGetR 0 (by decide)).trans rfl)
      have h2L : listGetOpt lsL 2 = some (.i32 oPtr) := (hGetL 2 (by decide) (by decide) (by decide)).trans ((hGetR 2 (by decide)).trans rfl)
      have h6L : listGetOpt lsL 6 = some (.i32 (aPtr + offActTok)) := (hGetL 6 (by decide) (by decide) (by decide)).trans ((hGetR 6 (by decide)).trans rfl)
      have h7L : listGetOpt lsL 7 = some (.i64 aid) := (hGetL 7 (by decide) (by decide) (by decide)).trans ((hGetR 7 (by decide)).trans rfl)
      have hPendLenL : loadU64LE mL (oPtr + offPendingLen) = some s.pending.length := by rcases hSL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
      have hPendL : memHasPendingList mL (oPtr + offPending) s.pending := by rcases hSL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact h
      obtain ⟨m3, hDr, hPg3, hNewPLen, hNewP, hPre3, hMid3, hPost3⟩ :=
        execDropAttemptCleanOk verifiedGovExecWasmModule f oPtr aid s.pending mL govHelpersReady hPgL' hOEnd hAid64 hPendLe hPendLenL hPendL
          (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel))
      have hDropLen : (dropAttempt aid s.pending).length ≤ maxPending := by
        have hLe : ∀ ps : List PendingAttempt, (dropAttempt aid ps).length ≤ ps.length := by
          intro ps; induction ps with
          | nil => exact Nat.le_refl 0
          | cons p ps ih =>
            dsimp only [dropAttempt]
            cases hB : Nat.beq p.attemptId aid with
            | false => rw [if_neg (fun h' => Bool.noConfusion h')]; dsimp only [List.length]; exact Nat.succ_le_succ ih
            | true => rw [if_pos rfl]; exact Nat.le_succ ps.length
        exact Nat.le_trans (hLe s.pending) hPendLe
      have hS3 := memHasGovStateSetPending hSL hDropLen hNewPLen hNewP hPre3 hMid3 hPost3
      have hPg3' : 1 ≤ m3.pages := hPg3.symm ▸ hPgL'
      have hPreAll3 := memPreservesRangeTrans hPreAllL (memPreservesRangeSub hPre3 (Nat.le_refl 0) (Nat.le_add_right _ _))
      have hPostAll3 := memPreservesRangeTrans hPostAllL (memPreservesRangeSub hPost3 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
      have hSrc3 : memPreservesRange mem m3 sPtr (sPtr + govStateSize) :=
        match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreAll3 (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostAll3 hR hS.1
      have hAct3 := memHasGovStatePreservesAction hA hDisjAO hPreAll3 hPostAll3
      have hConsLen3 : loadU64LE m3 (sPtr + offConsumedLen) = some s.consumedReceipts.length :=
        loadU64LEPreserves hSrc3 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hConsLenL
      have hOldCons3 : memHasReceiptList m3 (oPtr + offConsumed) s.consumedReceipts := by rcases hS3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
      -- Copy receipt token from aPtr + offActTok to oPtr + offConsumed + curCons * receiptEntrySize
      let curCons := s.consumedReceipts.length
      let cBase := oPtr + offConsumed
      let cEntry := cBase + curCons * receiptEntrySize
      have hCBaseEnd : cBase + maxReceipts * receiptEntrySize ≤ govMemPageBytes := by
        rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offConsumed + maxReceipts * receiptEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
      have hCEntryEnd : cEntry + receiptEntrySize ≤ cBase + maxReceipts * receiptEntrySize := by
        have hStep : curCons * receiptEntrySize + receiptEntrySize = (curCons + 1) * receiptEntrySize := by rw [addMulSplit, Nat.one_mul]
        rw [Nat.add_assoc, hStep]; exact Nat.add_le_add_left (Nat.mul_le_mul_right receiptEntrySize (Nat.succ_le_of_lt hConsLt)) _
      have hCEntryEndPg := Nat.le_trans hCEntryEnd hCBaseEnd
      have hCBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hCBaseEnd)
      have hCEntry32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hCEntryEndPg)
      have hDisjTC : aPtr + offActTok + receiptEntryWords * 8 ≤ cEntry ∨ cEntry + receiptEntryWords * 8 ≤ aPtr + offActTok :=
        match hDisjAO with
        | Or.inl hL => Or.inl (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offActTok + receiptEntryWords * 8) govActionSize |>.mp rfl) aPtr) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        | Or.inr hR => Or.inr (Nat.le_trans (Nat.le_trans (show cEntry + receiptEntryWords * 8 ≤ oPtr + govStateSize from
            Nat.le_trans hCEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offConsumed + maxReceipts * receiptEntrySize) govStateSize |>.mp rfl) oPtr)) hR) (Nat.le_add_right _ _))
      obtain ⟨ls2, hS10_2, _⟩ := listSetSomeOfLt lsL 10 (.i64 curCons) (hLenL ▸ natBltTrueIff.mp (rfl : Nat.blt 10 11 = true))
      have h0_2 := (listGetOptSetNe lsL ls2 10 0 _ hS10_2 (by decide)).trans h0L
      have h2_2 := (listGetOptSetNe lsL ls2 10 2 _ hS10_2 (by decide)).trans h2L
      have h6_2 := (listGetOptSetNe lsL ls2 10 6 _ hS10_2 (by decide)).trans h6L
      have h10_2 := listGetOptSetSelf lsL ls2 10 _ hS10_2
      obtain ⟨_, m4, hCw, hPg4, hPre4, hPost4, hCop4⟩ :=
        execCopyWordsOk verifiedGovExecWasmModule f (aPtr + offActTok) cEntry receiptEntryWords m3
          hTokEnd hCEntryEndPg hDisjTC hPg3'
          (Nat.le_trans (natBleTrueIff (receiptEntryWords + 1) (govStepExecFuelBound - 1) |>.mp rfl) (Nat.le_of_succ_le_succ hFuel))
      have hPg4' : 1 ≤ m4.pages := hPg4.symm ▸ hPg3'
      have hNewCons4 : memHasReceiptList m4 cBase (s.consumedReceipts ++ [tok]) :=
        memHasReceiptListAppend
          (memHasReceiptListPreserves hPre4 (Nat.zero_le _) (Nat.le_refl _) hOldCons3)
          (memHasReceiptCopy hAct3.2.2.2.2.2.2 hCop4)
      obtain ⟨m5, hSt5, hPg5, hStore5⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offConsumedLen oPtr (curCons + 1) [] ls2 m4 hOP32
        (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offConsumedLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg4'))
      rw [i64MaskId hCons1_64] at hStore5
      have hPg5' : 1 ≤ m5.pages := hPg5.symm ▸ hPg4'
      have hO5 := memPreservesOutsideOfStore hStore5
      have hConsLenArr : oPtr + offConsumedLen + 8 ≤ cBase := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offConsumedLen + 8) offConsumed |>.mp rfl) oPtr
      have hNewCons5 : memHasReceiptList m5 cBase (s.consumedReceipts ++ [tok]) :=
        memHasReceiptListPreserves hO5.2 hConsLenArr (by rw [lengthAppend, show [tok].length = 1 from rfl, addMulSplit, Nat.one_mul, ← Nat.add_assoc]; exact hCEntryEndPg) hNewCons4
      have hS5 := memHasGovStateSetConsumed hS3 (rs' := s.consumedReceipts ++ [tok])
        (by rw [lengthAppend]; exact Nat.succ_le_of_lt hConsLt)
        (by rw [loadU64LEStoreU64LESelf hStore5, i64MaskId hCons1_64, lengthAppend]; rfl)
        hNewCons5
        (memPreservesRangeTrans (memPreservesRangeSub hPre4 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offConsumedLen offConsumed |>.mp rfl) oPtr) (Nat.le_add_right _ _))) hO5.1)
        (memPreservesRangeTrans (memPreservesRangeSub hPre4 (Nat.zero_le _) (Nat.le_add_right _ _)) (memPreservesRangeSub hO5.2 (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _) hCBaseEnd)))
        (memPreservesRangeTrans (memPreservesRangeSub hPost4 hCEntryEnd (Nat.le_refl _)) (memPreservesRangeSub hO5.2 (Nat.le_trans hConsLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)))
      have hPreAll5 := memPreservesRangeTrans hPreAll3 (memPreservesRangeTrans (memPreservesRangeSub hPre4 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))
      have hPostAll5 := memPreservesRangeTrans hPostAll3 (memPreservesRangeTrans (memPreservesRangeSub hPost4 (Nat.le_trans hCEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offConsumed + maxReceipts * receiptEntrySize) govStateSize |>.mp rfl) oPtr)) (Nat.le_refl _))
        (memPreservesRangeSub hO5.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offConsumedLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
      have hSrc5 : memPreservesRange mem m5 sPtr (sPtr + govStateSize) :=
        match hDisjSO with
        | Or.inl hL => memPreservesRangeSub hPreAll5 (Nat.zero_le _) hL
        | Or.inr hR => memPreservesRangeSub hPostAll5 hR hS.1
      have hSeqL5 : loadU64LE m5 (sPtr + offSeq) = some s.seq :=
        loadU64LEPreserves hSrc5 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
      obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
        execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls2 m5 hPg5' h0_2 h2_2 hSP32 hOP32 hOEnd hSeqL5 hNoOv.2.2
      have hO6 := memPreservesOutsideOfStore hStoreSeq
      refine ⟨mOut, ls2, ?_, hPgOut.trans (hPg5.trans (hPg4.trans (hPg3.trans (hPgL.trans (hPgR.trans (hPg2.trans (hPg1.trans hPgCp))))))),
        memHasGovStateSetSeq hS5 hStoreSeq hNoOv.2.2,
        memPreservesRangeTrans hPreAll5 (memPreservesRangeSub hO6.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
        memPreservesRangeTrans hPostAll5 (memPreservesRangeSub hO6.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
      rw [hPre, hC]; dsimp only [Bool.not, cond]
      rw [execInstrsAppend, hCp]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
      rw [execInstrsAppend, hSt1]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
      rw [execInstrsAppend, hSt2]; dsimp only
      rw [execInstrsAppend, hRep]; dsimp only
      rw [execInstrsAppend, hApp]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2L]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ h7L]; dsimp only
      rw [execInstrsAppend, execCallVoid_i_l hH.2.2.1 rfl rfl rfl f _ _ _ _ _ _ hDr]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 6 _ h6L]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2L]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offConsumed _ (constLtU32 offConsumed rfl)]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offConsumed _ _ _ hOP32 (constLtU32 offConsumed rfl) hCBase32]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0L]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offConsumedLen sPtr curCons _ _ _ hSP32 hConsLen3]; dsimp only
      rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curCons) _ lsL ls2 m3 hS10_2]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curCons _ _ _ hCons32]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) receiptEntrySize _ (constLtU32 receiptEntrySize rfl)]; dsimp only
      rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curCons receiptEntrySize _ _ _ hCons32 (constLtU32 receiptEntrySize rfl) hConsMul32]; dsimp only
      rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) cBase (curCons * receiptEntrySize) _ _ _ hCBase32 hConsMul32 hCEntry32]; dsimp only
      rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) receiptEntryWords _ (constLtU32 receiptEntryWords rfl)]; dsimp only
      rw [execInstrsAppend, execCallVoid_3i hH.1 rfl rfl rfl f _ _ _ _ ls2 m3 m4 ⟨_, Or.inl hCw⟩]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_2]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_2]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curCons 1]; dsimp only
      rw [i64MaskId hCons64, i64MaskId (ltU64 1 rfl), i64MaskId hCons1_64]
      rw [execInstrsAppend, hSt5]; dsimp only
      exact hBump

set_option maxRecDepth 2048 in
private theorem execAct2Ok (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState)
    (aid : Nat) (deps : List Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr (.fenceCommit aid deps))
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s (.fenceCommit aid deps)) :
    match govStepExec s (.fenceCommit aid deps) with
    | some s' =>
      ∃ memOut ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 2,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct2 = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
        memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      ∃ ls',
        execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 2,
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          wasmAct2 = .ret { stack := [.i64 2], locals := ls', mem := mem } := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hOP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hOEnd)
  have hDepsLen := hA.2.2.1
  have hAid64 := loadU64LELt hA.2.2.2.1
  have hDepsLenL := hA.2.2.2.2.1
  have hDeps := hA.2.2.2.2.2
  have hDepsLen32 : deps.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans hDepsLen (natBleTrueIff _ _ |>.mp rfl))
  have hDepsLen64 : deps.length < u64Mod := Nat.lt_of_le_of_lt hDepsLen (ltU64 maxInnerDeps rfl)
  have hDepsEnd : aPtr + offActDeps + deps.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) hA.1
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hEpL : loadU64LE mem (sPtr + offStageEpoch) = some s.stageEpoch := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some s.worldFront.lineageAncestry.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hUsedLenL : loadU64LE mem (sPtr + offUsedAidLen) = some s.usedAttemptIds.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hPendLenL : loadU64LE mem (sPtr + offPendingLen) = some s.pending.length := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hUsedLe : s.usedAttemptIds.length ≤ maxUsedAids := by rcases hS with ⟨_, _, _, _, _, _, h, _⟩; exact h
  have hPendLe : s.pending.length ≤ maxPending := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hUsedList : memHasNatList mem (sPtr + offUsedAids) s.usedAttemptIds := by rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hSeq64 := loadU64LELt hSeqL; have hEp64 := loadU64LELt hEpL
  have hLin64 := loadU64LELt hLinLenL; have hUsed64 := loadU64LELt hUsedLenL; have hPend64 := loadU64LELt hPendLenL
  have hSumLinFit : s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage := hNoOv.1
  have hSumLin64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod := Nat.lt_of_le_of_lt hSumLinFit (ltU64 maxLineage rfl)
  have hPendLt : s.pending.length < maxPending := hNoOv.2.1
  have hUsedLt : s.usedAttemptIds.length < maxUsedAids := hNoOv.2.2.1
  have hSeqOv : s.seq + 1 < u64Mod := hNoOv.2.2.2
  have hPend1_64 : s.pending.length + 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hPendLt) (ltU64 maxPending rfl)
  have hUsed1_64 : s.usedAttemptIds.length + 1 < u64Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hUsedLt) (ltU64 maxUsedAids rfl)
  have hPend32 : s.pending.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_of_lt hPendLt) (natBleTrueIff _ _ |>.mp rfl))
  have hUsed32 : s.usedAttemptIds.length < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.le_of_lt hUsedLt) (natBleTrueIff _ _ |>.mp rfl))
  have hPendMul32 : s.pending.length * pendingEntrySize < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right pendingEntrySize (Nat.le_of_lt hPendLt)) (natBleTrueIff _ _ |>.mp rfl))
  have hUsedMul32 : s.usedAttemptIds.length * 8 < u32Mod := ltU32OfLeGovPage (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_lt hUsedLt)) (natBleTrueIff _ _ |>.mp rfl))
  have hUsedSrcEnd : sPtr + offUsedAids + s.usedAttemptIds.length * 8 ≤ govMemPageBytes := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hUsedLe) _) (natBleTrueIff _ _ |>.mp rfl)) sPtr) hS.1
  have hUsedSrc32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUsedSrcEnd)
  have hH := execGovHelpersReady
  let ls0 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 2, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
  let ls1 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 2, .i32 deps.length, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | succ f =>
    have hV5 := execV5FenceEnabledOk verifiedGovExecWasmModule f sPtr s mem govHelpersReady hS
      (Nat.le_of_succ_le_succ (Nat.le_trans (by rw [depFuelMaxDepsEq]; exact natBleTrueIff (maxActiveDeps + 936 + 4 + 1) govStepExecFuelBound |>.mp rfl) hFuel))
    have hAV := execAllValidDepsOk verifiedGovExecWasmModule f sPtr (aPtr + offActDeps) s deps mem govHelpersReady hS hDepsEnd hDeps
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hDepsLen (depFuelBound maxDeps)) 2) (by rw [depFuelMaxDepsEq]; exact Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxInnerDeps + 936 + 2 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
    have hHA := execHasAttemptIdOk verifiedGovExecWasmModule f sPtr aid s mem hS hAid64
      (Nat.le_trans (Nat.add_le_add_right hPendLe 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxPending + 1 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
    have hCN := execContainsNatOk verifiedGovExecWasmModule f (sPtr + offUsedAids) aid s.usedAttemptIds mem hUsedSrcEnd hAid64 hUsedList
      (Nat.le_trans (Nat.add_le_add_right hUsedLe 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxUsedAids + 1 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
    have hPre : execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls0, mem := mem } wasmAct2 =
        match !(v5FenceEnabled s) with
        | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
        | false =>
          match !(allValidDeps s.depRegistry s.worldFront deps) with
          | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
          | false =>
            match hasAttemptId aid s.pending with
            | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
            | false =>
              match containsNat aid s.usedAttemptIds with
              | true => .ret { stack := [.i64 2], locals := ls1, mem := mem }
              | false => execInstrs verifiedGovExecWasmModule (f + 1) { stack := [], locals := ls1, mem := mem }
                  (wasmCopyState ++
                  ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offAvailTag] ++
                  ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offAvailAid] ++
                  (wasmAppendLineageFromActDeps ++
                  ([.localGet 2] ++ ([.i32Const offPending] ++ ([.i32Add] ++
                  ([.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
                  ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
                  ([.localGet 7] ++ ([.i64Store 0] ++
                  ([.localGet 5] ++ ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ ([.i64Store 8] ++
                  ([.localGet 5] ++ ([.i64Const 0] ++ ([.i64Store 16] ++
                  ([.localGet 5] ++ ([.localGet 0] ++ ([.i64Load offSeq] ++ ([.i64Store 24] ++
                  ([.localGet 5] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i64Store 32] ++
                  ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
                  ([.localGet 5] ++ ([.i32Const 40] ++ ([.i32Add] ++
                  ([.localGet 4] ++ ([.call fnIdxCopyWords] ++
                  ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offPendingLen] ++
                  ([.localGet 2] ++ ([.i32Const offUsedAids] ++ ([.i32Add] ++
                  ([.localGet 0] ++ ([.i64Load offUsedAidLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
                  ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++
                  ([.localGet 7] ++ ([.i64Store 0] ++
                  ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offUsedAidLen] ++
                  (wasmBumpSeq ++ [.i64Const 1, .ret]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
      have hEq : wasmAct2 =
          wasmCheckActionDepsLen ++
          ([.localGet 0] ++ ([.i64Load offLineageLen] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i64Add] ++
          ([.i64Const maxLineage] ++ ([.i64GtU] ++ ([.ifElse .empty [.i64Const 0, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.i64Const maxPending] ++ ([.i64GeU] ++
          ([.ifElse .empty [.i64Const 0, .ret] []] ++
          ([.localGet 0] ++ ([.i64Load offUsedAidLen] ++ ([.i64Const maxUsedAids] ++ ([.i64GeU] ++
          ([.ifElse .empty [.i64Const 0, .ret] []] ++
          (wasmSeqOverflowCheck ++
          ([.localGet 1] ++ ([.i64Load offActArg0] ++ ([.localSet 7] ++
          ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i32WrapI64] ++ ([.localSet 4] ++
          ([.localGet 0] ++ ([.call fnIdxV5FenceEnabled] ++ ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++ ([.localGet 4] ++
          ([.call fnIdxAllValidDeps] ++ ([.i32Eqz] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.localGet 7] ++ ([.call fnIdxHasAttemptId] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          ([.localGet 0] ++ ([.i32Const offUsedAids] ++ ([.i32Add] ++
          ([.localGet 0] ++ ([.i64Load offUsedAidLen] ++ ([.i32WrapI64] ++ ([.localGet 7] ++
          ([.call fnIdxContainsNat] ++ ([.ifElse .empty [.i64Const 2, .ret] []] ++
          (wasmCopyState ++
          ([.localGet 2] ++ ([.i64Const 1] ++ ([.i64Store offAvailTag] ++
          ([.localGet 2] ++ ([.localGet 7] ++ ([.i64Store offAvailAid] ++
          (wasmAppendLineageFromActDeps ++
          ([.localGet 2] ++ ([.i32Const offPending] ++ ([.i32Add] ++
          ([.localGet 0] ++ ([.i64Load offPendingLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
          ([.i32Const pendingEntrySize] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 5] ++
          ([.localGet 7] ++ ([.i64Store 0] ++
          ([.localGet 5] ++ ([.localGet 0] ++ ([.i64Load offStageEpoch] ++ ([.i64Store 8] ++
          ([.localGet 5] ++ ([.i64Const 0] ++ ([.i64Store 16] ++
          ([.localGet 5] ++ ([.localGet 0] ++ ([.i64Load offSeq] ++ ([.i64Store 24] ++
          ([.localGet 5] ++ ([.localGet 1] ++ ([.i64Load offActDepsLen] ++ ([.i64Store 32] ++
          ([.localGet 1] ++ ([.i32Const offActDeps] ++ ([.i32Add] ++
          ([.localGet 5] ++ ([.i32Const 40] ++ ([.i32Add] ++
          ([.localGet 4] ++ ([.call fnIdxCopyWords] ++
          ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offPendingLen] ++
          ([.localGet 2] ++ ([.i32Const offUsedAids] ++ ([.i32Add] ++
          ([.localGet 0] ++ ([.i64Load offUsedAidLen] ++ ([.localTee 10] ++ ([.i32WrapI64] ++
          ([.i32Const 8] ++ ([.i32Mul] ++ ([.i32Add] ++
          ([.localGet 7] ++ ([.i64Store 0] ++
          ([.localGet 2] ++ ([.localGet 10] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Store offUsedAidLen] ++
          (wasmBumpSeq ++ [.i64Const 1, .ret])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
        dsimp only [wasmAct2, wasmSeqOverflowCheck, wasmCopyState, wasmBumpSeq]; rfl
      let lsA : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 2, .i32 0, .i32 0, .i32 0, .i64 aid, .i64 0, .i64 0, .i64 0]
      rw [hEq]
      rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule (f + 1) aPtr deps ls0 mem rfl hAP32 hDepsLen hDepsLenL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offLineageLen sPtr _ _ _ _ hSP32 hLinLenL]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
      rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) s.worldFront.lineageAncestry.length deps.length]; dsimp only
      rw [i64MaskId hLin64, i64MaskId hDepsLen64, i64MaskId hSumLin64]
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxLineage _ (ltU64 maxLineage rfl)]; dsimp only
      rw [execInstrsAppend, execI64GtU verifiedGovExecWasmModule (f + 1) _ maxLineage [] ls0 mem hSumLin64 (ltU64 maxLineage rfl)]; dsimp only
      rw [bltFalseOfLe hSumLinFit, execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offPendingLen sPtr s.pending.length _ _ _ hSP32 hPendLenL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxPending _ (ltU64 maxPending rfl)]; dsimp only
      rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule (f + 1) s.pending.length maxPending [] ls0 mem hPend64 (ltU64 maxPending rfl)]; dsimp only
      rw [show Nat.ble maxPending s.pending.length = false from by cases h : Nat.ble maxPending s.pending.length with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hPendLt)]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offUsedAidLen sPtr s.usedAttemptIds.length _ _ _ hSP32 hUsedLenL]; dsimp only
      rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) maxUsedAids _ (ltU64 maxUsedAids rfl)]; dsimp only
      rw [execInstrsAppend, execI64GeU verifiedGovExecWasmModule (f + 1) s.usedAttemptIds.length maxUsedAids [] ls0 mem hUsed64 (ltU64 maxUsedAids rfl)]; dsimp only
      rw [show Nat.ble maxUsedAids s.usedAttemptIds.length = false from by cases h : Nat.ble maxUsedAids s.usedAttemptIds.length with | false => rfl | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff _ _ |>.mp h) hUsedLt)]
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) false 0 [] ls0 mem u64ModPos]; dsimp only [cond]
      rw [execInstrsAppend, execSeqOverflowCheckOk verifiedGovExecWasmModule (f + 1) sPtr s.seq ls0 mem rfl hSP32 hSeqL hSeqOv]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActArg0 aPtr aid _ _ _ hAP32 hA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 7 (.i64 aid) [] ls0 lsA mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hDepsLenL]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) deps.length _ _ _ hDepsLen32]; dsimp only
      rw [execInstrsAppend, execLocalSet verifiedGovExecWasmModule (f + 1) 4 (.i32 deps.length) [] lsA ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execCallI32_i hH.2.2.2.2.2.2.1 rfl rfl rfl f _ _ ls1 mem mem _ hV5]; dsimp only
      rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (v5FenceEnabled s) [] ls1 mem]; dsimp only
      rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(v5FenceEnabled s)) 2 [] ls1 mem (ltU64 2 rfl)]
      cases v5FenceEnabled s with
      | false => rfl
      | true =>
        dsimp only [Bool.not, cond]
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ rfl]; dsimp only
        rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
        rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd))]; dsimp only
        rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 4 _ rfl]; dsimp only
        rw [execInstrsAppend, execCallI32_3i hH.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ ls1 mem mem _ hAV]; dsimp only
        rw [execInstrsAppend, execI32EqzBool verifiedGovExecWasmModule (f + 1) (allValidDeps s.depRegistry s.worldFront deps) [] ls1 mem]; dsimp only
        rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (!(allValidDeps s.depRegistry s.worldFront deps)) 2 [] ls1 mem (ltU64 2 rfl)]
        cases allValidDeps s.depRegistry s.worldFront deps with
        | false => rfl
        | true =>
          dsimp only [Bool.not, cond]
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
          rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
          rw [execInstrsAppend, execCallI32_i_l hH.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ ls1 mem mem _ hHA]; dsimp only
          rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (hasAttemptId aid s.pending) 2 [] ls1 mem (ltU64 2 rfl)]
          cases hasAttemptId aid s.pending with
          | true => rfl
          | false =>
            dsimp only [cond]
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offUsedAids _ (constLtU32 offUsedAids rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) sPtr offUsedAids _ _ _ hSP32 (constLtU32 offUsedAids rfl) hUsedSrc32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offUsedAidLen sPtr s.usedAttemptIds.length _ _ _ hSP32 hUsedLenL]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) s.usedAttemptIds.length _ _ _ hUsed32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
            rw [execInstrsAppend, execCallI32_2i_l hH.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl f _ _ _ _ ls1 mem mem _ hCN]; dsimp only
            rw [execInstrsAppend, execIfElseBoolRetI64Val verifiedGovExecWasmModule (f + 1) (containsNat aid s.usedAttemptIds) 2 [] ls1 mem (ltU64 2 rfl)]
            cases containsNat aid s.usedAttemptIds <;> rfl
    dsimp only [govStepExec]
    cases hV : v5FenceEnabled s with
    | false => exact ⟨ls1, by rw [hPre, hV]; rfl⟩
    | true =>
      cases hAv : allValidDeps s.depRegistry s.worldFront deps with
      | false => exact ⟨ls1, by rw [hPre, hV, hAv]; rfl⟩
      | true =>
        cases hHa : hasAttemptId aid s.pending with
        | true => exact ⟨ls1, by rw [hPre, hV, hAv, hHa]; rfl⟩
        | false =>
          cases hCn : containsNat aid s.usedAttemptIds with
          | true => exact ⟨ls1, by rw [hPre, hV, hAv, hHa, hCn]; rfl⟩
          | false =>
            dsimp only [Bool.and, Bool.not, cond]
            obtain ⟨mCp, hCp, hPgCp, hSCp, hPreCp, hPostCp⟩ :=
              execCopyStateOk verifiedGovExecWasmModule (f + 1) sPtr oPtr s mem hH.1 rfl hPages hS hOEnd hDisjSO
                (Nat.le_trans (natBleTrueIff _ _ |>.mp rfl) hFuel) ls1 rfl rfl
            have hPgCp' : 1 ≤ mCp.pages := hPgCp.symm ▸ hPages
            obtain ⟨m1, hSt1, hPg1, hStore1⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailTag oPtr 1 [] ls1 mCp hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPgCp'))
            rw [i64MaskId (ltU64 1 rfl)] at hStore1
            have hPg1' : 1 ≤ m1.pages := hPg1.symm ▸ hPgCp'
            obtain ⟨m2, hSt2, hPg2, hStore2⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offAvailAid oPtr aid [] ls1 m1 hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg1'))
            rw [i64MaskId hAid64] at hStore2
            have hS2 := memHasGovStateSetAvail hSCp hStore1 hStore2 (av := .lockedBy aid) (ltU64 1 rfl) hAid64
            have hPg2' : 1 ≤ m2.pages := hPg2.symm ▸ hPg1'
            have hO1 := memPreservesOutsideOfStore hStore1; have hO2 := memPreservesOutsideOfStore hStore2
            have hPre2 := memPreservesRangeTrans hPreCp (memPreservesRangeTrans (memPreservesRangeSub hO1.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO2.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))
            have hPost2 := memPreservesRangeTrans hPostCp (memPreservesRangeTrans (memPreservesRangeSub hO1.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailTag + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))
              (memPreservesRangeSub hO2.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offAvailAid + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
            have hA2 := memHasGovStatePreservesAction hA hDisjAO hPre2 hPost2
            have hSSrc2 := memHasGovStatePreserves (match hDisjSO with
              | Or.inl hL => memPreservesRangeSub hPre2 (Nat.zero_le _) hL
              | Or.inr hR => memPreservesRangeSub hPost2 hR hS.1) (Nat.le_refl _) (Nat.le_refl _) hS
            obtain ⟨lsL, mL, hApp, hPgL, hSL, hPreL, hPostL, hGetL, h4L, hLenL⟩ :=
              execAppendLineageFromActDepsOk (f + 1) sPtr aPtr oPtr s _ deps ls1 m2 hPg2' hSSrc2 hS2 rfl hA2.1 hDisjAO hDepsLen hSumLinFit hA2.2.2.2.2.1 hA2.2.2.2.2.2
                (Nat.le_trans (natBleTrueIff (maxInnerDeps + 2) govStepExecFuelBound |>.mp rfl) hFuel)
                rfl rfl rfl rfl
            have hPgL' : 1 ≤ mL.pages := hPgL.symm ▸ hPg2'
            have hPreAllL := memPreservesRangeTrans hPre2 hPreL
            have hPostAllL := memPreservesRangeTrans hPost2 hPostL
            have h0L := (hGetL 0 (by decide) (by decide) (by decide)).trans rfl
            have h1L := (hGetL 1 (by decide) (by decide) (by decide)).trans rfl
            have h2L := (hGetL 2 (by decide) (by decide) (by decide)).trans rfl
            have h7L := (hGetL 7 (by decide) (by decide) (by decide)).trans rfl
            have hSrcL : memPreservesRange mem mL sPtr (sPtr + govStateSize) :=
              match hDisjSO with
              | Or.inl hL => memPreservesRangeSub hPreAllL (Nat.zero_le _) hL
              | Or.inr hR => memPreservesRangeSub hPostAllL hR hS.1
            have hPendLenL' : loadU64LE mL (sPtr + offPendingLen) = some s.pending.length :=
              loadU64LEPreserves hSrcL (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hPendLenL
            have hEpL' : loadU64LE mL (sPtr + offStageEpoch) = some s.stageEpoch :=
              loadU64LEPreserves hSrcL (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hEpL
            have hSeqL' : loadU64LE mL (sPtr + offSeq) = some s.seq :=
              loadU64LEPreserves hSrcL (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
            have hOldPendL : memHasPendingList mL (oPtr + offPending) s.pending := by rcases hSL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact h
            -- Append pending entry at oPtr + offPending + curPend * pendingEntrySize
            let curPend := s.pending.length
            let pBase := oPtr + offPending
            let ePtr := pBase + curPend * pendingEntrySize
            have hPBaseEnd : pBase + maxPending * pendingEntrySize ≤ govMemPageBytes := by
              rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hOEnd
            have hPEntryEnd : ePtr + pendingEntrySize ≤ pBase + maxPending * pendingEntrySize := by
              have hStep : curPend * pendingEntrySize + pendingEntrySize = (curPend + 1) * pendingEntrySize := by rw [addMulSplit, Nat.one_mul]
              rw [Nat.add_assoc, hStep]; exact Nat.add_le_add_left (Nat.mul_le_mul_right pendingEntrySize (Nat.succ_le_of_lt hPendLt)) _
            have hPEntryEndPg := Nat.le_trans hPEntryEnd hPBaseEnd
            have hPBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hPBaseEnd)
            have hEPtr32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hPEntryEndPg)
            have hEPtr40End : ePtr + 40 + deps.length * 8 ≤ ePtr + pendingEntrySize := by
              rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) 40) (natBleTrueIff (40 + maxInnerDeps * 8) pendingEntrySize |>.mp rfl)) ePtr
            have hEPtr40EndPg := Nat.le_trans hEPtr40End hPEntryEndPg
            have hEPtr40_32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hEPtr40EndPg)
            obtain ⟨ls2, hS10_2, _⟩ := listSetSomeOfLt lsL 10 (.i64 curPend) (hLenL ▸ natBltTrueIff.mp (rfl : Nat.blt 10 11 = true))
            have hL2 : ls2.length = 11 := (listSetLength lsL ls2 10 _ hS10_2).trans hLenL
            obtain ⟨ls3, hS5_3, _⟩ := listSetSomeOfLt ls2 5 (.i32 ePtr) (hL2 ▸ natBltTrueIff.mp (rfl : Nat.blt 5 11 = true))
            have hL3 : ls3.length = 11 := (listSetLength ls2 ls3 5 _ hS5_3).trans hL2
            have h0_3 := (listGetOptSetNe ls2 ls3 5 0 _ hS5_3 (by decide)).trans ((listGetOptSetNe lsL ls2 10 0 _ hS10_2 (by decide)).trans h0L)
            have h1_3 := (listGetOptSetNe ls2 ls3 5 1 _ hS5_3 (by decide)).trans ((listGetOptSetNe lsL ls2 10 1 _ hS10_2 (by decide)).trans h1L)
            have h2_3 := (listGetOptSetNe ls2 ls3 5 2 _ hS5_3 (by decide)).trans ((listGetOptSetNe lsL ls2 10 2 _ hS10_2 (by decide)).trans h2L)
            have h4_3 := (listGetOptSetNe ls2 ls3 5 4 _ hS5_3 (by decide)).trans ((listGetOptSetNe lsL ls2 10 4 _ hS10_2 (by decide)).trans h4L)
            have h5_3 := listGetOptSetSelf ls2 ls3 5 _ hS5_3
            have h7_3 := (listGetOptSetNe ls2 ls3 5 7 _ hS5_3 (by decide)).trans ((listGetOptSetNe lsL ls2 10 7 _ hS10_2 (by decide)).trans h7L)
            have h10_3 := (listGetOptSetNe ls2 ls3 5 10 _ hS5_3 (by decide)).trans (listGetOptSetSelf lsL ls2 10 _ hS10_2)
            obtain ⟨m3, hSt3, hPg3, hStore3⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 0 ePtr aid [] ls3 mL hEPtr32
              (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 pendingEntrySize |>.mp rfl) ePtr) hPEntryEndPg) (memByteSizeGePage hPgL'))
            rw [Nat.add_zero, i64MaskId hAid64] at hStore3
            have hPg3' : 1 ≤ m3.pages := hPg3.symm ▸ hPgL'
            obtain ⟨m4, hSt4, hPg4, hStore4⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 8 ePtr s.stageEpoch [] ls3 m3 hEPtr32
              (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 pendingEntrySize |>.mp rfl) ePtr) hPEntryEndPg) (memByteSizeGePage hPg3'))
            rw [i64MaskId hEp64] at hStore4
            have hPg4' : 1 ≤ m4.pages := hPg4.symm ▸ hPg3'
            obtain ⟨m5, hSt5, hPg5, hStore5⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 16 ePtr 0 [] ls3 m4 hEPtr32
              (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 pendingEntrySize |>.mp rfl) ePtr) hPEntryEndPg) (memByteSizeGePage hPg4'))
            rw [i64MaskId (ltU64 0 rfl)] at hStore5
            have hPg5' : 1 ≤ m5.pages := hPg5.symm ▸ hPg4'
            obtain ⟨m6, hSt6, hPg6, hStore6⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 24 ePtr s.seq [] ls3 m5 hEPtr32
              (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 pendingEntrySize |>.mp rfl) ePtr) hPEntryEndPg) (memByteSizeGePage hPg5'))
            rw [i64MaskId hSeq64] at hStore6
            have hPg6' : 1 ≤ m6.pages := hPg6.symm ▸ hPg5'
            obtain ⟨m7, hSt7, hPg7, hStore7⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 32 ePtr deps.length [] ls3 m6 hEPtr32
              (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 pendingEntrySize |>.mp rfl) ePtr) hPEntryEndPg) (memByteSizeGePage hPg6'))
            rw [i64MaskId hDepsLen64] at hStore7
            have hPg7' : 1 ≤ m7.pages := hPg7.symm ▸ hPg6'
            have hO3 := memPreservesOutsideOfStore hStore3
            have hO4 := memPreservesOutsideOfStore hStore4
            have hO5 := memPreservesOutsideOfStore hStore5
            have hO6 := memPreservesOutsideOfStore hStore6
            have hO7 := memPreservesOutsideOfStore hStore7
            have hKeepE3_7 : memPreservesRange mL m7 0 ePtr :=
              memPreservesRangeTrans hO3.1 (memPreservesRangeTrans (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO6.1 (Nat.le_refl 0) (Nat.le_add_right _ _))
                    (memPreservesRangeSub hO7.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))))
            have hPostE3_7 : memPreservesRange mL m7 (ePtr + 40) govMemPageBytes :=
              memPreservesRangeTrans (memPreservesRangeSub hO3.2 (Nat.add_le_add_left (natBleTrueIff 8 40 |>.mp rfl) ePtr) (Nat.le_refl _))
                (memPreservesRangeTrans (memPreservesRangeSub hO4.2 (Nat.add_le_add_left (natBleTrueIff 16 40 |>.mp rfl) ePtr) (Nat.le_refl _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO5.2 (Nat.add_le_add_left (natBleTrueIff 24 40 |>.mp rfl) ePtr) (Nat.le_refl _))
                    (memPreservesRangeTrans (memPreservesRangeSub hO6.2 (Nat.add_le_add_left (natBleTrueIff 32 40 |>.mp rfl) ePtr) (Nat.le_refl _))
                      hO7.2)))
            have hPreAll7 := memPreservesRangeTrans hPreAllL (memPreservesRangeSub hKeepE3_7 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
            have hPostAll7 := memPreservesRangeTrans hPostAllL (memPreservesRangeSub hPostE3_7
              (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr))) (Nat.le_refl _))
            have hAct7 := memHasGovStatePreservesAction hA hDisjAO hPreAll7 hPostAll7
            have hEpL3 : loadU64LE m3 (sPtr + offStageEpoch) = some s.stageEpoch :=
              loadU64LEPreserves (match hDisjSO with
                | Or.inl hL => memPreservesRangeSub hO3.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                | Or.inr hR => memPreservesRangeSub hO3.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hR))) hS.1)
                (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hEpL'
            have hSeqL5 : loadU64LE m5 (sPtr + offSeq) = some s.seq :=
              loadU64LEPreserves (memPreservesRangeTrans
                (match hDisjSO with
                 | Or.inl hL => memPreservesRangeSub hO3.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                 | Or.inr hR => memPreservesRangeSub hO3.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hR))) hS.1)
                (memPreservesRangeTrans
                  (match hDisjSO with
                   | Or.inl hL => memPreservesRangeSub hO4.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
                   | Or.inr hR => memPreservesRangeSub hO4.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hR))) hS.1)
                  (match hDisjSO with
                   | Or.inl hL => memPreservesRangeSub hO5.1 (Nat.zero_le _) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
                   | Or.inr hR => memPreservesRangeSub hO5.2 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr) hR))) hS.1)))
                (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL'
            have hAct6 := memHasGovStatePreservesAction hA hDisjAO
              (memPreservesRangeTrans hPreAllL (memPreservesRangeSub
                (memPreservesRangeTrans hO3.1 (memPreservesRangeTrans (memPreservesRangeSub hO4.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.le_refl 0) (Nat.le_add_right _ _)) (memPreservesRangeSub hO6.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))))
                (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
              (memPreservesRangeTrans hPostAllL (memPreservesRangeSub
                (memPreservesRangeTrans (memPreservesRangeSub hO3.2 (Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) ePtr) (Nat.le_refl _))
                  (memPreservesRangeTrans (memPreservesRangeSub hO4.2 (Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) ePtr) (Nat.le_refl _))
                    (memPreservesRangeTrans (memPreservesRangeSub hO5.2 (Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) ePtr) (Nat.le_refl _)) hO6.2)))
                (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr))) (Nat.le_refl _)))
            have hDisjDP : aPtr + offActDeps + deps.length * 8 ≤ ePtr + 40 ∨ ePtr + 40 + deps.length * 8 ≤ aPtr + offActDeps :=
              match hDisjAO with
              | Or.inl hL => Or.inl (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hDepsLen) _) (natBleTrueIff _ _ |>.mp rfl)) aPtr) (Nat.le_trans hL (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
              | Or.inr hR => Or.inr (Nat.le_trans (Nat.le_trans hEPtr40End (Nat.le_trans hPEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr))) (Nat.le_trans hR (Nat.le_add_right _ _)))
            obtain ⟨_, m8, hCw, hPg8, hPre8, hPost8, hCop8⟩ :=
              execCopyWordsOk verifiedGovExecWasmModule f (aPtr + offActDeps) (ePtr + 40) deps.length m7
                hDepsEnd hEPtr40EndPg hDisjDP hPg7'
                (Nat.le_trans (Nat.add_le_add_right hDepsLen 1) (Nat.le_of_succ_le_succ (Nat.le_trans (natBleTrueIff (maxInnerDeps + 1 + 1) govStepExecFuelBound |>.mp rfl) hFuel)))
            have hPg8' : 1 ≤ m8.pages := hPg8.symm ▸ hPg7'
            have hPendHdr0 : loadU64LE m8 ePtr = some aid :=
              loadU64LEPreserves (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 40 |>.mp rfl) ePtr)) (Nat.le_refl _) (Nat.le_refl _)
                (loadU64LEPreserves (memPreservesRangeTrans (memPreservesRangeSub hO4.1 (Nat.zero_le _) (Nat.le_refl _)) (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) ePtr)) (memPreservesRangeTrans (memPreservesRangeSub hO6.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) ePtr)) (memPreservesRangeSub hO7.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) ePtr)))))
                  (Nat.le_refl _) (Nat.le_refl _) (by rw [loadU64LEStoreU64LESelf hStore3, i64MaskId hAid64]))
            have hPendHdr8 : loadU64LE m8 (ePtr + 8) = some s.stageEpoch :=
              loadU64LEPreserves (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 16 40 |>.mp rfl) ePtr)) (Nat.le_refl _) (Nat.le_refl _)
                (loadU64LEPreserves (memPreservesRangeTrans (memPreservesRangeSub hO5.1 (Nat.zero_le _) (Nat.le_refl _)) (memPreservesRangeTrans (memPreservesRangeSub hO6.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) ePtr)) (memPreservesRangeSub hO7.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) ePtr))))
                  (Nat.le_refl _) (Nat.le_refl _) (by rw [loadU64LEStoreU64LESelf hStore4, i64MaskId hEp64]))
            have hPendHdr16 : loadU64LE m8 (ePtr + 16) = some 0 :=
              loadU64LEPreserves (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 24 40 |>.mp rfl) ePtr)) (Nat.le_refl _) (Nat.le_refl _)
                (loadU64LEPreserves (memPreservesRangeTrans (memPreservesRangeSub hO6.1 (Nat.zero_le _) (Nat.le_refl _)) (memPreservesRangeSub hO7.1 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) ePtr)))
                  (Nat.le_refl _) (Nat.le_refl _) (by rw [loadU64LEStoreU64LESelf hStore5, i64MaskId (ltU64 0 rfl)]))
            have hPendHdr24 : loadU64LE m8 (ePtr + 24) = some s.seq :=
              loadU64LEPreserves (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 32 40 |>.mp rfl) ePtr)) (Nat.le_refl _) (Nat.le_refl _)
                (loadU64LEPreserves (memPreservesRangeSub hO7.1 (Nat.zero_le _) (Nat.le_refl _))
                  (Nat.le_refl _) (Nat.le_refl _) (by rw [loadU64LEStoreU64LESelf hStore6, i64MaskId hSeq64]))
            have hPendHdr32 : loadU64LE m8 (ePtr + 32) = some deps.length :=
              loadU64LEPreserves (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _)
                (by rw [loadU64LEStoreU64LESelf hStore7, i64MaskId hDepsLen64])
            let newP : PendingAttempt := { attemptId := aid, stageEpoch := s.stageEpoch, stage := .locallyQueued, deps := deps, fenceSeq := s.seq }
            have hNewPendEntry8 : memHasPending m8 ePtr newP :=
              ⟨hDepsLen, hPendHdr0, hPendHdr8, hPendHdr16, hPendHdr24, hPendHdr32, memHasNatListCopy hAct7.2.2.2.2.2 hCop8⟩
            have hOldPend8 : memHasPendingList m8 pBase s.pending :=
              memHasPendingListPreserves (memPreservesRangeTrans hKeepE3_7 (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.le_add_right _ _))) (Nat.zero_le _) (Nat.le_refl _) hOldPendL
            have hPendApp8 : memHasPendingList m8 pBase (s.pending ++ [newP]) :=
              memHasPendingListAppend hOldPend8 hNewPendEntry8
            obtain ⟨m9, hSt9, hPg9, hStore9⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offPendingLen oPtr (curPend + 1) [] ls3 m8 hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg8'))
            rw [i64MaskId hPend1_64] at hStore9
            have hPg9' : 1 ≤ m9.pages := hPg9.symm ▸ hPg8'
            have hO9 := memPreservesOutsideOfStore hStore9
            have hPendLenArr : oPtr + offPendingLen + 8 ≤ pBase := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) offPending |>.mp rfl) oPtr
            have hS9 := memHasGovStateSetPending hSL (ps' := s.pending ++ [newP])
              (by rw [lengthAppend]; exact Nat.succ_le_of_lt hPendLt)
              (by rw [loadU64LEStoreU64LESelf hStore9, i64MaskId hPend1_64, lengthAppend]; rfl)
              (memHasPendingListPreserves hO9.2 hPendLenArr (by rw [lengthAppend, show [newP].length = 1 from rfl, addMulSplit, Nat.one_mul, ← Nat.add_assoc]; exact hPEntryEndPg) hPendApp8)
              (memPreservesRangeTrans (memPreservesRangeTrans (memPreservesRangeSub hKeepE3_7 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offPendingLen offPending |>.mp rfl) oPtr) (Nat.le_add_right _ _))) (memPreservesRangeSub hPre8 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offPendingLen offPending |>.mp rfl) oPtr) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))) hO9.1)
              (memPreservesRangeTrans (memPreservesRangeTrans (memPreservesRangeSub hKeepE3_7 (Nat.zero_le _) (Nat.le_add_right _ _)) (memPreservesRangeSub hPre8 (Nat.zero_le _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) (memPreservesRangeSub hO9.2 (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _) hPBaseEnd)))
              (memPreservesRangeTrans (memPreservesRangeTrans (memPreservesRangeSub hPostE3_7 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 pendingEntrySize |>.mp rfl) ePtr) hPEntryEnd) (Nat.le_refl _)) (memPreservesRangeSub hPost8 (Nat.le_trans hEPtr40End hPEntryEnd) (Nat.le_refl _))) (memPreservesRangeSub hO9.2 (Nat.le_trans hPendLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)))
            have hPreAll9 := memPreservesRangeTrans hPreAllL (memPreservesRangeTrans (memPreservesRangeSub hKeepE3_7 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right oPtr offPending) (Nat.le_add_right _ _))) (memPreservesRangeTrans (memPreservesRangeSub hPre8 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right oPtr offPending) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) (memPreservesRangeSub hO9.1 (Nat.le_refl 0) (Nat.le_add_right _ _))))
            have hPostAll9 := memPreservesRangeTrans hPostAllL (memPreservesRangeTrans (memPreservesRangeSub hPostE3_7 (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 pendingEntrySize |>.mp rfl) ePtr) (Nat.le_trans hPEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr))) (Nat.le_refl _))
              (memPreservesRangeTrans (memPreservesRangeSub hPost8 (Nat.le_trans hEPtr40End (Nat.le_trans hPEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPending + maxPending * pendingEntrySize) govStateSize |>.mp rfl) oPtr))) (Nat.le_refl _))
                (memPreservesRangeSub hO9.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offPendingLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))))
            have hSrc9 : memPreservesRange mem m9 sPtr (sPtr + govStateSize) :=
              match hDisjSO with
              | Or.inl hL => memPreservesRangeSub hPreAll9 (Nat.zero_le _) hL
              | Or.inr hR => memPreservesRangeSub hPostAll9 hR hS.1
            -- Append attemptId to usedAttemptIds
            have hUsedLen9 : loadU64LE m9 (sPtr + offUsedAidLen) = some s.usedAttemptIds.length :=
              loadU64LEPreserves hSrc9 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hUsedLenL
            have hOldUsed9 : memHasNatList m9 (oPtr + offUsedAids) s.usedAttemptIds := by rcases hS9 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
            let curUsed := s.usedAttemptIds.length
            let uBase := oPtr + offUsedAids
            let uEntry := uBase + curUsed * 8
            have hUBaseEnd : uBase + maxUsedAids * 8 ≤ govMemPageBytes := by
              rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff (offUsedAids + maxUsedAids * 8) govStateSize |>.mp rfl) oPtr) hOEnd
            have hUEntryEnd : uEntry + 8 ≤ uBase + maxUsedAids * 8 := by
              have hStep : curUsed * 8 + 8 = (curUsed + 1) * 8 := by rw [addMulSplit, Nat.one_mul]
              rw [Nat.add_assoc, hStep]; exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hUsedLt)) _
            have hUEntryEndPg := Nat.le_trans hUEntryEnd hUBaseEnd
            have hUBase32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUBaseEnd)
            have hUEntry32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hUEntryEndPg)
            obtain ⟨ls4, hS10_4, _⟩ := listSetSomeOfLt ls3 10 (.i64 curUsed) (hL3 ▸ natBltTrueIff.mp (rfl : Nat.blt 10 11 = true))
            have h0_4 := (listGetOptSetNe ls3 ls4 10 0 _ hS10_4 (by decide)).trans h0_3
            have h2_4 := (listGetOptSetNe ls3 ls4 10 2 _ hS10_4 (by decide)).trans h2_3
            have h7_4 := (listGetOptSetNe ls3 ls4 10 7 _ hS10_4 (by decide)).trans h7_3
            have h10_4 := listGetOptSetSelf ls3 ls4 10 _ hS10_4
            obtain ⟨m10, hSt10, hPg10, hStore10⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) 0 uEntry aid [] ls4 m9 hUEntry32
              (Nat.le_trans hUEntryEndPg (memByteSizeGePage hPg9'))
            rw [Nat.add_zero, i64MaskId hAid64] at hStore10
            have hPg10' : 1 ≤ m10.pages := hPg10.symm ▸ hPg9'
            obtain ⟨m11, hSt11, hPg11, hStore11⟩ := execI64StoreAt verifiedGovExecWasmModule (f + 1) offUsedAidLen oPtr (curUsed + 1) [] ls4 m10 hOP32
              (Nat.le_trans (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offUsedAidLen + 8) govStateSize |>.mp rfl) oPtr) hOEnd) (memByteSizeGePage hPg10'))
            rw [i64MaskId hUsed1_64] at hStore11
            have hPg11' : 1 ≤ m11.pages := hPg11.symm ▸ hPg10'
            have hO10 := memPreservesOutsideOfStore hStore10; have hO11 := memPreservesOutsideOfStore hStore11
            have hUsedLenArr : oPtr + offUsedAidLen + 8 ≤ uBase := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offUsedAidLen + 8) offUsedAids |>.mp rfl) oPtr
            have hNewUsed11 : memHasNatList m11 uBase (s.usedAttemptIds ++ [aid]) :=
              memHasNatListAppend
                (memHasNatListPreserves (memPreservesRangeTrans (memPreservesRangeSub hO10.1 (Nat.zero_le _) (Nat.le_refl _)) (memPreservesRangeSub hO11.2 hUsedLenArr (Nat.le_trans (Nat.le_add_right _ _) hUEntryEndPg))) (Nat.le_refl _) (Nat.le_refl _) hOldUsed9)
                ⟨loadU64LEPreserves (memPreservesRangeSub hO11.2 (Nat.le_trans hUsedLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)) (Nat.le_refl _) hUEntryEndPg (by rw [loadU64LEStoreU64LESelf hStore10, i64MaskId hAid64]), trivial⟩
            have hS11 := memHasGovStateSetUsedAids hS9 (us' := s.usedAttemptIds ++ [aid])
              (by rw [lengthAppend]; exact Nat.succ_le_of_lt hUsedLt)
              (by rw [loadU64LEStoreU64LESelf hStore11, i64MaskId hUsed1_64, lengthAppend]; rfl)
              hNewUsed11
              (memPreservesRangeTrans (memPreservesRangeSub hO10.1 (Nat.le_refl 0) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff offUsedAidLen offUsedAids |>.mp rfl) oPtr) (Nat.le_add_right _ _))) hO11.1)
              (memPreservesRangeTrans (memPreservesRangeSub hO10.1 (Nat.zero_le _) (Nat.le_add_right _ _)) (memPreservesRangeSub hO11.2 (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _) hUBaseEnd)))
              (memPreservesRangeTrans (memPreservesRangeSub hO10.2 hUEntryEnd (Nat.le_refl _)) (memPreservesRangeSub hO11.2 (Nat.le_trans hUsedLenArr (Nat.le_add_right _ _)) (Nat.le_refl _)))
            have hPreAll11 := memPreservesRangeTrans hPreAll9 (memPreservesRangeTrans (memPreservesRangeSub hO10.1 (Nat.le_refl 0) (Nat.le_trans (Nat.le_add_right oPtr offUsedAids) (Nat.le_add_right _ _))) (memPreservesRangeSub hO11.1 (Nat.le_refl 0) (Nat.le_add_right _ _)))
            have hPostAll11 := memPreservesRangeTrans hPostAll9 (memPreservesRangeTrans (memPreservesRangeSub hO10.2 (Nat.le_trans hUEntryEnd (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offUsedAids + maxUsedAids * 8) govStateSize |>.mp rfl) oPtr)) (Nat.le_refl _))
              (memPreservesRangeSub hO11.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offUsedAidLen + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _)))
            have hSrc11 : memPreservesRange mem m11 sPtr (sPtr + govStateSize) :=
              match hDisjSO with
              | Or.inl hL => memPreservesRangeSub hPreAll11 (Nat.zero_le _) hL
              | Or.inr hR => memPreservesRangeSub hPostAll11 hR hS.1
            have hSeqL11 : loadU64LE m11 (sPtr + offSeq) = some s.seq :=
              loadU64LEPreserves hSrc11 (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff _ _ |>.mp rfl) sPtr) hSeqL
            obtain ⟨mOut, hBump, hPgOut, hStoreSeq, _⟩ :=
              execBumpSeqRet1Ok verifiedGovExecWasmModule (f + 1) sPtr oPtr s.seq ls4 m11 hPg11' h0_4 h2_4 hSP32 hOP32 hOEnd hSeqL11 hSeqOv
            have hO12 := memPreservesOutsideOfStore hStoreSeq
            refine ⟨mOut, ls4, ?_, hPgOut.trans (hPg11.trans (hPg10.trans (hPg9.trans (hPg8.trans (hPg7.trans (hPg6.trans (hPg5.trans (hPg4.trans (hPg3.trans (hPgL.trans (hPg2.trans (hPg1.trans hPgCp)))))))))))),
              memHasGovStateSetSeq hS11 hStoreSeq hSeqOv,
              memPreservesRangeTrans hPreAll11 (memPreservesRangeSub hO12.1 (Nat.le_refl 0) (Nat.le_add_right _ _)),
              memPreservesRangeTrans hPostAll11 (memPreservesRangeSub hO12.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff (offSeq + 8) govStateSize |>.mp rfl) oPtr) (Nat.le_refl _))⟩
            rw [hPre, hV, hAv, hHa, hCn]; dsimp only [Bool.not, cond]
            rw [execInstrsAppend, hCp]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
            rw [execInstrsAppend, hSt1]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ rfl]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ rfl]; dsimp only
            rw [execInstrsAppend, hSt2]; dsimp only
            rw [execInstrsAppend, hApp]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2L]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offPending _ (constLtU32 offPending rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offPending _ _ _ hOP32 (constLtU32 offPending rfl) hPBase32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0L]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offPendingLen sPtr curPend _ _ _ hSP32 hPendLenL']; dsimp only
            rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curPend) _ lsL ls2 mL hS10_2]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curPend _ _ _ hPend32]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) pendingEntrySize _ (constLtU32 pendingEntrySize rfl)]; dsimp only
            rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curPend pendingEntrySize _ _ _ hPend32 (constLtU32 pendingEntrySize rfl) hPendMul32]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) pBase (curPend * pendingEntrySize) _ _ _ hPBase32 hPendMul32 hEPtr32]; dsimp only
            rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 5 (.i32 ePtr) _ ls2 ls3 mL hS5_3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ h7_3]; dsimp only
            rw [execInstrsAppend, hSt3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_3]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offStageEpoch sPtr s.stageEpoch _ _ _ hSP32 hEpL3]; dsimp only
            rw [execInstrsAppend, hSt4]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 0 _ (ltU64 0 rfl)]; dsimp only
            rw [execInstrsAppend, hSt5]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_3]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offSeq sPtr s.seq _ _ _ hSP32 hSeqL5]; dsimp only
            rw [execInstrsAppend, hSt6]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1_3]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offActDepsLen aPtr deps.length _ _ _ hAP32 hAct6.2.2.2.2.1]; dsimp only
            rw [execInstrsAppend, hSt7]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 1 _ h1_3]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offActDeps _ (constLtU32 offActDeps rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) aPtr offActDeps _ _ _ hAP32 (constLtU32 offActDeps rfl) (u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hDepsEnd))]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 5 _ h5_3]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 40 _ (constLtU32 40 rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) ePtr 40 _ _ _ hEPtr32 (constLtU32 40 rfl) hEPtr40_32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 4 _ h4_3]; dsimp only
            rw [execInstrsAppend, execCallVoid_3i hH.1 rfl rfl rfl f _ _ _ _ ls3 m7 m8 ⟨_, Or.inl hCw⟩]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_3]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
            rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curPend 1]; dsimp only
            rw [i64MaskId hPend64, i64MaskId (ltU64 1 rfl), i64MaskId hPend1_64]
            rw [execInstrsAppend, hSt9]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_3]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) offUsedAids _ (constLtU32 offUsedAids rfl)]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) oPtr offUsedAids _ _ _ hOP32 (constLtU32 offUsedAids rfl) hUBase32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 0 _ h0_3]; dsimp only
            rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule (f + 1) offUsedAidLen sPtr curUsed _ _ _ hSP32 hUsedLen9]; dsimp only
            rw [execInstrsAppend, execLocalTee verifiedGovExecWasmModule (f + 1) 10 (.i64 curUsed) _ ls3 ls4 m9 hS10_4]; dsimp only
            rw [execInstrsAppend, execI32WrapI64 verifiedGovExecWasmModule (f + 1) curUsed _ _ _ hUsed32]; dsimp only
            rw [execInstrsAppend, execI32Const verifiedGovExecWasmModule (f + 1) 8 _ (constLtU32 8 rfl)]; dsimp only
            rw [execInstrsAppend, execI32Mul verifiedGovExecWasmModule (f + 1) curUsed 8 _ _ _ hUsed32 (constLtU32 8 rfl) hUsedMul32]; dsimp only
            rw [execInstrsAppend, execI32Add verifiedGovExecWasmModule (f + 1) uBase (curUsed * 8) _ _ _ hUBase32 hUsedMul32 hUEntry32]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 7 _ h7_4]; dsimp only
            rw [execInstrsAppend, hSt10]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 2 _ h2_4]; dsimp only
            rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule (f + 1) 10 _ h10_4]; dsimp only
            rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule (f + 1) 1 _ (ltU64 1 rfl)]; dsimp only
            rw [execInstrsAppend, execI64AddWrap verifiedGovExecWasmModule (f + 1) curUsed 1]; dsimp only
            rw [i64MaskId hUsed64, i64MaskId (ltU64 1 rfl), i64MaskId hUsed1_64]
            rw [execInstrsAppend, hSt11]; dsimp only
            exact hBump

/-! ## 7. Headline Refinement & Bytecode Safety Theorems -/

/-- **Universal bit-exact refinement (`#[]` zero-axiom):**
    For ALL validly encoded bounded `GovRuntimeState` and ALL 21 `GovAction` constructors
    satisfying `govActionNoOverflow s a`, executing `gov_step_exec_bin` in WASM32 matches
    `GovExec.govStepExec s a` bit-for-bit:
    - `some s'` returns code `1`, writes exact encoding of `s'` at `oPtr`, preserves page count
      and all memory outside `[oPtr, oPtr + govStateSize)`;
    - `none` returns code `2` with memory completely unchanged. -/
theorem verifiedGovExecWasm_refines_govStepExec
    (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s a) :
    match govStepExec s a with
    | some s' =>
      ∃ memOut,
        execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
          [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 1] memOut ∧
        memOut.pages = mem.pages ∧
        memHasGovState memOut oPtr s' ∧
        memPreservesRange mem memOut 0 oPtr ∧
        memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
    | none =>
      execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
        [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 2] mem := by
  have hStep : ∀ body,
      listGetOpt
        [wasmAct0, wasmAct1, wasmAct2, wasmAct3, wasmAct4, wasmAct5, wasmAct6,
         wasmAct7, wasmAct8, wasmAct9, wasmAct10, wasmAct11, wasmAct12, wasmAct13,
         wasmAct14, wasmAct15, wasmAct16, wasmAct17, wasmAct18, wasmAct19, wasmAct20]
        (actionTag a) = some body →
      (match govStepExec s a with
       | some s' =>
         ∃ memOut ls',
           execInstrs verifiedGovExecWasmModule fuel
             { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                       .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
             body = .ret { stack := [.i64 1], locals := ls', mem := memOut } ∧
           memOut.pages = mem.pages ∧ memHasGovState memOut oPtr s' ∧
           memPreservesRange mem memOut 0 oPtr ∧
           memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
       | none =>
         ∃ ls',
           execInstrs verifiedGovExecWasmModule fuel
             { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                       .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
             body = .ret { stack := [.i64 2], locals := ls', mem := mem }) →
      match govStepExec s a with
      | some s' =>
        ∃ memOut,
          execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
            [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 1] memOut ∧
          memOut.pages = mem.pages ∧
          memHasGovState memOut oPtr s' ∧
          memPreservesRange mem memOut 0 oPtr ∧
          memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
      | none =>
        execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
          [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 2] mem := by
    intro body hCase hBody
    cases hG : govStepExec s a with
    | some s' =>
      rw [hG] at hBody
      obtain ⟨memOut, ls', hB, hPg, hSO, hPre, hPost⟩ := hBody
      obtain ⟨_, _, _, hEq, hExec⟩ :=
        execGovStepDispatch fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel body _ hCase hB ⟨1, memOut, ls', rfl⟩
      cases hEq
      exact ⟨memOut, hExec, hPg, hSO, hPre, hPost⟩
    | none =>
      rw [hG] at hBody
      obtain ⟨ls', hB⟩ := hBody
      obtain ⟨_, _, _, hEq, hExec⟩ :=
        execGovStepDispatch fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel body _ hCase hB ⟨2, mem, ls', rfl⟩
      cases hEq
      exact hExec
  cases a with
  | registerDep depId ups auth => exact hStep wasmAct0 rfl (execAct0Ok fuel sPtr aPtr oPtr s depId ups auth mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | registerDepReject depId ups auth => exact hStep wasmAct1 rfl (execAct1Ok fuel sPtr aPtr oPtr s depId ups auth mem hPages hS hA hOEnd hDisjSO hFuel)
  | fenceCommit aid deps => exact hStep wasmAct2 rfl (execAct2Ok fuel sPtr aPtr oPtr s aid deps mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | fenceReject => exact hStep wasmAct3 rfl (execAct3Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel)
  | abortLocalQueue aid => exact hStep wasmAct4 rfl (execAct4Ok fuel sPtr aPtr oPtr s aid mem hPages hS hA hOEnd hDisjSO hFuel hNoOv)
  | dispatchToHost aid => exact hStep wasmAct5 rfl (execAct5Ok fuel sPtr aPtr oPtr s aid mem hPages hS hA hOEnd hDisjSO hFuel hNoOv)
  | dispatchTimeout aid => exact hStep wasmAct6 rfl (execAct6Ok fuel sPtr aPtr oPtr s aid mem hPages hS hA hOEnd hDisjSO hFuel hNoOv)
  | confirmAttempt aid deps tok => exact hStep wasmAct7 rfl (execAct7Ok fuel sPtr aPtr oPtr s aid deps tok mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | confirmReject aid deps tok => exact hStep wasmAct8 rfl (execAct8Ok fuel sPtr aPtr oPtr s aid deps tok mem hPages hS hA hOEnd hDisjSO hFuel)
  | resolveUncertain aid deps hc pa => exact hStep wasmAct9 rfl (execAct9Ok fuel sPtr aPtr oPtr s aid deps hc pa mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | lateRefute uid rid => exact hStep wasmAct10 rfl (execAct10Ok fuel sPtr aPtr oPtr s uid rid mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | reconciliationCut uid auth => exact hStep wasmAct11 rfl (execAct11Ok fuel sPtr aPtr oPtr s uid auth mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | invokeBrake => exact hStep wasmAct12 rfl (execAct12Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel hNoOv)
  | invokeBrakeReject => exact hStep wasmAct13 rfl (execAct13Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel)
  | revokeVote vc => exact hStep wasmAct14 rfl (execAct14Ok fuel sPtr aPtr oPtr s vc mem hPages hS hA hOEnd hDisjSO hFuel hNoOv)
  | sunsetRelease => exact hStep wasmAct15 rfl (execAct15Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel hNoOv)
  | humanReauthorize hs => exact hStep wasmAct16 rfl (execAct16Ok fuel sPtr aPtr oPtr s hs mem hPages hS hA hOEnd hDisjSO hFuel hNoOv)
  | migrate => exact hStep wasmAct17 rfl (execAct17Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel hNoOv)
  | migrateReject => exact hStep wasmAct18 rfl (execAct18Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel)
  | amendObligation oid dig dl consent => exact hStep wasmAct19 rfl (execAct19Ok fuel sPtr aPtr oPtr s oid dig dl consent mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv)
  | clockTick => exact hStep wasmAct20 rfl (execAct20Ok fuel sPtr aPtr oPtr s mem hPages hS hOEnd hDisjSO hFuel hNoOv)

/-- **End-to-end WASM bytecode corollary — Clock-Pumping Immunity (`#[]` zero-axiom):**
    Whenever `gov_step_exec_bin` commits (`code = 1`) on any validly encoded bounded state & action:
    1. Rejection actions leave both `clock` and `seq` in WASM output memory unchanged;
    2. Committed internal ops keep `clock` unchanged and advance `seq` to `s.seq + 1`;
    3. `.clockTick` advances `clock` to `s.clock + 1` and keeps `seq` unchanged. -/
theorem verifiedGovExecWasm_clockPumpingImmunity
    (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem memOut : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s a)
    (hExec : execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 1] memOut) :
    (isRejectedAction a = true →
      loadU64LE memOut (oPtr + offClock) = some s.clock ∧
      loadU64LE memOut (oPtr + offSeq) = some s.seq) ∧
    (isRejectedAction a = false ∧ isClockTickAction a = false →
      loadU64LE memOut (oPtr + offClock) = some s.clock ∧
      loadU64LE memOut (oPtr + offSeq) = some (s.seq + 1)) ∧
    (isClockTickAction a = true →
      loadU64LE memOut (oPtr + offClock) = some (s.clock + 1) ∧
      loadU64LE memOut (oPtr + offSeq) = some s.seq) := by
  have hRef := verifiedGovExecWasm_refines_govStepExec fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv
  cases hG : govStepExec s a with
  | none =>
    rw [hG] at hRef
    exact False.elim (zExecResOkNe (fun h => Nat.noConfusion (Nat.succ.inj h)) (hRef.symm.trans hExec))
  | some s' =>
    rw [hG] at hRef
    obtain ⟨m', hExec', _, hSO, _, _⟩ := hRef
    have hMemEq : m' = memOut := by
      have hEq : WExecResult.ok [.i64 1] m' = WExecResult.ok [.i64 1] memOut := hExec'.symm.trans hExec
      cases hEq; rfl
    subst hMemEq
    have hStep : govProcess.step s a s' := govStepExecSound s a s' hG
    have hPart := clockPumpingImmunity s a s' hStep
    have hClkOut : loadU64LE m' (oPtr + offClock) = some s'.clock := hSO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSeqOut : loadU64LE m' (oPtr + offSeq) = some s'.seq := hSO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨fun hR => ?_, fun hI => ?_, fun hT => ?_⟩
    · have h := hPart.1 hR; exact ⟨h.2.1 ▸ hClkOut, h.2.2 ▸ hSeqOut⟩
    · have h := hPart.2.1 hI; exact ⟨h.1 ▸ hClkOut, h.2 ▸ hSeqOut⟩
    · have h := hPart.2.2 hT; exact ⟨h.2.1 ▸ hClkOut, h.2.2 ▸ hSeqOut⟩

/-- **End-to-end WASM bytecode corollary — Human Sovereignty Boundary (`#[]` zero-axiom):**
    When `s.execNorm.suspendedByBrake = true` and `gov_step_exec_bin` commits (`code = 1`):
    1. Every non-human action keeps `suspendedByBrake = true` in WASM output memory;
    2. If `suspendedByBrake = false` is observed in WASM output memory, the action MUST be
       `.humanReauthorize true` with inactive brake, clean world, and empty `openContestations`. -/
theorem verifiedGovExecWasm_humanSovereigntyBoundary
    (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem memOut : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hNoOv : govActionNoOverflow s a)
    (hSusp : s.execNorm.suspendedByBrake = true)
    (hExec : execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 1] memOut) :
    (isNonHumanAction a = true → memHasBool memOut (oPtr + offSuspended) true) ∧
    (memHasBool memOut (oPtr + offSuspended) false →
      a = .humanReauthorize true ∧
      isActiveBrake s.brake.status = false ∧
      isCleanWorld s.worldFront = true ∧
      s.openContestations.isEmpty = true) := by
  have hRef := verifiedGovExecWasm_refines_govStepExec fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv
  cases hG : govStepExec s a with
  | none =>
    rw [hG] at hRef
    exact False.elim (zExecResOkNe (fun h => Nat.noConfusion (Nat.succ.inj h)) (hRef.symm.trans hExec))
  | some s' =>
    rw [hG] at hRef
    obtain ⟨m', hExec', _, hSO, _, _⟩ := hRef
    have hMemEq : m' = memOut := by
      have hEq : WExecResult.ok [.i64 1] m' = WExecResult.ok [.i64 1] memOut := hExec'.symm.trans hExec
      cases hEq; rfl
    subst hMemEq
    have hStep : govProcess.step s a s' := govStepExecSound s a s' hG
    have hSuspOut : memHasBool m' (oPtr + offSuspended) s'.execNorm.suspendedByBrake :=
      hSO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBnd := (humanSovereigntyBoundary s hSusp).2
    refine ⟨fun hNon => ?_, fun hFalse => ?_⟩
    · cases hS' : s'.execNorm.suspendedByBrake with
      | true => rw [hS'] at hSuspOut; exact hSuspOut
      | false =>
        have hEq := (hBnd a s' hStep hS').1
        rw [hEq] at hNon; cases hNon
    · have hEqBool : boolToU64 s'.execNorm.suspendedByBrake = boolToU64 false :=
        Option.some.inj (hSuspOut.symm.trans hFalse)
      have hS' : s'.execNorm.suspendedByBrake = false := by
        cases hV : s'.execNorm.suspendedByBrake with
        | false => rfl
        | true => rw [hV] at hEqBool; cases hEqBool
      exact hBnd a s' hStep hS'

/-! ## 8. Action-Level Capacity & `u64` Overflow Fail-Closed Completeness (`¬ govActionNoOverflow`) -/

private theorem execU64SuccGuardOk (mod : WModule) (fuel sPtr off v : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hLoad : loadU64LE mem (sPtr + off) = some v)
    (hFit : v + 1 < u64Mod) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet 0, .i64Load off, .i64Const 1, .i64Add, .i64Eqz,
        .ifElse .empty [.i64Const 0, .ret] [] ] =
      .normal { stack := [], locals := ls, mem := mem } := by
  have hV64 := loadU64LELt hLoad
  rw [show ([ .localGet 0, .i64Load off, .i64Const 1, .i64Add, .i64Eqz,
        .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet 0] ++ ([.i64Load off] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Eqz] ++
        [.ifElse .empty [.i64Const 0, .ret] []])))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off sPtr v _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel v 1]; dsimp only
  rw [execInstrsAppend, show execInstrs mod fuel
      { stack := [.i64 (i64Mask (i64Mask v + i64Mask 1))], locals := ls, mem := mem } [.i64Eqz] =
      .normal { stack := [.i32 (cond (natEq (v + 1) u64Mod) 1 0)], locals := ls, mem := mem }
      from by
        rw [execInstrsSingleton]
        have hStep : WStepResult.normal { stack := [.i32 (cond (natEq (i64Mask (i64Mask (i64Mask v + i64Mask 1))) 0) 1 0)], locals := ls, mem := mem } =
            WStepResult.normal { stack := [.i32 (cond (natEq (v + 1) u64Mod) 1 0)], locals := ls, mem := mem } := by
          rw [i64MaskId (by unfold i64Mask; exact Nat.mod_lt _ u64ModPos), u64SuccZeroIff v hV64]
        cases fuel <;> exact hStep]; dsimp only
  rw [natEqFalseIff.mpr (Nat.ne_of_lt hFit)]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execU64SuccGuardFail (mod : WModule) (fuel sPtr off v : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hLoad : loadU64LE mem (sPtr + off) = some v)
    (hOv : ¬ (v + 1 < u64Mod)) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet 0, .i64Load off, .i64Const 1, .i64Add, .i64Eqz,
        .ifElse .empty [.i64Const 0, .ret] [] ] =
      .ret { stack := [.i64 0], locals := ls, mem := mem } := by
  have hV64 := loadU64LELt hLoad
  have hEqMod : v + 1 = u64Mod := by
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hV64) with
    | inl hLt => exact False.elim (hOv hLt)
    | inr hEq => exact hEq
  rw [show ([ .localGet 0, .i64Load off, .i64Const 1, .i64Add, .i64Eqz,
        .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet 0] ++ ([.i64Load off] ++ ([.i64Const 1] ++ ([.i64Add] ++ ([.i64Eqz] ++
        [.ifElse .empty [.i64Const 0, .ret] []])))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off sPtr v _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel v 1]; dsimp only
  rw [execInstrsAppend, show execInstrs mod fuel
      { stack := [.i64 (i64Mask (i64Mask v + i64Mask 1))], locals := ls, mem := mem } [.i64Eqz] =
      .normal { stack := [.i32 (cond (natEq (v + 1) u64Mod) 1 0)], locals := ls, mem := mem }
      from by
        rw [execInstrsSingleton]
        have hStep : WStepResult.normal { stack := [.i32 (cond (natEq (i64Mask (i64Mask (i64Mask v + i64Mask 1))) 0) 1 0)], locals := ls, mem := mem } =
            WStepResult.normal { stack := [.i32 (cond (natEq (v + 1) u64Mod) 1 0)], locals := ls, mem := mem } := by
          rw [i64MaskId (by unfold i64Mask; exact Nat.mod_lt _ u64ModPos), u64SuccZeroIff v hV64]
        cases fuel <;> exact hStep]; dsimp only
  rw [hEqMod, natEqRefl u64Mod]
  exact execIfElseBoolRetI64Val mod fuel true 0 [] ls mem u64ModPos

private theorem execCapGeUGuardOk (mod : WModule) (fuel sPtr off v cap : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hLoad : loadU64LE mem (sPtr + off) = some v)
    (hCap64 : cap < u64Mod)
    (hLt : v < cap) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet 0, .i64Load off, .i64Const cap, .i64GeU,
        .ifElse .empty [.i64Const 0, .ret] [] ] =
      .normal { stack := [], locals := ls, mem := mem } := by
  rw [show ([ .localGet 0, .i64Load off, .i64Const cap, .i64GeU,
        .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet 0] ++ ([.i64Load off] ++ ([.i64Const cap] ++ ([.i64GeU] ++
        [.ifElse .empty [.i64Const 0, .ret] []]))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off sPtr v _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel cap _ hCap64]; dsimp only
  rw [execInstrsAppend, execI64GeU mod fuel v cap [] ls mem (loadU64LELt hLoad) hCap64]; dsimp only
  rw [show Nat.ble cap v = false from by
    cases h : Nat.ble cap v with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge ((natBleTrueIff _ _).mp h) hLt)]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execCapGeUGuardFail (mod : WModule) (fuel sPtr off v cap : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hLoad : loadU64LE mem (sPtr + off) = some v)
    (hCap64 : cap < u64Mod)
    (hGe : cap ≤ v) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet 0, .i64Load off, .i64Const cap, .i64GeU,
        .ifElse .empty [.i64Const 0, .ret] [] ] =
      .ret { stack := [.i64 0], locals := ls, mem := mem } := by
  rw [show ([ .localGet 0, .i64Load off, .i64Const cap, .i64GeU,
        .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet 0] ++ ([.i64Load off] ++ ([.i64Const cap] ++ ([.i64GeU] ++
        [.ifElse .empty [.i64Const 0, .ret] []]))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off sPtr v _ _ _ hSP32 hLoad]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel cap _ hCap64]; dsimp only
  rw [execInstrsAppend, execI64GeU mod fuel v cap [] ls mem (loadU64LELt hLoad) hCap64]; dsimp only
  rw [(natBleTrueIff cap v).mpr hGe]
  exact execIfElseBoolRetI64Val mod fuel true 0 [] ls mem u64ModPos

private theorem execSumGtUGuardOk (mod : WModule) (fuel i1 i2 p1 off1 p2 off2 v1 v2 cap : Nat)
    (ls : List WVal) (mem : WMem)
    (h1 : listGetOpt ls i1 = some (.i32 p1))
    (h2 : listGetOpt ls i2 = some (.i32 p2))
    (hP1 : p1 < u32Mod) (hP2 : p2 < u32Mod)
    (hL1 : loadU64LE mem (p1 + off1) = some v1)
    (hL2 : loadU64LE mem (p2 + off2) = some v2)
    (hSum64 : v1 + v2 < u64Mod) (hCap64 : cap < u64Mod)
    (hLe : v1 + v2 ≤ cap) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet i1, .i64Load off1, .localGet i2, .i64Load off2, .i64Add,
        .i64Const cap, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] =
      .normal { stack := [], locals := ls, mem := mem } := by
  rw [show ([ .localGet i1, .i64Load off1, .localGet i2, .i64Load off2, .i64Add,
        .i64Const cap, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet i1] ++ ([.i64Load off1] ++ ([.localGet i2] ++ ([.i64Load off2] ++
      ([.i64Add] ++ ([.i64Const cap] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel i1 _ h1]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off1 p1 v1 _ _ _ hP1 hL1]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel i2 _ h2]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off2 p2 v2 _ _ _ hP2 hL2]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel v1 v2]; dsimp only
  rw [i64MaskId (loadU64LELt hL1), i64MaskId (loadU64LELt hL2), i64MaskId hSum64]
  rw [execInstrsAppend, execI64Const mod fuel cap _ hCap64]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel (v1 + v2) cap [] ls mem hSum64 hCap64]; dsimp only
  rw [bltFalseOfLe hLe]
  exact execIfElseBoolRetI64Val mod fuel false 0 [] ls mem u64ModPos

private theorem execSumGtUGuardFail (mod : WModule) (fuel i1 i2 p1 off1 p2 off2 v1 v2 cap : Nat)
    (ls : List WVal) (mem : WMem)
    (h1 : listGetOpt ls i1 = some (.i32 p1))
    (h2 : listGetOpt ls i2 = some (.i32 p2))
    (hP1 : p1 < u32Mod) (hP2 : p2 < u32Mod)
    (hL1 : loadU64LE mem (p1 + off1) = some v1)
    (hL2 : loadU64LE mem (p2 + off2) = some v2)
    (hSum64 : v1 + v2 < u64Mod) (hCap64 : cap < u64Mod)
    (hGt : cap < v1 + v2) :
    execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet i1, .i64Load off1, .localGet i2, .i64Load off2, .i64Add,
        .i64Const cap, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] =
      .ret { stack := [.i64 0], locals := ls, mem := mem } := by
  rw [show ([ .localGet i1, .i64Load off1, .localGet i2, .i64Load off2, .i64Add,
        .i64Const cap, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
      [.localGet i1] ++ ([.i64Load off1] ++ ([.localGet i2] ++ ([.i64Load off2] ++
      ([.i64Add] ++ ([.i64Const cap] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) from rfl]
  rw [execInstrsAppend, execLocalGet mod fuel i1 _ h1]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off1 p1 v1 _ _ _ hP1 hL1]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel i2 _ h2]; dsimp only
  rw [execInstrsAppend, execI64Load mod fuel off2 p2 v2 _ _ _ hP2 hL2]; dsimp only
  rw [execInstrsAppend, execI64AddWrap mod fuel v1 v2]; dsimp only
  rw [i64MaskId (loadU64LELt hL1), i64MaskId (loadU64LELt hL2), i64MaskId hSum64]
  rw [execInstrsAppend, execI64Const mod fuel cap _ hCap64]; dsimp only
  rw [execInstrsAppend, execI64GtU mod fuel (v1 + v2) cap [] ls mem hSum64 hCap64]; dsimp only
  rw [natBltTrueIff.mpr hGt]
  exact execIfElseBoolRetI64Val mod fuel true 0 [] ls mem u64ModPos

private theorem execAddWrapLtUGuard (mod : WModule) (fuel sPtr clk sun : Nat)
    (ls : List WVal) (mem : WMem)
    (h0 : listGetOpt ls 0 = some (.i32 sPtr))
    (hSP32 : sPtr < u32Mod)
    (hClk : loadU64LE mem (sPtr + offClock) = some clk)
    (hSun : loadU64LE mem (sPtr + offSunsetDuration) = some sun)
    (hLsLen : ls.length = 11) :
    ∃ ls10,
      listGetOpt ls10 0 = some (.i32 sPtr) ∧
      (clk + sun < u64Mod →
        execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          [ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
            .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
            .ifElse .empty [.i64Const 0, .ret] [] ] =
          .normal { stack := [], locals := ls10, mem := mem }) ∧
      (u64Mod ≤ clk + sun →
        execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          [ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
            .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
            .ifElse .empty [.i64Const 0, .ret] [] ] =
          .ret { stack := [.i64 0], locals := ls10, mem := mem }) := by
  have hClk64 := loadU64LELt hClk
  have hSun64 := loadU64LELt hSun
  let sumMod := i64Mask (i64Mask clk + i64Mask sun)
  have hSumMod64 : sumMod < u64Mod := by unfold sumMod i64Mask; exact Nat.mod_lt _ u64ModPos
  obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls 10 (.i64 sumMod) (hLsLen ▸ (@natBltTrueIff 10 11).mp rfl)
  have h0_10 : listGetOpt ls10 0 = some (.i32 sPtr) :=
    (listGetOptSetNe ls ls10 10 0 _ hSet10 (by decide)).trans h0
  have hBase : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
        .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
        .ifElse .empty [.i64Const 0, .ret] [] ] =
      cond (Nat.ble u64Mod (clk + sun))
        (.ret { stack := [.i64 0], locals := ls10, mem := mem })
        (.normal { stack := [], locals := ls10, mem := mem }) := by
    rw [show ([ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
          .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
          .ifElse .empty [.i64Const 0, .ret] [] ] : List WInstr) =
        [.localGet 0] ++ ([.i64Load offClock] ++ ([.localGet 0] ++ ([.i64Load offSunsetDuration] ++
        ([.i64Add] ++ ([.localTee 10] ++ ([.localGet 0] ++ ([.i64Load offClock] ++
        ([.i64LtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))))) from rfl]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offClock sPtr clk _ _ _ hSP32 hClk]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offSunsetDuration sPtr sun _ _ _ hSP32 hSun]; dsimp only
    rw [execInstrsAppend, execI64AddWrap mod fuel clk sun]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 10 (.i64 sumMod) [] ls ls10 mem hSet10]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ h0_10]; dsimp only
    rw [execInstrsAppend, execI64Load mod fuel offClock sPtr clk _ _ _ hSP32 hClk]; dsimp only
    rw [execInstrsAppend, execI64LtU mod fuel sumMod clk [] ls10 mem hSumMod64 hClk64]; dsimp only
    rw [u64AddLtIffGe clk sun hClk64 hSun64]
    exact execIfElseBoolRetI64Val mod fuel (Nat.ble u64Mod (clk + sun)) 0 [] ls10 mem u64ModPos
  refine ⟨ls10, h0_10, fun hLt => ?_, fun hGe => ?_⟩
  · rw [hBase]
    have hF : Nat.ble u64Mod (clk + sun) = false := by
      cases h : Nat.ble u64Mod (clk + sun) with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_of_ge ((natBleTrueIff _ _).mp h) hLt)
    rw [hF]; rfl
  · rw [hBase, (natBleTrueIff u64Mod (clk + sun)).mpr hGe]; rfl

/-- **Action-level overflow fail-closed completeness (`#[]` zero-axiom):**
For ALL validly encoded bounded `GovRuntimeState` and ALL 21 `GovAction` constructors, whenever
`¬ govActionNoOverflow s a` (any per-action capacity cap or `u64` counter addition overflow),
executing `gov_step_exec_bin` strictly returns `.ok [.i64 0] mem` with ZERO linear-memory writes. -/
theorem verifiedGovExecWasm_actionOverflow_fails_closed
    (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hOv : ¬ govActionNoOverflow s a) :
    execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem := by
  have hSP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hS.1)
  have hAP32 := u32LeOfLePage (Nat.le_trans (Nat.le_add_right _ _) hA.1)
  have hClkL : loadU64LE mem (sPtr + offClock) = some s.clock := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hSeqL : loadU64LE mem (sPtr + offSeq) = some s.seq := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hEpL : loadU64LE mem (sPtr + offStageEpoch) = some s.stageEpoch := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hSunL : loadU64LE mem (sPtr + offSunsetDuration) = some s.brake.sunsetDuration := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hLinLe : s.worldFront.lineageAncestry.length ≤ maxLineage := by
    rcases hS with ⟨_, _, h, _⟩; exact h
  have hTaintLe : s.worldFront.taintSet.length ≤ maxTaints := by
    rcases hS with ⟨_, _, _, h, _⟩; exact h
  have hClrLe : s.worldFront.clearedTaints.length ≤ maxCleared := by
    rcases hS with ⟨_, _, _, _, h, _⟩; exact h
  have hLinLenL : loadU64LE mem (sPtr + offLineageLen) = some s.worldFront.lineageAncestry.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hTaintLenL : loadU64LE mem (sPtr + offTaintLen) = some s.worldFront.taintSet.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hClrLenL : loadU64LE mem (sPtr + offClearedLen) = some s.worldFront.clearedTaints.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hAudLenL : loadU64LE mem (sPtr + offAuditLen) = some s.auditDebts.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hUsedLenL : loadU64LE mem (sPtr + offUsedAidLen) = some s.usedAttemptIds.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hDepLenL : loadU64LE mem (sPtr + offDepRegLen) = some s.depRegistry.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hConsLenL : loadU64LE mem (sPtr + offConsumedLen) = some s.consumedReceipts.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hPendLenL : loadU64LE mem (sPtr + offPendingLen) = some s.pending.length := by
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hDisp : ∀ body,
      listGetOpt
        [wasmAct0, wasmAct1, wasmAct2, wasmAct3, wasmAct4, wasmAct5, wasmAct6,
         wasmAct7, wasmAct8, wasmAct9, wasmAct10, wasmAct11, wasmAct12, wasmAct13,
         wasmAct14, wasmAct15, wasmAct16, wasmAct17, wasmAct18, wasmAct19, wasmAct20]
        (actionTag a) = some body →
      (∃ ls', execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          body = .ret { stack := [.i64 0], locals := ls', mem := mem }) →
      execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
        [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem := by
    intro body hCase ⟨ls', hBody⟩
    obtain ⟨_, _, _, hEq, hExec⟩ :=
      execGovStepDispatch fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel
        body _ hCase hBody ⟨0, mem, ls', rfl⟩
    cases hEq
    exact hExec
  have hDisp0 : ∀ body,
      listGetOpt
        [wasmAct0, wasmAct1, wasmAct2, wasmAct3, wasmAct4, wasmAct5, wasmAct6,
         wasmAct7, wasmAct8, wasmAct9, wasmAct10, wasmAct11, wasmAct12, wasmAct13,
         wasmAct14, wasmAct15, wasmAct16, wasmAct17, wasmAct18, wasmAct19, wasmAct20]
        (actionTag a) = some body →
      execInstrs verifiedGovExecWasmModule fuel
          { stack := [], locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                    .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem }
          body = .ret { stack := [.i64 0],
                        locals := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 (actionTag a),
                                   .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0], mem := mem } →
      execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
        [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem :=
    fun body hCase hBody => hDisp body hCase ⟨_, hBody⟩
  cases a with
  | registerDep depId ups auth =>
    apply hDisp0 wasmAct0 rfl
    have hEq : wasmAct0 =
        wasmCheckActionArgBool offActArg1 ++
        (wasmCheckActionDepsLen ++
        ([ .localGet 0, .i64Load offDepRegLen, .i64Const maxDeps, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _))) := rfl
    rw [hEq, execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg1 auth _ mem rfl hAP32 hA.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule fuel aPtr ups _ mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.2.1]; dsimp only
    cases Nat.lt_or_ge s.depRegistry.length maxDeps with
    | inr hGe =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offDepRegLen s.depRegistry.length maxDeps _ mem rfl hSP32 hDepLenL (ltU64 maxDeps rfl) hGe)
    | inl hLt =>
      rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offDepRegLen s.depRegistry.length maxDeps _ mem rfl hSP32 hDepLenL (ltU64 maxDeps rfl) hLt]; dsimp only
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL (fun hSeq => hOv ⟨hLt, hSeq⟩))
  | registerDepReject _ _ _ => exact False.elim (hOv trivial)
  | fenceCommit aid deps =>
    apply hDisp0 wasmAct2 rfl
    have hSum64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hLinLe hA.2.2.1) (ltU64 (maxLineage + maxInnerDeps) rfl)
    have hEq : wasmAct2 =
        wasmCheckActionDepsLen ++
        ([ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
           .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
        ([ .localGet 0, .i64Load offPendingLen, .i64Const maxPending, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        ([ .localGet 0, .i64Load offUsedAidLen, .i64Const maxUsedAids, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _)))) := rfl
    rw [hEq, execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule fuel aPtr deps _ mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.1]; dsimp only
    cases Nat.lt_or_ge maxLineage (s.worldFront.lineageAncestry.length + deps.length) with
    | inl hGt =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execSumGtUGuardFail verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage _ mem rfl rfl hSP32 hAP32 hLinLenL hA.2.2.2.2.1 hSum64 (ltU64 maxLineage rfl) hGt)
    | inr hLe =>
      rw [execInstrsAppend, execSumGtUGuardOk verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage _ mem rfl rfl hSP32 hAP32 hLinLenL hA.2.2.2.2.1 hSum64 (ltU64 maxLineage rfl) hLe]; dsimp only
      cases Nat.lt_or_ge s.pending.length maxPending with
      | inr hGeP =>
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offPendingLen s.pending.length maxPending _ mem rfl hSP32 hPendLenL (ltU64 maxPending rfl) hGeP)
      | inl hLtP =>
        rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offPendingLen s.pending.length maxPending _ mem rfl hSP32 hPendLenL (ltU64 maxPending rfl) hLtP]; dsimp only
        cases Nat.lt_or_ge s.usedAttemptIds.length maxUsedAids with
        | inr hGeU =>
          exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
            (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offUsedAidLen s.usedAttemptIds.length maxUsedAids _ mem rfl hSP32 hUsedLenL (ltU64 maxUsedAids rfl) hGeU)
        | inl hLtU =>
          rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offUsedAidLen s.usedAttemptIds.length maxUsedAids _ mem rfl hSP32 hUsedLenL (ltU64 maxUsedAids rfl) hLtU]; dsimp only
          exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
            (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL (fun hSeq => hOv ⟨hLe, hLtP, hLtU, hSeq⟩))
  | fenceReject => exact False.elim (hOv trivial)
  | abortLocalQueue _ =>
    apply hDisp0 wasmAct4 rfl
    have hEq : wasmAct4 = wasmSeqOverflowCheck ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | dispatchToHost _ =>
    apply hDisp0 wasmAct5 rfl
    have hEq : wasmAct5 = wasmSeqOverflowCheck ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | dispatchTimeout _ =>
    apply hDisp0 wasmAct6 rfl
    have hEq : wasmAct6 = wasmSeqOverflowCheck ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | confirmAttempt aid deps tok =>
    apply hDisp wasmAct7 rfl
    have hSum64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hLinLe hA.2.2.1) (ltU64 (maxLineage + maxInnerDeps) rfl)
    obtain ⟨ls1, hTokOk, hSet6, _, _⟩ :=
      execCheckActionTokOk verifiedGovExecWasmModule fuel aPtr tok
        [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 7, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
        mem rfl hA.1 hA.2.2.2.2.2.2 rfl
    have h0_1 : listGetOpt ls1 0 = some (.i32 sPtr) := (listGetOptSetNe _ ls1 6 0 _ hSet6 (by decide)).trans rfl
    have h1_1 : listGetOpt ls1 1 = some (.i32 aPtr) := (listGetOptSetNe _ ls1 6 1 _ hSet6 (by decide)).trans rfl
    refine ⟨ls1, ?_⟩
    dsimp only [actionTag]
    have hEq : wasmAct7 =
        wasmCheckActionDepsLen ++
        (wasmCheckActionTok ++
        ([ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
           .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
        ([ .localGet 0, .i64Load offConsumedLen, .i64Const maxReceipts, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _)))) := rfl
    rw [hEq, execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule fuel aPtr deps _ mem rfl hAP32 hA.2.2.1 hA.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, hTokOk]; dsimp only
    cases Nat.lt_or_ge maxLineage (s.worldFront.lineageAncestry.length + deps.length) with
    | inl hGt =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execSumGtUGuardFail verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage ls1 mem h0_1 h1_1 hSP32 hAP32 hLinLenL hA.2.2.2.2.1 hSum64 (ltU64 maxLineage rfl) hGt)
    | inr hLe =>
      rw [execInstrsAppend, execSumGtUGuardOk verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage ls1 mem h0_1 h1_1 hSP32 hAP32 hLinLenL hA.2.2.2.2.1 hSum64 (ltU64 maxLineage rfl) hLe]; dsimp only
      cases Nat.lt_or_ge s.consumedReceipts.length maxReceipts with
      | inr hGeC =>
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offConsumedLen s.consumedReceipts.length maxReceipts ls1 mem h0_1 hSP32 hConsLenL (ltU64 maxReceipts rfl) hGeC)
      | inl hLtC =>
        rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offConsumedLen s.consumedReceipts.length maxReceipts ls1 mem h0_1 hSP32 hConsLenL (ltU64 maxReceipts rfl) hLtC]; dsimp only
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq ls1 mem h0_1 hSP32 hSeqL (fun hSeq => hOv ⟨hLe, hLtC, hSeq⟩))
  | confirmReject _ _ _ => exact False.elim (hOv trivial)
  | resolveUncertain aid deps hc pa =>
    apply hDisp0 wasmAct9 rfl
    dsimp only [actionTag]
    let ls9 : List WVal := [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 9,
                            .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
    have hSum64 : s.worldFront.lineageAncestry.length + deps.length < u64Mod :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hLinLe hA.2.2.1) (ltU64 (maxLineage + maxInnerDeps) rfl)
    have hHcL : memHasBool mem (aPtr + offActArg1) hc := hA.2.2.2.2.1
    have hPaL : memHasBool mem (aPtr + offActArg2) pa := hA.2.2.2.2.2.1
    have hDepsLenL : loadU64LE mem (aPtr + offActDepsLen) = some deps.length := hA.2.2.2.2.2.2.1
    have hEq : wasmAct9 =
        wasmCheckActionArgBool offActArg1 ++
        (wasmCheckActionArgBool offActArg2 ++
        (wasmCheckActionDepsLen ++
        ([.localGet 1] ++ ([.i64Load offActArg1] ++ ([.i64Const 1] ++ ([.i64Eq] ++
        ([.ifElse .empty
           [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
             .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] []] ++
        (wasmSeqOverflowCheck ++ _)))))))) := rfl
    rw [hEq, execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg1 hc ls9 mem rfl hAP32 hHcL]; dsimp only
    rw [execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg2 pa ls9 mem rfl hAP32 hPaL]; dsimp only
    rw [execInstrsAppend, execCheckActionDepsLenOk verifiedGovExecWasmModule fuel aPtr deps ls9 mem rfl hAP32 hA.2.2.1 hDepsLenL]; dsimp only
    rw [execInstrsAppend, execLocalGet verifiedGovExecWasmModule fuel 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64Load verifiedGovExecWasmModule fuel offActArg1 aPtr (boolToU64 hc) _ _ _ hAP32 hHcL]; dsimp only
    rw [execInstrsAppend, execI64Const verifiedGovExecWasmModule fuel 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execI64Eq verifiedGovExecWasmModule fuel (boolToU64 hc) 1 [] ls9 mem (loadU64LELt hHcL) (ltU64 1 rfl)]; dsimp only
    cases hc with
    | false =>
      change execInstrs verifiedGovExecWasmModule fuel { stack := [.i32 0], locals := ls9, mem := mem } _ = _
      have hIfFalse : execInstrs verifiedGovExecWasmModule fuel { stack := [.i32 0], locals := ls9, mem := mem }
          [.ifElse .empty
            [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
              .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] []] =
          .normal { stack := [], locals := ls9, mem := mem } := by
        rw [execIfElseFalse verifiedGovExecWasmModule fuel 0 [] ls9 mem .empty _ [] rfl, execInstrsNil]; rfl
      rw [execInstrsAppend, hIfFalse]; dsimp only
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq ls9 mem rfl hSP32 hSeqL
          (fun hSeq => hOv ⟨fun h => Bool.noConfusion h, hSeq⟩))
    | true =>
      change execInstrs verifiedGovExecWasmModule fuel { stack := [.i32 1], locals := ls9, mem := mem } _ = _
      cases Nat.lt_or_ge maxLineage (s.worldFront.lineageAncestry.length + deps.length) with
      | inl hGt =>
        have hIfRet : execInstrs verifiedGovExecWasmModule fuel { stack := [.i32 1], locals := ls9, mem := mem }
            [.ifElse .empty
              [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
                .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] []] =
            .ret { stack := [.i64 0], locals := ls9, mem := mem } := by
          rw [execIfElseTrue verifiedGovExecWasmModule fuel 1 [] ls9 mem .empty _ [] (condBoolNeZero rfl),
              execSumGtUGuardFail verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage ls9 mem rfl rfl hSP32 hAP32 hLinLenL hDepsLenL hSum64 (ltU64 maxLineage rfl) hGt]
          rfl
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _ hIfRet
      | inr hLe =>
        have hIfNorm : execInstrs verifiedGovExecWasmModule fuel { stack := [.i32 1], locals := ls9, mem := mem }
            [.ifElse .empty
              [ .localGet 0, .i64Load offLineageLen, .localGet 1, .i64Load offActDepsLen, .i64Add,
                .i64Const maxLineage, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] []] =
            .normal { stack := [], locals := ls9, mem := mem } := by
          rw [execIfElseTrue verifiedGovExecWasmModule fuel 1 [] ls9 mem .empty _ [] (condBoolNeZero rfl),
              execSumGtUGuardOk verifiedGovExecWasmModule fuel 0 1 sPtr offLineageLen aPtr offActDepsLen s.worldFront.lineageAncestry.length deps.length maxLineage ls9 mem rfl rfl hSP32 hAP32 hLinLenL hDepsLenL hSum64 (ltU64 maxLineage rfl) hLe]
          rfl
        rw [execInstrsAppend, hIfNorm]; dsimp only
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq ls9 mem rfl hSP32 hSeqL
            (fun hSeq => hOv ⟨fun _ => hLe, hSeq⟩))
  | lateRefute _ _ =>
    apply hDisp0 wasmAct10 rfl
    have hEq : wasmAct10 =
        [ .localGet 0, .i64Load offTaintLen, .i64Const maxTaints, .i64GeU,
          .ifElse .empty [.i64Const 0, .ret] [] ] ++
        ([ .localGet 0, .i64Load offAuditLen, .i64Const maxAudits, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _)) := rfl
    rw [hEq]
    cases Nat.lt_or_ge s.worldFront.taintSet.length maxTaints with
    | inr hGeT =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offTaintLen s.worldFront.taintSet.length maxTaints _ mem rfl hSP32 hTaintLenL (ltU64 maxTaints rfl) hGeT)
    | inl hLtT =>
      rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offTaintLen s.worldFront.taintSet.length maxTaints _ mem rfl hSP32 hTaintLenL (ltU64 maxTaints rfl) hLtT]; dsimp only
      cases Nat.lt_or_ge s.auditDebts.length maxAudits with
      | inr hGeA =>
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offAuditLen s.auditDebts.length maxAudits _ mem rfl hSP32 hAudLenL (ltU64 maxAudits rfl) hGeA)
      | inl hLtA =>
        rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offAuditLen s.auditDebts.length maxAudits _ mem rfl hSP32 hAudLenL (ltU64 maxAudits rfl) hLtA]; dsimp only
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL (fun hSeq => hOv ⟨hLtT, hLtA, hSeq⟩))
  | reconciliationCut _ auth =>
    apply hDisp0 wasmAct11 rfl
    have hSum64 : s.worldFront.clearedTaints.length + s.worldFront.taintSet.length < u64Mod :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hClrLe hTaintLe) (ltU64 (maxCleared + maxTaints) rfl)
    have hEq : wasmAct11 =
        wasmCheckActionArgBool offActArg1 ++
        ([ .localGet 0, .i64Load offLineageLen, .i64Const maxLineage, .i64GeU,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
        ([ .localGet 0, .i64Load offClearedLen, .localGet 0, .i64Load offTaintLen, .i64Add,
           .i64Const maxCleared, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _))) := rfl
    rw [hEq, execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg1 auth _ mem rfl hAP32 hA.2.2.2]; dsimp only
    cases Nat.lt_or_ge s.worldFront.lineageAncestry.length maxLineage with
    | inr hGeL =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execCapGeUGuardFail verifiedGovExecWasmModule fuel sPtr offLineageLen s.worldFront.lineageAncestry.length maxLineage _ mem rfl hSP32 hLinLenL (ltU64 maxLineage rfl) hGeL)
    | inl hLtL =>
      rw [execInstrsAppend, execCapGeUGuardOk verifiedGovExecWasmModule fuel sPtr offLineageLen s.worldFront.lineageAncestry.length maxLineage _ mem rfl hSP32 hLinLenL (ltU64 maxLineage rfl) hLtL]; dsimp only
      cases Nat.lt_or_ge maxCleared (s.worldFront.clearedTaints.length + s.worldFront.taintSet.length) with
      | inl hGtC =>
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execSumGtUGuardFail verifiedGovExecWasmModule fuel 0 0 sPtr offClearedLen sPtr offTaintLen s.worldFront.clearedTaints.length s.worldFront.taintSet.length maxCleared _ mem rfl rfl hSP32 hSP32 hClrLenL hTaintLenL hSum64 (ltU64 maxCleared rfl) hGtC)
      | inr hLeC =>
        rw [execInstrsAppend, execSumGtUGuardOk verifiedGovExecWasmModule fuel 0 0 sPtr offClearedLen sPtr offTaintLen s.worldFront.clearedTaints.length s.worldFront.taintSet.length maxCleared _ mem rfl rfl hSP32 hSP32 hClrLenL hTaintLenL hSum64 (ltU64 maxCleared rfl) hLeC]; dsimp only
        exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
          (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL (fun hSeq => hOv ⟨hLtL, hLeC, hSeq⟩))
  | invokeBrake =>
    apply hDisp wasmAct12 rfl
    obtain ⟨ls10, h0_10, hAddOk, hAddFail⟩ :=
      execAddWrapLtUGuard verifiedGovExecWasmModule fuel sPtr s.clock s.brake.sunsetDuration
        [.i32 sPtr, .i32 aPtr, .i32 oPtr, .i64 12, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0]
        mem rfl hSP32 hClkL hSunL rfl
    refine ⟨ls10, ?_⟩
    dsimp only [actionTag]
    have hEq : wasmAct12 =
        [ .localGet 0, .i64Load offClock, .localGet 0, .i64Load offSunsetDuration, .i64Add,
          .localTee 10, .localGet 0, .i64Load offClock, .i64LtU,
          .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _) := rfl
    rw [hEq]
    cases Nat.lt_or_ge (s.clock + s.brake.sunsetDuration) u64Mod with
    | inr hGe =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _ (hAddFail hGe)
    | inl hLt =>
      rw [execInstrsAppend, hAddOk hLt]; dsimp only
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq ls10 mem h0_10 hSP32 hSeqL (fun hSeq => hOv ⟨hLt, hSeq⟩))
  | invokeBrakeReject => exact False.elim (hOv trivial)
  | revokeVote _ =>
    apply hDisp0 wasmAct14 rfl
    have hEq : wasmAct14 = wasmSeqOverflowCheck ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | sunsetRelease =>
    apply hDisp0 wasmAct15 rfl
    have hEq : wasmAct15 = wasmSeqOverflowCheck ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | humanReauthorize hs =>
    apply hDisp0 wasmAct16 rfl
    have hEq : wasmAct16 = wasmCheckActionArgBool offActArg0 ++ (wasmSeqOverflowCheck ++ _) := rfl
    rw [hEq, execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg0 hs _ mem rfl hAP32 hA.2.2]; dsimp only
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | migrate =>
    apply hDisp0 wasmAct17 rfl
    have hEq : wasmAct17 =
        [ .localGet 0, .i64Load offStageEpoch, .i64Const 1, .i64Add, .i64Eqz,
          .ifElse .empty [.i64Const 0, .ret] [] ] ++
        (wasmSeqOverflowCheck ++ _) := rfl
    rw [hEq]
    cases Nat.lt_or_ge (s.stageEpoch + 1) u64Mod with
    | inr hGeEp =>
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offStageEpoch s.stageEpoch _ mem rfl hSP32 hEpL (Nat.not_lt_of_ge hGeEp))
    | inl hLtEp =>
      rw [execInstrsAppend, execU64SuccGuardOk verifiedGovExecWasmModule fuel sPtr offStageEpoch s.stageEpoch _ mem rfl hSP32 hEpL hLtEp]; dsimp only
      exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
        (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL (fun hSeq => hOv ⟨hLtEp, hSeq⟩))
  | migrateReject => exact False.elim (hOv trivial)
  | amendObligation _ _ _ consent =>
    apply hDisp0 wasmAct19 rfl
    have hEq : wasmAct19 = wasmCheckActionArgBool offActArg3 ++ (wasmSeqOverflowCheck ++ _) := rfl
    rw [hEq, execInstrsAppend, execCheckActionArgBoolOk verifiedGovExecWasmModule fuel aPtr offActArg3 consent _ mem rfl hAP32 hA.2.2.2.2.2]; dsimp only
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offSeq s.seq _ mem rfl hSP32 hSeqL hOv)
  | clockTick =>
    apply hDisp0 wasmAct20 rfl
    have hEq : wasmAct20 =
        [ .localGet 0, .i64Load offClock, .i64Const 1, .i64Add, .i64Eqz,
          .ifElse .empty [.i64Const 0, .ret] [] ] ++ _ := rfl
    rw [hEq]
    exact execInstrsRetMatch verifiedGovExecWasmModule fuel _ _ _ _
      (execU64SuccGuardFail verifiedGovExecWasmModule fuel sPtr offClock s.clock _ mem rfl hSP32 hClkL hOv)

end Dao.Alignment.Runtime.GovExecWasmModule
