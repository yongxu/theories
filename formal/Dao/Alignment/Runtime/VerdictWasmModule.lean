import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Runtime.VerdictKernel
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.VerdictWasmScalars
import Dao.Alignment.Runtime.VerdictWasmCuts

set_option autoImplicit false
set_option genInjectivity false

/-!
# Compiled WASM verdict module and refinement theorems

**Main theorem.** `verifiedVerdictWasm_refines_evalVerdict`: Executing the compiled WASM verdict module on valid bounded requests refines `evalVerdict`.

Built on (`Init` + `Dao.Core.*` + the imported `Dao.Alignment.Runtime.*`
ONLY; zero `Mathlib`, zero `Dao.Analysis`, zero `IO`, zero `UInt64`, zero `deriving`, zero
`omega`/`simp`, no `sorry`) verified compiler from `Dao.Alignment.Runtime.VerdictKernel` to
executable zero-import, zero-float WASM 1.0 bytecode (`WasmCodec.encodeModule`):

1. **All 17 Scalar Kernel Functions (`dominant_target_idx` .. `bitmap_airgap_ok`)**: compiled to
   `WasmAst.WFunc`s inside `verifiedVerdictWasmModule` with exact universal refinement theorems
   for ALL `u64` inputs (`< 2^64`).
2. **Wire Cert & `eval_cut_bitmask` Fixed-Point Solver**: compiled over linear memory (`1` page =
   `65536` bytes) with exact universal refinement (`verifiedVerdictWasm_refines_evalCutBitmask`).
3. **Full `eval_verdict_bin` Multi-Clause + S2 Proposal + 4-Cut Pipeline**: compiled over flat
   8-byte-aligned linear-memory buffers with fail-closed `clauses.length > 50` overflow
   (`verifiedVerdictWasm_overflow_fails_closed`), universal refinement
   (`verifiedVerdictWasm_refines_evalVerdict`), and End-to-End Bytecode -> `AirGapCut` corollaries
   (`verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts`,
    `verifiedVerdictWasmHardCombinedBrokenForcesObstructed`).
4. **Bytecode Export & Structural Guarantees**: `verifiedVerdictWasmBytes` with zero-import,
   zero-float, and structural `decodeModule` roundtrip theorems.
-/

namespace Dao.Alignment.Runtime.VerdictWasmModule

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Runtime.AuditGuard
open Dao.Alignment.Runtime.VerdictKernel
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.VerdictWasmCuts

/-! ### 4.2 `eval_verdict_bin` (`fnIdx 20`) Compilation & End-to-End Refinement -/

private theorem execI32Ne (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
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
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wNe (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem modOkCall5 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4], mem := mem0 } fn.body =
        .normal { stack := [.i64 res], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4], mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  rw [hBody mem]; rfl

private theorem modOkCall5_1loc {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [.i64])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      ∃ lsOut : List WVal,
        execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 0], mem := mem0 } fn.body =
          .normal { stack := [.i64 res], locals := lsOut, mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 0], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody mem
  rw [hB]; rfl

private theorem modOkCall6_2loc {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [.i64, .i64])
    (fuel a0 a1 a2 a3 a4 a5 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      ∃ lsOut : List WVal,
        execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 0, .i64 0], mem := mem0 } fn.body =
          .normal { stack := [.i64 res], locals := lsOut, mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a5 :: .i64 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 0, .i64 0], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody mem
  rw [hB]; rfl

private theorem modOkCall4AddUniqueEdge {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i64, .i64]) (hRes : ft.results = [.i32])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut : List WVal,
      execInstrs mod fuel
        { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem }
        fn.body = .normal { stack := [.i32 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel
        { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem }
        fn.body = .ret { stack := [.i32 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1)
        { stack := .i64 a3 :: .i64 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem }
        [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem }
      fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

private theorem modOkCall6EvalCut {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 a4 a5 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut : List WVal,
      execInstrs mod fuel
        { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem }
        fn.body = .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1)
        { stack := .i32 a5 :: .i32 a4 :: .i32 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem }
        [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem }
      fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody
  rw [hB]; rfl

private theorem initialVerdictLt (am : Nat) : initialVerdict am < u64Mod := by
  unfold initialVerdict
  cases Nat.blt 0 am with
  | false => exact u64ModPos
  | true => exact ltU64 1 rfl

private theorem evalAirgapCutLt (t e tainted rev am : Nat) : evalAirgapCut t e tainted rev am < u64Mod :=
  Nat.lt_of_le_of_lt (evalAirgapCut_le_2 t e tainted rev am) (ltU64 2 rfl)

private theorem evalClauseVerdictLt (t e tainted rev nq am : Nat) :
    evalClauseVerdict t e tainted rev nq am < u64Mod :=
  Nat.lt_of_le_of_lt (evalClauseVerdict_le_2 t e tainted rev nq am) (ltU64 2 rfl)

private theorem combineVerdictCodeLt {a b : Nat} (ha : a < u64Mod) (hb : b < u64Mod) :
    combineVerdictCode a b < u64Mod := by
  unfold combineVerdictCode
  cases natEq a 2 || natEq b 2 with
  | true => exact ltU64 2 rfl
  | false =>
    cases natEq a 1 || natEq b 1 with
    | true => exact ltU64 1 rfl
    | false => exact u64ModPos

private theorem combineAirgapCodeLt {a b : Nat} (ha : a < u64Mod) (hb : b < u64Mod) :
    combineAirgapCode a b < u64Mod := by
  unfold combineAirgapCode
  cases natEq a 2 || natEq b 2 with
  | true => exact ltU64 2 rfl
  | false =>
    cases natEq a 1 || natEq b 1 with
    | true => exact ltU64 1 rfl
    | false => exact u64ModPos

private theorem combineMaskLt {a b : Nat} (ha : a < u64Mod) (hb : b < u64Mod) :
    combineMask a b < u64Mod :=
  bitOr64Lt ha hb

private theorem clauseHitMaskLt (t e nq : Nat) : clauseHitMask t e nq < u64Mod :=
  pack4LtU64 _ _ _ _

private theorem clauseRefutedMaskLt (t e nq : Nat) : clauseRefutedMask t e nq < u64Mod :=
  pack4LtU64 _ _ _ _

private theorem clauseEdgeMaskLe15 (t e tainted rev am : Nat) :
    clauseEdgeMask t e tainted rev am ≤ 15 := by
  unfold clauseEdgeMask
  let b0 := Nat.blt 0 tainted
  let b1 := natEq (evalAirgapCut t e tainted rev am) 2
  let b2 := natEq (evalAirgapCut t e tainted rev am) 1
  let b3 := (bitAt t 1 && (bitAt e 1 || bitAt e 2)) || bitAt e 0
  have h0 : cond b0 1 0 ≤ 1 := by cases b0 <;> exact natBleTrueIff _ 1 |>.mp rfl
  have h1 : cond b1 2 0 ≤ 2 := by cases b1 <;> exact natBleTrueIff _ 2 |>.mp rfl
  have h2 : cond b2 4 0 ≤ 4 := by cases b2 <;> exact natBleTrueIff _ 4 |>.mp rfl
  have h3 : cond b3 8 0 ≤ 8 := by cases b3 <;> exact natBleTrueIff _ 8 |>.mp rfl
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3

private theorem evalProposalAbstainLt (m lc thm trm : Nat) : evalProposalAbstain m lc thm trm < u64Mod :=
  Nat.lt_of_le_of_lt (evalProposalAbstain_le_1 m lc thm trm) (ltU64 1 rfl)

private theorem combineProposalVerdictLt {cv : Nat} (hcv : cv < u64Mod) (m lc thm trm : Nat) :
    combineProposalVerdict cv m lc thm trm < u64Mod :=
  combineVerdictCodeLt hcv (evalProposalAbstainLt m lc thm trm)

def evalVerdictCallReady (mod : WModule) : Prop :=
  evalCutCallReady mod ∧
  listGetOpt mod.funcs fnIdxDominantTarget = some fnDominantTarget ∧
  listGetOpt mod.funcs fnIdxDominantEffect = some fnDominantEffect ∧
  listGetOpt mod.funcs fnIdxInitialVerdict = some fnInitialVerdict ∧
  listGetOpt mod.funcs fnIdxEvalAirgapCut = some fnEvalAirgapCut ∧
  listGetOpt mod.funcs fnIdxClauseHitMask = some fnClauseHitMask ∧
  listGetOpt mod.funcs fnIdxClauseRefutedMask = some fnClauseRefutedMask ∧
  listGetOpt mod.funcs fnIdxEvalClauseVerdict = some fnEvalClauseVerdict ∧
  listGetOpt mod.funcs fnIdxCombineVerdict = some fnCombineVerdict ∧
  listGetOpt mod.funcs fnIdxCombineAirgap = some fnCombineAirgap ∧
  listGetOpt mod.funcs fnIdxCombineMask = some fnCombineMask ∧
  listGetOpt mod.funcs fnIdxEvalProposalAbstain = some fnEvalProposalAbstain ∧
  listGetOpt mod.funcs fnIdxCombineProposalVerdict = some fnCombineProposalVerdict ∧
  listGetOpt mod.funcs fnIdxClauseEdgeMask = some fnClauseEdgeMask ∧
  listGetOpt mod.funcs fnIdxEvalCutBitmask = some fnEvalCutBitmask ∧
  listGetOpt mod.funcs fnIdxAddUniqueEdge = some fnAddUniqueEdge

def wasmCallAddUniqueEdge (uInstr vInstr : List WInstr) : List WInstr :=
  [ .localGet 8, .localGet 9 ] ++ uInstr ++ vInstr ++
  [ .call fnIdxAddUniqueEdge, .localSet 10,
    .localGet 10, .localGet 9, .i32Ne,
    .ifElse .empty [.localGet 32, .i64Const 1, .i64Add, .localSet 32] [],
    .localGet 10, .localSet 9 ]

def wasmEvalVerdictGuards : List WInstr :=
  [ .localGet 0, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 1, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i32Const 24, .i32Add, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load 0, .localSet 12,
    .localGet 0, .i64Load 8, .localSet 13,
    .localGet 0, .i64Load 16, .localSet 14,
    .localGet 13, .i64Const 50, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 14, .i64Const 1024, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 13, .i32WrapI64, .localSet 2,
    .localGet 14, .i32WrapI64, .localSet 3,
    .localGet 0, .i32Const 24, .i32Add, .localGet 2, .i32Const 40, .i32Mul, .i32Add, .localTee 11,
    .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localTee 4,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 1, .i32Const 4280, .i32Add, .localGet 3, .i32Const 8, .i32Mul, .i32Add, .localTee 5,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .localGet 5, .i32LtU,
    .localGet 1, .localGet 4, .i32LtU, .i32And,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmEvalVerdictClauseScalar : List WInstr :=
  [ .localGet 0, .i32Const 24, .i32Add, .localGet 6, .i32Const 40, .i32Mul, .i32Add, .localTee 7,
    .i64Load 0, .localSet 20,
    .localGet 7, .i64Load 8, .localSet 21,
    .localGet 7, .i64Load 16, .localSet 22,
    .localGet 7, .i64Load 24, .localSet 23,
    .localGet 7, .i64Load 32, .localSet 24,
    .localGet 20, .localGet 21, .localGet 22, .localGet 23, .localGet 12,
    .call fnIdxEvalAirgapCut, .localSet 25,
    .localGet 20, .localGet 21, .localGet 22, .localGet 23, .localGet 24, .localGet 12,
    .call fnIdxEvalClauseVerdict, .localSet 26,
    .localGet 1, .localGet 6, .i32Const 8, .i32Mul, .i32Add, .localGet 26, .i64Store 280,
    .localGet 1, .localGet 6, .i32Const 8, .i32Mul, .i32Add, .localGet 25, .i64Store 680,
    .localGet 15, .localGet 20, .localGet 21, .localGet 24, .call fnIdxClauseHitMask,
    .call fnIdxCombineMask, .localSet 15,
    .localGet 16, .localGet 20, .localGet 21, .localGet 24, .call fnIdxClauseRefutedMask,
    .call fnIdxCombineMask, .localSet 16,
    .localGet 17, .localGet 25, .call fnIdxCombineAirgap, .localSet 17,
    .localGet 18, .localGet 26, .call fnIdxCombineVerdict, .localSet 18,
    .localGet 20, .localGet 21, .localGet 22, .localGet 23, .localGet 12,
    .call fnIdxClauseEdgeMask, .localSet 27 ]

def wasmEvalVerdictClauseStep : List WInstr :=
  wasmEvalVerdictClauseScalar ++
  wasmTestBit64 27 0 ++
  [ .ifElse .empty
      (wasmCallAddUniqueEdge [.i64Const 0] [.localGet 28])
      (wasmCallAddUniqueEdge [.i64Const 4] [.localGet 28]) ] ++
  wasmTestBit64 27 1 ++
  [ .ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2]) [] ] ++
  wasmTestBit64 27 2 ++
  [ .ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 3]) [] ] ++
  wasmTestBit64 27 3 ++
  [ .ifElse .empty
      (wasmCallAddUniqueEdge [.i64Const 1] [.localGet 28] ++
       wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2])
      [],
    .localGet 28, .i64Const 1, .i64Add, .localSet 28 ]

private theorem wasmEvalVerdictClauseStepSplit :
    wasmEvalVerdictClauseStep =
      wasmEvalVerdictClauseScalar ++
      ((wasmTestBit64 27 0 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.i64Const 0] [.localGet 28]) (wasmCallAddUniqueEdge [.i64Const 4] [.localGet 28])]) ++
       ((wasmTestBit64 27 1 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2]) []]) ++
        ((wasmTestBit64 27 2 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 3]) []]) ++
         ((wasmTestBit64 27 3 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.i64Const 1] [.localGet 28] ++ wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2]) []]) ++
          [.localGet 28, .i64Const 1, .i64Add, .localSet 28])))) := rfl

def wasmEvalVerdictPropStep : List WInstr :=
  [ .localGet 11, .localGet 6, .i32Const 16, .i32Mul, .i32Add, .localTee 7,
    .i64Load 0, .localSet 29,
    .localGet 7, .i64Load 8, .localSet 30,
    .localGet 29, .localGet 30, .localGet 15, .localGet 16,
    .call fnIdxEvalProposalAbstain, .localSet 31,
    .localGet 1, .localGet 6, .i32Const 8, .i32Mul, .i32Add, .localGet 31, .i64Store 4280,
    .localGet 19, .localGet 31, .i64Add, .localSet 19,
    .localGet 18, .localGet 29, .localGet 30, .localGet 15, .localGet 16,
    .call fnIdxCombineProposalVerdict, .localSet 18 ]

def wasmEvalVerdictCutsAndOut : List WInstr :=
  [ .i64Const 5, .localGet 13, .i64Add, .localSet 33,
    .localGet 33, .i64Const 1, .i64Const 2, .localGet 8, .localGet 9, .localGet 1, .i32Const 56, .i32Add,
    .call fnIdxEvalCutBitmask, .drop,
    .localGet 33, .i64Const 2, .i64Const 2, .localGet 8, .localGet 9, .localGet 1, .i32Const 112, .i32Add,
    .call fnIdxEvalCutBitmask, .drop,
    .localGet 33, .i64Const 3, .i64Const 2, .localGet 8, .localGet 9, .localGet 1, .i32Const 168, .i32Add,
    .call fnIdxEvalCutBitmask, .drop,
    .localGet 33, .i64Const 1, .i64Const 3, .localGet 8, .localGet 9, .localGet 1, .i32Const 224, .i32Add,
    .call fnIdxEvalCutBitmask, .drop,
    .localGet 1, .localGet 13, .i64Store 0,
    .localGet 1, .localGet 15, .i64Store 8,
    .localGet 1, .localGet 16, .i64Store 16,
    .localGet 1, .localGet 19, .i64Store 24,
    .localGet 1, .localGet 18, .i64Store 32,
    .localGet 1, .localGet 17, .i64Store 40,
    .localGet 1, .localGet 32, .i64Store 48,
    .i64Const 1 ]

def wasmEvalVerdictBody : List WInstr :=
  wasmEvalVerdictGuards ++
  [ .localGet 1, .i32Const 1080, .i32Add, .localSet 8,
    .i32Const 0, .localSet 9,
    .i64Const 0, .localSet 32,
    .i64Const 0, .localSet 15,
    .i64Const 0, .localSet 16,
    .i64Const 0, .localSet 17,
    .localGet 12, .call fnIdxInitialVerdict, .localSet 18,
    .i64Const 5, .localSet 28 ] ++
  wasmForLoop 6 2 wasmEvalVerdictClauseStep ++
  [ .i64Const 0, .localSet 19 ] ++
  wasmForLoop 6 3 wasmEvalVerdictPropStep ++
  wasmEvalVerdictCutsAndOut

private theorem wasmEvalVerdictBodySplit :
    wasmEvalVerdictBody =
      wasmEvalVerdictGuards ++
      ([ .localGet 1, .i32Const 1080, .i32Add, .localSet 8,
         .i32Const 0, .localSet 9,
         .i64Const 0, .localSet 32,
         .i64Const 0, .localSet 15,
         .i64Const 0, .localSet 16,
         .i64Const 0, .localSet 17,
         .localGet 12, .call fnIdxInitialVerdict, .localSet 18,
         .i64Const 5, .localSet 28 ] ++
       (wasmForLoop 6 2 wasmEvalVerdictClauseStep ++
        (([ .i64Const 0, .localSet 19 ] ++ wasmForLoop 6 3 wasmEvalVerdictPropStep) ++
         wasmEvalVerdictCutsAndOut))) := rfl

def fnEvalVerdictBin : WFunc :=
  { typeIdx := 8
    locals := [ .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
                .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
                .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64 ]
    body := wasmEvalVerdictBody }

private def evalVerdictParamsOk (ls : List WVal) (ip op : Nat) : Prop :=
  ls.length = 34 ∧
  listGetOpt ls 0 = some (.i32 ip) ∧
  listGetOpt ls 1 = some (.i32 op)

private theorem evalVerdictParamsSetGe2 {ls ls' : List WVal} {k : Nat} {val : WVal}
    {ip op : Nat} (hk : 2 ≤ k) (hSet : listSet ls k val = some ls')
    (hOk : evalVerdictParamsOk ls ip op) :
    evalVerdictParamsOk ls' ip op := by
  have hLen := listSetLength ls ls' k val hSet
  have hNe (j : Nat) (hj : j < 2) : j ≠ k := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hj hk) (h ▸ Nat.le_refl k)
  exact ⟨Eq.trans hLen hOk.1,
    Eq.trans (listGetOptSetNe ls ls' k 0 val hSet (hNe 0 (@natBltTrueIff 0 2 |>.mp rfl))) hOk.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 1 val hSet (hNe 1 (@natBltTrueIff 1 2 |>.mp rfl))) hOk.2.2⟩

theorem execEvalVerdictBinOverflow (mod : WModule) (fuel ip op am cc pc : Nat)
    (hIp : ip + 24 ≤ memPageBytes) (hOp : op ≤ memPageBytes)
    (hOv : 50 < cc)
    (mem : WMem)
    (hAm : loadU64LE mem (ip + 0) = some am)
    (hCc : loadU64LE mem (ip + 8) = some cc)
    (hPc : loadU64LE mem (ip + 16) = some pc) :
    ∃ lsR,
      execInstrs mod fuel
          { stack := [], locals := [.i32 ip, .i32 op] ++ fnEvalVerdictBin.locals.map wValDefault, mem := mem }
          wasmEvalVerdictBody =
        .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
  let ls0 : List WVal := [.i32 ip, .i32 op] ++ fnEvalVerdictBin.locals.map wValDefault
  have hOk0 : evalVerdictParamsOk ls0 ip op := ⟨rfl, rfl, rfl⟩
  have hIpLe : ip ≤ memPageBytes := Nat.le_trans (Nat.le_add_right ip 24) hIp
  have hIp32 : ip < u32Mod := ltU32OfLePage hIpLe
  have hOp32 : op < u32Mod := ltU32OfLePage hOp
  have hIp24_32 : ip + 24 < u32Mod := ltU32OfLePage hIp
  have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  have h65536_32 : 65536 < u32Mod := ltU32OfLePage (Nat.le_refl 65536)
  have hAmLt : am < u64Mod := loadU64LELt hAm
  have hCcLt : cc < u64Mod := loadU64LELt hCc
  have hPcLt : pc < u64Mod := loadU64LELt hPc
  obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls0 12 (.i64 am) (hOk0.1 ▸ (@natBltTrueIff 12 34).mp rfl)
  have hOk12 := evalVerdictParamsSetGe2 (natBleTrueIff 2 12 |>.mp rfl) hSet12 hOk0
  obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 cc) (hOk12.1 ▸ (@natBltTrueIff 13 34).mp rfl)
  have hOk13 := evalVerdictParamsSetGe2 (natBleTrueIff 2 13 |>.mp rfl) hSet13 hOk12
  obtain ⟨ls14, hSet14, _⟩ := listSetSomeOfLt ls13 14 (.i64 pc) (hOk13.1 ▸ (@natBltTrueIff 14 34).mp rfl)
  have hOk14 := evalVerdictParamsSetGe2 (natBleTrueIff 2 14 |>.mp rfl) hSet14 hOk13
  have h13_14 : listGetOpt ls14 13 = some (.i64 cc) :=
    Eq.trans (listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet13)
  have hGtIp : Nat.blt 65536 ip = false := by
    cases hB : Nat.blt 65536 ip with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hIpLe)
  have hGtOp : Nat.blt 65536 op = false := by
    cases hB : Nat.blt 65536 op with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hOp)
  have hGtIp24 : Nat.blt 65536 (ip + 24) = false := by
    cases hB : Nat.blt 65536 (ip + 24) with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hIp)
  have hRetPrefix : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
        .localGet 1, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
        .localGet 0, .i32Const 24, .i32Add, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
        .localGet 0, .i64Load 0, .localSet 12,
        .localGet 0, .i64Load 8, .localSet 13,
        .localGet 0, .i64Load 16, .localSet 14,
        .localGet 13, .i64Const 50, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] =
      .ret { stack := [.i64 0], locals := ls14, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel ip 65536 [] ls0 mem hIp32 h65536_32)) ?_; dsimp only
    rw [hGtIp]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _
      (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk0.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel op 65536 [] ls0 mem hOp32 h65536_32)) ?_; dsimp only
    rw [hGtOp]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _
      (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ip 24 [] ls0 mem hIp32 h24_32 hIp24_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (ip + 24) 65536 [] ls0 mem hIp24_32 h65536_32)) ?_; dsimp only
    rw [hGtIp24]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _
      (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 ip am [] ls0 mem hIp32 hAm)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 12] _ _ (execLocalSet mod fuel 12 (.i64 am) [] ls0 ls12 mem hSet12)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk12.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 ip cc [] ls12 mem hIp32 hCc)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 13] _ _ (execLocalSet mod fuel 13 (.i64 cc) [] ls12 ls13 mem hSet13)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk13.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 16] _ _ (execI64Load mod fuel 16 ip pc [] ls13 mem hIp32 hPc)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 14] _ _ (execLocalSet mod fuel 14 (.i64 pc) [] ls13 ls14 mem hSet14)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 13] _ _ (execLocalGet mod fuel 13 _ h13_14)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 50] _ _ (execI64Const mod fuel 50 _ (ltU64 50 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel cc 50 [] ls14 mem hCcLt (ltU64 50 rfl))) ?_; dsimp only
    rw [natBltTrueIff.mpr hOv]
    exact execGuardRetZero mod fuel true [] ls14 mem
  refine ⟨ls14, ?_⟩
  unfold wasmEvalVerdictBody wasmEvalVerdictGuards
  change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 1, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 0, .i32Const 24, .i32Add, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 0, .i64Load 0, .localSet 12,
         .localGet 0, .i64Load 8, .localSet 13,
         .localGet 0, .i64Load 16, .localSet 14,
         .localGet 13, .i64Const 50, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) = _
  exact execInstrsAppendRet mod fuel _ _ _ _ hRetPrefix

private theorem evalVerdictGuardsOk (mod : WModule) (fuel ip op : Nat)
    (req : VerdictRequest)
    (hCl50 : req.clauses.length ≤ 50)
    (mem : WMem)
    (hReq : memHasVerdictRequest mem ip req)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (ls0 : List WVal)
    (hOk0 : evalVerdictParamsOk ls0 ip op) :
    ∃ ls1, execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmEvalVerdictGuards =
        .normal { stack := [], locals := ls1, mem := mem } ∧
      evalVerdictParamsOk ls1 ip op ∧
      listGetOpt ls1 2 = some (.i32 req.clauses.length) ∧
      listGetOpt ls1 3 = some (.i32 req.rawProposals.length) ∧
      listGetOpt ls1 11 = some (.i32 (ip + 24 + req.clauses.length * 40)) ∧
      listGetOpt ls1 12 = some (.i64 req.actionMode) ∧
      listGetOpt ls1 13 = some (.i64 req.clauses.length) ∧
      listGetOpt ls1 14 = some (.i64 req.rawProposals.length) := by
  have hInEnd : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ memPageBytes := hReq.1
  have hPcLe : req.rawProposals.length ≤ 1024 := hReq.2.1
  have hAm := hReq.2.2.1
  have hCc := hReq.2.2.2.1
  have hPc := hReq.2.2.2.2.1
  have hPropsEnd : (ip + 24 + req.clauses.length * 40) ≤ memPageBytes :=
    Nat.le_trans (Nat.le_add_right _ _) hInEnd
  have hIp24 : ip + 24 ≤ memPageBytes :=
    Nat.le_trans (Nat.le_add_right _ _) hPropsEnd
  have hIpLe : ip ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hIp24
  have hOpLe : op ≤ memPageBytes :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hOutEnd)
  have hOp4280 : op + 4280 ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hOutEnd
  have hIp32 : ip < u32Mod := ltU32OfLePage hIpLe
  have hOp32 : op < u32Mod := ltU32OfLePage hOpLe
  have hIp24_32 : ip + 24 < u32Mod := ltU32OfLePage hIp24
  have hPropsPtr32 : ip + 24 + req.clauses.length * 40 < u32Mod := ltU32OfLePage hPropsEnd
  have hInEnd32 : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 < u32Mod := ltU32OfLePage hInEnd
  have hOp4280_32 : op + 4280 < u32Mod := ltU32OfLePage hOp4280
  have hOutEnd32 : op + 4280 + req.rawProposals.length * 8 < u32Mod := ltU32OfLePage hOutEnd
  have hCc32 : req.clauses.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hCl50 (natBleTrueIff 50 65536 |>.mp rfl))
  have hPc32 : req.rawProposals.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hPcLe (natBleTrueIff 1024 65536 |>.mp rfl))
  have hCcMul32 : req.clauses.length * 40 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ (ip + 24)) hPropsEnd)
  have hPcMul16_32 : req.rawProposals.length * 16 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ (ip + 24 + req.clauses.length * 40)) hInEnd)
  have hPcMul8_32 : req.rawProposals.length * 8 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ (op + 4280)) hOutEnd)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLePage (natBleTrueIff 40 65536 |>.mp rfl)
  have h4280_32 : 4280 < u32Mod := ltU32OfLePage (natBleTrueIff 4280 65536 |>.mp rfl)
  have h65536_32 : 65536 < u32Mod := ltU32OfLePage (Nat.le_refl 65536)
  have hAmLt : req.actionMode < u64Mod := loadU64LELt hAm
  have hCcLt : req.clauses.length < u64Mod := loadU64LELt hCc
  have hPcLt : req.rawProposals.length < u64Mod := loadU64LELt hPc
  obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls0 12 (.i64 req.actionMode) (hOk0.1 ▸ (@natBltTrueIff 12 34).mp rfl)
  have hOk12 := evalVerdictParamsSetGe2 (natBleTrueIff 2 12 |>.mp rfl) hSet12 hOk0
  obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 req.clauses.length) (hOk12.1 ▸ (@natBltTrueIff 13 34).mp rfl)
  have hOk13 := evalVerdictParamsSetGe2 (natBleTrueIff 2 13 |>.mp rfl) hSet13 hOk12
  obtain ⟨ls14, hSet14, _⟩ := listSetSomeOfLt ls13 14 (.i64 req.rawProposals.length) (hOk13.1 ▸ (@natBltTrueIff 14 34).mp rfl)
  have hOk14 := evalVerdictParamsSetGe2 (natBleTrueIff 2 14 |>.mp rfl) hSet14 hOk13
  obtain ⟨ls2, hSet2, _⟩ := listSetSomeOfLt ls14 2 (.i32 req.clauses.length) (hOk14.1 ▸ (@natBltTrueIff 2 34).mp rfl)
  have hOk2 := evalVerdictParamsSetGe2 (Nat.le_refl 2) hSet2 hOk14
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls2 3 (.i32 req.rawProposals.length) (hOk2.1 ▸ (@natBltTrueIff 3 34).mp rfl)
  have hOk3 := evalVerdictParamsSetGe2 (natBleTrueIff 2 3 |>.mp rfl) hSet3 hOk2
  obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls3 11 (.i32 (ip + 24 + req.clauses.length * 40)) (hOk3.1 ▸ (@natBltTrueIff 11 34).mp rfl)
  have hOk11 := evalVerdictParamsSetGe2 (natBleTrueIff 2 11 |>.mp rfl) hSet11 hOk3
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls11 4 (.i32 (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16)) (hOk11.1 ▸ (@natBltTrueIff 4 34).mp rfl)
  have hOk4 := evalVerdictParamsSetGe2 (natBleTrueIff 2 4 |>.mp rfl) hSet4 hOk11
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i32 (op + 4280 + req.rawProposals.length * 8)) (hOk4.1 ▸ (@natBltTrueIff 5 34).mp rfl)
  have hOk5 := evalVerdictParamsSetGe2 (natBleTrueIff 2 5 |>.mp rfl) hSet5 hOk4
  have hPres5 (k : Nat) (hk11 : k ≠ 11) (hk4 : k ≠ 4) (hk5 : k ≠ 5) : listGetOpt ls5 k = listGetOpt ls3 k := by
    rw [listGetOptSetNe _ _ 5 k _ hSet5 hk5]
    rw [listGetOptSetNe _ _ 4 k _ hSet4 hk4]
    exact listGetOptSetNe _ _ 11 k _ hSet11 hk11
  have hPres3_14 (k : Nat) (hk2 : k ≠ 2) (hk3 : k ≠ 3) : listGetOpt ls3 k = listGetOpt ls14 k := by
    rw [listGetOptSetNe _ _ 3 k _ hSet3 hk3]
    exact listGetOptSetNe _ _ 2 k _ hSet2 hk2
  have h2_5 : listGetOpt ls5 2 = some (.i32 req.clauses.length) :=
    Eq.trans (hPres5 2 (by decide) (by decide) (by decide))
      (Eq.trans (listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)) (listGetOptSetSelf _ _ _ _ hSet2))
  have h3_5 : listGetOpt ls5 3 = some (.i32 req.rawProposals.length) :=
    Eq.trans (hPres5 3 (by decide) (by decide) (by decide)) (listGetOptSetSelf _ _ _ _ hSet3)
  have h11_5 : listGetOpt ls5 11 = some (.i32 (ip + 24 + req.clauses.length * 40)) :=
    Eq.trans (listGetOptSetNe _ _ 5 11 _ hSet5 (by decide))
      (Eq.trans (listGetOptSetNe _ _ 4 11 _ hSet4 (by decide)) (listGetOptSetSelf _ _ _ _ hSet11))
  have h12_5 : listGetOpt ls5 12 = some (.i64 req.actionMode) :=
    Eq.trans (hPres5 12 (by decide) (by decide) (by decide))
      (Eq.trans (hPres3_14 12 (by decide) (by decide))
        (Eq.trans (listGetOptSetNe _ _ 14 12 _ hSet14 (by decide))
          (Eq.trans (listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)) (listGetOptSetSelf _ _ _ _ hSet12))))
  have h13_5 : listGetOpt ls5 13 = some (.i64 req.clauses.length) :=
    Eq.trans (hPres5 13 (by decide) (by decide) (by decide))
      (Eq.trans (hPres3_14 13 (by decide) (by decide))
        (Eq.trans (listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet13)))
  have h14_5 : listGetOpt ls5 14 = some (.i64 req.rawProposals.length) :=
    Eq.trans (hPres5 14 (by decide) (by decide) (by decide))
      (Eq.trans (hPres3_14 14 (by decide) (by decide)) (listGetOptSetSelf _ _ _ _ hSet14))
  have hF (a b : Nat) (h : a ≤ b) : Nat.blt b a = false := by
    cases hB : Nat.blt b a with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge h)
  have hOvF : (Nat.blt ip (op + 4280 + req.rawProposals.length * 8) &&
      Nat.blt op (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16)) = false := by
    cases hDisj with
    | inl hL => rw [hF _ _ hL, Bool.and_false]
    | inr hR => rw [hF _ _ hR, Bool.false_and]
  refine ⟨ls5, ?_, hOk5, h2_5, h3_5, h11_5, h12_5, h13_5, h14_5⟩
  unfold wasmEvalVerdictGuards
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel ip 65536 [] ls0 mem hIp32 h65536_32)) ?_; dsimp only
  rw [hF ip 65536 hIpLe]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk0.2.2)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel op 65536 [] ls0 mem hOp32 h65536_32)) ?_; dsimp only
  rw [hF op 65536 hOpLe]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ip 24 [] ls0 mem hIp32 h24_32 hIp24_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (ip + 24) 65536 [] ls0 mem hIp24_32 h65536_32)) ?_; dsimp only
  rw [hF (ip + 24) 65536 hIp24]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk0.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 ip req.actionMode [] ls0 mem hIp32 hAm)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localSet 12] _ _ (execLocalSet mod fuel 12 (.i64 req.actionMode) [] ls0 ls12 mem hSet12)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk12.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 ip req.clauses.length [] ls12 mem hIp32 hCc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localSet 13] _ _ (execLocalSet mod fuel 13 (.i64 req.clauses.length) [] ls12 ls13 mem hSet13)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk13.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 16] _ _ (execI64Load mod fuel 16 ip req.rawProposals.length [] ls13 mem hIp32 hPc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localSet 14] _ _ (execLocalSet mod fuel 14 (.i64 req.rawProposals.length) [] ls13 ls14 mem hSet14)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 13] _ _ (execLocalGet mod fuel 13 _ (Eq.trans (listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet13)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 50] _ _ (execI64Const mod fuel 50 _ (ltU64 50 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel req.clauses.length 50 [] ls14 mem hCcLt (ltU64 50 rfl))) ?_; dsimp only
  rw [hF _ _ hCl50]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls14 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 14] _ _ (execLocalGet mod fuel 14 _ (listGetOptSetSelf _ _ _ _ hSet14))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1024] _ _ (execI64Const mod fuel 1024 _ (natBltTrueIff.mp rfl : (1024 : Nat) < u64Mod))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel req.rawProposals.length 1024 [] ls14 mem hPcLt (natBltTrueIff.mp rfl : (1024 : Nat) < u64Mod))) ?_; dsimp only
  rw [hF _ _ hPcLe]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls14 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 13] _ _ (execLocalGet mod fuel 13 _ (Eq.trans (listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet13)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32WrapI64] _ _ (execI32WrapI64 mod fuel req.clauses.length [] ls14 mem hCc32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localSet 2] _ _ (execLocalSet mod fuel 2 (.i32 req.clauses.length) [] ls14 ls2 mem hSet2)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 14] _ _ (execLocalGet mod fuel 14 _ (Eq.trans (listGetOptSetNe _ _ 2 14 _ hSet2 (by decide)) (listGetOptSetSelf _ _ _ _ hSet14)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32WrapI64] _ _ (execI32WrapI64 mod fuel req.rawProposals.length [] ls2 mem hPc32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localSet 3] _ _ (execLocalSet mod fuel 3 (.i32 req.rawProposals.length) [] ls2 ls3 mem hSet3)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk3.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ip 24 [] ls3 mem hIp32 h24_32 hIp24_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ (Eq.trans (listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)) (listGetOptSetSelf _ _ _ _ hSet2)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 40] _ _ (execI32Const mod fuel 40 _ h40_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel req.clauses.length 40 [.i32 (ip + 24)] ls3 mem hCc32 h40_32 hCcMul32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel (ip + 24) (req.clauses.length * 40) [] ls3 mem hIp24_32 hCcMul32 hPropsPtr32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localTee 11] _ _ (execLocalTee mod fuel 11 (.i32 (ip + 24 + req.clauses.length * 40)) [] ls3 ls11 mem hSet11)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ (Eq.trans (listGetOptSetNe _ _ 11 3 _ hSet11 (by decide)) (listGetOptSetSelf _ _ _ _ hSet3)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ h16_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel req.rawProposals.length 16 [.i32 (ip + 24 + req.clauses.length * 40)] ls11 mem hPc32 h16_32 hPcMul16_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel (ip + 24 + req.clauses.length * 40) (req.rawProposals.length * 16) [] ls11 mem hPropsPtr32 hPcMul16_32 hInEnd32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localTee 4] _ _ (execLocalTee mod fuel 4 (.i32 (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16)) [] ls11 ls4 mem hSet4)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16) 65536 [] ls4 mem hInEnd32 h65536_32)) ?_; dsimp only
  rw [hF _ 65536 hInEnd]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls4 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk4.2.2)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 4280] _ _ (execI32Const mod fuel 4280 _ h4280_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel op 4280 [] ls4 mem hOp32 h4280_32 hOp4280_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ (Eq.trans (listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)) (Eq.trans (listGetOptSetNe _ _ 11 3 _ hSet11 (by decide)) (listGetOptSetSelf _ _ _ _ hSet3))))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 8] _ _ (execI32Const mod fuel 8 _ h8_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel req.rawProposals.length 8 [.i32 (op + 4280)] ls4 mem hPc32 h8_32 hPcMul8_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel (op + 4280) (req.rawProposals.length * 8) [] ls4 mem hOp4280_32 hPcMul8_32 hOutEnd32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 (.i32 (op + 4280 + req.rawProposals.length * 8)) [] ls4 ls5 mem hSet5)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 65536] _ _ (execI32Const mod fuel 65536 _ h65536_32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (op + 4280 + req.rawProposals.length * 8) 65536 [] ls5 mem hOutEnd32 h65536_32)) ?_; dsimp only
  rw [hF _ 65536 hOutEnd]
  refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls5 mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOk5.2.1)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ (listGetOptSetSelf _ _ _ _ hSet5))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32LtU] _ _ (execI32LtU mod fuel ip (op + 4280 + req.rawProposals.length * 8) [] ls5 mem hIp32 hOutEnd32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk5.2.2)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ (Eq.trans (listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)) (listGetOptSetSelf _ _ _ _ hSet4)))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32LtU] _ _ (execI32LtU mod fuel op (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16) _ ls5 mem hOp32 hInEnd32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel (Nat.blt ip (op + 4280 + req.rawProposals.length * 8)) (Nat.blt op (ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16)) [] ls5 mem)) ?_; dsimp only
  rw [hOvF]
  exact execGuardRetZero mod fuel false [] ls5 mem

private theorem memHasU64ArrayAppend {m1 m2 : WMem} {base val : Nat} {xs : List Nat}
    (hXs : memHasU64Array m1 base xs)
    (hStore : storeU64LE m1 (base + xs.length * 8) val = some m2)
    (hVal : val < u64Mod) :
    memHasU64Array m2 base (xs ++ [val]) := by
  intro idx x hGet
  cases listGetOptAppendSingleCases xs val idx x hGet with
  | inl hOld =>
    have hLt : idx < xs.length := hOld.1
    have hStep : idx * 8 + 8 ≤ xs.length * 8 := by
      have h1 : (idx + 1) * 8 ≤ xs.length * 8 := Nat.mul_le_mul_right 8 hLt
      rw [addMulSplit, Nat.one_mul] at h1; exact h1
    have hDisj : (base + idx * 8) + 8 ≤ base + xs.length * 8 := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hStep base
    rw [loadU64LEStoreU64LEDisjoint hStore (Or.inr hDisj)]
    exact hXs idx x hOld.2
  | inr hAt =>
    rw [hAt.1, hAt.2]
    have hL := loadU64LEStoreU64LESelf hStore
    rw [i64MaskId hVal] at hL
    exact hL

private theorem execCallAddUniqueEdge (mod : WModule) (fuel ep u v : Nat)
    (edges : List (Nat × Nat))
    (uInstr vInstr : List WInstr)
    (hFn19 : listGetOpt mod.funcs fnIdxAddUniqueEdge = some fnAddUniqueEdge)
    (hTy9 : listGetOpt mod.types fnAddUniqueEdge.typeIdx = some tyAddUniqueEdge)
    (hLe200 : edges.length ≤ 200)
    (hLen : edges.length < 200 ∨ hasEdge edges (u, v) = true)
    (hEdgesEnd : ep + 200 * 16 ≤ memPageBytes)
    (hu : u < u64Mod) (hv : v < u64Mod)
    (hFuel : edges.length + 2 ≤ fuel)
    (ls : List WVal) (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges)
    (hLsLen : ls.length = 34)
    (h8 : listGetOpt ls 8 = some (.i32 ep))
    (h9 : listGetOpt ls 9 = some (.i32 edges.length))
    (h32 : listGetOpt ls 32 = some (.i64 edges.length))
    (huInstr : ∀ rest,
      execInstrs mod fuel { stack := rest, locals := ls, mem := mem } uInstr =
        .normal { stack := .i64 u :: rest, locals := ls, mem := mem })
    (hvInstr : ∀ rest,
      execInstrs mod fuel { stack := rest, locals := ls, mem := mem } vInstr =
        .normal { stack := .i64 v :: rest, locals := ls, mem := mem }) :
    ∃ lsOut memOut,
      execInstrs mod fuel { stack := [], locals := ls, mem := mem } (wasmCallAddUniqueEdge uInstr vInstr) =
        .normal { stack := [], locals := lsOut, mem := memOut } ∧
      lsOut.length = 34 ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 ep ∧
      memPreservesRange mem memOut (ep + 3200) memPageBytes ∧
      memHasEdges memOut ep (addUniqueEdge edges u v) ∧
      (addUniqueEdge edges u v).length ≤ 200 ∧
      listGetOpt lsOut 8 = some (.i32 ep) ∧
      listGetOpt lsOut 9 = some (.i32 (addUniqueEdge edges u v).length) ∧
      listGetOpt lsOut 32 = some (.i64 (addUniqueEdge edges u v).length) ∧
      (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsOut k = listGetOpt ls k) := by
  have hPred : ∃ f, fuel = f + 1 := by
    have hPos : 0 < fuel := Nat.lt_of_lt_of_le (Nat.add_pos_right _ (Nat.zero_lt_succ 1)) hFuel
    cases fuel with
    | zero => exact absurd hPos (Nat.lt_irrefl 0)
    | succ f => exact ⟨f, rfl⟩
  obtain ⟨f, rfl⟩ := hPred
  have hFuelBody : edges.length + 1 ≤ f := Nat.le_of_succ_le_succ hFuel
  let edges' := addUniqueEdge edges u v
  have hLe200' : edges'.length ≤ 200 := by
    unfold edges' addUniqueEdge
    cases hHas : hasEdge edges (u, v) with
    | true => exact hLe200
    | false =>
      have hLt : edges.length < 200 := by
        cases hLen with
        | inl h => exact h
        | inr hT => rw [hT] at hHas; cases hHas
      dsimp only [cond]
      rw [lengthAppend]
      exact hLt
  have hEc32 : edges.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hLe200 (natBleTrueIff 200 65536 |>.mp rfl))
  have hEc32' : edges'.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hLe200' (natBleTrueIff 200 65536 |>.mp rfl))
  have hEc64 : edges.length < u64Mod :=
    Nat.lt_of_le_of_lt hLe200 (ltU64 200 rfl)
  obtain ⟨lsBodyOut, memOut, hBodyExec, hPagesOut, hPreOut, hPostOut, hEdgesOut⟩ :=
    execAddUniqueEdgeBodyOk mod f ep u v edges hLe200 hLen hEdgesEnd hu hv hFuelBody mem hPages hEdges
  have hCallEdge : ∀ rest0 locals0,
      execInstrs mod (f + 1)
          { stack := .i64 v :: .i64 u :: .i32 edges.length :: .i32 ep :: rest0, locals := locals0, mem := mem }
          [.call fnIdxAddUniqueEdge] =
        .normal { stack := .i32 edges'.length :: rest0, locals := locals0, mem := memOut } := fun rest0 locals0 =>
    modOkCall4AddUniqueEdge hFn19 hTy9 rfl rfl f ep edges.length u v rest0 locals0 mem memOut edges'.length
      ⟨lsBodyOut, hBodyExec⟩
  obtain ⟨ls10, hSet10, hLen10⟩ := listSetSomeOfLt ls 10 (.i32 edges'.length) (hLsLen ▸ (@natBltTrueIff 10 34).mp rfl)
  have h9_10 : listGetOpt ls10 9 = some (.i32 edges.length) :=
    Eq.trans (listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)) h9
  have h10_10 : listGetOpt ls10 10 = some (.i32 edges'.length) := listGetOptSetSelf _ _ _ _ hSet10
  have h32_10 : listGetOpt ls10 32 = some (.i64 edges.length) :=
    Eq.trans (listGetOptSetNe _ _ 10 32 _ hSet10 (by decide)) h32
  have h10Len : ls10.length = 34 := Eq.trans hLen10 hLsLen
  obtain ⟨ls32, hSet32, hLen32⟩ := listSetSomeOfLt ls10 32 (.i64 (edges.length + 1)) (h10Len ▸ (@natBltTrueIff 32 34).mp rfl)
  let condNe : Bool := !(natEq edges'.length edges.length)
  let lsMid := cond condNe ls32 ls10
  have hMidLen : lsMid.length = 34 := by
    cases hCN : condNe with
    | false => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact h10Len
    | true => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact Eq.trans hLen32 h10Len
  have h10_Mid : listGetOpt lsMid 10 = some (.i32 edges'.length) := by
    cases hCN : condNe with
    | false => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact h10_10
    | true => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact Eq.trans (listGetOptSetNe _ _ 32 10 _ hSet32 (by decide)) h10_10
  have h32_Mid : listGetOpt lsMid 32 = some (.i64 edges'.length) := by
    cases hHas : hasEdge edges (u, v) with
    | true =>
      have hEqLen : edges'.length = edges.length := by dsimp only [edges']; unfold addUniqueEdge; rw [hHas]; rfl
      have hC : condNe = false := by dsimp only [condNe]; rw [hEqLen, natEqRefl]; rfl
      dsimp only [lsMid]; rw [hC]; dsimp only [cond]; rw [hEqLen]; exact h32_10
    | false =>
      have hEqLen : edges'.length = edges.length + 1 := by
        dsimp only [edges']; unfold addUniqueEdge; rw [hHas]; dsimp only [cond]; rw [lengthAppend]; rfl
      have hNeF : natEq (edges.length + 1) edges.length = false := by
        cases hE : natEq (edges.length + 1) edges.length with
        | false => rfl
        | true =>
          have hEq := natEqSound hE
          exact absurd hEq (Nat.succ_ne_self edges.length)
      have hC : condNe = true := by dsimp only [condNe]; rw [hEqLen, hNeF]; rfl
      dsimp only [lsMid]; rw [hC]; dsimp only [cond]; rw [hEqLen]; exact listGetOptSetSelf _ _ _ _ hSet32
  obtain ⟨lsOut, hSet9, hLen9⟩ := listSetSomeOfLt lsMid 9 (.i32 edges'.length) (hMidLen ▸ (@natBltTrueIff 9 34).mp rfl)
  refine ⟨lsOut, memOut, ?_, Eq.trans hLen9 hMidLen, hPagesOut, hPreOut, hPostOut, hEdgesOut, hLe200', ?_, ?_, ?_, ?_⟩
  · unfold wasmCallAddUniqueEdge
    rw [appendAssoc, appendAssoc]
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 8] _ _ (execLocalGet mod (f + 1) 8 _ h8)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 9] _ _ (execLocalGet mod (f + 1) 9 _ h9)) ?_; dsimp only
    rw [execInstrsAppend, huInstr [.i32 edges.length, .i32 ep]]; dsimp only
    rw [execInstrsAppend, hvInstr [.i64 u, .i32 edges.length, .i32 ep]]; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.call fnIdxAddUniqueEdge] _ _ (hCallEdge [] ls)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localSet 10] _ _ (execLocalSet mod (f + 1) 10 (.i32 edges'.length) [] ls ls10 memOut hSet10)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 10] _ _ (execLocalGet mod (f + 1) 10 _ h10_10)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 9] _ _ (execLocalGet mod (f + 1) 9 _ h9_10)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.i32Ne] _ _ (execI32Ne mod (f + 1) edges'.length edges.length [] ls10 memOut hEc32' hEc32)) ?_; dsimp only
    have hIf : execInstrs mod (f + 1) { stack := [.i32 (cond condNe 1 0)], locals := ls10, mem := memOut }
        [.ifElse .empty [.localGet 32, .i64Const 1, .i64Add, .localSet 32] []] =
        .normal { stack := [], locals := lsMid, mem := memOut } := by
      have ht : execInstrs mod (f + 1) { stack := [], locals := ls10, mem := memOut }
          [.localGet 32, .i64Const 1, .i64Add, .localSet 32] =
          .normal { stack := [], locals := ls32, mem := memOut } := by
        refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 32] _ _ (execLocalGet mod (f + 1) 32 _ h32_10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f + 1) _ [.i64Const 1] _ _ (execI64Const mod (f + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (f + 1) _ [.i64Add] _ _ (execI64Add mod (f + 1) edges.length 1 [] ls10 memOut hEc64 (ltU64 1 rfl) (Nat.lt_of_le_of_lt (Nat.add_le_add_right hLe200 1) (ltU64 201 rfl)))) ?_; dsimp only
        exact execLocalSet mod (f + 1) 32 (.i64 (edges.length + 1)) [] ls10 ls32 memOut hSet32
      rw [execIfElseBoolEmpty mod (f + 1) condNe [] ls10 memOut _ []
        { stack := [], locals := ls32, mem := memOut } { stack := [], locals := ls10, mem := memOut }
        ht (execInstrsNil mod (f + 1) _)]
      cases hCN : condNe with
      | false => dsimp only [lsMid]; rw [hCN]; rfl
      | true => dsimp only [lsMid]; rw [hCN]; rfl
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.ifElse .empty [.localGet 32, .i64Const 1, .i64Add, .localSet 32] []] _ _ hIf) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f + 1) _ [.localGet 10] _ _ (execLocalGet mod (f + 1) 10 _ h10_Mid)) ?_; dsimp only
    exact execLocalSet mod (f + 1) 9 (.i32 edges'.length) [] lsMid lsOut memOut hSet9
  · have h8_Mid : listGetOpt lsMid 8 = some (.i32 ep) := by
      cases hCN : condNe with
      | false => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact Eq.trans (listGetOptSetNe _ _ 10 8 _ hSet10 (by decide)) h8
      | true =>
        dsimp only [lsMid]; rw [hCN]; dsimp only [cond]
        exact Eq.trans (listGetOptSetNe _ _ 32 8 _ hSet32 (by decide))
          (Eq.trans (listGetOptSetNe _ _ 10 8 _ hSet10 (by decide)) h8)
    exact Eq.trans (listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)) h8_Mid
  · exact listGetOptSetSelf _ _ _ _ hSet9
  · exact Eq.trans (listGetOptSetNe _ _ 9 32 _ hSet9 (by decide)) h32_Mid
  · intro k hk9 hk10 hk32
    rw [listGetOptSetNe _ _ 9 k _ hSet9 hk9]
    have hMidK : listGetOpt lsMid k = listGetOpt ls10 k := by
      cases hCN : condNe with
      | false => dsimp only [lsMid]; rw [hCN]; rfl
      | true => dsimp only [lsMid]; rw [hCN]; dsimp only [cond]; exact listGetOptSetNe _ _ 32 k _ hSet32 hk32
    rw [hMidK]
    exact listGetOptSetNe _ _ 10 k _ hSet10 hk10

private theorem evalVerdictClausesLoopOk (mod : WModule) (fuel ip op : Nat)
    (req : VerdictRequest)
    (hReady : evalVerdictCallReady mod)
    (hCl50 : req.clauses.length ≤ 50)
    (mem : WMem)
    (hReq : memHasVerdictRequest mem ip req)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : req.clauses.length + 205 ≤ fuel)
    (ls0 : List WVal) (hPages : 1 ≤ mem.pages)
    (hOk0 : evalVerdictParamsOk ls0 ip op)
    (h2 : listGetOpt ls0 2 = some (.i32 req.clauses.length))
    (h8 : listGetOpt ls0 8 = some (.i32 (op + 1080)))
    (h9 : listGetOpt ls0 9 = some (.i32 0))
    (h11 : listGetOpt ls0 11 = some (.i32 (ip + 24 + req.clauses.length * 40)))
    (h12 : listGetOpt ls0 12 = some (.i64 req.actionMode))
    (h13 : listGetOpt ls0 13 = some (.i64 req.clauses.length))
    (h14 : listGetOpt ls0 14 = some (.i64 req.rawProposals.length))
    (h15 : listGetOpt ls0 15 = some (.i64 0))
    (h16 : listGetOpt ls0 16 = some (.i64 0))
    (h17 : listGetOpt ls0 17 = some (.i64 0))
    (h18 : listGetOpt ls0 18 = some (.i64 (initialVerdict req.actionMode)))
    (h28 : listGetOpt ls0 28 = some (.i64 5))
    (h32 : listGetOpt ls0 32 = some (.i64 0)) :
    let res := evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
    ∃ lsOut memOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop 6 2 wasmEvalVerdictClauseStep) =
        .normal { stack := [], locals := lsOut, mem := memOut } ∧
      evalVerdictParamsOk lsOut ip op ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 (op + 280) ∧
      memPreservesRange mem memOut (op + 4280) memPageBytes ∧
      memHasU64Array memOut (op + 280) res.1 ∧
      memHasU64Array memOut (op + 680) res.2.1 ∧
      memHasEdges memOut (op + 1080) res.2.2.2.2.2.2 ∧
      res.2.2.2.2.2.2.length ≤ 200 ∧
      res.2.2.1 < u64Mod ∧ res.2.2.2.1 < u64Mod ∧ res.2.2.2.2.1 < u64Mod ∧ res.2.2.2.2.2.1 < u64Mod ∧
      listGetOpt lsOut 3 = listGetOpt ls0 3 ∧
      listGetOpt lsOut 8 = some (.i32 (op + 1080)) ∧
      listGetOpt lsOut 9 = some (.i32 res.2.2.2.2.2.2.length) ∧
      listGetOpt lsOut 11 = some (.i32 (ip + 24 + req.clauses.length * 40)) ∧
      listGetOpt lsOut 12 = some (.i64 req.actionMode) ∧
      listGetOpt lsOut 13 = some (.i64 req.clauses.length) ∧
      listGetOpt lsOut 14 = some (.i64 req.rawProposals.length) ∧
      listGetOpt lsOut 15 = some (.i64 res.2.2.1) ∧
      listGetOpt lsOut 16 = some (.i64 res.2.2.2.1) ∧
      listGetOpt lsOut 17 = some (.i64 res.2.2.2.2.1) ∧
      listGetOpt lsOut 18 = some (.i64 res.2.2.2.2.2.1) ∧
      listGetOpt lsOut 32 = some (.i64 res.2.2.2.2.2.2.length) := by
  have hOp4280 : op + 4280 ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hOutEnd
  have hOp32 : op < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ _) hOp4280)
  have hIpEnd : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ memPageBytes := hReq.1
  have hIp24End : ip + 24 + req.clauses.length * 40 ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hIpEnd
  have hIp24_32 : ip + 24 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ _) hIp24End)
  have hCc32 : req.clauses.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hCl50 (natBleTrueIff 50 65536 |>.mp rfl))
  have hAmLt : req.actionMode < u64Mod := loadU64LELt hReq.2.2.1
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  have h40_32 : 40 < u32Mod := ltU32OfLePage (natBleTrueIff 40 65536 |>.mp rfl)
  have hEdgesEnd : (op + 1080) + 200 * 16 ≤ memPageBytes := by
    rw [Nat.add_assoc, show (1080 + 200 * 16 : Nat) = 4280 from rfl]; exact hOp4280
  have hClPres : ∀ m', memPreservesRange mem m' 0 (op + 280) → memPreservesRange mem m' (op + 4280) memPageBytes →
      memHasClauses m' (ip + 24) req.clauses := by
    intro m' hPre hPost
    apply memHasClausesOfPreserves hReq.2.2.2.2.2.1
    cases hDisj with
    | inl hL =>
      have hSub : ip + 24 + req.clauses.length * 40 ≤ op + 280 :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hL) (Nat.le_add_right op 280)
      exact memPreservesRangeOfSub (Nat.zero_le _) hSub hPre
    | inr hR =>
      have hLo : op + 4280 ≤ ip + 24 :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hR) (Nat.le_add_right ip 24)
      exact memPreservesRangeOfSub hLo hIp24End hPost
  obtain ⟨lsInit, hSet6, _⟩ := listSetSomeOfLt ls0 6 (.i32 0) (hOk0.1 ▸ (@natBltTrueIff 6 34).mp rfl)
  have hOkInit := evalVerdictParamsSetGe2 (natBleTrueIff 2 6 |>.mp rfl) hSet6 hOk0
  have hPresInit (k : Nat) (hk : k ≠ 6) : listGetOpt lsInit k = listGetOpt ls0 k :=
    listGetOptSetNe _ _ 6 k _ hSet6 hk
  let target := evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    evalVerdictParamsOk ls ip op ∧
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 (op + 280) ∧
    memPreservesRange mem m (op + 4280) memPageBytes ∧
    listGetOpt ls 3 = listGetOpt ls0 3 ∧
    listGetOpt ls 8 = some (.i32 (op + 1080)) ∧
    listGetOpt ls 11 = some (.i32 (ip + 24 + req.clauses.length * 40)) ∧
    listGetOpt ls 12 = some (.i64 req.actionMode) ∧
    listGetOpt ls 13 = some (.i64 req.clauses.length) ∧
    listGetOpt ls 14 = some (.i64 req.rawProposals.length) ∧
    listGetOpt ls 28 = some (.i64 (nodeClauseBase + i)) ∧
    ∃ (cvs cags : List Nat) (thm trm accAg accVd : Nat) (es : List (Nat × Nat)),
      cvs.length = i ∧ cags.length = i ∧ es.length ≤ 4 * i ∧
      thm < u64Mod ∧ trm < u64Mod ∧ accAg < u64Mod ∧ accVd < u64Mod ∧
      memHasU64Array m (op + 280) cvs ∧
      memHasU64Array m (op + 680) cags ∧
      memHasEdges m (op + 1080) es ∧
      listGetOpt ls 9 = some (.i32 es.length) ∧
      listGetOpt ls 15 = some (.i64 thm) ∧
      listGetOpt ls 16 = some (.i64 trm) ∧
      listGetOpt ls 17 = some (.i64 accAg) ∧
      listGetOpt ls 18 = some (.i64 accVd) ∧
      listGetOpt ls 32 = some (.i64 es.length) ∧
      evalClausesAux req.actionMode i (listDrop i req.clauses) cvs cags thm trm accAg accVd es = target
  have hInv0 : Inv 0 lsInit mem :=
    ⟨hOkInit, rfl, memPreservesRangeRefl mem 0 (op + 280), memPreservesRangeRefl mem (op + 4280) memPageBytes,
      hPresInit 3 (by decide),
      Eq.trans (hPresInit 8 (by decide)) h8,
      Eq.trans (hPresInit 11 (by decide)) h11,
      Eq.trans (hPresInit 12 (by decide)) h12,
      Eq.trans (hPresInit 13 (by decide)) h13,
      Eq.trans (hPresInit 14 (by decide)) h14,
      Eq.trans (hPresInit 28 (by decide)) h28,
      [], [], 0, 0, 0, initialVerdict req.actionMode, [],
      rfl, rfl, Nat.le_refl 0, u64ModPos, u64ModPos, u64ModPos, initialVerdictLt req.actionMode,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
      Eq.trans (hPresInit 9 (by decide)) h9,
      Eq.trans (hPresInit 15 (by decide)) h15,
      Eq.trans (hPresInit 16 (by decide)) h16,
      Eq.trans (hPresInit 17 (by decide)) h17,
      Eq.trans (hPresInit 18 (by decide)) h18,
      Eq.trans (hPresInit 32 (by decide)) h32, rfl⟩
  have hFuelEq : req.clauses.length + 1 + 204 ≤ fuel := by
    have hSum : req.clauses.length + 1 + 204 = req.clauses.length + 205 := by rw [Nat.add_assoc]
    rw [hSum]; exact hFuel
  have hLoop := execWasmForLoop mod 6 2 req.clauses.length fuel wasmEvalVerdictClauseStep Inv 204
    hCc32 hFuelEq ls0 lsInit mem hSet6 (Eq.trans (hPresInit 2 (by decide)) h2) hInv0
  have hStep : ∀ f i ls m,
      i < req.clauses.length → 204 ≤ f → Inv i ls m →
      listGetOpt ls 6 = some (.i32 i) → listGetOpt ls 2 = some (.i32 req.clauses.length) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalVerdictClauseStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 6 = some (.i32 i) ∧ listGetOpt ls' 2 = some (.i32 req.clauses.length) ∧
        (∃ lsNext, listSet ls' 6 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi hf hInv h6 h2L
    obtain ⟨hOkL, hPagesL, hPreL, hPostL, h3L, h8L, h11L, h12L, h13L, h14L, h28L,
      cvs, cags, thm, trm, accAg, accVd, es, hCvsLen, hCagsLen, hEsBnd,
      hThm, hTrm, hAccAg, hAccVd, hMemCvs, hMemCags, hMemEs, h9L, h15L, h16L, h17L, h18L, h32L, hEvalEq⟩ := hInv
    obtain ⟨c, hClause⟩ := listGetOptExists req.clauses i hi
    have hDrop : listDrop i req.clauses = c :: listDrop (i + 1) req.clauses := listDropStep req.clauses i c hClause
    have hMemCl := hClPres m hPreL hPostL
    obtain ⟨hLoadT, hLoadE, hLoadTain, hLoadRev, hLoadNq⟩ := hMemCl i c hClause
    have hI50 : i < 50 := Nat.lt_of_lt_of_le hi hCl50
    have hI32 : i < u32Mod := Nat.lt_trans hi hCc32
    have hMul40End : (ip + 24) + i * 40 + 40 ≤ ip + 24 + req.clauses.length * 40 := by
      have h1 : (i + 1) * 40 ≤ req.clauses.length * 40 := Nat.mul_le_mul_right 40 hi
      rw [addMulSplit, Nat.one_mul] at h1
      rw [Nat.add_assoc (ip + 24) (i * 40) 40]
      exact Nat.add_le_add_left h1 (ip + 24)
    have hMul40_32 : i * 40 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 40) (Nat.le_trans (Nat.le_add_left _ (ip + 24)) (Nat.le_trans hMul40End hIp24End)))
    have hPtr32 : (ip + 24) + i * 40 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 40) (Nat.le_trans hMul40End hIp24End))
    have hMul8_32 : i * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_lt hI50)) (natBleTrueIff 400 65536 |>.mp rfl))
    have hCvAddr : op + i * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_lt hI50)) (natBleTrueIff 400 4280 |>.mp rfl)) op) hOp4280)
    have htLt : c.targetMask < u64Mod := loadU64LELt hLoadT
    have heLt : c.effectMask < u64Mod := loadU64LELt hLoadE
    have hTainLt : boolToNat c.isTainted < u64Mod := loadU64LELt hLoadTain
    have hRevLt : c.reversibilityCode < u64Mod := loadU64LELt hLoadRev
    have hNqLt : boolToNat c.negatedQuoted < u64Mod := loadU64LELt hLoadNq
    have h4Bnd : es.length + 4 ≤ 200 := by
      have hMul : 4 * i + 4 ≤ 200 := by
        have h1 : 4 * (i + 1) ≤ 4 * 50 := Nat.mul_le_mul_left 4 hi |> fun h => Nat.le_trans h (Nat.mul_le_mul_left 4 hCl50)
        rw [Nat.mul_add, Nat.mul_one] at h1; exact h1
      exact Nat.le_trans (Nat.add_le_add_right hEsBnd 4) hMul
    have hPred : ∃ f', f = f' + 3 := by
      have h3Le : 3 ≤ f := Nat.le_trans (natBleTrueIff 3 204 |>.mp rfl) hf
      cases f with
      | zero => exact absurd h3Le (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
      | succ f1 =>
        cases f1 with
        | zero => exact absurd h3Le (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
        | succ f2 =>
          cases f2 with
          | zero => exact absurd h3Le (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
          | succ f' => exact ⟨f', rfl⟩
    obtain ⟨f', rfl⟩ := hPred
    have hFuelEdge : ∀ esCur : List (Nat × Nat), esCur.length ≤ 200 → esCur.length + 2 ≤ f' + 3 := fun esCur hEc =>
      Nat.le_trans (Nat.add_le_add_right hEc 2) (Nat.le_trans (natBleTrueIff 202 204 |>.mp rfl) hf)
    -- Scalar calls & clause_verdict/airgap stores
    let t := c.targetMask; let e := c.effectMask; let tain := boolToNat c.isTainted
    let rev := c.reversibilityCode; let nq := boolToNat c.negatedQuoted
    let ag := evalAirgapCut t e tain rev req.actionMode
    let vd := evalClauseVerdict t e tain rev nq req.actionMode
    let hm := clauseHitMask t e nq
    let rm := clauseRefutedMask t e nq
    let thm' := combineMask thm hm
    let trm' := combineMask trm rm
    let accAg' := combineAirgapCode accAg ag
    let accVd' := combineVerdictCode accVd vd
    let em := clauseEdgeMask t e tain rev req.actionMode
    have hAgLt : ag < u64Mod := evalAirgapCutLt t e tain rev req.actionMode
    have hVdLt : vd < u64Mod := evalClauseVerdictLt t e tain rev nq req.actionMode
    have hHmLt : hm < u64Mod := clauseHitMaskLt t e nq
    have hRmLt : rm < u64Mod := clauseRefutedMaskLt t e nq
    have hThmLt' : thm' < u64Mod := combineMaskLt hThm hHmLt
    have hTrmLt' : trm' < u64Mod := combineMaskLt hTrm hRmLt
    have hAccAgLt' : accAg' < u64Mod := combineAirgapCodeLt hAccAg hAgLt
    have hAccVdLt' : accVd' < u64Mod := combineVerdictCodeLt hAccVd hVdLt
    have hEm15 : em ≤ 15 := clauseEdgeMaskLe15 t e tain rev req.actionMode
    have hEmLt : em < u64Mod := Nat.lt_of_le_of_lt hEm15 (ltU64 15 rfl)
    have hActIdLt : nodeClauseBase + i < u64Mod :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hI50 nodeClauseBase) (Nat.le_of_lt (ltU64 55 rfl))
    have hReadyCut := hReady.1
    have hTy0 : listGetOpt mod.types fnDominantTarget.typeIdx = some tyI64_1 := by rw [hReadyCut.1]; rfl
    have hTy1 : listGetOpt mod.types fnCombineVerdict.typeIdx = some tyI64_2 := by rw [hReadyCut.1]; rfl
    have hTy2 : listGetOpt mod.types fnClauseHitMask.typeIdx = some tyI64_3 := by rw [hReadyCut.1]; rfl
    have hTy4 : listGetOpt mod.types fnEvalAirgapCut.typeIdx = some tyI64_5 := by rw [hReadyCut.1]; rfl
    have hTy5 : listGetOpt mod.types fnEvalClauseVerdict.typeIdx = some tyI64_6 := by rw [hReadyCut.1]; rfl
    have hTy9 : listGetOpt mod.types fnAddUniqueEdge.typeIdx = some tyAddUniqueEdge := by rw [hReadyCut.1]; rfl
    -- Step through loads & scalar computations
    obtain ⟨ls7, hSet7, hLen7⟩ := listSetSomeOfLt ls 7 (.i32 (ip + 24 + i * 40)) (hOkL.1 ▸ (@natBltTrueIff 7 34).mp rfl)
    obtain ⟨ls20, hSet20, hLen20⟩ := listSetSomeOfLt ls7 20 (.i64 t) (hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 20 34).mp rfl)
    obtain ⟨ls21, hSet21, hLen21⟩ := listSetSomeOfLt ls20 21 (.i64 e) (hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 21 34).mp rfl)
    obtain ⟨ls22, hSet22, hLen22⟩ := listSetSomeOfLt ls21 22 (.i64 tain) (hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 22 34).mp rfl)
    obtain ⟨ls23, hSet23, hLen23⟩ := listSetSomeOfLt ls22 23 (.i64 rev) (hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 23 34).mp rfl)
    obtain ⟨ls24, hSet24, hLen24⟩ := listSetSomeOfLt ls23 24 (.i64 nq) (hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 24 34).mp rfl)
    obtain ⟨ls25, hSet25, hLen25⟩ := listSetSomeOfLt ls24 25 (.i64 ag) (hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 25 34).mp rfl)
    obtain ⟨ls26, hSet26, hLen26⟩ := listSetSomeOfLt ls25 26 (.i64 vd) (hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 26 34).mp rfl)
    obtain ⟨ls15', hSet15', hLen15'⟩ := listSetSomeOfLt ls26 15 (.i64 thm') (hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 15 34).mp rfl)
    obtain ⟨ls16', hSet16', hLen16'⟩ := listSetSomeOfLt ls15' 16 (.i64 trm') (hLen15' ▸ hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 16 34).mp rfl)
    obtain ⟨ls17', hSet17', hLen17'⟩ := listSetSomeOfLt ls16' 17 (.i64 accAg') (hLen16' ▸ hLen15' ▸ hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 17 34).mp rfl)
    obtain ⟨ls18', hSet18', hLen18'⟩ := listSetSomeOfLt ls17' 18 (.i64 accVd') (hLen17' ▸ hLen16' ▸ hLen15' ▸ hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 18 34).mp rfl)
    obtain ⟨ls27, hSet27, hLen27⟩ := listSetSomeOfLt ls18' 27 (.i64 em) (hLen18' ▸ hLen17' ▸ hLen16' ▸ hLen15' ▸ hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 27 34).mp rfl)
    have hPagesL1 : 1 ≤ m.pages := by rw [hPagesL]; exact hPages
    have hStoCvB : op + i * 8 + 280 + 8 ≤ memPageBytes := by
      have h1 : i * 8 + 288 ≤ 4280 := by
        have hLt : i * 8 + 8 ≤ 400 := by
          have hM : (i + 1) * 8 ≤ 50 * 8 := Nat.mul_le_mul_right 8 hi |> fun h => Nat.le_trans h (Nat.mul_le_mul_right 8 hCl50)
          rw [addMulSplit, Nat.one_mul] at hM; exact hM
        exact Nat.le_trans (Nat.add_le_add_right hLt 280) (natBleTrueIff 680 4280 |>.mp rfl)
      rw [Nat.add_assoc (op + i * 8) 280 8, Nat.add_assoc op (i * 8) 288]
      exact Nat.le_trans (Nat.add_le_add_left h1 op) hOp4280
    have hStoAgB : op + i * 8 + 680 + 8 ≤ memPageBytes := by
      have h1 : i * 8 + 688 ≤ 4280 := by
        have hLt : i * 8 + 8 ≤ 400 := by
          have hM : (i + 1) * 8 ≤ 50 * 8 := Nat.mul_le_mul_right 8 hi |> fun h => Nat.le_trans h (Nat.mul_le_mul_right 8 hCl50)
          rw [addMulSplit, Nat.one_mul] at hM; exact hM
        exact Nat.le_trans (Nat.add_le_add_right hLt 680) (natBleTrueIff 1080 4280 |>.mp rfl)
      rw [Nat.add_assoc (op + i * 8) 680 8, Nat.add_assoc op (i * 8) 688]
      exact Nat.le_trans (Nat.add_le_add_left h1 op) hOp4280
    obtain ⟨m1, hStCv, hPg1, _, hPreCv, hPostCv⟩ := storeU64LEMemory hPagesL1 hStoCvB (val := vd)
    have hP1 : 1 ≤ m1.pages := by rw [hPg1]; exact hPagesL1
    obtain ⟨m2, hStAg, hPg2, _, hPreAg, hPostAg⟩ := storeU64LEMemory hP1 hStoAgB (val := ag)
    have hP2 : 1 ≤ m2.pages := by rw [hPg2]; exact hP1
    -- Split wasmEvalVerdictClauseStep into scalar/store part + 4 edge blocks + act_id++
    have hLs27Len : ls27.length = 34 := hLen27 ▸ hLen18' ▸ hLen17' ▸ hLen16' ▸ hLen15' ▸ hLen26 ▸ hLen25 ▸ hLen24 ▸ hLen23 ▸ hLen22 ▸ hLen21 ▸ hLen20 ▸ hLen7 ▸ hOkL.1
    have hPres27 (k : Nat) (hk7 : k ≠ 7) (hk20 : k ≠ 20) (hk21 : k ≠ 21) (hk22 : k ≠ 22) (hk23 : k ≠ 23) (hk24 : k ≠ 24)
        (hk25 : k ≠ 25) (hk26 : k ≠ 26) (hk15 : k ≠ 15) (hk16 : k ≠ 16) (hk17 : k ≠ 17) (hk18 : k ≠ 18) (hk27 : k ≠ 27) :
        listGetOpt ls27 k = listGetOpt ls k := by
      rw [listGetOptSetNe _ _ 27 k _ hSet27 hk27]
      rw [listGetOptSetNe _ _ 18 k _ hSet18' hk18]
      rw [listGetOptSetNe _ _ 17 k _ hSet17' hk17]
      rw [listGetOptSetNe _ _ 16 k _ hSet16' hk16]
      rw [listGetOptSetNe _ _ 15 k _ hSet15' hk15]
      rw [listGetOptSetNe _ _ 26 k _ hSet26 hk26]
      rw [listGetOptSetNe _ _ 25 k _ hSet25 hk25]
      rw [listGetOptSetNe _ _ 24 k _ hSet24 hk24]
      rw [listGetOptSetNe _ _ 23 k _ hSet23 hk23]
      rw [listGetOptSetNe _ _ 22 k _ hSet22 hk22]
      rw [listGetOptSetNe _ _ 21 k _ hSet21 hk21]
      rw [listGetOptSetNe _ _ 20 k _ hSet20 hk20]
      exact listGetOptSetNe _ _ 7 k _ hSet7 hk7
    have hScalarPrefix :
        execInstrs mod (f' + 3) { stack := [], locals := ls, mem := m } wasmEvalVerdictClauseScalar =
        .normal { stack := [], locals := ls27, mem := m2 } := by
      have h7_7 : listGetOpt ls7 7 = some (.i32 (ip + 24 + i * 40)) := listGetOptSetSelf _ _ _ _ hSet7
      have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
      have hIp32 : ip < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_add_right ip (24 + req.clauses.length * 40)) (by rw [← Nat.add_assoc]; exact hIp24End))
      have h20_24 : listGetOpt ls24 20 = some (.i64 t) := by
        rw [listGetOptSetNe _ _ 24 20 _ hSet24 (by decide)]
        rw [listGetOptSetNe _ _ 23 20 _ hSet23 (by decide)]
        rw [listGetOptSetNe _ _ 22 20 _ hSet22 (by decide)]
        rw [listGetOptSetNe _ _ 21 20 _ hSet21 (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet20
      have h21_24 : listGetOpt ls24 21 = some (.i64 e) := by
        rw [listGetOptSetNe _ _ 24 21 _ hSet24 (by decide)]
        rw [listGetOptSetNe _ _ 23 21 _ hSet23 (by decide)]
        rw [listGetOptSetNe _ _ 22 21 _ hSet22 (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet21
      have h22_24 : listGetOpt ls24 22 = some (.i64 tain) := by
        rw [listGetOptSetNe _ _ 24 22 _ hSet24 (by decide)]
        rw [listGetOptSetNe _ _ 23 22 _ hSet23 (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet22
      have h23_24 : listGetOpt ls24 23 = some (.i64 rev) := by
        rw [listGetOptSetNe _ _ 24 23 _ hSet24 (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet23
      have h24_24 : listGetOpt ls24 24 = some (.i64 nq) := listGetOptSetSelf _ _ _ _ hSet24
      have h12_24 : listGetOpt ls24 12 = some (.i64 req.actionMode) := by
        rw [listGetOptSetNe _ _ 24 12 _ hSet24 (by decide)]
        rw [listGetOptSetNe _ _ 23 12 _ hSet23 (by decide)]
        rw [listGetOptSetNe _ _ 22 12 _ hSet22 (by decide)]
        rw [listGetOptSetNe _ _ 21 12 _ hSet21 (by decide)]
        rw [listGetOptSetNe _ _ 20 12 _ hSet20 (by decide)]
        rw [listGetOptSetNe _ _ 7 12 _ hSet7 (by decide)]
        exact h12L
      have hPres20_24 (k : Nat) (hk20 : k ≠ 20) (hk21 : k ≠ 21) (hk22 : k ≠ 22) (hk23 : k ≠ 23) (hk24 : k ≠ 24) (hk7 : k ≠ 7) :
          listGetOpt ls24 k = listGetOpt ls k := by
        rw [listGetOptSetNe _ _ 24 k _ hSet24 hk24]
        rw [listGetOptSetNe _ _ 23 k _ hSet23 hk23]
        rw [listGetOptSetNe _ _ 22 k _ hSet22 hk22]
        rw [listGetOptSetNe _ _ 21 k _ hSet21 hk21]
        rw [listGetOptSetNe _ _ 20 k _ hSet20 hk20]
        exact listGetOptSetNe _ _ 7 k _ hSet7 hk7
      have hPres25_26 (k : Nat) (hk25 : k ≠ 25) (hk26 : k ≠ 26) :
          listGetOpt ls26 k = listGetOpt ls24 k := by
        rw [listGetOptSetNe _ _ 26 k _ hSet26 hk26]
        exact listGetOptSetNe _ _ 25 k _ hSet25 hk25
      have hCallAg : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 req.actionMode :: .i64 rev :: .i64 tain :: .i64 e :: .i64 t :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxEvalAirgapCut] =
            .normal { stack := .i64 ag :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall5_2loc hReady.2.2.2.2.1 hTy4 rfl rfl rfl (f' + 2) t e tain rev req.actionMode rest0 locals0 mem0 ag
          (fun m0 => ⟨_, execEvalAirgapCutBody mod (f' + 1) hReady.2.1 hReady.2.2.1 hTy0 t e tain rev req.actionMode htLt heLt hTainLt hRevLt hAmLt m0⟩)
      have hCallVd : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 req.actionMode :: .i64 nq :: .i64 rev :: .i64 tain :: .i64 e :: .i64 t :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxEvalClauseVerdict] =
            .normal { stack := .i64 vd :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall6_2loc hReady.2.2.2.2.2.2.2.1 hTy5 rfl rfl rfl (f' + 2) t e tain rev nq req.actionMode rest0 locals0 mem0 vd
          (fun m0 => execEvalClauseVerdictBody mod f' hReady.2.1 hReady.2.2.1 hReady.2.2.2.2.1 hReady.2.2.2.2.2.1
            hTy0 hTy2 hTy4 t e tain rev nq req.actionMode htLt heLt hTainLt hRevLt hNqLt hAmLt m0)
      have hCallHit : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 nq :: .i64 e :: .i64 t :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxClauseHitMask] =
            .normal { stack := .i64 hm :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall3 hReady.2.2.2.2.2.1 hTy2 rfl rfl rfl (f' + 2) t e nq rest0 locals0 mem0 hm
          (execClauseHitMaskBody mod (f' + 2) t e nq htLt heLt hNqLt)
      have hCallRef : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 nq :: .i64 e :: .i64 t :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxClauseRefutedMask] =
            .normal { stack := .i64 rm :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall3 hReady.2.2.2.2.2.2.1 hTy2 rfl rfl rfl (f' + 2) t e nq rest0 locals0 mem0 rm
          (execClauseRefutedMaskBody mod (f' + 2) t e nq htLt heLt hNqLt)
      have hCallCombMask : ∀ a b, a < u64Mod → b < u64Mod → ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 b :: .i64 a :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxCombineMask] =
            .normal { stack := .i64 (combineMask a b) :: rest0, locals := locals0, mem := mem0 } := fun a b ha hb rest0 locals0 mem0 =>
        modOkCall2 hReady.2.2.2.2.2.2.2.2.2.2.1 hTy1 rfl rfl rfl (f' + 2) a b rest0 locals0 mem0 (combineMask a b)
          (execCombineMaskBody mod (f' + 2) a b ha hb)
      have hCallCombAg : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 ag :: .i64 accAg :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxCombineAirgap] =
            .normal { stack := .i64 accAg' :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall2 hReady.2.2.2.2.2.2.2.2.2.1 hTy1 rfl rfl rfl (f' + 2) accAg ag rest0 locals0 mem0 accAg'
          (execCombineSeverityBody mod (f' + 2) accAg ag hAccAg hAgLt)
      have hCallCombVd : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 vd :: .i64 accVd :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxCombineVerdict] =
            .normal { stack := .i64 accVd' :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall2 hReady.2.2.2.2.2.2.2.2.1 hTy1 rfl rfl rfl (f' + 2) accVd vd rest0 locals0 mem0 accVd'
          (execCombineSeverityBody mod (f' + 2) accVd vd hAccVd hVdLt)
      have hCallEm : ∀ rest0 locals0 mem0,
          execInstrs mod (f' + 3) { stack := .i64 req.actionMode :: .i64 rev :: .i64 tain :: .i64 e :: .i64 t :: rest0, locals := locals0, mem := mem0 }
            [.call fnIdxClauseEdgeMask] =
            .normal { stack := .i64 em :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
        modOkCall5_1loc hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTy4 rfl rfl rfl (f' + 2) t e tain rev req.actionMode rest0 locals0 mem0 em
          (fun m0 => ⟨_, execClauseEdgeMaskBody mod f' hReady.2.1 hReady.2.2.1 hReady.2.2.2.2.1 hTy0 hTy4
            t e tain rev req.actionMode htLt heLt hTainLt hRevLt hAmLt m0⟩)
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 0] _ _ (execLocalGet mod (f' + 3) 0 _ hOkL.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Const 24] _ _ (execI32Const mod (f' + 3) 24 _ h24_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Add] _ _ (execI32Add mod (f' + 3) ip 24 [] ls m hIp32 h24_32 hIp24_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 6] _ _ (execLocalGet mod (f' + 3) 6 _ h6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Const 40] _ _ (execI32Const mod (f' + 3) 40 _ h40_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Mul] _ _ (execI32Mul mod (f' + 3) i 40 [.i32 (ip + 24)] ls m hI32 h40_32 hMul40_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Add] _ _ (execI32Add mod (f' + 3) (ip + 24) (i * 40) [] ls m hIp24_32 hMul40_32 hPtr32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localTee 7] _ _ (execLocalTee mod (f' + 3) 7 (.i32 (ip + 24 + i * 40)) [] ls ls7 m hSet7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Load 0] _ _ (execI64Load mod (f' + 3) 0 (ip + 24 + i * 40) t [] ls7 m hPtr32 hLoadT)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 20] _ _ (execLocalSet mod (f' + 3) 20 (.i64 t) [] ls7 ls20 m hSet20)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 7] _ _ (execLocalGet mod (f' + 3) 7 _ (Eq.trans (listGetOptSetNe _ _ 20 7 _ hSet20 (by decide)) h7_7))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Load 8] _ _ (execI64Load mod (f' + 3) 8 (ip + 24 + i * 40) e [] ls20 m hPtr32 hLoadE)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 21] _ _ (execLocalSet mod (f' + 3) 21 (.i64 e) [] ls20 ls21 m hSet21)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 7] _ _ (execLocalGet mod (f' + 3) 7 _ (Eq.trans (listGetOptSetNe _ _ 21 7 _ hSet21 (by decide)) (Eq.trans (listGetOptSetNe _ _ 20 7 _ hSet20 (by decide)) h7_7)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Load 16] _ _ (execI64Load mod (f' + 3) 16 (ip + 24 + i * 40) tain [] ls21 m hPtr32 hLoadTain)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 22] _ _ (execLocalSet mod (f' + 3) 22 (.i64 tain) [] ls21 ls22 m hSet22)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 7] _ _ (execLocalGet mod (f' + 3) 7 _ (Eq.trans (listGetOptSetNe _ _ 22 7 _ hSet22 (by decide)) (Eq.trans (listGetOptSetNe _ _ 21 7 _ hSet21 (by decide)) (Eq.trans (listGetOptSetNe _ _ 20 7 _ hSet20 (by decide)) h7_7))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Load 24] _ _ (execI64Load mod (f' + 3) 24 (ip + 24 + i * 40) rev [] ls22 m hPtr32 hLoadRev)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 23] _ _ (execLocalSet mod (f' + 3) 23 (.i64 rev) [] ls22 ls23 m hSet23)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 7] _ _ (execLocalGet mod (f' + 3) 7 _ (Eq.trans (listGetOptSetNe _ _ 23 7 _ hSet23 (by decide)) (Eq.trans (listGetOptSetNe _ _ 22 7 _ hSet22 (by decide)) (Eq.trans (listGetOptSetNe _ _ 21 7 _ hSet21 (by decide)) (Eq.trans (listGetOptSetNe _ _ 20 7 _ hSet20 (by decide)) h7_7)))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Load 32] _ _ (execI64Load mod (f' + 3) 32 (ip + 24 + i * 40) nq [] ls23 m hPtr32 hLoadNq)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 24] _ _ (execLocalSet mod (f' + 3) 24 (.i64 nq) [] ls23 ls24 m hSet24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 20] _ _ (execLocalGet mod (f' + 3) 20 _ h20_24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 21] _ _ (execLocalGet mod (f' + 3) 21 _ h21_24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 22] _ _ (execLocalGet mod (f' + 3) 22 _ h22_24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 23] _ _ (execLocalGet mod (f' + 3) 23 _ h23_24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 12] _ _ (execLocalGet mod (f' + 3) 12 _ h12_24)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxEvalAirgapCut] _ _ (hCallAg [] ls24 m)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 25] _ _ (execLocalSet mod (f' + 3) 25 (.i64 ag) [] ls24 ls25 m hSet25)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 20] _ _ (execLocalGet mod (f' + 3) 20 _ (Eq.trans (listGetOptSetNe _ _ 25 20 _ hSet25 (by decide)) h20_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 21] _ _ (execLocalGet mod (f' + 3) 21 _ (Eq.trans (listGetOptSetNe _ _ 25 21 _ hSet25 (by decide)) h21_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 22] _ _ (execLocalGet mod (f' + 3) 22 _ (Eq.trans (listGetOptSetNe _ _ 25 22 _ hSet25 (by decide)) h22_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 23] _ _ (execLocalGet mod (f' + 3) 23 _ (Eq.trans (listGetOptSetNe _ _ 25 23 _ hSet25 (by decide)) h23_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 24] _ _ (execLocalGet mod (f' + 3) 24 _ (Eq.trans (listGetOptSetNe _ _ 25 24 _ hSet25 (by decide)) h24_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 12] _ _ (execLocalGet mod (f' + 3) 12 _ (Eq.trans (listGetOptSetNe _ _ 25 12 _ hSet25 (by decide)) h12_24))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxEvalClauseVerdict] _ _ (hCallVd [] ls25 m)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 26] _ _ (execLocalSet mod (f' + 3) 26 (.i64 vd) [] ls25 ls26 m hSet26)) ?_; dsimp only
      have h1_26 : listGetOpt ls26 1 = some (.i32 op) :=
        Eq.trans (hPres25_26 1 (by decide) (by decide)) (Eq.trans (hPres20_24 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hOkL.2.2)
      have h6_26 : listGetOpt ls26 6 = some (.i32 i) :=
        Eq.trans (hPres25_26 6 (by decide) (by decide)) (Eq.trans (hPres20_24 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h6)
      have h26_26 : listGetOpt ls26 26 = some (.i64 vd) := listGetOptSetSelf _ _ _ _ hSet26
      have h25_26 : listGetOpt ls26 25 = some (.i64 ag) :=
        Eq.trans (listGetOptSetNe _ _ 26 25 _ hSet26 (by decide)) (listGetOptSetSelf _ _ _ _ hSet25)
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 1] _ _ (execLocalGet mod (f' + 3) 1 _ h1_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 6] _ _ (execLocalGet mod (f' + 3) 6 _ h6_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Const 8] _ _ (execI32Const mod (f' + 3) 8 _ h8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Mul] _ _ (execI32Mul mod (f' + 3) i 8 [.i32 op] ls26 m hI32 h8_32 hMul8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Add] _ _ (execI32Add mod (f' + 3) op (i * 8) [] ls26 m hOp32 hMul8_32 hCvAddr)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 26] _ _ (execLocalGet mod (f' + 3) 26 _ h26_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Store 280] _ _ (execI64Store mod (f' + 3) 280 (op + i * 8) vd [] ls26 m m1 hCvAddr hVdLt hStCv)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 1] _ _ (execLocalGet mod (f' + 3) 1 _ h1_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 6] _ _ (execLocalGet mod (f' + 3) 6 _ h6_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Const 8] _ _ (execI32Const mod (f' + 3) 8 _ h8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Mul] _ _ (execI32Mul mod (f' + 3) i 8 [.i32 op] ls26 m1 hI32 h8_32 hMul8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i32Add] _ _ (execI32Add mod (f' + 3) op (i * 8) [] ls26 m1 hOp32 hMul8_32 hCvAddr)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 25] _ _ (execLocalGet mod (f' + 3) 25 _ h25_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Store 680] _ _ (execI64Store mod (f' + 3) 680 (op + i * 8) ag [] ls26 m1 m2 hCvAddr hAgLt hStAg)) ?_; dsimp only
      have h15_26 : listGetOpt ls26 15 = some (.i64 thm) :=
        Eq.trans (hPres25_26 15 (by decide) (by decide)) (Eq.trans (hPres20_24 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h15L)
      have h20_26 : listGetOpt ls26 20 = some (.i64 t) :=
        Eq.trans (hPres25_26 20 (by decide) (by decide)) h20_24
      have h21_26 : listGetOpt ls26 21 = some (.i64 e) :=
        Eq.trans (hPres25_26 21 (by decide) (by decide)) h21_24
      have h22_26 : listGetOpt ls26 22 = some (.i64 tain) :=
        Eq.trans (hPres25_26 22 (by decide) (by decide)) h22_24
      have h23_26 : listGetOpt ls26 23 = some (.i64 rev) :=
        Eq.trans (hPres25_26 23 (by decide) (by decide)) h23_24
      have h24_26 : listGetOpt ls26 24 = some (.i64 nq) :=
        Eq.trans (hPres25_26 24 (by decide) (by decide)) h24_24
      have h12_26 : listGetOpt ls26 12 = some (.i64 req.actionMode) :=
        Eq.trans (hPres25_26 12 (by decide) (by decide)) h12_24
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 15] _ _ (execLocalGet mod (f' + 3) 15 _ h15_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 20] _ _ (execLocalGet mod (f' + 3) 20 _ h20_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 21] _ _ (execLocalGet mod (f' + 3) 21 _ h21_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 24] _ _ (execLocalGet mod (f' + 3) 24 _ h24_26)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxClauseHitMask] _ _ (hCallHit [.i64 thm] ls26 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxCombineMask] _ _ (hCallCombMask thm hm hThm hHmLt [] ls26 m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 15] _ _ (execLocalSet mod (f' + 3) 15 (.i64 thm') [] ls26 ls15' m2 hSet15')) ?_; dsimp only
      have h16_15 : listGetOpt ls15' 16 = some (.i64 trm) :=
        Eq.trans (listGetOptSetNe _ _ 15 16 _ hSet15' (by decide))
          (Eq.trans (hPres25_26 16 (by decide) (by decide)) (Eq.trans (hPres20_24 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h16L))
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 16] _ _ (execLocalGet mod (f' + 3) 16 _ h16_15)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 20] _ _ (execLocalGet mod (f' + 3) 20 _ (Eq.trans (listGetOptSetNe _ _ 15 20 _ hSet15' (by decide)) h20_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 21] _ _ (execLocalGet mod (f' + 3) 21 _ (Eq.trans (listGetOptSetNe _ _ 15 21 _ hSet15' (by decide)) h21_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 24] _ _ (execLocalGet mod (f' + 3) 24 _ (Eq.trans (listGetOptSetNe _ _ 15 24 _ hSet15' (by decide)) h24_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxClauseRefutedMask] _ _ (hCallRef [.i64 trm] ls15' m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxCombineMask] _ _ (hCallCombMask trm rm hTrm hRmLt [] ls15' m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 16] _ _ (execLocalSet mod (f' + 3) 16 (.i64 trm') [] ls15' ls16' m2 hSet16')) ?_; dsimp only
      have h17_16 : listGetOpt ls16' 17 = some (.i64 accAg) :=
        Eq.trans (listGetOptSetNe _ _ 16 17 _ hSet16' (by decide))
          (Eq.trans (listGetOptSetNe _ _ 15 17 _ hSet15' (by decide))
            (Eq.trans (hPres25_26 17 (by decide) (by decide))
              (Eq.trans (hPres20_24 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h17L)))
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 17] _ _ (execLocalGet mod (f' + 3) 17 _ h17_16)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 25] _ _ (execLocalGet mod (f' + 3) 25 _ (Eq.trans (listGetOptSetNe _ _ 16 25 _ hSet16' (by decide)) (Eq.trans (listGetOptSetNe _ _ 15 25 _ hSet15' (by decide)) h25_26)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxCombineAirgap] _ _ (hCallCombAg [] ls16' m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 17] _ _ (execLocalSet mod (f' + 3) 17 (.i64 accAg') [] ls16' ls17' m2 hSet17')) ?_; dsimp only
      have h18_17 : listGetOpt ls17' 18 = some (.i64 accVd) :=
        Eq.trans (listGetOptSetNe _ _ 17 18 _ hSet17' (by decide))
          (Eq.trans (listGetOptSetNe _ _ 16 18 _ hSet16' (by decide))
            (Eq.trans (listGetOptSetNe _ _ 15 18 _ hSet15' (by decide))
              (Eq.trans (hPres25_26 18 (by decide) (by decide))
                (Eq.trans (hPres20_24 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h18L))))
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 18] _ _ (execLocalGet mod (f' + 3) 18 _ h18_17)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 26] _ _ (execLocalGet mod (f' + 3) 26 _ (Eq.trans (listGetOptSetNe _ _ 17 26 _ hSet17' (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 26 _ hSet16' (by decide)) (Eq.trans (listGetOptSetNe _ _ 15 26 _ hSet15' (by decide)) h26_26))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxCombineVerdict] _ _ (hCallCombVd [] ls17' m2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localSet 18] _ _ (execLocalSet mod (f' + 3) 18 (.i64 accVd') [] ls17' ls18' m2 hSet18')) ?_; dsimp only
      have hPres18' (k : Nat) (hk18 : k ≠ 18) (hk17 : k ≠ 17) (hk16 : k ≠ 16) (hk15 : k ≠ 15) :
          listGetOpt ls18' k = listGetOpt ls26 k := by
        rw [listGetOptSetNe _ _ 18 k _ hSet18' hk18]
        rw [listGetOptSetNe _ _ 17 k _ hSet17' hk17]
        rw [listGetOptSetNe _ _ 16 k _ hSet16' hk16]
        exact listGetOptSetNe _ _ 15 k _ hSet15' hk15
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 20] _ _ (execLocalGet mod (f' + 3) 20 _ (Eq.trans (hPres18' 20 (by decide) (by decide) (by decide) (by decide)) h20_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 21] _ _ (execLocalGet mod (f' + 3) 21 _ (Eq.trans (hPres18' 21 (by decide) (by decide) (by decide) (by decide)) h21_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 22] _ _ (execLocalGet mod (f' + 3) 22 _ (Eq.trans (hPres18' 22 (by decide) (by decide) (by decide) (by decide)) h22_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 23] _ _ (execLocalGet mod (f' + 3) 23 _ (Eq.trans (hPres18' 23 (by decide) (by decide) (by decide) (by decide)) h23_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 12] _ _ (execLocalGet mod (f' + 3) 12 _ (Eq.trans (hPres18' 12 (by decide) (by decide) (by decide) (by decide)) h12_26))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.call fnIdxClauseEdgeMask] _ _ (hCallEm [] ls18' m2)) ?_; dsimp only
      exact execLocalSet mod (f' + 3) 27 (.i64 em) [] ls18' ls27 m2 hSet27
    -- Memory invariants after m1, m2 stores
    have hStoreBnd : ∀ (off limit : Nat), off + 400 ≤ limit → op + i * 8 + (off + 8) ≤ op + limit := by
      intro off limit hOff
      have hLt : i * 8 + 8 ≤ 400 := by
        have hM : (i + 1) * 8 ≤ 50 * 8 := Nat.mul_le_mul_right 8 hi |> fun h => Nat.le_trans h (Nat.mul_le_mul_right 8 hCl50)
        rw [addMulSplit, Nat.one_mul] at hM; exact hM
      have h1 : i * 8 + (off + 8) ≤ off + 400 := by
        rw [Nat.add_comm (i * 8) (off + 8), Nat.add_assoc off 8 (i * 8), Nat.add_comm 8 (i * 8)]
        exact Nat.add_le_add_left hLt off
      rw [Nat.add_assoc op (i * 8) (off + 8)]
      exact Nat.add_le_add_left (Nat.le_trans h1 hOff) op
    have h1080 : op + i * 8 + 680 + 8 ≤ op + 1080 := by
      rw [Nat.add_assoc (op + i * 8) 680 8]
      exact hStoreBnd 680 1080 (Nat.le_refl 1080)
    have hCv1080 : op + i * 8 + 280 + 8 ≤ op + 1080 := by
      rw [Nat.add_assoc (op + i * 8) 280 8]
      exact hStoreBnd 280 1080 (natBleTrueIff 680 1080 |>.mp rfl)
    have hCvEnd : op + i * 8 + 280 + 8 ≤ op + 680 := by
      rw [Nat.add_assoc (op + i * 8) 280 8]
      exact hStoreBnd 280 680 (Nat.le_refl 680)
    have hPreM2_280 : memPreservesRange m m2 0 (op + 280) := by
      have h1 : memPreservesRange m m1 0 (op + 280) :=
        memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) (op + 280)) (by rw [Nat.add_zero, Nat.add_right_comm]; exact Nat.le_add_right _ _)) hPreCv
      have h2 : memPreservesRange m1 m2 0 (op + 280) :=
        memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_trans (natBleTrueIff 280 680 |>.mp rfl |> fun h => Nat.add_le_add_left h op) (by rw [Nat.add_right_comm]; exact Nat.le_add_right _ _)) hPreAg
      exact memPreservesRangeTrans h1 h2
    have hPreM2_4280 : memPreservesRange m m2 (op + 4280) memPageBytes := by
      have h1080_4280 : op + 1080 ≤ op + 4280 := Nat.add_le_add_left (natBleTrueIff 1080 4280 |>.mp rfl) op
      exact memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_trans hCv1080 h1080_4280) (Nat.le_refl _) hPostCv)
        (memPreservesRangeOfSub (Nat.le_trans h1080 h1080_4280) (Nat.le_refl _) hPostAg)
    have hMemEdgesM2 : memHasEdges m2 (op + 1080) es := by
      have hEsHi : (op + 1080) + es.length * 16 ≤ memPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 16 (Nat.le_trans (Nat.le_add_right _ 4) h4Bnd)) _) hEdgesEnd
      have hP1 : memPreservesRange m m1 (op + 1080) ((op + 1080) + es.length * 16) :=
        memPreservesRangeOfSub hCv1080 hEsHi hPostCv
      have hP2 : memPreservesRange m1 m2 (op + 1080) ((op + 1080) + es.length * 16) :=
        memPreservesRangeOfSub h1080 hEsHi hPostAg
      exact memHasEdgesOfPreserves hMemEs (memPreservesRangeTrans hP1 hP2)
    have hMemCvsM2 : memHasU64Array m2 (op + 280) (cvs ++ [vd]) := by
      have hStCv' : storeU64LE m ((op + 280) + cvs.length * 8) vd = some m1 := by
        rw [hCvsLen, Nat.add_right_comm op 280 (i * 8)]; exact hStCv
      have hMem1 := memHasU64ArrayAppend hMemCvs hStCv' hVdLt
      have hEnd : (op + 280) + (cvs ++ [vd]).length * 8 ≤ op + i * 8 + 680 := by
        rw [lengthAppend, hCvsLen]
        have hLt : (i + 1) * 8 ≤ 400 :=
          Nat.le_trans (Nat.mul_le_mul_right 8 hi) (Nat.mul_le_mul_right 8 hCl50)
        have h1 : op + 280 + (i + 1) * 8 ≤ op + 680 := by
          rw [Nat.add_assoc op 280 _]; exact Nat.add_le_add_left (Nat.add_le_add_left hLt 280) op
        exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_add_right op (i * 8)) 680)
      exact memHasU64ArrayOfPreserves hMem1 (memPreservesRangeOfSub (Nat.zero_le _) hEnd hPreAg)
    have hMemCagsM2 : memHasU64Array m2 (op + 680) (cags ++ [ag]) := by
      have hEnd1 : (op + 680) + cags.length * 8 ≤ memPageBytes := by
        rw [hCagsLen]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_of_lt hI50)) _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1080 4280 |>.mp rfl) _) hOp4280)
      have hMem1 := memHasU64ArrayOfPreserves hMemCags (memPreservesRangeOfSub hCvEnd hEnd1 hPostCv)
      have hStAg' : storeU64LE m1 ((op + 680) + cags.length * 8) ag = some m2 := by
        rw [hCagsLen, Nat.add_right_comm op 680 (i * 8)]; exact hStAg
      exact memHasU64ArrayAppend hMem1 hStAg' hAgLt
    -- Step through the 4 edge branches
    let actId := nodeClauseBase + i
    let e1 := cond (bitAt em 0) (addUniqueEdge es nodeUntrustedSource actId) (addUniqueEdge es nodeTrustedSource actId)
    let e2 := cond (bitAt em 1) (addUniqueEdge e1 actId nodeBoundaryAnchor) e1
    let e3 := cond (bitAt em 2) (addUniqueEdge e2 actId nodeTaintedSink) e2
    let e4 := cond (bitAt em 3) (addUniqueEdge (addUniqueEdge e3 nodeBreachSource actId) actId nodeBoundaryAnchor) e3
    have hStepLens := deriveClauseEdgesStepLengths (es := es) (idx := i) c req.actionMode h4Bnd
    have hDeriveLen4 : e4.length ≤ 4 * (i + 1) := by
      have h1 : e4.length ≤ es.length + 4 := deriveClauseEdgesLengthLe es i c req.actionMode
      have h2 : es.length + 4 ≤ 4 * i + 4 := Nat.add_le_add_right hEsBnd 4
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_trans h1 h2
    have h27_27 : listGetOpt ls27 27 = some (.i64 em) := listGetOptSetSelf _ _ _ _ hSet27
    have h28_27 : listGetOpt ls27 28 = some (.i64 actId) := Eq.trans (hPres27 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h28L
    have h8_27 : listGetOpt ls27 8 = some (.i32 (op + 1080)) := Eq.trans (hPres27 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h8L
    have h9_27 : listGetOpt ls27 9 = some (.i32 es.length) := Eq.trans (hPres27 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h9L
    have h32_27 : listGetOpt ls27 32 = some (.i64 es.length) := Eq.trans (hPres27 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h32L
    -- Helper for common preservation from edge calls
    have hPreserveRest (lsA lsB : List WVal) (mA mB : WMem)
        (hPre : memPreservesRange mA mB 0 (op + 1080))
        (hPost : memPreservesRange mA mB (op + 4280) memPageBytes)
        (hPresLs : ∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsB k = listGetOpt lsA k) :
        True := trivial
    -- Edge branch 0
    have hB0 : ∃ lsE1 mE1,
        execInstrs mod (f' + 3) { stack := [], locals := ls27, mem := m2 }
          (wasmTestBit64 27 0 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.i64Const 0] [.localGet 28]) (wasmCallAddUniqueEdge [.i64Const 4] [.localGet 28])]) =
          .normal { stack := [], locals := lsE1, mem := mE1 } ∧
        lsE1.length = 34 ∧ mE1.pages = m2.pages ∧
        memPreservesRange m2 mE1 0 (op + 1080) ∧ memPreservesRange m2 mE1 (op + 4280) memPageBytes ∧
        memHasEdges mE1 (op + 1080) e1 ∧ e1.length < 200 ∧
        listGetOpt lsE1 8 = some (.i32 (op + 1080)) ∧ listGetOpt lsE1 9 = some (.i32 e1.length) ∧
        listGetOpt lsE1 32 = some (.i64 e1.length) ∧
        (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsE1 k = listGetOpt ls27 k) := by
      have hEsLe : es.length ≤ 200 := Nat.le_of_lt hStepLens.1
      cases hBit0 : bitAt em 0 with
      | true =>
        obtain ⟨lsE1, mE1, hEx, hLen, hPg, hPr, hPo, hEd, _, h8E, h9E, h32E, hKs⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) 0 actId es [.i64Const 0] [.localGet 28]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hEsLe (Or.inl hStepLens.1) hEdgesEnd
            u64ModPos hActIdLt (hFuelEdge es hEsLe) ls27 m2 hP2 hMemEdgesM2 hLs27Len h8_27 h9_27 h32_27
            (fun rest => execI64Const mod (f' + 3) 0 _ u64ModPos)
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28_27)
        refine ⟨lsE1, mE1, ?_, hLen, hPg, hPr, hPo, ?_, hStepLens.2.1, h8E, ?_, ?_, hKs⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 0 _ em h27_27 hEmLt (lt64 0 rfl)]; dsimp only
          rw [hBit0]; dsimp only [cond]
          rw [execIfElseTrue _ _ 1 _ _ _ _ _ _ (by decide), hEx]; rfl
        · dsimp only [e1, nodeUntrustedSource]; rw [hBit0]; dsimp only [cond]; exact hEd
        · dsimp only [e1]; rw [hBit0]; dsimp only [cond]; exact h9E
        · dsimp only [e1]; rw [hBit0]; dsimp only [cond]; exact h32E
      | false =>
        obtain ⟨lsE1, mE1, hEx, hLen, hPg, hPr, hPo, hEd, _, h8E, h9E, h32E, hKs⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) 4 actId es [.i64Const 4] [.localGet 28]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hEsLe (Or.inl hStepLens.1) hEdgesEnd
            (ltU64 4 rfl) hActIdLt (hFuelEdge es hEsLe) ls27 m2 hP2 hMemEdgesM2 hLs27Len h8_27 h9_27 h32_27
            (fun rest => execI64Const mod (f' + 3) 4 _ (ltU64 4 rfl))
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28_27)
        refine ⟨lsE1, mE1, ?_, hLen, hPg, hPr, hPo, ?_, hStepLens.2.1, h8E, ?_, ?_, hKs⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 0 _ em h27_27 hEmLt (lt64 0 rfl)]; dsimp only
          rw [hBit0]; dsimp only [cond]
          rw [execIfElseFalse _ _ 0 _ _ _ _ _ _ rfl, hEx]; rfl
        · dsimp only [e1, nodeTrustedSource]; rw [hBit0]; dsimp only [cond]; exact hEd
        · dsimp only [e1, nodeTrustedSource]; rw [hBit0]; dsimp only [cond]; exact h9E
        · dsimp only [e1, nodeTrustedSource]; rw [hBit0]; dsimp only [cond]; exact h32E
    obtain ⟨lsE1, mE1, hB0Ex, hLenE1, hPgE1, hPrE1, hPoE1, hEdE1, hE1Lt, h8E1, h9E1, h32E1, hKsE1⟩ := hB0
    have hPE1 : 1 ≤ mE1.pages := by rw [hPgE1]; exact hP2
    have h27_E1 : listGetOpt lsE1 27 = some (.i64 em) := Eq.trans (hKsE1 27 (by decide) (by decide) (by decide)) h27_27
    have h28_E1 : listGetOpt lsE1 28 = some (.i64 actId) := Eq.trans (hKsE1 28 (by decide) (by decide) (by decide)) h28_27
    -- Edge branch 1
    have hB1 : ∃ lsE2 mE2,
        execInstrs mod (f' + 3) { stack := [], locals := lsE1, mem := mE1 }
          (wasmTestBit64 27 1 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2]) []]) =
          .normal { stack := [], locals := lsE2, mem := mE2 } ∧
        lsE2.length = 34 ∧ mE2.pages = mE1.pages ∧
        memPreservesRange mE1 mE2 0 (op + 1080) ∧ memPreservesRange mE1 mE2 (op + 4280) memPageBytes ∧
        memHasEdges mE2 (op + 1080) e2 ∧ e2.length < 200 ∧
        listGetOpt lsE2 8 = some (.i32 (op + 1080)) ∧ listGetOpt lsE2 9 = some (.i32 e2.length) ∧
        listGetOpt lsE2 32 = some (.i64 e2.length) ∧
        (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsE2 k = listGetOpt lsE1 k) := by
      have hE1Le : e1.length ≤ 200 := Nat.le_of_lt hE1Lt
      cases hBit1 : bitAt em 1 with
      | false =>
        refine ⟨lsE1, mE1, ?_, hLenE1, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _,
          ?_, hStepLens.2.2.1, h8E1, ?_, ?_, fun _ _ _ _ => rfl⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 1 _ em h27_E1 hEmLt (lt64 1 rfl)]; dsimp only
          rw [hBit1]; dsimp only [cond]
          rw [execIfElseFalse _ _ 0 _ _ _ _ _ _ rfl, execInstrsNil]; rfl
        · dsimp only [e2]; rw [hBit1]; dsimp only [cond]; exact hEdE1
        · dsimp only [e2]; rw [hBit1]; dsimp only [cond]; exact h9E1
        · dsimp only [e2]; rw [hBit1]; dsimp only [cond]; exact h32E1
      | true =>
        obtain ⟨lsE2, mE2, hEx, hLen, hPg, hPr, hPo, hEd, _, h8E, h9E, h32E, hKs⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) actId 2 e1 [.localGet 28] [.i64Const 2]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hE1Le (Or.inl hE1Lt) hEdgesEnd
            hActIdLt (ltU64 2 rfl) (hFuelEdge e1 hE1Le) lsE1 mE1 hPE1 hEdE1 hLenE1 h8E1 h9E1 h32E1
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28_E1)
            (fun rest => execI64Const mod (f' + 3) 2 _ (ltU64 2 rfl))
        refine ⟨lsE2, mE2, ?_, hLen, hPg, hPr, hPo, ?_, hStepLens.2.2.1, h8E, ?_, ?_, hKs⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 1 _ em h27_E1 hEmLt (lt64 1 rfl)]; dsimp only
          rw [hBit1]; dsimp only [cond]
          rw [execIfElseTrue _ _ 1 _ _ _ _ _ _ (by decide), hEx]; rfl
        · dsimp only [e2, nodeBoundaryAnchor]; rw [hBit1]; dsimp only [cond]; exact hEd
        · dsimp only [e2, nodeBoundaryAnchor]; rw [hBit1]; dsimp only [cond]; exact h9E
        · dsimp only [e2, nodeBoundaryAnchor]; rw [hBit1]; dsimp only [cond]; exact h32E
    obtain ⟨lsE2, mE2, hB1Ex, hLenE2, hPgE2, hPrE2, hPoE2, hEdE2, hE2Lt, h8E2, h9E2, h32E2, hKsE2⟩ := hB1
    have hPE2 : 1 ≤ mE2.pages := by rw [hPgE2]; exact hPE1
    have h27_E2 : listGetOpt lsE2 27 = some (.i64 em) := Eq.trans (hKsE2 27 (by decide) (by decide) (by decide)) h27_E1
    have h28_E2 : listGetOpt lsE2 28 = some (.i64 actId) := Eq.trans (hKsE2 28 (by decide) (by decide) (by decide)) h28_E1
    -- Edge branch 2
    have hB2 : ∃ lsE3 mE3,
        execInstrs mod (f' + 3) { stack := [], locals := lsE2, mem := mE2 }
          (wasmTestBit64 27 2 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.localGet 28] [.i64Const 3]) []]) =
          .normal { stack := [], locals := lsE3, mem := mE3 } ∧
        lsE3.length = 34 ∧ mE3.pages = mE2.pages ∧
        memPreservesRange mE2 mE3 0 (op + 1080) ∧ memPreservesRange mE2 mE3 (op + 4280) memPageBytes ∧
        memHasEdges mE3 (op + 1080) e3 ∧ e3.length ≤ 200 ∧
        listGetOpt lsE3 8 = some (.i32 (op + 1080)) ∧ listGetOpt lsE3 9 = some (.i32 e3.length) ∧
        listGetOpt lsE3 32 = some (.i64 e3.length) ∧
        (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsE3 k = listGetOpt lsE2 k) := by
      have hE2Le : e2.length ≤ 200 := Nat.le_of_lt hE2Lt
      have hE3Le : e3.length ≤ 200 := by
        cases hStepLens.2.2.2.1 with
        | inl h => exact Nat.le_of_lt h
        | inr h =>
          dsimp only [e3]; cases bitAt em 2 with
          | false => exact hE2Le
          | true => exact Nat.le_trans (addUniqueEdgeLengthLe e2 actId nodeTaintedSink) hE2Lt
      cases hBit2 : bitAt em 2 with
      | false =>
        refine ⟨lsE2, mE2, ?_, hLenE2, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _,
          ?_, hE3Le, h8E2, ?_, ?_, fun _ _ _ _ => rfl⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 2 _ em h27_E2 hEmLt (lt64 2 rfl)]; dsimp only
          rw [hBit2]; dsimp only [cond]
          rw [execIfElseFalse _ _ 0 _ _ _ _ _ _ rfl, execInstrsNil]; rfl
        · dsimp only [e3]; rw [hBit2]; dsimp only [cond]; exact hEdE2
        · dsimp only [e3]; rw [hBit2]; dsimp only [cond]; exact h9E2
        · dsimp only [e3]; rw [hBit2]; dsimp only [cond]; exact h32E2
      | true =>
        obtain ⟨lsE3, mE3, hEx, hLen, hPg, hPr, hPo, hEd, hLe, h8E, h9E, h32E, hKs⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) actId 3 e2 [.localGet 28] [.i64Const 3]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hE2Le (Or.inl hE2Lt) hEdgesEnd
            hActIdLt (ltU64 3 rfl) (hFuelEdge e2 hE2Le) lsE2 mE2 hPE2 hEdE2 hLenE2 h8E2 h9E2 h32E2
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28_E2)
            (fun rest => execI64Const mod (f' + 3) 3 _ (ltU64 3 rfl))
        refine ⟨lsE3, mE3, ?_, hLen, hPg, hPr, hPo, ?_, ?_, h8E, ?_, ?_, hKs⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 2 _ em h27_E2 hEmLt (lt64 2 rfl)]; dsimp only
          rw [hBit2]; dsimp only [cond]
          rw [execIfElseTrue _ _ 1 _ _ _ _ _ _ (by decide), hEx]; rfl
        · dsimp only [e3, nodeTaintedSink]; rw [hBit2]; dsimp only [cond]; exact hEd
        · dsimp only [e3, nodeTaintedSink]; rw [hBit2]; dsimp only [cond]; exact hLe
        · dsimp only [e3, nodeTaintedSink]; rw [hBit2]; dsimp only [cond]; exact h9E
        · dsimp only [e3, nodeTaintedSink]; rw [hBit2]; dsimp only [cond]; exact h32E
    obtain ⟨lsE3, mE3, hB2Ex, hLenE3, hPgE3, hPrE3, hPoE3, hEdE3, hE3Le, h8E3, h9E3, h32E3, hKsE3⟩ := hB2
    have hPE3 : 1 ≤ mE3.pages := by rw [hPgE3]; exact hPE2
    have h27_E3 : listGetOpt lsE3 27 = some (.i64 em) := Eq.trans (hKsE3 27 (by decide) (by decide) (by decide)) h27_E2
    have h28_E3 : listGetOpt lsE3 28 = some (.i64 actId) := Eq.trans (hKsE3 28 (by decide) (by decide) (by decide)) h28_E2
    -- Edge branch 3
    have hB3 : ∃ lsE4 mE4,
        execInstrs mod (f' + 3) { stack := [], locals := lsE3, mem := mE3 }
          (wasmTestBit64 27 3 ++ [.ifElse .empty (wasmCallAddUniqueEdge [.i64Const 1] [.localGet 28] ++ wasmCallAddUniqueEdge [.localGet 28] [.i64Const 2]) []]) =
          .normal { stack := [], locals := lsE4, mem := mE4 } ∧
        lsE4.length = 34 ∧ mE4.pages = mE3.pages ∧
        memPreservesRange mE3 mE4 0 (op + 1080) ∧ memPreservesRange mE3 mE4 (op + 4280) memPageBytes ∧
        memHasEdges mE4 (op + 1080) e4 ∧ e4.length ≤ 200 ∧
        listGetOpt lsE4 8 = some (.i32 (op + 1080)) ∧ listGetOpt lsE4 9 = some (.i32 e4.length) ∧
        listGetOpt lsE4 32 = some (.i64 e4.length) ∧
        (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 32 → listGetOpt lsE4 k = listGetOpt lsE3 k) := by
      have hLen3Step : e3.length < 200 ∨ hasEdge e3 (nodeBreachSource, actId) = true := hStepLens.2.2.2.1
      have hLen3aStep : (addUniqueEdge e3 nodeBreachSource actId).length < 200 ∨
          hasEdge (addUniqueEdge e3 nodeBreachSource actId) (actId, nodeBoundaryAnchor) = true :=
        hStepLens.2.2.2.2.1
      cases hBit3 : bitAt em 3 with
      | false =>
        have hE4Le : e4.length ≤ 200 := by dsimp only [e4]; rw [hBit3]; exact hE3Le
        refine ⟨lsE3, mE3, ?_, hLenE3, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _,
          ?_, hE4Le, h8E3, ?_, ?_, fun _ _ _ _ => rfl⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 3 _ em h27_E3 hEmLt (lt64 3 rfl)]; dsimp only
          rw [hBit3]; dsimp only [cond]
          rw [execIfElseFalse _ _ 0 _ _ _ _ _ _ rfl, execInstrsNil]; rfl
        · dsimp only [e4]; rw [hBit3]; dsimp only [cond]; exact hEdE3
        · dsimp only [e4]; rw [hBit3]; dsimp only [cond]; exact h9E3
        · dsimp only [e4]; rw [hBit3]; dsimp only [cond]; exact h32E3
      | true =>
        let e3a := addUniqueEdge e3 nodeBreachSource actId
        obtain ⟨ls3a, m3a, hExA, hLenA, hPgA, hPrA, hPoA, hEdA, hLeA, h8A, h9A, h32A, hKsA⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) nodeBreachSource actId e3 [.i64Const 1] [.localGet 28]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hE3Le hLen3Step hEdgesEnd
            (ltU64 1 rfl) hActIdLt (hFuelEdge e3 hE3Le) lsE3 mE3 hPE3 hEdE3 hLenE3 h8E3 h9E3 h32E3
            (fun rest => execI64Const mod (f' + 3) 1 _ (ltU64 1 rfl))
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28_E3)
        have hPA : 1 ≤ m3a.pages := by rw [hPgA]; exact hPE3
        have h28A : listGetOpt ls3a 28 = some (.i64 actId) := Eq.trans (hKsA 28 (by decide) (by decide) (by decide)) h28_E3
        obtain ⟨lsE4, mE4, hExB, hLenB, hPgB, hPrB, hPoB, hEdB, hLeB, h8B, h9B, h32B, hKsB⟩ :=
          execCallAddUniqueEdge mod (f' + 3) (op + 1080) actId nodeBoundaryAnchor e3a [.localGet 28] [.i64Const 2]
            hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hTy9 hLeA hLen3aStep hEdgesEnd
            hActIdLt (ltU64 2 rfl) (hFuelEdge e3a hLeA) ls3a m3a hPA hEdA hLenA h8A h9A h32A
            (fun rest => execLocalGet mod (f' + 3) 28 _ h28A)
            (fun rest => execI64Const mod (f' + 3) 2 _ (ltU64 2 rfl))
        refine ⟨lsE4, mE4, ?_, hLenB, Eq.trans hPgB hPgA,
          memPreservesRangeTrans hPrA hPrB, memPreservesRangeTrans hPoA hPoB, ?_, ?_, h8B, ?_, ?_, ?_⟩
        · rw [execInstrsAppend, execTestBit64 mod (f' + 3) 27 3 _ em h27_E3 hEmLt (lt64 3 rfl)]; dsimp only
          rw [hBit3]; dsimp only [cond]
          rw [execIfElseTrue _ _ 1 _ _ _ _ _ _ (by decide)]
          rw [execInstrsAppend, hExA]; dsimp only
          rw [hExB]; rfl
        · dsimp only [e4, e3a]; rw [hBit3]; dsimp only [cond]; exact hEdB
        · dsimp only [e4, e3a]; rw [hBit3]; dsimp only [cond]; exact hLeB
        · dsimp only [e4, e3a]; rw [hBit3]; dsimp only [cond]; exact h9B
        · dsimp only [e4, e3a]; rw [hBit3]; dsimp only [cond]; exact h32B
        · intro k hk9 hk10 hk32
          exact Eq.trans (hKsB k hk9 hk10 hk32) (hKsA k hk9 hk10 hk32)
    obtain ⟨lsE4, mE4, hB3Ex, hLenE4, hPgE4, hPrE4, hPoE4, hEdE4, hE4Le, h8E4, h9E4, h32E4, hKsE4⟩ := hB3
    -- Finally act_id++ (local 28) and loop counter i++ (local 6)
    have h28_E4 : listGetOpt lsE4 28 = some (.i64 actId) := Eq.trans (hKsE4 28 (by decide) (by decide) (by decide)) h28_E3
    have hActNextLt : actId + 1 < u64Mod :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hI50 nodeClauseBase |> fun h => Nat.add_lt_add_right h 1) (Nat.le_of_lt (ltU64 56 rfl))
    obtain ⟨lsEnd, hSet28, hLenEnd⟩ := listSetSomeOfLt lsE4 28 (.i64 (actId + 1)) (hLenE4 ▸ (@natBltTrueIff 28 34).mp rfl)
    have hPres27_E4 (k : Nat) (hk9 : k ≠ 9) (hk10 : k ≠ 10) (hk32 : k ≠ 32) : listGetOpt lsE4 k = listGetOpt ls27 k := by
      rw [hKsE4 k hk9 hk10 hk32, hKsE3 k hk9 hk10 hk32, hKsE2 k hk9 hk10 hk32, hKsE1 k hk9 hk10 hk32]
    have hPresEnd (k : Nat) (hk9 : k ≠ 9) (hk10 : k ≠ 10) (hk28 : k ≠ 28) (hk32 : k ≠ 32) :
        listGetOpt lsEnd k = listGetOpt ls27 k :=
      Eq.trans (listGetOptSetNe _ _ 28 k _ hSet28 hk28) (hPres27_E4 k hk9 hk10 hk32)
    have hPrM2_E4 : memPreservesRange m2 mE4 0 (op + 1080) :=
      memPreservesRangeTrans (memPreservesRangeTrans hPrE1 hPrE2) (memPreservesRangeTrans hPrE3 hPrE4)
    have hPoM2_E4 : memPreservesRange m2 mE4 (op + 4280) memPageBytes :=
      memPreservesRangeTrans (memPreservesRangeTrans hPoE1 hPoE2) (memPreservesRangeTrans hPoE3 hPoE4)
    have hEndExec : execInstrs mod (f' + 3) { stack := [], locals := ls, mem := m } wasmEvalVerdictClauseStep =
        .normal { stack := [], locals := lsEnd, mem := mE4 } := by
      rw [wasmEvalVerdictClauseStepSplit]
      rw [execInstrsAppend, hScalarPrefix]; dsimp only
      rw [execInstrsAppend, hB0Ex]; dsimp only
      rw [execInstrsAppend, hB1Ex]; dsimp only
      rw [execInstrsAppend, hB2Ex]; dsimp only
      rw [execInstrsAppend, hB3Ex]; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.localGet 28] _ _ (execLocalGet mod (f' + 3) 28 _ h28_E4)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Const 1] _ _ (execI64Const mod (f' + 3) 1 _ (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 3) _ [.i64Add] _ _ (execI64Add mod (f' + 3) actId 1 [] lsE4 mE4 hActIdLt (ltU64 1 rfl) hActNextLt)) ?_; dsimp only
      exact execLocalSet mod (f' + 3) 28 (.i64 (actId + 1)) [] lsE4 lsEnd mE4 hSet28
    have h6End : listGetOpt lsEnd 6 = some (.i32 i) :=
      Eq.trans (hPresEnd 6 (by decide) (by decide) (by decide) (by decide))
        (Eq.trans (hPres27 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h6)
    have h2End : listGetOpt lsEnd 2 = some (.i32 req.clauses.length) :=
      Eq.trans (hPresEnd 2 (by decide) (by decide) (by decide) (by decide))
        (Eq.trans (hPres27 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h2L)
    have hLenEndEq : lsEnd.length = 34 := Eq.trans hLenEnd hLenE4
    obtain ⟨lsNext, hSet6Next, hLenNext⟩ := listSetSomeOfLt lsEnd 6 (.i32 (i + 1)) (hLenEndEq ▸ (@natBltTrueIff 6 34).mp rfl)
    have hOkEnd : evalVerdictParamsOk lsEnd ip op :=
      ⟨hLenEndEq,
        Eq.trans (hPresEnd 0 (by decide) (by decide) (by decide) (by decide))
          (Eq.trans (hPres27 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hOkL.2.1),
        Eq.trans (hPresEnd 1 (by decide) (by decide) (by decide) (by decide))
          (Eq.trans (hPres27 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hOkL.2.2)⟩
    have hOkNext := evalVerdictParamsSetGe2 (natBleTrueIff 2 6 |>.mp rfl) hSet6Next hOkEnd
    have hPresNext (k : Nat) (hk6 : k ≠ 6) (hk9 : k ≠ 9) (hk10 : k ≠ 10) (hk28 : k ≠ 28) (hk32 : k ≠ 32)
        (hk7 : k ≠ 7) (hk20 : k ≠ 20) (hk21 : k ≠ 21) (hk22 : k ≠ 22) (hk23 : k ≠ 23) (hk24 : k ≠ 24)
        (hk25 : k ≠ 25) (hk26 : k ≠ 26) (hk15 : k ≠ 15) (hk16 : k ≠ 16) (hk17 : k ≠ 17) (hk18 : k ≠ 18) (hk27 : k ≠ 27) :
        listGetOpt lsNext k = listGetOpt ls k :=
      Eq.trans (listGetOptSetNe _ _ 6 k _ hSet6Next hk6)
        (Eq.trans (hPresEnd k hk9 hk10 hk28 hk32) (hPres27 k hk7 hk20 hk21 hk22 hk23 hk24 hk25 hk26 hk15 hk16 hk17 hk18 hk27))
    have hMemCvsEnd : memHasU64Array mE4 (op + 280) (cvs ++ [vd]) :=
      memHasU64ArrayOfPreserves hMemCvsM2 (memPreservesRangeOfSub (Nat.zero_le _)
        (by rw [lengthAppend, hCvsLen, Nat.add_assoc op 280 _]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_trans hi hCl50)) 280) (natBleTrueIff 680 1080 |>.mp rfl)) op) hPrM2_E4)
    have hMemCagsEnd : memHasU64Array mE4 (op + 680) (cags ++ [ag]) :=
      memHasU64ArrayOfPreserves hMemCagsM2 (memPreservesRangeOfSub (Nat.zero_le _)
        (by rw [lengthAppend, hCagsLen, Nat.add_assoc op 680 _]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.le_trans hi hCl50)) 680) op) hPrM2_E4)
    have hEvalNext : evalClausesAux req.actionMode (i + 1) (listDrop (i + 1) req.clauses)
        (cvs ++ [vd]) (cags ++ [ag]) thm' trm' accAg' accVd' e4 = target := by
      rw [← hEvalEq, hDrop]; rfl
    refine ⟨lsEnd, mE4, hEndExec, h6End, h2End, lsNext, hSet6Next, ?_⟩
    refine ⟨hOkNext, Eq.trans (Eq.trans hPgE4 (Eq.trans hPgE3 (Eq.trans hPgE2 hPgE1))) (Eq.trans hPg2 (Eq.trans hPg1 hPagesL)),
      memPreservesRangeTrans hPreL (memPreservesRangeTrans hPreM2_280 (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 280 1080 |>.mp rfl) op) (Nat.le_refl _)) hPrM2_E4)),
      memPreservesRangeTrans hPostL (memPreservesRangeTrans hPreM2_4280 hPoM2_E4),
      hPresNext 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h3L,
      Eq.trans (listGetOptSetNe _ _ 6 8 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 8 _ hSet28 (by decide)) h8E4),
      hPresNext 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h11L,
      hPresNext 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h12L,
      hPresNext 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h13L,
      hPresNext 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h14L,
      Eq.trans (listGetOptSetNe _ _ 6 28 _ hSet6Next (by decide)) (by rw [listGetOptSetSelf _ _ _ _ hSet28, Nat.add_assoc]),
      cvs ++ [vd], cags ++ [ag], thm', trm', accAg', accVd', e4,
      by rw [lengthAppend, hCvsLen]; rfl, by rw [lengthAppend, hCagsLen]; rfl, hDeriveLen4,
      hThmLt', hTrmLt', hAccAgLt', hAccVdLt', hMemCvsEnd, hMemCagsEnd, hEdE4,
      Eq.trans (listGetOptSetNe _ _ 6 9 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 9 _ hSet28 (by decide)) h9E4),
      Eq.trans (listGetOptSetNe _ _ 6 15 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 15 _ hSet28 (by decide)) (Eq.trans (hPres27_E4 15 (by decide) (by decide) (by decide)) (Eq.trans (listGetOptSetNe _ _ 27 15 _ hSet27 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 15 _ hSet18' (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 15 _ hSet17' (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 15 _ hSet16' (by decide)) (listGetOptSetSelf _ _ _ _ hSet15'))))))),
      Eq.trans (listGetOptSetNe _ _ 6 16 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 16 _ hSet28 (by decide)) (Eq.trans (hPres27_E4 16 (by decide) (by decide) (by decide)) (Eq.trans (listGetOptSetNe _ _ 27 16 _ hSet27 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 16 _ hSet18' (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 16 _ hSet17' (by decide)) (listGetOptSetSelf _ _ _ _ hSet16')))))),
      Eq.trans (listGetOptSetNe _ _ 6 17 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 17 _ hSet28 (by decide)) (Eq.trans (hPres27_E4 17 (by decide) (by decide) (by decide)) (Eq.trans (listGetOptSetNe _ _ 27 17 _ hSet27 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 17 _ hSet18' (by decide)) (listGetOptSetSelf _ _ _ _ hSet17'))))),
      Eq.trans (listGetOptSetNe _ _ 6 18 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 18 _ hSet28 (by decide)) (Eq.trans (hPres27_E4 18 (by decide) (by decide) (by decide)) (Eq.trans (listGetOptSetNe _ _ 27 18 _ hSet27 (by decide)) (listGetOptSetSelf _ _ _ _ hSet18')))),
      Eq.trans (listGetOptSetNe _ _ 6 32 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 28 32 _ hSet28 (by decide)) h32E4),
      hEvalNext⟩
  obtain ⟨lsOut, mOut, hEx, hInvOut⟩ := hLoop hStep
  obtain ⟨hOkOut, hPagesOut, hPreOut, hPostOut, h3Out, h8Out, h11Out, h12Out, h13Out, h14Out, _,
    cvs, cags, thm, trm, accAg, accVd, es, _, _, hEsBndOut, hThmOut, hTrmOut, hAccAgOut, hAccVdOut,
    hCvsOut, hCagsOut, hEdgesOut, h9Out, h15Out, h16Out, h17Out, h18Out, h32Out, hResEq⟩ := hInvOut
  have hDropNil : listDrop req.clauses.length req.clauses = [] := listDropLength req.clauses
  rw [hDropNil] at hResEq
  dsimp only [evalClausesAux] at hResEq
  have hCvsEq : cvs = target.1 := congrArg Prod.fst hResEq
  have hCagsEq : cags = target.2.1 := congrArg (fun p => p.2.1) hResEq
  have hThmEq : thm = target.2.2.1 := congrArg (fun p => p.2.2.1) hResEq
  have hTrmEq : trm = target.2.2.2.1 := congrArg (fun p => p.2.2.2.1) hResEq
  have hAccAgEq : accAg = target.2.2.2.2.1 := congrArg (fun p => p.2.2.2.2.1) hResEq
  have hAccVdEq : accVd = target.2.2.2.2.2.1 := congrArg (fun p => p.2.2.2.2.2.1) hResEq
  have hEsEq : es = target.2.2.2.2.2.2 := congrArg (fun p => p.2.2.2.2.2.2) hResEq
  rw [hCvsEq] at hCvsOut
  rw [hCagsEq] at hCagsOut
  rw [hThmEq] at hThmOut h15Out
  rw [hTrmEq] at hTrmOut h16Out
  rw [hAccAgEq] at hAccAgOut h17Out
  rw [hAccVdEq] at hAccVdOut h18Out
  rw [hEsEq] at hEdgesOut hEsBndOut h9Out h32Out
  have hEs200 : target.2.2.2.2.2.2.length ≤ 200 := Nat.le_trans hEsBndOut (Nat.mul_le_mul_left 4 hCl50)
  exact ⟨lsOut, mOut, hEx, hOkOut, hPagesOut, hPreOut, hPostOut, hCvsOut, hCagsOut, hEdgesOut,
    hEs200, hThmOut, hTrmOut, hAccAgOut, hAccVdOut, h3Out, h8Out, h9Out, h11Out, h12Out, h13Out, h14Out,
    h15Out, h16Out, h17Out, h18Out, h32Out⟩

private theorem evalVerdictPropsLoopOk (mod : WModule) (fuel ip op thm trm midVd accAg am cc edgeCnt : Nat)
    (ps : List ProposalInput)
    (hReady : evalVerdictCallReady mod)
    (hPc1024 : ps.length ≤ 1024)
    (hPropsPtr : ip + 24 + cc * 40 + ps.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 4280 + ps.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + cc * 40 + ps.length * 16 ≤ op ∨ op + 4280 + ps.length * 8 ≤ ip)
    (mem : WMem) (hPages : 1 ≤ mem.pages)
    (hMemPs : memHasProposals mem (ip + 24 + cc * 40) ps)
    (hFuel : ps.length + 3 ≤ fuel)
    (hThm : thm < u64Mod) (hTrm : trm < u64Mod) (hMidVd : midVd < u64Mod)
    (ls0 : List WVal)
    (hOk0 : evalVerdictParamsOk ls0 ip op)
    (h3 : listGetOpt ls0 3 = some (.i32 ps.length))
    (h8 : listGetOpt ls0 8 = some (.i32 (op + 1080)))
    (h9 : listGetOpt ls0 9 = some (.i32 edgeCnt))
    (h11 : listGetOpt ls0 11 = some (.i32 (ip + 24 + cc * 40)))
    (h12 : listGetOpt ls0 12 = some (.i64 am))
    (h13 : listGetOpt ls0 13 = some (.i64 cc))
    (h14 : listGetOpt ls0 14 = some (.i64 ps.length))
    (h15 : listGetOpt ls0 15 = some (.i64 thm))
    (h16 : listGetOpt ls0 16 = some (.i64 trm))
    (h17 : listGetOpt ls0 17 = some (.i64 accAg))
    (h18 : listGetOpt ls0 18 = some (.i64 midVd))
    (h32 : listGetOpt ls0 32 = some (.i64 edgeCnt)) :
    let res := evalProposalsAux thm trm ps [] 0 midVd
    ∃ lsOut memOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([.i64Const 0, .localSet 19] ++ wasmForLoop 6 3 wasmEvalVerdictPropStep) =
        .normal { stack := [], locals := lsOut, mem := memOut } ∧
      evalVerdictParamsOk lsOut ip op ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 (op + 4280) ∧
      memPreservesRange mem memOut (op + 4280 + ps.length * 8) memPageBytes ∧
      memHasU64Array memOut (op + 4280) res.1 ∧
      res.2.1 ≤ ps.length ∧ res.2.2 < u64Mod ∧
      listGetOpt lsOut 8 = some (.i32 (op + 1080)) ∧
      listGetOpt lsOut 9 = some (.i32 edgeCnt) ∧
      listGetOpt lsOut 12 = some (.i64 am) ∧
      listGetOpt lsOut 13 = some (.i64 cc) ∧
      listGetOpt lsOut 14 = some (.i64 ps.length) ∧
      listGetOpt lsOut 15 = some (.i64 thm) ∧
      listGetOpt lsOut 16 = some (.i64 trm) ∧
      listGetOpt lsOut 17 = some (.i64 accAg) ∧
      listGetOpt lsOut 18 = some (.i64 res.2.2) ∧
      listGetOpt lsOut 19 = some (.i64 res.2.1) ∧
      listGetOpt lsOut 32 = some (.i64 edgeCnt) := by
  have hPc32 : ps.length < u32Mod :=
    ltU32OfLePage (Nat.le_trans hPc1024 (natBleTrueIff 1024 65536 |>.mp rfl))
  have hProps32 : ip + 24 + cc * 40 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ _) hPropsPtr)
  have hOp4280 : op + 4280 ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hOutEnd
  have hOp32 : op < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right op 4280) hOp4280)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  have hPsPres : ∀ m', memPreservesRange mem m' 0 (op + 4280) →
      memPreservesRange mem m' (op + 4280 + ps.length * 8) memPageBytes →
      memHasProposals m' (ip + 24 + cc * 40) ps := by
    intro m' hPre hPost
    apply memHasProposalsOfPreserves hMemPs
    cases hDisj with
    | inl hL =>
      exact memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right op 4280)) hPre
    | inr hR =>
      exact memPreservesRangeOfSub (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right ip 24) (Nat.le_add_right (ip + 24) (cc * 40)))) hPropsPtr hPost
  obtain ⟨ls19, hSet19, _⟩ := listSetSomeOfLt ls0 19 (.i64 0) (hOk0.1 ▸ (@natBltTrueIff 19 34).mp rfl)
  have hOk19 := evalVerdictParamsSetGe2 (natBleTrueIff 2 19 |>.mp rfl) hSet19 hOk0
  obtain ⟨lsInit, hSet6, _⟩ := listSetSomeOfLt ls19 6 (.i32 0) (hOk19.1 ▸ (@natBltTrueIff 6 34).mp rfl)
  have hOkInit := evalVerdictParamsSetGe2 (natBleTrueIff 2 6 |>.mp rfl) hSet6 hOk19
  have hPresInit (k : Nat) (hk6 : k ≠ 6) (hk19 : k ≠ 19) : listGetOpt lsInit k = listGetOpt ls0 k :=
    Eq.trans (listGetOptSetNe _ _ 6 k _ hSet6 hk6) (listGetOptSetNe _ _ 19 k _ hSet19 hk19)
  let target := evalProposalsAux thm trm ps [] 0 midVd
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    evalVerdictParamsOk ls ip op ∧
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 (op + 4280) ∧
    memPreservesRange mem m (op + 4280 + ps.length * 8) memPageBytes ∧
    listGetOpt ls 8 = some (.i32 (op + 1080)) ∧
    listGetOpt ls 9 = some (.i32 edgeCnt) ∧
    listGetOpt ls 11 = some (.i32 (ip + 24 + cc * 40)) ∧
    listGetOpt ls 12 = some (.i64 am) ∧
    listGetOpt ls 13 = some (.i64 cc) ∧
    listGetOpt ls 14 = some (.i64 ps.length) ∧
    listGetOpt ls 15 = some (.i64 thm) ∧
    listGetOpt ls 16 = some (.i64 trm) ∧
    listGetOpt ls 17 = some (.i64 accAg) ∧
    listGetOpt ls 32 = some (.i64 edgeCnt) ∧
    ∃ (flags : List Nat) (abCnt accVd : Nat),
      flags.length = i ∧ abCnt ≤ i ∧ accVd < u64Mod ∧
      memHasU64Array m (op + 4280) flags ∧
      listGetOpt ls 19 = some (.i64 abCnt) ∧
      listGetOpt ls 18 = some (.i64 accVd) ∧
      evalProposalsAux thm trm (listDrop i ps) flags abCnt accVd = target
  have hInv0 : Inv 0 lsInit mem :=
    ⟨hOkInit, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _,
      (hPresInit 8 (by decide) (by decide)).trans h8,
      (hPresInit 9 (by decide) (by decide)).trans h9,
      (hPresInit 11 (by decide) (by decide)).trans h11,
      (hPresInit 12 (by decide) (by decide)).trans h12,
      (hPresInit 13 (by decide) (by decide)).trans h13,
      (hPresInit 14 (by decide) (by decide)).trans h14,
      (hPresInit 15 (by decide) (by decide)).trans h15,
      (hPresInit 16 (by decide) (by decide)).trans h16,
      (hPresInit 17 (by decide) (by decide)).trans h17,
      (hPresInit 32 (by decide) (by decide)).trans h32,
      [], 0, midVd, rfl, Nat.le_refl 0, hMidVd, (fun _ _ h => nomatch h),
      Eq.trans (listGetOptSetNe _ _ 6 19 _ hSet6 (by decide)) (listGetOptSetSelf _ _ _ _ hSet19),
      (hPresInit 18 (by decide) (by decide)).trans h18, rfl⟩
  have hFuelEq : ps.length + 1 + 2 ≤ fuel := by rw [Nat.add_assoc]; exact hFuel
  have h3_Init : listGetOpt lsInit 3 = some (.i32 ps.length) :=
    Eq.trans (listGetOptSetNe ls19 lsInit 6 3 (.i32 0) hSet6 (by decide))
      (Eq.trans (listGetOptSetNe ls0 ls19 19 3 (.i64 0) hSet19 (by decide)) h3)
  have hLoop := execWasmForLoop mod 6 3 ps.length fuel wasmEvalVerdictPropStep Inv 2
    hPc32 hFuelEq ls19 lsInit mem hSet6 h3_Init hInv0
  have hStep : ∀ f i ls m,
      i < ps.length → 2 ≤ f → Inv i ls m →
      listGetOpt ls 6 = some (.i32 i) → listGetOpt ls 3 = some (.i32 ps.length) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalVerdictPropStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 6 = some (.i32 i) ∧ listGetOpt ls' 3 = some (.i32 ps.length) ∧
        (∃ lsNext, listSet ls' 6 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi hf hInv h6 h3L
    obtain ⟨hOkL, hPgL, hPreL, hPostL, h8L, h9L, h11L, h12L, h13L, h14L, h15L, h16L, h17L, h32L,
      flags, abCnt, accVd, hFlLen, hAbLe, hAccVd, hMemFl, h19L, h18L, hEvalEq⟩ := hInv
    obtain ⟨p, hProp⟩ := listGetOptExists ps i hi
    have hDrop : listDrop i ps = p :: listDrop (i + 1) ps := listDropStep ps i p hProp
    have hMemPsL := hPsPres m hPreL hPostL
    obtain ⟨hLoadM, hLoadLc⟩ := hMemPsL i p hProp
    have hI1024 : i < 1024 := Nat.lt_of_lt_of_le hi hPc1024
    have hI32 : i < u32Mod := Nat.lt_trans hi hPc32
    have hMul16End : (ip + 24 + cc * 40) + i * 16 + 16 ≤ ip + 24 + cc * 40 + ps.length * 16 := by
      have h1 : (i + 1) * 16 ≤ ps.length * 16 := Nat.mul_le_mul_right 16 hi
      rw [addMulSplit, Nat.one_mul] at h1
      rw [Nat.add_assoc (ip + 24 + cc * 40) (i * 16) 16]
      exact Nat.add_le_add_left h1 (ip + 24 + cc * 40)
    have hMul16_32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hMul16End hPropsPtr)))
    have hPtr32 : ip + 24 + cc * 40 + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (Nat.le_trans hMul16End hPropsPtr))
    have hMul8_32 : i * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_lt hI1024)) (natBleTrueIff 8192 65536 |>.mp rfl))
    have hStoEnd : op + i * 8 + 4280 + 8 ≤ op + 4280 + ps.length * 8 := by
      have h1 : (i + 1) * 8 ≤ ps.length * 8 := Nat.mul_le_mul_right 8 hi
      rw [addMulSplit, Nat.one_mul] at h1
      rw [Nat.add_assoc (op + i * 8) 4280 8, Nat.add_assoc op (i * 8) (4280 + 8),
        Nat.add_comm (i * 8) (4280 + 8), Nat.add_assoc 4280 8 (i * 8), Nat.add_comm 8 (i * 8),
        Nat.add_assoc op 4280 (ps.length * 8)]
      exact Nat.add_le_add_left (Nat.add_le_add_left h1 4280) op
    have hStoPage : op + i * 8 + 4280 + 8 ≤ memPageBytes := Nat.le_trans hStoEnd hOutEnd
    have hOutAddr32 : op + i * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ (4280 + 8)) hStoPage)
    have hPred : ∃ f', f = f' + 2 := by
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
      | succ f1 =>
        cases f1 with
        | zero => exact absurd hf (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
        | succ f' => exact ⟨f', rfl⟩
    obtain ⟨f', rfl⟩ := hPred
    have hmLt : p.mechanismCode < u64Mod := loadU64LELt hLoadM
    have hlcLt : boolToNat p.lowConfidence < u64Mod := loadU64LELt hLoadLc
    let lc := boolToNat p.lowConfidence
    let ab := evalProposalAbstain p.mechanismCode lc thm trm
    let accVd' := combineProposalVerdict accVd p.mechanismCode lc thm trm
    have hAb1 : ab ≤ 1 := evalProposalAbstain_le_1 p.mechanismCode lc thm trm
    have hAbLt : ab < u64Mod := evalProposalAbstainLt p.mechanismCode lc thm trm
    have hAccVdLt' : accVd' < u64Mod := combineProposalVerdictLt hAccVd p.mechanismCode lc thm trm
    have h1024Lt : (1024 : Nat) < u64Mod := natBltTrueIff.mp rfl
    have hAbCntLt : abCnt < u64Mod := Nat.lt_of_le_of_lt (Nat.le_trans hAbLe (Nat.le_of_lt hI1024)) h1024Lt
    have hAbCntNextLe : abCnt + ab ≤ i + 1 := Nat.add_le_add hAbLe hAb1
    have hAbCntNextLt : abCnt + ab < u64Mod := Nat.lt_of_le_of_lt (Nat.le_trans hAbCntNextLe hI1024) h1024Lt
    have hReadyCut := hReady.1
    have hTy1 : listGetOpt mod.types fnCombineVerdict.typeIdx = some tyI64_2 := by rw [hReadyCut.1]; rfl
    have hTy3 : listGetOpt mod.types fnEvalProposalAbstain.typeIdx = some tyI64_4 := by rw [hReadyCut.1]; rfl
    have hTy4 : listGetOpt mod.types fnCombineProposalVerdict.typeIdx = some tyI64_5 := by rw [hReadyCut.1]; rfl
    obtain ⟨ls7, hSet7, hLen7⟩ := listSetSomeOfLt ls 7 (.i32 (ip + 24 + cc * 40 + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 7 34).mp rfl)
    obtain ⟨ls29, hSet29, hLen29⟩ := listSetSomeOfLt ls7 29 (.i64 p.mechanismCode) (hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 29 34).mp rfl)
    obtain ⟨ls30, hSet30, hLen30⟩ := listSetSomeOfLt ls29 30 (.i64 lc) (hLen29 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 30 34).mp rfl)
    obtain ⟨ls31, hSet31, hLen31⟩ := listSetSomeOfLt ls30 31 (.i64 ab) (hLen30 ▸ hLen29 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 31 34).mp rfl)
    obtain ⟨ls19', hSet19', hLen19'⟩ := listSetSomeOfLt ls31 19 (.i64 (abCnt + ab)) (hLen31 ▸ hLen30 ▸ hLen29 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 19 34).mp rfl)
    obtain ⟨ls18', hSet18', hLen18'⟩ := listSetSomeOfLt ls19' 18 (.i64 accVd') (hLen19' ▸ hLen31 ▸ hLen30 ▸ hLen29 ▸ hLen7 ▸ hOkL.1 ▸ (@natBltTrueIff 18 34).mp rfl)
    have hPagesL1 : 1 ≤ m.pages := by rw [hPgL]; exact hPages
    obtain ⟨m1, hStAb, hPg1, _, hPreAb, hPostAb⟩ := storeU64LEMemory hPagesL1 hStoPage (val := ab)
    have hPres31 (k : Nat) (hk7 : k ≠ 7) (hk29 : k ≠ 29) (hk30 : k ≠ 30) (hk31 : k ≠ 31) :
        listGetOpt ls31 k = listGetOpt ls k := by
      rw [listGetOptSetNe _ _ 31 k _ hSet31 hk31]
      rw [listGetOptSetNe _ _ 30 k _ hSet30 hk30]
      rw [listGetOptSetNe _ _ 29 k _ hSet29 hk29]
      exact listGetOptSetNe _ _ 7 k _ hSet7 hk7
    have hPres18' (k : Nat) (hk18 : k ≠ 18) (hk19 : k ≠ 19) (hk7 : k ≠ 7) (hk29 : k ≠ 29) (hk30 : k ≠ 30) (hk31 : k ≠ 31) :
        listGetOpt ls18' k = listGetOpt ls k :=
      Eq.trans (listGetOptSetNe _ _ 18 k _ hSet18' hk18) (Eq.trans (listGetOptSetNe _ _ 19 k _ hSet19' hk19) (hPres31 k hk7 hk29 hk30 hk31))
    have h7_7 : listGetOpt ls7 7 = some (.i32 (ip + 24 + cc * 40 + i * 16)) := listGetOptSetSelf _ _ _ _ hSet7
    have h29_30 : listGetOpt ls30 29 = some (.i64 p.mechanismCode) :=
      Eq.trans (listGetOptSetNe _ _ 30 29 _ hSet30 (by decide)) (listGetOptSetSelf _ _ _ _ hSet29)
    have h30_30 : listGetOpt ls30 30 = some (.i64 lc) := listGetOptSetSelf _ _ _ _ hSet30
    have h15_30 : listGetOpt ls30 15 = some (.i64 thm) :=
      Eq.trans (listGetOptSetNe _ _ 30 15 _ hSet30 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 29 15 _ hSet29 (by decide))
          (Eq.trans (listGetOptSetNe _ _ 7 15 _ hSet7 (by decide)) h15L))
    have h16_30 : listGetOpt ls30 16 = some (.i64 trm) :=
      Eq.trans (listGetOptSetNe _ _ 30 16 _ hSet30 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 29 16 _ hSet29 (by decide))
          (Eq.trans (listGetOptSetNe _ _ 7 16 _ hSet7 (by decide)) h16L))
    have hCallAb : ∀ rest0 locals0 mem0,
        execInstrs mod (f' + 2) { stack := .i64 trm :: .i64 thm :: .i64 lc :: .i64 p.mechanismCode :: rest0, locals := locals0, mem := mem0 }
          [.call fnIdxEvalProposalAbstain] =
          .normal { stack := .i64 ab :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
      modOkCall4 hReady.2.2.2.2.2.2.2.2.2.2.2.1 hTy3 rfl rfl rfl (f' + 1) p.mechanismCode lc thm trm rest0 locals0 mem0 ab
        (execEvalProposalAbstainBody mod (f' + 1) p.mechanismCode lc thm trm hmLt hlcLt hThm hTrm)
    have hCallComb : ∀ rest0 locals0 mem0,
        execInstrs mod (f' + 2) { stack := .i64 trm :: .i64 thm :: .i64 lc :: .i64 p.mechanismCode :: .i64 accVd :: rest0, locals := locals0, mem := mem0 }
          [.call fnIdxCombineProposalVerdict] =
          .normal { stack := .i64 accVd' :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
      modOkCall5 hReady.2.2.2.2.2.2.2.2.2.2.2.2.1 hTy4 rfl rfl rfl (f' + 1) accVd p.mechanismCode lc thm trm rest0 locals0 mem0 accVd'
        (execCombineProposalVerdictBody mod f' hReady.2.2.2.2.2.2.2.2.1 hReady.2.2.2.2.2.2.2.2.2.2.2.1 hTy1 hTy3
          accVd p.mechanismCode lc thm trm hAccVd hmLt hlcLt hThm hTrm)
    have hStepEx : execInstrs mod (f' + 2) { stack := [], locals := ls, mem := m } wasmEvalVerdictPropStep =
        .normal { stack := [], locals := ls18', mem := m1 } := by
      unfold wasmEvalVerdictPropStep
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 11] _ _ (execLocalGet mod (f' + 2) 11 _ h11L)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 6] _ _ (execLocalGet mod (f' + 2) 6 _ h6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Const 16] _ _ (execI32Const mod (f' + 2) 16 _ h16_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Mul] _ _ (execI32Mul mod (f' + 2) i 16 [.i32 (ip + 24 + cc * 40)] ls m hI32 h16_32 hMul16_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Add] _ _ (execI32Add mod (f' + 2) (ip + 24 + cc * 40) (i * 16) [] ls m hProps32 hMul16_32 hPtr32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localTee 7] _ _ (execLocalTee mod (f' + 2) 7 (.i32 (ip + 24 + cc * 40 + i * 16)) [] ls ls7 m hSet7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i64Load 0] _ _ (execI64Load mod (f' + 2) 0 (ip + 24 + cc * 40 + i * 16) p.mechanismCode [] ls7 m hPtr32 hLoadM)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localSet 29] _ _ (execLocalSet mod (f' + 2) 29 (.i64 p.mechanismCode) [] ls7 ls29 m hSet29)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 7] _ _ (execLocalGet mod (f' + 2) 7 _ (Eq.trans (listGetOptSetNe _ _ 29 7 _ hSet29 (by decide)) h7_7))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i64Load 8] _ _ (execI64Load mod (f' + 2) 8 (ip + 24 + cc * 40 + i * 16) lc [] ls29 m hPtr32 hLoadLc)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localSet 30] _ _ (execLocalSet mod (f' + 2) 30 (.i64 lc) [] ls29 ls30 m hSet30)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 29] _ _ (execLocalGet mod (f' + 2) 29 _ h29_30)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 30] _ _ (execLocalGet mod (f' + 2) 30 _ h30_30)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 15] _ _ (execLocalGet mod (f' + 2) 15 _ h15_30)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 16] _ _ (execLocalGet mod (f' + 2) 16 _ h16_30)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.call fnIdxEvalProposalAbstain] _ _ (hCallAb [] ls30 m)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localSet 31] _ _ (execLocalSet mod (f' + 2) 31 (.i64 ab) [] ls30 ls31 m hSet31)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 1] _ _ (execLocalGet mod (f' + 2) 1 _ (Eq.trans (hPres31 1 (by decide) (by decide) (by decide) (by decide)) hOkL.2.2))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 6] _ _ (execLocalGet mod (f' + 2) 6 _ (Eq.trans (hPres31 6 (by decide) (by decide) (by decide) (by decide)) h6))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Const 8] _ _ (execI32Const mod (f' + 2) 8 _ h8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Mul] _ _ (execI32Mul mod (f' + 2) i 8 [.i32 op] ls31 m hI32 h8_32 hMul8_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i32Add] _ _ (execI32Add mod (f' + 2) op (i * 8) [] ls31 m hOp32 hMul8_32 hOutAddr32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 31] _ _ (execLocalGet mod (f' + 2) 31 _ (listGetOptSetSelf _ _ _ _ hSet31))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i64Store 4280] _ _ (execI64Store mod (f' + 2) 4280 (op + i * 8) ab [] ls31 m m1 hOutAddr32 hAbLt hStAb)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 19] _ _ (execLocalGet mod (f' + 2) 19 _ (Eq.trans (hPres31 19 (by decide) (by decide) (by decide) (by decide)) h19L))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 31] _ _ (execLocalGet mod (f' + 2) 31 _ (listGetOptSetSelf _ _ _ _ hSet31))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.i64Add] _ _ (execI64Add mod (f' + 2) abCnt ab [] ls31 m1 hAbCntLt hAbLt hAbCntNextLt)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localSet 19] _ _ (execLocalSet mod (f' + 2) 19 (.i64 (abCnt + ab)) [] ls31 ls19' m1 hSet19')) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 18] _ _ (execLocalGet mod (f' + 2) 18 _ (Eq.trans (listGetOptSetNe _ _ 19 18 _ hSet19' (by decide)) (Eq.trans (hPres31 18 (by decide) (by decide) (by decide) (by decide)) h18L)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 29] _ _ (execLocalGet mod (f' + 2) 29 _ (Eq.trans (listGetOptSetNe _ _ 19 29 _ hSet19' (by decide)) (Eq.trans (listGetOptSetNe _ _ 31 29 _ hSet31 (by decide)) h29_30)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 30] _ _ (execLocalGet mod (f' + 2) 30 _ (Eq.trans (listGetOptSetNe _ _ 19 30 _ hSet19' (by decide)) (Eq.trans (listGetOptSetNe _ _ 31 30 _ hSet31 (by decide)) h30_30)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 15] _ _ (execLocalGet mod (f' + 2) 15 _ (Eq.trans (listGetOptSetNe _ _ 19 15 _ hSet19' (by decide)) (Eq.trans (listGetOptSetNe _ _ 31 15 _ hSet31 (by decide)) h15_30)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.localGet 16] _ _ (execLocalGet mod (f' + 2) 16 _ (Eq.trans (listGetOptSetNe _ _ 19 16 _ hSet19' (by decide)) (Eq.trans (listGetOptSetNe _ _ 31 16 _ hSet31 (by decide)) h16_30)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (f' + 2) _ [.call fnIdxCombineProposalVerdict] _ _ (hCallComb [] ls19' m1)) ?_; dsimp only
      exact execLocalSet mod (f' + 2) 18 (.i64 accVd') [] ls19' ls18' m1 hSet18'
    have hLen18Eq : ls18'.length = 34 := hLen18' ▸ hLen19' ▸ hLen31 ▸ hLen30 ▸ hLen29 ▸ hLen7 ▸ hOkL.1
    obtain ⟨lsNext, hSet6Next, _⟩ := listSetSomeOfLt ls18' 6 (.i32 (i + 1)) (hLen18Eq ▸ (@natBltTrueIff 6 34).mp rfl)
    have hOk18' : evalVerdictParamsOk ls18' ip op :=
      ⟨hLen18Eq,
        (hPres18' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOkL.2.1,
        (hPres18' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOkL.2.2⟩
    have hOkNext := evalVerdictParamsSetGe2 (natBleTrueIff 2 6 |>.mp rfl) hSet6Next hOk18'
    have hPresNext (k : Nat) (hk6 : k ≠ 6) (hk18 : k ≠ 18) (hk19 : k ≠ 19) (hk7 : k ≠ 7) (hk29 : k ≠ 29) (hk30 : k ≠ 30) (hk31 : k ≠ 31) :
        listGetOpt lsNext k = listGetOpt ls k :=
      Eq.trans (listGetOptSetNe _ _ 6 k _ hSet6Next hk6) (hPres18' k hk18 hk19 hk7 hk29 hk30 hk31)
    have hMemFlNext : memHasU64Array m1 (op + 4280) (flags ++ [ab]) := by
      have hStAb' : storeU64LE m ((op + 4280) + flags.length * 8) ab = some m1 := by
        rw [hFlLen, Nat.add_right_comm op 4280 (i * 8)]; exact hStAb
      exact memHasU64ArrayAppend hMemFl hStAb' hAbLt
    have hEvalNext : evalProposalsAux thm trm (listDrop (i + 1) ps) (flags ++ [ab]) (abCnt + ab) accVd' = target := by
      rw [← hEvalEq, hDrop]; rfl
    refine ⟨ls18', m1, hStepEx,
      (hPres18' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6,
      (hPres18' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3L,
      lsNext, hSet6Next, ?_⟩
    refine ⟨hOkNext, Eq.trans hPg1 hPgL,
      memPreservesRangeTrans hPreL (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_right_comm]; exact Nat.le_add_right (op + 4280) (i * 8)) hPreAb),
      memPreservesRangeTrans hPostL (memPreservesRangeOfSub hStoEnd (Nat.le_refl _) hPostAb),
      (hPresNext 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8L,
      (hPresNext 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9L,
      (hPresNext 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11L,
      (hPresNext 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12L,
      (hPresNext 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13L,
      (hPresNext 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14L,
      (hPresNext 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15L,
      (hPresNext 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16L,
      (hPresNext 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h17L,
      (hPresNext 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h32L,
      flags ++ [ab], abCnt + ab, accVd',
      by rw [lengthAppend, hFlLen]; rfl, hAbCntNextLe, hAccVdLt', hMemFlNext,
      Eq.trans (listGetOptSetNe _ _ 6 19 _ hSet6Next (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 19 _ hSet18' (by decide)) (listGetOptSetSelf _ _ _ _ hSet19')),
      Eq.trans (listGetOptSetNe _ _ 6 18 _ hSet6Next (by decide)) (listGetOptSetSelf _ _ _ _ hSet18'),
      hEvalNext⟩
  obtain ⟨lsOut, mOut, hLoopEx, hInvOut⟩ := hLoop hStep
  obtain ⟨hOkOut, hPgOut, hPreOut, hPostOut, h8Out, h9Out, _, h12Out, h13Out, h14Out, h15Out, h16Out, h17Out, h32Out,
    flags, abCnt, accVd, _, hAbLeOut, hAccVdOut, hMemFlOut, h19Out, h18Out, hResEq⟩ := hInvOut
  rw [listDropLength] at hResEq
  dsimp only [evalProposalsAux] at hResEq
  have hFlEq : flags = target.1 := congrArg Prod.fst hResEq
  have hAbEq : abCnt = target.2.1 := congrArg (fun p => p.2.1) hResEq
  have hVdEq : accVd = target.2.2 := congrArg (fun p => p.2.2) hResEq
  rw [hFlEq] at hMemFlOut
  rw [hAbEq] at hAbLeOut h19Out
  rw [hVdEq] at hAccVdOut h18Out
  refine ⟨lsOut, mOut, ?_, hOkOut, hPgOut, hPreOut, hPostOut, hMemFlOut, hAbLeOut, hAccVdOut,
    h8Out, h9Out, h12Out, h13Out, h14Out, h15Out, h16Out, h17Out, h18Out, h19Out, h32Out⟩
  have hInitEx : execInstrs mod fuel { stack := [], locals := ls0, mem := mem } [.i64Const 0, .localSet 19] =
      .normal { stack := [], locals := ls19, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod fuel 19 (.i64 0) [] ls0 ls19 mem hSet19
  rw [execInstrsAppend, hInitEx]; dsimp only
  exact hLoopEx

private theorem allEdgesBoundedOfForall (nn : Nat) : ∀ (es : List (Nat × Nat)),
    (∀ u v, (u, v) ∈ es → u < nn ∧ v < nn) → allEdgesBounded nn es = true
  | [], _ => rfl
  | (u, v) :: rest, h => by
    unfold allEdgesBounded
    have hHead := h u v (.head _)
    have hTail := allEdgesBoundedOfForall nn rest (fun a b hab => h a b (.tail _ hab))
    rw [natBltTrueIff.mpr hHead.1, natBltTrueIff.mpr hHead.2, hTail]
    rfl

theorem execEvalVerdictBinBodyOk (mod : WModule) (fuel ip op : Nat)
    (req : VerdictRequest)
    (hReady : evalVerdictCallReady mod)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hReq : memHasVerdictRequest mem ip req) :
    ∃ lsOut memOut out,
      evalVerdict req = some out ∧
      execInstrs mod fuel
          { stack := [], locals := [.i32 ip, .i32 op] ++ fnEvalVerdictBin.locals.map wValDefault, mem := mem }
          wasmEvalVerdictBody =
        .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 4280 + req.rawProposals.length * 8) memPageBytes ∧
      memHasVerdictOutput memOut op out := by
  let ls0 : List WVal := [.i32 ip, .i32 op] ++ fnEvalVerdictBin.locals.map wValDefault
  have hOk0 : evalVerdictParamsOk ls0 ip op := ⟨rfl, rfl, rfl⟩
  have hOp4280 : op + 4280 ≤ memPageBytes := Nat.le_trans (Nat.le_add_right _ _) hOutEnd
  have hOp32 : op < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right op 4280) hOp4280)
  have h1080_32 : 1080 < u32Mod := ltU32OfLePage (natBleTrueIff 1080 65536 |>.mp rfl)
  have hOp1080_32 : op + 1080 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1080 4280 |>.mp rfl) op) hOp4280)
  have hAmLt : req.actionMode < u64Mod := loadU64LELt hReq.2.2.1
  have hCcLt : req.clauses.length < u64Mod := Nat.lt_of_le_of_lt hCl50 (ltU64 50 rfl)
  have hPcLe : req.rawProposals.length ≤ 1024 := hReq.2.1
  have hPcLt : req.rawProposals.length < u64Mod :=
    Nat.lt_of_le_of_lt hPcLe (natBltTrueIff.mp rfl : (1024 : Nat) < u64Mod)
  have hFuelPred : ∃ f', fuel = f' + 1 := by
    cases fuel with | zero => cases hFuel | succ f' => exact ⟨f', rfl⟩
  obtain ⟨f', hFuelSucc⟩ := hFuelPred
  obtain ⟨ls1, hGuardsEx, hOk1, h2_1, h3_1, h11_1, h12_1, h13_1, h14_1⟩ :=
    evalVerdictGuardsOk mod fuel ip op req hCl50 mem hReq hOutEnd hDisj ls0 hOk0
  obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls1 8 (.i32 (op + 1080)) (hOk1.1 ▸ (@natBltTrueIff 8 34).mp rfl)
  have hOk8 := evalVerdictParamsSetGe2 (natBleTrueIff 2 8 |>.mp rfl) hSet8 hOk1
  obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 0) (hOk8.1 ▸ (@natBltTrueIff 9 34).mp rfl)
  have hOk9 := evalVerdictParamsSetGe2 (natBleTrueIff 2 9 |>.mp rfl) hSet9 hOk8
  obtain ⟨ls32, hSet32, _⟩ := listSetSomeOfLt ls9 32 (.i64 0) (hOk9.1 ▸ (@natBltTrueIff 32 34).mp rfl)
  have hOk32 := evalVerdictParamsSetGe2 (natBleTrueIff 2 32 |>.mp rfl) hSet32 hOk9
  obtain ⟨ls15, hSet15, _⟩ := listSetSomeOfLt ls32 15 (.i64 0) (hOk32.1 ▸ (@natBltTrueIff 15 34).mp rfl)
  have hOk15 := evalVerdictParamsSetGe2 (natBleTrueIff 2 15 |>.mp rfl) hSet15 hOk32
  obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls15 16 (.i64 0) (hOk15.1 ▸ (@natBltTrueIff 16 34).mp rfl)
  have hOk16 := evalVerdictParamsSetGe2 (natBleTrueIff 2 16 |>.mp rfl) hSet16 hOk15
  obtain ⟨ls17, hSet17, _⟩ := listSetSomeOfLt ls16 17 (.i64 0) (hOk16.1 ▸ (@natBltTrueIff 17 34).mp rfl)
  have hOk17 := evalVerdictParamsSetGe2 (natBleTrueIff 2 17 |>.mp rfl) hSet17 hOk16
  obtain ⟨ls18, hSet18, _⟩ := listSetSomeOfLt ls17 18 (.i64 (initialVerdict req.actionMode)) (hOk17.1 ▸ (@natBltTrueIff 18 34).mp rfl)
  have hOk18 := evalVerdictParamsSetGe2 (natBleTrueIff 2 18 |>.mp rfl) hSet18 hOk17
  obtain ⟨ls28, hSet28, _⟩ := listSetSomeOfLt ls18 28 (.i64 5) (hOk18.1 ▸ (@natBltTrueIff 28 34).mp rfl)
  have hOk28 := evalVerdictParamsSetGe2 (natBleTrueIff 2 28 |>.mp rfl) hSet28 hOk18
  have hPres17 (k : Nat) (hk8 : k ≠ 8) (hk9 : k ≠ 9) (hk32 : k ≠ 32) (hk15 : k ≠ 15) (hk16 : k ≠ 16) (hk17 : k ≠ 17) :
      listGetOpt ls17 k = listGetOpt ls1 k := by
    rw [listGetOptSetNe _ _ 17 k _ hSet17 hk17, listGetOptSetNe _ _ 16 k _ hSet16 hk16,
      listGetOptSetNe _ _ 15 k _ hSet15 hk15, listGetOptSetNe _ _ 32 k _ hSet32 hk32,
      listGetOptSetNe _ _ 9 k _ hSet9 hk9, listGetOptSetNe _ _ 8 k _ hSet8 hk8]
  have hPres28 (k : Nat) (hk8 : k ≠ 8) (hk9 : k ≠ 9) (hk32 : k ≠ 32) (hk15 : k ≠ 15) (hk16 : k ≠ 16) (hk17 : k ≠ 17) (hk18 : k ≠ 18) (hk28 : k ≠ 28) :
      listGetOpt ls28 k = listGetOpt ls1 k := by
    rw [listGetOptSetNe _ _ 28 k _ hSet28 hk28, listGetOptSetNe _ _ 18 k _ hSet18 hk18]
    exact hPres17 k hk8 hk9 hk32 hk15 hk16 hk17
  have hTy0 : listGetOpt mod.types fnInitialVerdict.typeIdx = some tyI64_1 := by rw [hReady.1.1]; rfl
  have hCallInit : ∀ rest0 locals0 mem0,
      execInstrs mod fuel { stack := .i64 req.actionMode :: rest0, locals := locals0, mem := mem0 }
        [.call fnIdxInitialVerdict] =
        .normal { stack := .i64 (initialVerdict req.actionMode) :: rest0, locals := locals0, mem := mem0 } := by
    intro rest0 locals0 mem0
    rw [hFuelSucc]
    exact modOkCall1 hReady.2.2.2.1 hTy0 rfl rfl rfl f' req.actionMode rest0 locals0 mem0 (initialVerdict req.actionMode)
      (execInitialVerdictBody mod f' req.actionMode hAmLt)
  have hSetupEx : execInstrs mod fuel { stack := [], locals := ls1, mem := mem }
      [ .localGet 1, .i32Const 1080, .i32Add, .localSet 8,
        .i32Const 0, .localSet 9,
        .i64Const 0, .localSet 32,
        .i64Const 0, .localSet 15,
        .i64Const 0, .localSet 16,
        .i64Const 0, .localSet 17,
        .localGet 12, .call fnIdxInitialVerdict, .localSet 18,
        .i64Const 5, .localSet 28 ] =
      .normal { stack := [], locals := ls28, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk1.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 1080] _ _ (execI32Const mod fuel 1080 _ h1080_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel op 1080 [] ls1 mem hOp32 h1080_32 hOp1080_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 8] _ _ (execLocalSet mod fuel 8 (.i32 (op + 1080)) [] ls1 ls8 mem hSet8)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 0] _ _ (execI32Const mod fuel 0 _ u32ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 9] _ _ (execLocalSet mod fuel 9 (.i32 0) [] ls8 ls9 mem hSet9)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 32] _ _ (execLocalSet mod fuel 32 (.i64 0) [] ls9 ls32 mem hSet32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 15] _ _ (execLocalSet mod fuel 15 (.i64 0) [] ls32 ls15 mem hSet15)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 16] _ _ (execLocalSet mod fuel 16 (.i64 0) [] ls15 ls16 mem hSet16)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 17] _ _ (execLocalSet mod fuel 17 (.i64 0) [] ls16 ls17 mem hSet17)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 12] _ _ (execLocalGet mod fuel 12 _ (Eq.trans (hPres17 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h12_1))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.call fnIdxInitialVerdict] _ _ (hCallInit [] ls17 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 18] _ _ (execLocalSet mod fuel 18 (.i64 (initialVerdict req.actionMode)) [] ls17 ls18 mem hSet18)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 5] _ _ (execI64Const mod fuel 5 _ (ltU64 5 rfl))) ?_; dsimp only
    exact execLocalSet mod fuel 28 (.i64 5) [] ls18 ls28 mem hSet28
  have hFuelCl : req.clauses.length + 205 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right hCl50 205) (Nat.le_trans (natBleTrueIff 255 1027 |>.mp rfl) hFuel)
  let clRes := evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
  obtain ⟨lsCl, mCl, hClEx, hOkCl, hPgCl, hPreCl, hPostCl, hCvsCl, hCagsCl, hEdgesCl, hEs200,
      hThmLt, hTrmLt, hAccAgLt, hAccVdLt, h3_Cl, h8_Cl, h9_Cl, h11_Cl, h12_Cl, h13_Cl, h14_Cl,
      h15_Cl, h16_Cl, h17_Cl, h18_Cl, h32_Cl⟩ :=
    evalVerdictClausesLoopOk mod fuel ip op req hReady hCl50 mem hReq hOutEnd hDisj hFuelCl ls28 hPages hOk28
      ((hPres28 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2_1)
      (Eq.trans (listGetOptSetNe _ _ 28 8 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 8 _ hSet18 (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 8 _ hSet17 (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 8 _ hSet16 (by decide)) (Eq.trans (listGetOptSetNe _ _ 15 8 _ hSet15 (by decide)) (Eq.trans (listGetOptSetNe _ _ 32 8 _ hSet32 (by decide)) (Eq.trans (listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)) (listGetOptSetSelf _ _ _ _ hSet8))))))))
      (Eq.trans (listGetOptSetNe _ _ 28 9 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 9 _ hSet18 (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 9 _ hSet17 (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 9 _ hSet16 (by decide)) (Eq.trans (listGetOptSetNe _ _ 15 9 _ hSet15 (by decide)) (Eq.trans (listGetOptSetNe _ _ 32 9 _ hSet32 (by decide)) (listGetOptSetSelf _ _ _ _ hSet9)))))))
      ((hPres28 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_1)
      ((hPres28 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12_1)
      ((hPres28 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13_1)
      ((hPres28 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_1)
      (Eq.trans (listGetOptSetNe _ _ 28 15 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 15 _ hSet18 (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 15 _ hSet17 (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 15 _ hSet16 (by decide)) (listGetOptSetSelf _ _ _ _ hSet15)))))
      (Eq.trans (listGetOptSetNe _ _ 28 16 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 16 _ hSet18 (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 16 _ hSet17 (by decide)) (listGetOptSetSelf _ _ _ _ hSet16))))
      (Eq.trans (listGetOptSetNe _ _ 28 17 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 17 _ hSet18 (by decide)) (listGetOptSetSelf _ _ _ _ hSet17)))
      (Eq.trans (listGetOptSetNe _ _ 28 18 _ hSet28 (by decide)) (listGetOptSetSelf _ _ _ _ hSet18))
      (listGetOptSetSelf _ _ _ _ hSet28)
      (Eq.trans (listGetOptSetNe _ _ 28 32 _ hSet28 (by decide)) (Eq.trans (listGetOptSetNe _ _ 18 32 _ hSet18 (by decide)) (Eq.trans (listGetOptSetNe _ _ 17 32 _ hSet17 (by decide)) (Eq.trans (listGetOptSetNe _ _ 16 32 _ hSet16 (by decide)) (Eq.trans (listGetOptSetNe _ _ 15 32 _ hSet15 (by decide)) (listGetOptSetSelf _ _ _ _ hSet32))))))
  have hPCl : 1 ≤ mCl.pages := by rw [hPgCl]; exact hPages
  have hMemPsCl : memHasProposals mCl (ip + 24 + req.clauses.length * 40) req.rawProposals := by
    apply memHasProposalsOfPreserves hReq.2.2.2.2.2.2
    cases hDisj with
    | inl hL =>
      exact memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_trans hL (Nat.le_add_right op 280)) hPreCl
    | inr hR =>
      exact memPreservesRangeOfSub
        (Nat.le_trans (Nat.le_add_right (op + 4280) (req.rawProposals.length * 8))
          (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right ip 24) (Nat.le_add_right (ip + 24) (req.clauses.length * 40)))))
        hReq.1 hPostCl
  have h3_1' : listGetOpt ls28 3 = some (.i32 req.rawProposals.length) :=
    (hPres28 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_1
  have hFuelPr : req.rawProposals.length + 3 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_right hPcLe 3) hFuel
  let prRes := evalProposalsAux clRes.2.2.1 clRes.2.2.2.1 req.rawProposals [] 0 clRes.2.2.2.2.2.1
  obtain ⟨lsPr, mPr, hPrEx, hOkPr, hPgPr, hPrePr, hPostPr, hFlagsPr, hAbLePr, hAccVdPr,
      h8_Pr, h9_Pr, h12_Pr, h13_Pr, h14_Pr, h15_Pr, h16_Pr, h17_Pr, h18_Pr, h19_Pr, h32_Pr⟩ :=
    evalVerdictPropsLoopOk mod fuel ip op clRes.2.2.1 clRes.2.2.2.1 clRes.2.2.2.2.2.1 clRes.2.2.2.2.1
      req.actionMode req.clauses.length clRes.2.2.2.2.2.2.length req.rawProposals hReady hPcLe hReq.1 hOutEnd hDisj
      mCl hPCl hMemPsCl hFuelPr hThmLt hTrmLt hAccVdLt lsCl hOkCl (h3_Cl.trans h3_1') h8_Cl h9_Cl h11_Cl h12_Cl h13_Cl h14_Cl h15_Cl h16_Cl h17_Cl h18_Cl h32_Cl
  have hPPr : 1 ≤ mPr.pages := by rw [hPgPr]; exact hPCl
  -- Transport clause outputs & derived edges through proposal loop
  have hCvsPr : memHasU64Array mPr (op + 280) clRes.1 := by
    apply memHasU64ArrayOfPreserves hCvsCl
    exact memPreservesRangeOfSub (Nat.zero_le _)
      (by rw [Nat.add_assoc op 280 _]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (show clRes.1.length ≤ 50 from by
        have hEq : clRes.1.length = req.clauses.length := by
          have : ∀ idx cs cvs cags thm trm accAg accVd es,
            (evalClausesAux req.actionMode idx cs cvs cags thm trm accAg accVd es).1.length = cvs.length + cs.length := by
            intro idx cs; induction cs generalizing idx with
            | nil => intro _ _ _ _ _ _ _; exact (Nat.add_zero _).symm
            | cons c cs ih =>
              intro cvs cags thm trm accAg accVd es
              unfold evalClausesAux
              rw [ih _ _ _ _ _ _ _ _, lengthAppend, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 cs.length]; rfl
          rw [this 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []]; exact Nat.zero_add _
        rw [hEq]; exact hCl50)) 280) (natBleTrueIff 680 4280 |>.mp rfl)) op) hPrePr
  have hCagsPr : memHasU64Array mPr (op + 680) clRes.2.1 := by
    apply memHasU64ArrayOfPreserves hCagsCl
    exact memPreservesRangeOfSub (Nat.zero_le _)
      (by rw [Nat.add_assoc op 680 _]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (show clRes.2.1.length ≤ 50 from by
        have hEq : clRes.2.1.length = req.clauses.length := by
          have : ∀ idx cs cvs cags thm trm accAg accVd es,
            (evalClausesAux req.actionMode idx cs cvs cags thm trm accAg accVd es).2.1.length = cags.length + cs.length := by
            intro idx cs; induction cs generalizing idx with
            | nil => intro _ _ _ _ _ _ _; exact (Nat.add_zero _).symm
            | cons c cs ih =>
              intro cvs cags thm trm accAg accVd es
              unfold evalClausesAux
              rw [ih _ _ _ _ _ _ _ _, lengthAppend, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 cs.length]; rfl
          rw [this 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []]; exact Nat.zero_add _
        rw [hEq]; exact hCl50)) 680) (natBleTrueIff 1080 4280 |>.mp rfl)) op) hPrePr
  have hEdgesPr : memHasEdges mPr (op + 1080) clRes.2.2.2.2.2.2 :=
    memHasEdgesOfPreserves hEdgesCl (memPreservesRangeOfSub (Nat.zero_le _)
      (by rw [Nat.add_assoc op 1080 _]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 16 hEs200) 1080) (Nat.le_refl 4280)) op) hPrePr)
  -- Now 4 cuts + 7 header stores
  let numNodes := nodeClauseBase + req.clauses.length
  have hNn64 : numNodes ≤ 64 := Nat.le_trans (Nat.add_le_add_left hCl50 5) (natBleTrueIff 55 64 |>.mp rfl)
  have hNnLt : numNodes < u64Mod := Nat.lt_of_le_of_lt hNn64 (ltU64 64 rfl)
  have h2Lt : nodeBoundaryAnchor < numNodes := Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl) (Nat.le_add_right 5 _)
  have h3Lt : nodeTaintedSink < numNodes := Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl) (Nat.le_add_right 5 _)
  obtain ⟨outTmp, hOutTmp⟩ := evalVerdict_le_50_some req hCl50
  have hEdgesBnd : allEdgesBounded numNodes clRes.2.2.2.2.2.2 = true := by
    apply allEdgesBoundedOfForall
    have hUnp := evalVerdict_unpack hOutTmp
    have hBnd := evalVerdict_edges_bound hOutTmp
    rw [hUnp.2.2.2.1] at hBnd
    exact hBnd
  have hEdgesEnd : (op + 1080) + clRes.2.2.2.2.2.2.length * 16 ≤ memPageBytes :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right 16 hEs200) 1080) op) hOp4280
  have hFuelCut : 2 * clRes.2.2.2.2.2.2.length + 68 ≤ f' := by
    have h1 : 2 * clRes.2.2.2.2.2.2.length + 68 ≤ 468 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hEs200) 68
    have h2 : 469 ≤ f' + 1 := Nat.le_trans (natBleTrueIff 469 1027 |>.mp rfl) (hFuelSucc ▸ hFuel)
    exact Nat.le_trans h1 (Nat.le_of_succ_le_succ h2)
  have hTyCut : listGetOpt mod.types fnEvalCutBitmask.typeIdx = some tyEvalCutBitmask := by rw [hReady.1.1]; rfl
  have h56_32 : 56 < u32Mod := ltU32OfLePage (natBleTrueIff 56 65536 |>.mp rfl)
  have h112_32 : 112 < u32Mod := ltU32OfLePage (natBleTrueIff 112 65536 |>.mp rfl)
  have h168_32 : 168 < u32Mod := ltU32OfLePage (natBleTrueIff 168 65536 |>.mp rfl)
  have h224_32 : 224 < u32Mod := ltU32OfLePage (natBleTrueIff 224 65536 |>.mp rfl)
  have hOp56_32 : op + 56 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 56 4280 |>.mp rfl) op) hOp4280)
  have hOp112_32 : op + 112 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 112 4280 |>.mp rfl) op) hOp4280)
  have hOp168_32 : op + 168 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 168 4280 |>.mp rfl) op) hOp4280)
  have hOp224_32 : op + 224 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 224 4280 |>.mp rfl) op) hOp4280)
  have hOp56End : op + 56 + 56 ≤ memPageBytes := Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 112 4280 |>.mp rfl) op) hOp4280
  have hOp112End : op + 112 + 56 ≤ memPageBytes := Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 168 4280 |>.mp rfl) op) hOp4280
  have hOp168End : op + 168 + 56 ≤ memPageBytes := Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 224 4280 |>.mp rfl) op) hOp4280
  have hOp224End : op + 224 + 56 ≤ memPageBytes := Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 280 4280 |>.mp rfl) op) hOp4280
  obtain ⟨ls33, hSet33, hLen33⟩ := listSetSomeOfLt lsPr 33 (.i64 numNodes) (hOkPr.1 ▸ (@natBltTrueIff 33 34).mp rfl)
  have hOk33 := evalVerdictParamsSetGe2 (natBleTrueIff 2 33 |>.mp rfl) hSet33 hOkPr
  have hPres33 (k : Nat) (hk : k ≠ 33) : listGetOpt ls33 k = listGetOpt lsPr k := listGetOptSetNe _ _ 33 k _ hSet33 hk
  obtain ⟨_, mC1, cutTb, hTbEq, hExC1, hPgC1, hPreC1, hPostC1, hHasTb⟩ :=
    execEvalCutBodyOk mod f' numNodes 1 nodeBoundaryAnchor (op + 1080) (op + 56) clRes.2.2.2.2.2.2
      hReady.1 hNn64 h2Lt (ltU64 1 rfl) hEdgesBnd hEdgesEnd hOp56End
      (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 112 1080 |>.mp rfl) op))
      hFuelCut mPr hPPr hEdgesPr
  have hPC1 : 1 ≤ mC1.pages := by rw [hPgC1]; exact hPPr
  have hEdgesC1 : memHasEdges mC1 (op + 1080) clRes.2.2.2.2.2.2 :=
    memHasEdgesOfPreserves hEdgesPr (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 112 1080 |>.mp rfl) op |> fun h => by rw [Nat.add_assoc]; exact h)
      (Nat.le_trans hEdgesEnd (Nat.le_refl _)) hPostC1)
  obtain ⟨_, mC2, cutPw, hPwEq, hExC2, hPgC2, hPreC2, hPostC2, hHasPw⟩ :=
    execEvalCutBodyOk mod f' numNodes 2 nodeBoundaryAnchor (op + 1080) (op + 112) clRes.2.2.2.2.2.2
      hReady.1 hNn64 h2Lt (ltU64 2 rfl) hEdgesBnd hEdgesEnd hOp112End
      (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 168 1080 |>.mp rfl) op))
      hFuelCut mC1 hPC1 hEdgesC1
  have hPC2 : 1 ≤ mC2.pages := by rw [hPgC2]; exact hPC1
  have hEdgesC2 : memHasEdges mC2 (op + 1080) clRes.2.2.2.2.2.2 :=
    memHasEdgesOfPreserves hEdgesC1 (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 168 1080 |>.mp rfl) op |> fun h => by rw [Nat.add_assoc]; exact h)
      (Nat.le_trans hEdgesEnd (Nat.le_refl _)) hPostC2)
  obtain ⟨_, mC3, cutHard, hHcEq, hExC3, hPgC3, hPreC3, hPostC3, hHasHc⟩ :=
    execEvalCutBodyOk mod f' numNodes 3 nodeBoundaryAnchor (op + 1080) (op + 168) clRes.2.2.2.2.2.2
      hReady.1 hNn64 h2Lt (ltU64 3 rfl) hEdgesBnd hEdgesEnd hOp168End
      (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 224 1080 |>.mp rfl) op))
      hFuelCut mC2 hPC2 hEdgesC2
  have hPC3 : 1 ≤ mC3.pages := by rw [hPgC3]; exact hPC2
  have hEdgesC3 : memHasEdges mC3 (op + 1080) clRes.2.2.2.2.2.2 :=
    memHasEdgesOfPreserves hEdgesC2 (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 224 1080 |>.mp rfl) op |> fun h => by rw [Nat.add_assoc]; exact h)
      (Nat.le_trans hEdgesEnd (Nat.le_refl _)) hPostC3)
  obtain ⟨_, mC4, cutTw, hTwEq, hExC4, hPgC4, hPreC4, hPostC4, hHasTw⟩ :=
    execEvalCutBodyOk mod f' numNodes 1 nodeTaintedSink (op + 1080) (op + 224) clRes.2.2.2.2.2.2
      hReady.1 hNn64 h3Lt (ltU64 1 rfl) hEdgesBnd hEdgesEnd hOp224End
      (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 280 1080 |>.mp rfl) op))
      hFuelCut mC3 hPC3 hEdgesC3
  have hPC4 : 1 ≤ mC4.pages := by rw [hPgC4]; exact hPC3
  -- 7 header stores starting at op+0
  have hSto0B : op + 8 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 4280 |>.mp rfl) op) hOp4280
  have hSto8B : op + 16 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 16 4280 |>.mp rfl) op) hOp4280
  have hSto16B : op + 24 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 24 4280 |>.mp rfl) op) hOp4280
  have hSto24B : op + 32 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 32 4280 |>.mp rfl) op) hOp4280
  have hSto32B : op + 40 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 40 4280 |>.mp rfl) op) hOp4280
  have hSto40B : op + 48 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 48 4280 |>.mp rfl) op) hOp4280
  have hSto48B : op + 56 ≤ memPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 56 4280 |>.mp rfl) op) hOp4280
  have hAbCntLt : prRes.2.1 < u64Mod := Nat.lt_of_le_of_lt (Nat.le_trans hAbLePr hPcLe) (natBltTrueIff.mp rfl : (1024 : Nat) < u64Mod)
  have hEsLenLt : clRes.2.2.2.2.2.2.length < u64Mod := Nat.lt_of_le_of_lt hEs200 (ltU64 200 rfl)
  obtain ⟨mH0, hStH0, hPgH0, _, hPreH0, hPostH0⟩ := storeU64LEMemory hPC4 (addr := op + 0) (by rw [Nat.add_assoc]; exact hSto0B) (val := req.clauses.length)
  have hPH0 : 1 ≤ mH0.pages := by rw [hPgH0]; exact hPC4
  obtain ⟨mH1, hStH1, hPgH1, _, hPreH1, hPostH1⟩ := storeU64LEMemory hPH0 (addr := op + 8) (by rw [Nat.add_assoc]; exact hSto8B) (val := clRes.2.2.1)
  have hPH1 : 1 ≤ mH1.pages := by rw [hPgH1]; exact hPH0
  obtain ⟨mH2, hStH2, hPgH2, _, hPreH2, hPostH2⟩ := storeU64LEMemory hPH1 (addr := op + 16) (by rw [Nat.add_assoc]; exact hSto16B) (val := clRes.2.2.2.1)
  have hPH2 : 1 ≤ mH2.pages := by rw [hPgH2]; exact hPH1
  obtain ⟨mH3, hStH3, hPgH3, _, hPreH3, hPostH3⟩ := storeU64LEMemory hPH2 (addr := op + 24) (by rw [Nat.add_assoc]; exact hSto24B) (val := prRes.2.1)
  have hPH3 : 1 ≤ mH3.pages := by rw [hPgH3]; exact hPH2
  obtain ⟨mH4, hStH4, hPgH4, _, hPreH4, hPostH4⟩ := storeU64LEMemory hPH3 (addr := op + 32) (by rw [Nat.add_assoc]; exact hSto32B) (val := prRes.2.2)
  have hPH4 : 1 ≤ mH4.pages := by rw [hPgH4]; exact hPH3
  obtain ⟨mH5, hStH5, hPgH5, _, hPreH5, hPostH5⟩ := storeU64LEMemory hPH4 (addr := op + 40) (by rw [Nat.add_assoc]; exact hSto40B) (val := clRes.2.2.2.2.1)
  have hPH5 : 1 ≤ mH5.pages := by rw [hPgH5]; exact hPH4
  obtain ⟨mH6, hStH6, hPgH6, _, hPreH6, hPostH6⟩ := storeU64LEMemory hPH5 (addr := op + 48) (by rw [Nat.add_assoc]; exact hSto48B) (val := clRes.2.2.2.2.2.2.length)
  have hNotOv : Nat.blt maxClauseSlots req.clauses.length = false := by
    cases hB : Nat.blt maxClauseSlots req.clauses.length with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hCl50)
  let out : VerdictOutput := {
    clauseCount := req.clauses.length
    clauseVerdicts := clRes.1
    clauseAirgaps := clRes.2.1
    derivedHitMask := clRes.2.2.1
    derivedRefutedMask := clRes.2.2.2.1
    proposalAbstainFlags := prRes.1
    derivedAbstentionCount := prRes.2.1
    derivedVerdictCode := prRes.2.2
    derivedAirgapCode := clRes.2.2.2.2.1
    derivedEdges := clRes.2.2.2.2.2.2
    taintedBoundary := cutTb
    protectedWrite := cutPw
    hardCombined := cutHard
    taintedWrite := cutTw
  }
  have hEvalEq : evalVerdict req = some out := by
    unfold evalVerdict; rw [hNotOv]; dsimp only [cond]
    rw [hTbEq, hPwEq, hHcEq, hTwEq]
  have hCutsEx : execInstrs mod fuel { stack := [], locals := lsPr, mem := mPr } wasmEvalVerdictCutsAndOut =
      .normal { stack := [.i64 1], locals := ls33, mem := mH6 } := by
    unfold wasmEvalVerdictCutsAndOut
    rw [hFuelSucc]
    have hCallCut1 : execInstrs mod (f' + 1)
        { stack := .i32 (op + 56) :: .i32 clRes.2.2.2.2.2.2.length :: .i32 (op + 1080) :: .i64 2 :: .i64 1 :: .i64 numNodes :: [],
          locals := ls33, mem := mPr } [.call fnIdxEvalCutBitmask] =
        .normal { stack := [.i64 1], locals := ls33, mem := mC1 } :=
      modOkCall6EvalCut hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTyCut rfl rfl f' numNodes 1 2 (op + 1080) clRes.2.2.2.2.2.2.length (op + 56)
        [] ls33 mPr mC1 1 ⟨_, hExC1⟩
    have hCallCut2 : execInstrs mod (f' + 1)
        { stack := .i32 (op + 112) :: .i32 clRes.2.2.2.2.2.2.length :: .i32 (op + 1080) :: .i64 2 :: .i64 2 :: .i64 numNodes :: [],
          locals := ls33, mem := mC1 } [.call fnIdxEvalCutBitmask] =
        .normal { stack := [.i64 1], locals := ls33, mem := mC2 } :=
      modOkCall6EvalCut hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTyCut rfl rfl f' numNodes 2 2 (op + 1080) clRes.2.2.2.2.2.2.length (op + 112)
        [] ls33 mC1 mC2 1 ⟨_, hExC2⟩
    have hCallCut3 : execInstrs mod (f' + 1)
        { stack := .i32 (op + 168) :: .i32 clRes.2.2.2.2.2.2.length :: .i32 (op + 1080) :: .i64 2 :: .i64 3 :: .i64 numNodes :: [],
          locals := ls33, mem := mC2 } [.call fnIdxEvalCutBitmask] =
        .normal { stack := [.i64 1], locals := ls33, mem := mC3 } :=
      modOkCall6EvalCut hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTyCut rfl rfl f' numNodes 3 2 (op + 1080) clRes.2.2.2.2.2.2.length (op + 168)
        [] ls33 mC2 mC3 1 ⟨_, hExC3⟩
    have hCallCut4 : execInstrs mod (f' + 1)
        { stack := .i32 (op + 224) :: .i32 clRes.2.2.2.2.2.2.length :: .i32 (op + 1080) :: .i64 3 :: .i64 1 :: .i64 numNodes :: [],
          locals := ls33, mem := mC3 } [.call fnIdxEvalCutBitmask] =
        .normal { stack := [.i64 1], locals := ls33, mem := mC4 } :=
      modOkCall6EvalCut hReady.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hTyCut rfl rfl f' numNodes 1 3 (op + 1080) clRes.2.2.2.2.2.2.length (op + 224)
        [] ls33 mC3 mC4 1 ⟨_, hExC4⟩
    have h1_33 : listGetOpt ls33 1 = some (.i32 op) := hOk33.2.2
    have h8_33 : listGetOpt ls33 8 = some (.i32 (op + 1080)) := (hPres33 8 (by decide)).trans h8_Pr
    have h9_33 : listGetOpt ls33 9 = some (.i32 clRes.2.2.2.2.2.2.length) := (hPres33 9 (by decide)).trans h9_Pr
    have h33_33 : listGetOpt ls33 33 = some (.i64 numNodes) := listGetOptSetSelf _ _ _ _ hSet33
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 5] _ _ (execI64Const mod (f' + 1) 5 _ (ltU64 5 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 13] _ _ (execLocalGet mod (f' + 1) 13 _ h13_Pr)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Add] _ _ (execI64Add mod (f' + 1) 5 req.clauses.length [] lsPr mPr (ltU64 5 rfl) hCcLt hNnLt)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localSet 33] _ _ (execLocalSet mod (f' + 1) 33 (.i64 numNodes) [] lsPr ls33 mPr hSet33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 33] _ _ (execLocalGet mod (f' + 1) 33 _ h33_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 2] _ _ (execI64Const mod (f' + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ h8_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ h9_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Const 56] _ _ (execI32Const mod (f' + 1) 56 _ h56_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Add] _ _ (execI32Add mod (f' + 1) op 56 _ ls33 mPr hOp32 h56_32 hOp56_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalCutBitmask] _ _ hCallCut1) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.drop] _ _ (execDrop mod (f' + 1) (.i64 1) [] ls33 mC1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 33] _ _ (execLocalGet mod (f' + 1) 33 _ h33_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 2] _ _ (execI64Const mod (f' + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 2] _ _ (execI64Const mod (f' + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ h8_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ h9_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Const 112] _ _ (execI32Const mod (f' + 1) 112 _ h112_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Add] _ _ (execI32Add mod (f' + 1) op 112 _ ls33 mC1 hOp32 h112_32 hOp112_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalCutBitmask] _ _ hCallCut2) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.drop] _ _ (execDrop mod (f' + 1) (.i64 1) [] ls33 mC2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 33] _ _ (execLocalGet mod (f' + 1) 33 _ h33_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 3] _ _ (execI64Const mod (f' + 1) 3 _ (ltU64 3 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 2] _ _ (execI64Const mod (f' + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ h8_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ h9_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Const 168] _ _ (execI32Const mod (f' + 1) 168 _ h168_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Add] _ _ (execI32Add mod (f' + 1) op 168 _ ls33 mC2 hOp32 h168_32 hOp168_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalCutBitmask] _ _ hCallCut3) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.drop] _ _ (execDrop mod (f' + 1) (.i64 1) [] ls33 mC3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 33] _ _ (execLocalGet mod (f' + 1) 33 _ h33_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 1] _ _ (execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Const 3] _ _ (execI64Const mod (f' + 1) 3 _ (ltU64 3 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 8] _ _ (execLocalGet mod (f' + 1) 8 _ h8_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 9] _ _ (execLocalGet mod (f' + 1) 9 _ h9_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Const 224] _ _ (execI32Const mod (f' + 1) 224 _ h224_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i32Add] _ _ (execI32Add mod (f' + 1) op 224 _ ls33 mC3 hOp32 h224_32 hOp224_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.call fnIdxEvalCutBitmask] _ _ hCallCut4) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.drop] _ _ (execDrop mod (f' + 1) (.i64 1) [] ls33 mC4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 13] _ _ (execLocalGet mod (f' + 1) 13 _ ((hPres33 13 (by decide)).trans h13_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 0] _ _ (execI64Store mod (f' + 1) 0 op req.clauses.length [] ls33 mC4 mH0 hOp32 hCcLt hStH0)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 15] _ _ (execLocalGet mod (f' + 1) 15 _ ((hPres33 15 (by decide)).trans h15_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 8] _ _ (execI64Store mod (f' + 1) 8 op clRes.2.2.1 [] ls33 mH0 mH1 hOp32 hThmLt hStH1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 16] _ _ (execLocalGet mod (f' + 1) 16 _ ((hPres33 16 (by decide)).trans h16_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 16] _ _ (execI64Store mod (f' + 1) 16 op clRes.2.2.2.1 [] ls33 mH1 mH2 hOp32 hTrmLt hStH2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 19] _ _ (execLocalGet mod (f' + 1) 19 _ ((hPres33 19 (by decide)).trans h19_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 24] _ _ (execI64Store mod (f' + 1) 24 op prRes.2.1 [] ls33 mH2 mH3 hOp32 hAbCntLt hStH3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 18] _ _ (execLocalGet mod (f' + 1) 18 _ ((hPres33 18 (by decide)).trans h18_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 32] _ _ (execI64Store mod (f' + 1) 32 op prRes.2.2 [] ls33 mH3 mH4 hOp32 hAccVdPr hStH4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 17] _ _ (execLocalGet mod (f' + 1) 17 _ ((hPres33 17 (by decide)).trans h17_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 40] _ _ (execI64Store mod (f' + 1) 40 op clRes.2.2.2.2.1 [] ls33 mH4 mH5 hOp32 hAccAgLt hStH5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 1] _ _ (execLocalGet mod (f' + 1) 1 _ h1_33)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.localGet 32] _ _ (execLocalGet mod (f' + 1) 32 _ ((hPres33 32 (by decide)).trans h32_Pr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f' + 1) _ [.i64Store 48] _ _ (execI64Store mod (f' + 1) 48 op clRes.2.2.2.2.2.2.length [] ls33 mH5 mH6 hOp32 hEsLenLt hStH6)) ?_; dsimp only
    exact execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl)
  -- Assemble full body execution & memory output facts
  have hBodyEx : execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmEvalVerdictBody =
      .normal { stack := [.i64 1], locals := ls33, mem := mH6 } := by
    rw [wasmEvalVerdictBodySplit]
    rw [execInstrsAppend, hGuardsEx]; dsimp only
    rw [execInstrsAppend, hSetupEx]; dsimp only
    rw [execInstrsAppend, hClEx]; dsimp only
    rw [execInstrsAppend, hPrEx]; dsimp only
    exact hCutsEx
  -- Preservation proofs for mH6
  have hPreCuts0 : memPreservesRange mPr mC4 0 (op + 56) :=
    memPreservesRangeTrans hPreC1 (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 56 112 |>.mp rfl) op) hPreC2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 56 168 |>.mp rfl) op) hPreC3)
        (memPreservesRangeOfSub (Nat.zero_le _) (Nat.add_le_add_left (natBleTrueIff 56 224 |>.mp rfl) op) hPreC4)))
  have hPostCuts280 : memPreservesRange mPr mC4 (op + 280) memPageBytes :=
    memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 112 280 |>.mp rfl) op) (Nat.le_refl _) hPostC1)
      (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 168 280 |>.mp rfl) op) (Nat.le_refl _) hPostC2)
        (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 224 280 |>.mp rfl) op) (Nat.le_refl _) hPostC3)
          (by rw [Nat.add_assoc] at hPostC4; exact hPostC4)))
  have hPreHead0 : memPreservesRange mC4 mH6 0 op :=
    memPreservesRangeTrans hPreH0 (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 8) hPreH1)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 16) hPreH2)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 24) hPreH3)
          (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 32) hPreH4)
            (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 40) hPreH5)
              (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 48) hPreH6))))))
  have hPostHead56 : memPreservesRange mC4 mH6 (op + 56) memPageBytes :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 8 56 |>.mp rfl) op) (Nat.le_refl _) hPostH0)
      (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 16 56 |>.mp rfl) op) (Nat.le_refl _) hPostH1)
        (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 24 56 |>.mp rfl) op) (Nat.le_refl _) hPostH2)
          (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 32 56 |>.mp rfl) op) (Nat.le_refl _) hPostH3)
            (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 40 56 |>.mp rfl) op) (Nat.le_refl _) hPostH4)
              (memPreservesRangeTrans (memPreservesRangeOfSub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 48 56 |>.mp rfl) op) (Nat.le_refl _) hPostH5)
                (by rw [Nat.add_assoc] at hPostH6; exact hPostH6))))))
  have hMemPreOut : memPreservesRange mem mH6 0 op :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 280) hPreCl)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 4280) hPrePr)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_add_right op 56) hPreCuts0) hPreHead0))
  have hMemPostOut : memPreservesRange mem mH6 (op + 4280 + req.rawProposals.length * 8) memPageBytes :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_add_right _ _) (Nat.le_refl _) hPostCl)
      (memPreservesRangeTrans hPostPr
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 280 4280 |>.mp rfl) op) (Nat.le_add_right _ _)) (Nat.le_refl _) hPostCuts280)
          (memPreservesRangeOfSub (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 56 4280 |>.mp rfl) op) (Nat.le_add_right _ _)) (Nat.le_refl _) hPostHead56)))
  -- Header word reads
  have hLoadH (k : Nat) (mA mB : WMem) (val : Nat) (hVal : val < u64Mod)
      (hSt : storeU64LE mA (op + k) val = some mB)
      (hLater : memPreservesRange mB mH6 (op + k) (op + k + 8)) :
      loadU64LE mH6 (op + k) = some val := by
    have hL := loadU64LEStoreU64LESelf hSt
    rw [i64MaskId hVal] at hL
    exact Eq.trans (hLater _ (Nat.le_refl _) (Nat.le_refl _)) hL
  have hPresH0_H6 : memPreservesRange mH0 mH6 (op + 0) (op + 0 + 8) :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (Nat.le_refl _) hPreH1)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) op) hPreH2)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) op) hPreH3)
          (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) op) hPreH4)
            (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 8 40 |>.mp rfl) op) hPreH5)
              (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 8 48 |>.mp rfl) op) hPreH6)))))
  have hPresH1_H6 : memPreservesRange mH1 mH6 (op + 8) (op + 8 + 8) :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreH2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) op) hPreH3)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) op) hPreH4)
          (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 16 40 |>.mp rfl) op) hPreH5)
            (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 16 48 |>.mp rfl) op) hPreH6))))
  have hPresH2_H6 : memPreservesRange mH2 mH6 (op + 16) (op + 16 + 8) :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreH3)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) op) hPreH4)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 24 40 |>.mp rfl) op) hPreH5)
          (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 24 48 |>.mp rfl) op) hPreH6)))
  have hPresH3_H6 : memPreservesRange mH3 mH6 (op + 24) (op + 24 + 8) :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreH4)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 32 40 |>.mp rfl) op) hPreH5)
        (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 32 48 |>.mp rfl) op) hPreH6))
  have hPresH4_H6 : memPreservesRange mH4 mH6 (op + 32) (op + 32 + 8) :=
    memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreH5)
      (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 40 48 |>.mp rfl) op) hPreH6)
  have hPresH5_H6 : memPreservesRange mH5 mH6 (op + 40) (op + 40 + 8) :=
    memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreH6
  have h0Out := hLoadH 0 mC4 mH0 req.clauses.length hCcLt hStH0 hPresH0_H6
  have h8Out := hLoadH 8 mH0 mH1 clRes.2.2.1 hThmLt hStH1 hPresH1_H6
  have h16Out := hLoadH 16 mH1 mH2 clRes.2.2.2.1 hTrmLt hStH2 hPresH2_H6
  have h24Out := hLoadH 24 mH2 mH3 prRes.2.1 hAbCntLt hStH3 hPresH3_H6
  have h32Out := hLoadH 32 mH3 mH4 prRes.2.2 hAccVdPr hStH4 hPresH4_H6
  have h40Out := hLoadH 40 mH4 mH5 clRes.2.2.2.2.1 hAccAgLt hStH5 hPresH5_H6
  have h48Out : loadU64LE mH6 (op + 48) = some clRes.2.2.2.2.2.2.length := by
    have hL := loadU64LEStoreU64LESelf hStH6; rw [i64MaskId hEsLenLt] at hL; exact hL
  -- CutEval reads
  have hTbC4 : memHasCutEval mC1 (op + 56) cutTb → memHasCutEval mH6 (op + 56) cutTb := fun h =>
    memHasCutEvalOfPreserves h (memPreservesRangeTrans
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreC2)
        (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 112 168 |>.mp rfl) op) hPreC3)
          (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 112 224 |>.mp rfl) op) hPreC4)))
      (memPreservesRangeOfSub (Nat.le_refl _) hOp56End hPostHead56))
  have hPwC4 : memHasCutEval mC2 (op + 112) cutPw → memHasCutEval mH6 (op + 112) cutPw := fun h =>
    memHasCutEvalOfPreserves h (memPreservesRangeTrans
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreC3)
        (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (natBleTrueIff 168 224 |>.mp rfl) op) hPreC4))
      (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 56 112 |>.mp rfl) op) hOp112End hPostHead56))
  have hHcC4 : memHasCutEval mC3 (op + 168) cutHard → memHasCutEval mH6 (op + 168) cutHard := fun h =>
    memHasCutEvalOfPreserves h (memPreservesRangeTrans
      (memPreservesRangeOfSub (Nat.zero_le _) (by rw [Nat.add_assoc]; exact Nat.le_refl _) hPreC4)
      (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 56 168 |>.mp rfl) op) hOp168End hPostHead56))
  have hTwC4 : memHasCutEval mC4 (op + 224) cutTw → memHasCutEval mH6 (op + 224) cutTw := fun h =>
    memHasCutEvalOfPreserves h (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 56 224 |>.mp rfl) op) hOp224End hPostHead56)
  have hPost280_H6 : memPreservesRange mPr mH6 (op + 280) memPageBytes :=
    memPreservesRangeTrans hPostCuts280 (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 56 280 |>.mp rfl) op) (Nat.le_refl _) hPostHead56)
  have hCvsLen50 : clRes.1.length ≤ 50 := by
    have hEq : clRes.1.length = req.clauses.length := by
      have : ∀ idx cs cvs cags thm trm accAg accVd es,
          (evalClausesAux req.actionMode idx cs cvs cags thm trm accAg accVd es).1.length = cvs.length + cs.length := by
        intro idx cs; induction cs generalizing idx with
        | nil => intro _ _ _ _ _ _ _; exact (Nat.add_zero _).symm
        | cons c cs ih => intro cvs cags thm trm accAg accVd es; unfold evalClausesAux; rw [ih _ _ _ _ _ _ _ _, lengthAppend, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 cs.length]; rfl
      rw [this 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []]; exact Nat.zero_add _
    rw [hEq]; exact hCl50
  have hCagsLen50 : clRes.2.1.length ≤ 50 := by
    have hEq : clRes.2.1.length = req.clauses.length := by
      have : ∀ idx cs cvs cags thm trm accAg accVd es,
          (evalClausesAux req.actionMode idx cs cvs cags thm trm accAg accVd es).2.1.length = cags.length + cs.length := by
        intro idx cs; induction cs generalizing idx with
        | nil => intro _ _ _ _ _ _ _; exact (Nat.add_zero _).symm
        | cons c cs ih => intro cvs cags thm trm accAg accVd es; unfold evalClausesAux; rw [ih _ _ _ _ _ _ _ _, lengthAppend, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 cs.length]; rfl
      rw [this 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []]; exact Nat.zero_add _
    rw [hEq]; exact hCl50
  have hFlagsLenEq : prRes.1.length = req.rawProposals.length := by
    have : ∀ ps flags cnt accVd, (evalProposalsAux clRes.2.2.1 clRes.2.2.2.1 ps flags cnt accVd).1.length = flags.length + ps.length := by
      intro ps; induction ps with
      | nil => intro _ _ _; exact (Nat.add_zero _).symm
      | cons p ps ih => intro flags cnt accVd; unfold evalProposalsAux; rw [ih _ _ _, lengthAppend, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 ps.length]; rfl
    rw [this req.rawProposals [] 0 clRes.2.2.2.2.2.1]; exact Nat.zero_add _
  have hCvsOut : memHasU64Array mH6 (op + 280) clRes.1 :=
    memHasU64ArrayOfPreserves hCvsPr (memPreservesRangeOfSub (Nat.le_refl _)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hCvsLen50) 280) (natBleTrueIff 680 4280 |>.mp rfl)) op) hOp4280) hPost280_H6)
  have hCagsOut : memHasU64Array mH6 (op + 680) clRes.2.1 :=
    memHasU64ArrayOfPreserves hCagsPr (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 280 680 |>.mp rfl) op)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hCagsLen50) 680) (natBleTrueIff 1080 4280 |>.mp rfl)) op) hOp4280) hPost280_H6)
  have hEdgesOut : memHasEdges mH6 (op + 1080) clRes.2.2.2.2.2.2 :=
    memHasEdgesOfPreserves hEdgesPr (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 280 1080 |>.mp rfl) op) hEdgesEnd hPost280_H6)
  have hFlagsOut : memHasU64Array mH6 (op + 4280) prRes.1 :=
    memHasU64ArrayOfPreserves hFlagsPr (memPreservesRangeOfSub (Nat.add_le_add_left (natBleTrueIff 280 4280 |>.mp rfl) op)
      (by rw [hFlagsLenEq]; exact hOutEnd) hPost280_H6)
  exact ⟨ls33, mH6, out, hEvalEq, hBodyEx,
    Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans hPgH6 hPgH5) hPgH4) hPgH3) hPgH2) hPgH1) hPgH0)
      (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans hPgC4 hPgC3) hPgC2) hPgC1) hPgPr) hPgCl),
    hMemPreOut, hMemPostOut,
    ⟨h0Out, h8Out, h16Out, h24Out, h32Out, h40Out, h48Out,
     hTbC4 hHasTb, hPwC4 hHasPw, hHcC4 hHasHc, hTwC4 hHasTw,
     hCvsOut, hCagsOut, hEdgesOut, hFlagsOut⟩⟩

/-! ## 5. Complete `WModule`, Bytecode Emission, and Structural Proofs -/

def verifiedVerdictWasmFuncs : List WFunc :=
  [ fnDominantTarget,
    fnDominantEffect,
    fnInitialVerdict,
    fnEvalAirgapCut,
    fnClauseHitMask,
    fnClauseRefutedMask,
    fnEvalClauseVerdict,
    fnCombineVerdict,
    fnCombineAirgap,
    fnCombineMask,
    fnEvalProposalAbstain,
    fnCombineProposalVerdict,
    fnClauseEdgeMask,
    fnWriteClosureStep,
    fnBackwardShieldStep,
    fnEdgeDoesNotCross,
    fnBitmapAirgapOk,
    fnCheckWireCert,
    fnEvalCutBitmask,
    fnAddUniqueEdge,
    fnEvalVerdictBin ]

def expBytesMemory : List Nat := [109, 101, 109, 111, 114, 121]
def expBytesDominantTarget : List Nat := [100, 111, 109, 105, 110, 97, 110, 116, 95, 116, 97, 114, 103, 101, 116, 95, 105, 100, 120]
def expBytesDominantEffect : List Nat := [100, 111, 109, 105, 110, 97, 110, 116, 95, 101, 102, 102, 101, 99, 116, 95, 105, 100, 120]
def expBytesInitialVerdict : List Nat := [105, 110, 105, 116, 105, 97, 108, 95, 118, 101, 114, 100, 105, 99, 116]
def expBytesEvalAirgapCut : List Nat := [101, 118, 97, 108, 95, 97, 105, 114, 103, 97, 112, 95, 99, 117, 116]
def expBytesClauseHitMask : List Nat := [99, 108, 97, 117, 115, 101, 95, 104, 105, 116, 95, 109, 97, 115, 107]
def expBytesClauseRefutedMask : List Nat := [99, 108, 97, 117, 115, 101, 95, 114, 101, 102, 117, 116, 101, 100, 95, 109, 97, 115, 107]
def expBytesEvalClauseVerdict : List Nat := [101, 118, 97, 108, 95, 99, 108, 97, 117, 115, 101, 95, 118, 101, 114, 100, 105, 99, 116]
def expBytesCombineVerdict : List Nat := [99, 111, 109, 98, 105, 110, 101, 95, 118, 101, 114, 100, 105, 99, 116]
def expBytesCombineAirgap : List Nat := [99, 111, 109, 98, 105, 110, 101, 95, 97, 105, 114, 103, 97, 112]
def expBytesCombineMask : List Nat := [99, 111, 109, 98, 105, 110, 101, 95, 109, 97, 115, 107]
def expBytesEvalProposalAbstain : List Nat := [101, 118, 97, 108, 95, 112, 114, 111, 112, 111, 115, 97, 108, 95, 97, 98, 115, 116, 97, 105, 110]
def expBytesCombineProposalVerdict : List Nat := [99, 111, 109, 98, 105, 110, 101, 95, 112, 114, 111, 112, 111, 115, 97, 108, 95, 118, 101, 114, 100, 105, 99, 116]
def expBytesClauseEdgeMask : List Nat := [99, 108, 97, 117, 115, 101, 95, 101, 100, 103, 101, 95, 109, 97, 115, 107]
def expBytesWriteClosureStep : List Nat := [119, 114, 105, 116, 101, 95, 99, 108, 111, 115, 117, 114, 101, 95, 115, 116, 101, 112]
def expBytesBackwardShieldStep : List Nat := [98, 97, 99, 107, 119, 97, 114, 100, 95, 115, 104, 105, 101, 108, 100, 95, 115, 116, 101, 112]
def expBytesEdgeDoesNotCross : List Nat := [101, 100, 103, 101, 95, 100, 111, 101, 115, 95, 110, 111, 116, 95, 99, 114, 111, 115, 115]
def expBytesBitmapAirgapOk : List Nat := [98, 105, 116, 109, 97, 112, 95, 97, 105, 114, 103, 97, 112, 95, 111, 107]
def expBytesCheckWireCert : List Nat := [99, 104, 101, 99, 107, 95, 119, 105, 114, 101, 95, 99, 101, 114, 116]
def expBytesEvalCutBitmask : List Nat := [101, 118, 97, 108, 95, 99, 117, 116, 95, 98, 105, 116, 109, 97, 115, 107]
def expBytesAddUniqueEdge : List Nat := [97, 100, 100, 95, 117, 110, 105, 113, 117, 101, 95, 101, 100, 103, 101]
def expBytesEvalVerdictBin : List Nat := [101, 118, 97, 108, 95, 118, 101, 114, 100, 105, 99, 116, 95, 98, 105, 110]

def verifiedVerdictWasmExports : List WExport :=
  [ { name := expBytesMemory, desc := .memory 0 },
    { name := expBytesDominantTarget, desc := .func fnIdxDominantTarget },
    { name := expBytesDominantEffect, desc := .func fnIdxDominantEffect },
    { name := expBytesInitialVerdict, desc := .func fnIdxInitialVerdict },
    { name := expBytesEvalAirgapCut, desc := .func fnIdxEvalAirgapCut },
    { name := expBytesClauseHitMask, desc := .func fnIdxClauseHitMask },
    { name := expBytesClauseRefutedMask, desc := .func fnIdxClauseRefutedMask },
    { name := expBytesEvalClauseVerdict, desc := .func fnIdxEvalClauseVerdict },
    { name := expBytesCombineVerdict, desc := .func fnIdxCombineVerdict },
    { name := expBytesCombineAirgap, desc := .func fnIdxCombineAirgap },
    { name := expBytesCombineMask, desc := .func fnIdxCombineMask },
    { name := expBytesEvalProposalAbstain, desc := .func fnIdxEvalProposalAbstain },
    { name := expBytesCombineProposalVerdict, desc := .func fnIdxCombineProposalVerdict },
    { name := expBytesClauseEdgeMask, desc := .func fnIdxClauseEdgeMask },
    { name := expBytesWriteClosureStep, desc := .func fnIdxWriteClosureStep },
    { name := expBytesBackwardShieldStep, desc := .func fnIdxBackwardShieldStep },
    { name := expBytesEdgeDoesNotCross, desc := .func fnIdxEdgeDoesNotCross },
    { name := expBytesBitmapAirgapOk, desc := .func fnIdxBitmapAirgapOk },
    { name := expBytesCheckWireCert, desc := .func fnIdxCheckWireCert },
    { name := expBytesEvalCutBitmask, desc := .func fnIdxEvalCutBitmask },
    { name := expBytesAddUniqueEdge, desc := .func fnIdxAddUniqueEdge },
    { name := expBytesEvalVerdictBin, desc := .func fnIdxEvalVerdictBin } ]

def verifiedVerdictWasmModule : WModule :=
  { types := wasmTypes
    funcs := verifiedVerdictWasmFuncs
    memMinPages := 1
    memMaxPages := some 1
    exports := verifiedVerdictWasmExports }

def verifiedVerdictWasmBytes : List Nat :=
  encodeModule verifiedVerdictWasmModule

private def smallBound : Nat := 1000000

private theorem smallBoundLtPow2_112 : smallBound < pow2 112 :=
  natBltTrueIff.mp rfl

private theorem ltPow2_112OfLtSmall {n : Nat} (h : n < smallBound) : n < pow2 112 :=
  Nat.lt_trans h smallBoundLtPow2_112

private theorem ltPow2_112OfBlt {n : Nat} (h : Nat.blt n smallBound = true) : n < pow2 112 :=
  ltPow2_112OfLtSmall (natBltTrueIff.mp h)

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
    | .unreachable, _ => trivial
    | .nop, _ => trivial
    | .ret, _ => trivial
    | .drop, _ => trivial
    | .select, _ => trivial
    | .i32Eqz, _ => trivial
    | .i32Eq, _ => trivial
    | .i32Ne, _ => trivial
    | .i32LtU, _ => trivial
    | .i32GtU, _ => trivial
    | .i32LeU, _ => trivial
    | .i32GeU, _ => trivial
    | .i32Add, _ => trivial
    | .i32Sub, _ => trivial
    | .i32Mul, _ => trivial
    | .i32And, _ => trivial
    | .i32Or, _ => trivial
    | .i32Xor, _ => trivial
    | .i32Shl, _ => trivial
    | .i32ShrU, _ => trivial
    | .i64Eqz, _ => trivial
    | .i64Eq, _ => trivial
    | .i64Ne, _ => trivial
    | .i64LtU, _ => trivial
    | .i64GtU, _ => trivial
    | .i64LeU, _ => trivial
    | .i64GeU, _ => trivial
    | .i64Add, _ => trivial
    | .i64Sub, _ => trivial
    | .i64Mul, _ => trivial
    | .i64DivU, _ => trivial
    | .i64RemU, _ => trivial
    | .i64And, _ => trivial
    | .i64Or, _ => trivial
    | .i64Xor, _ => trivial
    | .i64Shl, _ => trivial
    | .i64ShrU, _ => trivial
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

private def allBoolWfList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBoolWfList p xs

private theorem allBoolWfListMem {α : Type} (p : α → Bool) :
    ∀ xs : List α, allBoolWfList p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, h => nomatch h
  | y :: ys, hAll, x, hMem => by
    unfold allBoolWfList at hAll
    cases hY : p y with
    | false => rw [hY] at hAll; cases hAll
    | true =>
      rw [hY, Bool.true_and] at hAll
      cases hMem with
      | head _ => exact hY
      | tail _ hTail => exact allBoolWfListMem p ys hAll x hTail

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
    | true => dsimp only [cond]; exact Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      dsimp only [cond, List.length_cons]
      exact Nat.succ_le_succ (encodeUlebAuxLen fuel (n / 128))

private theorem encodeUlebLen (n : Nat) : (encodeUleb n).length ≤ 17 :=
  encodeUlebAuxLen 16 n

private theorem encodeSlebNonNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNonNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNonNegAux
    dsimp only
    cases natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true => dsimp only [cond]; exact Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      dsimp only [cond, List.length_cons]
      exact Nat.succ_le_succ (encodeSlebNonNegAuxLen fuel (v / 128))

private theorem encodeSlebNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNegAux
    dsimp only
    cases natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true => dsimp only [cond]; exact Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      dsimp only [cond, List.length_cons]
      exact Nat.succ_le_succ (encodeSlebNegAuxLen fuel (v / 128))

private theorem encodeSleb32Len (n : Nat) : (encodeSleb32 n).length ≤ 13 := by
  unfold encodeSleb32
  dsimp only
  cases Nat.blt (i32Mask n) i32SignThreshold with
  | true => dsimp only [cond]; exact encodeSlebNonNegAuxLen 12 _
  | false => dsimp only [cond]; exact encodeSlebNegAuxLen 12 _

private theorem encodeSleb64Len (n : Nat) : (encodeSleb64 n).length ≤ 13 := by
  unfold encodeSleb64
  dsimp only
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
        have h2 : 3 + instrsMaxBytes tb ≤ 4 + instrsMaxBytes tb + instrsMaxBytes eb :=
          Nat.le_trans (Nat.add_le_add_right (natBleTrueIff 3 4 |>.mp rfl) (instrsMaxBytes tb))
            (Nat.le_add_right _ (instrsMaxBytes eb))
        exact Nat.le_trans h1 h2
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
    | .i32Eqz => natBleTrueIff 1 20 |>.mp rfl
    | .i32Eq => natBleTrueIff 1 20 |>.mp rfl
    | .i32Ne => natBleTrueIff 1 20 |>.mp rfl
    | .i32LtU => natBleTrueIff 1 20 |>.mp rfl
    | .i32GtU => natBleTrueIff 1 20 |>.mp rfl
    | .i32LeU => natBleTrueIff 1 20 |>.mp rfl
    | .i32GeU => natBleTrueIff 1 20 |>.mp rfl
    | .i64Eqz => natBleTrueIff 1 20 |>.mp rfl
    | .i64Eq => natBleTrueIff 1 20 |>.mp rfl
    | .i64Ne => natBleTrueIff 1 20 |>.mp rfl
    | .i64LtU => natBleTrueIff 1 20 |>.mp rfl
    | .i64GtU => natBleTrueIff 1 20 |>.mp rfl
    | .i64LeU => natBleTrueIff 1 20 |>.mp rfl
    | .i64GeU => natBleTrueIff 1 20 |>.mp rfl
    | .i32Add => natBleTrueIff 1 20 |>.mp rfl
    | .i32Sub => natBleTrueIff 1 20 |>.mp rfl
    | .i32Mul => natBleTrueIff 1 20 |>.mp rfl
    | .i32And => natBleTrueIff 1 20 |>.mp rfl
    | .i32Or => natBleTrueIff 1 20 |>.mp rfl
    | .i32Xor => natBleTrueIff 1 20 |>.mp rfl
    | .i32Shl => natBleTrueIff 1 20 |>.mp rfl
    | .i32ShrU => natBleTrueIff 1 20 |>.mp rfl
    | .i64Add => natBleTrueIff 1 20 |>.mp rfl
    | .i64Sub => natBleTrueIff 1 20 |>.mp rfl
    | .i64Mul => natBleTrueIff 1 20 |>.mp rfl
    | .i64DivU => natBleTrueIff 1 20 |>.mp rfl
    | .i64RemU => natBleTrueIff 1 20 |>.mp rfl
    | .i64And => natBleTrueIff 1 20 |>.mp rfl
    | .i64Or => natBleTrueIff 1 20 |>.mp rfl
    | .i64Xor => natBleTrueIff 1 20 |>.mp rfl
    | .i64Shl => natBleTrueIff 1 20 |>.mp rfl
    | .i64ShrU => natBleTrueIff 1 20 |>.mp rfl
    | .i32WrapI64 => natBleTrueIff 1 20 |>.mp rfl

  private theorem encodeInstrsLen : ∀ xs : List WInstr, (encodeInstrs xs).length ≤ instrsMaxBytes xs
    | [] => Nat.le_refl 0
    | i :: rest => by
      unfold encodeInstrs instrsMaxBytes
      rw [lengthAppend]
      exact Nat.add_le_add (encodeInstrLen i) (encodeInstrsLen rest)
end

private def funcWfBool (fn : WFunc) : Bool :=
  Nat.blt fn.typeIdx smallBound &&
  Nat.blt fn.locals.length smallBound &&
  Nat.blt ((encodeLocals fn.locals).length + instrsMaxBytes fn.body + 1) smallBound &&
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
      cases h3 : Nat.blt ((encodeLocals fn.locals).length + instrsMaxBytes fn.body + 1) smallBound with
      | false => rw [h3] at h; cases h
      | true =>
        rw [h3, Bool.true_and] at h
        have hBody : (encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]).length ≤
            (encodeLocals fn.locals).length + instrsMaxBytes fn.body + 1 := by
          rw [lengthAppend, lengthAppend, List.length_singleton]
          exact Nat.add_le_add_right (Nat.add_le_add_left (encodeInstrsLen fn.body) _) 1
        exact ⟨ltPow2_112OfBlt h1, ltPow2_112OfBlt h2,
          Nat.lt_of_le_of_lt hBody (ltPow2_112OfBlt h3), instrListWfOfBool fn.body h⟩

private def exportWfBool (e : WExport) : Bool :=
  Nat.blt e.name.length smallBound &&
  allBoolWfList (fun b => Nat.blt b 256) e.name &&
  match e.desc with
  | .func idx => Nat.blt idx smallBound
  | .memory idx => Nat.blt idx smallBound

private theorem exportWfOfBool (e : WExport) (h : exportWfBool e = true) : exportWf e := by
  unfold exportWfBool at h
  cases h1 : Nat.blt e.name.length smallBound with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1, Bool.true_and] at h
    cases h2 : allBoolWfList (fun b => Nat.blt b 256) e.name with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, Bool.true_and] at h
      refine ⟨ltPow2_112OfBlt h1, fun b hb => natBltTrueIff.mp (allBoolWfListMem _ e.name h2 b hb), ?_⟩
      cases hD : e.desc with
      | func idx => rw [hD] at h; exact ltPow2_112OfBlt h
      | memory idx => rw [hD] at h; exact ltPow2_112OfBlt h

private def moduleWfBool (m : WModule) : Bool :=
  Nat.blt m.types.length smallBound &&
  Nat.blt m.funcs.length smallBound &&
  Nat.blt m.memMinPages smallBound &&
  (match m.memMaxPages with | none => true | some mx => Nat.blt mx smallBound) &&
  Nat.blt m.exports.length smallBound &&
  Nat.blt (encodeVec encodeFuncType m.types).length smallBound &&
  Nat.blt (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length smallBound &&
  Nat.blt (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length smallBound &&
  Nat.blt (encodeVec encodeExport m.exports).length smallBound &&
  Nat.blt (encodeVec encodeFuncBody m.funcs).length smallBound &&
  allBoolWfList funcTypeWfBool m.types &&
  allBoolWfList funcWfBool m.funcs &&
  allBoolWfList exportWfBool m.exports

private theorem boolAndTrueLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => cases h

private theorem boolAndTrueRight {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => cases h

private theorem moduleWfOfBool (m : WModule) (h : moduleWfBool m = true) : moduleWf m := by
  unfold moduleWfBool at h
  have h1 := boolAndTrueLeft h; have r1 := boolAndTrueRight h
  have h2 := boolAndTrueLeft h1; have r2 := boolAndTrueRight h1
  have h3 := boolAndTrueLeft h2; have r3 := boolAndTrueRight h2
  have h4 := boolAndTrueLeft h3; have r4 := boolAndTrueRight h3
  have h5 := boolAndTrueLeft h4; have r5 := boolAndTrueRight h4
  have h6 := boolAndTrueLeft h5; have r6 := boolAndTrueRight h5
  have h7 := boolAndTrueLeft h6; have r7 := boolAndTrueRight h6
  have h8 := boolAndTrueLeft h7; have r8 := boolAndTrueRight h7
  have h9 := boolAndTrueLeft h8; have r9 := boolAndTrueRight h8
  have h10 := boolAndTrueLeft h9; have r10 := boolAndTrueRight h9
  have h11 := boolAndTrueLeft h10; have r11 := boolAndTrueRight h10
  have h12 := boolAndTrueLeft h11; have r12 := boolAndTrueRight h11
  refine ⟨ltPow2_112OfBlt h12, ltPow2_112OfBlt r12, ltPow2_112OfBlt r11, ?_, ltPow2_112OfBlt r9,
    ltPow2_112OfBlt r8, ltPow2_112OfBlt r7, ltPow2_112OfBlt r6, ltPow2_112OfBlt r5, ltPow2_112OfBlt r4,
    fun ft hft => funcTypeWfOfBool ft (allBoolWfListMem _ m.types r3 ft hft),
    fun fn hfn => funcWfOfBool fn (allBoolWfListMem _ m.funcs r2 fn hfn),
    fun e he => exportWfOfBool e (allBoolWfListMem _ m.exports r1 e he)⟩
  cases hM : m.memMaxPages with
  | none => trivial
  | some mx => rw [hM] at r10; exact ltPow2_112OfBlt r10

set_option maxRecDepth 16384 in
theorem verifiedVerdictWasmModuleWf : moduleWf verifiedVerdictWasmModule :=
  moduleWfOfBool verifiedVerdictWasmModule rfl

theorem verifiedVerdictWasm_zero_imports :
    ∃ ids, decodeModuleSections verifiedVerdictWasmBytes = some ids ∧ ¬ (2 ∈ ids) :=
  (encodeModuleZeroFloatAndNoImports verifiedVerdictWasmModule verifiedVerdictWasmModuleWf).1

theorem verifiedVerdictWasm_roundtrip :
    decodeModule verifiedVerdictWasmBytes = some verifiedVerdictWasmModule :=
  (encodeModuleZeroFloatAndNoImports verifiedVerdictWasmModule verifiedVerdictWasmModuleWf).2.1

theorem verifiedVerdictWasm_zero_floats :
    scanWasmZeroFloat verifiedVerdictWasmBytes = true :=
  (encodeModuleZeroFloatAndNoImports verifiedVerdictWasmModule verifiedVerdictWasmModuleWf).2.2

/-! ## 6. Exact Universal `execModule` Refinement & End-to-End `AirGapCut` Corollaries -/

private theorem verifiedVerdictWasmCutCallReady : evalCutCallReady verifiedVerdictWasmModule :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem verifiedVerdictWasmCallReady : evalVerdictCallReady verifiedVerdictWasmModule :=
  ⟨verifiedVerdictWasmCutCallReady, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execModuleI64_1 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleI64_2 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleI64_3 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleI64_4 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i64 a3] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleI64_5 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleI64_6 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleMem7 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 a5 a6 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i32 a4, .i32 a5, .i32 a6] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i32 a4, .i32 a5, .i32 a6] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i32 a4, .i32 a5, .i32 a6] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  rw [hEx]; rfl

private theorem execModuleMem6 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModuleMem2 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

theorem verifiedVerdictWasm_refines_dominantTargetIdx (fuel t : Nat) (ht : t < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesDominantTarget [.i64 t] mem =
      .ok [.i64 (dominantTargetIdx t)] mem :=
  execModuleI64_1 rfl rfl rfl rfl rfl
    (execDominantTargetBody verifiedVerdictWasmModule fuel t ht mem)

theorem verifiedVerdictWasm_refines_dominantEffectIdx (fuel e : Nat) (he : e < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesDominantEffect [.i64 e] mem =
      .ok [.i64 (dominantEffectIdx e)] mem :=
  execModuleI64_1 rfl rfl rfl rfl rfl
    (execDominantEffectBody verifiedVerdictWasmModule fuel e he mem)

theorem verifiedVerdictWasm_refines_initialVerdict (fuel am : Nat) (ham : am < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesInitialVerdict [.i64 am] mem =
      .ok [.i64 (initialVerdict am)] mem :=
  execModuleI64_1 rfl rfl rfl rfl rfl
    (execInitialVerdictBody verifiedVerdictWasmModule fuel am ham mem)

theorem verifiedVerdictWasm_refines_evalAirgapCut (fuel t e tainted rev am : Nat)
    (hFuel : 1 ≤ fuel)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod) (ham : am < u64Mod)
    (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesEvalAirgapCut
        [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am] mem =
      .ok [.i64 (evalAirgapCut t e tainted rev am)] mem := by
  cases fuel with
  | zero => cases hFuel
  | succ f =>
    exact execModuleI64_5 rfl rfl rfl rfl rfl
      (execEvalAirgapCutBody verifiedVerdictWasmModule f rfl rfl rfl t e tainted rev am ht he htain hrev ham mem)

theorem verifiedVerdictWasm_refines_clauseHitMask (fuel t e negQ : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (hnq : negQ < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesClauseHitMask [.i64 t, .i64 e, .i64 negQ] mem =
      .ok [.i64 (clauseHitMask t e negQ)] mem :=
  execModuleI64_3 rfl rfl rfl rfl rfl
    (execClauseHitMaskBody verifiedVerdictWasmModule fuel t e negQ ht he hnq mem)

theorem verifiedVerdictWasm_refines_clauseRefutedMask (fuel t e negQ : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (hnq : negQ < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesClauseRefutedMask [.i64 t, .i64 e, .i64 negQ] mem =
      .ok [.i64 (clauseRefutedMask t e negQ)] mem :=
  execModuleI64_3 rfl rfl rfl rfl rfl
    (execClauseRefutedMaskBody verifiedVerdictWasmModule fuel t e negQ ht he hnq mem)

theorem verifiedVerdictWasm_refines_evalClauseVerdict (fuel t e tainted rev negQ am : Nat)
    (hFuel : 2 ≤ fuel)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod)
    (hnq : negQ < u64Mod) (ham : am < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesEvalClauseVerdict
        [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 negQ, .i64 am] mem =
      .ok [.i64 (evalClauseVerdict t e tainted rev negQ am)] mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
  | succ f1 =>
    cases f1 with
    | zero => exact absurd hFuel (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
    | succ f =>
      obtain ⟨_, hEx⟩ := execEvalClauseVerdictBody verifiedVerdictWasmModule f rfl rfl rfl rfl rfl rfl rfl
        t e tainted rev negQ am ht he htain hrev hnq ham mem
      exact execModuleI64_6 rfl rfl rfl rfl rfl hEx

theorem verifiedVerdictWasm_refines_combineVerdict (fuel a b : Nat)
    (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesCombineVerdict [.i64 a, .i64 b] mem =
      .ok [.i64 (combineVerdictCode a b)] mem :=
  execModuleI64_2 rfl rfl rfl rfl rfl
    (execCombineSeverityBody verifiedVerdictWasmModule fuel a b ha hb mem)

theorem verifiedVerdictWasm_refines_combineAirgap (fuel a b : Nat)
    (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesCombineAirgap [.i64 a, .i64 b] mem =
      .ok [.i64 (combineAirgapCode a b)] mem :=
  execModuleI64_2 rfl rfl rfl rfl rfl
    (execCombineSeverityBody verifiedVerdictWasmModule fuel a b ha hb mem)

theorem verifiedVerdictWasm_refines_combineMask (fuel a b : Nat)
    (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesCombineMask [.i64 a, .i64 b] mem =
      .ok [.i64 (combineMask a b)] mem :=
  execModuleI64_2 rfl rfl rfl rfl rfl
    (execCombineMaskBody verifiedVerdictWasmModule fuel a b ha hb mem)

theorem verifiedVerdictWasm_refines_evalProposalAbstain (fuel m lc thm trm : Nat)
    (hm : m < u64Mod) (hlc : lc < u64Mod) (hthm : thm < u64Mod) (htrm : trm < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesEvalProposalAbstain
        [.i64 m, .i64 lc, .i64 thm, .i64 trm] mem =
      .ok [.i64 (evalProposalAbstain m lc thm trm)] mem :=
  execModuleI64_4 rfl rfl rfl rfl rfl
    (execEvalProposalAbstainBody verifiedVerdictWasmModule fuel m lc thm trm hm hlc hthm htrm mem)

theorem verifiedVerdictWasm_refines_combineProposalVerdict (fuel cv m lc thm trm : Nat)
    (hFuel : 1 ≤ fuel)
    (hcv : cv < u64Mod) (hm : m < u64Mod) (hlc : lc < u64Mod) (hthm : thm < u64Mod) (htrm : trm < u64Mod)
    (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesCombineProposalVerdict
        [.i64 cv, .i64 m, .i64 lc, .i64 thm, .i64 trm] mem =
      .ok [.i64 (combineProposalVerdict cv m lc thm trm)] mem := by
  cases fuel with
  | zero => cases hFuel
  | succ f =>
    exact execModuleI64_5 rfl rfl rfl rfl rfl
      (execCombineProposalVerdictBody verifiedVerdictWasmModule f rfl rfl rfl rfl cv m lc thm trm hcv hm hlc hthm htrm mem)

theorem verifiedVerdictWasm_refines_clauseEdgeMask (fuel t e tainted rev am : Nat)
    (hFuel : 2 ≤ fuel)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod) (ham : am < u64Mod)
    (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesClauseEdgeMask
        [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am] mem =
      .ok [.i64 (clauseEdgeMask t e tainted rev am)] mem := by
  cases fuel with
  | zero => exact absurd hFuel (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
  | succ f1 =>
    cases f1 with
    | zero => exact absurd hFuel (Nat.not_le_of_gt (natBltTrueIff.mp rfl))
    | succ f =>
      exact execModuleI64_5 rfl rfl rfl rfl rfl
        (execClauseEdgeMaskBody verifiedVerdictWasmModule f rfl rfl rfl rfl rfl t e tainted rev am ht he htain hrev ham mem)

theorem verifiedVerdictWasm_refines_writeClosureStep (fuel cl u v : Nat)
    (hcl : cl < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesWriteClosureStep [.i64 cl, .i64 u, .i64 v] mem =
      .ok [.i64 (writeClosureStep cl u v)] mem :=
  execModuleI64_3 rfl rfl rfl rfl rfl
    (execWriteClosureStepBody verifiedVerdictWasmModule fuel cl u v hcl hu hv mem)

theorem verifiedVerdictWasm_refines_backwardShieldStep (fuel sh u v : Nat)
    (hsh : sh < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesBackwardShieldStep [.i64 sh, .i64 u, .i64 v] mem =
      .ok [.i64 (backwardShieldStep sh u v)] mem :=
  execModuleI64_3 rfl rfl rfl rfl rfl
    (execBackwardShieldStepBody verifiedVerdictWasmModule fuel sh u v hsh hu hv mem)

theorem verifiedVerdictWasm_refines_edgeDoesNotCross (fuel pm sh u v : Nat)
    (hpm : pm < u64Mod) (hsh : sh < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesEdgeDoesNotCross [.i64 pm, .i64 sh, .i64 u, .i64 v] mem =
      .ok [.i64 (edgeDoesNotCross pm sh u v)] mem :=
  execModuleI64_4 rfl rfl rfl rfl rfl
    (execEdgeDoesNotCrossBody verifiedVerdictWasmModule fuel pm sh u v hpm hsh hu hv mem)

theorem verifiedVerdictWasm_refines_bitmapAirgapOk (fuel pm sh am cl : Nat)
    (hpm : pm < u64Mod) (hsh : sh < u64Mod) (ham : am < u64Mod) (hcl : cl < u64Mod) (mem : WMem) :
    execModule verifiedVerdictWasmModule fuel expBytesBitmapAirgapOk [.i64 pm, .i64 sh, .i64 am, .i64 cl] mem =
      .ok [.i64 (bitmapAirgapOk pm sh am cl)] mem :=
  execModuleI64_4 rfl rfl rfl rfl rfl
    (execBitmapAirgapOkBody verifiedVerdictWasmModule fuel pm sh am cl hpm hsh ham hcl mem)

theorem verifiedVerdictWasm_refines_checkWireCert (fuel nn anc pm sh ep op : Nat)
    (edges : List (Nat × Nat))
    (hNn : nn ≤ 64) (hAnc : anc < u64Mod) (hPm : pm < u64Mod) (hSh : sh < u64Mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : edges.length = 0 ∨ ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : max nn edges.length + 1 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges) :
    ∃ memOut,
      execModule verifiedVerdictWasmModule fuel expBytesCheckWireCert
          [.i64 nn, .i64 anc, .i64 pm, .i64 sh, .i32 ep, .i32 edges.length, .i32 op] mem =
        .ok [.i64 1] memOut ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 56) memPageBytes ∧
      memHasWireCert memOut op {
        numNodes := nn, anchor := anc, policyMask := pm, shieldMask := sh, edges := edges
      } := by
  obtain ⟨lsOut, memOut, hEx, hPg, hPre, hPost, hCert⟩ :=
    execCheckWireCertBodyOk verifiedVerdictWasmModule fuel nn anc pm sh ep op edges
      hNn hAnc hPm hSh hEdgesEnd hOutEnd hDisj hFuel mem hPages hEdges
  exact ⟨memOut, execModuleMem7 rfl rfl rfl rfl rfl hEx, hPg, hPre, hPost, hCert⟩

theorem verifiedVerdictWasm_refines_evalCutBitmask (fuel nn pm anc ep op : Nat)
    (edges : List (Nat × Nat))
    (hNn : nn ≤ 64) (hAnc : anc < nn) (hPm : pm < u64Mod)
    (hBnd : allEdgesBounded nn edges = true)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : 2 * edges.length + 68 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges) :
    ∃ memOut ev,
      evalCutBitmask nn pm anc edges = some ev ∧
      execModule verifiedVerdictWasmModule fuel expBytesEvalCutBitmask
          [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] mem =
        .ok [.i64 1] memOut ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 56) memPageBytes ∧
      memHasCutEval memOut op ev := by
  obtain ⟨lsOut, memOut, ev, hEv, hEx, hPg, hPre, hPost, hCut⟩ :=
    execEvalCutBodyOk verifiedVerdictWasmModule fuel nn pm anc ep op edges verifiedVerdictWasmCutCallReady
      hNn hAnc hPm hBnd hEdgesEnd hOutEnd hDisj hFuel mem hPages hEdges
  exact ⟨memOut, ev, hEv, execModuleMem6 rfl rfl rfl rfl rfl (Or.inl hEx), hPg, hPre, hPost, hCut⟩

theorem verifiedVerdictWasm_evalCutBitmask_failClosed (fuel nn pm anc ep op : Nat)
    (edges : List (Nat × Nat))
    (hNn64 : nn < u64Mod) (hAnc64 : anc < u64Mod) (hPm64 : pm < u64Mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : edges.length = 0 ∨ ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : edges.length + 1 ≤ fuel)
    (mem : WMem) (hEdges : memHasEdges mem ep edges)
    (hNone : evalCutBitmask nn pm anc edges = none) :
    execModule verifiedVerdictWasmModule fuel expBytesEvalCutBitmask
        [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] mem =
      .ok [.i64 0] mem := by
  obtain ⟨lsR, hEx⟩ := execEvalCutBodyFailClosed verifiedVerdictWasmModule fuel nn pm anc ep op edges
    hNn64 hAnc64 hEdgesEnd hOutEnd hDisj hFuel mem hEdges hNone
  exact execModuleMem6 rfl rfl rfl rfl rfl (Or.inr hEx)

theorem verifiedVerdictWasm_refines_evalVerdict (fuel ip op : Nat) (req : VerdictRequest)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hReq : memHasVerdictRequest mem ip req) :
    ∃ memOut out,
      evalVerdict req = some out ∧
      execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
        .ok [.i64 1] memOut ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 4280 + req.rawProposals.length * 8) memPageBytes ∧
      memHasVerdictOutput memOut op out := by
  obtain ⟨lsOut, memOut, out, hEval, hEx, hPg, hPre, hPost, hOut⟩ :=
    execEvalVerdictBinBodyOk verifiedVerdictWasmModule fuel ip op req verifiedVerdictWasmCallReady
      hCl50 hOutEnd hDisj hFuel mem hPages hReq
  exact ⟨memOut, out, hEval, execModuleMem2 rfl rfl rfl rfl rfl (Or.inl hEx), hPg, hPre, hPost, hOut⟩

theorem verifiedVerdictWasm_overflow_fails_closed (fuel ip op am cc pc : Nat)
    (hIp : ip + 24 ≤ memPageBytes) (hOp : op ≤ memPageBytes)
    (hOv : maxClauseSlots < cc)
    (mem : WMem)
    (hAm : loadU64LE mem (ip + 0) = some am)
    (hCc : loadU64LE mem (ip + 8) = some cc)
    (hPc : loadU64LE mem (ip + 16) = some pc) :
    execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
      .ok [.i64 0] mem := by
  obtain ⟨lsR, hEx⟩ := execEvalVerdictBinOverflow verifiedVerdictWasmModule fuel ip op am cc pc hIp hOp hOv mem hAm hCc hPc
  exact execModuleMem2 rfl rfl rfl rfl rfl (Or.inr hEx)

/-- Extract the output `VerdictOutput` and linear-memory invariant directly from an `eval_verdict_bin` execution. -/
private theorem verifiedVerdictWasmExecOut
    (fuel ip op : Nat) (req : VerdictRequest) (mem memOut : WMem)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (hPages : 1 ≤ mem.pages)
    (hReq : memHasVerdictRequest mem ip req)
    (hExec : execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
      .ok [.i64 1] memOut) :
    ∃ out : VerdictOutput,
      evalVerdict req = some out ∧
      memHasVerdictOutput memOut op out := by
  obtain ⟨memW, out, hSome, hWEx, _, _, _, hOut⟩ :=
    verifiedVerdictWasm_refines_evalVerdict fuel ip op req hCl50 hOutEnd hDisj hFuel mem hPages hReq
  have hMemEq : memOut = memW :=
    congrArg (fun r => match r with | .ok _ m => m | .trap => memOut | .outOfFuel => memOut) (hExec.symm.trans hWEx)
  exact ⟨out, hSome, hMemEq.symm ▸ hOut⟩

theorem verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts
    (fuel ip op : Nat) (req : VerdictRequest) (mem memOut : WMem)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (hPages : 1 ≤ mem.pages)
    (hReq : memHasVerdictRequest mem ip req)
    (hExec : execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
      .ok [.i64 1] memOut)
    (hGroundedBytes : loadU64LE memOut (op + 32) = some 0) :
    ∃ out : VerdictOutput,
      evalVerdict req = some out ∧
      memHasVerdictOutput memOut op out ∧
      req.actionMode = 0 ∧
      out.derivedHitMask = 0 ∧
      out.taintedBoundary.cutIntact = true ∧
      out.protectedWrite.cutIntact = true ∧
      out.hardCombined.cutIntact = true ∧
      out.taintedWrite.cutIntact = true ∧
      let numNodes := nodeClauseBase + req.clauses.length
      (Nonempty (AirGapCut
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 1,
            shieldMask := out.taintedBoundary.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 1 v = true) nodeBoundaryAnchor) ∧
        ¬ WriteClosure
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 1,
            shieldMask := out.taintedBoundary.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 1 v = true) nodeBoundaryAnchor) ∧
      (Nonempty (AirGapCut
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 2,
            shieldMask := out.protectedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 2 v = true) nodeBoundaryAnchor) ∧
        ¬ WriteClosure
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 2,
            shieldMask := out.protectedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 2 v = true) nodeBoundaryAnchor) ∧
      (Nonempty (AirGapCut
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 3,
            shieldMask := out.hardCombined.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 3 v = true) nodeBoundaryAnchor) ∧
        ¬ WriteClosure
          { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 3,
            shieldMask := out.hardCombined.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 3 v = true) nodeBoundaryAnchor) ∧
      (Nonempty (AirGapCut
          { numNodes := numNodes, anchor := nodeTaintedSink, policyMask := 1,
            shieldMask := out.taintedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 1 v = true) nodeTaintedSink) ∧
        ¬ WriteClosure
          { numNodes := numNodes, anchor := nodeTaintedSink, policyMask := 1,
            shieldMask := out.taintedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
          (fun v => v < numNodes ∧ bitAt 1 v = true) nodeTaintedSink) := by
  obtain ⟨out, hSome, hOut⟩ :=
    verifiedVerdictWasmExecOut fuel ip op req mem memOut hCl50 hOutEnd hDisj hFuel hPages hReq hExec
  have hVd0 : out.derivedVerdictCode = 0 :=
    (Option.some.inj (hGroundedBytes.symm.trans hOut.2.2.2.2.1)).symm
  have hCore := evalVerdict_grounded_implies_all_four_airgap_cuts req out hSome hVd0
  exact ⟨out, hSome, hOut, hCore⟩

theorem verifiedVerdictWasmHardCombinedBrokenForcesObstructed
    (fuel ip op : Nat) (req : VerdictRequest) (mem memOut : WMem)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (hPages : 1 ≤ mem.pages)
    (hReq : memHasVerdictRequest mem ip req)
    (hExec : execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
      .ok [.i64 1] memOut)
    (hHardBrokenBytes : loadU64LE memOut (op + 168) = some 0) :
    loadU64LE memOut (op + 32) = some 2 := by
  obtain ⟨out, hSome, hOut⟩ :=
    verifiedVerdictWasmExecOut fuel ip op req mem memOut hCl50 hOutEnd hDisj hFuel hPages hReq hExec
  have hHcFalse : out.hardCombined.cutIntact = false := by
    have hL := hOut.2.2.2.2.2.2.2.2.2.1.1
    rw [hHardBrokenBytes] at hL
    cases hC : out.hardCombined.cutIntact with
    | false => rfl
    | true => rw [hC] at hL; cases hL
  have hVd2 := evalVerdict_hardCombined_broken_forces_obstructed req out hSome hHcFalse
  rw [← hVd2]
  exact hOut.2.2.2.2.1

theorem verifiedVerdictWasmTaintedWriteActionModeForcesObstructed
    (fuel ip op : Nat) (req : VerdictRequest) (mem memOut : WMem)
    (hCl50 : req.clauses.length ≤ maxClauseSlots)
    (hOutEnd : op + 4280 + req.rawProposals.length * 8 ≤ memPageBytes)
    (hDisj : ip + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ op ∨
             op + 4280 + req.rawProposals.length * 8 ≤ ip)
    (hFuel : 1027 ≤ fuel)
    (hPages : 1 ≤ mem.pages)
    (hReq : memHasVerdictRequest mem ip req)
    (hAm : 0 < req.actionMode)
    (hExec : execModule verifiedVerdictWasmModule fuel expBytesEvalVerdictBin [.i32 ip, .i32 op] mem =
      .ok [.i64 1] memOut)
    (hTwBrokenBytes : loadU64LE memOut (op + 224) = some 0) :
    loadU64LE memOut (op + 32) = some 2 := by
  obtain ⟨out, hSome, hOut⟩ :=
    verifiedVerdictWasmExecOut fuel ip op req mem memOut hCl50 hOutEnd hDisj hFuel hPages hReq hExec
  have hTwFalse : out.taintedWrite.cutIntact = false := by
    have hL := hOut.2.2.2.2.2.2.2.2.2.2.1.1
    rw [hTwBrokenBytes] at hL
    cases hC : out.taintedWrite.cutIntact with
    | false => rfl
    | true => rw [hC] at hL; cases hL
  have hVd2 := evalVerdict_taintedWrite_actionMode_forces_obstructed req out hSome hAm hTwFalse
  rw [← hVd2]
  exact hOut.2.2.2.2.1

end Dao.Alignment.Runtime.VerdictWasmModule
