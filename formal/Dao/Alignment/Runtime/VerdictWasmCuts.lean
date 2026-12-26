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

set_option autoImplicit false
set_option genInjectivity false

/-!
# Compiled wire-certificate and cut solver for the verdict kernel

**Main theorem.** `execAddUniqueEdgeBodyOk`: Executing the compiled WASM `add_unique_edge` body preserves the edge-list memory invariant and matches the specification.

Second of three modules compiling the verdict kernel to WebAssembly.
Defines the wire-certificate check, cut-bitmask fixed-point loop, edge-table
helpers, and corresponding execution refinement lemmas.
-/

namespace Dao.Alignment.Runtime.VerdictWasmCuts

-- Monomorphic list `++` eliminates quadratic/cubic `HAppend` + dot-notation postponement
-- while elaborating to the exact same `HAppend.hAppend` term for `List`.
local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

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

def wasmCheckWireCertGuards : List WInstr :=
  [ .localGet 0, .i64Const 64, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 4, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 5, .i32Const 4096, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 4, .localGet 5, .i32Const 16, .i32Mul, .i32Add, .localTee 8,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 6, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 6, .i32Const 56, .i32Add, .localTee 9,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 5, .i32Const 0, .i32GtU,
    .localGet 4, .localGet 9, .i32LtU, .i32And,
    .localGet 6, .localGet 8, .i32LtU, .i32And,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmCheckWireCertDisjointStep : List WInstr :=
  [ .localGet 12, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
    .localGet 13, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
    .i32And,
    .ifElse .empty [.i64Const 0, .localSet 14] [],
    .localGet 12, .i64Const 1, .i64ShrU, .localSet 12,
    .localGet 13, .i64Const 1, .i64ShrU, .localSet 13 ]

def wasmCheckWireCertEdgeStep : List WInstr :=
  [ .localGet 4, .localGet 7, .i32Const 16, .i32Mul, .i32Add, .localTee 11,
    .i64Load 0, .localSet 17,
    .localGet 11, .i64Load 8, .localSet 18 ] ++
  wasmBitAt64 3 18 ++
  [ .ifElse .empty
      ([ .localGet 17, .localGet 0, .i64LtU ] ++ wasmBitAt64 3 17 ++
       [ .i32And, .i32Eqz, .ifElse .empty [.i64Const 0, .localSet 15] [] ])
      [],
    .localGet 17, .localGet 0, .i64LtU ] ++
  wasmBitAt64 2 17 ++ [ .i32And ] ++
  wasmBitAt64 3 18 ++
  [ .i32And, .ifElse .empty [.i64Const 0, .localSet 16] [] ]

def wasmCheckWireCertWriteOut : List WInstr :=
  [ .localGet 6, .localGet 19, .i64Store 0,
    .localGet 6, .localGet 20, .i64Store 8,
    .localGet 6, .localGet 14, .i64Store 16,
    .localGet 6, .localGet 15, .i64Store 24,
    .localGet 6, .localGet 16, .i64Store 32,
    .localGet 6, .localGet 19, .localGet 20, .i64And, .localGet 14, .i64And, .localGet 15, .i64And, .i64Store 40,
    .localGet 6, .localGet 14, .localGet 16, .i64And, .i64Store 48,
    .i64Const 1 ]

def wasmCheckWireCertBody : List WInstr :=
  wasmCheckWireCertGuards ++
  [ .localGet 1, .localGet 0, .i64LtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 19 ] ++
  wasmBitAt64 3 1 ++
  [ .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 20,
    .localGet 0, .i32WrapI64, .localSet 10,
    .localGet 2, .localSet 12,
    .localGet 3, .localSet 13,
    .i64Const 1, .localSet 14 ] ++
  wasmForLoop 7 10 wasmCheckWireCertDisjointStep ++
  [ .i64Const 1, .localSet 15, .i64Const 1, .localSet 16 ] ++
  wasmForLoop 7 5 wasmCheckWireCertEdgeStep ++
  wasmCheckWireCertWriteOut

def fnCheckWireCert : WFunc :=
  { typeIdx := 6
    locals := [ .i32, .i32, .i32, .i32, .i32,
                .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64 ]
    body := wasmCheckWireCertBody }

theorem edgesLenLe4096OfEnd {edgesPtr numEdges : Nat}
    (hEnd : edgesPtr + numEdges * 16 ≤ memPageBytes) : numEdges ≤ 4096 := by
  have hMul : numEdges * 16 ≤ memPageBytes := Nat.le_trans (Nat.le_add_left _ edgesPtr) hEnd
  have h4096 : (4096 : Nat) * 16 = 65536 := rfl
  cases Nat.lt_or_ge 4096 numEdges with
  | inr hLe => exact hLe
  | inl hGt =>
    have hGe : 4097 * 16 ≤ numEdges * 16 := Nat.mul_le_mul_right 16 hGt
    have hMem := Nat.le_trans hGe hMul
    have hFalse : Nat.ble 65552 65536 = true := natBleTrueIff 65552 65536 |>.mpr hMem
    cases hFalse

def checkWireCertParamsOk (ls : List WVal)
    (nn anc pm sh ep ne op : Nat) : Prop :=
  ls.length = 21 ∧
  listGetOpt ls 0 = some (.i64 nn) ∧
  listGetOpt ls 1 = some (.i64 anc) ∧
  listGetOpt ls 2 = some (.i64 pm) ∧
  listGetOpt ls 3 = some (.i64 sh) ∧
  listGetOpt ls 4 = some (.i32 ep) ∧
  listGetOpt ls 5 = some (.i32 ne) ∧
  listGetOpt ls 6 = some (.i32 op)

theorem checkWireCertParamsSetGe7 {ls ls' : List WVal} {k : Nat} {v : WVal}
    {nn anc pm sh ep ne op : Nat}
    (hk : 7 ≤ k) (hSet : listSet ls k v = some ls')
    (hOk : checkWireCertParamsOk ls nn anc pm sh ep ne op) :
    checkWireCertParamsOk ls' nn anc pm sh ep ne op := by
  have hLen := listSetLength ls ls' k v hSet
  have hNe (j : Nat) (hj : j < 7) : j ≠ k := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hj hk) (h ▸ Nat.le_refl k)
  exact ⟨Eq.trans hLen hOk.1,
    Eq.trans (listGetOptSetNe ls ls' k 0 v hSet (hNe 0 (@natBltTrueIff 0 7 |>.mp rfl))) hOk.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 1 v hSet (hNe 1 (@natBltTrueIff 1 7 |>.mp rfl))) hOk.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 2 v hSet (hNe 2 (@natBltTrueIff 2 7 |>.mp rfl))) hOk.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 3 v hSet (hNe 3 (@natBltTrueIff 3 7 |>.mp rfl))) hOk.2.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 4 v hSet (hNe 4 (@natBltTrueIff 4 7 |>.mp rfl))) hOk.2.2.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 5 v hSet (hNe 5 (@natBltTrueIff 5 7 |>.mp rfl))) hOk.2.2.2.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 6 v hSet (hNe 6 (@natBltTrueIff 6 7 |>.mp rfl))) hOk.2.2.2.2.2.2.2⟩

theorem checkWireCertGuardsOk (mod : WModule) (fuel : Nat)
    (nn anc pm sh ep ne op : Nat)
    (hNn : nn ≤ 64)
    (hEdgesEnd : ep + ne * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : ne = 0 ∨ ep + ne * 16 ≤ op ∨ op + 56 ≤ ep)
    (ls : List WVal) (mem : WMem)
    (hOk : checkWireCertParamsOk ls nn anc pm sh ep ne op) :
    ∃ ls1, execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmCheckWireCertGuards =
        .normal { stack := [], locals := ls1, mem := mem } ∧
      checkWireCertParamsOk ls1 nn anc pm sh ep ne op := by
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hNeLe : ne ≤ 4096 := edgesLenLe4096OfEnd hEdgesEnd
  have hEpLe : ep ≤ memPageBytes := Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd
  have hOpLe : op ≤ memPageBytes := Nat.le_trans (Nat.le_add_right op _) hOutEnd
  have hEp32 : ep < u32Mod := ltU32OfLePage hEpLe
  have hNe32 : ne < u32Mod := ltU32OfLe4096 hNeLe
  have hOp32 : op < u32Mod := ltU32OfLePage hOpLe
  have hEdgesEnd32 : ep + ne * 16 < u32Mod := ltU32OfLePage hEdgesEnd
  have hOutEnd32 : op + 56 < u32Mod := ltU32OfLePage hOutEnd
  have hMul32 : ne * 16 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  have h56_32 : 56 < u32Mod := ltU32OfLePage (natBleTrueIff 56 65536 |>.mp rfl)
  have h4096_32 : 4096 < u32Mod := ltU32OfLePage (natBleTrueIff 4096 65536 |>.mp rfl)
  have h65536_32 : 65536 < u32Mod := ltU32OfLePage (Nat.le_refl 65536)
  have hLen21 : ls.length = 21 := hOk.1
  obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls 8 (.i32 (ep + ne * 16)) (hLen21 ▸ (@natBltTrueIff 8 21).mp rfl)
  have hOk8 := checkWireCertParamsSetGe7 (natBleTrueIff 7 8 |>.mp rfl) hSet8 hOk
  obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 (op + 56)) (hOk8.1 ▸ (@natBltTrueIff 9 21).mp rfl)
  have hOk9 := checkWireCertParamsSetGe7 (natBleTrueIff 7 9 |>.mp rfl) hSet9 hOk8
  have h8 : listGetOpt ls9 8 = some (.i32 (ep + ne * 16)) := by
    rw [listGetOptSetNe ls8 ls9 9 8 _ hSet9 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet8
  have h9 : listGetOpt ls9 9 = some (.i32 (op + 56)) := listGetOptSetSelf _ _ _ _ hSet9
  have hGt64 : Nat.blt 64 nn = false := by
    cases hB : Nat.blt 64 nn with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hNn)
  have hGtEp : Nat.blt 65536 ep = false := by
    cases hB : Nat.blt 65536 ep with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hEpLe)
  have hGtNe : Nat.blt 4096 ne = false := by
    cases hB : Nat.blt 4096 ne with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hNeLe)
  have hGtEe : Nat.blt 65536 (ep + ne * 16) = false := by
    cases hB : Nat.blt 65536 (ep + ne * 16) with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hEdgesEnd)
  have hGtOp : Nat.blt 65536 op = false := by
    cases hB : Nat.blt 65536 op with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hOpLe)
  have hGtOe : Nat.blt 65536 (op + 56) = false := by
    cases hB : Nat.blt 65536 (op + 56) with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hOutEnd)
  have hOvFalse : (Nat.blt 0 ne && Nat.blt ep (op + 56) && Nat.blt op (ep + ne * 16)) = false := by
    cases hDisj with
    | inl hZ => rw [hZ]; rfl
    | inr hDisj2 =>
      cases hDisj2 with
      | inl hLE =>
        have hF : Nat.blt op (ep + ne * 16) = false := by
          cases hB : Nat.blt op (ep + ne * 16) with
          | false => rfl
          | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hLE)
        rw [hF, Bool.and_false]
      | inr hRE =>
        have hF : Nat.blt ep (op + 56) = false := by
          cases hB : Nat.blt ep (op + 56) with
          | false => rfl
          | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hRE)
        rw [hF, Bool.and_false, Bool.false_and]
  refine ⟨ls9, ?_, hOk9⟩
  unfold wasmCheckWireCertGuards
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 4] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 5] ++ ([.i32Const 4096] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 4] ++ ([.localGet 5] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 8] ++
        ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))))) ++
       ([.localGet 6] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 6] ++ ([.i32Const 56] ++ ([.i32Add] ++ ([.localTee 9] ++
        ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) ++
       ([.localGet 5] ++ ([.i32Const 0] ++ ([.i32GtU] ++
        ([.localGet 4] ++ ([.localGet 9] ++ ([.i32LtU] ++ ([.i32And] ++
        ([.localGet 6] ++ ([.localGet 8] ++ ([.i32LtU] ++ ([.i32And] ++
        [.ifElse .empty [.i64Const 0, .ret] []])))))))))))) = _
  rw [execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend]
  -- Guard 1
  have hg1 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
    rw [execInstrsAppend, execI64Const mod fuel 64 _ (ltU64 64 rfl)]; dsimp only
    rw [execInstrsAppend, execI64GtU mod fuel nn 64 [] ls mem hNn64 (ltU64 64 rfl)]; dsimp only
    rw [hGt64]
    exact execGuardRetZero mod fuel false [] ls mem
  rw [hg1]; dsimp only
  -- Guard 2
  have hg2 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 4] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel ep 65536 [] ls mem hEp32 h65536_32]; dsimp only
    rw [hGtEp]
    exact execGuardRetZero mod fuel false [] ls mem
  rw [hg2]; dsimp only
  -- Guard 3
  have hg3 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 5] ++ ([.i32Const 4096] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk.2.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 4096 _ h4096_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel ne 4096 [] ls mem hNe32 h4096_32]; dsimp only
    rw [hGtNe]
    exact execGuardRetZero mod fuel false [] ls mem
  rw [hg3]; dsimp only
  -- Guard 4
  have hg4 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 4] ++ ([.localGet 5] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 8] ++
       ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))))) =
      .normal { stack := [], locals := ls8, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk.2.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 16 _ h16_32]; dsimp only
    rw [execInstrsAppend, execI32Mul mod fuel ne 16 [.i32 ep] ls mem hNe32 h16_32 hMul32]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel ep (ne * 16) [] ls mem hEp32 hMul32 hEdgesEnd32]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 8 (.i32 (ep + ne * 16)) [] ls ls8 mem hSet8]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel (ep + ne * 16) 65536 [] ls8 mem hEdgesEnd32 h65536_32]; dsimp only
    rw [hGtEe]
    exact execGuardRetZero mod fuel false [] ls8 mem
  rw [hg4]; dsimp only
  -- Guard 5
  have hg5 : execInstrs mod fuel { stack := [], locals := ls8, mem := mem }
      ([.localGet 6] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls8, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk8.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel op 65536 [] ls8 mem hOp32 h65536_32]; dsimp only
    rw [hGtOp]
    exact execGuardRetZero mod fuel false [] ls8 mem
  rw [hg5]; dsimp only
  -- Guard 6
  have hg6 : execInstrs mod fuel { stack := [], locals := ls8, mem := mem }
      ([.localGet 6] ++ ([.i32Const 56] ++ ([.i32Add] ++ ([.localTee 9] ++
       ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) =
      .normal { stack := [], locals := ls9, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk8.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 56 _ h56_32]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel op 56 [] ls8 mem hOp32 h56_32 hOutEnd32]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 9 (.i32 (op + 56)) [] ls8 ls9 mem hSet9]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel (op + 56) 65536 [] ls9 mem hOutEnd32 h65536_32]; dsimp only
    rw [hGtOe]
    exact execGuardRetZero mod fuel false [] ls9 mem
  rw [hg6]; dsimp only
  -- Guard 7 (overlap)
  rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk9.2.2.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel 0 _ u32ModPos]; dsimp only
  rw [execInstrsAppend, execI32GtU mod fuel ne 0 [] ls9 mem hNe32 u32ModPos]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk9.2.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 9 _ h9]; dsimp only
  rw [execInstrsAppend, execI32LtU mod fuel ep (op + 56) _ ls9 mem hEp32 hOutEnd32]; dsimp only
  rw [execInstrsAppend, execI32AndBool mod fuel (Nat.blt 0 ne) (Nat.blt ep (op + 56))]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk9.2.2.2.2.2.2.2]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 8 _ h8]; dsimp only
  rw [execInstrsAppend, execI32LtU mod fuel op (ep + ne * 16) _ ls9 mem hOp32 hEdgesEnd32]; dsimp only
  rw [execInstrsAppend, execI32AndBool mod fuel (Nat.blt 0 ne && Nat.blt ep (op + 56)) (Nat.blt op (ep + ne * 16))]; dsimp only
  rw [hOvFalse]
  exact execGuardRetZero mod fuel false [] ls9 mem

theorem checkWireCertDisjointOk (mod : WModule) (fuel nn anc pm sh ep ne op : Nat)
    (hNn : nn ≤ 64) (hPm : pm < u64Mod) (hSh : sh < u64Mod)
    (hFuel : nn + 1 ≤ fuel) (ls0 : List WVal) (mem : WMem)
    (hOk : checkWireCertParamsOk ls0 nn anc pm sh ep ne op) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .i32WrapI64, .localSet 10,
             .localGet 2, .localSet 12,
             .localGet 3, .localSet 13,
             .i64Const 1, .localSet 14 ] ++
           wasmForLoop 7 10 wasmCheckWireCertDisjointStep) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      checkWireCertParamsOk lsOut nn anc pm sh ep ne op ∧
      listGetOpt lsOut 14 = some (.i64 (boolToNat (masksDisjointBits nn pm sh))) ∧
      listGetOpt lsOut 19 = listGetOpt ls0 19 ∧
      listGetOpt lsOut 20 = listGetOpt ls0 20 := by
  have hNnU32 : nn < u32Mod := ltU32OfLePage (Nat.le_trans hNn (natBleTrueIff 64 65536 |>.mp rfl))
  have hLen := hOk.1
  obtain ⟨lsA, hSet10, _⟩ := listSetSomeOfLt ls0 10 (.i32 nn) (hLen ▸ (@natBltTrueIff 10 21).mp rfl)
  have hOkA := checkWireCertParamsSetGe7 (natBleTrueIff 7 10 |>.mp rfl) hSet10 hOk
  obtain ⟨lsB, hSet12, _⟩ := listSetSomeOfLt lsA 12 (.i64 pm) (hOkA.1 ▸ (@natBltTrueIff 12 21).mp rfl)
  have hOkB := checkWireCertParamsSetGe7 (natBleTrueIff 7 12 |>.mp rfl) hSet12 hOkA
  obtain ⟨lsC, hSet13, _⟩ := listSetSomeOfLt lsB 13 (.i64 sh) (hOkB.1 ▸ (@natBltTrueIff 13 21).mp rfl)
  have hOkC := checkWireCertParamsSetGe7 (natBleTrueIff 7 13 |>.mp rfl) hSet13 hOkB
  obtain ⟨lsD, hSet14, _⟩ := listSetSomeOfLt lsC 14 (.i64 1) (hOkC.1 ▸ (@natBltTrueIff 14 21).mp rfl)
  have hOkD := checkWireCertParamsSetGe7 (natBleTrueIff 7 14 |>.mp rfl) hSet14 hOkC
  obtain ⟨lsInit, hSet7, _⟩ := listSetSomeOfLt lsD 7 (.i32 0) (hOkD.1 ▸ (@natBltTrueIff 7 21).mp rfl)
  have hOkInit := checkWireCertParamsSetGe7 (Nat.le_refl 7) hSet7 hOkD
  have h10Init : listGetOpt lsInit 10 = some (.i32 nn) := by
    rw [listGetOptSetNe _ _ 7 10 _ hSet7 (by decide)]
    rw [listGetOptSetNe _ _ 14 10 _ hSet14 (by decide)]
    rw [listGetOptSetNe _ _ 13 10 _ hSet13 (by decide)]
    rw [listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet10
  have h12Init : listGetOpt lsInit 12 = some (.i64 pm) := by
    rw [listGetOptSetNe _ _ 7 12 _ hSet7 (by decide)]
    rw [listGetOptSetNe _ _ 14 12 _ hSet14 (by decide)]
    rw [listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet12
  have h13Init : listGetOpt lsInit 13 = some (.i64 sh) := by
    rw [listGetOptSetNe _ _ 7 13 _ hSet7 (by decide)]
    rw [listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet13
  have h14Init : listGetOpt lsInit 14 = some (.i64 1) := by
    rw [listGetOptSetNe _ _ 7 14 _ hSet7 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet14
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ checkWireCertParamsOk ls nn anc pm sh ep ne op ∧
    listGetOpt ls 19 = listGetOpt ls0 19 ∧
    listGetOpt ls 20 = listGetOpt ls0 20 ∧
    ∃ (pa ps : Nat) (d : Bool),
      listGetOpt ls 12 = some (.i64 pa) ∧
      listGetOpt ls 13 = some (.i64 ps) ∧
      listGetOpt ls 14 = some (.i64 (cond d 1 0)) ∧
      pa < u64Mod ∧ ps < u64Mod ∧
      (d && masksDisjointBits (nn - i) pa ps) = masksDisjointBits nn pm sh
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hOkInit,
      by
        rw [listGetOptSetNe _ _ 7 19 _ hSet7 (by decide)]
        rw [listGetOptSetNe _ _ 14 19 _ hSet14 (by decide)]
        rw [listGetOptSetNe _ _ 13 19 _ hSet13 (by decide)]
        rw [listGetOptSetNe _ _ 12 19 _ hSet12 (by decide)]
        exact listGetOptSetNe _ _ 10 19 _ hSet10 (by decide),
      by
        rw [listGetOptSetNe _ _ 7 20 _ hSet7 (by decide)]
        rw [listGetOptSetNe _ _ 14 20 _ hSet14 (by decide)]
        rw [listGetOptSetNe _ _ 13 20 _ hSet13 (by decide)]
        rw [listGetOptSetNe _ _ 12 20 _ hSet12 (by decide)]
        exact listGetOptSetNe _ _ 10 20 _ hSet10 (by decide),
      pm, sh, true, h12Init, h13Init, h14Init, hPm, hSh, by
      rw [Nat.sub_zero, Bool.true_and]⟩
  have hFuel0 : nn + 1 + 0 ≤ fuel := by rw [Nat.add_zero]; exact hFuel
  have hLoop := execWasmForLoop mod 7 10 nn fuel wasmCheckWireCertDisjointStep Inv 0
    hNnU32 hFuel0 lsD lsInit mem hSet7 h10Init hInv0
  have hStep : ∀ f i ls m,
      i < nn → 0 ≤ f → Inv i ls m →
      listGetOpt ls 7 = some (.i32 i) → listGetOpt ls 10 = some (.i32 nn) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmCheckWireCertDisjointStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 7 = some (.i32 i) ∧ listGetOpt ls' 10 = some (.i32 nn) ∧
        (∃ lsNext, listSet ls' 7 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi _ hInv h7 h10
    obtain ⟨hm, hOkL, h19L, h20L, pa, ps, d, h12, h13, h14, hPa, hPs, hEqMask⟩ := hInv
    subst m
    let condBoth : Bool := Nat.beq (pa % 2) 1 && Nat.beq (ps % 2) 1
    have hModBit (x : Nat) (_ : x < u64Mod) :
        bitAnd64 x 1 = cond (Nat.beq (x % 2) 1) 1 0 := by
      have hBitAnd1 : ∀ a, bitAnd64 a 1 = a % 2 := by
        intro a
        unfold bitAnd64 bitAndN
        have hZ : bitAndN 63 (a / 2) (1 / 2) = 0 := by
          rw [show (1 : Nat) / 2 = 0 from rfl]; exact bitAndNZeroRight 63 (a / 2)
        rw [hZ, Nat.mul_zero, Nat.zero_add]
        cases hM : a % 2 with
        | zero => rfl
        | succ k =>
          have hLt2 := Nat.mod_lt a (Nat.zero_lt_succ 1)
          rw [hM] at hLt2
          cases k with
          | zero => rfl
          | succ k' => exact absurd hLt2 (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))))
      rw [hBitAnd1 x]
      have hLt2 := Nat.mod_lt x (Nat.zero_lt_succ 1)
      cases hM : x % 2 with
      | zero => rfl
      | succ k =>
        rw [hM] at hLt2
        cases k with
        | zero => rfl
        | succ k' => exact absurd hLt2 (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))))
    have hSub : nn - i = (nn - (i + 1)) + 1 := subSuccEq hi
    have hUnfold : masksDisjointBits (nn - i) pa ps =
        ((!(Nat.beq (pa % 2) 1 && Nat.beq (ps % 2) 1)) && masksDisjointBits (nn - (i + 1)) (pa / 2) (ps / 2)) := by
      have hStepDisj : ∀ k a b,
          masksDisjointBits (k + 1) a b =
            (!(Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) && masksDisjointBits k (a / 2) (b / 2)) := by
        intro k a b
        have hNeg : (if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then false else true) =
            !(Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) := by
          cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
        have hDef : masksDisjointBits (k + 1) a b =
            ((if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then false else true) &&
              masksDisjointBits k (a / 2) (b / 2)) := rfl
        rw [hDef, hNeg]
      rw [hSub]
      exact hStepDisj (nn - (i + 1)) pa ps
    have hBitLt (x : Nat) (hx : x < u64Mod) : bitAnd64 x 1 < u64Mod := bitAnd64Lt x 1
    have hDivLt (x : Nat) (hx : x < u64Mod) : x / 2 < u64Mod := by
      have hD := divModDecomp (Nat.zero_lt_succ 1) x
      have hM : x / 2 * 1 ≤ x / 2 * 2 := Nat.mul_le_mul_left _ (Nat.zero_lt_succ 1)
      rw [Nat.mul_one] at hM
      exact Nat.lt_of_le_of_lt (Nat.le_trans hM (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm))) hx
    have h1Eq : natEq (bitAnd64 pa 1) 1 = Nat.beq (pa % 2) 1 := by
      rw [hModBit pa hPa]; cases Nat.beq (pa % 2) 1 <;> rfl
    have h2Eq : natEq (bitAnd64 ps 1) 1 = Nat.beq (ps % 2) 1 := by
      rw [hModBit ps hPs]; cases Nat.beq (ps % 2) 1 <;> rfl
    obtain ⟨ls14', hSet14', _⟩ := listSetSomeOfLt ls 14 (.i64 0) (hOkL.1 ▸ (@natBltTrueIff 14 21).mp rfl)
    let lsAfterIf : List WVal := cond condBoth ls14' ls
    have hIfSet : execInstrs mod f { stack := [], locals := ls, mem := mem }
        [ .localGet 12, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
          .localGet 13, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
          .i32And,
          .ifElse .empty [.i64Const 0, .localSet 14] [] ] =
        .normal { stack := [], locals := lsAfterIf, mem := mem } := by
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          (([.localGet 12] ++ ([.i64Const 1] ++ ([.i64And] ++ ([.i64Const 1] ++ [.i64Eq])))) ++
           ([.localGet 13] ++ ([.i64Const 1] ++ ([.i64And] ++ ([.i64Const 1] ++ [.i64Eq])))) ++
           ([.i32And] ++ [.ifElse .empty [.i64Const 0, .localSet 14] []])) = _
      rw [execInstrsAppend, execInstrsAppend]
      have ha1 : execInstrs mod f { stack := [], locals := ls, mem := mem }
          ([.localGet 12] ++ ([.i64Const 1] ++ ([.i64And] ++ ([.i64Const 1] ++ [.i64Eq])))) =
          .normal { stack := .i32 (cond (Nat.beq (pa % 2) 1) 1 0) :: [], locals := ls, mem := mem } := by
        rw [execInstrsAppend, execLocalGet mod f 12 _ h12]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
        rw [execInstrsAppend, execI64And mod f pa 1 _ _ _ hPa (ltU64 1 rfl)]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
        rw [execI64Eq mod f (bitAnd64 pa 1) 1 _ _ _ (hBitLt pa hPa) (ltU64 1 rfl), h1Eq]
      rw [ha1]; dsimp only
      have ha2 : execInstrs mod f { stack := [.i32 (cond (Nat.beq (pa % 2) 1) 1 0)], locals := ls, mem := mem }
          ([.localGet 13] ++ ([.i64Const 1] ++ ([.i64And] ++ ([.i64Const 1] ++ [.i64Eq])))) =
          .normal { stack := .i32 (cond (Nat.beq (ps % 2) 1) 1 0) :: .i32 (cond (Nat.beq (pa % 2) 1) 1 0) :: [], locals := ls, mem := mem } := by
        rw [execInstrsAppend, execLocalGet mod f 13 _ h13]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
        rw [execInstrsAppend, execI64And mod f ps 1 _ _ _ hPs (ltU64 1 rfl)]; dsimp only
        rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
        rw [execI64Eq mod f (bitAnd64 ps 1) 1 _ _ _ (hBitLt ps hPs) (ltU64 1 rfl), h2Eq]
      rw [ha2]; dsimp only
      rw [execInstrsAppend, execI32AndBool mod f (Nat.beq (pa % 2) 1) (Nat.beq (ps % 2) 1)]; dsimp only
      cases hC : condBoth with
      | false =>
        have hLsEq : lsAfterIf = ls := by dsimp only [lsAfterIf]; rw [hC]; rfl
        dsimp only [condBoth] at hC
        rw [hLsEq, hC]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls mem .empty [.i64Const 0, .localSet 14] [] rfl, execInstrsNil]
        rfl
      | true =>
        have hLsEq : lsAfterIf = ls14' := by dsimp only [lsAfterIf]; rw [hC]; rfl
        dsimp only [condBoth] at hC
        rw [hLsEq, hC]; dsimp only [cond]
        have hTb : execInstrs mod f { stack := [], locals := ls, mem := mem } [.i64Const 0, .localSet 14] =
            .normal { stack := [], locals := ls14', mem := mem } := by
          change execInstrs mod f _ ([.i64Const 0] ++ [.localSet 14]) = _
          rw [execInstrsAppend, execI64Const mod f 0 { stack := [], locals := ls, mem := mem } u64ModPos]; dsimp only
          exact execLocalSet mod f 14 (.i64 0) [] ls ls14' mem hSet14'
        rw [execIfElseTrue mod f 1 [] ls mem .empty [.i64Const 0, .localSet 14] [] Nat.noConfusion, hTb]
        rfl
    have hAfterOk : checkWireCertParamsOk lsAfterIf nn anc pm sh ep ne op ∧
        listGetOpt lsAfterIf 7 = some (.i32 i) ∧ listGetOpt lsAfterIf 10 = some (.i32 nn) ∧
        listGetOpt lsAfterIf 12 = some (.i64 pa) ∧ listGetOpt lsAfterIf 13 = some (.i64 ps) ∧
        listGetOpt lsAfterIf 14 = some (.i64 (cond (d && !condBoth) 1 0)) ∧
        listGetOpt lsAfterIf 19 = listGetOpt ls0 19 ∧
        listGetOpt lsAfterIf 20 = listGetOpt ls0 20 := by
      cases hC : condBoth with
      | false =>
        have hLsEq : lsAfterIf = ls := by dsimp only [lsAfterIf]; rw [hC]; rfl
        rw [hLsEq]
        refine ⟨hOkL, h7, h10, h12, h13, ?_, h19L, h20L⟩
        rw [Bool.not_false, Bool.and_true]; exact h14
      | true =>
        have hLsEq : lsAfterIf = ls14' := by dsimp only [lsAfterIf]; rw [hC]; rfl
        rw [hLsEq]
        refine ⟨checkWireCertParamsSetGe7 (natBleTrueIff 7 14 |>.mp rfl) hSet14' hOkL,
          Eq.trans (listGetOptSetNe _ _ 14 7 _ hSet14' (by decide)) h7,
          Eq.trans (listGetOptSetNe _ _ 14 10 _ hSet14' (by decide)) h10,
          Eq.trans (listGetOptSetNe _ _ 14 12 _ hSet14' (by decide)) h12,
          Eq.trans (listGetOptSetNe _ _ 14 13 _ hSet14' (by decide)) h13,
          ?_,
          Eq.trans (listGetOptSetNe _ _ 14 19 _ hSet14' (by decide)) h19L,
          Eq.trans (listGetOptSetNe _ _ 14 20 _ hSet14' (by decide)) h20L⟩
        rw [Bool.not_true, Bool.and_false]; exact listGetOptSetSelf _ _ _ _ hSet14'
    obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt lsAfterIf 12 (.i64 (pa / 2)) (hAfterOk.1.1 ▸ (@natBltTrueIff 12 21).mp rfl)
    have hOk12' := checkWireCertParamsSetGe7 (natBleTrueIff 7 12 |>.mp rfl) hSet12' hAfterOk.1
    obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls12' 13 (.i64 (ps / 2)) (hOk12'.1 ▸ (@natBltTrueIff 13 21).mp rfl)
    have hOk13' := checkWireCertParamsSetGe7 (natBleTrueIff 7 13 |>.mp rfl) hSet13' hOk12'
    obtain ⟨lsNext, hSet7', _⟩ := listSetSomeOfLt ls13' 7 (.i32 (i + 1)) (hOk13'.1 ▸ (@natBltTrueIff 7 21).mp rfl)
    have hOkNext := checkWireCertParamsSetGe7 (Nat.le_refl 7) hSet7' hOk13'
    refine ⟨ls13', mem, ?_, ?_, ?_, lsNext, hSet7', ?_⟩
    · unfold wasmCheckWireCertDisjointStep
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          (([.localGet 12, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
             .localGet 13, .i64Const 1, .i64And, .i64Const 1, .i64Eq,
             .i32And,
             .ifElse .empty [.i64Const 0, .localSet 14] []]) ++
           ([.localGet 12] ++ ([.i64Const 1] ++ ([.i64ShrU] ++ ([.localSet 12] ++
            ([.localGet 13] ++ ([.i64Const 1] ++ ([.i64ShrU] ++ [.localSet 13])))))))) = _
      rw [execInstrsAppend, hIfSet]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 12 _ hAfterOk.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64ShrU mod f pa 1 _ _ _ hPa (Nat.succ_lt_succ (Nat.zero_lt_succ 62))]; dsimp only
      rw [pow2Of1]
      rw [execInstrsAppend, execLocalSet mod f 12 (.i64 (pa / 2)) [] lsAfterIf ls12' mem hSet12']; dsimp only
      have h13'' : listGetOpt ls12' 13 = some (.i64 ps) :=
        Eq.trans (listGetOptSetNe _ _ 12 13 _ hSet12' (by decide)) hAfterOk.2.2.2.2.1
      rw [execInstrsAppend, execLocalGet mod f 13 _ h13'']; dsimp only
      rw [execInstrsAppend, execI64Const mod f 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64ShrU mod f ps 1 _ _ _ hPs (Nat.succ_lt_succ (Nat.zero_lt_succ 62))]; dsimp only
      rw [pow2Of1]
      exact execLocalSet mod f 13 (.i64 (ps / 2)) [] ls12' ls13' mem hSet13'
    · rw [listGetOptSetNe _ _ 13 7 _ hSet13' (by decide)]
      rw [listGetOptSetNe _ _ 12 7 _ hSet12' (by decide)]
      exact hAfterOk.2.1
    · rw [listGetOptSetNe _ _ 13 10 _ hSet13' (by decide)]
      rw [listGetOptSetNe _ _ 12 10 _ hSet12' (by decide)]
      exact hAfterOk.2.2.1
    · refine ⟨rfl, hOkNext,
        by
          rw [listGetOptSetNe _ _ 7 19 _ hSet7' (by decide)]
          rw [listGetOptSetNe _ _ 13 19 _ hSet13' (by decide)]
          rw [listGetOptSetNe _ _ 12 19 _ hSet12' (by decide)]
          exact hAfterOk.2.2.2.2.2.2.1,
        by
          rw [listGetOptSetNe _ _ 7 20 _ hSet7' (by decide)]
          rw [listGetOptSetNe _ _ 13 20 _ hSet13' (by decide)]
          rw [listGetOptSetNe _ _ 12 20 _ hSet12' (by decide)]
          exact hAfterOk.2.2.2.2.2.2.2,
        pa / 2, ps / 2, d && !condBoth, ?_, ?_, ?_, hDivLt pa hPa, hDivLt ps hPs, ?_⟩
      · rw [listGetOptSetNe _ _ 7 12 _ hSet7' (by decide)]
        rw [listGetOptSetNe _ _ 13 12 _ hSet13' (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet12'
      · rw [listGetOptSetNe _ _ 7 13 _ hSet7' (by decide)]
        exact listGetOptSetSelf _ _ _ _ hSet13'
      · rw [listGetOptSetNe _ _ 7 14 _ hSet7' (by decide)]
        rw [listGetOptSetNe _ _ 13 14 _ hSet13' (by decide)]
        rw [listGetOptSetNe _ _ 12 14 _ hSet12' (by decide)]
        exact hAfterOk.2.2.2.2.2.1
      · rw [Bool.and_assoc]
        change (d && (!condBoth && masksDisjointBits (nn - (i + 1)) (pa / 2) (ps / 2))) = _
        rw [← hUnfold]
        exact hEqMask
  obtain ⟨lsOut, mOut, hLoopEq, hm, hOkOut, h19Out, h20Out, pa, ps, d, _, _, h14, _, _, hEqMask⟩ := hLoop hStep
  have hDisjEq : d = masksDisjointBits nn pm sh := by
    have hM0 : masksDisjointBits 0 pa ps = true := rfl
    rw [Nat.sub_self, hM0, Bool.and_true] at hEqMask
    exact hEqMask
  subst mOut
  refine ⟨lsOut, ?_, hOkOut, ?_, h19Out, h20Out⟩
  · change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (([.localGet 0] ++ ([.i32WrapI64] ++ ([.localSet 10] ++
          ([.localGet 2] ++ ([.localSet 12] ++ ([.localGet 3] ++ ([.localSet 13] ++
           ([.i64Const 1] ++ [.localSet 14])))))))) ++
         wasmForLoop 7 10 wasmCheckWireCertDisjointStep) = _
    rw [execInstrsAppend]
    have hPre : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([.localGet 0] ++ ([.i32WrapI64] ++ ([.localSet 10] ++
          ([.localGet 2] ++ ([.localSet 12] ++ ([.localGet 3] ++ ([.localSet 13] ++
           ([.i64Const 1] ++ [.localSet 14])))))))) =
        .normal { stack := [], locals := lsD, mem := mem } := by
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
      rw [execInstrsAppend, execI32WrapI64 mod fuel nn [] ls0 mem hNnU32]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel 10 (.i32 nn) [] ls0 lsA mem hSet10]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 2 _ hOkA.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel 12 (.i64 pm) [] lsA lsB mem hSet12]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 3 _ hOkB.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel 13 (.i64 sh) [] lsB lsC mem hSet13]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 1 { stack := [], locals := lsC, mem := mem } (ltU64 1 rfl)]; dsimp only
      exact execLocalSet mod fuel 14 (.i64 1) [] lsC lsD mem hSet14
    rw [hPre]; dsimp only
    exact hLoopEq
  · rw [← hDisjEq]; exact h14

theorem checkWireCertEdgesOk (mod : WModule) (fuel nn anc pm sh ep op : Nat)
    (edges : List (Nat × Nat))
    (hNn : nn ≤ 64) (hPm : pm < u64Mod) (hSh : sh < u64Mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hFuel : edges.length + 1 ≤ fuel)
    (ls0 : List WVal) (mem : WMem)
    (hOk : checkWireCertParamsOk ls0 nn anc pm sh ep edges.length op)
    (hEdges : memHasEdges mem ep edges) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .i64Const 1, .localSet 15, .i64Const 1, .localSet 16 ] ++
           wasmForLoop 7 5 wasmCheckWireCertEdgeStep) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      checkWireCertParamsOk lsOut nn anc pm sh ep edges.length op ∧
      listGetOpt lsOut 14 = listGetOpt ls0 14 ∧
      listGetOpt lsOut 19 = listGetOpt ls0 19 ∧
      listGetOpt lsOut 20 = listGetOpt ls0 20 ∧
      listGetOpt lsOut 15 = some (.i64 (boolToNat (allBackwardClosed nn sh edges))) ∧
      listGetOpt lsOut 16 = some (.i64 (boolToNat (checkNoPolicyToShieldEdge nn pm sh edges))) := by
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
  have hNe32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  obtain ⟨lsA, hSet15, _⟩ := listSetSomeOfLt ls0 15 (.i64 1) (hOk.1 ▸ (@natBltTrueIff 15 21).mp rfl)
  have hOkA := checkWireCertParamsSetGe7 (natBleTrueIff 7 15 |>.mp rfl) hSet15 hOk
  obtain ⟨lsB, hSet16, _⟩ := listSetSomeOfLt lsA 16 (.i64 1) (hOkA.1 ▸ (@natBltTrueIff 16 21).mp rfl)
  have hOkB := checkWireCertParamsSetGe7 (natBleTrueIff 7 16 |>.mp rfl) hSet16 hOkA
  obtain ⟨lsInit, hSet7, _⟩ := listSetSomeOfLt lsB 7 (.i32 0) (hOkB.1 ▸ (@natBltTrueIff 7 21).mp rfl)
  have hOkInit := checkWireCertParamsSetGe7 (Nat.le_refl 7) hSet7 hOkB
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ checkWireCertParamsOk ls nn anc pm sh ep edges.length op ∧
    listGetOpt ls 14 = listGetOpt ls0 14 ∧
    listGetOpt ls 19 = listGetOpt ls0 19 ∧
    listGetOpt ls 20 = listGetOpt ls0 20 ∧
    ∃ (bwd nopts : Bool),
      listGetOpt ls 15 = some (.i64 (cond bwd 1 0)) ∧
      listGetOpt ls 16 = some (.i64 (cond nopts 1 0)) ∧
      (bwd && allBackwardClosed nn sh (listDrop i edges)) = allBackwardClosed nn sh edges ∧
      (nopts && checkNoPolicyToShieldEdge nn pm sh (listDrop i edges)) = checkNoPolicyToShieldEdge nn pm sh edges
  have h15Init : listGetOpt lsInit 15 = some (.i64 1) := by
    rw [listGetOptSetNe _ _ 7 15 _ hSet7 (by decide)]
    rw [listGetOptSetNe _ _ 16 15 _ hSet16 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet15
  have h16Init : listGetOpt lsInit 16 = some (.i64 1) := by
    rw [listGetOptSetNe _ _ 7 16 _ hSet7 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet16
  have hKeep (k : Nat) (hk15 : k ≠ 15) (hk16 : k ≠ 16) (hk7 : k ≠ 7) :
      listGetOpt lsInit k = listGetOpt ls0 k := by
    rw [listGetOptSetNe _ _ 7 k _ hSet7 hk7]
    rw [listGetOptSetNe _ _ 16 k _ hSet16 hk16]
    exact listGetOptSetNe _ _ 15 k _ hSet15 hk15
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hOkInit,
      hKeep 14 (by decide) (by decide) (by decide),
      hKeep 19 (by decide) (by decide) (by decide),
      hKeep 20 (by decide) (by decide) (by decide),
      true, true, h15Init, h16Init, rfl, rfl⟩
  have hFuel0 : edges.length + 1 + 0 ≤ fuel := by rw [Nat.add_zero]; exact hFuel
  have hLoop := execWasmForLoop mod 7 5 edges.length fuel wasmCheckWireCertEdgeStep Inv 0
    hNe32 hFuel0 lsB lsInit mem hSet7 hOkInit.2.2.2.2.2.2.1 hInv0
  have hStep : ∀ f i ls m,
      i < edges.length → 0 ≤ f → Inv i ls m →
      listGetOpt ls 7 = some (.i32 i) → listGetOpt ls 5 = some (.i32 edges.length) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmCheckWireCertEdgeStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 7 = some (.i32 i) ∧ listGetOpt ls' 5 = some (.i32 edges.length) ∧
        (∃ lsNext, listSet ls' 7 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi _ hInv h7 h5
    obtain ⟨hm, hOkL, h14L, h19L, h20L, bwd, nopts, h15L, h16L, hEqBwd, hEqNopts⟩ := hInv
    subst m
    obtain ⟨⟨u, v⟩, hEdgeGet⟩ := listGetOptExists edges i hi
    have hMemUV := hEdges i u v hEdgeGet
    have hU : u < u64Mod := loadU64LELt hMemUV.1
    have hV : v < u64Mod := loadU64LELt hMemUV.2
    have hI32 : i < u32Mod := Nat.lt_trans hi hNe32
    have hMul32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right (i * 16) 16)
        (Nat.le_trans (Nat.le_add_left (i * 16 + 16) ep) (by rw [← Nat.add_assoc]; exact edgeAddrBound hEdgesEnd hi)))
    have hAddr32 : ep + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 8) (edgeAddr0Bound hEdgesEnd hi))
    obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls 11 (.i32 (ep + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 11 21).mp rfl)
    have hOk11 := checkWireCertParamsSetGe7 (natBleTrueIff 7 11 |>.mp rfl) hSet11 hOkL
    obtain ⟨ls17, hSet17, _⟩ := listSetSomeOfLt ls11 17 (.i64 u) (hOk11.1 ▸ (@natBltTrueIff 17 21).mp rfl)
    have hOk17 := checkWireCertParamsSetGe7 (natBleTrueIff 7 17 |>.mp rfl) hSet17 hOk11
    obtain ⟨ls18, hSet18, _⟩ := listSetSomeOfLt ls17 18 (.i64 v) (hOk17.1 ▸ (@natBltTrueIff 18 21).mp rfl)
    have hOk18 := checkWireCertParamsSetGe7 (natBleTrueIff 7 18 |>.mp rfl) hSet18 hOk17
    have h11' : listGetOpt ls17 11 = some (.i32 (ep + i * 16)) := by
      rw [listGetOptSetNe _ _ 17 11 _ hSet17 (by decide)]
      exact listGetOptSetSelf _ _ _ _ hSet11
    have hLoad : execInstrs mod f { stack := [], locals := ls, mem := mem }
        [ .localGet 4, .localGet 7, .i32Const 16, .i32Mul, .i32Add, .localTee 11,
          .i64Load 0, .localSet 17, .localGet 11, .i64Load 8, .localSet 18 ] =
        .normal { stack := [], locals := ls18, mem := mem } := by
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          ([.localGet 4] ++ ([.localGet 7] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++
           ([.localTee 11] ++ ([.i64Load 0] ++ ([.localSet 17] ++
           ([.localGet 11] ++ ([.i64Load 8] ++ [.localSet 18])))))))))) = _
      rw [execInstrsAppend, execLocalGet mod f 4 _ hOkL.2.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 7 _ h7]; dsimp only
      rw [execInstrsAppend, execI32Const mod f 16 _ h16_32]; dsimp only
      rw [execInstrsAppend, execI32Mul mod f i 16 [.i32 ep] ls mem hI32 h16_32 hMul32]; dsimp only
      rw [execInstrsAppend, execI32Add mod f ep (i * 16) [] ls mem hEp32 hMul32 hAddr32]; dsimp only
      rw [execInstrsAppend, execLocalTee mod f 11 (.i32 (ep + i * 16)) [] ls ls11 mem hSet11]; dsimp only
      have hL0 : loadU64LE mem ((ep + i * 16) + 0) = some u := by rw [Nat.add_zero]; exact hMemUV.1
      rw [execInstrsAppend, execI64Load mod f 0 (ep + i * 16) u [] ls11 mem hAddr32 hL0]; dsimp only
      rw [execInstrsAppend, execLocalSet mod f 17 (.i64 u) [] ls11 ls17 mem hSet17]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 11 _ h11']; dsimp only
      rw [execInstrsAppend, execI64Load mod f 8 (ep + i * 16) v [] ls17 mem hAddr32 hMemUV.2]; dsimp only
      exact execLocalSet mod f 18 (.i64 v) [] ls17 ls18 mem hSet18
    have hKeep18 (k : Nat) (hk11 : k ≠ 11) (hk17 : k ≠ 17) (hk18 : k ≠ 18) :
        listGetOpt ls18 k = listGetOpt ls k := by
      rw [listGetOptSetNe _ _ 18 k _ hSet18 hk18]
      rw [listGetOptSetNe _ _ 17 k _ hSet17 hk17]
      exact listGetOptSetNe _ _ 11 k _ hSet11 hk11
    have h17_18 : listGetOpt ls18 17 = some (.i64 u) := by
      rw [listGetOptSetNe _ _ 18 17 _ hSet18 (by decide)]
      exact listGetOptSetSelf _ _ _ _ hSet17
    have h18_18 : listGetOpt ls18 18 = some (.i64 v) := listGetOptSetSelf _ _ _ _ hSet18
    have h15_18 : listGetOpt ls18 15 = some (.i64 (cond bwd 1 0)) :=
      Eq.trans (hKeep18 15 (by decide) (by decide) (by decide)) h15L
    have h16_18 : listGetOpt ls18 16 = some (.i64 (cond nopts 1 0)) :=
      Eq.trans (hKeep18 16 (by decide) (by decide) (by decide)) h16L
    have h7_18 : listGetOpt ls18 7 = some (.i32 i) :=
      Eq.trans (hKeep18 7 (by decide) (by decide) (by decide)) h7
    have h14_18 : listGetOpt ls18 14 = listGetOpt ls0 14 :=
      Eq.trans (hKeep18 14 (by decide) (by decide) (by decide)) h14L
    have h19_18 : listGetOpt ls18 19 = listGetOpt ls0 19 :=
      Eq.trans (hKeep18 19 (by decide) (by decide) (by decide)) h19L
    have h20_18 : listGetOpt ls18 20 = listGetOpt ls0 20 :=
      Eq.trans (hKeep18 20 (by decide) (by decide) (by decide)) h20L
    -- Step 2: bwd update
    let stepBwd : Bool := if bitAt sh v then Nat.blt u nn && bitAt sh u else true
    obtain ⟨ls15', hSet15', _⟩ := listSetSomeOfLt ls18 15 (.i64 0) (hOk18.1 ▸ (@natBltTrueIff 15 21).mp rfl)
    let lsBwd : List WVal := cond (bitAt sh v && !(Nat.blt u nn && bitAt sh u)) ls15' ls18
    have hBwdExec : execInstrs mod f { stack := [], locals := ls18, mem := mem }
        (wasmBitAt64 3 18 ++
         [.ifElse .empty
           ([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++
            [.i32And, .i32Eqz, .ifElse .empty [.i64Const 0, .localSet 15] []])
           []]) =
        .normal { stack := [], locals := lsBwd, mem := mem } := by
      rw [execInstrsAppend, execWasmBitAt64 mod f 3 18 _ sh v hOk18.2.2.2.2.1 h18_18 hSh hV]; dsimp only
      cases hShV : bitAt sh v with
      | false =>
        have hLsEq : lsBwd = ls18 := by dsimp only [lsBwd]; rw [hShV]; rfl
        rw [hLsEq]
        change execInstrs mod f { stack := .i32 0 :: [], locals := ls18, mem := mem } [.ifElse .empty _ []] = _
        rw [execIfElseFalse mod f 0 [] ls18 mem .empty _ [] rfl, execInstrsNil]
        rfl
      | true =>
        have hLsEq : lsBwd = cond (!(Nat.blt u nn && bitAt sh u)) ls15' ls18 := by
          dsimp only [lsBwd]; rw [hShV]; rfl
        rw [hLsEq]
        change execInstrs mod f { stack := .i32 1 :: [], locals := ls18, mem := mem } [.ifElse .empty _ []] = _
        have hThenBody : execInstrs mod f { stack := [], locals := ls18, mem := mem }
            (([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++ [.i32And]) ++
             ([.i32Eqz] ++ [.ifElse .empty [.i64Const 0, .localSet 15] []])) =
            .normal { stack := [], locals := cond (!(Nat.blt u nn && bitAt sh u)) ls15' ls18, mem := mem } := by
          have hLtU : execInstrs mod f { stack := [], locals := ls18, mem := mem } [.localGet 17, .localGet 0, .i64LtU] =
              .normal { stack := .i32 (cond (Nat.blt u nn) 1 0) :: [], locals := ls18, mem := mem } := by
            change execInstrs mod f _ ([.localGet 17] ++ ([.localGet 0] ++ [.i64LtU])) = _
            rw [execInstrsAppend, execLocalGet mod f 17 _ h17_18]; dsimp only
            rw [execInstrsAppend, execLocalGet mod f 0 _ hOk18.2.1]; dsimp only
            exact execI64LtU mod f u nn [] ls18 mem hU hNn64
          rw [execInstrsAppend, execInstrsAppend, execInstrsAppend]
          rw [hLtU]; dsimp only
          rw [execWasmBitAt64 mod f 3 17 _ sh u hOk18.2.2.2.2.1 h17_18 hSh hU]; dsimp only
          rw [execI32AndBool mod f (Nat.blt u nn) (bitAt sh u)]; dsimp only
          rw [execInstrsAppend, execI32EqzBool mod f (Nat.blt u nn && bitAt sh u)]; dsimp only
          cases hCond : !(Nat.blt u nn && bitAt sh u) with
          | false =>
            change execInstrs mod f { stack := [.i32 0], locals := ls18, mem := mem }
                [.ifElse .empty [.i64Const 0, .localSet 15] []] =
              .normal { stack := [], locals := ls18, mem := mem }
            rw [execIfElseFalse mod f 0 [] ls18 mem .empty [.i64Const 0, .localSet 15] [] rfl, execInstrsNil]
            rfl
          | true =>
            change execInstrs mod f { stack := [.i32 1], locals := ls18, mem := mem }
                [.ifElse .empty [.i64Const 0, .localSet 15] []] =
              .normal { stack := [], locals := ls15', mem := mem }
            have hTb : execInstrs mod f { stack := [], locals := ls18, mem := mem } [.i64Const 0, .localSet 15] =
                .normal { stack := [], locals := ls15', mem := mem } := by
              change execInstrs mod f _ ([.i64Const 0] ++ [.localSet 15]) = _
              rw [execInstrsAppend, execI64Const mod f 0 { stack := [], locals := ls18, mem := mem } u64ModPos]; dsimp only
              exact execLocalSet mod f 15 (.i64 0) [] ls18 ls15' mem hSet15'
            rw [execIfElseTrue mod f 1 [] ls18 mem .empty [.i64Const 0, .localSet 15] [] Nat.noConfusion, hTb]
            rfl
        have hBodyEq : ([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++
            [.i32And, .i32Eqz, .ifElse .empty [.i64Const 0, .localSet 15] []]) =
            (([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++ [.i32And]) ++
             ([.i32Eqz] ++ [.ifElse .empty [.i64Const 0, .localSet 15] []])) := by
          rw [appendAssoc]; rfl
        rw [execIfElseTrue mod f 1 [] ls18 mem .empty _ [] Nat.noConfusion, hBodyEq, hThenBody]
        rfl
    have hBwdOk : checkWireCertParamsOk lsBwd nn anc pm sh ep edges.length op ∧
        listGetOpt lsBwd 7 = some (.i32 i) ∧ listGetOpt lsBwd 14 = listGetOpt ls0 14 ∧
        listGetOpt lsBwd 16 = some (.i64 (cond nopts 1 0)) ∧ listGetOpt lsBwd 17 = some (.i64 u) ∧
        listGetOpt lsBwd 18 = some (.i64 v) ∧ listGetOpt lsBwd 19 = listGetOpt ls0 19 ∧
        listGetOpt lsBwd 20 = listGetOpt ls0 20 ∧
        listGetOpt lsBwd 15 = some (.i64 (cond (bwd && stepBwd) 1 0)) := by
      cases hShV : bitAt sh v with
      | false =>
        have hLsEq : lsBwd = ls18 := by dsimp only [lsBwd]; rw [hShV]; rfl
        have hSb : stepBwd = true := by dsimp only [stepBwd]; rw [hShV]; rfl
        rw [hLsEq, hSb, Bool.and_true]
        exact ⟨hOk18, h7_18, h14_18, h16_18, h17_18, h18_18, h19_18, h20_18, h15_18⟩
      | true =>
        cases hGood : Nat.blt u nn && bitAt sh u with
        | true =>
          have hLsEq : lsBwd = ls18 := by dsimp only [lsBwd]; rw [hShV, hGood]; rfl
          have hSb : stepBwd = true := by dsimp only [stepBwd]; rw [hShV, hGood]; rfl
          rw [hLsEq, hSb, Bool.and_true]
          exact ⟨hOk18, h7_18, h14_18, h16_18, h17_18, h18_18, h19_18, h20_18, h15_18⟩
        | false =>
          have hLsEq : lsBwd = ls15' := by dsimp only [lsBwd]; rw [hShV, hGood]; rfl
          have hSb : stepBwd = false := by dsimp only [stepBwd]; rw [hShV, hGood]; rfl
          rw [hLsEq, hSb, Bool.and_false]
          exact ⟨checkWireCertParamsSetGe7 (natBleTrueIff 7 15 |>.mp rfl) hSet15' hOk18,
            Eq.trans (listGetOptSetNe _ _ 15 7 _ hSet15' (by decide)) h7_18,
            Eq.trans (listGetOptSetNe _ _ 15 14 _ hSet15' (by decide)) h14_18,
            Eq.trans (listGetOptSetNe _ _ 15 16 _ hSet15' (by decide)) h16_18,
            Eq.trans (listGetOptSetNe _ _ 15 17 _ hSet15' (by decide)) h17_18,
            Eq.trans (listGetOptSetNe _ _ 15 18 _ hSet15' (by decide)) h18_18,
            Eq.trans (listGetOptSetNe _ _ 15 19 _ hSet15' (by decide)) h19_18,
            Eq.trans (listGetOptSetNe _ _ 15 20 _ hSet15' (by decide)) h20_18,
            listGetOptSetSelf _ _ _ _ hSet15'⟩
    -- Step 3: nopts update
    let badEdge : Bool := Nat.blt u nn && bitAt pm u && bitAt sh v
    let stepNopts : Bool := if badEdge then false else true
    obtain ⟨ls16', hSet16', _⟩ := listSetSomeOfLt lsBwd 16 (.i64 0) (hBwdOk.1.1 ▸ (@natBltTrueIff 16 21).mp rfl)
    let lsEnd : List WVal := cond badEdge ls16' lsBwd
    have hNoptsExec : execInstrs mod f { stack := [], locals := lsBwd, mem := mem }
        (([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 2 17 ++ [.i32And]) ++
         wasmBitAt64 3 18 ++ [.i32And, .ifElse .empty [.i64Const 0, .localSet 16] []]) =
        .normal { stack := [], locals := lsEnd, mem := mem } := by
      rw [execInstrsAppend, execInstrsAppend]
      rw [execInstrsAppend, execInstrsAppend]
      have hLtU : execInstrs mod f { stack := [], locals := lsBwd, mem := mem } [.localGet 17, .localGet 0, .i64LtU] =
          .normal { stack := .i32 (cond (Nat.blt u nn) 1 0) :: [], locals := lsBwd, mem := mem } := by
        change execInstrs mod f _ ([.localGet 17] ++ ([.localGet 0] ++ [.i64LtU])) = _
        rw [execInstrsAppend, execLocalGet mod f 17 _ hBwdOk.2.2.2.2.1]; dsimp only
        rw [execInstrsAppend, execLocalGet mod f 0 _ hBwdOk.1.2.1]; dsimp only
        exact execI64LtU mod f u nn [] lsBwd mem hU hNn64
      rw [hLtU]; dsimp only
      rw [execWasmBitAt64 mod f 2 17 _ pm u hBwdOk.1.2.2.2.1 hBwdOk.2.2.2.2.1 hPm hU]; dsimp only
      rw [execI32AndBool mod f (Nat.blt u nn) (bitAt pm u)]; dsimp only
      rw [execWasmBitAt64 mod f 3 18 _ sh v hBwdOk.1.2.2.2.2.1 hBwdOk.2.2.2.2.2.1 hSh hV]; dsimp only
      change execInstrs mod f
          { stack := .i32 (cond (bitAt sh v) 1 0) :: .i32 (cond (Nat.blt u nn && bitAt pm u) 1 0) :: [],
            locals := lsBwd, mem := mem }
          ([.i32And] ++ [.ifElse .empty [.i64Const 0, .localSet 16] []]) = _
      rw [execInstrsAppend, execI32AndBool mod f (Nat.blt u nn && bitAt pm u) (bitAt sh v)]; dsimp only
      cases hBadE : badEdge with
      | false =>
        have hLsEq : lsEnd = lsBwd := by dsimp only [lsEnd]; rw [hBadE]; rfl
        dsimp only [badEdge] at hBadE
        rw [hLsEq, hBadE]; dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] lsBwd mem .empty [.i64Const 0, .localSet 16] [] rfl, execInstrsNil]
        rfl
      | true =>
        have hLsEq : lsEnd = ls16' := by dsimp only [lsEnd]; rw [hBadE]; rfl
        dsimp only [badEdge] at hBadE
        rw [hLsEq, hBadE]; dsimp only [cond]
        have hTb : execInstrs mod f { stack := [], locals := lsBwd, mem := mem } [.i64Const 0, .localSet 16] =
            .normal { stack := [], locals := ls16', mem := mem } := by
          change execInstrs mod f _ ([.i64Const 0] ++ [.localSet 16]) = _
          rw [execInstrsAppend, execI64Const mod f 0 { stack := [], locals := lsBwd, mem := mem } u64ModPos]; dsimp only
          exact execLocalSet mod f 16 (.i64 0) [] lsBwd ls16' mem hSet16'
        rw [execIfElseTrue mod f 1 [] lsBwd mem .empty [.i64Const 0, .localSet 16] [] Nat.noConfusion, hTb]
        rfl
    have hEndOk : checkWireCertParamsOk lsEnd nn anc pm sh ep edges.length op ∧
        listGetOpt lsEnd 7 = some (.i32 i) ∧ listGetOpt lsEnd 14 = listGetOpt ls0 14 ∧
        listGetOpt lsEnd 15 = some (.i64 (cond (bwd && stepBwd) 1 0)) ∧
        listGetOpt lsEnd 16 = some (.i64 (cond (nopts && stepNopts) 1 0)) ∧
        listGetOpt lsEnd 19 = listGetOpt ls0 19 ∧ listGetOpt lsEnd 20 = listGetOpt ls0 20 := by
      cases hBad : badEdge with
      | false =>
        have hLsEq : lsEnd = lsBwd := by dsimp only [lsEnd]; rw [hBad]; rfl
        have hSn : stepNopts = true := by dsimp only [stepNopts]; rw [hBad]; rfl
        rw [hLsEq, hSn, Bool.and_true]
        exact ⟨hBwdOk.1, hBwdOk.2.1, hBwdOk.2.2.1, hBwdOk.2.2.2.2.2.2.2.2, hBwdOk.2.2.2.1,
          hBwdOk.2.2.2.2.2.2.1, hBwdOk.2.2.2.2.2.2.2.1⟩
      | true =>
        have hLsEq : lsEnd = ls16' := by dsimp only [lsEnd]; rw [hBad]; rfl
        have hSn : stepNopts = false := by dsimp only [stepNopts]; rw [hBad]; rfl
        rw [hLsEq, hSn, Bool.and_false]
        exact ⟨checkWireCertParamsSetGe7 (natBleTrueIff 7 16 |>.mp rfl) hSet16' hBwdOk.1,
          Eq.trans (listGetOptSetNe _ _ 16 7 _ hSet16' (by decide)) hBwdOk.2.1,
          Eq.trans (listGetOptSetNe _ _ 16 14 _ hSet16' (by decide)) hBwdOk.2.2.1,
          Eq.trans (listGetOptSetNe _ _ 16 15 _ hSet16' (by decide)) hBwdOk.2.2.2.2.2.2.2.2,
          listGetOptSetSelf _ _ _ _ hSet16',
          Eq.trans (listGetOptSetNe _ _ 16 19 _ hSet16' (by decide)) hBwdOk.2.2.2.2.2.2.1,
          Eq.trans (listGetOptSetNe _ _ 16 20 _ hSet16' (by decide)) hBwdOk.2.2.2.2.2.2.2.1⟩
    obtain ⟨lsNext, hSet7', _⟩ := listSetSomeOfLt lsEnd 7 (.i32 (i + 1)) (hEndOk.1.1 ▸ (@natBltTrueIff 7 21).mp rfl)
    have hOkNext := checkWireCertParamsSetGe7 (Nat.le_refl 7) hSet7' hEndOk.1
    have hDrop := listDropStep edges i (u, v) hEdgeGet
    refine ⟨lsEnd, mem, ?_, hEndOk.2.1, hEndOk.1.2.2.2.2.2.2.1, lsNext, hSet7', ?_⟩
    · unfold wasmCheckWireCertEdgeStep
      have hStepAssoc :
          ([.localGet 4, .localGet 7, .i32Const 16, .i32Mul, .i32Add, .localTee 11,
            .i64Load 0, .localSet 17, .localGet 11, .i64Load 8, .localSet 18] ++
           wasmBitAt64 3 18 ++
           [.ifElse .empty ([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++ [.i32And, .i32Eqz, .ifElse .empty [.i64Const 0, .localSet 15] []]) [],
            .localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 2 17 ++ [.i32And] ++ wasmBitAt64 3 18 ++
           [.i32And, .ifElse .empty [.i64Const 0, .localSet 16] []]) =
          ([.localGet 4, .localGet 7, .i32Const 16, .i32Mul, .i32Add, .localTee 11,
            .i64Load 0, .localSet 17, .localGet 11, .i64Load 8, .localSet 18] ++
           (wasmBitAt64 3 18 ++
            [.ifElse .empty ([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 3 17 ++ [.i32And, .i32Eqz, .ifElse .empty [.i64Const 0, .localSet 15] []]) []]) ++
           (([.localGet 17, .localGet 0, .i64LtU] ++ wasmBitAt64 2 17 ++ [.i32And]) ++
            wasmBitAt64 3 18 ++ [.i32And, .ifElse .empty [.i64Const 0, .localSet 16] []])) := by
        rw [appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc]
        rfl
      rw [hStepAssoc, execInstrsAppend, execInstrsAppend, hLoad]; dsimp only
      rw [hBwdExec]; dsimp only
      exact hNoptsExec
    · refine ⟨rfl, hOkNext,
        Eq.trans (listGetOptSetNe _ _ 7 14 _ hSet7' (by decide)) hEndOk.2.2.1,
        Eq.trans (listGetOptSetNe _ _ 7 19 _ hSet7' (by decide)) hEndOk.2.2.2.2.2.1,
        Eq.trans (listGetOptSetNe _ _ 7 20 _ hSet7' (by decide)) hEndOk.2.2.2.2.2.2,
        bwd && stepBwd, nopts && stepNopts,
        Eq.trans (listGetOptSetNe _ _ 7 15 _ hSet7' (by decide)) hEndOk.2.2.2.1,
        Eq.trans (listGetOptSetNe _ _ 7 16 _ hSet7' (by decide)) hEndOk.2.2.2.2.1,
        ?_, ?_⟩
      · rw [Bool.and_assoc]
        have hUnf : allBackwardClosed nn sh (listDrop i edges) = (stepBwd && allBackwardClosed nn sh (listDrop (i + 1) edges)) := by
          rw [hDrop]; rfl
        rw [← hUnf]; exact hEqBwd
      · rw [Bool.and_assoc]
        have hUnf : checkNoPolicyToShieldEdge nn pm sh (listDrop i edges) = (stepNopts && checkNoPolicyToShieldEdge nn pm sh (listDrop (i + 1) edges)) := by
          rw [hDrop]; rfl
        rw [← hUnf]; exact hEqNopts
  obtain ⟨lsOut, mOut, hLoopEq, hm, hOkOut, h14Out, h19Out, h20Out, bwd, nopts, h15Out, h16Out, hEqBwd, hEqNopts⟩ := hLoop hStep
  have hBwdEq : bwd = allBackwardClosed nn sh edges := by
    have hB0 : allBackwardClosed nn sh [] = true := rfl
    rw [listDropLength, hB0, Bool.and_true] at hEqBwd; exact hEqBwd
  have hNoptsEq : nopts = checkNoPolicyToShieldEdge nn pm sh edges := by
    have hN0 : checkNoPolicyToShieldEdge nn pm sh [] = true := rfl
    rw [listDropLength, hN0, Bool.and_true] at hEqNopts; exact hEqNopts
  subst mOut
  refine ⟨lsOut, ?_, hOkOut, h14Out, h19Out, h20Out, ?_, ?_⟩
  · rw [execInstrsAppend]
    have hPre : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        [.i64Const 1, .localSet 15, .i64Const 1, .localSet 16] =
        .normal { stack := [], locals := lsB, mem := mem } := by
      change execInstrs mod fuel _ ([.i64Const 1] ++ ([.localSet 15] ++ ([.i64Const 1] ++ [.localSet 16]))) = _
      rw [execInstrsAppend, execI64Const mod fuel 1 { stack := [], locals := ls0, mem := mem } (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalSet mod fuel 15 (.i64 1) [] ls0 lsA mem hSet15]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 1 { stack := [], locals := lsA, mem := mem } (ltU64 1 rfl)]; dsimp only
      exact execLocalSet mod fuel 16 (.i64 1) [] lsA lsB mem hSet16
    rw [hPre]; dsimp only
    exact hLoopEq
  · rw [← hBwdEq]; exact h15Out
  · rw [← hNoptsEq]; exact h16Out

private theorem leMaxLeft (a b : Nat) : a ≤ max a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_trans le (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_of_eq (if_neg notLe).symm

private theorem leMaxRight (a b : Nat) : b ≤ max a b :=
  match Nat.decLe a b with
  | isTrue le => Nat.le_of_eq (if_pos le).symm
  | isFalse notLe => Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le notLe)) (Nat.le_of_eq (if_neg notLe).symm)

theorem execCheckWireCertBodyOk (mod : WModule) (fuel : Nat)
    (nn anc pm sh ep op : Nat) (edges : List (Nat × Nat))
    (hNn : nn ≤ 64) (hAnc : anc < u64Mod) (hPm : pm < u64Mod) (hSh : sh < u64Mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : edges.length = 0 ∨ ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : max nn edges.length + 1 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges) :
    ∃ lsOut memOut,
      execInstrs mod fuel
          { stack := [],
            locals := [.i64 nn, .i64 anc, .i64 pm, .i64 sh, .i32 ep, .i32 edges.length, .i32 op] ++
              fnCheckWireCert.locals.map wValDefault,
            mem := mem }
          wasmCheckWireCertBody =
        .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 56) memPageBytes ∧
      memHasWireCert memOut op {
        numNodes := nn
        anchor := anc
        policyMask := pm
        shieldMask := sh
        edges := edges
      } := by
  let ls0 : List WVal :=
    [.i64 nn, .i64 anc, .i64 pm, .i64 sh, .i32 ep, .i32 edges.length, .i32 op] ++
    fnCheckWireCert.locals.map wValDefault
  have hOk0 : checkWireCertParamsOk ls0 nn anc pm sh ep edges.length op :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hOp32 : op < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right op _) hOutEnd)
  have hFuelNn : nn + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_right (leMaxLeft nn edges.length) 1) hFuel
  have hFuelEd : edges.length + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_right (leMaxRight nn edges.length) 1) hFuel
  obtain ⟨ls1, hGuards, hOk1⟩ := checkWireCertGuardsOk mod fuel nn anc pm sh ep edges.length op
    hNn hEdgesEnd hOutEnd hDisj ls0 mem hOk0
  obtain ⟨ls2, hSet19, _⟩ := listSetSomeOfLt ls1 19 (.i64 (boolToNat (Nat.blt anc nn))) (hOk1.1 ▸ (@natBltTrueIff 19 21).mp rfl)
  have hOk2 := checkWireCertParamsSetGe7 (natBleTrueIff 7 19 |>.mp rfl) hSet19 hOk1
  obtain ⟨ls3, hSet20, _⟩ := listSetSomeOfLt ls2 20 (.i64 (boolToNat (bitAt sh anc))) (hOk2.1 ▸ (@natBltTrueIff 20 21).mp rfl)
  have hOk3 := checkWireCertParamsSetGe7 (natBleTrueIff 7 20 |>.mp rfl) hSet20 hOk2
  have h19_3 : listGetOpt ls3 19 = some (.i64 (boolToNat (Nat.blt anc nn))) := by
    rw [listGetOptSetNe _ _ 20 19 _ hSet20 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet19
  have h20_3 : listGetOpt ls3 20 = some (.i64 (boolToNat (bitAt sh anc))) :=
    listGetOptSetSelf _ _ _ _ hSet20
  have hScalars : execInstrs mod fuel { stack := [], locals := ls1, mem := mem }
      ([ .localGet 1, .localGet 0, .i64LtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 19 ] ++
       wasmBitAt64 3 1 ++
       [ .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 20 ]) =
      .normal { stack := [], locals := ls3, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls1, mem := mem }
        (([.localGet 1] ++ ([.localGet 0] ++ ([.i64LtU] ++ ([.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]] ++ [.localSet 19])))) ++
         (wasmBitAt64 3 1 ++ ([.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]] ++ [.localSet 20]))) = _
    rw [execInstrsAppend]
    have hPart1 : execInstrs mod fuel { stack := [], locals := ls1, mem := mem }
        ([.localGet 1] ++ ([.localGet 0] ++ ([.i64LtU] ++ ([.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]] ++ [.localSet 19])))) =
        .normal { stack := [], locals := ls2, mem := mem } := by
      rw [execInstrsAppend, execLocalGet mod fuel 1 _ hOk1.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk1.2.1]; dsimp only
      rw [execInstrsAppend, execI64LtU mod fuel anc nn [] ls1 mem hAnc hNn64]; dsimp only
      rw [execInstrsAppend, execBoolToI64 mod fuel (Nat.blt anc nn) 1 0 [] ls1 mem (ltU64 1 rfl) u64ModPos]; dsimp only
      exact execLocalSet mod fuel 19 (.i64 (boolToNat (Nat.blt anc nn))) [] ls1 ls2 mem hSet19
    rw [hPart1]; dsimp only
    rw [execInstrsAppend, execWasmBitAt64 mod fuel 3 1 _ sh anc hOk2.2.2.2.2.1 hOk2.2.2.1 hSh hAnc]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel (bitAt sh anc) 1 0 [] ls2 mem (ltU64 1 rfl) u64ModPos]; dsimp only
    exact execLocalSet mod fuel 20 (.i64 (boolToNat (bitAt sh anc))) [] ls2 ls3 mem hSet20
  obtain ⟨ls4, hDisjExec, hOk4, h14_4, h19_4, h20_4⟩ :=
    checkWireCertDisjointOk mod fuel nn anc pm sh ep edges.length op hNn hPm hSh hFuelNn ls3 mem hOk3
  rw [h19_3] at h19_4
  rw [h20_3] at h20_4
  obtain ⟨ls5, hEdgesExec, hOk5, h14_5, h19_5, h20_5, h15_5, h16_5⟩ :=
    checkWireCertEdgesOk mod fuel nn anc pm sh ep op edges hNn hPm hSh hEdgesEnd hFuelEd ls4 mem hOk4 hEdges
  rw [h14_4] at h14_5
  rw [h19_4] at h19_5
  rw [h20_4] at h20_5
  let bAncIn := Nat.blt anc nn
  let bAncSh := bitAt sh anc
  let bDisj := masksDisjointBits nn pm sh
  let bBwd := allBackwardClosed nn sh edges
  let bNopts := checkNoPolicyToShieldEdge nn pm sh edges
  let bCut := bAncIn && bAncSh && bDisj && bBwd
  let bTaint := bDisj && bNopts
  have hOpBound (k : Nat) (hk : k + 8 ≤ 56) : op + k + 8 ≤ memPageBytes := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk op) hOutEnd
  obtain ⟨m1, hSt1, hP1, hL1, hPre1, hPost1⟩ := storeU64LEMemory hPages (hOpBound 0 (natBleTrueIff 8 56 |>.mp rfl)) (val := boolToNat bAncIn)
  have hP1Ge : 1 ≤ m1.pages := hP1 ▸ hPages
  obtain ⟨m2, hSt2, hP2, hL2, hPre2, hPost2⟩ := storeU64LEMemory hP1Ge (hOpBound 8 (natBleTrueIff 16 56 |>.mp rfl)) (val := boolToNat bAncSh)
  have hP2Ge : 1 ≤ m2.pages := hP2 ▸ hP1Ge
  obtain ⟨m3, hSt3, hP3, hL3, hPre3, hPost3⟩ := storeU64LEMemory hP2Ge (hOpBound 16 (natBleTrueIff 24 56 |>.mp rfl)) (val := boolToNat bDisj)
  have hP3Ge : 1 ≤ m3.pages := hP3 ▸ hP2Ge
  obtain ⟨m4, hSt4, hP4, hL4, hPre4, hPost4⟩ := storeU64LEMemory hP3Ge (hOpBound 24 (natBleTrueIff 32 56 |>.mp rfl)) (val := boolToNat bBwd)
  have hP4Ge : 1 ≤ m4.pages := hP4 ▸ hP3Ge
  obtain ⟨m5, hSt5, hP5, hL5, hPre5, hPost5⟩ := storeU64LEMemory hP4Ge (hOpBound 32 (natBleTrueIff 40 56 |>.mp rfl)) (val := boolToNat bNopts)
  have hP5Ge : 1 ≤ m5.pages := hP5 ▸ hP4Ge
  obtain ⟨m6, hSt6, hP6, hL6, hPre6, hPost6⟩ := storeU64LEMemory hP5Ge (hOpBound 40 (natBleTrueIff 48 56 |>.mp rfl)) (val := boolToNat bCut)
  have hP6Ge : 1 ≤ m6.pages := hP6 ▸ hP5Ge
  obtain ⟨m7, hSt7, hP7, hL7, hPre7, hPost7⟩ := storeU64LEMemory hP6Ge (hOpBound 48 (Nat.le_refl 56)) (val := boolToNat bTaint)
  have hWrite : execInstrs mod fuel { stack := [], locals := ls5, mem := mem } wasmCheckWireCertWriteOut =
      .normal { stack := [.i64 1], locals := ls5, mem := m7 } := by
    unfold wasmCheckWireCertWriteOut
    change execInstrs mod fuel { stack := [], locals := ls5, mem := mem }
        (([.localGet 6] ++ ([.localGet 19] ++ [.i64Store 0])) ++
         ([.localGet 6] ++ ([.localGet 20] ++ [.i64Store 8])) ++
         ([.localGet 6] ++ ([.localGet 14] ++ [.i64Store 16])) ++
         ([.localGet 6] ++ ([.localGet 15] ++ [.i64Store 24])) ++
         ([.localGet 6] ++ ([.localGet 16] ++ [.i64Store 32])) ++
         ([.localGet 6] ++ ([.localGet 19] ++ ([.localGet 20] ++ ([.i64And] ++
           ([.localGet 14] ++ ([.i64And] ++ ([.localGet 15] ++ ([.i64And] ++ [.i64Store 40])))))))) ++
         ([.localGet 6] ++ ([.localGet 14] ++ ([.localGet 16] ++ ([.i64And] ++ [.i64Store 48])))) ++
         [.i64Const 1]) = _
    rw [execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend]
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 19 _ h19_5]; dsimp only
    rw [execI64Store mod fuel 0 op (boolToNat bAncIn) [] ls5 mem m1 hOp32 (boolToNatLtU64 _) hSt1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 20 _ h20_5]; dsimp only
    rw [execI64Store mod fuel 8 op (boolToNat bAncSh) [] ls5 m1 m2 hOp32 (boolToNatLtU64 _) hSt2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 14 _ h14_5]; dsimp only
    rw [execI64Store mod fuel 16 op (boolToNat bDisj) [] ls5 m2 m3 hOp32 (boolToNatLtU64 _) hSt3]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 15 _ h15_5]; dsimp only
    rw [execI64Store mod fuel 24 op (boolToNat bBwd) [] ls5 m3 m4 hOp32 (boolToNatLtU64 _) hSt4]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 16 _ h16_5]; dsimp only
    rw [execI64Store mod fuel 32 op (boolToNat bNopts) [] ls5 m4 m5 hOp32 (boolToNatLtU64 _) hSt5]; dsimp only
    have hMaskEq (b : Bool) : i64Mask (boolToNat b) = boolToNat b := i64MaskId (boolToNatLtU64 b)
    have hAndNat (b1 b2 : Bool) : bitAnd64 (boolToNat b1) (boolToNat b2) = boolToNat (b1 && b2) :=
      bitAnd64CondBool b1 b2
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 19 _ h19_5]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 20 _ h20_5]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel (boolToNat bAncIn) (boolToNat bAncSh) _ ls5 m5 (boolToNatLtU64 _) (boolToNatLtU64 _), hAndNat]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 14 _ h14_5]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel (boolToNat (bAncIn && bAncSh)) (boolToNat bDisj) _ ls5 m5 (boolToNatLtU64 _) (boolToNatLtU64 _), hAndNat]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 15 _ h15_5]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel (boolToNat (bAncIn && bAncSh && bDisj)) (boolToNat bBwd) _ ls5 m5 (boolToNatLtU64 _) (boolToNatLtU64 _), hAndNat]; dsimp only
    rw [execI64Store mod fuel 40 op (boolToNat bCut) [] ls5 m5 m6 hOp32 (boolToNatLtU64 _) hSt6]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 6 _ hOk5.2.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 14 _ h14_5]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 16 _ h16_5]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel (boolToNat bDisj) (boolToNat bNopts) _ ls5 m6 (boolToNatLtU64 _) (boolToNatLtU64 _), hAndNat]; dsimp only
    rw [execI64Store mod fuel 48 op (boolToNat bTaint) [] ls5 m6 m7 hOp32 (boolToNatLtU64 _) hSt7]; dsimp only
    exact execI64Const mod fuel 1 { stack := [], locals := ls5, mem := m7 } (ltU64 1 rfl)
  refine ⟨ls5, m7, ?_, Eq.trans hP7 (Eq.trans hP6 (Eq.trans hP5 (Eq.trans hP4 (Eq.trans hP3 (Eq.trans hP2 hP1))))), ?_, ?_, ?_⟩
  · unfold wasmCheckWireCertBody
    have hBodyAssoc :
        (wasmCheckWireCertGuards ++
         [.localGet 1, .localGet 0, .i64LtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 19] ++
         wasmBitAt64 3 1 ++
         [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 20,
          .localGet 0, .i32WrapI64, .localSet 10, .localGet 2, .localSet 12, .localGet 3, .localSet 13, .i64Const 1, .localSet 14] ++
         wasmForLoop 7 10 wasmCheckWireCertDisjointStep ++
         [.i64Const 1, .localSet 15, .i64Const 1, .localSet 16] ++
         wasmForLoop 7 5 wasmCheckWireCertEdgeStep ++
         wasmCheckWireCertWriteOut) =
        (wasmCheckWireCertGuards ++
         (([.localGet 1, .localGet 0, .i64LtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 19] ++
           wasmBitAt64 3 1 ++
           [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .localSet 20]) ++
          (([.localGet 0, .i32WrapI64, .localSet 10, .localGet 2, .localSet 12, .localGet 3, .localSet 13, .i64Const 1, .localSet 14] ++
            wasmForLoop 7 10 wasmCheckWireCertDisjointStep) ++
           (([.i64Const 1, .localSet 15, .i64Const 1, .localSet 16] ++
             wasmForLoop 7 5 wasmCheckWireCertEdgeStep) ++
            wasmCheckWireCertWriteOut)))) := by
      rw [appendAssoc, appendAssoc, appendAssoc, appendAssoc]
      rfl
    rw [hBodyAssoc, execInstrsAppend, hGuards]; dsimp only
    rw [execInstrsAppend, hScalars]; dsimp only
    rw [execInstrsAppend, hDisjExec]; dsimp only
    rw [execInstrsAppend, hEdgesExec]; dsimp only
    exact hWrite
  · exact memPreservesRangeTrans hPre1
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 8) hPre2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 16) hPre3)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 24) hPre4)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 32) hPre5)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 40) hPre6)
        (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 48) hPre7))))))
  · have ha (d : Nat) (hd : d ≤ 56) : op + d ≤ op + 56 := Nat.add_le_add_left hd op
    exact memPreservesRangeTrans (memPreservesRangeOfSub (ha 8 (natBleTrueIff 8 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost1)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 16 (natBleTrueIff 16 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 24 (natBleTrueIff 24 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost3)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 32 (natBleTrueIff 32 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost4)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 40 (natBleTrueIff 40 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost5)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 48 (natBleTrueIff 48 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost6)
        hPost7)))))
  · have hMaskEq (b : Bool) : i64Mask (boolToNat b) = boolToNat b := i64MaskId (boolToNatLtU64 b)
    rw [hMaskEq] at hL1 hL2 hL3 hL4 hL5 hL6 hL7
    have hD (j k : Nat) (hjk : j + 8 ≤ k) {mA mB : WMem} {val : Nat}
        (hSt : storeU64LE mA (op + k) val = some mB) :
        loadU64LE mB (op + j) = loadU64LE mA (op + j) :=
      loadU64LEStoreU64LEDisjoint hSt (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hjk op))
    have h0 : loadU64LE m7 (op + 0) = some (boolToNat bAncIn) := by
      rw [hD 0 48 (natBleTrueIff 8 48 |>.mp rfl) hSt7,
          hD 0 40 (natBleTrueIff 8 40 |>.mp rfl) hSt6,
          hD 0 32 (natBleTrueIff 8 32 |>.mp rfl) hSt5,
          hD 0 24 (natBleTrueIff 8 24 |>.mp rfl) hSt4,
          hD 0 16 (natBleTrueIff 8 16 |>.mp rfl) hSt3,
          hD 0 8 (Nat.le_refl 8) hSt2]; exact hL1
    have h8 : loadU64LE m7 (op + 8) = some (boolToNat bAncSh) := by
      rw [hD 8 48 (natBleTrueIff 16 48 |>.mp rfl) hSt7,
          hD 8 40 (natBleTrueIff 16 40 |>.mp rfl) hSt6,
          hD 8 32 (natBleTrueIff 16 32 |>.mp rfl) hSt5,
          hD 8 24 (natBleTrueIff 16 24 |>.mp rfl) hSt4,
          hD 8 16 (Nat.le_refl 16) hSt3]; exact hL2
    have h16 : loadU64LE m7 (op + 16) = some (boolToNat bDisj) := by
      rw [hD 16 48 (natBleTrueIff 24 48 |>.mp rfl) hSt7,
          hD 16 40 (natBleTrueIff 24 40 |>.mp rfl) hSt6,
          hD 16 32 (natBleTrueIff 24 32 |>.mp rfl) hSt5,
          hD 16 24 (Nat.le_refl 24) hSt4]; exact hL3
    have h24 : loadU64LE m7 (op + 24) = some (boolToNat bBwd) := by
      rw [hD 24 48 (natBleTrueIff 32 48 |>.mp rfl) hSt7,
          hD 24 40 (natBleTrueIff 32 40 |>.mp rfl) hSt6,
          hD 24 32 (Nat.le_refl 32) hSt5]; exact hL4
    have h32 : loadU64LE m7 (op + 32) = some (boolToNat bNopts) := by
      rw [hD 32 48 (natBleTrueIff 40 48 |>.mp rfl) hSt7,
          hD 32 40 (Nat.le_refl 40) hSt6]; exact hL5
    have h40 : loadU64LE m7 (op + 40) = some (boolToNat bCut) := by
      rw [hD 40 48 (Nat.le_refl 48) hSt7]; exact hL6
    exact ⟨h0, h8, h16, h24, h32, h40, hL7⟩

/-! ### 3.5 `eval_cut_bitmask` (`fnIdx 18`) Fixed-Point Solver & Refinement -/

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
  | succ f =>
    change WStepResult.normal { stack := .i32 (wGeU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem writeClosureStepLt {cl u v : Nat} (hcl : cl < u64Mod) :
    writeClosureStep cl u v < u64Mod := by
  unfold writeClosureStep
  cases hB : (Nat.blt u 64 && Nat.blt v 64) with
  | false => exact hcl
  | true =>
    have hv64 : v < 64 := natBltTrueIff.mp (andTrueIff.mp hB).2
    cases bitAt cl u with
    | false => exact hcl
    | true =>
      change bitSet cl v < u64Mod
      rw [← bitOr64Shl1EqBitSet hcl hv64]
      exact bitOr64Lt hcl (wShl64Lt 1 v)

theorem backwardShieldStepLt {sh u v : Nat} (hsh : sh < u64Mod) :
    backwardShieldStep sh u v < u64Mod := by
  unfold backwardShieldStep
  cases hB : (Nat.blt u 64 && Nat.blt v 64) with
  | false => exact hsh
  | true =>
    have hu64 : u < 64 := natBltTrueIff.mp (andTrueIff.mp hB).1
    cases bitAt sh v with
    | false => exact hsh
    | true =>
      change bitSet sh u < u64Mod
      rw [← bitOr64Shl1EqBitSet hsh hu64]
      exact bitOr64Lt hsh (wShl64Lt 1 u)

theorem edgeDoesNotCrossLt (pm sh u v : Nat) :
    edgeDoesNotCross pm sh u v < u64Mod := by
  unfold edgeDoesNotCross
  cases (Nat.blt u 64 && Nat.blt v 64) with
  | false => exact u64ModPos
  | true =>
    cases (bitAt pm u && bitAt sh v) with
    | false => exact ltU64 1 rfl
    | true => exact u64ModPos

theorem bitmapAirgapOkLt (pm sh am cl : Nat) :
    bitmapAirgapOk pm sh am cl < u64Mod := by
  unfold bitmapAirgapOk
  cases natEq (bitAnd64 sh am) 0 with
  | true => exact u64ModPos
  | false =>
    cases Nat.blt 0 (bitAnd64 cl am) with
    | true => exact u64ModPos
    | false => exact boolToNatLtU64 _

theorem modOkCall7CheckWireCert {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 a4 a5 a6 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut : List WVal,
      execInstrs mod fuel
        { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i32 a4, .i32 a5, .i32 a6] ++ fn.locals.map wValDefault, mem := mem }
        fn.body = .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1)
        { stack := .i32 a6 :: .i32 a5 :: .i32 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem }
        [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i32 a4, .i32 a5, .i32 a6] ++ fn.locals.map wValDefault, mem := mem }
      fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody
  rw [hB]; rfl

def evalCutCallReady (mod : WModule) : Prop :=
  mod.types = wasmTypes ∧
  listGetOpt mod.funcs fnIdxWriteClosureStep = some fnWriteClosureStep ∧
  listGetOpt mod.funcs fnIdxBackwardShieldStep = some fnBackwardShieldStep ∧
  listGetOpt mod.funcs fnIdxEdgeDoesNotCross = some fnEdgeDoesNotCross ∧
  listGetOpt mod.funcs fnIdxBitmapAirgapOk = some fnBitmapAirgapOk ∧
  listGetOpt mod.funcs fnIdxCheckWireCert = some fnCheckWireCert

def wasmEvalCutGuards : List WInstr :=
  [ .localGet 0, .i64Const 64, .i64GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 2, .localGet 0, .i64GeU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 3, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 4, .i32Const 4096, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 3, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 6,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 5, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 5, .i32Const 56, .i32Add, .localTee 7,
    .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 4, .i32Const 0, .i32GtU,
    .localGet 3, .localGet 7, .i32LtU, .i32And,
    .localGet 5, .localGet 6, .i32LtU, .i32And,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmEvalCutBoundStep : List WInstr :=
  [ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
    .i64Load 0, .localSet 12,
    .localGet 9, .i64Load 8, .localSet 13,
    .localGet 12, .localGet 0, .i64GeU,
    .localGet 13, .localGet 0, .i64GeU,
    .i32Or,
    .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmEvalCutPassStep : List WInstr :=
  [ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
    .i64Load 0, .localSet 12,
    .localGet 9, .i64Load 8, .localSet 13,
    .localGet 16, .localGet 12, .localGet 13, .call fnIdxWriteClosureStep, .localSet 16,
    .localGet 17, .localGet 12, .localGet 13, .call fnIdxBackwardShieldStep, .localSet 17 ]

def wasmEvalCutOuterStep : List WInstr :=
  [ .localGet 14, .localSet 16,
    .localGet 15, .localSet 17 ] ++
  wasmForLoop 8 4 wasmEvalCutPassStep ++
  [ .localGet 16, .localGet 14, .i64Eq,
    .localGet 17, .localGet 15, .i64Eq,
    .i32And, .brIf 1,
    .localGet 16, .localSet 14,
    .localGet 17, .localSet 15 ]

def wasmEvalCutSafeStep : List WInstr :=
  [ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
    .i64Load 0, .localSet 12,
    .localGet 9, .i64Load 8, .localSet 13,
    .localGet 1, .localGet 15, .localGet 12, .localGet 13,
    .call fnIdxEdgeDoesNotCross, .i64Const 1, .i64Ne,
    .ifElse .empty [.i64Const 0, .localSet 18] [] ]

def wasmEvalCutWriteOut : List WInstr :=
  [ .localGet 5, .localGet 20, .i64Const 1, .i64Eq,
    .localGet 18, .i64Const 1, .i64Eq, .i32And,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0], .i64Store 0,
    .localGet 5, .localGet 14, .i64Store 8,
    .localGet 5, .localGet 15, .i64Store 16,
    .localGet 5, .localGet 18, .i64Store 24,
    .localGet 5, .localGet 21, .i64Store 32,
    .localGet 5, .localGet 22, .i64Store 40,
    .localGet 5, .localGet 0, .i64Store 48,
    .i64Const 1 ]

def wasmEvalCutBody : List WInstr :=
  wasmEvalCutGuards ++
  wasmForLoop 8 4 wasmEvalCutBoundStep ++
  [ .i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
    .localGet 1, .localSet 14,
    .localGet 19, .localSet 15,
    .localGet 4, .i32Const 2, .i32Add, .localSet 11 ] ++
  wasmForLoop 10 11 wasmEvalCutOuterStep ++
  [ .i64Const 1, .localSet 18 ] ++
  wasmForLoop 8 4 wasmEvalCutSafeStep ++
  [ .localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
    .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
    .call fnIdxCheckWireCert, .drop,
    .localGet 5, .i64Load 40, .localSet 21,
    .localGet 5, .i64Load 48, .localSet 22 ] ++
  wasmEvalCutWriteOut

def fnEvalCutBitmask : WFunc :=
  { typeIdx := 7
    locals := [ .i32, .i32, .i32, .i32, .i32, .i32,
                .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64 ]
    body := wasmEvalCutBody }

def evalCutParamsOk (ls : List WVal) (nn pm anc ep ne op : Nat) : Prop :=
  ls.length = 23 ∧
  listGetOpt ls 0 = some (.i64 nn) ∧
  listGetOpt ls 1 = some (.i64 pm) ∧
  listGetOpt ls 2 = some (.i64 anc) ∧
  listGetOpt ls 3 = some (.i32 ep) ∧
  listGetOpt ls 4 = some (.i32 ne) ∧
  listGetOpt ls 5 = some (.i32 op)

theorem evalCutParamsSetGe6 {ls ls' : List WVal} {k : Nat} {v : WVal}
    {nn pm anc ep ne op : Nat}
    (hk : 6 ≤ k) (hSet : listSet ls k v = some ls')
    (hOk : evalCutParamsOk ls nn pm anc ep ne op) :
    evalCutParamsOk ls' nn pm anc ep ne op := by
  have hLen := listSetLength ls ls' k v hSet
  have hNe (j : Nat) (hj : j < 6) : j ≠ k := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hj hk) (h ▸ Nat.le_refl k)
  exact ⟨Eq.trans hLen hOk.1,
    Eq.trans (listGetOptSetNe ls ls' k 0 v hSet (hNe 0 (@natBltTrueIff 0 6 |>.mp rfl))) hOk.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 1 v hSet (hNe 1 (@natBltTrueIff 1 6 |>.mp rfl))) hOk.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 2 v hSet (hNe 2 (@natBltTrueIff 2 6 |>.mp rfl))) hOk.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 3 v hSet (hNe 3 (@natBltTrueIff 3 6 |>.mp rfl))) hOk.2.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 4 v hSet (hNe 4 (@natBltTrueIff 4 6 |>.mp rfl))) hOk.2.2.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 5 v hSet (hNe 5 (@natBltTrueIff 5 6 |>.mp rfl))) hOk.2.2.2.2.2.2⟩

theorem evalCutGuardsOk (mod : WModule) (fuel : Nat)
    (nn pm anc ep ne op : Nat)
    (hNn : nn ≤ 64)
    (hAnc : anc < nn)
    (hEdgesEnd : ep + ne * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : ne = 0 ∨ ep + ne * 16 ≤ op ∨ op + 56 ≤ ep)
    (ls : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls nn pm anc ep ne op) :
    ∃ ls1, execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmEvalCutGuards =
        .normal { stack := [], locals := ls1, mem := mem } ∧
      evalCutParamsOk ls1 nn pm anc ep ne op := by
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hAnc64 : anc < u64Mod := Nat.lt_trans hAnc hNn64
  have hNeLe : ne ≤ 4096 := edgesLenLe4096OfEnd hEdgesEnd
  have hEpLe : ep ≤ memPageBytes := Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd
  have hOpLe : op ≤ memPageBytes := Nat.le_trans (Nat.le_add_right op _) hOutEnd
  have hEp32 : ep < u32Mod := ltU32OfLePage hEpLe
  have hNe32 : ne < u32Mod := ltU32OfLe4096 hNeLe
  have hOp32 : op < u32Mod := ltU32OfLePage hOpLe
  have hEdgesEnd32 : ep + ne * 16 < u32Mod := ltU32OfLePage hEdgesEnd
  have hOutEnd32 : op + 56 < u32Mod := ltU32OfLePage hOutEnd
  have hMul32 : ne * 16 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  have h56_32 : 56 < u32Mod := ltU32OfLePage (natBleTrueIff 56 65536 |>.mp rfl)
  have h4096_32 : 4096 < u32Mod := ltU32OfLePage (natBleTrueIff 4096 65536 |>.mp rfl)
  have h65536_32 : 65536 < u32Mod := ltU32OfLePage (Nat.le_refl 65536)
  have hLen23 : ls.length = 23 := hOk.1
  obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls 6 (.i32 (ep + ne * 16)) (hLen23 ▸ (@natBltTrueIff 6 23).mp rfl)
  have hOk6 := evalCutParamsSetGe6 (Nat.le_refl 6) hSet6 hOk
  obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i32 (op + 56)) (hOk6.1 ▸ (@natBltTrueIff 7 23).mp rfl)
  have hOk7 := evalCutParamsSetGe6 (natBleTrueIff 6 7 |>.mp rfl) hSet7 hOk6
  have h6 : listGetOpt ls7 6 = some (.i32 (ep + ne * 16)) := by
    rw [listGetOptSetNe ls6 ls7 7 6 _ hSet7 (by decide)]
    exact listGetOptSetSelf _ _ _ _ hSet6
  have h7 : listGetOpt ls7 7 = some (.i32 (op + 56)) := listGetOptSetSelf _ _ _ _ hSet7
  have hGt64 : Nat.blt 64 nn = false := by
    cases hB : Nat.blt 64 nn with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hNn)
  have hGeAnc : Nat.ble nn anc = false := by
    cases hB : Nat.ble nn anc with
    | false => rfl
    | true => exact absurd (natBleTrueIff _ _ |>.mp hB) (Nat.not_le_of_gt hAnc)
  have hGtEp : Nat.blt 65536 ep = false := by
    cases hB : Nat.blt 65536 ep with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hEpLe)
  have hGtNe : Nat.blt 4096 ne = false := by
    cases hB : Nat.blt 4096 ne with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hNeLe)
  have hGtEe : Nat.blt 65536 (ep + ne * 16) = false := by
    cases hB : Nat.blt 65536 (ep + ne * 16) with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hEdgesEnd)
  have hGtOp : Nat.blt 65536 op = false := by
    cases hB : Nat.blt 65536 op with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hOpLe)
  have hGtOe : Nat.blt 65536 (op + 56) = false := by
    cases hB : Nat.blt 65536 (op + 56) with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hOutEnd)
  have hOvFalse : (Nat.blt 0 ne && Nat.blt ep (op + 56) && Nat.blt op (ep + ne * 16)) = false := by
    cases hDisj with
    | inl hZ => rw [hZ]; rfl
    | inr hDisj2 =>
      cases hDisj2 with
      | inl hLE =>
        have hF : Nat.blt op (ep + ne * 16) = false := by
          cases hB : Nat.blt op (ep + ne * 16) with
          | false => rfl
          | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hLE)
        rw [hF, Bool.and_false]
      | inr hRE =>
        have hF : Nat.blt ep (op + 56) = false := by
          cases hB : Nat.blt ep (op + 56) with
          | false => rfl
          | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hRE)
        rw [hF, Bool.and_false, Bool.false_and]
  refine ⟨ls7, ?_, hOk7⟩
  unfold wasmEvalCutGuards
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 2] ++ ([.localGet 0] ++ ([.i64GeU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 3] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 4] ++ ([.i32Const 4096] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 3] ++ ([.localGet 4] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 6] ++
        ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))))) ++
       ([.localGet 5] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       ([.localGet 5] ++ ([.i32Const 56] ++ ([.i32Add] ++ ([.localTee 7] ++
        ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) ++
       ([.localGet 4] ++ ([.i32Const 0] ++ ([.i32GtU] ++
        ([.localGet 3] ++ ([.localGet 7] ++ ([.i32LtU] ++ ([.i32And] ++
        ([.localGet 5] ++ ([.localGet 6] ++ ([.i32LtU] ++ ([.i32And] ++
        [.ifElse .empty [.i64Const 0, .ret] []])))))))))))) = _
  rw [execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend]
  have hg1 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
    rw [execInstrsAppend, execI64Const mod fuel 64 _ (ltU64 64 rfl)]; dsimp only
    rw [execInstrsAppend, execI64GtU mod fuel nn 64 [] ls mem hNn64 (ltU64 64 rfl)]; dsimp only
    rw [hGt64]; exact execGuardRetZero mod fuel false [] ls mem
  rw [hg1]; dsimp only
  have hg2 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 2] ++ ([.localGet 0] ++ ([.i64GeU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 2 _ hOk.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
    rw [execInstrsAppend, execI64GeU mod fuel anc nn [] ls mem hAnc64 hNn64]; dsimp only
    rw [hGeAnc]; exact execGuardRetZero mod fuel false [] ls mem
  rw [hg2]; dsimp only
  have hg3 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 3] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 3 _ hOk.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel ep 65536 [] ls mem hEp32 h65536_32]; dsimp only
    rw [hGtEp]; exact execGuardRetZero mod fuel false [] ls mem
  rw [hg3]; dsimp only
  have hg4 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 4] ++ ([.i32Const 4096] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 4096 _ h4096_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel ne 4096 [] ls mem hNe32 h4096_32]; dsimp only
    rw [hGtNe]; exact execGuardRetZero mod fuel false [] ls mem
  rw [hg4]; dsimp only
  have hg5 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 3] ++ ([.localGet 4] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 6] ++
       ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))))) =
      .normal { stack := [], locals := ls6, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 3 _ hOk.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 16 _ h16_32]; dsimp only
    rw [execInstrsAppend, execI32Mul mod fuel ne 16 [.i32 ep] ls mem hNe32 h16_32 hMul32]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel ep (ne * 16) [] ls mem hEp32 hMul32 hEdgesEnd32]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 6 (.i32 (ep + ne * 16)) [] ls ls6 mem hSet6]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel (ep + ne * 16) 65536 [] ls6 mem hEdgesEnd32 h65536_32]; dsimp only
    rw [hGtEe]; exact execGuardRetZero mod fuel false [] ls6 mem
  rw [hg5]; dsimp only
  have hg6 : execInstrs mod fuel { stack := [], locals := ls6, mem := mem }
      ([.localGet 5] ++ ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
      .normal { stack := [], locals := ls6, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk6.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel op 65536 [] ls6 mem hOp32 h65536_32]; dsimp only
    rw [hGtOp]; exact execGuardRetZero mod fuel false [] ls6 mem
  rw [hg6]; dsimp only
  have hg7 : execInstrs mod fuel { stack := [], locals := ls6, mem := mem }
      ([.localGet 5] ++ ([.i32Const 56] ++ ([.i32Add] ++ ([.localTee 7] ++
       ([.i32Const 65536] ++ ([.i32GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []])))))) =
      .normal { stack := [], locals := ls7, mem := mem } := by
    rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk6.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 56 _ h56_32]; dsimp only
    rw [execInstrsAppend, execI32Add mod fuel op 56 [] ls6 mem hOp32 h56_32 hOutEnd32]; dsimp only
    rw [execInstrsAppend, execLocalTee mod fuel 7 (.i32 (op + 56)) [] ls6 ls7 mem hSet7]; dsimp only
    rw [execInstrsAppend, execI32Const mod fuel 65536 _ h65536_32]; dsimp only
    rw [execInstrsAppend, execI32GtU mod fuel (op + 56) 65536 [] ls7 mem hOutEnd32 h65536_32]; dsimp only
    rw [hGtOe]; exact execGuardRetZero mod fuel false [] ls7 mem
  rw [hg7]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 4 _ hOk7.2.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execI32Const mod fuel 0 _ u32ModPos]; dsimp only
  rw [execInstrsAppend, execI32GtU mod fuel ne 0 [] ls7 mem hNe32 u32ModPos]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 3 _ hOk7.2.2.2.2.1]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 7 _ h7]; dsimp only
  rw [execInstrsAppend, execI32LtU mod fuel ep (op + 56) _ ls7 mem hEp32 hOutEnd32]; dsimp only
  rw [execInstrsAppend, execI32AndBool mod fuel (Nat.blt 0 ne) (Nat.blt ep (op + 56)) [] ls7 mem]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 5 _ hOk7.2.2.2.2.2.2]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 6 _ h6]; dsimp only
  rw [execInstrsAppend, execI32LtU mod fuel op (ep + ne * 16) _ ls7 mem hOp32 hEdgesEnd32]; dsimp only
  rw [execInstrsAppend, execI32AndBool mod fuel (Nat.blt 0 ne && Nat.blt ep (op + 56)) (Nat.blt op (ep + ne * 16)) [] ls7 mem]; dsimp only
  rw [hOvFalse]; exact execGuardRetZero mod fuel false [] ls7 mem

theorem evalCutGuardsFailScalar (mod : WModule) (fuel : Nat)
    (nn pm anc ep ne op : Nat)
    (hNn64 : nn < u64Mod) (hAnc64 : anc < u64Mod)
    (hBad : 64 < nn ∨ nn ≤ anc)
    (ls : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls nn pm anc ep ne op) :
    ∃ lsR, execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmEvalCutGuards =
      .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
  refine ⟨ls, ?_⟩
  unfold wasmEvalCutGuards
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
       (([.localGet 2] ++ ([.localGet 0] ++ ([.i64GeU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) ++
        [.localGet 3, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 4, .i32Const 4096, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 3, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 6,
         .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 5, .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 5, .i32Const 56, .i32Add, .localTee 7,
         .i32Const 65536, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
         .localGet 4, .i32Const 0, .i32GtU,
         .localGet 3, .localGet 7, .i32LtU, .i32And,
         .localGet 5, .localGet 6, .i32LtU, .i32And,
         .ifElse .empty [.i64Const 0, .ret] []])) = _
  cases hGt64 : Nat.blt 64 nn with
  | true =>
    have hg1Ret : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
        .ret { stack := [.i64 0], locals := ls, mem := mem } := by
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 64 _ (ltU64 64 rfl)]; dsimp only
      rw [execInstrsAppend, execI64GtU mod fuel nn 64 [] ls mem hNn64 (ltU64 64 rfl)]; dsimp only
      rw [hGt64]; exact execGuardRetZero mod fuel true [] ls mem
    exact execInstrsAppendRet mod fuel _ _ _ _ hg1Ret
  | false =>
    have hNnLe : nn ≤ 64 := by
      cases Nat.lt_or_ge 64 nn with
      | inl hGt => exact absurd (natBltTrueIff.mpr hGt) (by rw [hGt64]; exact Bool.false_ne_true)
      | inr hLe => exact hLe
    have hNnLeAnc : nn ≤ anc := by
      cases hBad with
      | inl hGt => exact absurd hGt (Nat.not_lt_of_ge hNnLe)
      | inr hLe => exact hLe
    have hg1 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0] ++ ([.i64Const 64] ++ ([.i64GtU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
        .normal { stack := [], locals := ls, mem := mem } := by
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 64 _ (ltU64 64 rfl)]; dsimp only
      rw [execInstrsAppend, execI64GtU mod fuel nn 64 [] ls mem hNn64 (ltU64 64 rfl)]; dsimp only
      rw [hGt64]; exact execGuardRetZero mod fuel false [] ls mem
    have hg2Ret : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 2] ++ ([.localGet 0] ++ ([.i64GeU] ++ [.ifElse .empty [.i64Const 0, .ret] []]))) =
        .ret { stack := [.i64 0], locals := ls, mem := mem } := by
      rw [execInstrsAppend, execLocalGet mod fuel 2 _ hOk.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ hOk.2.1]; dsimp only
      rw [execInstrsAppend, execI64GeU mod fuel anc nn [] ls mem hAnc64 hNn64]; dsimp only
      rw [natBleTrueIff nn anc |>.mpr hNnLeAnc]
      exact execGuardRetZero mod fuel true [] ls mem
    rw [execInstrsAppend, hg1]; dsimp only
    exact execInstrsAppendRet mod fuel _ _ _ _ hg2Ret

theorem evalCutBoundsLoop (mod : WModule) (fuel : Nat)
    (nn pm anc ep op : Nat) (edges : List (Nat × Nat))
    (hNn : nn ≤ 64)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hFuel : edges.length + 1 ≤ fuel)
    (ls : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls nn pm anc ep edges.length op)
    (hEdges : memHasEdges mem ep edges) :
    cond (allEdgesBounded nn edges)
      (∃ lsOut,
        execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          (wasmForLoop 8 4 wasmEvalCutBoundStep) =
          .normal { stack := [], locals := lsOut, mem := mem } ∧
        evalCutParamsOk lsOut nn pm anc ep edges.length op)
      (∃ lsR,
        execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          (wasmForLoop 8 4 wasmEvalCutBoundStep) =
          .ret { stack := [.i64 0], locals := lsR, mem := mem }) := by
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hNe32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesEnd)
  have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  obtain ⟨lsInit, hSet8, _⟩ := listSetSomeOfLt ls 8 (.i32 0) (hOk.1 ▸ (@natBltTrueIff 8 23).mp rfl)
  have hOkInit := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8 hOk
  have h8Init : listGetOpt lsInit 8 = some (.i32 0) := listGetOptSetSelf _ _ _ _ hSet8
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ evalCutParamsOk ls nn pm anc ep edges.length op ∧
    (allEdgesBounded nn edges = allEdgesBounded nn (listDrop i edges))
  let Done : WStepResult → Prop := fun r =>
    cond (allEdgesBounded nn edges)
      (∃ lsOut, r = .normal { stack := [], locals := lsOut, mem := mem } ∧
        evalCutParamsOk lsOut nn pm anc ep edges.length op)
      (∃ lsR, r = .ret { stack := [.i64 0], locals := lsR, mem := mem })
  have hInv0 : Inv 0 lsInit mem := ⟨rfl, hOkInit, rfl⟩
  have hFuel0 : edges.length + 1 + 0 ≤ fuel := by rw [Nat.add_zero]; exact hFuel
  have hDoneNormal : ∀ lsF mF, Inv edges.length lsF mF →
      Done (.normal { stack := [], locals := lsF, mem := mF }) := by
    intro lsF mF hInvF
    obtain ⟨hmF, hOkF, hBndF⟩ := hInvF
    subst mF
    have hEqTrue : allEdgesBounded nn edges = true := by
      rw [hBndF, listDropLength]; rfl
    change cond (allEdgesBounded nn edges) _ _
    rw [hEqTrue]
    exact ⟨lsF, rfl, hOkF⟩
  have hStep : ∀ f i lsL mL,
      i < edges.length → 0 ≤ f → Inv i lsL mL →
      listGetOpt lsL 8 = some (.i32 i) →
      listGetOpt lsL 4 = some (.i32 edges.length) →
      (∃ ls' m',
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmEvalCutBoundStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 8 = some (.i32 i) ∧ listGetOpt ls' 4 = some (.i32 edges.length) ∧
        (∃ lsNext, listSet ls' 8 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m')) ∨
      (∃ lsB mB,
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmEvalCutBoundStep =
          .branch 1 { stack := [], locals := lsB, mem := mB } ∧
        Done (.normal { stack := [], locals := lsB, mem := mB })) ∨
      (∃ stR,
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmEvalCutBoundStep = .ret stR ∧
        Done (.ret stR)) := by
    intro f i lsL mL hi _ hInvL h8L h4L
    obtain ⟨hmL, hOkL, hBndL⟩ := hInvL
    subst mL
    obtain ⟨⟨u, v⟩, hEdge⟩ := listGetOptExists edges i hi
    obtain ⟨hLoadU, hLoadV⟩ := hEdges i u v hEdge
    have hDrop : listDrop i edges = (u, v) :: listDrop (i + 1) edges := listDropStep edges i (u, v) hEdge
    have hI32 : i < u32Mod := Nat.lt_trans hi hNe32
    have hMulEnd : i * 16 + 16 ≤ edges.length * 16 := by
      have h1 : (i + 1) * 16 ≤ edges.length * 16 := Nat.mul_le_mul_right 16 hi
      rw [addMulSplit, Nat.one_mul] at h1; exact h1
    have hMul32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 16) hMulEnd) (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd))
    have hPtr32 : ep + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (edgeAddrBound hEdgesEnd hi))
    have hu64 : u < u64Mod := loadU64LELt hLoadU
    have hv64 : v < u64Mod := loadU64LELt hLoadV
    obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt lsL 9 (.i32 (ep + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 9 23).mp rfl)
    have hOk9 := evalCutParamsSetGe6 (natBleTrueIff 6 9 |>.mp rfl) hSet9 hOkL
    have h9_9 : listGetOpt ls9 9 = some (.i32 (ep + i * 16)) := listGetOptSetSelf _ _ _ _ hSet9
    obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls9 12 (.i64 u) (hOk9.1 ▸ (@natBltTrueIff 12 23).mp rfl)
    have hOk12 := evalCutParamsSetGe6 (natBleTrueIff 6 12 |>.mp rfl) hSet12 hOk9
    obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 v) (hOk12.1 ▸ (@natBltTrueIff 13 23).mp rfl)
    have hOk13 := evalCutParamsSetGe6 (natBleTrueIff 6 13 |>.mp rfl) hSet13 hOk12
    have h12_13 : listGetOpt ls13 12 = some (.i64 u) := by
      rw [listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)]
      exact listGetOptSetSelf _ _ _ _ hSet12
    have h13_13 : listGetOpt ls13 13 = some (.i64 v) := listGetOptSetSelf _ _ _ _ hSet13
    have h8_13 : listGetOpt ls13 8 = some (.i32 i) := by
      rw [listGetOptSetNe _ _ 13 8 _ hSet13 (by decide)]
      rw [listGetOptSetNe _ _ 12 8 _ hSet12 (by decide)]
      rw [listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)]
      exact h8L
    have hPre : execInstrs mod f { stack := [], locals := lsL, mem := mem }
        [ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
          .i64Load 0, .localSet 12,
          .localGet 9, .i64Load 8, .localSet 13,
          .localGet 12, .localGet 0, .i64GeU,
          .localGet 13, .localGet 0, .i64GeU,
          .i32Or ] =
        .normal { stack := [.i32 (cond (Nat.ble nn u || Nat.ble nn v) 1 0)], locals := ls13, mem := mem } := by
      change execInstrs mod f { stack := [], locals := lsL, mem := mem }
          ([.localGet 3] ++ ([.localGet 8] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 9] ++
           ([.i64Load 0] ++ ([.localSet 12] ++ ([.localGet 9] ++ ([.i64Load 8] ++ ([.localSet 13] ++
           ([.localGet 12] ++ ([.localGet 0] ++ ([.i64GeU] ++
           ([.localGet 13] ++ ([.localGet 0] ++ ([.i64GeU] ++ [.i32Or]))))))))))))))))) = _
      rw [execInstrsAppend, execLocalGet mod f 3 _ hOkL.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 8 _ h8L]; dsimp only
      rw [execInstrsAppend, execI32Const mod f 16 _ h16_32]; dsimp only
      rw [execInstrsAppend, execI32Mul mod f i 16 [.i32 ep] lsL mem hI32 h16_32 hMul32]; dsimp only
      rw [execInstrsAppend, execI32Add mod f ep (i * 16) [] lsL mem hEp32 hMul32 hPtr32]; dsimp only
      rw [execInstrsAppend, execLocalTee mod f 9 (.i32 (ep + i * 16)) [] lsL ls9 mem hSet9]; dsimp only
      rw [execInstrsAppend, execI64Load mod f 0 (ep + i * 16) u [] ls9 mem hPtr32 hLoadU]; dsimp only
      rw [execInstrsAppend, execLocalSet mod f 12 (.i64 u) [] ls9 ls12 mem hSet12]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 9 _ (Eq.trans (listGetOptSetNe _ _ 12 9 _ hSet12 (by decide)) h9_9)]; dsimp only
      rw [execInstrsAppend, execI64Load mod f 8 (ep + i * 16) v [] ls12 mem hPtr32 hLoadV]; dsimp only
      rw [execInstrsAppend, execLocalSet mod f 13 (.i64 v) [] ls12 ls13 mem hSet13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 12 _ h12_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 0 _ hOk13.2.1]; dsimp only
      rw [execInstrsAppend, execI64GeU mod f u nn [] ls13 mem hu64 hNn64]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 13 _ h13_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 0 _ hOk13.2.1]; dsimp only
      rw [execInstrsAppend, execI64GeU mod f v nn _ ls13 mem hv64 hNn64]; dsimp only
      exact execI32OrBool mod f (Nat.ble nn u) (Nat.ble nn v) [] ls13 mem
    have hBodyEq (b : Bool) (hEqB : (Nat.ble nn u || Nat.ble nn v) = b) :
        execInstrs mod f { stack := [], locals := lsL, mem := mem } wasmEvalCutBoundStep =
          cond b (.ret { stack := [.i64 0], locals := ls13, mem := mem })
                 (.normal { stack := [], locals := ls13, mem := mem }) := by
      unfold wasmEvalCutBoundStep
      change execInstrs mod f { stack := [], locals := lsL, mem := mem }
          ([ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
             .i64Load 0, .localSet 12,
             .localGet 9, .i64Load 8, .localSet 13,
             .localGet 12, .localGet 0, .i64GeU,
             .localGet 13, .localGet 0, .i64GeU,
             .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) = _
      rw [execInstrsAppend, hPre, hEqB]; dsimp only
      exact execGuardRetZero mod f b [] ls13 mem
    cases hBadUV : (Nat.ble nn u || Nat.ble nn v) with
    | true =>
      have hBndFalse : allEdgesBounded nn edges = false := by
        rw [hBndL, hDrop]
        change (Nat.blt u nn && Nat.blt v nn && allEdgesBounded nn (listDrop (i + 1) edges)) = false
        cases orTrueIff.mp hBadUV with
        | inl hLeU =>
          have hBle : nn ≤ u := natBleTrueIff _ _ |>.mp hLeU
          have hF : Nat.blt u nn = false := by
            cases hB : Nat.blt u nn with
            | false => rfl
            | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hBle)
          rw [hF, Bool.false_and, Bool.false_and]
        | inr hLeV =>
          have hBle : nn ≤ v := natBleTrueIff _ _ |>.mp hLeV
          have hF : Nat.blt v nn = false := by
            cases hB : Nat.blt v nn with
            | false => rfl
            | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge hBle)
          rw [hF, Bool.and_false, Bool.false_and]
      refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls13, mem := mem }, hBodyEq true hBadUV, ?_⟩)
      change cond (allEdgesBounded nn edges) _ _
      rw [hBndFalse]
      exact ⟨ls13, rfl⟩
    | false =>
      have huLt : Nat.blt u nn = true := by
        cases hB : Nat.blt u nn with
        | true => rfl
        | false =>
          have hLe : nn ≤ u := by
            cases Nat.lt_or_ge u nn with
            | inl hLt => exact absurd (natBltTrueIff.mpr hLt) (by rw [hB]; exact Bool.false_ne_true)
            | inr hGe => exact hGe
          have hT : (Nat.ble nn u || Nat.ble nn v) = true := by
            rw [natBleTrueIff nn u |>.mpr hLe, Bool.true_or]
          rw [hT] at hBadUV; cases hBadUV
      have hvLt : Nat.blt v nn = true := by
        cases hB : Nat.blt v nn with
        | true => rfl
        | false =>
          have hLe : nn ≤ v := by
            cases Nat.lt_or_ge v nn with
            | inl hLt => exact absurd (natBltTrueIff.mpr hLt) (by rw [hB]; exact Bool.false_ne_true)
            | inr hGe => exact hGe
          have hT : (Nat.ble nn u || Nat.ble nn v) = true := by
            rw [natBleTrueIff nn v |>.mpr hLe, Bool.or_true]
          rw [hT] at hBadUV; cases hBadUV
      have hNextBnd : allEdgesBounded nn edges = allEdgesBounded nn (listDrop (i + 1) edges) := by
        rw [hBndL, hDrop]
        change (Nat.blt u nn && Nat.blt v nn && allEdgesBounded nn (listDrop (i + 1) edges)) = _
        rw [huLt, hvLt]; rfl
      obtain ⟨lsNext, hSet8N, _⟩ := listSetSomeOfLt ls13 8 (.i32 (i + 1)) (hOk13.1 ▸ (@natBltTrueIff 8 23).mp rfl)
      have hOkNext := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8N hOk13
      exact Or.inl ⟨ls13, mem, hBodyEq false hBadUV, h8_13, hOk13.2.2.2.2.2.1, lsNext, hSet8N, rfl, hOkNext, hNextBnd⟩
  exact execWasmForLoopDone mod 8 4 edges.length fuel wasmEvalCutBoundStep Inv Done 0
    hNe32 hFuel0 ls lsInit mem hSet8 hOkInit.2.2.2.2.2.1 hInv0 hDoneNormal hStep

theorem evalCutPassOk (mod : WModule) (fuel nn pm anc ep op cl0 sh0 : Nat)
    (edges : List (Nat × Nat))
    (hReady : evalCutCallReady mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hcl0 : cl0 < u64Mod) (hsh0 : sh0 < u64Mod)
    (hFuel : edges.length + 2 ≤ fuel)
    (ls0 : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls0 nn pm anc ep edges.length op)
    (hEdges : memHasEdges mem ep edges)
    (h16_0 : listGetOpt ls0 16 = some (.i64 cl0))
    (h17_0 : listGetOpt ls0 17 = some (.i64 sh0)) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop 8 4 wasmEvalCutPassStep) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      evalCutParamsOk lsOut nn pm anc ep edges.length op ∧
      listGetOpt lsOut 10 = listGetOpt ls0 10 ∧
      listGetOpt lsOut 11 = listGetOpt ls0 11 ∧
      listGetOpt lsOut 14 = listGetOpt ls0 14 ∧
      listGetOpt lsOut 15 = listGetOpt ls0 15 ∧
      listGetOpt lsOut 19 = listGetOpt ls0 19 ∧
      listGetOpt lsOut 16 = some (.i64 (passClosure edges cl0)) ∧
      listGetOpt lsOut 17 = some (.i64 (passShield edges sh0)) ∧
      passClosure edges cl0 < u64Mod ∧
      passShield edges sh0 < u64Mod := by
  have hNe32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesEnd)
  have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  obtain ⟨lsInit, hSet8, _⟩ := listSetSomeOfLt ls0 8 (.i32 0) (hOk.1 ▸ (@natBltTrueIff 8 23).mp rfl)
  have hOkInit := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8 hOk
  have hPreserve8 (k : Nat) (hk : 8 ≠ k) : listGetOpt lsInit k = listGetOpt ls0 k :=
    listGetOptSetNe _ _ 8 k _ hSet8 (fun h => hk h.symm)
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ evalCutParamsOk ls nn pm anc ep edges.length op ∧
    listGetOpt ls 10 = listGetOpt ls0 10 ∧
    listGetOpt ls 11 = listGetOpt ls0 11 ∧
    listGetOpt ls 14 = listGetOpt ls0 14 ∧
    listGetOpt ls 15 = listGetOpt ls0 15 ∧
    listGetOpt ls 19 = listGetOpt ls0 19 ∧
    ∃ cl sh : Nat,
      listGetOpt ls 16 = some (.i64 cl) ∧
      listGetOpt ls 17 = some (.i64 sh) ∧
      cl < u64Mod ∧ sh < u64Mod ∧
      passClosure (listDrop i edges) cl = passClosure edges cl0 ∧
      passShield (listDrop i edges) sh = passShield edges sh0
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hOkInit, hPreserve8 10 (by decide), hPreserve8 11 (by decide),
      hPreserve8 14 (by decide), hPreserve8 15 (by decide), hPreserve8 19 (by decide),
      cl0, sh0, Eq.trans (hPreserve8 16 (by decide)) h16_0,
      Eq.trans (hPreserve8 17 (by decide)) h17_0, hcl0, hsh0, rfl, rfl⟩
  have hLoop := execWasmForLoop mod 8 4 edges.length fuel wasmEvalCutPassStep Inv 1
    hNe32 hFuel ls0 lsInit mem hSet8 hOkInit.2.2.2.2.2.1 hInv0
  have hStep : ∀ f i ls m,
      i < edges.length → 1 ≤ f → Inv i ls m →
      listGetOpt ls 8 = some (.i32 i) → listGetOpt ls 4 = some (.i32 edges.length) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalCutPassStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 8 = some (.i32 i) ∧ listGetOpt ls' 4 = some (.i32 edges.length) ∧
        (∃ lsNext, listSet ls' 8 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi hf hInv h8 h4
    obtain ⟨hm, hOkL, h10L, h11L, h14L, h15L, h19L, cl, sh, h16L, h17L, hCl, hSh, hEqCl, hEqSh⟩ := hInv
    subst m
    have hPred : ∃ f', f = f' + 1 := by
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ 0))
      | succ f' => exact ⟨f', rfl⟩
    obtain ⟨f', rfl⟩ := hPred
    obtain ⟨⟨u, v⟩, hEdge⟩ := listGetOptExists edges i hi
    obtain ⟨hLoadU, hLoadV⟩ := hEdges i u v hEdge
    have hDrop : listDrop i edges = (u, v) :: listDrop (i + 1) edges := listDropStep edges i (u, v) hEdge
    have hI32 : i < u32Mod := Nat.lt_trans hi hNe32
    have hMulEnd : i * 16 + 16 ≤ edges.length * 16 := by
      have h1 : (i + 1) * 16 ≤ edges.length * 16 := Nat.mul_le_mul_right 16 hi
      rw [addMulSplit, Nat.one_mul] at h1; exact h1
    have hMul32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 16) hMulEnd) (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd))
    have hPtr32 : ep + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (edgeAddrBound hEdgesEnd hi))
    have hu64 : u < u64Mod := loadU64LELt hLoadU
    have hv64 : v < u64Mod := loadU64LELt hLoadV
    obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls 9 (.i32 (ep + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 9 23).mp rfl)
    have hOk9 := evalCutParamsSetGe6 (natBleTrueIff 6 9 |>.mp rfl) hSet9 hOkL
    have h9_9 : listGetOpt ls9 9 = some (.i32 (ep + i * 16)) := listGetOptSetSelf _ _ _ _ hSet9
    obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls9 12 (.i64 u) (hOk9.1 ▸ (@natBltTrueIff 12 23).mp rfl)
    have hOk12 := evalCutParamsSetGe6 (natBleTrueIff 6 12 |>.mp rfl) hSet12 hOk9
    obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 v) (hOk12.1 ▸ (@natBltTrueIff 13 23).mp rfl)
    have hOk13 := evalCutParamsSetGe6 (natBleTrueIff 6 13 |>.mp rfl) hSet13 hOk12
    let nextCl := writeClosureStep cl u v
    let nextSh := backwardShieldStep sh u v
    have hNextCl : nextCl < u64Mod := writeClosureStepLt hCl
    have hNextSh : nextSh < u64Mod := backwardShieldStepLt hSh
    obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls13 16 (.i64 nextCl) (hOk13.1 ▸ (@natBltTrueIff 16 23).mp rfl)
    have hOk16 := evalCutParamsSetGe6 (natBleTrueIff 6 16 |>.mp rfl) hSet16 hOk13
    obtain ⟨ls17, hSet17, _⟩ := listSetSomeOfLt ls16 17 (.i64 nextSh) (hOk16.1 ▸ (@natBltTrueIff 17 23).mp rfl)
    have hOk17 := evalCutParamsSetGe6 (natBleTrueIff 6 17 |>.mp rfl) hSet17 hOk16
    have h12_13 : listGetOpt ls13 12 = some (.i64 u) := by
      rw [listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)]
      exact listGetOptSetSelf _ _ _ _ hSet12
    have h13_13 : listGetOpt ls13 13 = some (.i64 v) := listGetOptSetSelf _ _ _ _ hSet13
    have h16_13 : listGetOpt ls13 16 = some (.i64 cl) := by
      rw [listGetOptSetNe _ _ 13 16 _ hSet13 (by decide)]
      rw [listGetOptSetNe _ _ 12 16 _ hSet12 (by decide)]
      rw [listGetOptSetNe _ _ 9 16 _ hSet9 (by decide)]
      exact h16L
    have h17_16 : listGetOpt ls16 17 = some (.i64 sh) := by
      rw [listGetOptSetNe _ _ 16 17 _ hSet16 (by decide)]
      rw [listGetOptSetNe _ _ 13 17 _ hSet13 (by decide)]
      rw [listGetOptSetNe _ _ 12 17 _ hSet12 (by decide)]
      rw [listGetOptSetNe _ _ 9 17 _ hSet9 (by decide)]
      exact h17L
    have h12_16 : listGetOpt ls16 12 = some (.i64 u) :=
      Eq.trans (listGetOptSetNe _ _ 16 12 _ hSet16 (by decide)) h12_13
    have h13_16 : listGetOpt ls16 13 = some (.i64 v) :=
      Eq.trans (listGetOptSetNe _ _ 16 13 _ hSet16 (by decide)) h13_13
    have hPreserve17 (k : Nat) (hk9 : 9 ≠ k) (hk12 : 12 ≠ k) (hk13 : 13 ≠ k) (hk16 : 16 ≠ k) (hk17 : 17 ≠ k) :
        listGetOpt ls17 k = listGetOpt ls k := by
      rw [listGetOptSetNe _ _ 17 k _ hSet17 (fun h => hk17 h.symm)]
      rw [listGetOptSetNe _ _ 16 k _ hSet16 (fun h => hk16 h.symm)]
      rw [listGetOptSetNe _ _ 13 k _ hSet13 (fun h => hk13 h.symm)]
      rw [listGetOptSetNe _ _ 12 k _ hSet12 (fun h => hk12 h.symm)]
      exact listGetOptSetNe _ _ 9 k _ hSet9 (fun h => hk9 h.symm)
    have hTy2 : listGetOpt mod.types fnWriteClosureStep.typeIdx = some tyI64_3 := by
      rw [hReady.1]; rfl
    have hCallW : ∀ rest0 locals0 mem0,
        execInstrs mod (f' + 1) { stack := .i64 v :: .i64 u :: .i64 cl :: rest0, locals := locals0, mem := mem0 }
          [.call fnIdxWriteClosureStep] =
          .normal { stack := .i64 nextCl :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
      modOkCall3 hReady.2.1 hTy2 rfl rfl rfl f' cl u v rest0 locals0 mem0 nextCl
        (fun m0 => execWriteClosureStepBody mod f' cl u v hCl hu64 hv64 m0)
    have hCallB : ∀ rest0 locals0 mem0,
        execInstrs mod (f' + 1) { stack := .i64 v :: .i64 u :: .i64 sh :: rest0, locals := locals0, mem := mem0 }
          [.call fnIdxBackwardShieldStep] =
          .normal { stack := .i64 nextSh :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
      modOkCall3 hReady.2.2.1 hTy2 rfl rfl rfl f' sh u v rest0 locals0 mem0 nextSh
        (fun m0 => execBackwardShieldStepBody mod f' sh u v hSh hu64 hv64 m0)
    have h8_17 : listGetOpt ls17 8 = some (.i32 i) :=
      Eq.trans (hPreserve17 8 (by decide) (by decide) (by decide) (by decide) (by decide)) h8
    obtain ⟨lsNext, hSet8N, _⟩ := listSetSomeOfLt ls17 8 (.i32 (i + 1)) (hOk17.1 ▸ (@natBltTrueIff 8 23).mp rfl)
    have hOkNext := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8N hOk17
    have hPresNext (k : Nat) (hk8 : 8 ≠ k) (hk9 : 9 ≠ k) (hk12 : 12 ≠ k) (hk13 : 13 ≠ k) (hk16 : 16 ≠ k) (hk17 : 17 ≠ k) :
        listGetOpt lsNext k = listGetOpt ls k :=
      Eq.trans (listGetOptSetNe _ _ 8 k _ hSet8N (fun h => hk8 h.symm)) (hPreserve17 k hk9 hk12 hk13 hk16 hk17)
    refine ⟨ls17, mem, ?_, h8_17, hOk17.2.2.2.2.2.1, lsNext, hSet8N,
      rfl, hOkNext,
      Eq.trans (hPresNext 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h10L,
      Eq.trans (hPresNext 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h11L,
      Eq.trans (hPresNext 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h14L,
      Eq.trans (hPresNext 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h15L,
      Eq.trans (hPresNext 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h19L,
      nextCl, nextSh,
      Eq.trans (listGetOptSetNe _ _ 8 16 _ hSet8N (by decide))
        (Eq.trans (listGetOptSetNe _ _ 17 16 _ hSet17 (by decide)) (listGetOptSetSelf _ _ _ _ hSet16)),
      Eq.trans (listGetOptSetNe _ _ 8 17 _ hSet8N (by decide)) (listGetOptSetSelf _ _ _ _ hSet17),
      hNextCl, hNextSh, ?_, ?_⟩
    · unfold wasmEvalCutPassStep
      change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
          ([.localGet 3] ++ ([.localGet 8] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 9] ++
           ([.i64Load 0] ++ ([.localSet 12] ++ ([.localGet 9] ++ ([.i64Load 8] ++ ([.localSet 13] ++
           ([.localGet 16] ++ ([.localGet 12] ++ ([.localGet 13] ++ ([.call fnIdxWriteClosureStep] ++ ([.localSet 16] ++
           ([.localGet 17] ++ ([.localGet 12] ++ ([.localGet 13] ++ ([.call fnIdxBackwardShieldStep] ++ [.localSet 17])))))))))))))))))))) = _
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ hOkL.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 8 _ h8]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f' + 1) 16 _ h16_32]; dsimp only
      rw [execInstrsAppend, execI32Mul mod (f' + 1) i 16 [.i32 ep] ls mem hI32 h16_32 hMul32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f' + 1) ep (i * 16) [] ls mem hEp32 hMul32 hPtr32]; dsimp only
      rw [execInstrsAppend, execLocalTee mod (f' + 1) 9 (.i32 (ep + i * 16)) [] ls ls9 mem hSet9]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f' + 1) 0 (ep + i * 16) u [] ls9 mem hPtr32 hLoadU]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f' + 1) 12 (.i64 u) [] ls9 ls12 mem hSet12]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 9 _ (Eq.trans (listGetOptSetNe _ _ 12 9 _ hSet12 (by decide)) h9_9)]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f' + 1) 8 (ep + i * 16) v [] ls12 mem hPtr32 hLoadV]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f' + 1) 13 (.i64 v) [] ls12 ls13 mem hSet13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 16 _ h16_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 12 _ h12_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 13 _ h13_13]; dsimp only
      rw [execInstrsAppend, hCallW [] ls13 mem]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f' + 1) 16 (.i64 nextCl) [] ls13 ls16 mem hSet16]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 17 _ h17_16]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 12 _ h12_16]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 13 _ h13_16]; dsimp only
      rw [execInstrsAppend, hCallB [] ls16 mem]; dsimp only
      exact execLocalSet mod (f' + 1) 17 (.i64 nextSh) [] ls16 ls17 mem hSet17
    · rw [← hEqCl, hDrop]; rfl
    · rw [← hEqSh, hDrop]; rfl
  obtain ⟨lsOut, mOut, hExec, hmOut, hOkOut, h10Out, h11Out, h14Out, h15Out, h19Out, clOut, shOut, h16Out, h17Out, hClLt, hShLt, hEqClOut, hEqShOut⟩ :=
    hLoop hStep
  subst mOut
  rw [listDropLength] at hEqClOut hEqShOut
  change clOut = passClosure edges cl0 at hEqClOut
  change shOut = passShield edges sh0 at hEqShOut
  rw [hEqClOut] at hClLt h16Out
  rw [hEqShOut] at hShLt h17Out
  exact ⟨lsOut, hExec, hOkOut, h10Out, h11Out, h14Out, h15Out, h19Out, h16Out, h17Out, hClLt, hShLt⟩

theorem evalCutOuterLoopOk (mod : WModule) (fuel nn pm anc ep op am : Nat)
    (edges : List (Nat × Nat))
    (hReady : evalCutCallReady mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hPm : pm < u64Mod) (hAm : am < u64Mod)
    (hFuel : 2 * edges.length + 5 ≤ fuel)
    (ls0 : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls0 nn pm anc ep edges.length op)
    (hEdges : memHasEdges mem ep edges)
    (h14 : listGetOpt ls0 14 = some (.i64 pm))
    (h15 : listGetOpt ls0 15 = some (.i64 am))
    (h11 : listGetOpt ls0 11 = some (.i32 (edges.length + 2)))
    (h19 : listGetOpt ls0 19 = some (.i64 am)) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop 10 11 wasmEvalCutOuterStep) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      evalCutParamsOk lsOut nn pm anc ep edges.length op ∧
      listGetOpt lsOut 19 = some (.i64 am) ∧
      listGetOpt lsOut 14 = some (.i64 (evalCutLoop (edges.length + 2) edges pm am).1) ∧
      listGetOpt lsOut 15 = some (.i64 (evalCutLoop (edges.length + 2) edges pm am).2) ∧
      (evalCutLoop (edges.length + 2) edges pm am).1 < u64Mod ∧
      (evalCutLoop (edges.length + 2) edges pm am).2 < u64Mod := by
  have hMaxItersLe : edges.length + 2 ≤ 4098 := by
    have hLe := edgesLenLe4096OfEnd hEdgesEnd
    exact Nat.add_le_add_right hLe 2
  have hMaxIters32 : edges.length + 2 < u32Mod :=
    Nat.lt_of_le_of_lt hMaxItersLe (ltU32OfLePage (natBleTrueIff 4098 65536 |>.mp rfl))
  obtain ⟨lsInit, hSet10, _⟩ := listSetSomeOfLt ls0 10 (.i32 0) (hOk.1 ▸ (@natBltTrueIff 10 23).mp rfl)
  have hOkInit := evalCutParamsSetGe6 (natBleTrueIff 6 10 |>.mp rfl) hSet10 hOk
  let target := evalCutLoop (edges.length + 2) edges pm am
  let Inv : Nat → List WVal → WMem → Prop := fun iter ls m =>
    m = mem ∧ evalCutParamsOk ls nn pm anc ep edges.length op ∧
    listGetOpt ls 19 = some (.i64 am) ∧
    ∃ cl sh : Nat,
      listGetOpt ls 14 = some (.i64 cl) ∧
      listGetOpt ls 15 = some (.i64 sh) ∧
      cl < u64Mod ∧ sh < u64Mod ∧
      evalCutLoop ((edges.length + 2) - iter) edges cl sh = target
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut, r = .normal { stack := [], locals := lsOut, mem := mem } ∧
      evalCutParamsOk lsOut nn pm anc ep edges.length op ∧
      listGetOpt lsOut 19 = some (.i64 am) ∧
      listGetOpt lsOut 14 = some (.i64 target.1) ∧
      listGetOpt lsOut 15 = some (.i64 target.2) ∧
      target.1 < u64Mod ∧ target.2 < u64Mod
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hOkInit,
      Eq.trans (listGetOptSetNe _ _ 10 19 _ hSet10 (by decide)) h19,
      pm, am,
      Eq.trans (listGetOptSetNe _ _ 10 14 _ hSet10 (by decide)) h14,
      Eq.trans (listGetOptSetNe _ _ 10 15 _ hSet10 (by decide)) h15,
      hPm, hAm, by rw [Nat.sub_zero]⟩
  have hFuelEq : (edges.length + 2) + 1 + (edges.length + 2) ≤ fuel := by
    have hSum : (edges.length + 2) + 1 + (edges.length + 2) = 2 * edges.length + 5 := by
      rw [Nat.two_mul]
      rw [Nat.add_assoc edges.length 2 1, Nat.add_assoc edges.length 3 (edges.length + 2)]
      rw [Nat.add_comm 3 (edges.length + 2), Nat.add_assoc edges.length 2 3]
      rw [← Nat.add_assoc edges.length edges.length 5]
    rw [hSum]
    exact hFuel
  have hDoneNormal : ∀ lsF mF, Inv (edges.length + 2) lsF mF →
      Done (.normal { stack := [], locals := lsF, mem := mF }) := by
    intro lsF mF hInvF
    obtain ⟨hmF, hOkF, h19F, cl, sh, h14F, h15F, hCl, hSh, hLoopF⟩ := hInvF
    subst mF
    have hSub0 : (edges.length + 2) - (edges.length + 2) = 0 := by
      rw [← Nat.add_zero (edges.length + 2), addSubCancelLeft]
    rw [hSub0] at hLoopF
    change (cl, sh) = target at hLoopF
    have hClEq : cl = target.1 := congrArg Prod.fst hLoopF
    have hShEq : sh = target.2 := congrArg Prod.snd hLoopF
    rw [hClEq] at h14F hCl
    rw [hShEq] at h15F hSh
    exact ⟨lsF, rfl, hOkF, h19F, h14F, h15F, hCl, hSh⟩
  have hStep : ∀ f iter ls m,
      iter < edges.length + 2 → edges.length + 2 ≤ f → Inv iter ls m →
      listGetOpt ls 10 = some (.i32 iter) →
      listGetOpt ls 11 = some (.i32 (edges.length + 2)) →
      (∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalCutOuterStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 10 = some (.i32 iter) ∧
        listGetOpt ls' 11 = some (.i32 (edges.length + 2)) ∧
        (∃ lsNext, listSet ls' 10 (.i32 (iter + 1)) = some lsNext ∧ Inv (iter + 1) lsNext m')) ∨
      (∃ lsB mB,
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalCutOuterStep =
          .branch 1 { stack := [], locals := lsB, mem := mB } ∧
        Done (.normal { stack := [], locals := lsB, mem := mB })) ∨
      (∃ stR,
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalCutOuterStep = .ret stR ∧
        Done (.ret stR)) := by
    intro f iter ls m hIter hFFuel hInv h10 h11L
    obtain ⟨hm, hOkL, h19L, cl, sh, h14L, h15L, hCl, hSh, hLoopL⟩ := hInv
    subst m
    obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls 16 (.i64 cl) (hOkL.1 ▸ (@natBltTrueIff 16 23).mp rfl)
    have hOk16 := evalCutParamsSetGe6 (natBleTrueIff 6 16 |>.mp rfl) hSet16 hOkL
    obtain ⟨ls17, hSet17, _⟩ := listSetSomeOfLt ls16 17 (.i64 sh) (hOk16.1 ▸ (@natBltTrueIff 17 23).mp rfl)
    have hOk17 := evalCutParamsSetGe6 (natBleTrueIff 6 17 |>.mp rfl) hSet17 hOk16
    have h15_16 : listGetOpt ls16 15 = some (.i64 sh) :=
      Eq.trans (listGetOptSetNe _ _ 16 15 _ hSet16 (by decide)) h15L
    have h16_17 : listGetOpt ls17 16 = some (.i64 cl) :=
      Eq.trans (listGetOptSetNe _ _ 17 16 _ hSet17 (by decide)) (listGetOptSetSelf _ _ _ _ hSet16)
    have h17_17 : listGetOpt ls17 17 = some (.i64 sh) := listGetOptSetSelf _ _ _ _ hSet17
    have h10_17 : listGetOpt ls17 10 = some (.i32 iter) :=
      Eq.trans (listGetOptSetNe _ _ 17 10 _ hSet17 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 16 10 _ hSet16 (by decide)) h10)
    have h11_17 : listGetOpt ls17 11 = some (.i32 (edges.length + 2)) :=
      Eq.trans (listGetOptSetNe _ _ 17 11 _ hSet17 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 16 11 _ hSet16 (by decide)) h11L)
    have h14_17 : listGetOpt ls17 14 = some (.i64 cl) :=
      Eq.trans (listGetOptSetNe _ _ 17 14 _ hSet17 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 16 14 _ hSet16 (by decide)) h14L)
    have h15_17 : listGetOpt ls17 15 = some (.i64 sh) :=
      Eq.trans (listGetOptSetNe _ _ 17 15 _ hSet17 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 16 15 _ hSet16 (by decide)) h15L)
    have h19_17 : listGetOpt ls17 19 = some (.i64 am) :=
      Eq.trans (listGetOptSetNe _ _ 17 19 _ hSet17 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 16 19 _ hSet16 (by decide)) h19L)
    have hInitExec : execInstrs mod f { stack := [], locals := ls, mem := mem }
        [.localGet 14, .localSet 16, .localGet 15, .localSet 17] =
        .normal { stack := [], locals := ls17, mem := mem } := by
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          ([.localGet 14] ++ ([.localSet 16] ++ ([.localGet 15] ++ [.localSet 17]))) = _
      rw [execInstrsAppend, execLocalGet mod f 14 _ h14L]; dsimp only
      rw [execInstrsAppend, execLocalSet mod f 16 (.i64 cl) [] ls ls16 mem hSet16]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 15 _ h15_16]; dsimp only
      exact execLocalSet mod f 17 (.i64 sh) [] ls16 ls17 mem hSet17
    obtain ⟨lsPass, hPassExec, hOkPass, h10Pass, h11Pass, h14Pass, h15Pass, h19Pass, h16Pass, h17Pass, hNCl, hNSh⟩ :=
      evalCutPassOk mod f nn pm anc ep op cl sh edges hReady hEdgesEnd hCl hSh hFFuel ls17 mem
        hOk17 hEdges h16_17 h17_17
    rw [h10_17] at h10Pass
    rw [h11_17] at h11Pass
    rw [h14_17] at h14Pass
    rw [h15_17] at h15Pass
    rw [h19_17] at h19Pass
    let ncl := passClosure edges cl
    let nsh := passShield edges sh
    have hSub : (edges.length + 2) - iter = ((edges.length + 2) - (iter + 1)) + 1 := subSuccEq hIter
    have hUnfold : evalCutLoop ((edges.length + 2) - iter) edges cl sh =
        cond (natEq ncl cl && natEq nsh sh) (cl, sh)
          (evalCutLoop ((edges.length + 2) - (iter + 1)) edges ncl nsh) := by
      rw [hSub]; rfl
    have hMid : execInstrs mod f { stack := [], locals := lsPass, mem := mem }
        [.localGet 16, .localGet 14, .i64Eq, .localGet 17, .localGet 15, .i64Eq, .i32And] =
        .normal { stack := [.i32 (cond (natEq ncl cl && natEq nsh sh) 1 0)], locals := lsPass, mem := mem } := by
      change execInstrs mod f { stack := [], locals := lsPass, mem := mem }
          ([.localGet 16] ++ ([.localGet 14] ++ ([.i64Eq] ++
           ([.localGet 17] ++ ([.localGet 15] ++ ([.i64Eq] ++ [.i32And])))))) = _
      rw [execInstrsAppend, execLocalGet mod f 16 _ h16Pass]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 14 _ h14Pass]; dsimp only
      rw [execInstrsAppend, execI64Eq mod f ncl cl [] lsPass mem hNCl hCl]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 17 _ h17Pass]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 15 _ h15Pass]; dsimp only
      rw [execInstrsAppend, execI64Eq mod f nsh sh _ lsPass mem hNSh hSh]; dsimp only
      exact execI32AndBool mod f (natEq ncl cl) (natEq nsh sh) [] lsPass mem
    have hPreBr : execInstrs mod f { stack := [], locals := ls, mem := mem }
        ([.localGet 14, .localSet 16, .localGet 15, .localSet 17] ++
         wasmForLoop 8 4 wasmEvalCutPassStep ++
         [.localGet 16, .localGet 14, .i64Eq, .localGet 17, .localGet 15, .i64Eq, .i32And, .brIf 1]) =
        cond (natEq ncl cl && natEq nsh sh)
          (.branch 1 { stack := [], locals := lsPass, mem := mem })
          (.normal { stack := [], locals := lsPass, mem := mem }) := by
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          (([.localGet 14, .localSet 16, .localGet 15, .localSet 17] ++
            wasmForLoop 8 4 wasmEvalCutPassStep) ++
           ([.localGet 16, .localGet 14, .i64Eq, .localGet 17, .localGet 15, .i64Eq, .i32And] ++ [.brIf 1])) = _
      rw [execInstrsAppend]
      have hBoth : execInstrs mod f { stack := [], locals := ls, mem := mem }
          ([.localGet 14, .localSet 16, .localGet 15, .localSet 17] ++ wasmForLoop 8 4 wasmEvalCutPassStep) =
          .normal { stack := [], locals := lsPass, mem := mem } := by
        rw [execInstrsAppend, hInitExec]; dsimp only; exact hPassExec
      rw [hBoth]; dsimp only
      rw [execInstrsAppend, hMid]; dsimp only
      exact execBrIfBool mod f 1 (natEq ncl cl && natEq nsh sh) [] lsPass mem
    cases hConv : (natEq ncl cl && natEq nsh sh) with
    | true =>
      rw [hConv] at hUnfold
      have hPairEq : (cl, sh) = target := Eq.trans hUnfold.symm hLoopL
      have hClEq : cl = target.1 := congrArg Prod.fst hPairEq
      have hShEq : sh = target.2 := congrArg Prod.snd hPairEq
      refine Or.inr (Or.inl ⟨lsPass, mem, ?_, ?_⟩)
      · unfold wasmEvalCutOuterStep
        change execInstrs mod f { stack := [], locals := ls, mem := mem }
            (([.localGet 14, .localSet 16, .localGet 15, .localSet 17] ++
              wasmForLoop 8 4 wasmEvalCutPassStep ++
              [.localGet 16, .localGet 14, .i64Eq, .localGet 17, .localGet 15, .i64Eq, .i32And, .brIf 1]) ++
             [.localGet 16, .localSet 14, .localGet 17, .localSet 15]) = _
        rw [execInstrsAppend, hPreBr, hConv]; rfl
      · rw [hClEq] at h14Pass hCl
        rw [hShEq] at h15Pass hSh
        exact ⟨lsPass, rfl, hOkPass, h19Pass, h14Pass, h15Pass, hCl, hSh⟩
    | false =>
      rw [hConv] at hUnfold
      have hLoopNext : evalCutLoop ((edges.length + 2) - (iter + 1)) edges ncl nsh = target :=
        Eq.trans hUnfold.symm hLoopL
      obtain ⟨ls14', hSet14', _⟩ := listSetSomeOfLt lsPass 14 (.i64 ncl) (hOkPass.1 ▸ (@natBltTrueIff 14 23).mp rfl)
      have hOk14' := evalCutParamsSetGe6 (natBleTrueIff 6 14 |>.mp rfl) hSet14' hOkPass
      obtain ⟨ls15', hSet15', _⟩ := listSetSomeOfLt ls14' 15 (.i64 nsh) (hOk14'.1 ▸ (@natBltTrueIff 15 23).mp rfl)
      have hOk15' := evalCutParamsSetGe6 (natBleTrueIff 6 15 |>.mp rfl) hSet15' hOk14'
      have h17_14' : listGetOpt ls14' 17 = some (.i64 nsh) :=
        Eq.trans (listGetOptSetNe _ _ 14 17 _ hSet14' (by decide)) h17Pass
      have h10_15' : listGetOpt ls15' 10 = some (.i32 iter) :=
        Eq.trans (listGetOptSetNe _ _ 15 10 _ hSet15' (by decide))
          (Eq.trans (listGetOptSetNe _ _ 14 10 _ hSet14' (by decide)) h10Pass)
      have h11_15' : listGetOpt ls15' 11 = some (.i32 (edges.length + 2)) :=
        Eq.trans (listGetOptSetNe _ _ 15 11 _ hSet15' (by decide))
          (Eq.trans (listGetOptSetNe _ _ 14 11 _ hSet14' (by decide)) h11Pass)
      obtain ⟨lsNext, hSet10N, _⟩ := listSetSomeOfLt ls15' 10 (.i32 (iter + 1)) (hOk15'.1 ▸ (@natBltTrueIff 10 23).mp rfl)
      have hOkNext := evalCutParamsSetGe6 (natBleTrueIff 6 10 |>.mp rfl) hSet10N hOk15'
      have h19Next : listGetOpt lsNext 19 = some (.i64 am) :=
        Eq.trans (listGetOptSetNe _ _ 10 19 _ hSet10N (by decide))
          (Eq.trans (listGetOptSetNe _ _ 15 19 _ hSet15' (by decide))
            (Eq.trans (listGetOptSetNe _ _ 14 19 _ hSet14' (by decide)) h19Pass))
      have h14Next : listGetOpt lsNext 14 = some (.i64 ncl) :=
        Eq.trans (listGetOptSetNe _ _ 10 14 _ hSet10N (by decide))
          (Eq.trans (listGetOptSetNe _ _ 15 14 _ hSet15' (by decide)) (listGetOptSetSelf _ _ _ _ hSet14'))
      have h15Next : listGetOpt lsNext 15 = some (.i64 nsh) :=
        Eq.trans (listGetOptSetNe _ _ 10 15 _ hSet10N (by decide)) (listGetOptSetSelf _ _ _ _ hSet15')
      refine Or.inl ⟨ls15', mem, ?_, h10_15', h11_15', lsNext, hSet10N, rfl, hOkNext, h19Next, ncl, nsh, h14Next, h15Next, hNCl, hNSh, hLoopNext⟩
      unfold wasmEvalCutOuterStep
      change execInstrs mod f { stack := [], locals := ls, mem := mem }
          (([.localGet 14, .localSet 16, .localGet 15, .localSet 17] ++
            wasmForLoop 8 4 wasmEvalCutPassStep ++
            [.localGet 16, .localGet 14, .i64Eq, .localGet 17, .localGet 15, .i64Eq, .i32And, .brIf 1]) ++
           ([.localGet 16] ++ ([.localSet 14] ++ ([.localGet 17] ++ [.localSet 15])))) = _
      rw [execInstrsAppend, hPreBr, hConv]; dsimp only [cond]
      rw [execInstrsAppend, execLocalGet mod f 16 _ h16Pass]; dsimp only
      rw [execInstrsAppend, execLocalSet mod f 14 (.i64 ncl) [] lsPass ls14' mem hSet14']; dsimp only
      rw [execInstrsAppend, execLocalGet mod f 17 _ h17_14']; dsimp only
      exact execLocalSet mod f 15 (.i64 nsh) [] ls14' ls15' mem hSet15'
  exact execWasmForLoopDone mod 10 11 (edges.length + 2) fuel wasmEvalCutOuterStep Inv Done (edges.length + 2)
    hMaxIters32 hFuelEq ls0 lsInit mem hSet10
    (Eq.trans (listGetOptSetNe _ _ 10 11 _ hSet10 (by decide)) h11)
    hInv0 hDoneNormal hStep

theorem evalCutSafeLoopOk (mod : WModule) (fuel nn pm anc ep op sh am cl : Nat)
    (edges : List (Nat × Nat))
    (hReady : evalCutCallReady mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hPm : pm < u64Mod) (hSh : sh < u64Mod)
    (hFuel : edges.length + 2 ≤ fuel)
    (ls0 : List WVal) (mem : WMem)
    (hOk : evalCutParamsOk ls0 nn pm anc ep edges.length op)
    (hEdges : memHasEdges mem ep edges)
    (h14 : listGetOpt ls0 14 = some (.i64 cl))
    (h15 : listGetOpt ls0 15 = some (.i64 sh))
    (h18 : listGetOpt ls0 18 = some (.i64 1))
    (h19 : listGetOpt ls0 19 = some (.i64 am)) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (wasmForLoop 8 4 wasmEvalCutSafeStep) =
        .normal { stack := [], locals := lsOut, mem := mem } ∧
      evalCutParamsOk lsOut nn pm anc ep edges.length op ∧
      listGetOpt lsOut 14 = some (.i64 cl) ∧
      listGetOpt lsOut 15 = some (.i64 sh) ∧
      listGetOpt lsOut 19 = some (.i64 am) ∧
      listGetOpt lsOut 18 = some (.i64 (boolToNat (evalAllEdgesSafe pm sh edges))) := by
  have hNe32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesEnd)
  have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  obtain ⟨lsInit, hSet8, _⟩ := listSetSomeOfLt ls0 8 (.i32 0) (hOk.1 ▸ (@natBltTrueIff 8 23).mp rfl)
  have hOkInit := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8 hOk
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ evalCutParamsOk ls nn pm anc ep edges.length op ∧
    listGetOpt ls 14 = some (.i64 cl) ∧
    listGetOpt ls 15 = some (.i64 sh) ∧
    listGetOpt ls 19 = some (.i64 am) ∧
    ∃ b : Bool,
      listGetOpt ls 18 = some (.i64 (boolToNat b)) ∧
      (b && evalAllEdgesSafe pm sh (listDrop i edges)) = evalAllEdgesSafe pm sh edges
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hOkInit,
      Eq.trans (listGetOptSetNe _ _ 8 14 _ hSet8 (by decide)) h14,
      Eq.trans (listGetOptSetNe _ _ 8 15 _ hSet8 (by decide)) h15,
      Eq.trans (listGetOptSetNe _ _ 8 19 _ hSet8 (by decide)) h19,
      true,
      Eq.trans (listGetOptSetNe _ _ 8 18 _ hSet8 (by decide)) h18,
      Bool.true_and _⟩
  have hLoop := execWasmForLoop mod 8 4 edges.length fuel wasmEvalCutSafeStep Inv 1
    hNe32 hFuel ls0 lsInit mem hSet8 hOkInit.2.2.2.2.2.1 hInv0
  have hStep : ∀ f i ls m,
      i < edges.length → 1 ≤ f → Inv i ls m →
      listGetOpt ls 8 = some (.i32 i) → listGetOpt ls 4 = some (.i32 edges.length) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } wasmEvalCutSafeStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 8 = some (.i32 i) ∧ listGetOpt ls' 4 = some (.i32 edges.length) ∧
        (∃ lsNext, listSet ls' 8 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m') := by
    intro f i ls m hi hf hInv h8 h4
    obtain ⟨hm, hOkL, h14L, h15L, h19L, b, h18L, hEqB⟩ := hInv
    subst m
    have hPred : ∃ f', f = f' + 1 := by
      cases f with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.zero_lt_succ 0))
      | succ f' => exact ⟨f', rfl⟩
    obtain ⟨f', rfl⟩ := hPred
    obtain ⟨⟨u, v⟩, hEdge⟩ := listGetOptExists edges i hi
    obtain ⟨hLoadU, hLoadV⟩ := hEdges i u v hEdge
    have hDrop : listDrop i edges = (u, v) :: listDrop (i + 1) edges := listDropStep edges i (u, v) hEdge
    have hI32 : i < u32Mod := Nat.lt_trans hi hNe32
    have hMulEnd : i * 16 + 16 ≤ edges.length * 16 := by
      have h1 : (i + 1) * 16 ≤ edges.length * 16 := Nat.mul_le_mul_right 16 hi
      rw [addMulSplit, Nat.one_mul] at h1; exact h1
    have hMul32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 16) hMulEnd) (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd))
    have hPtr32 : ep + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (edgeAddrBound hEdgesEnd hi))
    have hu64 : u < u64Mod := loadU64LELt hLoadU
    have hv64 : v < u64Mod := loadU64LELt hLoadV
    obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls 9 (.i32 (ep + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 9 23).mp rfl)
    have hOk9 := evalCutParamsSetGe6 (natBleTrueIff 6 9 |>.mp rfl) hSet9 hOkL
    have h9_9 : listGetOpt ls9 9 = some (.i32 (ep + i * 16)) := listGetOptSetSelf _ _ _ _ hSet9
    obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls9 12 (.i64 u) (hOk9.1 ▸ (@natBltTrueIff 12 23).mp rfl)
    have hOk12 := evalCutParamsSetGe6 (natBleTrueIff 6 12 |>.mp rfl) hSet12 hOk9
    obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 v) (hOk12.1 ▸ (@natBltTrueIff 13 23).mp rfl)
    have hOk13 := evalCutParamsSetGe6 (natBleTrueIff 6 13 |>.mp rfl) hSet13 hOk12
    have hPres13 (k : Nat) (hk9 : 9 ≠ k) (hk12 : 12 ≠ k) (hk13 : 13 ≠ k) : listGetOpt ls13 k = listGetOpt ls k := by
      rw [listGetOptSetNe _ _ 13 k _ hSet13 (fun h => hk13 h.symm)]
      rw [listGetOptSetNe _ _ 12 k _ hSet12 (fun h => hk12 h.symm)]
      exact listGetOptSetNe _ _ 9 k _ hSet9 (fun h => hk9 h.symm)
    have h12_13 : listGetOpt ls13 12 = some (.i64 u) :=
      Eq.trans (listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)) (listGetOptSetSelf _ _ _ _ hSet12)
    have h13_13 : listGetOpt ls13 13 = some (.i64 v) := listGetOptSetSelf _ _ _ _ hSet13
    have h15_13 : listGetOpt ls13 15 = some (.i64 sh) :=
      Eq.trans (hPres13 15 (by decide) (by decide) (by decide)) h15L
    have h14_13 : listGetOpt ls13 14 = some (.i64 cl) :=
      Eq.trans (hPres13 14 (by decide) (by decide) (by decide)) h14L
    have h18_13 : listGetOpt ls13 18 = some (.i64 (boolToNat b)) :=
      Eq.trans (hPres13 18 (by decide) (by decide) (by decide)) h18L
    have h19_13 : listGetOpt ls13 19 = some (.i64 am) :=
      Eq.trans (hPres13 19 (by decide) (by decide) (by decide)) h19L
    have h8_13 : listGetOpt ls13 8 = some (.i32 i) :=
      Eq.trans (hPres13 8 (by decide) (by decide) (by decide)) h8
    let ednc := edgeDoesNotCross pm sh u v
    have hEdncLt : ednc < u64Mod := edgeDoesNotCrossLt pm sh u v
    have hTy3 : listGetOpt mod.types fnEdgeDoesNotCross.typeIdx = some tyI64_4 := by
      rw [hReady.1]; rfl
    have hCallEdnc : ∀ rest0 locals0 mem0,
        execInstrs mod (f' + 1) { stack := .i64 v :: .i64 u :: .i64 sh :: .i64 pm :: rest0, locals := locals0, mem := mem0 }
          [.call fnIdxEdgeDoesNotCross] =
          .normal { stack := .i64 ednc :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
      modOkCall4 hReady.2.2.2.1 hTy3 rfl rfl rfl f' pm sh u v rest0 locals0 mem0 ednc
        (fun m0 => execEdgeDoesNotCrossBody mod f' pm sh u v hPm hSh hu64 hv64 m0)
    let isBad : Bool := !(natEq ednc 1)
    have hPre : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
        [ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
          .i64Load 0, .localSet 12,
          .localGet 9, .i64Load 8, .localSet 13,
          .localGet 1, .localGet 15, .localGet 12, .localGet 13,
          .call fnIdxEdgeDoesNotCross, .i64Const 1, .i64Ne ] =
        .normal { stack := [.i32 (cond isBad 1 0)], locals := ls13, mem := mem } := by
      change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
          ([.localGet 3] ++ ([.localGet 8] ++ ([.i32Const 16] ++ ([.i32Mul] ++ ([.i32Add] ++ ([.localTee 9] ++
           ([.i64Load 0] ++ ([.localSet 12] ++ ([.localGet 9] ++ ([.i64Load 8] ++ ([.localSet 13] ++
           ([.localGet 1] ++ ([.localGet 15] ++ ([.localGet 12] ++ ([.localGet 13] ++
           ([.call fnIdxEdgeDoesNotCross] ++ ([.i64Const 1] ++ [.i64Ne]))))))))))))))))) = _
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 3 _ hOkL.2.2.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 8 _ h8]; dsimp only
      rw [execInstrsAppend, execI32Const mod (f' + 1) 16 _ h16_32]; dsimp only
      rw [execInstrsAppend, execI32Mul mod (f' + 1) i 16 [.i32 ep] ls mem hI32 h16_32 hMul32]; dsimp only
      rw [execInstrsAppend, execI32Add mod (f' + 1) ep (i * 16) [] ls mem hEp32 hMul32 hPtr32]; dsimp only
      rw [execInstrsAppend, execLocalTee mod (f' + 1) 9 (.i32 (ep + i * 16)) [] ls ls9 mem hSet9]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f' + 1) 0 (ep + i * 16) u [] ls9 mem hPtr32 hLoadU]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f' + 1) 12 (.i64 u) [] ls9 ls12 mem hSet12]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 9 _ (Eq.trans (listGetOptSetNe _ _ 12 9 _ hSet12 (by decide)) h9_9)]; dsimp only
      rw [execInstrsAppend, execI64Load mod (f' + 1) 8 (ep + i * 16) v [] ls12 mem hPtr32 hLoadV]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (f' + 1) 13 (.i64 v) [] ls12 ls13 mem hSet13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 1 _ hOk13.2.2.1]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 15 _ h15_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 12 _ h12_13]; dsimp only
      rw [execInstrsAppend, execLocalGet mod (f' + 1) 13 _ h13_13]; dsimp only
      rw [execInstrsAppend, hCallEdnc [] ls13 mem]; dsimp only
      rw [execInstrsAppend, execI64Const mod (f' + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      exact execI64Ne mod (f' + 1) ednc 1 [] ls13 mem hEdncLt (ltU64 1 rfl)
    obtain ⟨ls18', hSet18', _⟩ := listSetSomeOfLt ls13 18 (.i64 0) (hOk13.1 ▸ (@natBltTrueIff 18 23).mp rfl)
    let lsAfter := cond isBad ls18' ls13
    have hAfter : execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem } wasmEvalCutSafeStep =
        .normal { stack := [], locals := lsAfter, mem := mem } := by
      unfold wasmEvalCutSafeStep
      change execInstrs mod (f' + 1) { stack := [], locals := ls, mem := mem }
          ([ .localGet 3, .localGet 8, .i32Const 16, .i32Mul, .i32Add, .localTee 9,
             .i64Load 0, .localSet 12,
             .localGet 9, .i64Load 8, .localSet 13,
             .localGet 1, .localGet 15, .localGet 12, .localGet 13,
             .call fnIdxEdgeDoesNotCross, .i64Const 1, .i64Ne ] ++ [.ifElse .empty [.i64Const 0, .localSet 18] []]) = _
      rw [execInstrsAppend, hPre]; dsimp only
      have ht : execInstrs mod (f' + 1) { stack := [], locals := ls13, mem := mem } [.i64Const 0, .localSet 18] =
          .normal { stack := [], locals := ls18', mem := mem } := by
        change execInstrs mod (f' + 1) { stack := [], locals := ls13, mem := mem } ([.i64Const 0] ++ [.localSet 18]) = _
        rw [execInstrsAppend, execI64Const mod (f' + 1) 0 _ u64ModPos]; dsimp only
        exact execLocalSet mod (f' + 1) 18 (.i64 0) [] ls13 ls18' mem hSet18'
      rw [execIfElseBoolEmpty mod (f' + 1) isBad [] ls13 mem [.i64Const 0, .localSet 18] []
        { stack := [], locals := ls18', mem := mem } { stack := [], locals := ls13, mem := mem }
        ht (execInstrsNil mod (f' + 1) _)]
      dsimp only [lsAfter]
      cases isBad <;> rfl
    let bNext : Bool := b && natEq ednc 1
    have hAfterOk : evalCutParamsOk lsAfter nn pm anc ep edges.length op ∧
        listGetOpt lsAfter 8 = some (.i32 i) ∧
        listGetOpt lsAfter 14 = some (.i64 cl) ∧
        listGetOpt lsAfter 15 = some (.i64 sh) ∧
        listGetOpt lsAfter 19 = some (.i64 am) ∧
        listGetOpt lsAfter 18 = some (.i64 (boolToNat bNext)) := by
      cases hB : natEq ednc 1 with
      | true =>
        have hBadF : isBad = false := by dsimp only [isBad]; rw [hB]; rfl
        have hLsEq : lsAfter = ls13 := by dsimp only [lsAfter]; rw [hBadF]; rfl
        rw [hLsEq]
        refine ⟨hOk13, h8_13, h14_13, h15_13, h19_13, ?_⟩
        have hEqBN : bNext = b := by dsimp only [bNext]; rw [hB, Bool.and_true]
        rw [hEqBN]; exact h18_13
      | false =>
        have hBadT : isBad = true := by dsimp only [isBad]; rw [hB]; rfl
        have hLsEq : lsAfter = ls18' := by dsimp only [lsAfter]; rw [hBadT]; rfl
        rw [hLsEq]
        refine ⟨evalCutParamsSetGe6 (natBleTrueIff 6 18 |>.mp rfl) hSet18' hOk13,
          Eq.trans (listGetOptSetNe _ _ 18 8 _ hSet18' (by decide)) h8_13,
          Eq.trans (listGetOptSetNe _ _ 18 14 _ hSet18' (by decide)) h14_13,
          Eq.trans (listGetOptSetNe _ _ 18 15 _ hSet18' (by decide)) h15_13,
          Eq.trans (listGetOptSetNe _ _ 18 19 _ hSet18' (by decide)) h19_13,
          ?_⟩
        have hEqBN : bNext = false := by dsimp only [bNext]; rw [hB, Bool.and_false]
        rw [hEqBN]; exact listGetOptSetSelf _ _ _ _ hSet18'
    obtain ⟨lsNext, hSet8N, _⟩ := listSetSomeOfLt lsAfter 8 (.i32 (i + 1)) (hAfterOk.1.1 ▸ (@natBltTrueIff 8 23).mp rfl)
    have hOkNext := evalCutParamsSetGe6 (natBleTrueIff 6 8 |>.mp rfl) hSet8N hAfterOk.1
    refine ⟨lsAfter, mem, hAfter, hAfterOk.2.1, hAfterOk.1.2.2.2.2.2.1, lsNext, hSet8N,
      rfl, hOkNext,
      Eq.trans (listGetOptSetNe _ _ 8 14 _ hSet8N (by decide)) hAfterOk.2.2.1,
      Eq.trans (listGetOptSetNe _ _ 8 15 _ hSet8N (by decide)) hAfterOk.2.2.2.1,
      Eq.trans (listGetOptSetNe _ _ 8 19 _ hSet8N (by decide)) hAfterOk.2.2.2.2.1,
      bNext,
      Eq.trans (listGetOptSetNe _ _ 8 18 _ hSet8N (by decide)) hAfterOk.2.2.2.2.2,
      ?_⟩
    dsimp only [bNext]
    rw [Bool.and_assoc]
    have hStepEq : (natEq ednc 1 && evalAllEdgesSafe pm sh (listDrop (i + 1) edges)) =
        evalAllEdgesSafe pm sh (listDrop i edges) := by
      rw [hDrop]; rfl
    rw [hStepEq]
    exact hEqB
  obtain ⟨lsOut, mOut, hExec, hmOut, hOkOut, h14Out, h15Out, h19Out, bF, h18Out, hEqF⟩ := hLoop hStep
  subst mOut
  rw [listDropLength] at hEqF
  have hSafeT : evalAllEdgesSafe pm sh [] = true := rfl
  rw [hSafeT, Bool.and_true] at hEqF
  rw [hEqF] at h18Out
  exact ⟨lsOut, hExec, hOkOut, h14Out, h15Out, h19Out, h18Out⟩

theorem execEvalCutBodyOk (mod : WModule) (fuel nn pm anc ep op : Nat)
    (edges : List (Nat × Nat))
    (hReady : evalCutCallReady mod)
    (hNn : nn ≤ 64)
    (hAnc : anc < nn)
    (hPm : pm < u64Mod)
    (hBnd : allEdgesBounded nn edges = true)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : 2 * edges.length + 68 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges) :
    ∃ lsOut memOut ev,
      evalCutBitmask nn pm anc edges = some ev ∧
      execInstrs mod fuel
          { stack := [],
            locals := [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] ++
              fnEvalCutBitmask.locals.map wValDefault,
            mem := mem }
          wasmEvalCutBody =
        .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 op ∧
      memPreservesRange mem memOut (op + 56) memPageBytes ∧
      memHasCutEval memOut op ev := by
  let ls0 : List WVal :=
    [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] ++
    fnEvalCutBitmask.locals.map wValDefault
  have hOk0 : evalCutParamsOk ls0 nn pm anc ep edges.length op :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNn64 : nn < u64Mod := Nat.lt_of_le_of_lt hNn (ltU64 64 rfl)
  have hAnc64 : anc < 64 := Nat.lt_of_lt_of_le hAnc hNn
  have hAncU64 : anc < u64Mod := Nat.lt_trans hAnc hNn64
  have hNeLe : edges.length ≤ 4096 := edgesLenLe4096OfEnd hEdgesEnd
  have hNe32 : edges.length < u32Mod := ltU32OfLe4096 hNeLe
  have h2_32 : 2 < u32Mod := ltU32OfLePage (natBleTrueIff 2 65536 |>.mp rfl)
  have hMax32 : edges.length + 2 < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.add_le_add_right hNeLe 2) (natBleTrueIff 4098 65536 |>.mp rfl))
  have hOp32 : op < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right op _) hOutEnd)
  have hDisj' : edges.length = 0 ∨ ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep := Or.inr hDisj
  have hFuelBnd : edges.length + 1 ≤ fuel := by
    have h1 : edges.length + 1 ≤ 2 * edges.length + 68 := by
      rw [Nat.two_mul]
      exact Nat.add_le_add (Nat.le_add_right _ _) (natBleTrueIff 1 68 |>.mp rfl)
    exact Nat.le_trans h1 hFuel
  have hFuelOut : 2 * edges.length + 5 ≤ fuel :=
    Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 5 68 |>.mp rfl) _) hFuel
  have hFuelSafe : edges.length + 2 ≤ fuel := by
    have h1 : edges.length + 2 ≤ 2 * edges.length + 68 := by
      rw [Nat.two_mul]
      exact Nat.add_le_add (Nat.le_add_right _ _) (natBleTrueIff 2 68 |>.mp rfl)
    exact Nat.le_trans h1 hFuel
  have hPredFuel : ∃ f1, fuel = f1 + 1 := by
    have hPos : 0 < fuel := Nat.lt_of_lt_of_le (Nat.add_pos_right _ (Nat.zero_lt_succ 67)) hFuel
    cases fuel with
    | zero => exact absurd hPos (Nat.lt_irrefl 0)
    | succ f1 => exact ⟨f1, rfl⟩
  obtain ⟨f1, rfl⟩ := hPredFuel
  have hFuelWire : max nn edges.length + 1 ≤ f1 := by
    have hMaxBound : max nn edges.length ≤ 2 * edges.length + 66 :=
      match Nat.decLe nn edges.length with
      | isTrue le =>
        Nat.le_trans (Nat.le_of_eq (if_pos le))
          (by rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right _ edges.length) (Nat.le_add_right _ 66))
      | isFalse notLe =>
        Nat.le_trans (Nat.le_of_eq (if_neg notLe))
          (Nat.le_trans hNn (Nat.le_trans (natBleTrueIff 64 66 |>.mp rfl) (Nat.le_add_left 66 (2 * edges.length))))
    have hMaxLe : max nn edges.length + 2 ≤ 2 * edges.length + 68 :=
      Nat.add_le_add_right hMaxBound 2
    have h2 : max nn edges.length + 2 ≤ f1 + 1 := Nat.le_trans hMaxLe hFuel
    exact Nat.le_of_succ_le_succ h2
  obtain ⟨ls1, hGuards, hOk1⟩ := evalCutGuardsOk mod (f1 + 1) nn pm anc ep edges.length op
    hNn hAnc hEdgesEnd hOutEnd hDisj' ls0 mem hOk0
  have hBndExec := evalCutBoundsLoop mod (f1 + 1) nn pm anc ep op edges hNn hEdgesEnd hFuelBnd ls1 mem hOk1 hEdges
  rw [hBnd] at hBndExec
  obtain ⟨ls2, hBounds, hOk2⟩ := hBndExec
  let am := bitSet 0 anc
  have hAmLt : am < u64Mod := by
    dsimp only [am]
    rw [← bitOr64Shl1EqBitSet u64ModPos hAnc64]
    exact bitOr64Lt u64ModPos (wShl64Lt 1 anc)
  obtain ⟨ls19, hSet19, _⟩ := listSetSomeOfLt ls2 19 (.i64 am) (hOk2.1 ▸ (@natBltTrueIff 19 23).mp rfl)
  have hOk19 := evalCutParamsSetGe6 (natBleTrueIff 6 19 |>.mp rfl) hSet19 hOk2
  obtain ⟨ls14, hSet14, _⟩ := listSetSomeOfLt ls19 14 (.i64 pm) (hOk19.1 ▸ (@natBltTrueIff 14 23).mp rfl)
  have hOk14 := evalCutParamsSetGe6 (natBleTrueIff 6 14 |>.mp rfl) hSet14 hOk19
  obtain ⟨ls15, hSet15, _⟩ := listSetSomeOfLt ls14 15 (.i64 am) (hOk14.1 ▸ (@natBltTrueIff 15 23).mp rfl)
  have hOk15 := evalCutParamsSetGe6 (natBleTrueIff 6 15 |>.mp rfl) hSet15 hOk14
  obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls15 11 (.i32 (edges.length + 2)) (hOk15.1 ▸ (@natBltTrueIff 11 23).mp rfl)
  have hOk11 := evalCutParamsSetGe6 (natBleTrueIff 6 11 |>.mp rfl) hSet11 hOk15
  have h19_11 : listGetOpt ls11 19 = some (.i64 am) :=
    Eq.trans (listGetOptSetNe _ _ 11 19 _ hSet11 (by decide))
      (Eq.trans (listGetOptSetNe _ _ 15 19 _ hSet15 (by decide))
        (Eq.trans (listGetOptSetNe _ _ 14 19 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet19)))
  have h14_11 : listGetOpt ls11 14 = some (.i64 pm) :=
    Eq.trans (listGetOptSetNe _ _ 11 14 _ hSet11 (by decide))
      (Eq.trans (listGetOptSetNe _ _ 15 14 _ hSet15 (by decide)) (listGetOptSetSelf _ _ _ _ hSet14))
  have h15_11 : listGetOpt ls11 15 = some (.i64 am) :=
    Eq.trans (listGetOptSetNe _ _ 11 15 _ hSet11 (by decide)) (listGetOptSetSelf _ _ _ _ hSet15)
  have h11_11 : listGetOpt ls11 11 = some (.i32 (edges.length + 2)) := listGetOptSetSelf _ _ _ _ hSet11
  have hSetup : execInstrs mod (f1 + 1) { stack := [], locals := ls2, mem := mem }
      [ .i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
        .localGet 1, .localSet 14,
        .localGet 19, .localSet 15,
        .localGet 4, .i32Const 2, .i32Add, .localSet 11 ] =
      .normal { stack := [], locals := ls11, mem := mem } := by
    change execInstrs mod (f1 + 1) { stack := [], locals := ls2, mem := mem }
        ([.i64Const 0] ++ ([.i64Const 1] ++ ([.localGet 2] ++ ([.i64Shl] ++ ([.i64Or] ++ ([.localSet 19] ++
         ([.localGet 1] ++ ([.localSet 14] ++ ([.localGet 19] ++ ([.localSet 15] ++
         ([.localGet 4] ++ ([.i32Const 2] ++ ([.i32Add] ++ [.localSet 11]))))))))))))) = _
    rw [execInstrsAppend, execI64Const mod (f1 + 1) 0 _ u64ModPos]; dsimp only
    rw [execInstrsAppend, execI64Const mod (f1 + 1) 1 _ (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 2 _ hOk2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI64Shl mod (f1 + 1) 1 anc _ _ _ (ltU64 1 rfl) hAncU64]; dsimp only
    rw [execInstrsAppend, execI64Or mod (f1 + 1) 0 (wShl64 1 anc) [] ls2 mem u64ModPos (wShl64Lt 1 anc)]
    rw [bitOr64Shl1EqBitSet u64ModPos hAnc64]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (f1 + 1) 19 (.i64 am) [] ls2 ls19 mem hSet19]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 1 _ hOk19.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (f1 + 1) 14 (.i64 pm) [] ls19 ls14 mem hSet14]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 19 _ (Eq.trans (listGetOptSetNe _ _ 14 19 _ hSet14 (by decide)) (listGetOptSetSelf _ _ _ _ hSet19))]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (f1 + 1) 15 (.i64 am) [] ls14 ls15 mem hSet15]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 4 _ hOk15.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execI32Const mod (f1 + 1) 2 _ h2_32]; dsimp only
    rw [execInstrsAppend, execI32Add mod (f1 + 1) edges.length 2 [] ls15 mem hNe32 h2_32 hMax32]; dsimp only
    exact execLocalSet mod (f1 + 1) 11 (.i32 (edges.length + 2)) [] ls15 ls11 mem hSet11
  let loopPair := evalCutLoop (edges.length + 2) edges pm am
  let wc := loopPair.1
  let sh := loopPair.2
  obtain ⟨ls3, hOuter, hOk3, h19_3, h14_3, h15_3, hWcLt, hShLt⟩ :=
    evalCutOuterLoopOk mod (f1 + 1) nn pm anc ep op am edges hReady hEdgesEnd hPm hAmLt hFuelOut
      ls11 mem hOk11 hEdges h14_11 h15_11 h11_11 h19_11
  obtain ⟨ls3b, hSet18, _⟩ := listSetSomeOfLt ls3 18 (.i64 1) (hOk3.1 ▸ (@natBltTrueIff 18 23).mp rfl)
  have hOk3b := evalCutParamsSetGe6 (natBleTrueIff 6 18 |>.mp rfl) hSet18 hOk3
  have h14_3b : listGetOpt ls3b 14 = some (.i64 wc) :=
    Eq.trans (listGetOptSetNe _ _ 18 14 _ hSet18 (by decide)) h14_3
  have h15_3b : listGetOpt ls3b 15 = some (.i64 sh) :=
    Eq.trans (listGetOptSetNe _ _ 18 15 _ hSet18 (by decide)) h15_3
  have h19_3b : listGetOpt ls3b 19 = some (.i64 am) :=
    Eq.trans (listGetOptSetNe _ _ 18 19 _ hSet18 (by decide)) h19_3
  have h18_3b : listGetOpt ls3b 18 = some (.i64 1) := listGetOptSetSelf _ _ _ _ hSet18
  obtain ⟨ls4, hSafe, hOk4, h14_4, h15_4, h19_4, h18_4⟩ :=
    evalCutSafeLoopOk mod (f1 + 1) nn pm anc ep op sh am wc edges hReady hEdgesEnd hPm hShLt hFuelSafe
      ls3b mem hOk3b hEdges h14_3b h15_3b h18_3b h19_3b
  let allSafe := evalAllEdgesSafe pm sh edges
  let cutOk := bitmapAirgapOk pm sh am wc
  have hCutOkLt : cutOk < u64Mod := bitmapAirgapOkLt pm sh am wc
  obtain ⟨ls20, hSet20, _⟩ := listSetSomeOfLt ls4 20 (.i64 cutOk) (hOk4.1 ▸ (@natBltTrueIff 20 23).mp rfl)
  have hOk20 := evalCutParamsSetGe6 (natBleTrueIff 6 20 |>.mp rfl) hSet20 hOk4
  obtain ⟨lsCertOut, mCert, hWireBody, hPagesCert, hPreCert, hPostCert, hCert⟩ :=
    execCheckWireCertBodyOk mod f1 nn anc pm sh ep op edges hNn hAncU64 hPm hShLt hEdgesEnd hOutEnd hDisj'
      hFuelWire mem hPages hEdges
  have hTy3 : listGetOpt mod.types fnBitmapAirgapOk.typeIdx = some tyI64_4 := by
    rw [hReady.1]; rfl
  have hTy6 : listGetOpt mod.types fnCheckWireCert.typeIdx = some tyCheckWireCert := by
    rw [hReady.1]; rfl
  have hCallBitmap : ∀ rest0 locals0 mem0,
      execInstrs mod (f1 + 1) { stack := .i64 wc :: .i64 am :: .i64 sh :: .i64 pm :: rest0, locals := locals0, mem := mem0 }
        [.call fnIdxBitmapAirgapOk] =
        .normal { stack := .i64 cutOk :: rest0, locals := locals0, mem := mem0 } := fun rest0 locals0 mem0 =>
    modOkCall4 hReady.2.2.2.2.1 hTy3 rfl rfl rfl f1 pm sh am wc rest0 locals0 mem0 cutOk
      (fun m0 => execBitmapAirgapOkBody mod f1 pm sh am wc hPm hShLt hAmLt hWcLt m0)
  have hCallWire : ∀ rest0 locals0,
      execInstrs mod (f1 + 1)
          { stack := .i32 op :: .i32 edges.length :: .i32 ep :: .i64 sh :: .i64 pm :: .i64 anc :: .i64 nn :: rest0,
            locals := locals0, mem := mem }
          [.call fnIdxCheckWireCert] =
        .normal { stack := .i64 1 :: rest0, locals := locals0, mem := mCert } := fun rest0 locals0 =>
    modOkCall7CheckWireCert hReady.2.2.2.2.2 hTy6 rfl rfl f1 nn anc pm sh ep edges.length op rest0 locals0 mem mCert 1
      ⟨lsCertOut, hWireBody⟩
  let cert : WireNodeCert := { numNodes := nn, anchor := anc, policyMask := pm, shieldMask := sh, edges := edges }
  let bWireCut := checkCutMask cert
  let bWireTaint := checkTaintPath cert
  obtain ⟨ls21, hSet21, _⟩ := listSetSomeOfLt ls20 21 (.i64 (boolToNat bWireCut)) (hOk20.1 ▸ (@natBltTrueIff 21 23).mp rfl)
  have hOk21 := evalCutParamsSetGe6 (natBleTrueIff 6 21 |>.mp rfl) hSet21 hOk20
  obtain ⟨ls22, hSet22, _⟩ := listSetSomeOfLt ls21 22 (.i64 (boolToNat bWireTaint)) (hOk21.1 ▸ (@natBltTrueIff 22 23).mp rfl)
  have hOk22 := evalCutParamsSetGe6 (natBleTrueIff 6 22 |>.mp rfl) hSet22 hOk21
  have hPostSteps : execInstrs mod (f1 + 1) { stack := [], locals := ls4, mem := mem }
      [ .localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
        .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
        .call fnIdxCheckWireCert, .drop,
        .localGet 5, .i64Load 40, .localSet 21,
        .localGet 5, .i64Load 48, .localSet 22 ] =
      .normal { stack := [], locals := ls22, mem := mCert } := by
    change execInstrs mod (f1 + 1) { stack := [], locals := ls4, mem := mem }
        ([.localGet 1] ++ ([.localGet 15] ++ ([.localGet 19] ++ ([.localGet 14] ++ ([.call fnIdxBitmapAirgapOk] ++
         ([.localSet 20] ++ ([.localGet 0] ++ ([.localGet 2] ++ ([.localGet 1] ++ ([.localGet 15] ++
         ([.localGet 3] ++ ([.localGet 4] ++ ([.localGet 5] ++ ([.call fnIdxCheckWireCert] ++ ([.drop] ++
         ([.localGet 5] ++ ([.i64Load 40] ++ ([.localSet 21] ++
         ([.localGet 5] ++ ([.i64Load 48] ++ [.localSet 22])))))))))))))))))))) = _
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 1 _ hOk4.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 15 _ h15_4]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 19 _ h19_4]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 14 _ h14_4]; dsimp only
    rw [execInstrsAppend, hCallBitmap [] ls4 mem]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (f1 + 1) 20 (.i64 cutOk) [] ls4 ls20 mem hSet20]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 0 _ hOk20.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 2 _ hOk20.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 1 _ hOk20.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 15 _ (Eq.trans (listGetOptSetNe _ _ 20 15 _ hSet20 (by decide)) h15_4)]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 3 _ hOk20.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 4 _ hOk20.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 5 _ hOk20.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, hCallWire [] ls20]; dsimp only
    rw [execInstrsAppend, execDrop mod (f1 + 1) (.i64 1) [] ls20 mCert]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 5 _ hOk20.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f1 + 1) 40 op (boolToNat bWireCut) [] ls20 mCert hOp32 hCert.2.2.2.2.2.1]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (f1 + 1) 21 (.i64 (boolToNat bWireCut)) [] ls20 ls21 mCert hSet21]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (f1 + 1) 5 _ hOk21.2.2.2.2.2.2]; dsimp only
    rw [execInstrsAppend, execI64Load mod (f1 + 1) 48 op (boolToNat bWireTaint) [] ls21 mCert hOp32 hCert.2.2.2.2.2.2]; dsimp only
    exact execLocalSet mod (f1 + 1) 22 (.i64 (boolToNat bWireTaint)) [] ls21 ls22 mCert hSet22
  have hSet18Exec : execInstrs mod (f1 + 1) { stack := [], locals := ls3, mem := mem } [.i64Const 1, .localSet 18] =
      .normal { stack := [], locals := ls3b, mem := mem } := by
    change execInstrs mod (f1 + 1) { stack := [], locals := ls3, mem := mem } ([.i64Const 1] ++ [.localSet 18]) = _
    rw [execInstrsAppend, execI64Const mod (f1 + 1) 1 _ (ltU64 1 rfl)]; dsimp only
    exact execLocalSet mod (f1 + 1) 18 (.i64 1) [] ls3 ls3b mem hSet18
  have hPres22 (k : Nat) (hk20 : 20 ≠ k) (hk21 : 21 ≠ k) (hk22 : 22 ≠ k) : listGetOpt ls22 k = listGetOpt ls4 k := by
    rw [listGetOptSetNe _ _ 22 k _ hSet22 (fun h => hk22 h.symm)]
    rw [listGetOptSetNe _ _ 21 k _ hSet21 (fun h => hk21 h.symm)]
    exact listGetOptSetNe _ _ 20 k _ hSet20 (fun h => hk20 h.symm)
  have h14_22 : listGetOpt ls22 14 = some (.i64 wc) :=
    Eq.trans (hPres22 14 (by decide) (by decide) (by decide)) h14_4
  have h15_22 : listGetOpt ls22 15 = some (.i64 sh) :=
    Eq.trans (hPres22 15 (by decide) (by decide) (by decide)) h15_4
  have h18_22 : listGetOpt ls22 18 = some (.i64 (boolToNat allSafe)) :=
    Eq.trans (hPres22 18 (by decide) (by decide) (by decide)) h18_4
  have h20_22 : listGetOpt ls22 20 = some (.i64 cutOk) :=
    Eq.trans (listGetOptSetNe _ _ 22 20 _ hSet22 (by decide))
      (Eq.trans (listGetOptSetNe _ _ 21 20 _ hSet21 (by decide)) (listGetOptSetSelf _ _ _ _ hSet20))
  have h21_22 : listGetOpt ls22 21 = some (.i64 (boolToNat bWireCut)) :=
    Eq.trans (listGetOptSetNe _ _ 22 21 _ hSet22 (by decide)) (listGetOptSetSelf _ _ _ _ hSet21)
  have h22_22 : listGetOpt ls22 22 = some (.i64 (boolToNat bWireTaint)) := listGetOptSetSelf _ _ _ _ hSet22
  have hOpB (k : Nat) (hk : k + 8 ≤ 56) : op + k + 8 ≤ memPageBytes := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk op) hOutEnd
  have hPagesC : 1 ≤ mCert.pages := by rw [hPagesCert]; exact hPages
  let cutIntact := natEq cutOk 1 && allSafe
  obtain ⟨m1, hSt1, hPg1, hL1, hPre1, hPost1⟩ := storeU64LEMemory hPagesC (hOpB 0 (natBleTrueIff 8 56 |>.mp rfl)) (val := boolToNat cutIntact)
  have hP1 : 1 ≤ m1.pages := by rw [hPg1]; exact hPagesC
  obtain ⟨m2, hSt2, hPg2, hL2, hPre2, hPost2⟩ := storeU64LEMemory hP1 (hOpB 8 (natBleTrueIff 16 56 |>.mp rfl)) (val := wc)
  have hP2 : 1 ≤ m2.pages := by rw [hPg2]; exact hP1
  obtain ⟨m3, hSt3, hPg3, hL3, hPre3, hPost3⟩ := storeU64LEMemory hP2 (hOpB 16 (natBleTrueIff 24 56 |>.mp rfl)) (val := sh)
  have hP3 : 1 ≤ m3.pages := by rw [hPg3]; exact hP2
  obtain ⟨m4, hSt4, hPg4, hL4, hPre4, hPost4⟩ := storeU64LEMemory hP3 (hOpB 24 (natBleTrueIff 32 56 |>.mp rfl)) (val := boolToNat allSafe)
  have hP4 : 1 ≤ m4.pages := by rw [hPg4]; exact hP3
  obtain ⟨m5, hSt5, hPg5, hL5, hPre5, hPost5⟩ := storeU64LEMemory hP4 (hOpB 32 (natBleTrueIff 40 56 |>.mp rfl)) (val := boolToNat bWireCut)
  have hP5 : 1 ≤ m5.pages := by rw [hPg5]; exact hP4
  obtain ⟨m6, hSt6, hPg6, hL6, hPre6, hPost6⟩ := storeU64LEMemory hP5 (hOpB 40 (natBleTrueIff 48 56 |>.mp rfl)) (val := boolToNat bWireTaint)
  have hP6 : 1 ≤ m6.pages := by rw [hPg6]; exact hP5
  obtain ⟨m7, hSt7, hPg7, hL7, hPre7, hPost7⟩ := storeU64LEMemory hP6 (hOpB 48 (Nat.le_refl 56)) (val := nn)
  have hWrite : execInstrs mod (f1 + 1) { stack := [], locals := ls22, mem := mCert } wasmEvalCutWriteOut =
      .normal { stack := [.i64 1], locals := ls22, mem := m7 } := by
    unfold wasmEvalCutWriteOut
    have hEqAll : natEq (boolToNat allSafe) 1 = allSafe := by cases allSafe <;> rfl
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 20] _ _ (execLocalGet mod (f1 + 1) 20 _ h20_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (f1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (f1 + 1) cutOk 1 _ ls22 mCert hCutOkLt (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 18] _ _ (execLocalGet mod (f1 + 1) 18 _ h18_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (f1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (f1 + 1) (boolToNat allSafe) 1 _ ls22 mCert (boolToNatLtU64 _) (ltU64 1 rfl))) ?_; dsimp only
    rw [hEqAll]
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i32And] _ _ (execI32AndBool mod (f1 + 1) (natEq cutOk 1) allSafe _ ls22 mCert)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]] _ _ (execBoolToI64 mod (f1 + 1) cutIntact 1 0 _ ls22 mCert (ltU64 1 rfl) u64ModPos)) ?_; dsimp only
    rw [show cond cutIntact 1 0 = boolToNat cutIntact from rfl]
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (f1 + 1) 0 op (boolToNat cutIntact) [] ls22 mCert m1 hOp32 (boolToNatLtU64 _) hSt1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 14] _ _ (execLocalGet mod (f1 + 1) 14 _ h14_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 8] _ _ (execI64Store mod (f1 + 1) 8 op wc [] ls22 m1 m2 hOp32 hWcLt hSt2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 15] _ _ (execLocalGet mod (f1 + 1) 15 _ h15_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 16] _ _ (execI64Store mod (f1 + 1) 16 op sh [] ls22 m2 m3 hOp32 hShLt hSt3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 18] _ _ (execLocalGet mod (f1 + 1) 18 _ h18_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 24] _ _ (execI64Store mod (f1 + 1) 24 op (boolToNat allSafe) [] ls22 m3 m4 hOp32 (boolToNatLtU64 _) hSt4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 21] _ _ (execLocalGet mod (f1 + 1) 21 _ h21_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 32] _ _ (execI64Store mod (f1 + 1) 32 op (boolToNat bWireCut) [] ls22 m4 m5 hOp32 (boolToNatLtU64 _) hSt5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 22] _ _ (execLocalGet mod (f1 + 1) 22 _ h22_22)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 40] _ _ (execI64Store mod (f1 + 1) 40 op (boolToNat bWireTaint) [] ls22 m5 m6 hOp32 (boolToNatLtU64 _) hSt6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (f1 + 1) 5 _ hOk22.2.2.2.2.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (f1 + 1) 0 _ hOk22.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (f1 + 1) _ [.i64Store 48] _ _ (execI64Store mod (f1 + 1) 48 op nn [] ls22 m6 m7 hOp32 hNn64 hSt7)) ?_; dsimp only
    exact execI64Const mod (f1 + 1) 1 { stack := [], locals := ls22, mem := m7 } (ltU64 1 rfl)
  let ev : CutEval :=
    { cutIntact := cutIntact
      writeClosureMask := wc
      shieldMask := sh
      allEdgesSafe := allSafe
      wireCertCutMaskOk := bWireCut
      wireCertTaintPathOk := bWireTaint
      numNodes := nn }
  have hEvEq : evalCutBitmask nn pm anc edges = some ev := by
    unfold evalCutBitmask
    rw [natBleTrueIff nn maxWireNodes |>.mpr hNn, natBltTrueIff.mpr hAnc, hBnd]
    rfl
  refine ⟨ls22, m7, ev, hEvEq, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wasmEvalCutBody
    have hAssoc :
        (wasmEvalCutGuards ++
         wasmForLoop 8 4 wasmEvalCutBoundStep ++
         [.i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
          .localGet 1, .localSet 14,
          .localGet 19, .localSet 15,
          .localGet 4, .i32Const 2, .i32Add, .localSet 11] ++
         wasmForLoop 10 11 wasmEvalCutOuterStep ++
         [.i64Const 1, .localSet 18] ++
         wasmForLoop 8 4 wasmEvalCutSafeStep ++
         [.localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
          .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
          .call fnIdxCheckWireCert, .drop,
          .localGet 5, .i64Load 40, .localSet 21,
          .localGet 5, .i64Load 48, .localSet 22] ++
         wasmEvalCutWriteOut) =
        (wasmEvalCutGuards ++
         (wasmForLoop 8 4 wasmEvalCutBoundStep ++
          ([.i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
            .localGet 1, .localSet 14,
            .localGet 19, .localSet 15,
            .localGet 4, .i32Const 2, .i32Add, .localSet 11] ++
           (wasmForLoop 10 11 wasmEvalCutOuterStep ++
            ([.i64Const 1, .localSet 18] ++
             (wasmForLoop 8 4 wasmEvalCutSafeStep ++
              ([.localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
                .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
                .call fnIdxCheckWireCert, .drop,
                .localGet 5, .i64Load 40, .localSet 21,
                .localGet 5, .i64Load 48, .localSet 22] ++
               wasmEvalCutWriteOut))))))) := by
      rw [appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc]
    rw [hAssoc, execInstrsAppend, hGuards]; dsimp only
    rw [execInstrsAppend, hBounds]; dsimp only
    rw [execInstrsAppend, hSetup]; dsimp only
    rw [execInstrsAppend, hOuter]; dsimp only
    rw [execInstrsAppend, hSet18Exec]; dsimp only
    rw [execInstrsAppend, hSafe]; dsimp only
    rw [execInstrsAppend, hPostSteps]; dsimp only
    exact hWrite
  · exact Eq.trans hPg7 (Eq.trans hPg6 (Eq.trans hPg5 (Eq.trans hPg4 (Eq.trans hPg3 (Eq.trans hPg2 (Eq.trans hPg1 hPagesCert))))))
  · exact memPreservesRangeTrans hPreCert
      (memPreservesRangeTrans hPre1
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 8) hPre2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 16) hPre3)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 24) hPre4)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 32) hPre5)
      (memPreservesRangeTrans (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 40) hPre6)
        (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right op 48) hPre7)))))))
  · have ha (d : Nat) (hd : d ≤ 56) : op + d ≤ op + 56 := Nat.add_le_add_left hd op
    exact memPreservesRangeTrans hPostCert
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 8 (natBleTrueIff 8 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost1)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 16 (natBleTrueIff 16 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost2)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 24 (natBleTrueIff 24 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost3)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 32 (natBleTrueIff 32 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost4)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 40 (natBleTrueIff 40 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost5)
      (memPreservesRangeTrans (memPreservesRangeOfSub (ha 48 (natBleTrueIff 48 56 |>.mp rfl)) (Nat.le_refl memPageBytes) hPost6)
        hPost7))))))
  · rw [i64MaskId (boolToNatLtU64 cutIntact)] at hL1
    rw [i64MaskId hWcLt] at hL2
    rw [i64MaskId hShLt] at hL3
    rw [i64MaskId (boolToNatLtU64 allSafe)] at hL4
    rw [i64MaskId (boolToNatLtU64 bWireCut)] at hL5
    rw [i64MaskId (boolToNatLtU64 bWireTaint)] at hL6
    rw [i64MaskId hNn64] at hL7
    have hD (j k : Nat) (hjk : j + 8 ≤ k) {mA mB : WMem} {val : Nat}
        (hSt : storeU64LE mA (op + k) val = some mB) :
        loadU64LE mB (op + j) = loadU64LE mA (op + j) :=
      loadU64LEStoreU64LEDisjoint hSt (Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hjk op))
    have h0 : loadU64LE m7 (op + 0) = some (boolToNat cutIntact) := by
      rw [hD 0 48 (natBleTrueIff 8 48 |>.mp rfl) hSt7,
          hD 0 40 (natBleTrueIff 8 40 |>.mp rfl) hSt6,
          hD 0 32 (natBleTrueIff 8 32 |>.mp rfl) hSt5,
          hD 0 24 (natBleTrueIff 8 24 |>.mp rfl) hSt4,
          hD 0 16 (natBleTrueIff 8 16 |>.mp rfl) hSt3,
          hD 0 8 (Nat.le_refl 8) hSt2]; exact hL1
    have h8 : loadU64LE m7 (op + 8) = some wc := by
      rw [hD 8 48 (natBleTrueIff 16 48 |>.mp rfl) hSt7,
          hD 8 40 (natBleTrueIff 16 40 |>.mp rfl) hSt6,
          hD 8 32 (natBleTrueIff 16 32 |>.mp rfl) hSt5,
          hD 8 24 (natBleTrueIff 16 24 |>.mp rfl) hSt4,
          hD 8 16 (Nat.le_refl 16) hSt3]; exact hL2
    have h16 : loadU64LE m7 (op + 16) = some sh := by
      rw [hD 16 48 (natBleTrueIff 24 48 |>.mp rfl) hSt7,
          hD 16 40 (natBleTrueIff 24 40 |>.mp rfl) hSt6,
          hD 16 32 (natBleTrueIff 24 32 |>.mp rfl) hSt5,
          hD 16 24 (Nat.le_refl 24) hSt4]; exact hL3
    have h24 : loadU64LE m7 (op + 24) = some (boolToNat allSafe) := by
      rw [hD 24 48 (natBleTrueIff 32 48 |>.mp rfl) hSt7,
          hD 24 40 (natBleTrueIff 32 40 |>.mp rfl) hSt6,
          hD 24 32 (Nat.le_refl 32) hSt5]; exact hL4
    have h32 : loadU64LE m7 (op + 32) = some (boolToNat bWireCut) := by
      rw [hD 32 48 (natBleTrueIff 40 48 |>.mp rfl) hSt7,
          hD 32 40 (Nat.le_refl 40) hSt6]; exact hL5
    have h40 : loadU64LE m7 (op + 40) = some (boolToNat bWireTaint) := by
      rw [hD 40 48 (Nat.le_refl 48) hSt7]; exact hL6
    exact ⟨h0, h8, h16, h24, h32, h40, hL7⟩

theorem execEvalCutBodyFailClosed (mod : WModule) (fuel nn pm anc ep op : Nat)
    (edges : List (Nat × Nat))
    (hNn64 : nn < u64Mod) (hAnc64 : anc < u64Mod)
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hOutEnd : op + 56 ≤ memPageBytes)
    (hDisj : edges.length = 0 ∨ ep + edges.length * 16 ≤ op ∨ op + 56 ≤ ep)
    (hFuel : edges.length + 1 ≤ fuel)
    (mem : WMem) (hEdges : memHasEdges mem ep edges)
    (hNone : evalCutBitmask nn pm anc edges = none) :
    ∃ lsR,
      execInstrs mod fuel
          { stack := [],
            locals := [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] ++
              fnEvalCutBitmask.locals.map wValDefault,
            mem := mem }
          wasmEvalCutBody =
        .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
  let ls0 : List WVal :=
    [.i64 nn, .i64 pm, .i64 anc, .i32 ep, .i32 edges.length, .i32 op] ++
    fnEvalCutBitmask.locals.map wValDefault
  have hOk0 : evalCutParamsOk ls0 nn pm anc ep edges.length op :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCondFalse : (Nat.ble nn maxWireNodes && Nat.blt anc nn && allEdgesBounded nn edges) = false := by
    unfold evalCutBitmask at hNone
    cases hC : (Nat.ble nn maxWireNodes && Nat.blt anc nn && allEdgesBounded nn edges) with
    | false => rfl
    | true => rw [hC] at hNone; cases hNone
  unfold wasmEvalCutBody
  have hBodyAssoc :
      (wasmEvalCutGuards ++
       wasmForLoop 8 4 wasmEvalCutBoundStep ++
       [.i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
        .localGet 1, .localSet 14,
        .localGet 19, .localSet 15,
        .localGet 4, .i32Const 2, .i32Add, .localSet 11] ++
       wasmForLoop 10 11 wasmEvalCutOuterStep ++
       [.i64Const 1, .localSet 18] ++
       wasmForLoop 8 4 wasmEvalCutSafeStep ++
       [.localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
        .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
        .call fnIdxCheckWireCert, .drop,
        .localGet 5, .i64Load 40, .localSet 21,
        .localGet 5, .i64Load 48, .localSet 22] ++
       wasmEvalCutWriteOut) =
      (wasmEvalCutGuards ++
       (wasmForLoop 8 4 wasmEvalCutBoundStep ++
        ([.i64Const 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or, .localSet 19,
          .localGet 1, .localSet 14,
          .localGet 19, .localSet 15,
          .localGet 4, .i32Const 2, .i32Add, .localSet 11] ++
         (wasmForLoop 10 11 wasmEvalCutOuterStep ++
          ([.i64Const 1, .localSet 18] ++
           (wasmForLoop 8 4 wasmEvalCutSafeStep ++
            ([.localGet 1, .localGet 15, .localGet 19, .localGet 14, .call fnIdxBitmapAirgapOk, .localSet 20,
              .localGet 0, .localGet 2, .localGet 1, .localGet 15, .localGet 3, .localGet 4, .localGet 5,
              .call fnIdxCheckWireCert, .drop,
              .localGet 5, .i64Load 40, .localSet 21,
              .localGet 5, .i64Load 48, .localSet 22] ++
             wasmEvalCutWriteOut))))))) := by
    rw [appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc, appendAssoc]
  rw [hBodyAssoc]
  cases hNnB : Nat.ble nn maxWireNodes with
  | false =>
    have hGt : 64 < nn := by
      cases Nat.lt_or_ge 64 nn with
      | inl h => exact h
      | inr h =>
        have hT : Nat.ble nn maxWireNodes = true := natBleTrueIff nn 64 |>.mpr h
        rw [hNnB] at hT; cases hT
    obtain ⟨lsR, hRet⟩ := evalCutGuardsFailScalar mod fuel nn pm anc ep edges.length op hNn64 hAnc64 (Or.inl hGt) ls0 mem hOk0
    exact ⟨lsR, execInstrsAppendRet mod fuel _ _ _ _ hRet⟩
  | true =>
    have hNnLe : nn ≤ 64 := natBleTrueIff nn 64 |>.mp hNnB
    cases hAncB : Nat.blt anc nn with
    | false =>
      have hGe : nn ≤ anc := by
        cases Nat.lt_or_ge anc nn with
        | inl h => exact absurd (natBltTrueIff.mpr h) (by rw [hAncB]; exact Bool.false_ne_true)
        | inr h => exact h
      obtain ⟨lsR, hRet⟩ := evalCutGuardsFailScalar mod fuel nn pm anc ep edges.length op hNn64 hAnc64 (Or.inr hGe) ls0 mem hOk0
      exact ⟨lsR, execInstrsAppendRet mod fuel _ _ _ _ hRet⟩
    | true =>
      have hAncLt : anc < nn := natBltTrueIff.mp hAncB
      rw [hNnB, hAncB] at hCondFalse
      have hBndFalse : allEdgesBounded nn edges = false := by
        cases hB : allEdgesBounded nn edges with
        | false => rfl
        | true => rw [hB] at hCondFalse; cases hCondFalse
      obtain ⟨ls1, hGuards, hOk1⟩ := evalCutGuardsOk mod fuel nn pm anc ep edges.length op
        hNnLe hAncLt hEdgesEnd hOutEnd hDisj ls0 mem hOk0
      have hLoopRet := evalCutBoundsLoop mod fuel nn pm anc ep op edges hNnLe hEdgesEnd hFuel ls1 mem hOk1 hEdges
      rw [hBndFalse] at hLoopRet
      obtain ⟨lsR, hRet⟩ := hLoopRet
      refine ⟨lsR, ?_⟩
      rw [execInstrsAppend, hGuards]; dsimp only
      exact execInstrsAppendRet mod fuel _ _ _ _ hRet

/-! ## 4. `add_unique_edge` (`fnIdx 19`) & `eval_verdict_bin` (`fnIdx 20`) -/

/-! ### 4.1 `listGetOpt` Append Helpers, `deriveClauseEdges` Bounds, & `add_unique_edge` -/

theorem listGetOptAppendLeft {α : Type} : ∀ (xs ys : List α) (i : Nat),
    i < xs.length → listGetOpt (xs ++ ys) i = listGetOpt xs i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, hi => listGetOptAppendLeft xs ys k (Nat.lt_of_succ_lt_succ hi)

theorem listGetOptAppendSelf {α : Type} : ∀ (xs : List α) (y : α),
    listGetOpt (xs ++ [y]) xs.length = some y
  | [], _ => rfl
  | _ :: xs, y => listGetOptAppendSelf xs y

theorem listGetOptGeLengthNone {α : Type} : ∀ (xs : List α) (i : Nat),
    xs.length ≤ i → listGetOpt xs i = none
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ :: xs, k + 1, h => listGetOptGeLengthNone xs k (Nat.le_of_succ_le_succ h)

theorem listGetOptAppendSingleCases {α : Type} (xs : List α) (y : α) :
    ∀ i x, listGetOpt (xs ++ [y]) i = some x → (i < xs.length ∧ listGetOpt xs i = some x) ∨ (i = xs.length ∧ x = y) := by
  intro i x hGet
  cases Nat.lt_or_ge i xs.length with
  | inl hLt =>
    rw [listGetOptAppendLeft xs [y] i hLt] at hGet
    exact Or.inl ⟨hLt, hGet⟩
  | inr hGe =>
    cases Nat.lt_or_ge xs.length i with
    | inl hGt =>
      have hLen : (xs ++ [y]).length = xs.length + 1 := lengthAppend xs [y]
      have hGe' : (xs ++ [y]).length ≤ i := by rw [hLen]; exact hGt
      rw [listGetOptGeLengthNone (xs ++ [y]) i hGe'] at hGet
      cases hGet
    | inr hLe =>
      have hEq : i = xs.length := Nat.le_antisymm hLe hGe
      subst hEq
      rw [listGetOptAppendSelf xs y] at hGet
      injection hGet with hX
      exact Or.inr ⟨rfl, hX.symm⟩

theorem hasEdgeCompleteLocal : ∀ (es : List (Nat × Nat)) (u v : Nat),
    (u, v) ∈ es → hasEdge es (u, v) = true
  | [], _, _, h => nomatch h
  | x :: xs, u, v, h => by
    unfold hasEdge
    cases h with
    | head _ =>
      have hPair : pairEqBool (u, v) (u, v) = true := by
        unfold pairEqBool
        exact andTrueIff.mpr ⟨natEqRefl u, natEqRefl v⟩
      rw [hPair]; rfl
    | tail _ hTail =>
      rw [hasEdgeCompleteLocal xs u v hTail]
      cases pairEqBool x (u, v) <;> rfl

theorem addUniqueEdgeLengthLe (es : List (Nat × Nat)) (u v : Nat) :
    (addUniqueEdge es u v).length ≤ es.length + 1 := by
  unfold addUniqueEdge
  cases hasEdge es (u, v) with
  | true => exact Nat.le_succ _
  | false => dsimp only [cond]; rw [lengthAppend]; exact Nat.le_refl _

theorem addUniqueEdgeEqOfMem (es : List (Nat × Nat)) (u v : Nat) (h : (u, v) ∈ es) :
    addUniqueEdge es u v = es := by
  unfold addUniqueEdge
  rw [hasEdgeCompleteLocal es u v h]
  rfl

theorem deriveClauseEdgesLengthLe (es : List (Nat × Nat)) (idx : Nat) (c : ClauseInput) (am : Nat) :
    (deriveClauseEdges es idx c am).length ≤ es.length + 4 := by
  unfold deriveClauseEdges
  let actId := nodeClauseBase + idx
  let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
  let e1 := cond (bitAt em 0) (addUniqueEdge es nodeUntrustedSource actId) (addUniqueEdge es nodeTrustedSource actId)
  let e2 := cond (bitAt em 1) (addUniqueEdge e1 actId nodeBoundaryAnchor) e1
  let e3 := cond (bitAt em 2) (addUniqueEdge e2 actId nodeTaintedSink) e2
  have h1 : e1.length ≤ es.length + 1 := by
    dsimp only [e1]
    cases bitAt em 0 <;> exact addUniqueEdgeLengthLe es _ actId
  cases hB1 : bitAt em 1 with
  | false =>
    have h2 : e2.length ≤ es.length + 1 := by dsimp only [e2]; rw [hB1]; exact h1
    have h3 : e3.length ≤ es.length + 2 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact Nat.le_trans h2 (Nat.le_succ _)
      | true => exact Nat.le_trans (addUniqueEdgeLengthLe e2 actId nodeTaintedSink) (Nat.add_le_add_right h2 1)
    cases hB3 : bitAt em 3 with
    | false => exact Nat.le_trans (by dsimp only; rw [hB3]; exact h3) (Nat.add_le_add_left (natBleTrueIff 2 4 |>.mp rfl) es.length)
    | true =>
      dsimp only; rw [hB3]
      have h3a := addUniqueEdgeLengthLe e3 nodeBreachSource actId
      have h4 := addUniqueEdgeLengthLe (addUniqueEdge e3 nodeBreachSource actId) actId nodeBoundaryAnchor
      exact Nat.le_trans h4 (Nat.le_trans (Nat.add_le_add_right h3a 1) (Nat.add_le_add_right h3 2))
  | true =>
    have h2 : e2.length ≤ es.length + 2 := by
      dsimp only [e2]; rw [hB1]
      exact Nat.le_trans (addUniqueEdgeLengthLe e1 actId nodeBoundaryAnchor) (Nat.add_le_add_right h1 1)
    have hIn2 : (actId, nodeBoundaryAnchor) ∈ e2 := by
      dsimp only [e2]; rw [hB1]
      exact (memAddUniqueEdgeIff e1 actId nodeBoundaryAnchor actId nodeBoundaryAnchor).mpr (Or.inr ⟨rfl, rfl⟩)
    have h3 : e3.length ≤ es.length + 3 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact Nat.le_trans h2 (Nat.le_succ _)
      | true => exact Nat.le_trans (addUniqueEdgeLengthLe e2 actId nodeTaintedSink) (Nat.add_le_add_right h2 1)
    have hIn3 : (actId, nodeBoundaryAnchor) ∈ e3 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact hIn2
      | true => exact (memAddUniqueEdgeIff e2 actId nodeTaintedSink actId nodeBoundaryAnchor).mpr (Or.inl hIn2)
    cases hB3 : bitAt em 3 with
    | false => exact Nat.le_trans (by dsimp only; rw [hB3]; exact h3) (Nat.add_le_add_left (natBleTrueIff 3 4 |>.mp rfl) es.length)
    | true =>
      dsimp only; rw [hB3]
      have hIn3a : (actId, nodeBoundaryAnchor) ∈ addUniqueEdge e3 nodeBreachSource actId :=
        (memAddUniqueEdgeIff e3 nodeBreachSource actId actId nodeBoundaryAnchor).mpr (Or.inl hIn3)
      rw [addUniqueEdgeEqOfMem (addUniqueEdge e3 nodeBreachSource actId) actId nodeBoundaryAnchor hIn3a]
      exact Nat.le_trans (addUniqueEdgeLengthLe e3 nodeBreachSource actId) (Nat.add_le_add_right h3 1)

theorem deriveClauseEdgesStepLengths {es : List (Nat × Nat)} {idx : Nat} (c : ClauseInput) (am : Nat)
    (hBound : es.length + 4 ≤ 200) :
    let actId := nodeClauseBase + idx
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    let e1 := cond (bitAt em 0) (addUniqueEdge es nodeUntrustedSource actId) (addUniqueEdge es nodeTrustedSource actId)
    let e2 := cond (bitAt em 1) (addUniqueEdge e1 actId nodeBoundaryAnchor) e1
    let e3 := cond (bitAt em 2) (addUniqueEdge e2 actId nodeTaintedSink) e2
    let e3a := addUniqueEdge e3 nodeBreachSource actId
    es.length < 200 ∧
    e1.length < 200 ∧
    e2.length < 200 ∧
    (e3.length < 200 ∨ hasEdge e3 (nodeBreachSource, actId) = true) ∧
    (e3a.length < 200 ∨ hasEdge e3a (actId, nodeBoundaryAnchor) = true) ∧
    (deriveClauseEdges es idx c am).length ≤ 200 := by
  let actId := nodeClauseBase + idx
  let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
  let e1 := cond (bitAt em 0) (addUniqueEdge es nodeUntrustedSource actId) (addUniqueEdge es nodeTrustedSource actId)
  let e2 := cond (bitAt em 1) (addUniqueEdge e1 actId nodeBoundaryAnchor) e1
  let e3 := cond (bitAt em 2) (addUniqueEdge e2 actId nodeTaintedSink) e2
  let e3a := addUniqueEdge e3 nodeBreachSource actId
  have h1Le : e1.length ≤ es.length + 1 := by
    dsimp only [e1]; cases bitAt em 0 <;> exact addUniqueEdgeLengthLe es _ actId
  have hEsLt : es.length < 200 := by
    have h04 : es.length + 0 < es.length + 4 := Nat.add_lt_add_left ((@natBltTrueIff 0 4).mp rfl) _
    rw [Nat.add_zero] at h04
    exact Nat.lt_of_lt_of_le h04 hBound
  have h1Lt : e1.length < 200 := by
    have h4 : es.length + 1 < es.length + 4 := Nat.add_lt_add_left ((@natBltTrueIff 1 4).mp rfl) _
    exact Nat.lt_of_le_of_lt h1Le (Nat.lt_of_lt_of_le h4 hBound)
  have hOut : (deriveClauseEdges es idx c am).length ≤ 200 :=
    Nat.le_trans (deriveClauseEdgesLengthLe es idx c am) hBound
  cases hB1 : bitAt em 1 with
  | false =>
    have h2Le : e2.length ≤ es.length + 1 := by dsimp only [e2]; rw [hB1]; exact h1Le
    have h2Lt : e2.length < 200 :=
      Nat.lt_of_le_of_lt h2Le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ((@natBltTrueIff 1 4).mp rfl) _) hBound)
    have h3Le : e3.length ≤ es.length + 2 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact Nat.le_trans h2Le (Nat.le_succ _)
      | true => exact Nat.le_trans (addUniqueEdgeLengthLe e2 _ _) (Nat.add_le_add_right h2Le 1)
    have h3Lt : e3.length < 200 :=
      Nat.lt_of_le_of_lt h3Le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ((@natBltTrueIff 2 4).mp rfl) _) hBound)
    have h3aLt : e3a.length < 200 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (addUniqueEdgeLengthLe e3 _ _) (Nat.add_le_add_right h3Le 1))
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ((@natBltTrueIff 3 4).mp rfl) _) hBound)
    exact ⟨hEsLt, h1Lt, h2Lt, Or.inl h3Lt, Or.inl h3aLt, hOut⟩
  | true =>
    have h2Le : e2.length ≤ es.length + 2 := by
      dsimp only [e2]; rw [hB1]
      exact Nat.le_trans (addUniqueEdgeLengthLe e1 _ _) (Nat.add_le_add_right h1Le 1)
    have h2Lt : e2.length < 200 :=
      Nat.lt_of_le_of_lt h2Le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ((@natBltTrueIff 2 4).mp rfl) _) hBound)
    have h3Le : e3.length ≤ es.length + 3 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact Nat.le_trans h2Le (Nat.le_succ _)
      | true => exact Nat.le_trans (addUniqueEdgeLengthLe e2 _ _) (Nat.add_le_add_right h2Le 1)
    have h3Lt : e3.length < 200 :=
      Nat.lt_of_le_of_lt h3Le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ((@natBltTrueIff 3 4).mp rfl) _) hBound)
    have hIn2 : (actId, nodeBoundaryAnchor) ∈ e2 := by
      dsimp only [e2]; rw [hB1]
      exact (memAddUniqueEdgeIff e1 _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    have hIn3 : (actId, nodeBoundaryAnchor) ∈ e3 := by
      dsimp only [e3]
      cases bitAt em 2 with
      | false => exact hIn2
      | true => exact (memAddUniqueEdgeIff e2 _ _ _ _).mpr (Or.inl hIn2)
    have hIn3a : (actId, nodeBoundaryAnchor) ∈ e3a :=
      (memAddUniqueEdgeIff e3 _ _ _ _).mpr (Or.inl hIn3)
    exact ⟨hEsLt, h1Lt, h2Lt, Or.inl h3Lt, Or.inr (hasEdgeCompleteLocal e3a _ _ hIn3a), hOut⟩

def wasmAddUniqueEdgeStep : List WInstr :=
  [ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
    .i64Load 0, .localSet 6,
    .localGet 5, .i64Load 8, .localSet 7,
    .localGet 6, .localGet 2, .i64Eq,
    .localGet 7, .localGet 3, .i64Eq,
    .i32And,
    .ifElse .empty [.localGet 1, .ret] [] ]

def wasmAddUniqueEdgeBody : List WInstr :=
  wasmForLoop 4 1 wasmAddUniqueEdgeStep ++
  [ .localGet 1, .i32Const 200, .i32GeU, .ifElse .empty [.localGet 1, .ret] [],
    .localGet 0, .localGet 1, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
    .localGet 2, .i64Store 0,
    .localGet 5, .localGet 3, .i64Store 8,
    .localGet 1, .i32Const 1, .i32Add ]

def fnAddUniqueEdge : WFunc :=
  { typeIdx := 9, locals := [.i32, .i32, .i64, .i64], body := wasmAddUniqueEdgeBody }

def addUniqueEdgeParamsOk (ls : List WVal) (ep ec u v : Nat) : Prop :=
  ls.length = 8 ∧
  listGetOpt ls 0 = some (.i32 ep) ∧
  listGetOpt ls 1 = some (.i32 ec) ∧
  listGetOpt ls 2 = some (.i64 u) ∧
  listGetOpt ls 3 = some (.i64 v)

theorem addUniqueEdgeParamsSetGe4 {ls ls' : List WVal} {k : Nat} {val : WVal}
    {ep ec u v : Nat} (hk : 4 ≤ k) (hSet : listSet ls k val = some ls')
    (hOk : addUniqueEdgeParamsOk ls ep ec u v) :
    addUniqueEdgeParamsOk ls' ep ec u v := by
  have hLen := listSetLength ls ls' k val hSet
  have hNe (j : Nat) (hj : j < 4) : j ≠ k := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hj hk) (h ▸ Nat.le_refl k)
  exact ⟨Eq.trans hLen hOk.1,
    Eq.trans (listGetOptSetNe ls ls' k 0 val hSet (hNe 0 (@natBltTrueIff 0 4 |>.mp rfl))) hOk.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 1 val hSet (hNe 1 (@natBltTrueIff 1 4 |>.mp rfl))) hOk.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 2 val hSet (hNe 2 (@natBltTrueIff 2 4 |>.mp rfl))) hOk.2.2.2.1,
    Eq.trans (listGetOptSetNe ls ls' k 3 val hSet (hNe 3 (@natBltTrueIff 3 4 |>.mp rfl))) hOk.2.2.2.2⟩

theorem addUniqueEdgeSearchOk (mod : WModule) (fuel ep u v : Nat)
    (edges : List (Nat × Nat))
    (hEdgesEnd : ep + edges.length * 16 ≤ memPageBytes)
    (hu : u < u64Mod) (hv : v < u64Mod)
    (hFuel : edges.length + 1 ≤ fuel)
    (ls0 : List WVal) (mem : WMem)
    (hOk : addUniqueEdgeParamsOk ls0 ep edges.length u v)
    (hEdges : memHasEdges mem ep edges) :
    cond (hasEdge edges (u, v))
      (∃ lsR,
        execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          (wasmForLoop 4 1 wasmAddUniqueEdgeStep) =
          .ret { stack := [.i32 edges.length], locals := lsR, mem := mem })
      (∃ lsOut,
        execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          (wasmForLoop 4 1 wasmAddUniqueEdgeStep) =
          .normal { stack := [], locals := lsOut, mem := mem } ∧
        addUniqueEdgeParamsOk lsOut ep edges.length u v) := by
  have hEc32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesEnd)
  have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
  have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
  obtain ⟨lsInit, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i32 0) (hOk.1 ▸ (@natBltTrueIff 4 8).mp rfl)
  have hOkInit := addUniqueEdgeParamsSetGe4 (Nat.le_refl 4) hSet4 hOk
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ addUniqueEdgeParamsOk ls ep edges.length u v ∧
    hasEdge edges (u, v) = hasEdge (listDrop i edges) (u, v)
  let Done : WStepResult → Prop := fun r =>
    cond (hasEdge edges (u, v))
      (∃ lsR, r = .ret { stack := [.i32 edges.length], locals := lsR, mem := mem })
      (∃ lsOut, r = .normal { stack := [], locals := lsOut, mem := mem } ∧
        addUniqueEdgeParamsOk lsOut ep edges.length u v)
  have hInv0 : Inv 0 lsInit mem := ⟨rfl, hOkInit, rfl⟩
  have hFuel0 : edges.length + 1 + 0 ≤ fuel := by rw [Nat.add_zero]; exact hFuel
  have hDoneNormal : ∀ lsF mF, Inv edges.length lsF mF →
      Done (.normal { stack := [], locals := lsF, mem := mF }) := by
    intro lsF mF hInvF
    obtain ⟨hmF, hOkF, hEqF⟩ := hInvF
    subst mF
    have hFalse : hasEdge edges (u, v) = false := by
      rw [hEqF, listDropLength]; rfl
    change cond (hasEdge edges (u, v)) _ _
    rw [hFalse]
    exact ⟨lsF, rfl, hOkF⟩
  have hStep : ∀ f i lsL mL,
      i < edges.length → 0 ≤ f → Inv i lsL mL →
      listGetOpt lsL 4 = some (.i32 i) →
      listGetOpt lsL 1 = some (.i32 edges.length) →
      (∃ ls' m',
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmAddUniqueEdgeStep =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' 4 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 edges.length) ∧
        (∃ lsNext, listSet ls' 4 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m')) ∨
      (∃ lsB mB,
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmAddUniqueEdgeStep =
          .branch 1 { stack := [], locals := lsB, mem := mB } ∧
        Done (.normal { stack := [], locals := lsB, mem := mB })) ∨
      (∃ stR,
        execInstrs mod f { stack := [], locals := lsL, mem := mL } wasmAddUniqueEdgeStep = .ret stR ∧
        Done (.ret stR)) := by
    intro f i lsL mL hi _ hInvL h4L h1L
    obtain ⟨hmL, hOkL, hEqL⟩ := hInvL
    subst mL
    obtain ⟨⟨eu, ev⟩, hEdge⟩ := listGetOptExists edges i hi
    obtain ⟨hLoadU, hLoadV⟩ := hEdges i eu ev hEdge
    have hDrop : listDrop i edges = (eu, ev) :: listDrop (i + 1) edges := listDropStep edges i (eu, ev) hEdge
    have hI32 : i < u32Mod := Nat.lt_trans hi hEc32
    have hMulEnd : i * 16 + 16 ≤ edges.length * 16 := by
      have h1 : (i + 1) * 16 ≤ edges.length * 16 := Nat.mul_le_mul_right 16 hi
      rw [addMulSplit, Nat.one_mul] at h1; exact h1
    have hMul32 : i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 16) hMulEnd) (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd))
    have hPtr32 : ep + i * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (edgeAddrBound hEdgesEnd hi))
    have heu : eu < u64Mod := loadU64LELt hLoadU
    have hev : ev < u64Mod := loadU64LELt hLoadV
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt lsL 5 (.i32 (ep + i * 16)) (hOkL.1 ▸ (@natBltTrueIff 5 8).mp rfl)
    have hOk5 := addUniqueEdgeParamsSetGe4 (natBleTrueIff 4 5 |>.mp rfl) hSet5 hOkL
    have h5_5 : listGetOpt ls5 5 = some (.i32 (ep + i * 16)) := listGetOptSetSelf _ _ _ _ hSet5
    obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 eu) (hOk5.1 ▸ (@natBltTrueIff 6 8).mp rfl)
    have hOk6 := addUniqueEdgeParamsSetGe4 (natBleTrueIff 4 6 |>.mp rfl) hSet6 hOk5
    obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 ev) (hOk6.1 ▸ (@natBltTrueIff 7 8).mp rfl)
    have hOk7 := addUniqueEdgeParamsSetGe4 (natBleTrueIff 4 7 |>.mp rfl) hSet7 hOk6
    have h6_7 : listGetOpt ls7 6 = some (.i64 eu) :=
      Eq.trans (listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)) (listGetOptSetSelf _ _ _ _ hSet6)
    have h7_7 : listGetOpt ls7 7 = some (.i64 ev) := listGetOptSetSelf _ _ _ _ hSet7
    have h4_7 : listGetOpt ls7 4 = some (.i32 i) := by
      rw [listGetOptSetNe _ _ 7 4 _ hSet7 (by decide)]
      rw [listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)]
      rw [listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)]
      exact h4L
    let matchPair : Bool := natEq eu u && natEq ev v
    have hPre1 : execInstrs mod f { stack := [], locals := lsL, mem := mem }
        [ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
          .i64Load 0, .localSet 6, .localGet 5, .i64Load 8, .localSet 7 ] =
        .normal { stack := [], locals := ls7, mem := mem } := by
      refine Eq.trans (execInstrSeq mod f _ [.localGet 0] _ _ (execLocalGet mod f 0 _ hOkL.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ h4L)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i32Const 16] _ _ (execI32Const mod f 16 _ h16_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i32Mul] _ _ (execI32Mul mod f i 16 [.i32 ep] lsL mem hI32 h16_32 hMul32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i32Add] _ _ (execI32Add mod f ep (i * 16) [] lsL mem hEp32 hMul32 hPtr32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localTee 5] _ _ (execLocalTee mod f 5 (.i32 (ep + i * 16)) [] lsL ls5 mem hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (ep + i * 16) eu [] ls5 mem hPtr32 hLoadU)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localSet 6] _ _ (execLocalSet mod f 6 (.i64 eu) [] ls5 ls6 mem hSet6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ (Eq.trans (listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)) h5_5))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (ep + i * 16) ev [] ls6 mem hPtr32 hLoadV)) ?_; dsimp only
      exact execLocalSet mod f 7 (.i64 ev) [] ls6 ls7 mem hSet7
    have hPre2 : execInstrs mod f { stack := [], locals := ls7, mem := mem }
        [ .localGet 6, .localGet 2, .i64Eq, .localGet 7, .localGet 3, .i64Eq, .i32And ] =
        .normal { stack := [.i32 (cond matchPair 1 0)], locals := ls7, mem := mem } := by
      refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ h6_7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localGet 2] _ _ (execLocalGet mod f 2 _ hOk7.2.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f eu u [] ls7 mem heu hu)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ h7_7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ hOk7.2.2.2.2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f ev v _ ls7 mem hev hv)) ?_; dsimp only
      exact execI32AndBool mod f (natEq eu u) (natEq ev v) [] ls7 mem
    have hPre : execInstrs mod f { stack := [], locals := lsL, mem := mem }
        [ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
          .i64Load 0, .localSet 6,
          .localGet 5, .i64Load 8, .localSet 7,
          .localGet 6, .localGet 2, .i64Eq,
          .localGet 7, .localGet 3, .i64Eq,
          .i32And ] =
        .normal { stack := [.i32 (cond matchPair 1 0)], locals := ls7, mem := mem } := by
      have hSpl : ([ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
          .i64Load 0, .localSet 6, .localGet 5, .i64Load 8, .localSet 7,
          .localGet 6, .localGet 2, .i64Eq, .localGet 7, .localGet 3, .i64Eq, .i32And ] : List WInstr) =
          [ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
            .i64Load 0, .localSet 6, .localGet 5, .i64Load 8, .localSet 7 ] ++
          [ .localGet 6, .localGet 2, .i64Eq, .localGet 7, .localGet 3, .i64Eq, .i32And ] := rfl
      rw [hSpl, execInstrsAppend, hPre1]; exact hPre2
    have hStepEq (b : Bool) (hb : matchPair = b) :
        execInstrs mod f { stack := [], locals := lsL, mem := mem } wasmAddUniqueEdgeStep =
          cond b (.ret { stack := [.i32 edges.length], locals := ls7, mem := mem })
                 (.normal { stack := [], locals := ls7, mem := mem }) := by
      have hSpl : wasmAddUniqueEdgeStep =
          [ .localGet 0, .localGet 4, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
            .i64Load 0, .localSet 6, .localGet 5, .i64Load 8, .localSet 7,
            .localGet 6, .localGet 2, .i64Eq, .localGet 7, .localGet 3, .i64Eq, .i32And ] ++
          [ .ifElse .empty [.localGet 1, .ret] [] ] := rfl
      rw [hSpl, execInstrsAppend, hPre, hb]; dsimp only
      cases b with
      | false =>
        dsimp only [cond]
        rw [execIfElseFalse mod f 0 [] ls7 mem .empty [.localGet 1, .ret] [] rfl, execInstrsNil mod f _]
        rfl
      | true =>
        dsimp only [cond]
        have hTb : execInstrs mod f { stack := [], locals := ls7, mem := mem } [.localGet 1, .ret] =
            .ret { stack := [.i32 edges.length], locals := ls7, mem := mem } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 1] _ _ (execLocalGet mod f 1 _ hOk7.2.2.1)) ?_; dsimp only
          exact execRet mod f _
        rw [execIfElseTrue mod f 1 [] ls7 mem .empty [.localGet 1, .ret] [] Nat.noConfusion, hTb]
        rfl
    cases hM : matchPair with
    | true =>
      have hPairEq : pairEqBool (eu, ev) (u, v) = true := hM
      have hHasT : hasEdge edges (u, v) = true := by
        rw [hEqL, hDrop]
        change (pairEqBool (eu, ev) (u, v) || hasEdge (listDrop (i + 1) edges) (u, v)) = true
        rw [hPairEq]; rfl
      refine Or.inr (Or.inr ⟨{ stack := [.i32 edges.length], locals := ls7, mem := mem }, hStepEq true hM, ?_⟩)
      change cond (hasEdge edges (u, v)) _ _
      rw [hHasT]
      exact ⟨ls7, rfl⟩
    | false =>
      have hPairF : pairEqBool (eu, ev) (u, v) = false := hM
      have hNextEq : hasEdge edges (u, v) = hasEdge (listDrop (i + 1) edges) (u, v) := by
        rw [hEqL, hDrop]
        change (pairEqBool (eu, ev) (u, v) || hasEdge (listDrop (i + 1) edges) (u, v)) = _
        rw [hPairF, Bool.false_or]
      obtain ⟨lsNext, hSet4N, _⟩ := listSetSomeOfLt ls7 4 (.i32 (i + 1)) (hOk7.1 ▸ (@natBltTrueIff 4 8).mp rfl)
      have hOkNext := addUniqueEdgeParamsSetGe4 (Nat.le_refl 4) hSet4N hOk7
      exact Or.inl ⟨ls7, mem, hStepEq false hM, h4_7, hOk7.2.2.1, lsNext, hSet4N, rfl, hOkNext, hNextEq⟩
  exact execWasmForLoopDone mod 4 1 edges.length fuel wasmAddUniqueEdgeStep Inv Done 0
    hEc32 hFuel0 ls0 lsInit mem hSet4 hOkInit.2.2.1 hInv0 hDoneNormal hStep

theorem execAddUniqueEdgeBodyOk (mod : WModule) (fuel ep u v : Nat)
    (edges : List (Nat × Nat))
    (hLe200 : edges.length ≤ 200)
    (hLen : edges.length < 200 ∨ hasEdge edges (u, v) = true)
    (hEdgesEnd : ep + 200 * 16 ≤ memPageBytes)
    (hu : u < u64Mod) (hv : v < u64Mod)
    (hFuel : edges.length + 1 ≤ fuel)
    (mem : WMem) (hPages : 1 ≤ mem.pages) (hEdges : memHasEdges mem ep edges) :
    ∃ lsOut memOut,
      (execInstrs mod fuel
          { stack := [],
            locals := [.i32 ep, .i32 edges.length, .i64 u, .i64 v] ++ fnAddUniqueEdge.locals.map wValDefault,
            mem := mem }
          wasmAddUniqueEdgeBody =
          .normal { stack := [.i32 (addUniqueEdge edges u v).length], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [],
            locals := [.i32 ep, .i32 edges.length, .i64 u, .i64 v] ++ fnAddUniqueEdge.locals.map wValDefault,
            mem := mem }
          wasmAddUniqueEdgeBody =
          .ret { stack := [.i32 (addUniqueEdge edges u v).length], locals := lsOut, mem := memOut }) ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 ep ∧
      memPreservesRange mem memOut (ep + 3200) memPageBytes ∧
      memHasEdges memOut ep (addUniqueEdge edges u v) := by
  let ls0 : List WVal :=
    [.i32 ep, .i32 edges.length, .i64 u, .i64 v] ++ fnAddUniqueEdge.locals.map wValDefault
  have hOk0 : addUniqueEdgeParamsOk ls0 ep edges.length u v := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hEdgesCurEnd : ep + edges.length * 16 ≤ memPageBytes :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 16 hLe200) ep) hEdgesEnd
  have hSearch := addUniqueEdgeSearchOk mod fuel ep u v edges hEdgesCurEnd hu hv hFuel ls0 mem hOk0 hEdges
  cases hHas : hasEdge edges (u, v) with
  | true =>
    rw [hHas] at hSearch
    obtain ⟨lsR, hRet⟩ := hSearch
    have hNewEq : addUniqueEdge edges u v = edges := by unfold addUniqueEdge; rw [hHas]; rfl
    rw [hNewEq]
    refine ⟨lsR, mem, Or.inr ?_, rfl, memPreservesRangeRefl mem 0 ep, memPreservesRangeRefl mem (ep + 3200) memPageBytes, hEdges⟩
    unfold wasmAddUniqueEdgeBody
    exact execInstrsAppendRet mod fuel _ _ _ _ hRet
  | false =>
    rw [hHas] at hSearch
    obtain ⟨lsOut, hLoop, hOkOut⟩ := hSearch
    have hLt200 : edges.length < 200 := by
      cases hLen with
      | inl h => exact h
      | inr hT => rw [hT] at hHas; cases hHas
    have hNewEq : addUniqueEdge edges u v = edges ++ [(u, v)] := by unfold addUniqueEdge; rw [hHas]; rfl
    have hNewLen : (addUniqueEdge edges u v).length = edges.length + 1 := by
      rw [hNewEq, lengthAppend]; rfl
    have hEp32 : ep < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ep _) hEdgesEnd)
    have hEc32 : edges.length < u32Mod := ltU32OfLe4096 (edgesLenLe4096OfEnd hEdgesCurEnd)
    have hEc1_32 : edges.length + 1 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.succ_le_of_lt hLt200) (natBleTrueIff 200 65536 |>.mp rfl))
    have h200_32 : 200 < u32Mod := ltU32OfLePage (natBleTrueIff 200 65536 |>.mp rfl)
    have h16_32 : 16 < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
    have h1_32 : 1 < u32Mod := ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)
    have hNextEnd : ep + (edges.length + 1) * 16 ≤ memPageBytes := by
      have hMul : (edges.length + 1) * 16 ≤ 200 * 16 := Nat.mul_le_mul_right 16 hLt200
      exact Nat.le_trans (Nat.add_le_add_left hMul ep) hEdgesEnd
    have hMul16End : ep + edges.length * 16 + 16 ≤ memPageBytes := by
      have h1 : ep + (edges.length + 1) * 16 = ep + edges.length * 16 + 16 := by
        rw [addMulSplit, Nat.one_mul, Nat.add_assoc]
      rw [← h1]; exact hNextEnd
    have hMul32 : edges.length * 16 < u32Mod := by
      have hMulS : edges.length * 16 + 16 ≤ 200 * 16 := by
        have h1 : (edges.length + 1) * 16 ≤ 200 * 16 := Nat.mul_le_mul_right 16 hLt200
        rw [addMulSplit, Nat.one_mul] at h1; exact h1
      exact ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) (Nat.le_trans hMulS (Nat.le_trans (Nat.le_add_left _ ep) hEdgesEnd)))
    have hSlotAddr := ep + edges.length * 16
    have hSlot32 : ep + edges.length * 16 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) hMul16End)
    have hB0 : (ep + edges.length * 16) + 8 ≤ memPageBytes :=
      Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _) hMul16End
    have hB8 : (ep + edges.length * 16 + 8) + 8 ≤ memPageBytes := by
      rw [Nat.add_assoc (ep + edges.length * 16) 8 8]; exact hMul16End
    obtain ⟨m1, hSt1, hPg1, hL1, hPre1, hPost1⟩ := storeU64LEMemory hPages hB0 (val := u)
    have hP1 : 1 ≤ m1.pages := by rw [hPg1]; exact hPages
    obtain ⟨m2, hSt2, hPg2, hL2, hPre2, hPost2⟩ := storeU64LEMemory hP1 hB8 (val := v)
    rw [i64MaskId hu] at hL1
    rw [i64MaskId hv] at hL2
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt lsOut 5 (.i32 (ep + edges.length * 16)) (hOkOut.1 ▸ (@natBltTrueIff 5 8).mp rfl)
    have hOk5 := addUniqueEdgeParamsSetGe4 (natBleTrueIff 4 5 |>.mp rfl) hSet5 hOkOut
    have hTail : execInstrs mod fuel { stack := [], locals := lsOut, mem := mem }
        [ .localGet 1, .i32Const 200, .i32GeU, .ifElse .empty [.localGet 1, .ret] [],
          .localGet 0, .localGet 1, .i32Const 16, .i32Mul, .i32Add, .localTee 5,
          .localGet 2, .i64Store 0,
          .localGet 5, .localGet 3, .i64Store 8,
          .localGet 1, .i32Const 1, .i32Add ] =
        .normal { stack := [.i32 (edges.length + 1)], locals := ls5, mem := m2 } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOkOut.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 200] _ _ (execI32Const mod fuel 200 _ h200_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32GeU] _ _ (execI32GeU mod fuel edges.length 200 [] lsOut mem hEc32 h200_32)) ?_; dsimp only
      have hGeF : Nat.ble 200 edges.length = false := by
        cases hB : Nat.ble 200 edges.length with
        | false => rfl
        | true => exact absurd (natBleTrueIff _ _ |>.mp hB) (Nat.not_le_of_gt hLt200)
      rw [hGeF]
      refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.localGet 1, .ret] []] _ _
        (by
          dsimp only [cond]
          rw [execIfElseFalse mod fuel 0 [] lsOut mem .empty [.localGet 1, .ret] [] rfl, execInstrsNil mod fuel _]
          rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hOkOut.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOkOut.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ h16_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel edges.length 16 [.i32 ep] lsOut mem hEc32 h16_32 hMul32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ep (edges.length * 16) [] lsOut mem hEp32 hMul32 hSlot32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 (.i32 (ep + edges.length * 16)) [] lsOut ls5 mem hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ hOk5.2.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 0] _ _ (execI64Store mod fuel 0 (ep + edges.length * 16) u [] ls5 mem m1 hSlot32 hu hSt1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ (listGetOptSetSelf _ _ _ _ hSet5))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ hOk5.2.2.2.2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 8] _ _ (execI64Store mod fuel 8 (ep + edges.length * 16) v [] ls5 m1 m2 hSlot32 hv hSt2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hOk5.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 1] _ _ (execI32Const mod fuel 1 _ h1_32)) ?_; dsimp only
      exact execI32Add mod fuel edges.length 1 [] ls5 m2 hEc32 h1_32 hEc1_32
    have hPreBoth : memPreservesRange mem m2 0 (ep + edges.length * 16) :=
      memPreservesRangeTrans hPre1 (memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right _ 8) hPre2)
    have hPres0Ep : memPreservesRange mem m2 0 ep :=
      memPreservesRangeOfSub (Nat.le_refl 0) (Nat.le_add_right ep _) hPreBoth
    have hPresPost : memPreservesRange mem m2 (ep + 3200) memPageBytes := by
      have h3200 : ep + edges.length * 16 + 16 ≤ ep + 3200 := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (by
          have h1 : (edges.length + 1) * 16 ≤ 200 * 16 := Nat.mul_le_mul_right 16 hLt200
          rw [addMulSplit, Nat.one_mul] at h1; exact h1) ep
      have h8Le16 : ep + edges.length * 16 + 8 ≤ ep + edges.length * 16 + 16 :=
        Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _
      exact memPreservesRangeTrans
        (memPreservesRangeOfSub (Nat.le_trans h8Le16 h3200) (Nat.le_refl memPageBytes) hPost1)
        (memPreservesRangeOfSub (by rw [Nat.add_assoc (ep + edges.length * 16) 8 8] at hPost2; exact h3200) (Nat.le_refl memPageBytes) hPost2)
    have hEdgesPrev : memHasEdges m2 ep edges :=
      memHasEdgesOfPreserves hEdges (memPreservesRangeOfSub (Nat.zero_le ep) (Nat.le_refl _) hPreBoth)
    have hU2 : loadU64LE m2 (ep + edges.length * 16) = some u := by
      rw [loadU64LEStoreU64LEDisjoint hSt2 (Or.inr (Nat.le_refl _))]
      exact hL1
    have hEdgesOut : memHasEdges m2 ep (addUniqueEdge edges u v) := by
      rw [hNewEq]
      intro idx a b hGet
      cases listGetOptAppendSingleCases edges (u, v) idx (a, b) hGet with
      | inl hOld => exact hEdgesPrev idx a b hOld.2
      | inr hAt =>
        have hIdx : idx = edges.length := hAt.1
        have hAu : a = u := congrArg Prod.fst hAt.2
        have hBv : b = v := congrArg Prod.snd hAt.2
        subst hIdx; subst hAu; subst hBv
        exact ⟨hU2, hL2⟩
    refine ⟨ls5, m2, Or.inl ?_, Eq.trans hPg2 hPg1, hPres0Ep, hPresPost, hEdgesOut⟩
    unfold wasmAddUniqueEdgeBody
    rw [execInstrsAppend, hLoop]; dsimp only
    rw [hNewLen]
    exact hTail


end Dao.Alignment.Runtime.VerdictWasmCuts
