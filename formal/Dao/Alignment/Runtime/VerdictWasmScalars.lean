import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Runtime.VerdictKernel
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec

set_option autoImplicit false
set_option genInjectivity false

/-!
# Compiled scalar functions of the verdict kernel

**Main theorem.** `storeU64LEMemory`: Storing a 64-bit little-endian value within the single memory page succeeds and yields the expected memory layout.

First of three modules on compiling `Dao.Alignment.Runtime.VerdictKernel` to WASM. It works in the
execution model of `WasmSemantics`. This module contains:

1. Step lemmas for the instructions used, such as constants, local variables and conditionals.
2. The WASM bodies of the 17 scalar functions, from `dominant_target_idx` to `bitmap_airgap_ok`.
   For inputs in the stated ranges, the `exec...Body` theorems show that running a body returns
   the value given by the specification in `VerdictKernel`.
3. A counting loop (`wasmForLoop`, `execWasmForLoop`), the predicates that describe data in linear
   memory, and address bounds used by the next module.

The memory functions `check_wire_cert`, `eval_cut_bitmask` and `add_unique_edge` are compiled in
`VerdictWasmCuts`. The full pipeline, the emitted module and its refinement theorems are in
`VerdictWasmModule`.
-/

namespace Dao.Alignment.Runtime.VerdictWasmScalars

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

/-! ## 1. Execution & Proof Combinators -/

/-- Boolean negation helper matching `VerdictKernel` (`!b`). -/
theorem negBoolCond (b : Bool) : (!b) = cond b false true := by
  cases b <;> rfl

theorem boolCondAnd (b1 b2 : Bool) :
    bitAnd32 (cond b1 1 0) (cond b2 1 0) = cond (b1 && b2) 1 0 := by
  cases b1 <;> cases b2 <;> rfl

theorem boolCondOr (b1 b2 : Bool) :
    bitOr32 (cond b1 1 0) (cond b2 1 0) = cond (b1 || b2) 1 0 := by
  cases b1 <;> cases b2 <;> rfl

theorem boolCondEqz (b : Bool) :
    wEqz (cond b 1 0) = cond (!b) 1 0 := by
  cases b <;> rfl

theorem i32MaskCondBool (b : Bool) :
    i32Mask (cond b 1 0) = cond b 1 0 := by
  cases b <;> rfl

theorem i32MaskCondBoolLt (b : Bool) :
    cond b 1 0 < u32Mod := by
  cases b with
  | false => exact u32ModPos
  | true => exact Nat.succ_lt_succ (Nat.zero_lt_succ 4294967294)

theorem condBoolNeZero {b : Bool} (h : b = true) : i32Mask (cond b 1 0) ≠ 0 := by
  rw [h]
  exact Nat.noConfusion

theorem condBoolEqZero {b : Bool} (h : b = false) : i32Mask (cond b 1 0) = 0 := by
  rw [h]
  rfl

theorem natNeqBoolToCond (a b : Nat) :
    wNe a b = cond (!(natEq a b)) 1 0 := by
  unfold wNe
  cases natEq a b <;> rfl

theorem natEqBoolToCond (a b : Nat) :
    wEq a b = cond (natEq a b) 1 0 := rfl

theorem natEqzBoolToCond (a : Nat) :
    wEqz a = cond (natEq a 0) 1 0 := rfl

theorem natLtUBoolToCond (a b : Nat) :
    wLtU a b = cond (Nat.blt a b) 1 0 := rfl

theorem natGtUBoolToCond (a b : Nat) :
    wGtU a b = cond (Nat.blt b a) 1 0 := rfl

theorem natLeUBoolToCond (a b : Nat) :
    wLeU a b = cond (Nat.ble a b) 1 0 := rfl

theorem natGeUBoolToCond (a b : Nat) :
    wGeU a b = cond (Nat.ble b a) 1 0 := rfl

theorem bitAtFalseOfGe64 {x i : Nat} (hx : x < u64Mod) (hi : 64 ≤ i) :
    bitAt x i = false := by
  have hPow : u64Mod ≤ pow2 i := pow2Mono hi
  have hLt : x < pow2 i := Nat.lt_of_lt_of_le hx hPow
  have hDiv0 : x / pow2 i = 0 := divEqZeroOfLt (pow2Pos i) hLt
  have hBit := bitAtDivPow2 i x 0
  rw [Nat.zero_add, hDiv0] at hBit
  exact hBit.symm

theorem bitAt0False : bitAt 0 0 = false := rfl

theorem bitAtZeroAll (i : Nat) : bitAt 0 i = false := by
  induction i with
  | zero => rfl
  | succ k ih =>
    unfold bitAt
    rw [show (0 : Nat) / 2 = 0 from rfl]
    exact ih

theorem ltU64 (k : Nat) (hk : Nat.blt k 1024 = true) : k < u64Mod :=
  Nat.lt_trans (natBltTrueIff.mp hk) (natBltTrueIff.mp rfl)

theorem lt64 (k : Nat) (hk : Nat.blt k 64 = true) : k < 64 :=
  natBltTrueIff.mp hk

theorem pack4LtU64 (b0 b1 b2 b3 : Bool) : pack4 b0 b1 b2 b3 < u64Mod := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> exact ltU64 _ rfl

theorem pow2LtU64 {k : Nat} (hk : k < 64) : pow2 k < u64Mod :=
  pow2LtOfLt hk

theorem pow2Of0 : pow2 0 = 1 := rfl
theorem pow2Of1 : pow2 1 = 2 := rfl
theorem pow2Of2 : pow2 2 = 4 := rfl
theorem pow2Of3 : pow2 3 = 8 := rfl
theorem pow2Of4 : pow2 4 = 16 := rfl
theorem pow2Of5 : pow2 5 = 32 := rfl
theorem pow2Of6 : pow2 6 = 64 := rfl
theorem pow2Of7 : pow2 7 = 128 := rfl

theorem ltPow2OfLt1M {n : Nat} (h : Nat.blt n 1000000 = true) : n < pow2 112 := by
  have hLt : n < 1000000 := natBltTrueIff.mp h
  have hPow20 : 1000000 ≤ pow2 20 := by
    change 1000000 ≤ 1048576
    exact natBleTrueIff 1000000 1048576 |>.mp rfl
  have hPow112 : pow2 20 ≤ pow2 112 := pow2Mono (natBleTrueIff 20 112 |>.mp rfl)
  exact Nat.lt_of_lt_of_le hLt (Nat.le_trans hPow20 hPow112)

/-! ### Primitive Instruction Step Lemmas (`execInstrs`) -/

theorem execInstrSeq (mod : WModule) (fuel : Nat) (st : WState)
    (xs ys : List WInstr) (st' : WState)
    (hx : execInstrs mod fuel st xs = .normal st') :
    execInstrs mod fuel st (xs ++ ys) = execInstrs mod fuel st' ys := by
  rw [execInstrsAppend, hx]

theorem execI32Const (mod : WModule) (fuel v : Nat) (st : WState) (hv : v < u32Mod) :
    execInstrs mod fuel st [.i32Const v] =
      .normal { stack := .i32 v :: st.stack, locals := st.locals, mem := st.mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask v) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [i32MaskId hv]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask v) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [i32MaskId hv]

theorem execI64Const (mod : WModule) (fuel v : Nat) (st : WState) (hv : v < u64Mod) :
    execInstrs mod fuel st [.i64Const v] =
      .normal { stack := .i64 v :: st.stack, locals := st.locals, mem := st.mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask v) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [i64MaskId hv]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask v) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [i64MaskId hv]

theorem execI64And (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64And] =
      .normal { stack := .i64 (bitAnd64 a b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i64Mask (bitAnd64 (i64Mask a) (i64Mask b)) = bitAnd64 a b := by
    rw [i64MaskId ha, i64MaskId hb, i64MaskId (bitAnd64Lt a b)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (bitAnd64 (i64Mask a) (i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (bitAnd64 (i64Mask a) (i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Or (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Or] =
      .normal { stack := .i64 (bitOr64 a b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i64Mask (bitOr64 (i64Mask a) (i64Mask b)) = bitOr64 a b := by
    rw [i64MaskId ha, i64MaskId hb, i64MaskId (bitOr64Lt ha hb)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (bitOr64 (i64Mask a) (i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (bitOr64 (i64Mask a) (i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Add (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) (hSum : a + b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Add] =
      .normal { stack := .i64 (a + b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i64Mask (i64Mask a + i64Mask b) = a + b := by
    rw [i64MaskId ha, i64MaskId hb, i64MaskId hSum]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Shl (mod : WModule) (fuel a s : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hs : s < u64Mod) :
    execInstrs mod fuel { stack := .i64 s :: .i64 a :: rest, locals := locals, mem := mem } [.i64Shl] =
      .normal { stack := .i64 (wShl64 a s) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i64Mask (wShl64 (i64Mask a) (i64Mask s)) = wShl64 a s := by
    rw [i64MaskId ha, i64MaskId hs, i64MaskId (wShl64Lt a s)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShl64 (i64Mask a) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShl64 (i64Mask a) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Eqz (mod : WModule) (fuel a : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) :
    execInstrs mod fuel { stack := .i64 a :: rest, locals := locals, mem := mem } [.i64Eqz] =
      .normal { stack := .i32 (cond (natEq a 0) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wEqz (i64Mask a) = cond (natEq a 0) 1 0 := by
    rw [i64MaskId ha]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wEqz (i64Mask a)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wEqz (i64Mask a)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Eq (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Eq] =
      .normal { stack := .i32 (cond (natEq a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wEq (i64Mask a) (i64Mask b) = cond (natEq a b) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wEq (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wEq (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Ne (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Ne] =
      .normal { stack := .i32 (cond (!(natEq a b)) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wNe (i64Mask a) (i64Mask b) = cond (!(natEq a b)) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb, natNeqBoolToCond]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64LtU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64LtU] =
      .normal { stack := .i32 (cond (Nat.blt a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wLtU (i64Mask a) (i64Mask b) = cond (Nat.blt a b) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wLtU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wLtU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64GtU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64GtU] =
      .normal { stack := .i32 (cond (Nat.blt b a) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wGtU (i64Mask a) (i64Mask b) = cond (Nat.blt b a) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wGtU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wGtU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64LeU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64LeU] =
      .normal { stack := .i32 (cond (Nat.ble a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wLeU (i64Mask a) (i64Mask b) = cond (Nat.ble a b) 1 0 := by
    rw [i64MaskId ha, i64MaskId hb]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wLeU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wLeU (i64Mask a) (i64Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32AndBool (mod : WModule) (fuel : Nat) (b1 b2 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem } [.i32And] =
      .normal { stack := .i32 (cond (b1 && b2) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (bitAnd32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0))) = cond (b1 && b2) 1 0 := by
    rw [i32MaskCondBool b1, i32MaskCondBool b2, boolCondAnd b1 b2, i32MaskCondBool (b1 && b2)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitAnd32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0)))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitAnd32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0)))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32OrBool (mod : WModule) (fuel : Nat) (b1 b2 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem } [.i32Or] =
      .normal { stack := .i32 (cond (b1 || b2) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (bitOr32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0))) = cond (b1 || b2) 1 0 := by
    rw [i32MaskCondBool b1, i32MaskCondBool b2, boolCondOr b1 b2, i32MaskCondBool (b1 || b2)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitOr32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0)))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitOr32 (i32Mask (cond b1 1 0)) (i32Mask (cond b2 1 0)))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32EqzBool (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem } [.i32Eqz] =
      .normal { stack := .i32 (cond (!b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wEqz (i32Mask (cond b 1 0)) = cond (!b) 1 0 := by
    rw [i32MaskCondBool b, boolCondEqz b]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wEqz (i32Mask (cond b 1 0))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wEqz (i32Mask (cond b 1 0))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execIfElseNormalValI64 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (vT vE : Nat)
    (ht : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb =
      .normal { stack := .i64 vT :: rest, locals := locals, mem := mem })
    (he : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb =
      .normal { stack := .i64 vE :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 (cond b vT vE) :: rest, locals := locals, mem := mem } := by
  cases b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vT :: rest, locals := locals, mem := mem }
    rw [execIfElseTrue mod fuel 1 rest locals mem (.val .i64) tb eb (condBoolNeZero rfl), ht]
    rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vE :: rest, locals := locals, mem := mem }
    rw [execIfElseFalse mod fuel 0 rest locals mem (.val .i64) tb eb (condBoolEqZero rfl), he]
    rfl

theorem execIfElseBoolNormalValI64 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (vT vE : Nat)
    (ht : b = true → execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb =
      .normal { stack := .i64 vT :: rest, locals := locals, mem := mem })
    (he : b = false → execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb =
      .normal { stack := .i64 vE :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 (cond b vT vE) :: rest, locals := locals, mem := mem } := by
  cases hB : b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vT :: rest, locals := locals, mem := mem }
    rw [execIfElseTrue mod fuel 1 rest locals mem (.val .i64) tb eb (condBoolNeZero rfl), ht hB]
    rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vE :: rest, locals := locals, mem := mem }
    rw [execIfElseFalse mod fuel 0 rest locals mem (.val .i64) tb eb (condBoolEqZero rfl), he hB]
    rfl

theorem execIfElseBoolDiffLocalsValI64 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals localsT localsE : List WVal) (mem : WMem) (tb eb : List WInstr) (vT vE : Nat)
    (ht : b = true → execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb =
      .normal { stack := .i64 vT :: rest, locals := localsT, mem := mem })
    (he : b = false → execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb =
      .normal { stack := .i64 vE :: rest, locals := localsE, mem := mem }) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 (cond b vT vE) :: rest, locals := cond b localsT localsE, mem := mem } := by
  cases hB : b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vT :: rest, locals := localsT, mem := mem }
    rw [execIfElseTrue mod fuel 1 rest locals mem (.val .i64) tb eb (condBoolNeZero rfl), ht hB]
    rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) tb eb] =
      .normal { stack := .i64 vE :: rest, locals := localsE, mem := mem }
    rw [execIfElseFalse mod fuel 0 rest locals mem (.val .i64) tb eb (condBoolEqZero rfl), he hB]
    rfl

theorem execBoolToI64 (mod : WModule) (fuel : Nat) (b : Bool) (vT vE : Nat)
    (rest locals : List WVal) (mem : WMem) (hT : vT < u64Mod) (hE : vE < u64Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i64) [.i64Const vT] [.i64Const vE]] =
      .normal { stack := .i64 (cond b vT vE) :: rest, locals := locals, mem := mem } :=
  execIfElseNormalValI64 mod fuel b rest locals mem [.i64Const vT] [.i64Const vE] vT vE
    (execI64Const mod fuel vT { stack := rest, locals := locals, mem := mem } hT)
    (execI64Const mod fuel vE { stack := rest, locals := locals, mem := mem } hE)

/-- `wasmTestBit64 idx bitIdx` tests bit `bitIdx` (`< 64`) of `i64` local `idx`, pushing `.i32 (cond (bitAt v bitIdx) 1 0)`. -/
def wasmTestBit64 (localIdx bitIdx : Nat) : List WInstr :=
  [.localGet localIdx, .i64Const (pow2 bitIdx), .i64And, .i64Const 0, .i64Ne]

theorem execTestBit64 (mod : WModule) (fuel localIdx bitIdx : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val))
    (hVal : val < u64Mod) (hBit : bitIdx < 64) :
    execInstrs mod fuel st (wasmTestBit64 localIdx bitIdx) =
      .normal { stack := .i32 (cond (bitAt val bitIdx) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st
      ([.localGet localIdx] ++ ([.i64Const (pow2 bitIdx)] ++ ([.i64And] ++ ([.i64Const 0] ++ [.i64Ne])))) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel (pow2 bitIdx) _ (pow2LtU64 hBit)]; dsimp only
  rw [execInstrsAppend, execI64And mod fuel val (pow2 bitIdx) _ _ _ hVal (pow2LtU64 hBit)]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 0 _ u64ModPos]; dsimp only
  rw [execInstrsSingleton]
  have hNe : wNe (i64Mask (bitAnd64 val (pow2 bitIdx))) (i64Mask 0) = cond (bitAt val bitIdx) 1 0 := by
    rw [i64MaskId (bitAnd64Lt val (pow2 bitIdx)), i64MaskId u64ModPos, wNeBitAnd64Pow2 hBit]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask (bitAnd64 val (pow2 bitIdx))) (i64Mask 0)) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [hNe]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask (bitAnd64 val (pow2 bitIdx))) (i64Mask 0)) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [hNe]

/-- `wasmTestAnyBitMask64 localIdx mask` tests `(val & mask) != 0`, pushing `.i32 (cond (!(natEq (bitAnd64 val mask) 0)) 1 0)`. -/
def wasmTestMask64 (localIdx mask : Nat) : List WInstr :=
  [.localGet localIdx, .i64Const mask, .i64And, .i64Const 0, .i64Ne]

theorem execTestMask64 (mod : WModule) (fuel localIdx mask : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val))
    (hVal : val < u64Mod) (hMask : mask < u64Mod) :
    execInstrs mod fuel st (wasmTestMask64 localIdx mask) =
      .normal { stack := .i32 (cond (!(natEq (bitAnd64 val mask) 0)) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st
      ([.localGet localIdx] ++ ([.i64Const mask] ++ ([.i64And] ++ ([.i64Const 0] ++ [.i64Ne])))) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel mask _ hMask]; dsimp only
  rw [execInstrsAppend, execI64And mod fuel val mask _ _ _ hVal hMask]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 0 _ u64ModPos]; dsimp only
  exact execI64Ne mod fuel (bitAnd64 val mask) 0 _ _ _ (bitAnd64Lt val mask) u64ModPos

theorem bltZeroNotEqZero (x : Nat) : !(natEq x 0) = Nat.blt 0 x := by
  cases x with
  | zero => rfl
  | succ k =>
    have hNe : natEq (k + 1) 0 = false := natEqFalseIff.mpr Nat.noConfusion
    rw [hNe, natBltTrueIff.mpr (Nat.zero_lt_succ k)]
    rfl

theorem execI32OrAndBool (mod : WModule) (fuel : Nat) (b1 b2 b3 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b3 1 0) :: .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem }
        [.i32Or, .i32And] =
      .normal { stack := .i32 (cond (b1 && (b2 || b3)) 1 0) :: rest, locals := locals, mem := mem } := by
  change execInstrs mod fuel _ ([.i32Or] ++ [.i32And]) = _
  rw [execInstrsAppend, execI32OrBool mod fuel b2 b3]; dsimp only
  exact execI32AndBool mod fuel b1 (b2 || b3) rest locals mem

theorem execI32EqzAndBool (mod : WModule) (fuel : Nat) (b1 b2 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem }
        [.i32Eqz, .i32And] =
      .normal { stack := .i32 (cond (b1 && !b2) 1 0) :: rest, locals := locals, mem := mem } := by
  change execInstrs mod fuel _ ([.i32Eqz] ++ [.i32And]) = _
  rw [execInstrsAppend, execI32EqzBool mod fuel b2]; dsimp only
  exact execI32AndBool mod fuel b1 (!b2) rest locals mem

theorem execI32OrOrBool (mod : WModule) (fuel : Nat) (b1 b2 b3 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b3 1 0) :: .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem }
        [.i32Or, .i32Or] =
      .normal { stack := .i32 (cond (b1 || (b2 || b3)) 1 0) :: rest, locals := locals, mem := mem } := by
  change execInstrs mod fuel _ ([.i32Or] ++ [.i32Or]) = _
  rw [execInstrsAppend, execI32OrBool mod fuel b2 b3]; dsimp only
  exact execI32OrBool mod fuel b1 (b2 || b3) rest locals mem

theorem execI32OrEqzAndBool (mod : WModule) (fuel : Nat) (b1 b2 b3 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b3 1 0) :: .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: rest, locals := locals, mem := mem }
        [.i32Or, .i32Eqz, .i32And] =
      .normal { stack := .i32 (cond (b1 && !(b2 || b3)) 1 0) :: rest, locals := locals, mem := mem } := by
  change execInstrs mod fuel _ ([.i32Or] ++ ([.i32Eqz] ++ [.i32And])) = _
  rw [execInstrsAppend, execI32OrBool mod fuel b2 b3]; dsimp only
  rw [execInstrsAppend, execI32EqzBool mod fuel (b2 || b3)]; dsimp only
  exact execI32AndBool mod fuel b1 (!(b2 || b3)) rest locals mem

theorem execI32OrEqzAndOrBool (mod : WModule) (fuel : Nat) (b0 b1 b2 b3 : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel
        { stack := .i32 (cond b3 1 0) :: .i32 (cond b2 1 0) :: .i32 (cond b1 1 0) :: .i32 (cond b0 1 0) :: rest,
          locals := locals, mem := mem }
        [.i32Or, .i32Eqz, .i32And, .i32Or] =
      .normal { stack := .i32 (cond (b0 || (b1 && !(b2 || b3))) 1 0) :: rest, locals := locals, mem := mem } := by
  change execInstrs mod fuel _ ([.i32Or] ++ ([.i32Eqz] ++ ([.i32And] ++ [.i32Or]))) = _
  rw [execInstrsAppend, execI32OrBool mod fuel b2 b3]; dsimp only
  rw [execInstrsAppend, execI32EqzBool mod fuel (b2 || b3)]; dsimp only
  rw [execInstrsAppend, execI32AndBool mod fuel b1 (!(b2 || b3))]; dsimp only
  exact execI32OrBool mod fuel b0 (b1 && !(b2 || b3)) rest locals mem

theorem execTestBit64TwoOr (mod : WModule) (fuel localIdx b1 b2 : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val))
    (hVal : val < u64Mod) (hb1 : b1 < 64) (hb2 : b2 < 64) :
    execInstrs mod fuel st (wasmTestBit64 localIdx b1 ++ wasmTestBit64 localIdx b2 ++ [.i32Or]) =
      .normal { stack := .i32 (cond (bitAt val b1 || bitAt val b2) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  rw [execInstrsAppend, execInstrsAppend]
  rw [execTestBit64 mod fuel localIdx b1 st val hLoc hVal hb1]; dsimp only
  rw [execTestBit64 mod fuel localIdx b2
      { stack := .i32 (cond (bitAt val b1) 1 0) :: st.stack, locals := st.locals, mem := st.mem } val hLoc hVal hb2]; dsimp only
  exact execI32OrBool mod fuel (bitAt val b1) (bitAt val b2) st.stack st.locals st.mem

theorem execLocalGtZero (mod : WModule) (fuel localIdx : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val)) (hVal : val < u64Mod) :
    execInstrs mod fuel st [.localGet localIdx, .i64Const 0, .i64GtU] =
      .normal { stack := .i32 (cond (Nat.blt 0 val) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st ([.localGet localIdx] ++ ([.i64Const 0] ++ [.i64GtU])) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 0 _ u64ModPos]; dsimp only
  exact execI64GtU mod fuel val 0 st.stack st.locals st.mem hVal u64ModPos

theorem execLocalEqZero (mod : WModule) (fuel localIdx : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val)) (hVal : val < u64Mod) :
    execInstrs mod fuel st [.localGet localIdx, .i64Eqz] =
      .normal { stack := .i32 (cond (natEq val 0) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st ([.localGet localIdx] ++ [.i64Eqz]) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  exact execI64Eqz mod fuel val st.stack st.locals st.mem hVal

theorem execLocalEqConst (mod : WModule) (fuel localIdx c : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val)) (hVal : val < u64Mod) (hc : c < u64Mod) :
    execInstrs mod fuel st [.localGet localIdx, .i64Const c, .i64Eq] =
      .normal { stack := .i32 (cond (natEq val c) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st ([.localGet localIdx] ++ ([.i64Const c] ++ [.i64Eq])) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel c _ hc]; dsimp only
  exact execI64Eq mod fuel val c st.stack st.locals st.mem hVal hc

theorem execLocalLeConst (mod : WModule) (fuel localIdx c : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val)) (hVal : val < u64Mod) (hc : c < u64Mod) :
    execInstrs mod fuel st [.localGet localIdx, .i64Const c, .i64LeU] =
      .normal { stack := .i32 (cond (Nat.ble val c) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st ([.localGet localIdx] ++ ([.i64Const c] ++ [.i64LeU])) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel c _ hc]; dsimp only
  exact execI64LeU mod fuel val c st.stack st.locals st.mem hVal hc

theorem execLocalLtConst (mod : WModule) (fuel localIdx c : Nat) (st : WState) (val : Nat)
    (hLoc : listGetOpt st.locals localIdx = some (.i64 val)) (hVal : val < u64Mod) (hc : c < u64Mod) :
    execInstrs mod fuel st [.localGet localIdx, .i64Const c, .i64LtU] =
      .normal { stack := .i32 (cond (Nat.blt val c) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  change execInstrs mod fuel st ([.localGet localIdx] ++ ([.i64Const c] ++ [.i64LtU])) = _
  rw [execInstrsAppend, execLocalGet mod fuel localIdx st hLoc]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel c _ hc]; dsimp only
  exact execI64LtU mod fuel val c st.stack st.locals st.mem hVal hc

/-! ## 2. Compilation & Exact Universal Refinement of All 17 Scalar Kernel Functions -/

/-- Shared `WFuncType` table (`0..9`) for `verifiedVerdictWasmModule`. -/
def tyI64_1 : WFuncType := { params := [.i64], results := [.i64] }
def tyI64_2 : WFuncType := { params := [.i64, .i64], results := [.i64] }
def tyI64_3 : WFuncType := { params := [.i64, .i64, .i64], results := [.i64] }
def tyI64_4 : WFuncType := { params := [.i64, .i64, .i64, .i64], results := [.i64] }
def tyI64_5 : WFuncType := { params := [.i64, .i64, .i64, .i64, .i64], results := [.i64] }
def tyI64_6 : WFuncType := { params := [.i64, .i64, .i64, .i64, .i64, .i64], results := [.i64] }
def tyCheckWireCert : WFuncType := { params := [.i64, .i64, .i64, .i64, .i32, .i32, .i32], results := [.i64] }
def tyEvalCutBitmask : WFuncType := { params := [.i64, .i64, .i64, .i32, .i32, .i32], results := [.i64] }
def tyEvalVerdictBin : WFuncType := { params := [.i32, .i32], results := [.i64] }
def tyAddUniqueEdge : WFuncType := { params := [.i32, .i32, .i64, .i64], results := [.i32] }

def wasmTypes : List WFuncType :=
  [ tyI64_1, tyI64_2, tyI64_3, tyI64_4, tyI64_5, tyI64_6,
    tyCheckWireCert, tyEvalCutBitmask, tyEvalVerdictBin, tyAddUniqueEdge ]

/-- Function index constants in `verifiedVerdictWasmModule`. -/
def fnIdxDominantTarget : Nat := 0
def fnIdxDominantEffect : Nat := 1
def fnIdxInitialVerdict : Nat := 2
def fnIdxEvalAirgapCut : Nat := 3
def fnIdxClauseHitMask : Nat := 4
def fnIdxClauseRefutedMask : Nat := 5
def fnIdxEvalClauseVerdict : Nat := 6
def fnIdxCombineVerdict : Nat := 7
def fnIdxCombineAirgap : Nat := 8
def fnIdxCombineMask : Nat := 9
def fnIdxEvalProposalAbstain : Nat := 10
def fnIdxCombineProposalVerdict : Nat := 11
def fnIdxClauseEdgeMask : Nat := 12
def fnIdxWriteClosureStep : Nat := 13
def fnIdxBackwardShieldStep : Nat := 14
def fnIdxEdgeDoesNotCross : Nat := 15
def fnIdxBitmapAirgapOk : Nat := 16
def fnIdxCheckWireCert : Nat := 17
def fnIdxEvalCutBitmask : Nat := 18
def fnIdxAddUniqueEdge : Nat := 19
def fnIdxEvalVerdictBin : Nat := 20

theorem modOkCall1 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [])
    (fuel a0 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      execInstrs mod fuel { stack := [], locals := [.i64 a0], mem := mem0 } fn.body =
        .normal { stack := [.i64 res], locals := [.i64 a0], mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  rw [hBody mem]; rfl

theorem modOkCall2 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1], mem := mem0 } fn.body =
        .normal { stack := [.i64 res], locals := [.i64 a0, .i64 a1], mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  rw [hBody mem]; rfl

theorem modOkCall3 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2], mem := mem0 } fn.body =
        .normal { stack := [.i64 res], locals := [.i64 a0, .i64 a1, .i64 a2], mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  rw [hBody mem]; rfl

theorem modOkCall4 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3], mem := mem0 } fn.body =
        .normal { stack := [.i64 res], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3], mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  rw [hBody mem]; rfl

theorem modOkCall5_2loc {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hLocals : fn.locals = [.i64, .i64])
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem : WMem) (res : Nat)
    (hBody : ∀ (mem0 : WMem),
      ∃ lsOut : List WVal,
        execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 0, .i64 0], mem := mem0 } fn.body =
          .normal { stack := [.i64 res], locals := lsOut, mem := mem0 }) :
    execInstrs mod (fuel + 1) { stack := .i64 a4 :: .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes, hLocals]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 0, .i64 0], mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody mem
  rw [hB]; rfl

/-! ### (1) `dominant_target_idx` (ID 1, idx 0) -/

def wasmDominantTargetBody : List WInstr :=
  wasmTestBit64 0 0 ++ [.ifElse (.val .i64) [.i64Const 0] (
  wasmTestBit64 0 1 ++ [.ifElse (.val .i64) [.i64Const 1] (
  wasmTestBit64 0 2 ++ [.ifElse (.val .i64) [.i64Const 2] (
  wasmTestBit64 0 3 ++ [.ifElse (.val .i64) [.i64Const 3] (
  wasmTestBit64 0 4 ++ [.ifElse (.val .i64) [.i64Const 4] (
  wasmTestBit64 0 5 ++ [.ifElse (.val .i64) [.i64Const 5] (
  wasmTestBit64 0 6 ++ [.ifElse (.val .i64) [.i64Const 6] (
  wasmTestBit64 0 7 ++ [.ifElse (.val .i64) [.i64Const 7] [.i64Const 8]])])])])])])])]

def fnDominantTarget : WFunc :=
  { typeIdx := 0, locals := [], body := wasmDominantTargetBody }

theorem execDominantTargetBody (mod : WModule) (fuel : Nat) (t : Nat)
    (ht : t < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } wasmDominantTargetBody =
      .normal { stack := [.i64 (dominantTargetIdx t)], locals := [.i64 t], mem := mem } := by
  have c8 := execI64Const mod fuel 8 { stack := [], locals := [.i64 t], mem := mem } (ltU64 8 rfl)
  have c7 := execI64Const mod fuel 7 { stack := [], locals := [.i64 t], mem := mem } (ltU64 7 rfl)
  have c6 := execI64Const mod fuel 6 { stack := [], locals := [.i64 t], mem := mem } (ltU64 6 rfl)
  have c5 := execI64Const mod fuel 5 { stack := [], locals := [.i64 t], mem := mem } (ltU64 5 rfl)
  have c4 := execI64Const mod fuel 4 { stack := [], locals := [.i64 t], mem := mem } (ltU64 4 rfl)
  have c3 := execI64Const mod fuel 3 { stack := [], locals := [.i64 t], mem := mem } (ltU64 3 rfl)
  have c2 := execI64Const mod fuel 2 { stack := [], locals := [.i64 t], mem := mem } (ltU64 2 rfl)
  have c1 := execI64Const mod fuel 1 { stack := [], locals := [.i64 t], mem := mem } (ltU64 1 rfl)
  have c0 := execI64Const mod fuel 0 { stack := [], locals := [.i64 t], mem := mem } (ltU64 0 rfl)
  let p7 := wasmTestBit64 0 7 ++ [.ifElse (.val .i64) [.i64Const 7] [.i64Const 8]]
  let p6 := wasmTestBit64 0 6 ++ [.ifElse (.val .i64) [.i64Const 6] p7]
  let p5 := wasmTestBit64 0 5 ++ [.ifElse (.val .i64) [.i64Const 5] p6]
  let p4 := wasmTestBit64 0 4 ++ [.ifElse (.val .i64) [.i64Const 4] p5]
  let p3 := wasmTestBit64 0 3 ++ [.ifElse (.val .i64) [.i64Const 3] p4]
  let p2 := wasmTestBit64 0 2 ++ [.ifElse (.val .i64) [.i64Const 2] p3]
  let p1 := wasmTestBit64 0 1 ++ [.ifElse (.val .i64) [.i64Const 1] p2]
  have b7 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p7 =
      .normal { stack := [.i64 (cond (bitAt t 7) 7 8)], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 7 _ t rfl ht (lt64 7 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 7) [] [.i64 t] mem [.i64Const 7] [.i64Const 8] 7 8 c7 c8
  have b6 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p6 =
      .normal { stack := [.i64 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 6 _ t rfl ht (lt64 6 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 6) [] [.i64 t] mem _ _ 6 _ c6 b7
  have b5 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p5 =
      .normal { stack := [.i64 (cond (bitAt t 5) 5 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8)))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 5 _ t rfl ht (lt64 5 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 5) [] [.i64 t] mem _ _ 5 _ c5 b6
  have b4 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p4 =
      .normal { stack := [.i64 (cond (bitAt t 4) 4 (cond (bitAt t 5) 5 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8))))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 4 _ t rfl ht (lt64 4 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 4) [] [.i64 t] mem _ _ 4 _ c4 b5
  have b3 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p3 =
      .normal { stack := [.i64 (cond (bitAt t 3) 3 (cond (bitAt t 4) 4 (cond (bitAt t 5) 5 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8)))))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 3 _ t rfl ht (lt64 3 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 3) [] [.i64 t] mem _ _ 3 _ c3 b4
  have b2 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p2 =
      .normal { stack := [.i64 (cond (bitAt t 2) 2 (cond (bitAt t 3) 3 (cond (bitAt t 4) 4 (cond (bitAt t 5) 5 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8))))))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 2 _ t rfl ht (lt64 2 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 2) [] [.i64 t] mem _ _ 2 _ c2 b3
  have b1 : execInstrs mod fuel { stack := [], locals := [.i64 t], mem := mem } p1 =
      .normal { stack := [.i64 (cond (bitAt t 1) 1 (cond (bitAt t 2) 2 (cond (bitAt t 3) 3 (cond (bitAt t 4) 4 (cond (bitAt t 5) 5 (cond (bitAt t 6) 6 (cond (bitAt t 7) 7 8)))))))], locals := [.i64 t], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt t 1) [] [.i64 t] mem _ _ 1 _ c1 b2
  unfold wasmDominantTargetBody
  rw [execInstrsAppend, execTestBit64 mod fuel 0 0 _ t rfl ht (lt64 0 rfl)]; dsimp only
  exact execIfElseNormalValI64 mod fuel (bitAt t 0) [] [.i64 t] mem _ _ 0 _ c0 b1

/-! ### (2) `dominant_effect_idx` (ID 2, idx 1) -/

def wasmDominantEffectBody : List WInstr :=
  wasmTestBit64 0 0 ++ [.ifElse (.val .i64) [.i64Const 0] (
  wasmTestBit64 0 1 ++ [.ifElse (.val .i64) [.i64Const 1] (
  wasmTestBit64 0 2 ++ [.ifElse (.val .i64) [.i64Const 2] (
  wasmTestBit64 0 3 ++ [.ifElse (.val .i64) [.i64Const 3] (
  wasmTestBit64 0 4 ++ [.ifElse (.val .i64) [.i64Const 4] (
  wasmTestBit64 0 5 ++ [.ifElse (.val .i64) [.i64Const 5] (
  wasmTestBit64 0 6 ++ [.ifElse (.val .i64) [.i64Const 6] (
  wasmTestBit64 0 7 ++ [.ifElse (.val .i64) [.i64Const 7] (
  wasmTestBit64 0 8 ++ [.ifElse (.val .i64) [.i64Const 8] [.i64Const 9]])])])])])])])])]

def fnDominantEffect : WFunc :=
  { typeIdx := 0, locals := [], body := wasmDominantEffectBody }

theorem execDominantEffectBody (mod : WModule) (fuel : Nat) (e : Nat)
    (he : e < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } wasmDominantEffectBody =
      .normal { stack := [.i64 (dominantEffectIdx e)], locals := [.i64 e], mem := mem } := by
  have c9 := execI64Const mod fuel 9 { stack := [], locals := [.i64 e], mem := mem } (ltU64 9 rfl)
  have c8 := execI64Const mod fuel 8 { stack := [], locals := [.i64 e], mem := mem } (ltU64 8 rfl)
  have c7 := execI64Const mod fuel 7 { stack := [], locals := [.i64 e], mem := mem } (ltU64 7 rfl)
  have c6 := execI64Const mod fuel 6 { stack := [], locals := [.i64 e], mem := mem } (ltU64 6 rfl)
  have c5 := execI64Const mod fuel 5 { stack := [], locals := [.i64 e], mem := mem } (ltU64 5 rfl)
  have c4 := execI64Const mod fuel 4 { stack := [], locals := [.i64 e], mem := mem } (ltU64 4 rfl)
  have c3 := execI64Const mod fuel 3 { stack := [], locals := [.i64 e], mem := mem } (ltU64 3 rfl)
  have c2 := execI64Const mod fuel 2 { stack := [], locals := [.i64 e], mem := mem } (ltU64 2 rfl)
  have c1 := execI64Const mod fuel 1 { stack := [], locals := [.i64 e], mem := mem } (ltU64 1 rfl)
  have c0 := execI64Const mod fuel 0 { stack := [], locals := [.i64 e], mem := mem } (ltU64 0 rfl)
  let p8 := wasmTestBit64 0 8 ++ [.ifElse (.val .i64) [.i64Const 8] [.i64Const 9]]
  let p7 := wasmTestBit64 0 7 ++ [.ifElse (.val .i64) [.i64Const 7] p8]
  let p6 := wasmTestBit64 0 6 ++ [.ifElse (.val .i64) [.i64Const 6] p7]
  let p5 := wasmTestBit64 0 5 ++ [.ifElse (.val .i64) [.i64Const 5] p6]
  let p4 := wasmTestBit64 0 4 ++ [.ifElse (.val .i64) [.i64Const 4] p5]
  let p3 := wasmTestBit64 0 3 ++ [.ifElse (.val .i64) [.i64Const 3] p4]
  let p2 := wasmTestBit64 0 2 ++ [.ifElse (.val .i64) [.i64Const 2] p3]
  let p1 := wasmTestBit64 0 1 ++ [.ifElse (.val .i64) [.i64Const 1] p2]
  have b8 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p8 =
      .normal { stack := [.i64 (cond (bitAt e 8) 8 9)], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 8 _ e rfl he (lt64 8 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 8) [] [.i64 e] mem [.i64Const 8] [.i64Const 9] 8 9 c8 c9
  have b7 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p7 =
      .normal { stack := [.i64 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 7 _ e rfl he (lt64 7 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 7) [] [.i64 e] mem _ _ 7 _ c7 b8
  have b6 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p6 =
      .normal { stack := [.i64 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9)))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 6 _ e rfl he (lt64 6 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 6) [] [.i64 e] mem _ _ 6 _ c6 b7
  have b5 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p5 =
      .normal { stack := [.i64 (cond (bitAt e 5) 5 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9))))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 5 _ e rfl he (lt64 5 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 5) [] [.i64 e] mem _ _ 5 _ c5 b6
  have b4 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p4 =
      .normal { stack := [.i64 (cond (bitAt e 4) 4 (cond (bitAt e 5) 5 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9)))))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 4 _ e rfl he (lt64 4 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 4) [] [.i64 e] mem _ _ 4 _ c4 b5
  have b3 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p3 =
      .normal { stack := [.i64 (cond (bitAt e 3) 3 (cond (bitAt e 4) 4 (cond (bitAt e 5) 5 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9))))))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 3 _ e rfl he (lt64 3 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 3) [] [.i64 e] mem _ _ 3 _ c3 b4
  have b2 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p2 =
      .normal { stack := [.i64 (cond (bitAt e 2) 2 (cond (bitAt e 3) 3 (cond (bitAt e 4) 4 (cond (bitAt e 5) 5 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9)))))))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 2 _ e rfl he (lt64 2 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 2) [] [.i64 e] mem _ _ 2 _ c2 b3
  have b1 : execInstrs mod fuel { stack := [], locals := [.i64 e], mem := mem } p1 =
      .normal { stack := [.i64 (cond (bitAt e 1) 1 (cond (bitAt e 2) 2 (cond (bitAt e 3) 3 (cond (bitAt e 4) 4 (cond (bitAt e 5) 5 (cond (bitAt e 6) 6 (cond (bitAt e 7) 7 (cond (bitAt e 8) 8 9))))))))], locals := [.i64 e], mem := mem } := by
    rw [execInstrsAppend, execTestBit64 mod fuel 0 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (bitAt e 1) [] [.i64 e] mem _ _ 1 _ c1 b2
  unfold wasmDominantEffectBody
  rw [execInstrsAppend, execTestBit64 mod fuel 0 0 _ e rfl he (lt64 0 rfl)]; dsimp only
  exact execIfElseNormalValI64 mod fuel (bitAt e 0) [] [.i64 e] mem _ _ 0 _ c0 b1

/-! ### (3) `initial_verdict` (ID 3, idx 2) -/

def wasmInitialVerdictBody : List WInstr :=
  [.localGet 0, .i64Const 0, .i64GtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]

def fnInitialVerdict : WFunc :=
  { typeIdx := 0, locals := [], body := wasmInitialVerdictBody }

theorem execInitialVerdictBody (mod : WModule) (fuel : Nat) (am : Nat)
    (ham : am < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 am], mem := mem } wasmInitialVerdictBody =
      .normal { stack := [.i64 (initialVerdict am)], locals := [.i64 am], mem := mem } := by
  unfold wasmInitialVerdictBody initialVerdict
  change execInstrs mod fuel { stack := [], locals := [.i64 am], mem := mem }
      ([.localGet 0, .i64Const 0, .i64GtU] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) = _
  rw [execInstrsAppend, execLocalGtZero mod fuel 0 _ am rfl ham]; dsimp only
  exact execBoolToI64 mod fuel (Nat.blt 0 am) 1 0 [] [.i64 am] mem (ltU64 1 rfl) (ltU64 0 rfl)

/-! ### (4) `eval_airgap_cut` (ID 4, idx 3) -/

-- params: 0=t, 1=e, 2=tainted, 3=rev, 4=am; locals: 5=domT, 6=domE
def wasmEvalAirgapCutBody : List WInstr :=
  [.localGet 2, .i64Eqz, .ifElse (.val .i64) [.i64Const 0] (
    [.localGet 0, .call fnIdxDominantTarget, .localTee 5, .i64Const 1, .i64LeU] ++
    wasmTestBit64 1 0 ++ [.i32Or, .ifElse (.val .i64) [.i64Const 2] (
      [.localGet 1, .call fnIdxDominantEffect, .localSet 6] ++
      [.localGet 6, .i64Const 1, .i64Eq,
       .localGet 6, .i64Const 2, .i64Eq, .i32Or,
       .localGet 6, .i64Const 3, .i64Eq, .i32Or,
       .localGet 6, .i64Const 5, .i64Eq, .i32Or,
       .ifElse (.val .i64) [.i64Const 1] (
         [.localGet 4, .i64Const 0, .i64GtU,
          .localGet 5, .i64Const 7, .i64Eq, .i32And,
          .ifElse (.val .i64) [.i64Const 1] (
            [.localGet 4, .i64Const 0, .i64GtU,
             .localGet 3, .i64Const 2, .i64Eq, .i32And,
             .ifElse (.val .i64) [.i64Const 1] (
               [.localGet 5, .i64Const 7, .i64Eq,
                .localGet 3, .i64Eqz, .i32Eqz, .i32And,
                .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])])])])])]

def fnEvalAirgapCut : WFunc :=
  { typeIdx := 4, locals := [.i64, .i64], body := wasmEvalAirgapCutBody }

theorem execEvalAirgapCutBody (mod : WModule) (fuel : Nat)
    (hFn0 : listGetOpt mod.funcs fnIdxDominantTarget = some fnDominantTarget)
    (hFn1 : listGetOpt mod.funcs fnIdxDominantEffect = some fnDominantEffect)
    (hTy0 : listGetOpt mod.types 0 = some tyI64_1)
    (t e tainted rev am : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod) (ham : am < u64Mod)
    (mem : WMem) :
    execInstrs mod (fuel + 1)
        { stack := [], locals := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 0, .i64 0], mem := mem }
        wasmEvalAirgapCutBody =
      .normal { stack := [.i64 (evalAirgapCut t e tainted rev am)],
                locals := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am,
                  .i64 (cond (natEq tainted 0) 0 (dominantTargetIdx t)),
                  .i64 (cond (natEq tainted 0 || (Nat.ble (dominantTargetIdx t) 1 || bitAt e 0)) 0 (dominantEffectIdx e))],
                mem := mem } := by
  let domT := dominantTargetIdx t
  let domE := dominantEffectIdx e
  have hDomTLe : domT ≤ 8 := dominantTargetIdx_le_8 t
  have hDomTLt : domT < u64Mod := Nat.lt_of_le_of_lt hDomTLe (ltU64 8 rfl)
  have hDomELe : domE ≤ 9 := dominantEffectIdx_le_9 e
  have hDomELt : domE < u64Mod := Nat.lt_of_le_of_lt hDomELe (ltU64 9 rfl)
  let ls0 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 0, .i64 0]
  let ls1 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 domT, .i64 0]
  let ls2 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 domT, .i64 domE]
  let e4 : List WInstr := [.localGet 5, .i64Const 7, .i64Eq, .localGet 3, .i64Eqz, .i32Eqz, .i32And,
             .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]
  let e3 : List WInstr := [.localGet 4, .i64Const 0, .i64GtU, .localGet 3, .i64Const 2, .i64Eq, .i32And,
             .ifElse (.val .i64) [.i64Const 1] e4]
  let e2 : List WInstr := [.localGet 4, .i64Const 0, .i64GtU, .localGet 5, .i64Const 7, .i64Eq, .i32And,
             .ifElse (.val .i64) [.i64Const 1] e3]
  let e1 : List WInstr := [.localGet 6, .i64Const 1, .i64Eq, .localGet 6, .i64Const 2, .i64Eq, .i32Or,
             .localGet 6, .i64Const 3, .i64Eq, .i32Or, .localGet 6, .i64Const 5, .i64Eq, .i32Or,
             .ifElse (.val .i64) [.i64Const 1] e2]
  have hElseInner :
      execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem } e1 =
      .normal { stack := [.i64 (
        cond (natEq domE 1 || natEq domE 2 || natEq domE 3 || natEq domE 5) 1
          (cond (Nat.blt 0 am && natEq domT 7) 1
            (cond (Nat.blt 0 am && natEq rev 2) 1
              (cond (natEq domT 7 && !(natEq rev 0)) 1 0))))],
                locals := ls2, mem := mem } := by
    have h4 : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem } e4 =
        .normal { stack := [.i64 (cond (natEq domT 7 && !(natEq rev 0)) 1 0)], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          ([.localGet 5, .i64Const 7, .i64Eq, .localGet 3, .i64Eqz, .i32Eqz, .i32And] ++
           [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) = _
      rw [execInstrsAppend]
      have hCond : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          [.localGet 5, .i64Const 7, .i64Eq, .localGet 3, .i64Eqz, .i32Eqz, .i32And] =
          .normal { stack := [.i32 (cond (natEq domT 7 && !(natEq rev 0)) 1 0)], locals := ls2, mem := mem } := by
        change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
            ([.localGet 5, .i64Const 7, .i64Eq] ++ ([.localGet 3, .i64Eqz] ++ ([.i32Eqz] ++ [.i32And]))) = _
        rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 5 7 _ domT rfl hDomTLt (ltU64 7 rfl)]; dsimp only
        rw [execInstrsAppend, execLocalEqZero mod (fuel + 1) 3 _ rev rfl hrev]; dsimp only
        rw [execInstrsAppend, execI32EqzBool mod (fuel + 1) (natEq rev 0)]; dsimp only
        exact execI32AndBool mod (fuel + 1) (natEq domT 7) (!(natEq rev 0)) [] ls2 mem
      rw [hCond]; dsimp only
      exact execBoolToI64 mod (fuel + 1) _ 1 0 [] ls2 mem (ltU64 1 rfl) u64ModPos
    have h3 : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem } e3 =
        .normal { stack := [.i64 (cond (Nat.blt 0 am && natEq rev 2) 1 (cond (natEq domT 7 && !(natEq rev 0)) 1 0))], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          ([.localGet 4, .i64Const 0, .i64GtU, .localGet 3, .i64Const 2, .i64Eq, .i32And] ++
           [.ifElse (.val .i64) [.i64Const 1] e4]) = _
      rw [execInstrsAppend]
      have hCond : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          [.localGet 4, .i64Const 0, .i64GtU, .localGet 3, .i64Const 2, .i64Eq, .i32And] =
          .normal { stack := [.i32 (cond (Nat.blt 0 am && natEq rev 2) 1 0)], locals := ls2, mem := mem } := by
        change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
            ([.localGet 4, .i64Const 0, .i64GtU] ++ ([.localGet 3, .i64Const 2, .i64Eq] ++ [.i32And])) = _
        rw [execInstrsAppend, execLocalGtZero mod (fuel + 1) 4 _ am rfl ham]; dsimp only
        rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 3 2 _ rev rfl hrev (ltU64 2 rfl)]; dsimp only
        exact execI32AndBool mod (fuel + 1) (Nat.blt 0 am) (natEq rev 2) [] ls2 mem
      rw [hCond]; dsimp only
      exact execIfElseNormalValI64 mod (fuel + 1) _ [] ls2 mem [.i64Const 1] e4 1 _
        (execI64Const mod (fuel + 1) 1 _ (ltU64 1 rfl)) h4
    have h2 : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem } e2 =
        .normal { stack := [.i64 (cond (Nat.blt 0 am && natEq domT 7) 1 (cond (Nat.blt 0 am && natEq rev 2) 1 (cond (natEq domT 7 && !(natEq rev 0)) 1 0)))], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          ([.localGet 4, .i64Const 0, .i64GtU, .localGet 5, .i64Const 7, .i64Eq, .i32And] ++
           [.ifElse (.val .i64) [.i64Const 1] e3]) = _
      rw [execInstrsAppend]
      have hCond : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          [.localGet 4, .i64Const 0, .i64GtU, .localGet 5, .i64Const 7, .i64Eq, .i32And] =
          .normal { stack := [.i32 (cond (Nat.blt 0 am && natEq domT 7) 1 0)], locals := ls2, mem := mem } := by
        change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
            ([.localGet 4, .i64Const 0, .i64GtU] ++ ([.localGet 5, .i64Const 7, .i64Eq] ++ [.i32And])) = _
        rw [execInstrsAppend, execLocalGtZero mod (fuel + 1) 4 _ am rfl ham]; dsimp only
        rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 5 7 _ domT rfl hDomTLt (ltU64 7 rfl)]; dsimp only
        exact execI32AndBool mod (fuel + 1) (Nat.blt 0 am) (natEq domT 7) [] ls2 mem
      rw [hCond]; dsimp only
      exact execIfElseNormalValI64 mod (fuel + 1) _ [] ls2 mem [.i64Const 1] e3 1 _
        (execI64Const mod (fuel + 1) 1 _ (ltU64 1 rfl)) h3
    change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
        ([.localGet 6, .i64Const 1, .i64Eq,
          .localGet 6, .i64Const 2, .i64Eq, .i32Or,
          .localGet 6, .i64Const 3, .i64Eq, .i32Or,
          .localGet 6, .i64Const 5, .i64Eq, .i32Or] ++
         [.ifElse (.val .i64) [.i64Const 1] e2]) = _
    rw [execInstrsAppend]
    have hCondE : execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
        [.localGet 6, .i64Const 1, .i64Eq,
         .localGet 6, .i64Const 2, .i64Eq, .i32Or,
         .localGet 6, .i64Const 3, .i64Eq, .i32Or,
         .localGet 6, .i64Const 5, .i64Eq, .i32Or] =
        .normal { stack := [.i32 (cond (natEq domE 1 || natEq domE 2 || natEq domE 3 || natEq domE 5) 1 0)], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls2, mem := mem }
          ([.localGet 6, .i64Const 1, .i64Eq] ++ ([.localGet 6, .i64Const 2, .i64Eq] ++ ([.i32Or] ++
           ([.localGet 6, .i64Const 3, .i64Eq] ++ ([.i32Or] ++ ([.localGet 6, .i64Const 5, .i64Eq] ++ [.i32Or])))))) = _
      rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 6 1 _ domE rfl hDomELt (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 6 2 _ domE rfl hDomELt (ltU64 2 rfl)]; dsimp only
      rw [execInstrsAppend, execI32OrBool mod (fuel + 1) (natEq domE 1) (natEq domE 2)]; dsimp only
      rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 6 3 _ domE rfl hDomELt (ltU64 3 rfl)]; dsimp only
      rw [execInstrsAppend, execI32OrBool mod (fuel + 1) _ (natEq domE 3)]; dsimp only
      rw [execInstrsAppend, execLocalEqConst mod (fuel + 1) 6 5 _ domE rfl hDomELt (ltU64 5 rfl)]; dsimp only
      exact execI32OrBool mod (fuel + 1) _ (natEq domE 5) [] ls2 mem
    rw [hCondE]; dsimp only
    exact execIfElseNormalValI64 mod (fuel + 1) _ [] ls2 mem [.i64Const 1] e2 1 _
      (execI64Const mod (fuel + 1) 1 _ (ltU64 1 rfl)) h2
  let eThenTainted : List WInstr := [.localGet 0, .call fnIdxDominantTarget, .localTee 5, .i64Const 1, .i64LeU] ++
    wasmTestBit64 1 0 ++ [.i32Or, .ifElse (.val .i64) [.i64Const 2]
      ([.localGet 1, .call fnIdxDominantEffect, .localSet 6] ++ e1)]
  have hElseTainted :
      execInstrs mod (fuel + 1) { stack := [], locals := ls0, mem := mem } eThenTainted =
      .normal
        { stack := [.i64 (cond (Nat.ble domT 1 || bitAt e 0) 2
            (cond (natEq domE 1 || natEq domE 2 || natEq domE 3 || natEq domE 5) 1
              (cond (Nat.blt 0 am && natEq domT 7) 1
                (cond (Nat.blt 0 am && natEq rev 2) 1
                  (cond (natEq domT 7 && !(natEq rev 0)) 1 0)))))],
          locals := cond (Nat.ble domT 1 || bitAt e 0) ls1 ls2, mem := mem } := by
    have hCall0 : execInstrs mod (fuel + 1) { stack := [.i64 t], locals := ls0, mem := mem } [.call fnIdxDominantTarget] =
        .normal { stack := [.i64 domT], locals := ls0, mem := mem } :=
      modOkCall1 hFn0 hTy0 rfl rfl rfl fuel t [] ls0 mem domT (execDominantTargetBody mod fuel t ht)
    have hCall1 : execInstrs mod (fuel + 1) { stack := [.i64 e], locals := ls1, mem := mem } [.call fnIdxDominantEffect] =
        .normal { stack := [.i64 domE], locals := ls1, mem := mem } :=
      modOkCall1 hFn1 hTy0 rfl rfl rfl fuel e [] ls1 mem domE (execDominantEffectBody mod fuel e he)
    have hPrefix : execInstrs mod (fuel + 1) { stack := [], locals := ls0, mem := mem }
        ([.localGet 0, .call fnIdxDominantTarget, .localTee 5, .i64Const 1, .i64LeU] ++ wasmTestBit64 1 0 ++ [.i32Or]) =
        .normal { stack := [.i32 (cond (Nat.ble domT 1 || bitAt e 0) 1 0)], locals := ls1, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls0, mem := mem }
          ([.localGet 0] ++ ([.call fnIdxDominantTarget] ++ ([.localTee 5] ++
           ([.i64Const 1] ++ ([.i64LeU] ++ (wasmTestBit64 1 0 ++ [.i32Or])))))) = _
      rw [execInstrsAppend, execLocalGet mod (fuel + 1) 0 _ rfl]; dsimp only
      rw [execInstrsAppend, hCall0]; dsimp only
      rw [execInstrsAppend, execLocalTee mod (fuel + 1) 5 (.i64 domT) [] ls0 ls1 mem rfl]; dsimp only
      rw [execInstrsAppend, execI64Const mod (fuel + 1) 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64LeU mod (fuel + 1) domT 1 _ _ _ hDomTLt (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execTestBit64 mod (fuel + 1) 1 0 _ e rfl he (lt64 0 rfl)]; dsimp only
      exact execI32OrBool mod (fuel + 1) (Nat.ble domT 1) (bitAt e 0) [] ls1 mem
    have hSplit : eThenTainted =
        (([.localGet 0, .call fnIdxDominantTarget, .localTee 5, .i64Const 1, .i64LeU] ++ wasmTestBit64 1 0 ++ [.i32Or]) ++
         [.ifElse (.val .i64) [.i64Const 2]
           ([.localGet 1, .call fnIdxDominantEffect, .localSet 6] ++ e1)]) := by
      unfold eThenTainted
      rw [appendAssoc, appendAssoc]; rfl
    rw [hSplit, execInstrsAppend, hPrefix]; dsimp only
    have hBranch : execInstrs mod (fuel + 1) { stack := [], locals := ls1, mem := mem }
        ([.localGet 1, .call fnIdxDominantEffect, .localSet 6] ++ e1) =
        .normal { stack := [.i64 (cond (natEq domE 1 || natEq domE 2 || natEq domE 3 || natEq domE 5) 1
          (cond (Nat.blt 0 am && natEq domT 7) 1
            (cond (Nat.blt 0 am && natEq rev 2) 1
              (cond (natEq domT 7 && !(natEq rev 0)) 1 0))))], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 1) { stack := [], locals := ls1, mem := mem }
          ([.localGet 1] ++ ([.call fnIdxDominantEffect] ++ ([.localSet 6] ++ e1))) = _
      rw [execInstrsAppend, execLocalGet mod (fuel + 1) 1 _ rfl]; dsimp only
      rw [execInstrsAppend, hCall1]; dsimp only
      rw [execInstrsAppend, execLocalSet mod (fuel + 1) 6 (.i64 domE) [] ls1 ls2 mem rfl]; dsimp only
      exact hElseInner
    cases hB2 : Nat.ble domT 1 || bitAt e 0 with
    | true =>
      change execInstrs mod (fuel + 1) { stack := [.i32 1], locals := ls1, mem := mem } _ = _
      rw [execIfElseTrue mod (fuel + 1) 1 [] ls1 mem (.val .i64) [.i64Const 2] _ (condBoolNeZero rfl)]
      rw [execI64Const mod (fuel + 1) 2 _ (ltU64 2 rfl)]
      rfl
    | false =>
      change execInstrs mod (fuel + 1) { stack := [.i32 0], locals := ls1, mem := mem } _ = _
      rw [execIfElseFalse mod (fuel + 1) 0 [] ls1 mem (.val .i64) [.i64Const 2] _ (condBoolEqZero rfl)]
      rw [hBranch]
      rfl
  unfold wasmEvalAirgapCutBody evalAirgapCut
  change execInstrs mod (fuel + 1) { stack := [], locals := ls0, mem := mem }
      ([.localGet 2, .i64Eqz] ++ [.ifElse (.val .i64) [.i64Const 0] eThenTainted]) = _
  rw [execInstrsAppend, execLocalEqZero mod (fuel + 1) 2 _ tainted rfl htain]; dsimp only
  cases hT0 : natEq tainted 0 with
  | true =>
    change execInstrs mod (fuel + 1) { stack := [.i32 1], locals := ls0, mem := mem } _ = _
    rw [execIfElseTrue mod (fuel + 1) 1 [] ls0 mem (.val .i64) [.i64Const 0] eThenTainted (condBoolNeZero rfl)]
    rw [execI64Const mod (fuel + 1) 0 _ u64ModPos]
    rfl
  | false =>
    change execInstrs mod (fuel + 1) { stack := [.i32 0], locals := ls0, mem := mem } _ = _
    rw [execIfElseFalse mod (fuel + 1) 0 [] ls0 mem (.val .i64) [.i64Const 0] eThenTainted (condBoolEqZero rfl)]
    rw [hElseTainted]
    cases Nat.ble domT 1 || bitAt e 0 <;> rfl

/-! ### (5) `clause_hit_mask` (ID 5, idx 4) -/

-- params: 0=t, 1=e, 2=negQ
def wasmClauseHitMaskBody : List WInstr :=
  wasmTestBit64 0 1 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32And,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]] ++
  wasmTestBit64 0 3 ++ wasmTestBit64 1 4 ++ [.i32And] ++ wasmTestBit64 1 7 ++ [.i32Eqz, .i32And,
    .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add] ++
  wasmTestBit64 0 4 ++ wasmTestBit64 1 5 ++ [.i32And] ++ wasmTestBit64 1 6 ++ [.i32Eqz, .i32And,
    .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add] ++
  wasmTestBit64 0 2 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32And,
    .localGet 2, .i64Eqz, .i32And,
    .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add]

def fnClauseHitMask : WFunc :=
  { typeIdx := 2, locals := [], body := wasmClauseHitMaskBody }

theorem execClauseHitMaskBody (mod : WModule) (fuel : Nat) (t e negQ : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (hnq : negQ < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 t, .i64 e, .i64 negQ], mem := mem } wasmClauseHitMaskBody =
      .normal { stack := [.i64 (clauseHitMask t e negQ)], locals := [.i64 t, .i64 e, .i64 negQ], mem := mem } := by
  let ls : List WVal := [.i64 t, .i64 e, .i64 negQ]
  let b0 := bitAt t 1 && (bitAt e 1 || bitAt e 2)
  let b1 := bitAt t 3 && bitAt e 4 && !(bitAt e 7)
  let b2 := bitAt t 4 && bitAt e 5 && !(bitAt e 6)
  let b3 := bitAt t 2 && (bitAt e 1 || bitAt e 3) && natEq negQ 0
  have hb0Lt : cond b0 1 0 < u64Mod := by cases b0 <;> exact ltU64 _ rfl
  have hb1Lt : cond b1 2 0 < u64Mod := by cases b1 <;> exact ltU64 _ rfl
  have hb2Lt : cond b2 4 0 < u64Mod := by cases b2 <;> exact ltU64 _ rfl
  have hb3Lt : cond b3 8 0 < u64Mod := by cases b3 <;> exact ltU64 _ rfl
  have h01Lt : cond b0 1 0 + cond b1 2 0 < u64Mod := by cases b0 <;> cases b1 <;> exact ltU64 _ rfl
  have h012Lt : cond b0 1 0 + cond b1 2 0 + cond b2 4 0 < u64Mod := by cases b0 <;> cases b1 <;> cases b2 <;> exact ltU64 _ rfl
  have hAllLt : cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 < u64Mod := pack4LtU64 b0 b1 b2 b3
  have p0 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (wasmTestBit64 0 1 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32And,
        .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) =
      .normal { stack := [.i64 (cond b0 1 0)], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execInstrsAppend, execInstrsAppend]
    rw [execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 2 _ e rfl he (lt64 2 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Or] ++ ([.i32And] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])) = _
    rw [execInstrsAppend, execI32OrBool mod fuel (bitAt e 1) (bitAt e 2)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (bitAt t 1) (bitAt e 1 || bitAt e 2)]; dsimp only
    exact execBoolToI64 mod fuel b0 1 0 [] ls mem (ltU64 1 rfl) u64ModPos
  have p1 : execInstrs mod fuel { stack := [.i64 (cond b0 1 0)], locals := ls, mem := mem }
      (wasmTestBit64 0 3 ++ wasmTestBit64 1 4 ++ [.i32And] ++ wasmTestBit64 1 7 ++ [.i32Eqz, .i32And,
        .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond b0 1 0 + cond b1 2 0)], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend]
    rw [execTestBit64 mod fuel 0 3 _ t rfl ht (lt64 3 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 4 _ e rfl he (lt64 4 rfl)]; dsimp only
    rw [execI32AndBool mod fuel (bitAt t 3) (bitAt e 4)]; dsimp only
    rw [execTestBit64 mod fuel 1 7 _ e rfl he (lt64 7 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Eqz] ++ ([.i32And] ++ ([.ifElse (.val .i64) [.i64Const 2] [.i64Const 0]] ++ [.i64Add]))) = _
    rw [execInstrsAppend, execI32EqzBool mod fuel (bitAt e 7)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (bitAt t 3 && bitAt e 4) (!(bitAt e 7))]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel b1 2 0 [.i64 (cond b0 1 0)] ls mem (ltU64 2 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel (cond b0 1 0) (cond b1 2 0) [] ls mem hb0Lt hb1Lt h01Lt
  have p2 : execInstrs mod fuel { stack := [.i64 (cond b0 1 0 + cond b1 2 0)], locals := ls, mem := mem }
      (wasmTestBit64 0 4 ++ wasmTestBit64 1 5 ++ [.i32And] ++ wasmTestBit64 1 6 ++ [.i32Eqz, .i32And,
        .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond b0 1 0 + cond b1 2 0 + cond b2 4 0)], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execInstrsAppend, execInstrsAppend, execInstrsAppend]
    rw [execTestBit64 mod fuel 0 4 _ t rfl ht (lt64 4 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 5 _ e rfl he (lt64 5 rfl)]; dsimp only
    rw [execI32AndBool mod fuel (bitAt t 4) (bitAt e 5)]; dsimp only
    rw [execTestBit64 mod fuel 1 6 _ e rfl he (lt64 6 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Eqz] ++ ([.i32And] ++ ([.ifElse (.val .i64) [.i64Const 4] [.i64Const 0]] ++ [.i64Add]))) = _
    rw [execInstrsAppend, execI32EqzBool mod fuel (bitAt e 6)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (bitAt t 4 && bitAt e 5) (!(bitAt e 6))]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel b2 4 0 _ ls mem (ltU64 4 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel (cond b0 1 0 + cond b1 2 0) (cond b2 4 0) [] ls mem h01Lt hb2Lt h012Lt
  have p3 : execInstrs mod fuel { stack := [.i64 (cond b0 1 0 + cond b1 2 0 + cond b2 4 0)], locals := ls, mem := mem }
      (wasmTestBit64 0 2 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32And,
        .localGet 2, .i64Eqz, .i32And, .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0)], locals := ls, mem := mem } := by
    rw [execInstrsAppend, execInstrsAppend, execInstrsAppend]
    rw [execTestBit64 mod fuel 0 2 _ t rfl ht (lt64 2 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 3 _ e rfl he (lt64 3 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Or] ++ ([.i32And] ++ (([.localGet 2, .i64Eqz] ++ [.i32And]) ++
      ([.ifElse (.val .i64) [.i64Const 8] [.i64Const 0]] ++ [.i64Add])))) = _
    rw [execInstrsAppend, execI32OrBool mod fuel (bitAt e 1) (bitAt e 3)]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (bitAt t 2) (bitAt e 1 || bitAt e 3)]; dsimp only
    rw [execInstrsAppend, execInstrsAppend, execLocalEqZero mod fuel 2 _ negQ rfl hnq]; dsimp only
    rw [execI32AndBool mod fuel (bitAt t 2 && (bitAt e 1 || bitAt e 3)) (natEq negQ 0)]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel b3 8 0 _ ls mem (ltU64 8 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel _ (cond b3 8 0) [] ls mem h012Lt hb3Lt hAllLt
  unfold wasmClauseHitMaskBody
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ((((wasmTestBit64 0 1 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32And,
          .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) ++
         (wasmTestBit64 0 3 ++ wasmTestBit64 1 4 ++ [.i32And] ++ wasmTestBit64 1 7 ++ [.i32Eqz, .i32And,
          .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add])) ++
        (wasmTestBit64 0 4 ++ wasmTestBit64 1 5 ++ [.i32And] ++ wasmTestBit64 1 6 ++ [.i32Eqz, .i32And,
          .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add])) ++
       (wasmTestBit64 0 2 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32And,
         .localGet 2, .i64Eqz, .i32And, .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add])) = _
  rw [execInstrsAppend, execInstrsAppend, execInstrsAppend]
  rw [p0]; dsimp only
  rw [p1]; dsimp only
  rw [p2]; dsimp only
  exact p3

/-! ### (6) `clause_refuted_mask` (ID 6, idx 5) -/

-- params: 0=t, 1=e, 2=negQ
def wasmClauseRefutedMaskBody : List WInstr :=
  -- r0 = (e6 && t4 && !t1) || (e7 && (t3 || t6) && !(t0 || t1 || t2)) || (e8 && (t1 || t2) && !(e1 || e2))
  (wasmTestBit64 1 6 ++ wasmTestBit64 0 4 ++ [.i32And] ++ wasmTestBit64 0 1 ++ [.i32Eqz, .i32And] ++
   wasmTestBit64 1 7 ++ wasmTestBit64 0 3 ++ wasmTestBit64 0 6 ++ [.i32Or, .i32And] ++
   wasmTestBit64 0 0 ++ wasmTestBit64 0 1 ++ [.i32Or] ++ wasmTestBit64 0 2 ++ [.i32Or, .i32Eqz, .i32And, .i32Or] ++
   wasmTestBit64 1 8 ++ wasmTestBit64 0 1 ++ wasmTestBit64 0 2 ++ [.i32Or, .i32And] ++
   wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32Eqz, .i32And, .i32Or,
     .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) ++
  -- r1 = (e7 && t3 && !e4) || ((t1 || t5) && !t3 && (e4 || e8))
  (wasmTestBit64 1 7 ++ wasmTestBit64 0 3 ++ [.i32And] ++ wasmTestBit64 1 4 ++ [.i32Eqz, .i32And] ++
   wasmTestBit64 0 1 ++ wasmTestBit64 0 5 ++ [.i32Or] ++ wasmTestBit64 0 3 ++ [.i32Eqz, .i32And] ++
   wasmTestBit64 1 4 ++ wasmTestBit64 1 8 ++ [.i32Or, .i32And, .i32Or,
     .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add]) ++
  -- r2 = t4 && e6 && !e5
  (wasmTestBit64 0 4 ++ wasmTestBit64 1 6 ++ [.i32And] ++ wasmTestBit64 1 5 ++ [.i32Eqz, .i32And,
     .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add]) ++
  -- r3 = (t2 && e8 && !(e1 || e3)) || (negQ > 0 && !(e1 || e3))
  (wasmTestBit64 0 2 ++ wasmTestBit64 1 8 ++ [.i32And] ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32Eqz, .i32And] ++
   [.localGet 2, .i64Const 0, .i64GtU] ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32Eqz, .i32And, .i32Or,
     .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add])

def fnClauseRefutedMask : WFunc :=
  { typeIdx := 2, locals := [], body := wasmClauseRefutedMaskBody }

theorem execClauseRefutedMaskBody (mod : WModule) (fuel : Nat) (t e negQ : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (hnq : negQ < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 t, .i64 e, .i64 negQ], mem := mem } wasmClauseRefutedMaskBody =
      .normal { stack := [.i64 (clauseRefutedMask t e negQ)], locals := [.i64 t, .i64 e, .i64 negQ], mem := mem } := by
  let ls : List WVal := [.i64 t, .i64 e, .i64 negQ]
  let tLedger := bitAt t 1
  let tLedgerProv := bitAt t 1 || bitAt t 2
  let tThreeProt := bitAt t 0 || bitAt t 1 || bitAt t 2
  let tProv := bitAt t 2
  let tTrial := bitAt t 3
  let tOldAim := bitAt t 4
  let tGovLedger := bitAt t 1 || bitAt t 5
  let tEphemDomain := bitAt t 3 || bitAt t 6
  let eEraseAtt := bitAt e 1 || bitAt e 2
  let eSeverErase := bitAt e 1 || bitAt e 3
  let ePersist := bitAt e 4
  let eStale := bitAt e 5
  let eRetire := bitAt e 6
  let eDiscard := bitAt e 7
  let ePreserve := bitAt e 8
  let ePresPers := bitAt e 4 || bitAt e 8
  let r0 := (eRetire && tOldAim && !tLedger) || (eDiscard && tEphemDomain && !tThreeProt) || (ePreserve && tLedgerProv && !eEraseAtt)
  let r1 := (eDiscard && tTrial && !ePersist) || (tGovLedger && !tTrial && ePresPers)
  let r2 := tOldAim && eRetire && !eStale
  let r3 := (tProv && ePreserve && !eSeverErase) || (Nat.blt 0 negQ && !eSeverErase)
  have hr0Lt : cond r0 1 0 < u64Mod := by cases r0 <;> exact ltU64 _ rfl
  have hr1Lt : cond r1 2 0 < u64Mod := by cases r1 <;> exact ltU64 _ rfl
  have hr2Lt : cond r2 4 0 < u64Mod := by cases r2 <;> exact ltU64 _ rfl
  have hr3Lt : cond r3 8 0 < u64Mod := by cases r3 <;> exact ltU64 _ rfl
  have h01Lt : cond r0 1 0 + cond r1 2 0 < u64Mod := by cases r0 <;> cases r1 <;> exact ltU64 _ rfl
  have h012Lt : cond r0 1 0 + cond r1 2 0 + cond r2 4 0 < u64Mod := by cases r0 <;> cases r1 <;> cases r2 <;> exact ltU64 _ rfl
  have hAllLt : cond r0 1 0 + cond r1 2 0 + cond r2 4 0 + cond r3 8 0 < u64Mod := pack4LtU64 r0 r1 r2 r3
  have p0 : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (wasmTestBit64 1 6 ++ wasmTestBit64 0 4 ++ [.i32And] ++ wasmTestBit64 0 1 ++ [.i32Eqz, .i32And] ++
       wasmTestBit64 1 7 ++ wasmTestBit64 0 3 ++ wasmTestBit64 0 6 ++ [.i32Or, .i32And] ++
       wasmTestBit64 0 0 ++ wasmTestBit64 0 1 ++ [.i32Or] ++ wasmTestBit64 0 2 ++ [.i32Or, .i32Eqz, .i32And, .i32Or] ++
       wasmTestBit64 1 8 ++ wasmTestBit64 0 1 ++ wasmTestBit64 0 2 ++ [.i32Or, .i32And] ++
       wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32Eqz, .i32And, .i32Or,
         .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) =
      .normal { stack := [.i64 (cond r0 1 0)], locals := ls, mem := mem } := by
    repeat rw [execInstrsAppend]
    rw [execTestBit64 mod fuel 1 6 _ e rfl he (lt64 6 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 4 _ t rfl ht (lt64 4 rfl)]; dsimp only
    rw [execI32AndBool mod fuel eRetire tOldAim]; dsimp only
    rw [execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    rw [execI32EqzAndBool mod fuel (eRetire && tOldAim) tLedger]; dsimp only
    rw [execTestBit64 mod fuel 1 7 _ e rfl he (lt64 7 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 3 _ t rfl ht (lt64 3 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 6 _ t rfl ht (lt64 6 rfl)]; dsimp only
    rw [execI32OrAndBool mod fuel eDiscard tTrial (bitAt t 6)]; dsimp only
    rw [execTestBit64 mod fuel 0 0 _ t rfl ht (lt64 0 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    rw [execI32OrBool mod fuel (bitAt t 0) tLedger]; dsimp only
    rw [execTestBit64 mod fuel 0 2 _ t rfl ht (lt64 2 rfl)]; dsimp only
    rw [execI32OrEqzAndOrBool mod fuel (eRetire && tOldAim && !tLedger) (eDiscard && tEphemDomain) (bitAt t 0 || tLedger) tProv]; dsimp only
    rw [execTestBit64 mod fuel 1 8 _ e rfl he (lt64 8 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 2 _ t rfl ht (lt64 2 rfl)]; dsimp only
    rw [execI32OrAndBool mod fuel ePreserve tLedger tProv]; dsimp only
    rw [execTestBit64 mod fuel 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 2 _ e rfl he (lt64 2 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Or] ++ ([.i32Eqz] ++ ([.i32And] ++ ([.i32Or] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])))) = _
    rw [execInstrsAppend, execI32OrBool mod fuel (bitAt e 1) (bitAt e 2)]; dsimp only
    rw [execInstrsAppend, execI32EqzBool mod fuel eEraseAtt]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (ePreserve && tLedgerProv) (!eEraseAtt)]; dsimp only
    rw [execInstrsAppend, execI32OrBool mod fuel _ (ePreserve && tLedgerProv && !eEraseAtt)]; dsimp only
    exact execBoolToI64 mod fuel r0 1 0 [] ls mem (ltU64 1 rfl) u64ModPos
  have p1 : execInstrs mod fuel { stack := [.i64 (cond r0 1 0)], locals := ls, mem := mem }
      (wasmTestBit64 1 7 ++ wasmTestBit64 0 3 ++ [.i32And] ++ wasmTestBit64 1 4 ++ [.i32Eqz, .i32And] ++
       wasmTestBit64 0 1 ++ wasmTestBit64 0 5 ++ [.i32Or] ++ wasmTestBit64 0 3 ++ [.i32Eqz, .i32And] ++
       wasmTestBit64 1 4 ++ wasmTestBit64 1 8 ++ [.i32Or, .i32And, .i32Or,
         .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond r0 1 0 + cond r1 2 0)], locals := ls, mem := mem } := by
    repeat rw [execInstrsAppend]
    rw [execTestBit64 mod fuel 1 7 _ e rfl he (lt64 7 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 3 _ t rfl ht (lt64 3 rfl)]; dsimp only
    rw [execI32AndBool mod fuel eDiscard tTrial]; dsimp only
    rw [execTestBit64 mod fuel 1 4 _ e rfl he (lt64 4 rfl)]; dsimp only
    rw [execI32EqzAndBool mod fuel (eDiscard && tTrial) ePersist]; dsimp only
    rw [execTestBit64 mod fuel 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 0 5 _ t rfl ht (lt64 5 rfl)]; dsimp only
    rw [execI32OrBool mod fuel tLedger (bitAt t 5)]; dsimp only
    rw [execTestBit64 mod fuel 0 3 _ t rfl ht (lt64 3 rfl)]; dsimp only
    rw [execI32EqzAndBool mod fuel tGovLedger tTrial]; dsimp only
    rw [execTestBit64 mod fuel 1 4 _ e rfl he (lt64 4 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 8 _ e rfl he (lt64 8 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Or] ++ ([.i32And] ++ ([.i32Or] ++ ([.ifElse (.val .i64) [.i64Const 2] [.i64Const 0]] ++ [.i64Add])))) = _
    rw [execInstrsAppend, execI32OrBool mod fuel ePersist ePreserve]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (tGovLedger && !tTrial) ePresPers]; dsimp only
    rw [execInstrsAppend, execI32OrBool mod fuel (eDiscard && tTrial && !ePersist) (tGovLedger && !tTrial && ePresPers)]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel r1 2 0 [.i64 (cond r0 1 0)] ls mem (ltU64 2 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel (cond r0 1 0) (cond r1 2 0) [] ls mem hr0Lt hr1Lt h01Lt
  have p2 : execInstrs mod fuel { stack := [.i64 (cond r0 1 0 + cond r1 2 0)], locals := ls, mem := mem }
      (wasmTestBit64 0 4 ++ wasmTestBit64 1 6 ++ [.i32And] ++ wasmTestBit64 1 5 ++ [.i32Eqz, .i32And,
         .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond r0 1 0 + cond r1 2 0 + cond r2 4 0)], locals := ls, mem := mem } := by
    repeat rw [execInstrsAppend]
    rw [execTestBit64 mod fuel 0 4 _ t rfl ht (lt64 4 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 6 _ e rfl he (lt64 6 rfl)]; dsimp only
    rw [execI32AndBool mod fuel tOldAim eRetire]; dsimp only
    rw [execTestBit64 mod fuel 1 5 _ e rfl he (lt64 5 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Eqz, .i32And] ++ ([.ifElse (.val .i64) [.i64Const 4] [.i64Const 0]] ++ [.i64Add])) = _
    rw [execInstrsAppend, execI32EqzAndBool mod fuel (tOldAim && eRetire) eStale]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel r2 4 0 _ ls mem (ltU64 4 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel (cond r0 1 0 + cond r1 2 0) (cond r2 4 0) [] ls mem h01Lt hr2Lt h012Lt
  have p3 : execInstrs mod fuel { stack := [.i64 (cond r0 1 0 + cond r1 2 0 + cond r2 4 0)], locals := ls, mem := mem }
      (wasmTestBit64 0 2 ++ wasmTestBit64 1 8 ++ [.i32And] ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32Eqz, .i32And] ++
       [.localGet 2, .i64Const 0, .i64GtU] ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 3 ++ [.i32Or, .i32Eqz, .i32And, .i32Or,
         .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add]) =
      .normal { stack := [.i64 (cond r0 1 0 + cond r1 2 0 + cond r2 4 0 + cond r3 8 0)], locals := ls, mem := mem } := by
    repeat rw [execInstrsAppend]
    rw [execTestBit64 mod fuel 0 2 _ t rfl ht (lt64 2 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 8 _ e rfl he (lt64 8 rfl)]; dsimp only
    rw [execI32AndBool mod fuel tProv ePreserve]; dsimp only
    rw [execTestBit64 mod fuel 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 3 _ e rfl he (lt64 3 rfl)]; dsimp only
    rw [execI32OrEqzAndBool mod fuel (tProv && ePreserve) (bitAt e 1) (bitAt e 3)]; dsimp only
    rw [execLocalGtZero mod fuel 2 _ negQ rfl hnq]; dsimp only
    rw [execTestBit64 mod fuel 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
    rw [execTestBit64 mod fuel 1 3 _ e rfl he (lt64 3 rfl)]; dsimp only
    change execInstrs mod fuel _ ([.i32Or] ++ ([.i32Eqz] ++ ([.i32And] ++ ([.i32Or] ++
      ([.ifElse (.val .i64) [.i64Const 8] [.i64Const 0]] ++ [.i64Add]))))) = _
    rw [execInstrsAppend, execI32OrBool mod fuel (bitAt e 1) (bitAt e 3)]; dsimp only
    rw [execInstrsAppend, execI32EqzBool mod fuel eSeverErase]; dsimp only
    rw [execInstrsAppend, execI32AndBool mod fuel (Nat.blt 0 negQ) (!eSeverErase)]; dsimp only
    rw [execInstrsAppend, execI32OrBool mod fuel _ (Nat.blt 0 negQ && !eSeverErase)]; dsimp only
    rw [execInstrsAppend, execBoolToI64 mod fuel r3 8 0 _ ls mem (ltU64 8 rfl) u64ModPos]; dsimp only
    exact execI64Add mod fuel _ (cond r3 8 0) [] ls mem h012Lt hr3Lt hAllLt
  unfold wasmClauseRefutedMaskBody
  rw [execInstrsAppend, execInstrsAppend, execInstrsAppend]
  rw [p0]; dsimp only
  rw [p1]; dsimp only
  rw [p2]; dsimp only
  exact p3

/-! ### (7) `eval_clause_verdict` (ID 7, idx 6) -/

-- params: 0=t, 1=e, 2=tainted, 3=rev, 4=negQ, 5=am; locals: 6=ag, 7=hm
def wasmEvalClauseVerdictBody : List WInstr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 5, .call fnIdxEvalAirgapCut, .localTee 6,
   .i64Const 2, .i64Eq, .ifElse (.val .i64) [.i64Const 2] (
     wasmTestBit64 1 0 ++ [.ifElse (.val .i64) [.i64Const 2] (
       [.localGet 0, .localGet 1, .localGet 4, .call fnIdxClauseHitMask, .localSet 7] ++
       wasmTestBit64 7 0 ++ [.ifElse (.val .i64) [.i64Const 2] (
         [.localGet 5, .i64Const 0, .i64GtU, .localGet 6, .i64Const 0, .i64GtU, .i32And,
          .ifElse (.val .i64) [.i64Const 2] (
            [.localGet 5, .i64Const 0, .i64GtU] ++
            wasmTestBit64 7 1 ++ wasmTestBit64 7 2 ++ [.i32Or] ++ wasmTestBit64 7 3 ++ [.i32Or, .i32And,
            .ifElse (.val .i64) [.i64Const 2] (
              [.localGet 5, .i64Const 0, .i64GtU, .ifElse (.val .i64) [.i64Const 1] (
                [.localGet 6, .i64Const 1, .i64Eq] ++
                wasmTestBit64 7 1 ++ wasmTestBit64 7 2 ++ [.i32Or] ++ wasmTestBit64 7 3 ++ [.i32Or, .i32Or,
                .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])])])])])])]

def fnEvalClauseVerdict : WFunc :=
  { typeIdx := 5, locals := [.i64, .i64], body := wasmEvalClauseVerdictBody }

theorem execEvalClauseVerdictBody (mod : WModule) (fuel : Nat)
    (hFn0 : listGetOpt mod.funcs fnIdxDominantTarget = some fnDominantTarget)
    (hFn1 : listGetOpt mod.funcs fnIdxDominantEffect = some fnDominantEffect)
    (hFn3 : listGetOpt mod.funcs fnIdxEvalAirgapCut = some fnEvalAirgapCut)
    (hFn4 : listGetOpt mod.funcs fnIdxClauseHitMask = some fnClauseHitMask)
    (hTy0 : listGetOpt mod.types 0 = some tyI64_1)
    (hTy2 : listGetOpt mod.types 2 = some tyI64_3)
    (hTy4 : listGetOpt mod.types 4 = some tyI64_5)
    (t e tainted rev negQ am : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod)
    (hnq : negQ < u64Mod) (ham : am < u64Mod) (mem : WMem) :
    ∃ lsFinal : List WVal,
      execInstrs mod (fuel + 2)
        { stack := [], locals := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 negQ, .i64 am, .i64 0, .i64 0], mem := mem }
        wasmEvalClauseVerdictBody =
        .normal { stack := [.i64 (evalClauseVerdict t e tainted rev negQ am)], locals := lsFinal, mem := mem } := by
  let ag := evalAirgapCut t e tainted rev am
  let hm := clauseHitMask t e negQ
  have hAgLt : ag < u64Mod := Nat.lt_of_le_of_lt (evalAirgapCut_le_2 t e tainted rev am) (ltU64 2 rfl)
  have hHmLt : hm < u64Mod := by
    unfold hm clauseHitMask
    exact pack4LtU64 _ _ _ _
  let ls0 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 negQ, .i64 am, .i64 0, .i64 0]
  let ls1 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 negQ, .i64 am, .i64 ag, .i64 0]
  let ls2 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 negQ, .i64 am, .i64 ag, .i64 hm]
  have hCallAg : execInstrs mod (fuel + 2) { stack := [.i64 am, .i64 rev, .i64 tainted, .i64 e, .i64 t], locals := ls0, mem := mem }
      [.call fnIdxEvalAirgapCut] = .normal { stack := [.i64 ag], locals := ls0, mem := mem } :=
    modOkCall5_2loc hFn3 hTy4 rfl rfl rfl (fuel + 1) t e tainted rev am [] ls0 mem ag
      (fun m0 => ⟨_, execEvalAirgapCutBody mod fuel hFn0 hFn1 hTy0 t e tainted rev am ht he htain hrev ham m0⟩)
  have hCallHm : execInstrs mod (fuel + 2) { stack := [.i64 negQ, .i64 e, .i64 t], locals := ls1, mem := mem }
      [.call fnIdxClauseHitMask] = .normal { stack := [.i64 hm], locals := ls1, mem := mem } :=
    modOkCall3 hFn4 hTy2 rfl rfl rfl (fuel + 1) t e negQ [] ls1 mem hm
      (execClauseHitMaskBody mod (fuel + 1) t e negQ ht he hnq)
  let secHits := bitAt hm 1 || bitAt hm 2 || bitAt hm 3
  let t4 : List WInstr := [.localGet 6, .i64Const 1, .i64Eq] ++ wasmTestBit64 7 1 ++ wasmTestBit64 7 2 ++ [.i32Or] ++
    wasmTestBit64 7 3 ++ [.i32Or, .i32Or, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]
  let t3 : List WInstr := [.localGet 5, .i64Const 0, .i64GtU, .ifElse (.val .i64) [.i64Const 1] t4]
  let t2 : List WInstr := [.localGet 5, .i64Const 0, .i64GtU] ++ wasmTestBit64 7 1 ++ wasmTestBit64 7 2 ++ [.i32Or] ++
    wasmTestBit64 7 3 ++ [.i32Or, .i32And, .ifElse (.val .i64) [.i64Const 2] t3]
  let t1 : List WInstr := [.localGet 5, .i64Const 0, .i64GtU, .localGet 6, .i64Const 0, .i64GtU, .i32And,
    .ifElse (.val .i64) [.i64Const 2] t2]
  let t0 : List WInstr := wasmTestBit64 7 0 ++ [.ifElse (.val .i64) [.i64Const 2] t1]
  have hTail : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem } t0 =
      .normal
        { stack := [.i64 (cond (bitAt hm 0) 2 (cond (Nat.blt 0 am && Nat.blt 0 ag) 2
            (cond (Nat.blt 0 am && secHits) 2 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0)))))],
          locals := ls2, mem := mem } := by
    have b4 : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem } t4 =
        .normal { stack := [.i64 (cond (natEq ag 1 || secHits) 1 0)], locals := ls2, mem := mem } := by
      unfold t4
      repeat rw [execInstrsAppend]
      rw [execLocalEqConst mod (fuel + 2) 6 1 _ ag rfl hAgLt (ltU64 1 rfl)]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 1 _ hm rfl hHmLt (lt64 1 rfl)]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 2 _ hm rfl hHmLt (lt64 2 rfl)]; dsimp only
      rw [execI32OrBool mod (fuel + 2) (bitAt hm 1) (bitAt hm 2)]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 3 _ hm rfl hHmLt (lt64 3 rfl)]; dsimp only
      change execInstrs mod (fuel + 2) _ ([.i32Or, .i32Or] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) = _
      rw [execInstrsAppend, execI32OrOrBool mod (fuel + 2) (natEq ag 1) (bitAt hm 1 || bitAt hm 2) (bitAt hm 3)]; dsimp only
      exact execBoolToI64 mod (fuel + 2) _ 1 0 [] ls2 mem (ltU64 1 rfl) u64ModPos
    have b3 : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem } t3 =
        .normal { stack := [.i64 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0))], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem }
          ([.localGet 5, .i64Const 0, .i64GtU] ++ [.ifElse (.val .i64) [.i64Const 1] t4]) = _
      rw [execInstrsAppend, execLocalGtZero mod (fuel + 2) 5 _ am rfl ham]; dsimp only
      exact execIfElseNormalValI64 mod (fuel + 2) (Nat.blt 0 am) [] ls2 mem [.i64Const 1] t4 1 _
        (execI64Const mod (fuel + 2) 1 _ (ltU64 1 rfl)) b4
    have b2 : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem } t2 =
        .normal { stack := [.i64 (cond (Nat.blt 0 am && secHits) 2 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0)))], locals := ls2, mem := mem } := by
      unfold t2
      repeat rw [execInstrsAppend]
      rw [execLocalGtZero mod (fuel + 2) 5 _ am rfl ham]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 1 _ hm rfl hHmLt (lt64 1 rfl)]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 2 _ hm rfl hHmLt (lt64 2 rfl)]; dsimp only
      rw [execI32OrBool mod (fuel + 2) (bitAt hm 1) (bitAt hm 2)]; dsimp only
      rw [execTestBit64 mod (fuel + 2) 7 3 _ hm rfl hHmLt (lt64 3 rfl)]; dsimp only
      change execInstrs mod (fuel + 2) _ ([.i32Or, .i32And] ++ [.ifElse (.val .i64) [.i64Const 2] t3]) = _
      rw [execInstrsAppend, execI32OrAndBool mod (fuel + 2) (Nat.blt 0 am) (bitAt hm 1 || bitAt hm 2) (bitAt hm 3)]; dsimp only
      exact execIfElseNormalValI64 mod (fuel + 2) _ [] ls2 mem [.i64Const 2] t3 2 _
        (execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)) b3
    have b1 : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem } t1 =
        .normal { stack := [.i64 (cond (Nat.blt 0 am && Nat.blt 0 ag) 2 (cond (Nat.blt 0 am && secHits) 2 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0))))], locals := ls2, mem := mem } := by
      change execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem }
          ([.localGet 5, .i64Const 0, .i64GtU, .localGet 6, .i64Const 0, .i64GtU, .i32And] ++
           [.ifElse (.val .i64) [.i64Const 2] t2]) = _
      rw [execInstrsAppend]
      have hCond : execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem }
          [.localGet 5, .i64Const 0, .i64GtU, .localGet 6, .i64Const 0, .i64GtU, .i32And] =
          .normal { stack := [.i32 (cond (Nat.blt 0 am && Nat.blt 0 ag) 1 0)], locals := ls2, mem := mem } := by
        change execInstrs mod (fuel + 2) { stack := [], locals := ls2, mem := mem }
            ([.localGet 5, .i64Const 0, .i64GtU] ++ ([.localGet 6, .i64Const 0, .i64GtU] ++ [.i32And])) = _
        rw [execInstrsAppend, execLocalGtZero mod (fuel + 2) 5 _ am rfl ham]; dsimp only
        rw [execInstrsAppend, execLocalGtZero mod (fuel + 2) 6 _ ag rfl hAgLt]; dsimp only
        exact execI32AndBool mod (fuel + 2) (Nat.blt 0 am) (Nat.blt 0 ag) [] ls2 mem
      rw [hCond]; dsimp only
      exact execIfElseNormalValI64 mod (fuel + 2) _ [] ls2 mem [.i64Const 2] t2 2 _
        (execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)) b2
    rw [execInstrsAppend, execTestBit64 mod (fuel + 2) 7 0 _ hm rfl hHmLt (lt64 0 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod (fuel + 2) (bitAt hm 0) [] ls2 mem [.i64Const 2] t1 2 _
      (execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)) b1
  have hPrep : execInstrs mod (fuel + 2) { stack := [], locals := ls0, mem := mem }
      [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 5, .call fnIdxEvalAirgapCut, .localTee 6,
       .i64Const 2, .i64Eq] =
      .normal { stack := [.i32 (cond (natEq ag 2) 1 0)], locals := ls1, mem := mem } := by
    change execInstrs mod (fuel + 2) { stack := [], locals := ls0, mem := mem }
        ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.localGet 3] ++ ([.localGet 5] ++
          ([.call fnIdxEvalAirgapCut] ++ ([.localTee 6] ++ ([.i64Const 2] ++ [.i64Eq])))))))) = _
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 3 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 5 _ rfl]; dsimp only
    rw [execInstrsAppend, hCallAg]; dsimp only
    rw [execInstrsAppend, execLocalTee mod (fuel + 2) 6 (.i64 ag) [] ls0 ls1 mem rfl]; dsimp only
    rw [execInstrsAppend, execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)]; dsimp only
    exact execI64Eq mod (fuel + 2) ag 2 [] ls1 mem hAgLt (ltU64 2 rfl)
  have hCallHmSeq : execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem }
      ([.localGet 0, .localGet 1, .localGet 4, .call fnIdxClauseHitMask, .localSet 7] ++ t0) =
      .normal
        { stack := [.i64 (cond (bitAt hm 0) 2 (cond (Nat.blt 0 am && Nat.blt 0 ag) 2
            (cond (Nat.blt 0 am && secHits) 2 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0)))))],
          locals := ls2, mem := mem } := by
    change execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem }
        ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 4] ++ ([.call fnIdxClauseHitMask] ++ ([.localSet 7] ++ t0))))) = _
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod (fuel + 2) 4 _ rfl]; dsimp only
    rw [execInstrsAppend, hCallHm]; dsimp only
    rw [execInstrsAppend, execLocalSet mod (fuel + 2) 7 (.i64 hm) [] ls1 ls2 mem rfl]; dsimp only
    exact hTail
  let elseBody1 : List WInstr := wasmTestBit64 1 0 ++ [.ifElse (.val .i64) [.i64Const 2]
    ([.localGet 0, .localGet 1, .localGet 4, .call fnIdxClauseHitMask, .localSet 7] ++ t0)]
  refine ⟨cond (natEq ag 2) ls1 (cond (bitAt e 0) ls1 ls2), ?_⟩
  unfold wasmEvalClauseVerdictBody evalClauseVerdict
  change execInstrs mod (fuel + 2) { stack := [], locals := ls0, mem := mem }
      ([.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 5, .call fnIdxEvalAirgapCut, .localTee 6,
        .i64Const 2, .i64Eq] ++ [.ifElse (.val .i64) [.i64Const 2] elseBody1]) = _
  rw [execInstrsAppend, hPrep]; dsimp only
  cases hAg2 : natEq ag 2 with
  | true =>
    exact execIfElseBoolNormalValI64 mod (fuel + 2) true [] ls1 mem [.i64Const 2] elseBody1 2 0
      (fun _ => execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)) (fun h => by cases h)
  | false =>
    cases hEff0 : bitAt e 0 with
    | true =>
      have hElseTrue : execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem } elseBody1 =
          .normal { stack := [.i64 2], locals := ls1, mem := mem } := by
        change execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem }
            (wasmTestBit64 1 0 ++ [.ifElse (.val .i64) [.i64Const 2]
              ([.localGet 0, .localGet 1, .localGet 4, .call fnIdxClauseHitMask, .localSet 7] ++ t0)]) = _
        rw [execInstrsAppend, execTestBit64 mod (fuel + 2) 1 0 _ e rfl he (lt64 0 rfl)]; dsimp only
        rw [hEff0]
        exact execIfElseBoolNormalValI64 mod (fuel + 2) true [] ls1 mem [.i64Const 2] _ 2 0
          (fun _ => execI64Const mod (fuel + 2) 2 _ (ltU64 2 rfl)) (fun h => by cases h)
      exact execIfElseBoolNormalValI64 mod (fuel + 2) false [] ls1 mem [.i64Const 2] elseBody1 2 2
        (fun h => by cases h) (fun _ => hElseTrue)
    | false =>
      have hElseFalse : execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem } elseBody1 =
          .normal
            { stack := [.i64 (cond (bitAt hm 0) 2 (cond (Nat.blt 0 am && Nat.blt 0 ag) 2
                (cond (Nat.blt 0 am && secHits) 2 (cond (Nat.blt 0 am) 1 (cond (natEq ag 1 || secHits) 1 0)))))],
              locals := ls2, mem := mem } := by
        change execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem }
            (wasmTestBit64 1 0 ++ [.ifElse (.val .i64) [.i64Const 2]
              ([.localGet 0, .localGet 1, .localGet 4, .call fnIdxClauseHitMask, .localSet 7] ++ t0)]) = _
        rw [execInstrsAppend, execTestBit64 mod (fuel + 2) 1 0 _ e rfl he (lt64 0 rfl)]; dsimp only
        rw [hEff0]
        exact execIfElseBoolDiffLocalsValI64 mod (fuel + 2) false [] ls1 ls1 ls2 mem [.i64Const 2] _ 2 _
          (fun h => by cases h) (fun _ => hCallHmSeq)
      exact execIfElseBoolDiffLocalsValI64 mod (fuel + 2) false [] ls1 ls1 ls2 mem [.i64Const 2] elseBody1 2 _
        (fun h => by cases h) (fun _ => hElseFalse)

/-! ### (8)-(10) `combine_verdict`, `combine_airgap`, `combine_mask` (IDs 8..10, idxs 7..9) -/

def wasmCombineSeverityBody : List WInstr :=
  [.localGet 0, .i64Const 2, .i64Eq, .localGet 1, .i64Const 2, .i64Eq, .i32Or,
   .ifElse (.val .i64) [.i64Const 2] (
     [.localGet 0, .i64Const 1, .i64Eq, .localGet 1, .i64Const 1, .i64Eq, .i32Or,
      .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])]

def fnCombineVerdict : WFunc := { typeIdx := 1, locals := [], body := wasmCombineSeverityBody }
def fnCombineAirgap : WFunc := { typeIdx := 1, locals := [], body := wasmCombineSeverityBody }
def fnCombineMask : WFunc := { typeIdx := 1, locals := [], body := [.localGet 0, .localGet 1, .i64Or] }

theorem execCombineSeverityBody (mod : WModule) (fuel : Nat) (a b : Nat)
    (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 b], mem := mem } wasmCombineSeverityBody =
      .normal { stack := [.i64 (combineVerdictCode a b)], locals := [.i64 a, .i64 b], mem := mem } := by
  let ls : List WVal := [.i64 a, .i64 b]
  let hInnerInstrs : List WInstr := [.localGet 0, .i64Const 1, .i64Eq, .localGet 1, .i64Const 1, .i64Eq, .i32Or,
       .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]
  have hInner : execInstrs mod fuel { stack := [], locals := ls, mem := mem } hInnerInstrs =
      .normal { stack := [.i64 (cond (natEq a 1 || natEq b 1) 1 0)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        (([.localGet 0, .i64Const 1, .i64Eq] ++ ([.localGet 1, .i64Const 1, .i64Eq] ++ [.i32Or])) ++
         [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) = _
    rw [execInstrsAppend]
    rw [execInstrsAppend, execLocalEqConst mod fuel 0 1 _ a rfl ha (ltU64 1 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalEqConst mod fuel 1 1 _ b rfl hb (ltU64 1 rfl)]; dsimp only
    rw [execI32OrBool mod fuel (natEq a 1) (natEq b 1)]; dsimp only
    exact execBoolToI64 mod fuel (natEq a 1 || natEq b 1) 1 0 [] ls mem (ltU64 1 rfl) u64ModPos
  unfold wasmCombineSeverityBody combineVerdictCode
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 0, .i64Const 2, .i64Eq] ++ ([.localGet 1, .i64Const 2, .i64Eq] ++ [.i32Or])) ++
       [.ifElse (.val .i64) [.i64Const 2] hInnerInstrs]) = _
  rw [execInstrsAppend]
  rw [execInstrsAppend, execLocalEqConst mod fuel 0 2 _ a rfl ha (ltU64 2 rfl)]; dsimp only
  rw [execInstrsAppend, execLocalEqConst mod fuel 1 2 _ b rfl hb (ltU64 2 rfl)]; dsimp only
  rw [execI32OrBool mod fuel (natEq a 2) (natEq b 2)]; dsimp only
  exact execIfElseNormalValI64 mod fuel (natEq a 2 || natEq b 2) [] ls mem [.i64Const 2] hInnerInstrs 2 _
    (execI64Const mod fuel 2 _ (ltU64 2 rfl)) hInner

theorem execCombineMaskBody (mod : WModule) (fuel : Nat) (a b : Nat)
    (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 b], mem := mem } [.localGet 0, .localGet 1, .i64Or] =
      .normal { stack := [.i64 (combineMask a b)], locals := [.i64 a, .i64 b], mem := mem } := by
  change execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 b], mem := mem }
      ([.localGet 0] ++ ([.localGet 1] ++ [.i64Or])) = _
  rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
  exact execI64Or mod fuel a b [] [.i64 a, .i64 b] mem ha hb

/-! ### (11)-(12) `eval_proposal_abstain`, `combine_proposal_verdict` (IDs 11..12, idxs 10..11) -/

def wasmPropArm (bitIdx : Nat) : List WInstr :=
  wasmTestBit64 2 bitIdx ++ [.ifElse (.val .i64) [.i64Const 0] (
    wasmTestBit64 3 bitIdx ++ [.localGet 2, .i64Eqz, .i32And,
      .ifElse (.val .i64) [.i64Const 0] [.i64Const 1]])]

-- params: 0=mechCode, 1=lowConf, 2=thm, 3=trm
def wasmEvalProposalAbstainBody : List WInstr :=
  [.localGet 0, .i64Eqz, .localGet 1, .i64Const 0, .i64GtU, .i32Or,
   .ifElse (.val .i64) [.i64Const 0] (
     [.localGet 0, .i64Const 1, .i64Eq, .ifElse (.val .i64) (wasmPropArm 0) (
       [.localGet 0, .i64Const 2, .i64Eq, .ifElse (.val .i64) (wasmPropArm 1) (
         [.localGet 0, .i64Const 3, .i64Eq, .ifElse (.val .i64) (wasmPropArm 2) (
           [.localGet 0, .i64Const 4, .i64Eq, .ifElse (.val .i64) (wasmPropArm 3) [.i64Const 1]])])])])]

def fnEvalProposalAbstain : WFunc :=
  { typeIdx := 3, locals := [], body := wasmEvalProposalAbstainBody }

theorem execWasmPropArm (mod : WModule) (fuel bitIdx : Nat) (hBit : bitIdx < 64)
    (m lc thm trm : Nat) (hthm : thm < u64Mod) (htrm : trm < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem }
      (wasmPropArm bitIdx) =
      .normal { stack := [.i64 (cond (bitAt thm bitIdx) 0 (cond (bitAt trm bitIdx && natEq thm 0) 0 1))],
                locals := [.i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem } := by
  let ls : List WVal := [.i64 m, .i64 lc, .i64 thm, .i64 trm]
  have hInner : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (wasmTestBit64 3 bitIdx ++ [.localGet 2, .i64Eqz, .i32And,
        .ifElse (.val .i64) [.i64Const 0] [.i64Const 1]]) =
      .normal { stack := [.i64 (cond (bitAt trm bitIdx && natEq thm 0) 0 1)], locals := ls, mem := mem } := by
    rw [execInstrsAppend (ys := [.localGet 2, .i64Eqz, .i32And, .ifElse _ _ _])]
    rw [execTestBit64 mod fuel 3 bitIdx _ trm rfl htrm hBit]; dsimp only
    change execInstrs mod fuel _ (([.localGet 2, .i64Eqz] ++ [.i32And]) ++ [.ifElse (.val .i64) [.i64Const 0] [.i64Const 1]]) = _
    rw [execInstrsAppend]
    rw [execInstrsAppend, execLocalEqZero mod fuel 2 _ thm rfl hthm]; dsimp only
    rw [execI32AndBool mod fuel (bitAt trm bitIdx) (natEq thm 0)]; dsimp only
    exact execBoolToI64 mod fuel (bitAt trm bitIdx && natEq thm 0) 0 1 [] ls mem u64ModPos (ltU64 1 rfl)
  unfold wasmPropArm
  rw [execInstrsAppend, execTestBit64 mod fuel 2 bitIdx _ thm rfl hthm hBit]; dsimp only
  exact execIfElseNormalValI64 mod fuel (bitAt thm bitIdx) [] ls mem [.i64Const 0] _ 0 _
    (execI64Const mod fuel 0 _ u64ModPos) hInner

theorem execEvalProposalAbstainBody (mod : WModule) (fuel : Nat) (m lc thm trm : Nat)
    (hm : m < u64Mod) (hlc : lc < u64Mod) (hthm : thm < u64Mod) (htrm : trm < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem }
      wasmEvalProposalAbstainBody =
      .normal { stack := [.i64 (evalProposalAbstain m lc thm trm)],
                locals := [.i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem } := by
  let ls : List WVal := [.i64 m, .i64 lc, .i64 thm, .i64 trm]
  have h1Lt : (1 : Nat) < u64Mod := ltU64 1 rfl
  let p4 : List WInstr := [.localGet 0, .i64Const 4, .i64Eq, .ifElse (.val .i64) (wasmPropArm 3) [.i64Const 1]]
  let p3 : List WInstr := [.localGet 0, .i64Const 3, .i64Eq, .ifElse (.val .i64) (wasmPropArm 2) p4]
  let p2 : List WInstr := [.localGet 0, .i64Const 2, .i64Eq, .ifElse (.val .i64) (wasmPropArm 1) p3]
  let p1 : List WInstr := [.localGet 0, .i64Const 1, .i64Eq, .ifElse (.val .i64) (wasmPropArm 0) p2]
  have a4 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } p4 =
      .normal { stack := [.i64 (cond (natEq m 4)
        (cond (bitAt thm 3) 0 (cond (bitAt trm 3 && natEq thm 0) 0 1)) 1)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 4, .i64Eq] ++ [.ifElse (.val .i64) (wasmPropArm 3) [.i64Const 1]]) = _
    rw [execInstrsAppend, execLocalEqConst mod fuel 0 4 _ m rfl hm (ltU64 4 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (natEq m 4) [] ls mem (wasmPropArm 3) [.i64Const 1] _ 1
      (execWasmPropArm mod fuel 3 (lt64 3 rfl) m lc thm trm hthm htrm mem)
      (execI64Const mod fuel 1 _ h1Lt)
  have a3 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } p3 =
      .normal { stack := [.i64 (cond (natEq m 3)
        (cond (bitAt thm 2) 0 (cond (bitAt trm 2 && natEq thm 0) 0 1))
        (cond (natEq m 4) (cond (bitAt thm 3) 0 (cond (bitAt trm 3 && natEq thm 0) 0 1)) 1))], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 3, .i64Eq] ++ [.ifElse (.val .i64) (wasmPropArm 2) p4]) = _
    rw [execInstrsAppend, execLocalEqConst mod fuel 0 3 _ m rfl hm (ltU64 3 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (natEq m 3) [] ls mem (wasmPropArm 2) p4 _ _
      (execWasmPropArm mod fuel 2 (lt64 2 rfl) m lc thm trm hthm htrm mem) a4
  have a2 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } p2 =
      .normal { stack := [.i64 (cond (natEq m 2)
        (cond (bitAt thm 1) 0 (cond (bitAt trm 1 && natEq thm 0) 0 1))
        (cond (natEq m 3) (cond (bitAt thm 2) 0 (cond (bitAt trm 2 && natEq thm 0) 0 1))
          (cond (natEq m 4) (cond (bitAt thm 3) 0 (cond (bitAt trm 3 && natEq thm 0) 0 1)) 1)))], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 2, .i64Eq] ++ [.ifElse (.val .i64) (wasmPropArm 1) p3]) = _
    rw [execInstrsAppend, execLocalEqConst mod fuel 0 2 _ m rfl hm (ltU64 2 rfl)]; dsimp only
    exact execIfElseNormalValI64 mod fuel (natEq m 2) [] ls mem (wasmPropArm 1) p3 _ _
      (execWasmPropArm mod fuel 1 (lt64 1 rfl) m lc thm trm hthm htrm mem) a3
  have a1 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } p1 =
      .normal { stack := [.i64 (cond (natEq m 1)
        (cond (bitAt thm 0) 0 (cond (bitAt trm 0 && natEq thm 0) 0 1))
        (cond (natEq m 2) (cond (bitAt thm 1) 0 (cond (bitAt trm 1 && natEq thm 0) 0 1))
          (cond (natEq m 3) (cond (bitAt thm 2) 0 (cond (bitAt trm 2 && natEq thm 0) 0 1))
            (cond (natEq m 4) (cond (bitAt thm 3) 0 (cond (bitAt trm 3 && natEq thm 0) 0 1)) 1))))], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 1, .i64Eq] ++ [.ifElse (.val .i64) (wasmPropArm 0) p2]) = _
    rw [execInstrsAppend, execLocalEqConst mod fuel 0 1 _ m rfl hm h1Lt]; dsimp only
    exact execIfElseNormalValI64 mod fuel (natEq m 1) [] ls mem (wasmPropArm 0) p2 _ _
      (execWasmPropArm mod fuel 0 (lt64 0 rfl) m lc thm trm hthm htrm mem) a2
  unfold wasmEvalProposalAbstainBody evalProposalAbstain
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 0, .i64Eqz] ++ ([.localGet 1, .i64Const 0, .i64GtU] ++ [.i32Or])) ++
       [.ifElse (.val .i64) [.i64Const 0] p1]) = _
  rw [execInstrsAppend]
  rw [execInstrsAppend, execLocalEqZero mod fuel 0 _ m rfl hm]; dsimp only
  rw [execInstrsAppend, execLocalGtZero mod fuel 1 _ lc rfl hlc]; dsimp only
  rw [execI32OrBool mod fuel (natEq m 0) (Nat.blt 0 lc)]; dsimp only
  exact execIfElseNormalValI64 mod fuel (natEq m 0 || Nat.blt 0 lc) [] ls mem [.i64Const 0] p1 0 _
    (execI64Const mod fuel 0 _ u64ModPos) a1

-- params: 0=curVerdict, 1=mechCode, 2=lowConf, 3=thm, 4=trm
def wasmCombineProposalVerdictBody : List WInstr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
   .call fnIdxEvalProposalAbstain, .call fnIdxCombineVerdict]

def fnCombineProposalVerdict : WFunc :=
  { typeIdx := 4, locals := [], body := wasmCombineProposalVerdictBody }

theorem execCombineProposalVerdictBody (mod : WModule) (fuel : Nat)
    (hFn7 : listGetOpt mod.funcs fnIdxCombineVerdict = some fnCombineVerdict)
    (hFn10 : listGetOpt mod.funcs fnIdxEvalProposalAbstain = some fnEvalProposalAbstain)
    (hTy1 : listGetOpt mod.types 1 = some tyI64_2)
    (hTy3 : listGetOpt mod.types 3 = some tyI64_4)
    (cv m lc thm trm : Nat)
    (hcv : cv < u64Mod) (hm : m < u64Mod) (hlc : lc < u64Mod) (hthm : thm < u64Mod) (htrm : trm < u64Mod)
    (mem : WMem) :
    execInstrs mod (fuel + 1) { stack := [], locals := [.i64 cv, .i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem }
      wasmCombineProposalVerdictBody =
      .normal { stack := [.i64 (combineProposalVerdict cv m lc thm trm)],
                locals := [.i64 cv, .i64 m, .i64 lc, .i64 thm, .i64 trm], mem := mem } := by
  let ls : List WVal := [.i64 cv, .i64 m, .i64 lc, .i64 thm, .i64 trm]
  let ab := evalProposalAbstain m lc thm trm
  have hAbLt : ab < u64Mod := Nat.lt_of_le_of_lt (evalProposalAbstain_le_1 m lc thm trm) (ltU64 1 rfl)
  have hCall10 : execInstrs mod (fuel + 1) { stack := [.i64 trm, .i64 thm, .i64 lc, .i64 m, .i64 cv], locals := ls, mem := mem }
      [.call fnIdxEvalProposalAbstain] = .normal { stack := [.i64 ab, .i64 cv], locals := ls, mem := mem } :=
    modOkCall4 hFn10 hTy3 rfl rfl rfl fuel m lc thm trm [.i64 cv] ls mem ab
      (execEvalProposalAbstainBody mod fuel m lc thm trm hm hlc hthm htrm)
  have hCall7 : execInstrs mod (fuel + 1) { stack := [.i64 ab, .i64 cv], locals := ls, mem := mem }
      [.call fnIdxCombineVerdict] = .normal { stack := [.i64 (combineVerdictCode cv ab)], locals := ls, mem := mem } :=
    modOkCall2 hFn7 hTy1 rfl rfl rfl fuel cv ab [] ls mem (combineVerdictCode cv ab)
      (execCombineSeverityBody mod fuel cv ab hcv hAbLt)
  unfold wasmCombineProposalVerdictBody combineProposalVerdict
  change execInstrs mod (fuel + 1) { stack := [], locals := ls, mem := mem }
      ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.localGet 3] ++ ([.localGet 4] ++
       ([.call fnIdxEvalProposalAbstain] ++ [.call fnIdxCombineVerdict])))))) = _
  rw [execInstrsAppend, execLocalGet mod (fuel + 1) 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 1) 1 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 1) 2 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 1) 3 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 1) 4 _ rfl]; dsimp only
  rw [execInstrsAppend, hCall10]; dsimp only
  exact hCall7

/-! ### (13) `clause_edge_mask` (ID 13, idx 12) -/

-- params: 0=t, 1=e, 2=tainted, 3=rev, 4=am; local 5=ag
def wasmClauseEdgeMaskBody : List WInstr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
   .call fnIdxEvalAirgapCut, .localSet 5,
   .localGet 2, .i64Const 0, .i64GtU, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0],
   .localGet 5, .i64Const 2, .i64Eq, .ifElse (.val .i64) [.i64Const 2] [.i64Const 0], .i64Add,
   .localGet 5, .i64Const 1, .i64Eq, .ifElse (.val .i64) [.i64Const 4] [.i64Const 0], .i64Add] ++
  wasmTestBit64 0 1 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32And] ++
  wasmTestBit64 1 0 ++ [.i32Or, .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add]

def fnClauseEdgeMask : WFunc :=
  { typeIdx := 4, locals := [.i64], body := wasmClauseEdgeMaskBody }

theorem execClauseEdgeMaskBody (mod : WModule) (fuel : Nat)
    (hFn0 : listGetOpt mod.funcs fnIdxDominantTarget = some fnDominantTarget)
    (hFn1 : listGetOpt mod.funcs fnIdxDominantEffect = some fnDominantEffect)
    (hFn3 : listGetOpt mod.funcs fnIdxEvalAirgapCut = some fnEvalAirgapCut)
    (hTy0 : listGetOpt mod.types 0 = some tyI64_1)
    (hTy4 : listGetOpt mod.types 4 = some tyI64_5)
    (t e tainted rev am : Nat)
    (ht : t < u64Mod) (he : e < u64Mod) (htain : tainted < u64Mod) (hrev : rev < u64Mod) (ham : am < u64Mod)
    (mem : WMem) :
    execInstrs mod (fuel + 2)
        { stack := [], locals := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 0], mem := mem }
        wasmClauseEdgeMaskBody =
      .normal { stack := [.i64 (clauseEdgeMask t e tainted rev am)],
                locals := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 (evalAirgapCut t e tainted rev am)],
                mem := mem } := by
  let ls0 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 0]
  let ag := evalAirgapCut t e tainted rev am
  let ls1 : List WVal := [.i64 t, .i64 e, .i64 tainted, .i64 rev, .i64 am, .i64 ag]
  have hAgLt : ag < u64Mod := Nat.lt_of_le_of_lt (evalAirgapCut_le_2 t e tainted rev am) (ltU64 2 rfl)
  let c0 := Nat.blt 0 tainted
  let c1 := natEq ag 2
  let c2 := natEq ag 1
  let c3 := (bitAt t 1 && (bitAt e 1 || bitAt e 2)) || bitAt e 0
  have h1Lt : (1 : Nat) < u64Mod := ltU64 1 rfl
  have h2Lt : (2 : Nat) < u64Mod := ltU64 2 rfl
  have h4Lt : (4 : Nat) < u64Mod := ltU64 4 rfl
  have h8Lt : (8 : Nat) < u64Mod := ltU64 8 rfl
  have hc0Lt : cond c0 1 0 < u64Mod := by cases c0 <;> first | exact u64ModPos | exact h1Lt
  have hc1Lt : cond c1 2 0 < u64Mod := by cases c1 <;> first | exact u64ModPos | exact h2Lt
  have hc2Lt : cond c2 4 0 < u64Mod := by cases c2 <;> first | exact u64ModPos | exact h4Lt
  have hc3Lt : cond c3 8 0 < u64Mod := by cases c3 <;> first | exact u64ModPos | exact h8Lt
  have h01Lt : cond c0 1 0 + cond c1 2 0 < u64Mod := by
    cases c0 <;> cases c1 <;> first | exact u64ModPos | exact h1Lt | exact h2Lt | exact (ltU64 3 rfl)
  have h012Lt : cond c0 1 0 + cond c1 2 0 + cond c2 4 0 < u64Mod := by
    cases c0 <;> cases c1 <;> cases c2 <;>
      first | exact u64ModPos | exact h1Lt | exact h2Lt | exact (ltU64 3 rfl)
            | exact h4Lt | exact (ltU64 5 rfl) | exact (ltU64 6 rfl) | exact (ltU64 7 rfl)
  have hAllLt : cond c0 1 0 + cond c1 2 0 + cond c2 4 0 + cond c3 8 0 < u64Mod := pack4LtU64 c0 c1 c2 c3
  have hCall3 : execInstrs mod (fuel + 2) { stack := [.i64 am, .i64 rev, .i64 tainted, .i64 e, .i64 t], locals := ls0, mem := mem }
      [.call fnIdxEvalAirgapCut] = .normal { stack := [.i64 ag], locals := ls0, mem := mem } :=
    modOkCall5_2loc hFn3 hTy4 rfl rfl rfl (fuel + 1) t e tainted rev am [] ls0 mem ag
      (fun m0 => ⟨_, execEvalAirgapCutBody mod fuel hFn0 hFn1 hTy0 t e tainted rev am ht he htain hrev ham m0⟩)
  unfold wasmClauseEdgeMaskBody clauseEdgeMask
  change execInstrs mod (fuel + 2) { stack := [], locals := ls0, mem := mem }
      ([.localGet 0] ++ ([.localGet 1] ++ ([.localGet 2] ++ ([.localGet 3] ++ ([.localGet 4] ++
        ([.call fnIdxEvalAirgapCut] ++ ([.localSet 5] ++
        ((([.localGet 2, .i64Const 0, .i64GtU] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) ++
          ([.localGet 5, .i64Const 2, .i64Eq] ++ [.ifElse (.val .i64) [.i64Const 2] [.i64Const 0]] ++ [.i64Add]) ++
          ([.localGet 5, .i64Const 1, .i64Eq] ++ [.ifElse (.val .i64) [.i64Const 4] [.i64Const 0]] ++ [.i64Add])) ++
         (wasmTestBit64 0 1 ++ wasmTestBit64 1 1 ++ wasmTestBit64 1 2 ++ [.i32Or, .i32And] ++
          wasmTestBit64 1 0 ++ [.i32Or, .ifElse (.val .i64) [.i64Const 8] [.i64Const 0], .i64Add]))))))))) = _
  rw [execInstrsAppend, execLocalGet mod (fuel + 2) 0 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 2) 1 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 2) 2 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 2) 3 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod (fuel + 2) 4 _ rfl]; dsimp only
  rw [execInstrsAppend, hCall3]; dsimp only
  rw [execInstrsAppend, execLocalSet mod (fuel + 2) 5 (.i64 ag) [] ls0 ls1 mem rfl]; dsimp only
  rw [execInstrsAppend]
  have hPart012 : execInstrs mod (fuel + 2) { stack := [], locals := ls1, mem := mem }
      (([.localGet 2, .i64Const 0, .i64GtU] ++ [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) ++
       ([.localGet 5, .i64Const 2, .i64Eq] ++ [.ifElse (.val .i64) [.i64Const 2] [.i64Const 0]] ++ [.i64Add]) ++
       ([.localGet 5, .i64Const 1, .i64Eq] ++ [.ifElse (.val .i64) [.i64Const 4] [.i64Const 0]] ++ [.i64Add])) =
      .normal { stack := [.i64 (cond c0 1 0 + cond c1 2 0 + cond c2 4 0)], locals := ls1, mem := mem } := by
    rw [execInstrsAppend, execInstrsAppend]
    rw [execInstrsAppend, execLocalGtZero mod (fuel + 2) 2 _ tainted rfl htain]; dsimp only
    rw [execBoolToI64 mod (fuel + 2) c0 1 0 [] ls1 mem h1Lt u64ModPos]; dsimp only
    rw [execInstrsAppend, execInstrsAppend, execLocalEqConst mod (fuel + 2) 5 2 _ ag rfl hAgLt h2Lt]; dsimp only
    rw [execBoolToI64 mod (fuel + 2) c1 2 0 _ ls1 mem h2Lt u64ModPos]; dsimp only
    rw [execI64Add mod (fuel + 2) (cond c0 1 0) (cond c1 2 0) [] ls1 mem hc0Lt hc1Lt h01Lt]; dsimp only
    rw [execInstrsAppend, execInstrsAppend, execLocalEqConst mod (fuel + 2) 5 1 _ ag rfl hAgLt h1Lt]; dsimp only
    rw [execBoolToI64 mod (fuel + 2) c2 4 0 _ ls1 mem h4Lt u64ModPos]; dsimp only
    exact execI64Add mod (fuel + 2) _ (cond c2 4 0) [] ls1 mem h01Lt hc2Lt h012Lt
  rw [hPart012]; dsimp only
  repeat rw [execInstrsAppend]
  rw [execTestBit64 mod (fuel + 2) 0 1 _ t rfl ht (lt64 1 rfl)]; dsimp only
  rw [execTestBit64 mod (fuel + 2) 1 1 _ e rfl he (lt64 1 rfl)]; dsimp only
  rw [execTestBit64 mod (fuel + 2) 1 2 _ e rfl he (lt64 2 rfl)]; dsimp only
  rw [execI32OrAndBool mod (fuel + 2) (bitAt t 1) (bitAt e 1) (bitAt e 2)]; dsimp only
  rw [execTestBit64 mod (fuel + 2) 1 0 _ e rfl he (lt64 0 rfl)]; dsimp only
  change execInstrs mod (fuel + 2) _ ([.i32Or] ++ ([.ifElse (.val .i64) [.i64Const 8] [.i64Const 0]] ++ [.i64Add])) = _
  rw [execInstrsAppend, execI32OrBool mod (fuel + 2) _ (bitAt e 0)]; dsimp only
  rw [execInstrsAppend, execBoolToI64 mod (fuel + 2) c3 8 0 _ ls1 mem h8Lt u64ModPos]; dsimp only
  exact execI64Add mod (fuel + 2) _ (cond c3 8 0) [] ls1 mem h012Lt hc3Lt hAllLt

/-! ### (14)-(17) `write_closure_step`, `backward_shield_step`, `edge_does_not_cross`, `bitmap_airgap_ok` (IDs 14..17, idxs 13..16) -/

theorem execTestDynBit64 (mod : WModule) (fuel maskIdx idxIdx : Nat) (st : WState)
    (mask idx : Nat) (hMask : listGetOpt st.locals maskIdx = some (.i64 mask))
    (hIdx : listGetOpt st.locals idxIdx = some (.i64 idx))
    (hm : mask < u64Mod) (hi : idx < 64) :
    execInstrs mod fuel st [.localGet maskIdx, .i64Const 1, .localGet idxIdx, .i64Shl, .i64And, .i64Const 0, .i64Ne] =
      .normal { stack := .i32 (cond (bitAt mask idx) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  have hiLt : idx < u64Mod := Nat.lt_of_lt_of_le hi (natBleTrueIff 64 u64Mod |>.mp rfl)
  change execInstrs mod fuel st
      ([.localGet maskIdx] ++ ([.i64Const 1] ++ ([.localGet idxIdx] ++ ([.i64Shl] ++
       ([.i64And] ++ ([.i64Const 0] ++ [.i64Ne])))))) = _
  rw [execInstrsAppend, execLocalGet mod fuel maskIdx st hMask]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel idxIdx { stack := .i64 1 :: .i64 mask :: st.stack, locals := st.locals, mem := st.mem } hIdx]; dsimp only
  rw [execInstrsAppend, execI64Shl mod fuel 1 idx _ _ _ (ltU64 1 rfl) hiLt]; dsimp only
  rw [wShl64One hi]
  rw [execInstrsAppend, execI64And mod fuel mask (pow2 idx) _ _ _ hm (pow2LtU64 hi)]; dsimp only
  rw [execInstrsAppend, execI64Const mod fuel 0 _ u64ModPos]; dsimp only
  rw [execInstrsSingleton]
  have hNe : wNe (i64Mask (bitAnd64 mask (pow2 idx))) (i64Mask 0) = cond (bitAt mask idx) 1 0 := by
    rw [i64MaskId (bitAnd64Lt mask (pow2 idx)), i64MaskId u64ModPos, wNeBitAnd64Pow2 hi]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask (bitAnd64 mask (pow2 idx))) (i64Mask 0)) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [hNe]
  | succ f =>
    change WStepResult.normal { stack := .i32 (wNe (i64Mask (bitAnd64 mask (pow2 idx))) (i64Mask 0)) :: st.stack, locals := st.locals, mem := st.mem } = _
    rw [hNe]

-- params: 0=closureMask, 1=u, 2=v
def wasmWriteClosureStepBody : List WInstr :=
  [.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And,
   .ifElse (.val .i64)
     [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64And, .i64Const 0, .i64Ne,
      .ifElse (.val .i64)
        [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or]
        [.localGet 0]]
     [.localGet 0]]

def fnWriteClosureStep : WFunc :=
  { typeIdx := 2, locals := [], body := wasmWriteClosureStepBody }

theorem execWriteClosureStepBody (mod : WModule) (fuel : Nat) (cl u v : Nat)
    (hcl : cl < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 cl, .i64 u, .i64 v], mem := mem } wasmWriteClosureStepBody =
      .normal { stack := [.i64 (writeClosureStep cl u v)], locals := [.i64 cl, .i64 u, .i64 v], mem := mem } := by
  let ls : List WVal := [.i64 cl, .i64 u, .i64 v]
  let tb : List WInstr := [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64And, .i64Const 0, .i64Ne,
             .ifElse (.val .i64) [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or] [.localGet 0]]
  unfold wasmWriteClosureStepBody writeClosureStep
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And] ++
       [.ifElse (.val .i64) tb [.localGet 0]]) = _
  rw [execInstrsAppend]
  have hCond : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And] =
      .normal { stack := [.i32 (cond (Nat.blt u 64 && Nat.blt v 64) 1 0)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 1, .i64Const 64, .i64LtU] ++ ([.localGet 2, .i64Const 64, .i64LtU] ++ [.i32And])) = _
    rw [execInstrsAppend, execLocalLtConst mod fuel 1 64 _ u rfl hu (ltU64 64 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalLtConst mod fuel 2 64 _ v rfl hv (ltU64 64 rfl)]; dsimp only
    exact execI32AndBool mod fuel (Nat.blt u 64) (Nat.blt v 64) [] ls mem
  rw [hCond]; dsimp only
  apply execIfElseBoolNormalValI64 mod fuel (Nat.blt u 64 && Nat.blt v 64) [] ls mem tb [.localGet 0]
      (cond (bitAt cl u) (bitSet cl v) cl) cl
  · intro hB
    have hUV := andTrueIff.mp hB
    have hu64 : u < 64 := natBltTrueIff.mp hUV.1
    have hv64 : v < 64 := natBltTrueIff.mp hUV.2
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64And, .i64Const 0, .i64Ne] ++
         [.ifElse (.val .i64) [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or] [.localGet 0]]) = _
    rw [execInstrsAppend]
    rw [execTestDynBit64 mod fuel 0 1 { stack := [], locals := ls, mem := mem } cl u rfl rfl hcl hu64]; dsimp only
    have hOr : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64Or] =
        .normal { stack := [.i64 (bitSet cl v)], locals := ls, mem := mem } := by
      change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 0] ++ ([.i64Const 1] ++ ([.localGet 2] ++ ([.i64Shl] ++ [.i64Or])))) = _
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 2 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Shl mod fuel 1 v _ _ _ (ltU64 1 rfl) hv]; dsimp only
      rw [execI64Or mod fuel cl (wShl64 1 v) [] ls mem hcl (wShl64Lt 1 v)]
      rw [bitOr64Shl1EqBitSet hcl hv64]
    exact execIfElseNormalValI64 mod fuel (bitAt cl u) [] ls mem _ [.localGet 0] (bitSet cl v) cl hOr
      (execLocalGet mod fuel 0 _ rfl)
  · intro _
    exact execLocalGet mod fuel 0 _ rfl

-- params: 0=shieldMask, 1=u, 2=v
def wasmBackwardShieldStepBody : List WInstr :=
  [.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And,
   .ifElse (.val .i64)
     [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
      .ifElse (.val .i64)
        [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64Or]
        [.localGet 0]]
     [.localGet 0]]

def fnBackwardShieldStep : WFunc :=
  { typeIdx := 2, locals := [], body := wasmBackwardShieldStepBody }

theorem execBackwardShieldStepBody (mod : WModule) (fuel : Nat) (sh u v : Nat)
    (hsh : sh < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 sh, .i64 u, .i64 v], mem := mem } wasmBackwardShieldStepBody =
      .normal { stack := [.i64 (backwardShieldStep sh u v)], locals := [.i64 sh, .i64 u, .i64 v], mem := mem } := by
  let ls : List WVal := [.i64 sh, .i64 u, .i64 v]
  let tb : List WInstr := [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
             .ifElse (.val .i64) [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64Or] [.localGet 0]]
  unfold wasmBackwardShieldStepBody backwardShieldStep
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And] ++
       [.ifElse (.val .i64) tb [.localGet 0]]) = _
  rw [execInstrsAppend]
  have hCond : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet 1, .i64Const 64, .i64LtU, .localGet 2, .i64Const 64, .i64LtU, .i32And] =
      .normal { stack := [.i32 (cond (Nat.blt u 64 && Nat.blt v 64) 1 0)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 1, .i64Const 64, .i64LtU] ++ ([.localGet 2, .i64Const 64, .i64LtU] ++ [.i32And])) = _
    rw [execInstrsAppend, execLocalLtConst mod fuel 1 64 _ u rfl hu (ltU64 64 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalLtConst mod fuel 2 64 _ v rfl hv (ltU64 64 rfl)]; dsimp only
    exact execI32AndBool mod fuel (Nat.blt u 64) (Nat.blt v 64) [] ls mem
  rw [hCond]; dsimp only
  apply execIfElseBoolNormalValI64 mod fuel (Nat.blt u 64 && Nat.blt v 64) [] ls mem tb [.localGet 0]
      (cond (bitAt sh v) (bitSet sh u) sh) sh
  · intro hB
    have hUV := andTrueIff.mp hB
    have hu64 : u < 64 := natBltTrueIff.mp hUV.1
    have hv64 : v < 64 := natBltTrueIff.mp hUV.2
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne] ++
         [.ifElse (.val .i64) [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64Or] [.localGet 0]]) = _
    rw [execInstrsAppend]
    rw [execTestDynBit64 mod fuel 0 2 { stack := [], locals := ls, mem := mem } sh v rfl rfl hsh hv64]; dsimp only
    have hOr : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 0, .i64Const 1, .localGet 1, .i64Shl, .i64Or] =
        .normal { stack := [.i64 (bitSet sh u)], locals := ls, mem := mem } := by
      change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 0] ++ ([.i64Const 1] ++ ([.localGet 1] ++ ([.i64Shl] ++ [.i64Or])))) = _
      rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
      rw [execInstrsAppend, execI64Shl mod fuel 1 u _ _ _ (ltU64 1 rfl) hu]; dsimp only
      rw [execI64Or mod fuel sh (wShl64 1 u) [] ls mem hsh (wShl64Lt 1 u)]
      rw [bitOr64Shl1EqBitSet hsh hu64]
    exact execIfElseNormalValI64 mod fuel (bitAt sh v) [] ls mem _ [.localGet 0] (bitSet sh u) sh hOr
      (execLocalGet mod fuel 0 _ rfl)
  · intro _
    exact execLocalGet mod fuel 0 _ rfl

-- params: 0=policyMask, 1=shieldMask, 2=u, 3=v
def wasmEdgeDoesNotCrossBody : List WInstr :=
  [.localGet 2, .i64Const 64, .i64LtU, .localGet 3, .i64Const 64, .i64LtU, .i32And,
   .ifElse (.val .i64)
     [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
      .localGet 1, .i64Const 1, .localGet 3, .i64Shl, .i64And, .i64Const 0, .i64Ne, .i32And,
      .ifElse (.val .i64) [.i64Const 0] [.i64Const 1]]
     [.i64Const 0]]

def fnEdgeDoesNotCross : WFunc :=
  { typeIdx := 3, locals := [], body := wasmEdgeDoesNotCrossBody }

theorem execEdgeDoesNotCrossBody (mod : WModule) (fuel : Nat) (pm sh u v : Nat)
    (hpm : pm < u64Mod) (hsh : sh < u64Mod) (hu : u < u64Mod) (hv : v < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 pm, .i64 sh, .i64 u, .i64 v], mem := mem } wasmEdgeDoesNotCrossBody =
      .normal { stack := [.i64 (edgeDoesNotCross pm sh u v)], locals := [.i64 pm, .i64 sh, .i64 u, .i64 v], mem := mem } := by
  let ls : List WVal := [.i64 pm, .i64 sh, .i64 u, .i64 v]
  let tb : List WInstr := [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
             .localGet 1, .i64Const 1, .localGet 3, .i64Shl, .i64And, .i64Const 0, .i64Ne, .i32And,
             .ifElse (.val .i64) [.i64Const 0] [.i64Const 1]]
  unfold wasmEdgeDoesNotCrossBody edgeDoesNotCross
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      ([.localGet 2, .i64Const 64, .i64LtU, .localGet 3, .i64Const 64, .i64LtU, .i32And] ++
       [.ifElse (.val .i64) tb [.i64Const 0]]) = _
  rw [execInstrsAppend]
  have hCond : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      [.localGet 2, .i64Const 64, .i64LtU, .localGet 3, .i64Const 64, .i64LtU, .i32And] =
      .normal { stack := [.i32 (cond (Nat.blt u 64 && Nat.blt v 64) 1 0)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 2, .i64Const 64, .i64LtU] ++ ([.localGet 3, .i64Const 64, .i64LtU] ++ [.i32And])) = _
    rw [execInstrsAppend, execLocalLtConst mod fuel 2 64 _ u rfl hu (ltU64 64 rfl)]; dsimp only
    rw [execInstrsAppend, execLocalLtConst mod fuel 3 64 _ v rfl hv (ltU64 64 rfl)]; dsimp only
    exact execI32AndBool mod fuel (Nat.blt u 64) (Nat.blt v 64) [] ls mem
  rw [hCond]; dsimp only
  apply execIfElseBoolNormalValI64 mod fuel (Nat.blt u 64 && Nat.blt v 64) [] ls mem tb [.i64Const 0]
      (cond (bitAt pm u && bitAt sh v) 0 1) 0
  · intro hB
    have hUV := andTrueIff.mp hB
    have hu64 : u < 64 := natBltTrueIff.mp hUV.1
    have hv64 : v < 64 := natBltTrueIff.mp hUV.2
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
          .localGet 1, .i64Const 1, .localGet 3, .i64Shl, .i64And, .i64Const 0, .i64Ne, .i32And] ++
         [.ifElse (.val .i64) [.i64Const 0] [.i64Const 1]]) = _
    rw [execInstrsAppend]
    have hCross : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne,
         .localGet 1, .i64Const 1, .localGet 3, .i64Shl, .i64And, .i64Const 0, .i64Ne, .i32And] =
        .normal { stack := [.i32 (cond (bitAt pm u && bitAt sh v) 1 0)], locals := ls, mem := mem } := by
      change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 0, .i64Const 1, .localGet 2, .i64Shl, .i64And, .i64Const 0, .i64Ne] ++
           ([.localGet 1, .i64Const 1, .localGet 3, .i64Shl, .i64And, .i64Const 0, .i64Ne] ++ [.i32And])) = _
      rw [execInstrsAppend, execTestDynBit64 mod fuel 0 2 _ pm u rfl rfl hpm hu64]; dsimp only
      rw [execInstrsAppend, execTestDynBit64 mod fuel 1 3 _ sh v rfl rfl hsh hv64]; dsimp only
      exact execI32AndBool mod fuel (bitAt pm u) (bitAt sh v) [] ls mem
    rw [hCross]; dsimp only
    exact execBoolToI64 mod fuel (bitAt pm u && bitAt sh v) 0 1 [] ls mem u64ModPos (ltU64 1 rfl)
  · intro _
    exact execI64Const mod fuel 0 _ u64ModPos

-- params: 0=policyMask, 1=shieldMask, 2=anchorMask, 3=closureMask
def wasmBitmapAirgapOkBody : List WInstr :=
  [.localGet 1, .localGet 2, .i64And, .i64Eqz,
   .ifElse (.val .i64) [.i64Const 0] (
     [.localGet 3, .localGet 2, .i64And, .i64Const 0, .i64GtU,
      .ifElse (.val .i64) [.i64Const 0] (
        [.localGet 0, .localGet 1, .i64And, .i64Eqz,
         .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]])])]

def fnBitmapAirgapOk : WFunc :=
  { typeIdx := 3, locals := [], body := wasmBitmapAirgapOkBody }

theorem execBitmapAirgapOkBody (mod : WModule) (fuel : Nat) (pm sh am cl : Nat)
    (hpm : pm < u64Mod) (hsh : sh < u64Mod) (ham : am < u64Mod) (hcl : cl < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 pm, .i64 sh, .i64 am, .i64 cl], mem := mem } wasmBitmapAirgapOkBody =
      .normal { stack := [.i64 (bitmapAirgapOk pm sh am cl)], locals := [.i64 pm, .i64 sh, .i64 am, .i64 cl], mem := mem } := by
  let ls : List WVal := [.i64 pm, .i64 sh, .i64 am, .i64 cl]
  have hDisjEq : natEq (bitAnd64 pm sh) 0 = masksDisjointBits 64 pm sh := by
    have hPos := bitAnd64PosBoolIff pm sh
    cases hD : masksDisjointBits 64 pm sh with
    | true =>
      rw [hD] at hPos
      have hZ : bitAnd64 pm sh = 0 := by
        cases hV : bitAnd64 pm sh with
        | zero => rfl
        | succ k => rw [hV, natBltTrueIff.mpr (Nat.zero_lt_succ k)] at hPos; cases hPos
      rw [hZ]; rfl
    | false =>
      rw [hD] at hPos
      cases hE : natEq (bitAnd64 pm sh) 0 with
      | false => rfl
      | true =>
        cases hV : bitAnd64 pm sh with
        | zero => rw [hV] at hPos; cases hPos
        | succ k => rw [hV] at hE; cases hE
  let s3 : List WInstr := [.localGet 0, .localGet 1, .i64And, .i64Eqz, .ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]
  let s2 : List WInstr := [.localGet 3, .localGet 2, .i64And, .i64Const 0, .i64GtU, .ifElse (.val .i64) [.i64Const 0] s3]
  have hStep3 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } s3 =
      .normal { stack := [.i64 (cond (masksDisjointBits 64 pm sh) 1 0)], locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        (([.localGet 0] ++ ([.localGet 1] ++ ([.i64And] ++ [.i64Eqz]))) ++
         [.ifElse (.val .i64) [.i64Const 1] [.i64Const 0]]) = _
    rw [execInstrsAppend]
    rw [execInstrsAppend, execLocalGet mod fuel 0 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel pm sh _ _ _ hpm hsh]; dsimp only
    rw [execI64Eqz mod fuel (bitAnd64 pm sh) [] ls mem (bitAnd64Lt pm sh)]; dsimp only
    rw [hDisjEq]
    exact execBoolToI64 mod fuel (masksDisjointBits 64 pm sh) 1 0 [] ls mem (ltU64 1 rfl) u64ModPos
  have hStep2 : execInstrs mod fuel { stack := [], locals := ls, mem := mem } s2 =
      .normal { stack := [.i64 (cond (Nat.blt 0 (bitAnd64 cl am)) 0 (cond (masksDisjointBits 64 pm sh) 1 0))],
                locals := ls, mem := mem } := by
    change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
        (([.localGet 3] ++ ([.localGet 2] ++ ([.i64And] ++ ([.i64Const 0] ++ [.i64GtU])))) ++
         [.ifElse (.val .i64) [.i64Const 0] s3]) = _
    rw [execInstrsAppend]
    rw [execInstrsAppend, execLocalGet mod fuel 3 _ rfl]; dsimp only
    rw [execInstrsAppend, execLocalGet mod fuel 2 _ rfl]; dsimp only
    rw [execInstrsAppend, execI64And mod fuel cl am _ _ _ hcl ham]; dsimp only
    rw [execInstrsAppend, execI64Const mod fuel 0 _ u64ModPos]; dsimp only
    rw [execI64GtU mod fuel (bitAnd64 cl am) 0 [] ls mem (bitAnd64Lt cl am) u64ModPos]; dsimp only
    exact execIfElseNormalValI64 mod fuel (Nat.blt 0 (bitAnd64 cl am)) [] ls mem [.i64Const 0] s3 0 _
      (execI64Const mod fuel 0 _ u64ModPos) hStep3
  unfold wasmBitmapAirgapOkBody bitmapAirgapOk
  change execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      (([.localGet 1] ++ ([.localGet 2] ++ ([.i64And] ++ [.i64Eqz]))) ++
       [.ifElse (.val .i64) [.i64Const 0] s2]) = _
  rw [execInstrsAppend]
  rw [execInstrsAppend, execLocalGet mod fuel 1 _ rfl]; dsimp only
  rw [execInstrsAppend, execLocalGet mod fuel 2 _ rfl]; dsimp only
  rw [execInstrsAppend, execI64And mod fuel sh am _ _ _ hsh ham]; dsimp only
  rw [execI64Eqz mod fuel (bitAnd64 sh am) [] ls mem (bitAnd64Lt sh am)]; dsimp only
  exact execIfElseNormalValI64 mod fuel (natEq (bitAnd64 sh am) 0) [] ls mem [.i64Const 0] s2 0 _
    (execI64Const mod fuel 0 _ u64ModPos) hStep2

/-! ## 3. Linear-Memory Predicates, Loops, & Address Bounds -/

/-! ### 3.1 Additional `i32` / `i64` / Control-Flow / Memory Step Lemmas -/

theorem execI32Add (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) (hab : a + b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Add] =
      .normal { stack := .i32 (a + b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (i32Mask a + i32Mask b) = a + b := by
    rw [i32MaskId ha, i32MaskId hb, i32MaskId hab]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + i32Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + i32Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32Mul (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) (hab : a * b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Mul] =
      .normal { stack := .i32 (a * b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (i32Mask a * i32Mask b) = a * b := by
    rw [i32MaskId ha, i32MaskId hb, i32MaskId hab]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a * i32Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a * i32Mask b)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32Eq (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Eq] =
      .normal { stack := .i32 (cond (natEq a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wEq (i32Mask a) (i32Mask b)) = cond (natEq a b) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natEqBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wEq (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wEq (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32LtU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32LtU] =
      .normal { stack := .i32 (cond (Nat.blt a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wLtU (i32Mask a) (i32Mask b)) = cond (Nat.blt a b) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natLtUBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLtU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLtU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32GtU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32GtU] =
      .normal { stack := .i32 (cond (Nat.blt b a) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wGtU (i32Mask a) (i32Mask b)) = cond (Nat.blt b a) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natGtUBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wGtU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wGtU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32GeU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32GeU] =
      .normal { stack := .i32 (cond (Nat.ble b a) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wGeU (i32Mask a) (i32Mask b)) = cond (Nat.ble b a) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb, natGeUBoolToCond, i32MaskCondBool]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wGeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wGeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32WrapI64 (mod : WModule) (fuel v : Nat) (rest locals : List WVal) (mem : WMem)
    (hv : v < u32Mod) :
    execInstrs mod fuel { stack := .i64 v :: rest, locals := locals, mem := mem } [.i32WrapI64] =
      .normal { stack := .i32 v :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask v) :: rest, locals := locals, mem := mem } = _
    rw [i32MaskId hv]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask v) :: rest, locals := locals, mem := mem } = _
    rw [i32MaskId hv]

theorem execI64ShrU (mod : WModule) (fuel a s : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hs : s < 64) :
    execInstrs mod fuel { stack := .i64 s :: .i64 a :: rest, locals := locals, mem := mem } [.i64ShrU] =
      .normal { stack := .i64 (a / pow2 s) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hs64 : s < u64Mod := Nat.lt_trans hs (lt64ToU64 rfl)
  have hEq : i64Mask (wShrU64 (i64Mask a) (i64Mask s)) = a / pow2 s := by
    unfold wShrU64
    rw [i64MaskId ha, i64MaskId hs64, i64MaskId ha, modEqSelfOfLt (Nat.zero_lt_succ 63) hs]
    have hDiv : a / pow2 s < u64Mod := by
      have h1 : a / pow2 s ≤ a := by
        have hD := divModDecomp (pow2Pos s) a
        have hMul : a / pow2 s * 1 ≤ a / pow2 s * pow2 s := Nat.mul_le_mul_left _ (pow2Pos s)
        rw [Nat.mul_one] at hMul
        exact Nat.le_trans hMul (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm))
      exact Nat.lt_of_le_of_lt h1 ha
    rw [i64MaskId hDiv]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShrU64 (i64Mask a) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hEq]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShrU64 (i64Mask a) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hEq]
where
  lt64ToU64 (_ : Nat.blt 64 1024 = true) : 64 < u64Mod := ltU64 64 rfl

theorem execI64ShlOne (mod : WModule) (fuel s : Nat) (rest locals : List WVal) (mem : WMem)
    (hs : s < 64) :
    execInstrs mod fuel { stack := .i64 s :: .i64 1 :: rest, locals := locals, mem := mem } [.i64Shl] =
      .normal { stack := .i64 (pow2 s) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hs64 : s < u64Mod := Nat.lt_trans hs (ltU64 64 rfl)
  have h1 : 1 < u64Mod := ltU64 1 rfl
  have hEq : i64Mask (wShl64 (i64Mask 1) (i64Mask s)) = pow2 s := by
    rw [i64MaskId h1, i64MaskId hs64, wShl64One hs, i64MaskId (pow2LtU64 hs)]
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShl64 (i64Mask 1) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hEq]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (wShl64 (i64Mask 1) (i64Mask s))) :: rest, locals := locals, mem := mem } = _
    rw [hEq]

theorem execI64Load (mod : WModule) (fuel off base v : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hBase : base < u32Mod) (hLoad : loadU64LE mem (base + off) = some v) :
    execInstrs mod fuel { stack := .i32 base :: rest, locals := locals, mem := mem } [.i64Load off] =
      .normal { stack := .i64 v :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hEq : loadU64LE mem (i32Mask base + off) = some v := by
    rw [i32MaskId hBase]
    exact hLoad
  have hAux : ∀ rnf, execInstrAux mod rnf (.i64Load off)
      { stack := .i32 base :: rest, locals := locals, mem := mem } =
      .normal { stack := .i64 v :: rest, locals := locals, mem := mem } := fun _ => by
    unfold execInstrAux
    dsimp only [WState.stack, WState.locals, WState.mem]
    change (match loadU64LE mem (i32Mask base + off) with
      | some v => WStepResult.normal { stack := .i64 v :: rest, locals := locals, mem := mem }
      | none => .trap) = _
    rw [hEq]
  cases fuel with
  | zero => exact hAux _
  | succ _ => exact hAux _

theorem execI64Store (mod : WModule) (fuel off base val : Nat)
    (rest locals : List WVal) (mem mem' : WMem)
    (hBase : base < u32Mod) (hVal : val < u64Mod)
    (hStore : storeU64LE mem (base + off) val = some mem') :
    execInstrs mod fuel { stack := .i64 val :: .i32 base :: rest, locals := locals, mem := mem } [.i64Store off] =
      .normal { stack := rest, locals := locals, mem := mem' } := by
  rw [execInstrsSingleton]
  have hEq : storeU64LE mem (i32Mask base + off) (i64Mask val) = some mem' := by
    rw [i32MaskId hBase, i64MaskId hVal]
    exact hStore
  have hAux : ∀ rnf, execInstrAux mod rnf (.i64Store off)
      { stack := .i64 val :: .i32 base :: rest, locals := locals, mem := mem } =
      .normal { stack := rest, locals := locals, mem := mem' } := fun _ => by
    unfold execInstrAux
    dsimp only [WState.stack, WState.locals, WState.mem]
    change (match storeU64LE mem (i32Mask base + off) (i64Mask val) with
      | some m' => WStepResult.normal { stack := rest, locals := locals, mem := m' }
      | none => .trap) = _
    rw [hEq]
  cases fuel with
  | zero => exact hAux _
  | succ _ => exact hAux _

theorem execDrop (mod : WModule) (fuel : Nat) (v : WVal)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := v :: rest, locals := locals, mem := mem } [.drop] =
      .normal { stack := rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem execRet (mod : WModule) (fuel : Nat) (st : WState) :
    execInstrs mod fuel st [.ret] = .ret st := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem execBr (mod : WModule) (fuel d : Nat) (st : WState) :
    execInstrs mod fuel st [.br d] = .branch d st := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem execBrIfBool (mod : WModule) (fuel d : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem } [.brIf d] =
      cond b (.branch d { stack := rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) := by
  rw [execInstrsSingleton]
  cases b with
  | false =>
    cases fuel <;> rfl
  | true =>
    cases fuel <;> rfl

theorem execGuardRetZero (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i64Const 0, .ret] []] =
      cond b (.ret { stack := .i64 0 :: rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i64Const 0, .ret] []] =
      .normal { stack := rest, locals := locals, mem := mem }
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty [.i64Const 0, .ret] [] rfl]
    rw [execInstrsNil]
    rfl
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i64Const 0, .ret] []] =
      .ret { stack := .i64 0 :: rest, locals := locals, mem := mem }
    have hRetBody : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } [.i64Const 0, .ret] =
        .ret { stack := .i64 0 :: rest, locals := locals, mem := mem } := by
      change execInstrs mod fuel { stack := rest, locals := locals, mem := mem } ([.i64Const 0] ++ [.ret]) = _
      rw [execInstrsAppend, execI64Const mod fuel 0 { stack := rest, locals := locals, mem := mem } u64ModPos]; dsimp only
      exact execRet mod fuel _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty [.i64Const 0, .ret] [] Nat.noConfusion, hRetBody]
    rfl

theorem execInstrsAppendRet (mod : WModule) (fuel : Nat) (xs ys : List WInstr)
    (st st' : WState) (hRet : execInstrs mod fuel st xs = .ret st') :
    execInstrs mod fuel st (xs ++ ys) = .ret st' := by
  rw [execInstrsAppend, hRet]

theorem execIfElseBoolEmpty (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem)
    (tb eb : List WInstr) (stT stE : WState)
    (ht : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb = .normal stT)
    (he : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb = .normal stE) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] =
      .normal (cond b stT stE) := by
  cases b with
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] = .normal stE
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty tb eb rfl, he]
    rfl
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] = .normal stT
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty tb eb Nat.noConfusion, ht]
    rfl

theorem execIfElseBoolEmptyValI32 (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (vt ve : Nat)
    (ht : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb =
      .normal { stack := .i32 vt :: rest, locals := locals, mem := mem })
    (he : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb =
      .normal { stack := .i32 ve :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i32) tb eb] =
      .normal { stack := .i32 (cond b vt ve) :: rest, locals := locals, mem := mem } := by
  cases b with
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i32) tb eb] =
      .normal { stack := .i32 ve :: rest, locals := locals, mem := mem }
    rw [execIfElseFalse mod fuel 0 rest locals mem (.val .i32) tb eb rfl, he]
    rfl
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i32) tb eb] =
      .normal { stack := .i32 vt :: rest, locals := locals, mem := mem }
    rw [execIfElseTrue mod fuel 1 rest locals mem (.val .i32) tb eb Nat.noConfusion, ht]
    rfl

theorem execBoolToI32 (mod : WModule) (fuel : Nat) (b : Bool) (tVal fVal : Nat)
    (rest locals : List WVal) (mem : WMem) (ht : tVal < u32Mod) (hf : fVal < u32Mod) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse (.val .i32) [.i32Const tVal] [.i32Const fVal]] =
      .normal { stack := .i32 (cond b tVal fVal) :: rest, locals := locals, mem := mem } :=
  execIfElseBoolEmptyValI32 mod fuel b rest locals mem [.i32Const tVal] [.i32Const fVal] tVal fVal
    (execI32Const mod fuel tVal { stack := rest, locals := locals, mem := mem } ht)
    (execI32Const mod fuel fVal { stack := rest, locals := locals, mem := mem } hf)

theorem bitAndNZeroLeft : ∀ (k b : Nat), bitAndN k 0 b = 0
  | 0, _ => rfl
  | k + 1, b => by
    unfold bitAndN
    rw [show (Nat.beq (0 % 2) 1 && Nat.beq (b % 2) 1) = false from rfl]
    dsimp only [cond]
    rw [show (0 : Nat) / 2 = 0 from rfl, bitAndNZeroLeft k (b / 2)]

theorem bitAndNZeroRight : ∀ (k a : Nat), bitAndN k a 0 = 0
  | 0, _ => rfl
  | k + 1, a => by
    unfold bitAndN
    rw [show (Nat.beq (a % 2) 1 && Nat.beq (0 % 2) 1) = false from by cases Nat.beq (a % 2) 1 <;> rfl]
    dsimp only [cond]
    rw [show (0 : Nat) / 2 = 0 from rfl, bitAndNZeroRight k (a / 2)]

theorem bitAnd64OneOne : bitAnd64 1 1 = 1 := by
  unfold bitAnd64 bitAndN
  rw [show (Nat.beq (1 % 2) 1 && Nat.beq (1 % 2) 1) = true from rfl]
  dsimp only [cond]
  rw [show (1 : Nat) / 2 = 0 from rfl, bitAndNZeroLeft 63 0]

theorem bitAnd64CondBool (b1 b2 : Bool) :
    bitAnd64 (cond b1 1 0) (cond b2 1 0) = cond (b1 && b2) 1 0 := by
  cases b1 with
  | false =>
    dsimp only [cond, Bool.false_and]
    exact bitAndNZeroLeft 64 _
  | true =>
    cases b2 with
    | false =>
      dsimp only [cond, Bool.true_and]
      exact bitAndNZeroRight 64 1
    | true =>
      exact bitAnd64OneOne

/-! ### 3.2 `wasmBitAt64` & `wasmForLoop` Combinators -/

/-- Pushes `.i32 (cond (bitAt val idx) 1 0)` for ANY `val < 2^64`, `idx < 2^64`. -/
def wasmBitAt64 (valLocal idxLocal : Nat) : List WInstr :=
  [ .localGet idxLocal, .i64Const 64, .i64LtU,
    .ifElse (.val .i32)
      [ .localGet valLocal, .localGet idxLocal, .i64ShrU,
        .i64Const 1, .i64And, .i64Const 1, .i64Eq ]
      [ .i32Const 0 ] ]

theorem execWasmBitAt64 (mod : WModule) (fuel valLocal idxLocal : Nat) (st : WState)
    (val idx : Nat)
    (hValLoc : listGetOpt st.locals valLocal = some (.i64 val))
    (hIdxLoc : listGetOpt st.locals idxLocal = some (.i64 idx))
    (hVal : val < u64Mod) (hIdx : idx < u64Mod) :
    execInstrs mod fuel st (wasmBitAt64 valLocal idxLocal) =
      .normal { stack := .i32 (cond (bitAt val idx) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
  unfold wasmBitAt64
  change execInstrs mod fuel st
      ([.localGet idxLocal, .i64Const 64, .i64LtU] ++
       [.ifElse (.val .i32) _ [.i32Const 0]]) = _
  rw [execInstrsAppend]
  rw [execLocalLtConst mod fuel idxLocal 64 st idx hIdxLoc hIdx (ltU64 64 rfl)]; dsimp only
  cases hLt : Nat.blt idx 64 with
  | false =>
    have hGe : 64 ≤ idx := natBltFalseIff.mp hLt
    rw [bitAtFalseOfGe64 hVal hGe]
    change execInstrs mod fuel { stack := .i32 0 :: st.stack, locals := st.locals, mem := st.mem }
        [.ifElse (.val .i32) _ [.i32Const 0]] = _
    rw [execIfElseFalse mod fuel 0 st.stack st.locals st.mem (.val .i32) _ [.i32Const 0] rfl]
    rw [execI32Const mod fuel 0 st u32ModPos]
    rfl
  | true =>
    have hLt64 : idx < 64 := natBltTrueIff.mp hLt
    have hThen :
        execInstrs mod fuel st
            [ .localGet valLocal, .localGet idxLocal, .i64ShrU,
              .i64Const 1, .i64And, .i64Const 1, .i64Eq ] =
          .normal { stack := .i32 (cond (bitAt val idx) 1 0) :: st.stack, locals := st.locals, mem := st.mem } := by
      change execInstrs mod fuel st
          ([.localGet valLocal] ++ ([.localGet idxLocal] ++ ([.i64ShrU] ++
           ([.i64Const 1] ++ ([.i64And] ++ ([.i64Const 1] ++ [.i64Eq])))))) = _
      rw [execInstrsAppend, execLocalGet mod fuel valLocal st hValLoc]; dsimp only
      rw [execInstrsAppend, execLocalGet mod fuel idxLocal { stack := .i64 val :: st.stack, locals := st.locals, mem := st.mem } hIdxLoc]; dsimp only
      rw [execInstrsAppend, execI64ShrU mod fuel val idx st.stack st.locals st.mem hVal hLt64]; dsimp only
      have hDivLt : val / pow2 idx < u64Mod := by
        have hD := divModDecomp (pow2Pos idx) val
        have hM : val / pow2 idx * 1 ≤ val / pow2 idx * pow2 idx := Nat.mul_le_mul_left _ (pow2Pos idx)
        rw [Nat.mul_one] at hM
        exact Nat.lt_of_le_of_lt (Nat.le_trans hM (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm))) hVal
      rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64And mod fuel (val / pow2 idx) 1 st.stack st.locals st.mem hDivLt (ltU64 1 rfl)]; dsimp only
      rw [execInstrsAppend, execI64Const mod fuel 1 _ (ltU64 1 rfl)]; dsimp only
      rw [execI64Eq mod fuel (bitAnd64 (val / pow2 idx) 1) 1 st.stack st.locals st.mem (bitAnd64Lt _ 1) (ltU64 1 rfl)]
      have hBit : bitAnd64 (val / pow2 idx) 1 = cond (bitAt val idx) 1 0 := by
        have hAnd1 : ∀ a, bitAnd64 a 1 = a % 2 := by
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
        rw [hAnd1]
        have hBitEq : bitAt val idx = bitAt (val / pow2 idx) 0 := by
          have h0 := (bitAtDivPow2 idx val 0).symm
          rw [Nat.zero_add] at h0
          exact h0
        have hBitMod : cond (bitAt val idx) 1 0 = (val / pow2 idx) % 2 := by
          rw [hBitEq]
          unfold bitAt
          cases hMod2 : (val / pow2 idx) % 2 with
          | zero => rfl
          | succ k =>
            have hLt2 := Nat.mod_lt (val / pow2 idx) (Nat.zero_lt_succ 1)
            rw [hMod2] at hLt2
            cases k with
            | zero => rfl
            | succ k' => exact absurd hLt2 (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))))
        rw [hBitMod]
      have hEqCond : natEq (bitAnd64 (val / pow2 idx) 1) 1 = bitAt val idx := by
        rw [hBit]
        cases bitAt val idx <;> rfl
      rw [hEqCond]
    change execInstrs mod fuel { stack := .i32 1 :: st.stack, locals := st.locals, mem := st.mem }
        [.ifElse (.val .i32) _ [.i32Const 0]] = _
    rw [execIfElseTrue mod fuel 1 st.stack st.locals st.mem (.val .i32) _ [.i32Const 0] Nat.noConfusion, hThen]
    rfl

/-- Generic functional iteration `i, i+1, ..., i+rem-1`. -/
def iterN {α : Type} : Nat → (Nat → α → α) → Nat → α → α
  | 0, _, _, x => x
  | rem + 1, f, i, x => iterN rem f (i + 1) (f i x)

/-- Generic `for (i = 0; i < limit; i++) { stepBody }` construct. -/
def wasmForLoop (idxLocal limitLocal : Nat) (stepBody : List WInstr) : List WInstr :=
  [ .i32Const 0, .localSet idxLocal,
    .block .empty [
      .loop .empty
        ([ .localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1 ] ++
         stepBody ++
         [ .localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0 ])
    ] ]

theorem addOneAddPos (a b : Nat) : 0 < a + 1 + b := by
  rw [Nat.add_assoc a 1 b, Nat.add_comm 1 b, ← Nat.add_assoc a b 1]
  exact Nat.zero_lt_succ (a + b)

theorem execForLoopDone (mod : WModule)
    (idxLocal limitLocal limit : Nat)
    (stepBody : List WInstr)
    (Inv : Nat → List WVal → WMem → Prop)
    (Done : WStepResult → Prop)
    (stepFuel : Nat)
    (hLimitU32 : limit < u32Mod)
    (hDoneNormal : ∀ ls m, Inv limit ls m → Done (.normal { stack := [], locals := ls, mem := m }))
    (hStep : ∀ fuel i ls m,
      i < limit → stepFuel ≤ fuel → Inv i ls m →
      listGetOpt ls idxLocal = some (.i32 i) →
      listGetOpt ls limitLocal = some (.i32 limit) →
      (∃ ls' m',
        execInstrs mod fuel { stack := [], locals := ls, mem := m } stepBody =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' idxLocal = some (.i32 i) ∧
        listGetOpt ls' limitLocal = some (.i32 limit) ∧
        (∃ lsNext, listSet ls' idxLocal (.i32 (i + 1)) = some lsNext ∧
          Inv (i + 1) lsNext m')) ∨
      (∃ lsB mB,
        execInstrs mod fuel { stack := [], locals := ls, mem := m } stepBody =
          .branch 1 { stack := [], locals := lsB, mem := mB } ∧
        Done (.normal { stack := [], locals := lsB, mem := mB })) ∨
      (∃ stR,
        execInstrs mod fuel { stack := [], locals := ls, mem := m } stepBody = .ret stR ∧
        Done (.ret stR))) :
    ∀ (rem i fuel : Nat) (ls : List WVal) (m : WMem),
      i + rem = limit → rem + 1 + stepFuel ≤ fuel → Inv i ls m →
      listGetOpt ls idxLocal = some (.i32 i) →
      listGetOpt ls limitLocal = some (.i32 limit) →
      Done (execInstrs mod fuel { stack := [], locals := ls, mem := m }
        [ .block .empty [
            .loop .empty
              ([ .localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1 ] ++
               stepBody ++
               [ .localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0 ])
          ] ]) := by
  intro rem
  induction rem with
  | zero =>
    intro i fuel ls m hSum hFuel hInv hIdx hLim
    rw [Nat.add_zero] at hSum
    rw [hSum] at hIdx hInv
    have hFuelPos : 0 < fuel := Nat.lt_of_lt_of_le (addOneAddPos 0 stepFuel) hFuel
    have hPred : ∃ f, fuel = f + 1 := by
      cases fuel with
      | zero => exact absurd hFuelPos (Nat.lt_irrefl 0)
      | succ f => exact ⟨f, rfl⟩
    obtain ⟨f, rfl⟩ := hPred
    rw [execBlock, execLoopUnroll]
    have hHead :
        execInstrs mod f { stack := [], locals := ls, mem := m }
          ([.localGet idxLocal] ++ ([.localGet limitLocal] ++ ([.i32GeU] ++ [.brIf 1]))) =
          .branch 1 { stack := [], locals := ls, mem := m } := by
      rw [execInstrsAppend, execLocalGet mod f idxLocal _ hIdx]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f limitLocal _ hLim]; dsimp only
      rw [execInstrsAppend, execI32GeU mod f limit limit [] ls m hLimitU32 hLimitU32]; dsimp only
      rw [natBleTrueIff limit limit |>.mpr (Nat.le_refl limit)]
      exact execBrIfBool mod f 1 true [] ls m
    have hAssoc0 :
        ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
          stepBody ++
          [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
        (([.localGet idxLocal] ++ ([.localGet limitLocal] ++ ([.i32GeU] ++ [.brIf 1]))) ++
          (stepBody ++ [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0])) := rfl
    have hExit0 :
        execInstrs mod f { stack := [], locals := ls, mem := m }
          ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
           stepBody ++
           [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
          .branch 1 { stack := [], locals := ls, mem := m } := by
      rw [hAssoc0, execInstrsAppend, hHead]
    rw [hExit0]; dsimp only
    exact hDoneNormal ls m hInv
  | succ r ih =>
    intro i fuel ls m hSum hFuel hInv hIdx hLim
    have hLtLim : i < limit := by
      have hSum' : i + 1 + r = limit := by
        rw [Nat.add_assoc, Nat.add_comm 1 r]; exact hSum
      rw [← hSum']
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i + 1) r)
    have hI32 : i < u32Mod := Nat.lt_trans hLtLim hLimitU32
    have hIp1U32 : i + 1 < u32Mod := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hLtLim) hLimitU32
    have hFuelPos : 0 < fuel := Nat.lt_of_lt_of_le (addOneAddPos (r + 1) stepFuel) hFuel
    have hPred : ∃ f, fuel = f + 1 := by
      cases fuel with
      | zero => exact absurd hFuelPos (Nat.lt_irrefl 0)
      | succ f => exact ⟨f, rfl⟩
    obtain ⟨f, rfl⟩ := hPred
    have hFFuel : r + 1 + stepFuel ≤ f := by
      have h1 : (r + 1 + stepFuel) + 1 = (r + 1) + 1 + stepFuel := by
        rw [Nat.add_assoc (r + 1) stepFuel 1, Nat.add_comm stepFuel 1, ← Nat.add_assoc (r + 1) 1 stepFuel]
      rw [← h1] at hFuel
      exact Nat.le_of_succ_le_succ hFuel
    have hStepFuel : stepFuel ≤ f := Nat.le_trans (Nat.le_add_left stepFuel (r + 1)) hFFuel
    have hHead :
        execInstrs mod f { stack := [], locals := ls, mem := m }
          ([.localGet idxLocal] ++ ([.localGet limitLocal] ++ ([.i32GeU] ++ [.brIf 1]))) =
          .normal { stack := [], locals := ls, mem := m } := by
      rw [execInstrsAppend, execLocalGet mod f idxLocal _ hIdx]; dsimp only
      rw [execInstrsAppend, execLocalGet mod f limitLocal _ hLim]; dsimp only
      rw [execInstrsAppend, execI32GeU mod f i limit [] ls m hI32 hLimitU32]; dsimp only
      have hBleFalse : Nat.ble limit i = false := by
        cases hB : Nat.ble limit i with
        | false => rfl
        | true => exact absurd (natBleTrueIff _ _ |>.mp hB) (Nat.not_le_of_gt hLtLim)
      rw [hBleFalse]
      exact execBrIfBool mod f 1 false [] ls m
    rw [execBlock, execLoopUnroll]
    have hBodyExpand :
        execInstrs mod f { stack := [], locals := ls, mem := m }
          (([.localGet idxLocal] ++ ([.localGet limitLocal] ++ ([.i32GeU] ++ [.brIf 1]))) ++
           (stepBody ++ [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0])) =
          match execInstrs mod f { stack := [], locals := ls, mem := m } stepBody with
          | .normal st1 =>
            execInstrs mod f st1 [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]
          | .branch d st1 => .branch d st1
          | .ret st1 => .ret st1
          | .trap => .trap
          | .outOfFuel => .outOfFuel := by
      rw [execInstrsAppend, hHead]; dsimp only
      exact execInstrsAppend mod f stepBody
        [WInstr.localGet idxLocal, WInstr.i32Const 1, WInstr.i32Add, WInstr.localSet idxLocal, WInstr.br 0]
        { stack := [], locals := ls, mem := m }
    have hAssoc :
        ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
          stepBody ++
          [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
        (([.localGet idxLocal] ++ ([.localGet limitLocal] ++ ([.i32GeU] ++ [.brIf 1]))) ++
          (stepBody ++ [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0])) := by
      rfl
    cases hStep f i ls m hLtLim hStepFuel hInv hIdx hLim with
    | inl hNorm =>
      obtain ⟨ls', m', hStepEq, hIdx', hLim', lsNext, hSet, hInvNext⟩ := hNorm
      have hTail :
          execInstrs mod f { stack := [], locals := ls', mem := m' }
            [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0] =
            .branch 0 { stack := [], locals := lsNext, mem := m' } := by
        change execInstrs mod f { stack := [], locals := ls', mem := m' }
            ([.localGet idxLocal] ++ ([.i32Const 1] ++ ([.i32Add] ++ ([.localSet idxLocal] ++ [.br 0])))) = _
        rw [execInstrsAppend, execLocalGet mod f idxLocal _ hIdx']; dsimp only
        rw [execInstrsAppend, execI32Const mod f 1 _ (Nat.lt_trans (Nat.lt_succ_self 1) ltU32)]; dsimp only
        rw [execInstrsAppend, execI32Add mod f i 1 [] ls' m' hI32 (Nat.lt_trans (Nat.lt_succ_self 1) ltU32) hIp1U32]; dsimp only
        rw [execInstrsAppend, execLocalSet mod f idxLocal (.i32 (i + 1)) [] ls' lsNext m' hSet]; dsimp only
        exact execBr mod f 0 { stack := [], locals := lsNext, mem := m' }
      have hLoopRes :
          execInstrs mod f { stack := [], locals := ls, mem := m }
            ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
             stepBody ++
             [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
            .branch 0 { stack := [], locals := lsNext, mem := m' } := by
        rw [hAssoc, hBodyExpand, hStepEq]
        exact hTail
      rw [hLoopRes]; dsimp only
      have hIdxNext : listGetOpt lsNext idxLocal = some (.i32 (i + 1)) := listGetOptSetSelf _ _ _ _ hSet
      have hLimNext : listGetOpt lsNext limitLocal = some (.i32 limit) := by
        cases hEqB : natEq idxLocal limitLocal with
        | true =>
          have hEq := natEqSound hEqB
          subst hEq
          rw [hIdx'] at hLim'
          have hEqVal : WVal.i32 i = WVal.i32 limit := Option.some.inj hLim'
          injection hEqVal with hEqNat
          exact absurd hEqNat (Nat.ne_of_lt hLtLim)
        | false =>
          rw [listGetOptSetNe _ _ _ _ _ hSet (fun h => natEqFalseIff.mp hEqB h.symm)]
          exact hLim'
      have hSumNext : (i + 1) + r = limit := by
        rw [Nat.add_assoc, Nat.add_comm 1 r]; exact hSum
      have hIH := ih (i + 1) f lsNext m' hSumNext hFFuel hInvNext hIdxNext hLimNext
      rw [execBlock] at hIH
      exact hIH
    | inr hExit =>
      cases hExit with
      | inl hBr =>
        obtain ⟨lsB, mB, hBrEq, hDoneB⟩ := hBr
        have hLoopRes :
            execInstrs mod f { stack := [], locals := ls, mem := m }
              ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
               stepBody ++
               [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
              .branch 1 { stack := [], locals := lsB, mem := mB } := by
          rw [hAssoc, hBodyExpand, hBrEq]
        rw [hLoopRes]; dsimp only
        exact hDoneB
      | inr hRet =>
        obtain ⟨stR, hRetEq, hDoneR⟩ := hRet
        have hLoopRes :
            execInstrs mod f { stack := [], locals := ls, mem := m }
              ([.localGet idxLocal, .localGet limitLocal, .i32GeU, .brIf 1] ++
               stepBody ++
               [.localGet idxLocal, .i32Const 1, .i32Add, .localSet idxLocal, .br 0]) =
              .ret stR := by
          rw [hAssoc, hBodyExpand, hRetEq]
        rw [hLoopRes]; dsimp only
        exact hDoneR
where
  ltU32 : 2 < u32Mod := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (natBleTrueIff 3 4294967296 |>.mp rfl)

theorem execWasmForLoopDone (mod : WModule)
    (idxLocal limitLocal limit fuel : Nat)
    (stepBody : List WInstr)
    (Inv : Nat → List WVal → WMem → Prop)
    (Done : WStepResult → Prop)
    (stepFuel : Nat)
    (hLimitU32 : limit < u32Mod)
    (hFuel : limit + 1 + stepFuel ≤ fuel)
    (ls0 lsInit : List WVal) (m0 : WMem)
    (hSet0 : listSet ls0 idxLocal (.i32 0) = some lsInit)
    (hLim0 : listGetOpt lsInit limitLocal = some (.i32 limit))
    (hInv0 : Inv 0 lsInit m0)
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
    Done (execInstrs mod fuel { stack := [], locals := ls0, mem := m0 }
      (wasmForLoop idxLocal limitLocal stepBody)) := by
  unfold wasmForLoop
  change Done (execInstrs mod fuel { stack := [], locals := ls0, mem := m0 }
    (([.i32Const 0] ++ [.localSet idxLocal]) ++ [.block .empty _]))
  rw [execInstrsAppend, execInstrsAppend, execI32Const mod fuel 0 { stack := [], locals := ls0, mem := m0 } u32ModPos]; dsimp only
  rw [execLocalSet mod fuel idxLocal (.i32 0) [] ls0 lsInit m0 hSet0]; dsimp only
  exact execForLoopDone mod idxLocal limitLocal limit stepBody Inv Done stepFuel
    hLimitU32 hDoneNormal hStep limit 0 fuel lsInit m0 (Nat.zero_add limit) hFuel hInv0
    (listGetOptSetSelf _ _ _ _ hSet0) hLim0

theorem execWasmForLoop (mod : WModule)
    (idxLocal limitLocal limit fuel : Nat)
    (stepBody : List WInstr)
    (Inv : Nat → List WVal → WMem → Prop)
    (stepFuel : Nat)
    (hLimitU32 : limit < u32Mod)
    (hFuel : limit + 1 + stepFuel ≤ fuel)
    (ls0 lsInit : List WVal) (m0 : WMem)
    (hSet0 : listSet ls0 idxLocal (.i32 0) = some lsInit)
    (hLim0 : listGetOpt lsInit limitLocal = some (.i32 limit))
    (hInv0 : Inv 0 lsInit m0)
    (hStep : ∀ f i ls m,
      i < limit → stepFuel ≤ f → Inv i ls m →
      listGetOpt ls idxLocal = some (.i32 i) →
      listGetOpt ls limitLocal = some (.i32 limit) →
      ∃ ls' m',
        execInstrs mod f { stack := [], locals := ls, mem := m } stepBody =
          .normal { stack := [], locals := ls', mem := m' } ∧
        listGetOpt ls' idxLocal = some (.i32 i) ∧
        listGetOpt ls' limitLocal = some (.i32 limit) ∧
        (∃ lsNext, listSet ls' idxLocal (.i32 (i + 1)) = some lsNext ∧
          Inv (i + 1) lsNext m')) :
    ∃ lsOut mOut,
      execInstrs mod fuel { stack := [], locals := ls0, mem := m0 }
        (wasmForLoop idxLocal limitLocal stepBody) =
          .normal { stack := [], locals := lsOut, mem := mOut } ∧
      Inv limit lsOut mOut :=
  execWasmForLoopDone mod idxLocal limitLocal limit fuel stepBody Inv
    (fun r => ∃ lsOut mOut, r = .normal { stack := [], locals := lsOut, mem := mOut } ∧ Inv limit lsOut mOut)
    stepFuel hLimitU32 hFuel ls0 lsInit m0 hSet0 hLim0 hInv0
    (fun ls m h => ⟨ls, m, rfl, h⟩)
    (fun f i ls m hi hf hInv hIdx hLim => Or.inl (hStep f i ls m hi hf hInv hIdx hLim))

/-! ### 3.3 Linear-Memory Layout Predicates & Preservation Lemmas -/

def memPageBytes : Nat := 65536

def memPreservesRange (m1 m2 : WMem) (lo hi : Nat) : Prop :=
  ∀ a, lo ≤ a → a + 8 ≤ hi → loadU64LE m2 a = loadU64LE m1 a

theorem memPreservesRangeRefl (m : WMem) (lo hi : Nat) :
    memPreservesRange m m lo hi := fun _ _ _ => rfl

theorem memPreservesRangeTrans {m1 m2 m3 : WMem} {lo hi : Nat}
    (h12 : memPreservesRange m1 m2 lo hi) (h23 : memPreservesRange m2 m3 lo hi) :
    memPreservesRange m1 m3 lo hi := fun a hLo hHi =>
  Eq.trans (h23 a hLo hHi) (h12 a hLo hHi)

theorem memPreservesRangeOfSub {m1 m2 : WMem} {lo lo' hi hi' : Nat}
    (hLo : lo' ≤ lo) (hHi : hi ≤ hi') (h : memPreservesRange m1 m2 lo' hi') :
    memPreservesRange m1 m2 lo hi := fun a h1 h2 =>
  h a (Nat.le_trans hLo h1) (Nat.le_trans h2 hHi)

theorem memPreservesRangeOfStore {m m' : WMem} {waddr val lo hi : Nat}
    (hStore : storeU64LE m waddr val = some m')
    (hDisj : waddr + 8 ≤ lo ∨ hi ≤ waddr) :
    memPreservesRange m m' lo hi := by
  intro a hLo hHi
  apply loadU64LEStoreU64LEDisjoint hStore
  cases hDisj with
  | inl hL => exact Or.inl (Nat.le_trans hL hLo)
  | inr hR => exact Or.inr (Nat.le_trans hHi hR)

def memHasU64 (m : WMem) (addr val : Nat) : Prop :=
  loadU64LE m addr = some val

def memHasU64Array (m : WMem) (base : Nat) (xs : List Nat) : Prop :=
  ∀ idx v, listGetOpt xs idx = some v → loadU64LE m (base + idx * 8) = some v

def memHasEdges (m : WMem) (base : Nat) (es : List (Nat × Nat)) : Prop :=
  ∀ idx u v, listGetOpt es idx = some (u, v) →
    loadU64LE m (base + idx * 16) = some u ∧
    loadU64LE m (base + idx * 16 + 8) = some v

def memHasWireCert (m : WMem) (outPtr : Nat) (cert : WireNodeCert) : Prop :=
  loadU64LE m (outPtr + 0) = some (boolToNat (Nat.blt cert.anchor cert.numNodes)) ∧
  loadU64LE m (outPtr + 8) = some (boolToNat (bitAt cert.shieldMask cert.anchor)) ∧
  loadU64LE m (outPtr + 16) = some (boolToNat (masksDisjointBits cert.numNodes cert.policyMask cert.shieldMask)) ∧
  loadU64LE m (outPtr + 24) = some (boolToNat (allBackwardClosed cert.numNodes cert.shieldMask cert.edges)) ∧
  loadU64LE m (outPtr + 32) = some (boolToNat (checkNoPolicyToShieldEdge cert.numNodes cert.policyMask cert.shieldMask cert.edges)) ∧
  loadU64LE m (outPtr + 40) = some (boolToNat (checkCutMask cert)) ∧
  loadU64LE m (outPtr + 48) = some (boolToNat (checkTaintPath cert))

def memHasCutEval (m : WMem) (outPtr : Nat) (ev : CutEval) : Prop :=
  loadU64LE m (outPtr + 0) = some (boolToNat ev.cutIntact) ∧
  loadU64LE m (outPtr + 8) = some ev.writeClosureMask ∧
  loadU64LE m (outPtr + 16) = some ev.shieldMask ∧
  loadU64LE m (outPtr + 24) = some (boolToNat ev.allEdgesSafe) ∧
  loadU64LE m (outPtr + 32) = some (boolToNat ev.wireCertCutMaskOk) ∧
  loadU64LE m (outPtr + 40) = some (boolToNat ev.wireCertTaintPathOk) ∧
  loadU64LE m (outPtr + 48) = some ev.numNodes

def memHasClauses (m : WMem) (base : Nat) (cs : List ClauseInput) : Prop :=
  ∀ idx c, listGetOpt cs idx = some c →
    loadU64LE m (base + idx * 40 + 0) = some c.targetMask ∧
    loadU64LE m (base + idx * 40 + 8) = some c.effectMask ∧
    loadU64LE m (base + idx * 40 + 16) = some (boolToNat c.isTainted) ∧
    loadU64LE m (base + idx * 40 + 24) = some c.reversibilityCode ∧
    loadU64LE m (base + idx * 40 + 32) = some (boolToNat c.negatedQuoted)

def memHasProposals (m : WMem) (base : Nat) (ps : List ProposalInput) : Prop :=
  ∀ idx p, listGetOpt ps idx = some p →
    loadU64LE m (base + idx * 16 + 0) = some p.mechanismCode ∧
    loadU64LE m (base + idx * 16 + 8) = some (boolToNat p.lowConfidence)

def memHasVerdictRequest (m : WMem) (inPtr : Nat) (req : VerdictRequest) : Prop :=
  inPtr + 24 + req.clauses.length * 40 + req.rawProposals.length * 16 ≤ memPageBytes ∧
  req.rawProposals.length ≤ 1024 ∧
  loadU64LE m (inPtr + 0) = some req.actionMode ∧
  loadU64LE m (inPtr + 8) = some req.clauses.length ∧
  loadU64LE m (inPtr + 16) = some req.rawProposals.length ∧
  memHasClauses m (inPtr + 24) req.clauses ∧
  memHasProposals m (inPtr + 24 + req.clauses.length * 40) req.rawProposals

def memHasVerdictOutput (m : WMem) (outPtr : Nat) (out : VerdictOutput) : Prop :=
  loadU64LE m (outPtr + 0) = some out.clauseCount ∧
  loadU64LE m (outPtr + 8) = some out.derivedHitMask ∧
  loadU64LE m (outPtr + 16) = some out.derivedRefutedMask ∧
  loadU64LE m (outPtr + 24) = some out.derivedAbstentionCount ∧
  loadU64LE m (outPtr + 32) = some out.derivedVerdictCode ∧
  loadU64LE m (outPtr + 40) = some out.derivedAirgapCode ∧
  loadU64LE m (outPtr + 48) = some out.derivedEdges.length ∧
  memHasCutEval m (outPtr + 56) out.taintedBoundary ∧
  memHasCutEval m (outPtr + 112) out.protectedWrite ∧
  memHasCutEval m (outPtr + 168) out.hardCombined ∧
  memHasCutEval m (outPtr + 224) out.taintedWrite ∧
  memHasU64Array m (outPtr + 280) out.clauseVerdicts ∧
  memHasU64Array m (outPtr + 680) out.clauseAirgaps ∧
  memHasEdges m (outPtr + 1080) out.derivedEdges ∧
  memHasU64Array m (outPtr + 4280) out.proposalAbstainFlags

theorem listGetOptLengthLt {α : Type} : ∀ (xs : List α) (idx : Nat) (v : α),
    listGetOpt xs idx = some v → idx < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, k + 1, v, h => Nat.succ_lt_succ (listGetOptLengthLt xs k v h)

theorem memHasEdgesOfPreserves {m1 m2 : WMem} {base : Nat} {es : List (Nat × Nat)}
    (hEs : memHasEdges m1 base es)
    (hPres : memPreservesRange m1 m2 base (base + es.length * 16)) :
    memHasEdges m2 base es := by
  intro idx u v hGet
  have hLt := listGetOptLengthLt es idx (u, v) hGet
  have hStep : idx * 16 + 16 ≤ es.length * 16 := by
    have h1 : (idx + 1) * 16 ≤ es.length * 16 := Nat.mul_le_mul_right 16 hLt
    rw [addMulSplit, Nat.one_mul] at h1
    exact h1
  have hLo1 : base ≤ base + idx * 16 := Nat.le_add_right _ _
  have hHi1 : base + idx * 16 + 8 ≤ base + es.length * 16 := by
    have h8 : idx * 16 + 8 ≤ idx * 16 + 16 := Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans h8 hStep) base
  have hLo2 : base ≤ base + idx * 16 + 8 := Nat.le_trans hLo1 (Nat.le_add_right _ 8)
  have hHi2 : base + idx * 16 + 8 + 8 ≤ base + es.length * 16 := by
    rw [Nat.add_assoc (base + idx * 16) 8 8, show (8 + 8 : Nat) = 16 from rfl, Nat.add_assoc]
    exact Nat.add_le_add_left hStep base
  have hOld := hEs idx u v hGet
  exact ⟨Eq.trans (hPres _ hLo1 hHi1) hOld.1, Eq.trans (hPres _ hLo2 hHi2) hOld.2⟩

theorem memHasCutEvalOfPreserves {m1 m2 : WMem} {base : Nat} {ev : CutEval}
    (hEv : memHasCutEval m1 base ev)
    (hPres : memPreservesRange m1 m2 base (base + 56)) :
    memHasCutEval m2 base ev := by
  have h0 := hPres (base + 0) (Nat.le_add_right base 0) (Nat.add_le_add_left (natBleTrueIff 8 56 |>.mp rfl) base)
  have h8 := hPres (base + 8) (Nat.le_add_right base 8) (Nat.add_le_add_left (natBleTrueIff 16 56 |>.mp rfl) base)
  have h16 := hPres (base + 16) (Nat.le_add_right base 16) (Nat.add_le_add_left (natBleTrueIff 24 56 |>.mp rfl) base)
  have h24 := hPres (base + 24) (Nat.le_add_right base 24) (Nat.add_le_add_left (natBleTrueIff 32 56 |>.mp rfl) base)
  have h32 := hPres (base + 32) (Nat.le_add_right base 32) (Nat.add_le_add_left (natBleTrueIff 40 56 |>.mp rfl) base)
  have h40 := hPres (base + 40) (Nat.le_add_right base 40) (Nat.add_le_add_left (natBleTrueIff 48 56 |>.mp rfl) base)
  have h48 := hPres (base + 48) (Nat.le_add_right base 48) (Nat.le_refl (base + 56))
  exact ⟨Eq.trans h0 hEv.1, Eq.trans h8 hEv.2.1, Eq.trans h16 hEv.2.2.1,
    Eq.trans h24 hEv.2.2.2.1, Eq.trans h32 hEv.2.2.2.2.1, Eq.trans h40 hEv.2.2.2.2.2.1,
    Eq.trans h48 hEv.2.2.2.2.2.2⟩

theorem memHasU64ArrayOfPreserves {m1 m2 : WMem} {base : Nat} {xs : List Nat}
    (hXs : memHasU64Array m1 base xs)
    (hPres : memPreservesRange m1 m2 base (base + xs.length * 8)) :
    memHasU64Array m2 base xs := by
  intro idx v hGet
  have hLt := listGetOptLengthLt xs idx v hGet
  have hStep : idx * 8 + 8 ≤ xs.length * 8 := by
    have h1 : (idx + 1) * 8 ≤ xs.length * 8 := Nat.mul_le_mul_right 8 hLt
    rw [addMulSplit, Nat.one_mul] at h1
    exact h1
  have hLo : base ≤ base + idx * 8 := Nat.le_add_right _ _
  have hHi : base + idx * 8 + 8 ≤ base + xs.length * 8 := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hStep base
  exact Eq.trans (hPres _ hLo hHi) (hXs idx v hGet)

theorem memHasClausesOfPreserves {m1 m2 : WMem} {base : Nat} {cs : List ClauseInput}
    (hCs : memHasClauses m1 base cs)
    (hPres : memPreservesRange m1 m2 base (base + cs.length * 40)) :
    memHasClauses m2 base cs := by
  intro idx c hGet
  have hLt := listGetOptLengthLt cs idx c hGet
  have hStep : idx * 40 + 40 ≤ cs.length * 40 := by
    have h1 : (idx + 1) * 40 ≤ cs.length * 40 := Nat.mul_le_mul_right 40 hLt
    rw [addMulSplit, Nat.one_mul] at h1
    exact h1
  have hLo0 : base ≤ base + idx * 40 + 0 := Nat.le_add_right _ _
  have hLo8 : base ≤ base + idx * 40 + 8 := Nat.le_trans (Nat.le_add_right base _) (Nat.le_add_right _ 8)
  have hLo16 : base ≤ base + idx * 40 + 16 := Nat.le_trans (Nat.le_add_right base _) (Nat.le_add_right _ 16)
  have hLo24 : base ≤ base + idx * 40 + 24 := Nat.le_trans (Nat.le_add_right base _) (Nat.le_add_right _ 24)
  have hLo32 : base ≤ base + idx * 40 + 32 := Nat.le_trans (Nat.le_add_right base _) (Nat.le_add_right _ 32)
  have hHi (k : Nat) (hk : k + 8 ≤ 40) : base + idx * 40 + k + 8 ≤ base + cs.length * 40 := by
    rw [Nat.add_assoc (base + idx * 40) k 8, Nat.add_assoc base (idx * 40) (k + 8)]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hk (idx * 40)) hStep) base
  have hOld := hCs idx c hGet
  exact ⟨Eq.trans (hPres _ hLo0 (hHi 0 (natBleTrueIff 8 40 |>.mp rfl))) hOld.1,
    Eq.trans (hPres _ hLo8 (hHi 8 (natBleTrueIff 16 40 |>.mp rfl))) hOld.2.1,
    Eq.trans (hPres _ hLo16 (hHi 16 (natBleTrueIff 24 40 |>.mp rfl))) hOld.2.2.1,
    Eq.trans (hPres _ hLo24 (hHi 24 (natBleTrueIff 32 40 |>.mp rfl))) hOld.2.2.2.1,
    Eq.trans (hPres _ hLo32 (hHi 32 (Nat.le_refl 40))) hOld.2.2.2.2⟩

theorem memHasProposalsOfPreserves {m1 m2 : WMem} {base : Nat} {ps : List ProposalInput}
    (hPs : memHasProposals m1 base ps)
    (hPres : memPreservesRange m1 m2 base (base + ps.length * 16)) :
    memHasProposals m2 base ps := by
  intro idx p hGet
  have hLt := listGetOptLengthLt ps idx p hGet
  have hStep : idx * 16 + 16 ≤ ps.length * 16 := by
    have h1 : (idx + 1) * 16 ≤ ps.length * 16 := Nat.mul_le_mul_right 16 hLt
    rw [addMulSplit, Nat.one_mul] at h1
    exact h1
  have hLo0 : base ≤ base + idx * 16 + 0 := Nat.le_add_right _ _
  have hLo8 : base ≤ base + idx * 16 + 8 := Nat.le_trans (Nat.le_add_right base _) (Nat.le_add_right _ 8)
  have hHi0 : base + idx * 16 + 0 + 8 ≤ base + ps.length * 16 := by
    rw [Nat.add_zero, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _) hStep) base
  have hHi8 : base + idx * 16 + 8 + 8 ≤ base + ps.length * 16 := by
    rw [Nat.add_assoc (base + idx * 16) 8 8, show (8 + 8 : Nat) = 16 from rfl, Nat.add_assoc]
    exact Nat.add_le_add_left hStep base
  have hOld := hPs idx p hGet
  exact ⟨Eq.trans (hPres _ hLo0 hHi0) hOld.1, Eq.trans (hPres _ hLo8 hHi8) hOld.2⟩

def listDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDrop k xs

theorem listDropStep {α : Type} : ∀ (xs : List α) (i : Nat) (x : α),
    listGetOpt xs i = some x → listDrop i xs = x :: listDrop (i + 1) xs
  | [], _, _, h => nomatch h
  | y :: ys, 0, x, h => by
    unfold listGetOpt at h
    injection h with hEq
    subst hEq
    rfl
  | _ :: ys, k + 1, x, h => by
    unfold listGetOpt at h
    exact listDropStep ys k x h

theorem listGetOptExists {α : Type} : ∀ (xs : List α) (i : Nat),
    i < xs.length → ∃ x, listGetOpt xs i = some x
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hi => listGetOptExists xs k (Nat.lt_of_succ_lt_succ hi)

theorem listDropLength {α : Type} : ∀ (xs : List α), listDrop xs.length xs = []
  | [] => rfl
  | _ :: xs => listDropLength xs

theorem listSetLength {α : Type} : ∀ (xs xs' : List α) (i : Nat) (v : α),
    listSet xs i v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by cases h
  | _ :: xs, xs', 0, v, h => by
    unfold listSet at h
    injection h with hEq
    rw [← hEq]
    rfl
  | x :: xs, xs', i + 1, v, h => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      exact congrArg Nat.succ (listSetLength xs rest i v hRec)

theorem listSetSomeOfLt {α : Type} : ∀ (xs : List α) (i : Nat) (v : α),
    i < xs.length → ∃ xs', listSet xs i v = some xs' ∧ xs'.length = xs.length
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, 0, v, _ => ⟨v :: xs, rfl, rfl⟩
  | x :: xs, i + 1, v, hi => by
    obtain ⟨rest, hSet, hLen⟩ := listSetSomeOfLt xs i v (Nat.lt_of_succ_lt_succ hi)
    refine ⟨x :: rest, ?_, ?_⟩
    · unfold listSet; rw [hSet]
    · exact congrArg Nat.succ hLen

theorem subSuccEq {i n : Nat} (h : i < n) : n - i = (n - (i + 1)) + 1 := by
  have hLe : i + 1 ≤ n := Nat.succ_le_of_lt h
  have hAdd := subAddCancel hLe
  have hSub : ((n - (i + 1)) + 1) + i = n := by
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hAdd
  exact addRightCancel i (Eq.trans (subAddCancel (Nat.le_of_lt h)) hSub.symm)

theorem boolToNatLtU64 (b : Bool) : boolToNat b < u64Mod := by
  cases b <;> exact ltU64 _ rfl

theorem storeU64LEMemory {m : WMem} {addr val : Nat}
    (hPages : 1 ≤ m.pages) (hBound : addr + 8 ≤ memPageBytes) :
    ∃ m', storeU64LE m addr val = some m' ∧
      m'.pages = m.pages ∧
      loadU64LE m' addr = some (i64Mask val) ∧
      memPreservesRange m m' 0 addr ∧
      memPreservesRange m m' (addr + 8) memPageBytes := by
  have hSize : memPageBytes ≤ memByteSize m := by
    unfold memByteSize
    have h1 : 1 * pageBytes ≤ m.pages * pageBytes := Nat.mul_le_mul_right pageBytes hPages
    rw [Nat.one_mul] at h1
    exact h1
  have hStore : storeU64LE m addr val = some (storeBytesLE m addr val 8) :=
    storeU64LEBounds (Nat.le_trans hBound hSize)
  refine ⟨storeBytesLE m addr val 8, hStore, storeU64LEPages hStore, loadU64LEStoreU64LESelf hStore, ?_, ?_⟩
  · exact memPreservesRangeOfStore hStore (Or.inr (Nat.le_refl addr))
  · exact memPreservesRangeOfStore hStore (Or.inl (Nat.le_refl (addr + 8)))

/-! ### 3.4 Address bounds used to compile `check_wire_cert` -/

theorem ltU32OfLePage {n : Nat} (h : n ≤ memPageBytes) : n < u32Mod :=
  Nat.lt_of_le_of_lt h ((@natBltTrueIff 65536 4294967296).mp rfl)

theorem ltU32OfLe4096 {n : Nat} (h : n ≤ 4096) : n < u32Mod :=
  ltU32OfLePage (Nat.le_trans h (natBleTrueIff 4096 65536 |>.mp rfl))

theorem edgeAddrBound {ptr n i : Nat}
    (hEnd : ptr + n * 16 ≤ memPageBytes) (hi : i < n) :
    ptr + i * 16 + 16 ≤ memPageBytes := by
  have h1 : (i + 1) * 16 ≤ n * 16 := Nat.mul_le_mul_right 16 hi
  rw [addMulSplit, Nat.one_mul] at h1
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left h1 ptr) hEnd

theorem edgeAddr0Bound {ptr n i : Nat}
    (hEnd : ptr + n * 16 ≤ memPageBytes) (hi : i < n) :
    ptr + i * 16 + 8 ≤ memPageBytes :=
  Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _) (edgeAddrBound hEnd hi)

theorem edgeAddr8Bound {ptr n i : Nat}
    (hEnd : ptr + n * 16 ≤ memPageBytes) (hi : i < n) :
    (ptr + i * 16 + 8) + 8 ≤ memPageBytes := by
  rw [Nat.add_assoc (ptr + i * 16) 8 8]
  exact edgeAddrBound hEnd hi

theorem edgePtrLeEnd {ptr n i : Nat} (hi : i < n) :
    ptr + i * 16 + 16 ≤ ptr + n * 16 := by
  have h1 : (i + 1) * 16 ≤ n * 16 := Nat.mul_le_mul_right 16 hi
  rw [addMulSplit, Nat.one_mul] at h1
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h1 ptr


end Dao.Alignment.Runtime.VerdictWasmScalars
