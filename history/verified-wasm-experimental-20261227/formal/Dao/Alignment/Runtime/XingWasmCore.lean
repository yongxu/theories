import Dao.Core.Kernel.Arithmetic
import Dao.Core.WenSemantics.XingUnifiedMeta
import Dao.Core.WenSemantics.XingDesc
import Dao.Core.WenSemantics.XingDescTyping
import Dao.Core.WenSemantics.XingDescCheck
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.VerdictWasmScalars

set_option autoImplicit false
set_option genInjectivity false

/-!
# Verified Xing WASM core: epistemic wall lattice and universe level algebra

**Main theorem.** `levelLeqDagSound`: Whenever the flat topological DAG level decider
`levelLeqDag` returns `2` (accepted), semantic universe inequality `XingUnifiedMeta.levelLeq`
holds across every parameter valuation `val : Nat → Nat`.

**Proved inside this model:**
1. Linear-memory ABI constants (1 page = `65536` bytes, caller region `[0, 32768)`, internal
   scratch `[32768, 59784)`) and reusable WASM instruction step lemmas.
2. Complete 4-bit epistemic wall lattice (`WallMask` / `daoli-wen-ti::Wall`) and `law.rs`
   item admission wall gate (`wall_valid`, `wall_join`, `wall_le`, `wall_is_pure_li`,
   `wall_contains`, `wall_allows_fix`, `wall_item_admit_ok`) compiled to `WFunc`s with
   universal refinement proofs.
3. Flat topological universe-level DAG model (`LevelNode`, `levelDagWf`, `decodeLevel`),
   fixed-parameter symbolic normal form (`FlatNorm`), branching deciders (`levelLeqDag`,
   `levelEqDag`, `levelIsAlwaysZeroDag`), monotonicity (`evalLevelMono`, `levelCanBeZeroIff`),
   and semantic soundness proofs targeting `XingUnifiedMeta.{levelLeq,LevelEq,levelIsAlwaysZero,levelNeverZero}`.
4. Compiled WASM functions for the universe-level kernel (`validate_level_dag`, `level_eval`,
   `level_can_be_zero`, `eval_branch_dag`, `norm_leq`, `level_leq_core`, `level_leq_dec`,
   `level_eq_dec`, `level_is_always_zero_core`, `level_is_always_zero`) with exact universal
   refinement proofs over `WasmSemantics.execInstrs`.

**External assumptions & scope:**
Bounded DAG ABI (`≤ 128` level nodes, `≤ 16` universe params, `≤ 12` distinct `imax`-RHS
split parameters, explicit `u64` overflow fail-closed checks returning `0`). Host WASM engine
(Node/V8), OS, CPU, and Rust `daoli-wen-li` lie outside Lean's TCB.

**Contract:** `Init`-only; zero `Mathlib`, zero `IO`, zero `UInt64`, zero `deriving`,
zero `omega`/`simp`, no `sorry`, no `axiom`, no `native_decide`.
-/

namespace Dao.Alignment.Runtime.XingWasmCore

-- Monomorphic list `++` eliminates quadratic/cubic `HAppend` + dot-notation postponement
-- while elaborating to the exact same `HAppend.hAppend` term for `List`.
local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel LevelEq levelLeq levelIsAlwaysZero levelNeverZero imaxNat
  WallMask wallMaskToBits wallJoin wallLe wallLeBool wallLeBoolSound
)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars

abbrev xMax := Dao.Core.WenSemantics.XingUnifiedMeta.natMax

/-! ## 1. Shared Linear-Memory ABI Constants & Primitive Step Helpers -/

def xingPageBytes : Nat := 65536
def xingCallerEnd : Nat := 32768

def maxLevelNodes : Nat := 128
def levelNodeSize : Nat := 24
def maxLevelParams : Nat := 16
def maxLevelSplitParams : Nat := 12
def flatNormSize : Nat := 144
def noneMaskSentinel : Nat := 65536
def u64MaxVal : Nat := 18446744073709551615

-- Disjoint internal scratch layout inside [32768, 65536)
def scratchNorm : Nat := 32768       -- 128 * 144 = 18432 -> 51200
def scratchEvalVal : Nat := 51200    -- 128 * 8   = 1024  -> 52224
def scratchParams : Nat := 52224     -- 128 * 8   = 1024  -> 53248
def scratchRhs : Nat := 53248        -- 128 * 8   = 1024  -> 54272
def scratchSplit : Nat := 54272      -- 16  * 8   = 128   -> 54400
def scratchTmAux : Nat := 54400      -- 128 * 8   = 1024  -> 55424
def scratchTmAux2 : Nat := 55424     -- 128 * 8   = 1024  -> 56448
def scratchCtx : Nat := 56448        -- 32  * 8   = 256   -> 56704
def scratchLevelTmp : Nat := 56704   -- 128 * 24  = 3072  -> 59776
def scratchNextLvl : Nat := 59776    -- 8         = 8     -> 59784

theorem u64MaxValLt : u64MaxVal < u64Mod :=
  Nat.lt_succ_self u64MaxVal

theorem ltU64OfLeMax {n : Nat} (h : n ≤ u64MaxVal) : n < u64Mod :=
  Nat.lt_of_le_of_lt h u64MaxValLt

theorem ltU64OfLtPage {n : Nat} (h : n ≤ xingPageBytes) : n < u64Mod :=
  Nat.lt_of_le_of_lt h (natBltTrueIff.mp rfl)

theorem ltU32OfLeCaller {n : Nat} (h : n ≤ xingCallerEnd) : n < u32Mod :=
  ltU32OfLePage (Nat.le_trans h (natBleTrueIff 32768 65536 |>.mp rfl))

theorem natBleTrueOfLe {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  (natBleTrueIff a b).mpr h

theorem natBleFalseOfGt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hB : Nat.ble a b with
  | false => rfl
  | true => exact absurd ((natBleTrueIff a b).mp hB) (Nat.not_le_of_gt h)

theorem listAppendAssoc {α : Type} : ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (listAppendAssoc xs ys zs)

theorem natSubAddCancel {a b : Nat} (h : b ≤ a) : a - b + b = a :=
  (Nat.add_comm (a - b) b).trans (addSubOfLe h)

theorem natLeOfAddLeAddRight {a b c : Nat} : a + c ≤ b + c → a ≤ b := by
  induction c with
  | zero => exact fun h => h
  | succ c' ih => exact fun h => ih (Nat.le_of_succ_le_succ h)

theorem natSuccNeZero (n : Nat) : Nat.succ n ≠ 0 :=
  fun h => Nat.noConfusion h

theorem natDivLeSelf (a b : Nat) (hb : 0 < b) : a / b ≤ a := by
  have hD := (divModDecomp hb a).1
  have h1 : (a / b) * 1 ≤ (a / b) * b := Nat.mul_le_mul_left (a / b) hb
  rw [Nat.mul_one] at h1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.symm))

theorem natModEqOfLt {a b : Nat} (h : a < b) : a % b = a := by
  have hD := (divModDecomp (Nat.zero_lt_of_lt h) a).1
  cases hQ : a / b with
  | zero => rw [hQ, Nat.zero_mul, Nat.zero_add] at hD; exact hD.symm
  | succ q' =>
    rw [hQ] at hD
    have h1 : 1 * b ≤ (q' + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ (Nat.zero_le q'))
    rw [Nat.one_mul] at h1
    exact absurd (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.symm))) (Nat.not_le_of_gt h)

theorem natBltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  natBltTrueIff.mpr h

theorem natBltFalseOfLe {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hB : Nat.blt a b with
  | false => rfl
  | true => exact absurd (natBltTrueIff.mp hB) (Nat.not_lt_of_ge h)

theorem natEqTrueOfEq {a b : Nat} (h : a = b) : natEq a b = true := by
  rw [h]; exact natEqRefl b

theorem natEqFalseOfNe {a b : Nat} (h : a ≠ b) : natEq a b = false :=
  natEqFalseIff.mpr h

theorem xMaxEqCond (a b : Nat) : xMax a b = cond (Nat.blt b a) a b := by
  cases hB : Nat.blt b a with
  | true =>
    have hLt : b < a := natBltTrueIff.mp hB
    have hLe : b ≤ a := Nat.le_of_lt hLt
    have aux : ∀ x y : Nat, y ≤ x → xMax x y = x := by
      intro x
      induction x with
      | zero =>
        intro y hy
        cases y with
        | zero => rfl
        | succ y' => exact absurd hy (Nat.not_succ_le_zero y')
      | succ x' ih =>
        intro y hy
        cases y with
        | zero => rfl
        | succ y' => exact congrArg Nat.succ (ih y' (Nat.le_of_succ_le_succ hy))
    exact aux a b hLe
  | false =>
    have hLe : a ≤ b := by
      cases Nat.lt_or_ge b a with
      | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [hB]; exact Bool.noConfusion)
      | inr hGe => exact hGe
    have aux : ∀ x y : Nat, x ≤ y → xMax x y = y := by
      intro x
      induction x with
      | zero => intro y _; rfl
      | succ x' ih =>
        intro y hy
        cases y with
        | zero => exact absurd hy (Nat.not_succ_le_zero x')
        | succ y' => exact congrArg Nat.succ (ih y' (Nat.le_of_succ_le_succ hy))
    exact aux a b hLe

theorem xMaxLt {a b m : Nat} (ha : a < m) (hb : b < m) : xMax a b < m := by
  rw [xMaxEqCond]
  cases Nat.blt b a with
  | true => exact ha
  | false => exact hb

theorem execGuardRetConst (mod : WModule) (fuel : Nat) (b : Bool) (c : Nat) (hc : c < u64Mod)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i64Const c, .ret] []] =
      cond b
        (.ret { stack := [.i64 c] ++ rest, locals := locals, mem := mem })
        (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | false =>
    dsimp only [cond]
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty [.i64Const c, .ret] [] rfl]
    rw [execInstrsNil]
    rfl
  | true =>
    dsimp only [cond]
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty [.i64Const c, .ret] [] (by decide)]
    change (match execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        ([.i64Const c] ++ [.ret]) with
      | .normal st => WStepResult.normal st
      | .branch d st => match d with | 0 => WStepResult.normal { stack := rest, locals := st.locals, mem := st.mem } | d' + 1 => WStepResult.branch d' st
      | .ret st => WStepResult.ret st | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
    rw [execInstrSeq mod fuel _ [.i64Const c] [.ret] _ (execI64Const mod fuel c _ hc)]
    rw [execRet]
    rfl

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
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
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
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (wNe (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI64Sub (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod) (hLe : b ≤ a) :
    execInstrs mod fuel { stack := .i64 b :: .i64 a :: rest, locals := locals, mem := mem } [.i64Sub] =
      .normal { stack := .i64 (a - b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hSubLt : a - b < u64Mod := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  have hMod : i64Mask (i64Mask a + (u64Mod - i64Mask b)) = a - b := by
    rw [i64MaskId ha, i64MaskId hb]
    have hEq : a + (u64Mod - b) = u64Mod * 1 + (a - b) := by
      have h1 : a = (a - b) + b := (natSubAddCancel hLe).symm
      have h2 : b + (u64Mod - b) = u64Mod := addSubOfLe (Nat.le_of_lt hb)
      calc a + (u64Mod - b) = ((a - b) + b) + (u64Mod - b) := by rw [← h1]
        _ = (a - b) + (b + (u64Mod - b)) := Nat.add_assoc (a - b) b (u64Mod - b)
        _ = (a - b) + u64Mod := by rw [h2]
        _ = u64Mod + (a - b) := Nat.add_comm (a - b) u64Mod
        _ = u64Mod * 1 + (a - b) := by rw [Nat.mul_one]
    change (a + (u64Mod - b)) % u64Mod = a - b
    rw [hEq]
    exact modMulAddOfLt u64ModPos hSubLt 1
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + (u64Mod - i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i64 (i64Mask (i64Mask a + (u64Mod - i64Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

theorem execI32Sub (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) (hLe : b ≤ a) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Sub] =
      .normal { stack := .i32 (a - b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hSubLt : a - b < u32Mod := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  have hMod : i32Mask (i32Mask a + (u32Mod - i32Mask b)) = a - b := by
    rw [i32MaskId ha, i32MaskId hb]
    have hEq : a + (u32Mod - b) = u32Mod * 1 + (a - b) := by
      have h1 : a = (a - b) + b := (natSubAddCancel hLe).symm
      have h2 : b + (u32Mod - b) = u32Mod := addSubOfLe (Nat.le_of_lt hb)
      calc a + (u32Mod - b) = ((a - b) + b) + (u32Mod - b) := by rw [← h1]
        _ = (a - b) + (b + (u32Mod - b)) := Nat.add_assoc (a - b) b (u32Mod - b)
        _ = (a - b) + u32Mod := by rw [h2]
        _ = u32Mod + (a - b) := Nat.add_comm (a - b) u32Mod
        _ = u32Mod * 1 + (a - b) := by rw [Nat.mul_one]
    change (a + (u32Mod - b)) % u32Mod = a - b
    rw [hEq]
    exact modMulAddOfLt u32ModPos hSubLt 1
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ f =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

def wasmMaxU64 (aLocal bLocal : Nat) : List WInstr :=
  [ .localGet aLocal, .localGet bLocal, .i64GtU,
    .ifElse (.val .i64) [.localGet aLocal] [.localGet bLocal] ]

theorem execMaxU64 (mod : WModule) (fuel aLocal bLocal a b : Nat)
    (rest locals : List WVal) (mem : WMem)
    (ha : a < u64Mod) (hb : b < u64Mod)
    (hGetA : listGetOpt locals aLocal = some (.i64 a))
    (hGetB : listGetOpt locals bLocal = some (.i64 b)) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wasmMaxU64 aLocal bLocal) =
      .normal { stack := .i64 (xMax a b) :: rest, locals := locals, mem := mem } := by
  unfold wasmMaxU64
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet aLocal] _ _ (execLocalGet mod fuel aLocal _ hGetA)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet bLocal] _ _ (execLocalGet mod fuel bLocal _ hGetB)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel a b rest locals mem ha hb)) ?_; dsimp only
  rw [xMaxEqCond]
  exact execIfElseBoolNormalValI64 mod fuel (Nat.blt b a) rest locals mem [.localGet aLocal] [.localGet bLocal]
    a b
    (fun _ => execLocalGet mod fuel aLocal { stack := rest, locals := locals, mem := mem } hGetA)
    (fun _ => execLocalGet mod fuel bLocal { stack := rest, locals := locals, mem := mem } hGetB)

/-! ## 2. Epistemic Wall Lattice (`WallMask` / `daoli-wen-ti::Wall`) & Law Gate -/

/-- Exact inverse of `wallMaskToBits` on 4-bit integers (`0..15`). -/
def wallMaskFromBits (n : Nat) : WallMask :=
  ⟨bitAt n 0, bitAt n 1, bitAt n 2, bitAt n 3⟩

theorem bitAtMask15 (n i : Nat) (hi : i < 4) : bitAt (bitAnd64 n 15) i = bitAt n i := by
  have hi64 : i < 64 := Nat.lt_trans hi (natBltTrueIff.mp rfl)
  have hAnd : bitAt (bitAnd64 n 15) i = (bitAt n i && bitAt 15 i) :=
    bitAtBitAndN 64 n 15 i hi64
  rw [hAnd]
  have h15 : bitAt 15 i = true := by
    cases i with
    | zero => rfl
    | succ i1 =>
      cases i1 with
      | zero => rfl
      | succ i2 =>
        cases i2 with
        | zero => rfl
        | succ i3 =>
          cases i3 with
          | zero => rfl
          | succ i4 => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i4))))))
  rw [h15, Bool.and_true]

theorem bitAtFalseOfLtPow2 {x k i : Nat} (hx : x < pow2 k) (hi : k ≤ i) : bitAt x i = false := by
  have hLt : x < pow2 i := Nat.lt_of_lt_of_le hx (pow2Mono hi)
  have hDiv0 : x / pow2 i = 0 := divEqZeroOfLt (pow2Pos i) hLt
  have hB := bitAtDivPow2 i x 0
  rw [Nat.zero_add, hDiv0] at hB
  exact hB.symm

theorem bitAnd64_15_lt_16 (n : Nat) : bitAnd64 n 15 < 16 := by
  have hBit : ∀ i, 4 ≤ i → bitAt (bitAnd64 n 15) i = false := by
    intro i hi
    cases Nat.lt_or_ge i 64 with
    | inl hi64 =>
      unfold bitAnd64
      rw [bitAtBitAndN 64 n 15 i hi64]
      rw [bitAtFalseOfLtPow2 (natBltTrueIff.mp rfl : 15 < pow2 4) hi, Bool.and_false]
    | inr hi64 =>
      exact bitAtFalseOfGe64 (bitAnd64Lt n 15) hi64
  have hDiv : bitAnd64 n 15 / pow2 4 = 0 := by
    have hLt64 : bitAnd64 n 15 / pow2 4 < pow2 64 := by
      have h1 : bitAnd64 n 15 / pow2 4 ≤ bitAnd64 n 15 := natDivLeSelf _ _ (pow2Pos 4)
      rw [pow2Of64]
      exact Nat.lt_of_le_of_lt h1 (bitAnd64Lt n 15)
    apply bitAtExtensionality 64 (bitAnd64 n 15 / pow2 4) 0 hLt64 (pow2Pos 64)
    intro j _
    rw [bitAtDivPow2 4 (bitAnd64 n 15) j, bitAtZeroFalse j]
    exact hBit (j + 4) (Nat.le_add_left 4 j)
  have hDecomp := divModDecomp (pow2Pos 4) (bitAnd64 n 15)
  rw [hDiv, Nat.zero_mul, Nat.zero_add] at hDecomp
  have hEq : bitAnd64 n 15 = bitAnd64 n 15 % pow2 4 := hDecomp.1
  rw [hEq]
  exact hDecomp.2

theorem wallMaskToBits_lt_16 (w : WallMask) : wallMaskToBits w < 16 := by
  cases w with
  | mk y1 y2 y3 y4 =>
    cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> exact natBltTrueIff.mp rfl

theorem bitAtWallMaskToBits (w : WallMask) :
    bitAt (wallMaskToBits w) 0 = w.yan ∧
    bitAt (wallMaskToBits w) 1 = w.yuan ∧
    bitAt (wallMaskToBits w) 2 = w.wen ∧
    bitAt (wallMaskToBits w) 3 = w.yun := by
  cases w with
  | mk y1 y2 y3 y4 =>
    cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem wallMaskToBits_and15 (w : WallMask) : bitAnd64 (wallMaskToBits w) 15 = wallMaskToBits w := by
  have hLt := wallMaskToBits_lt_16 w
  have h1 : bitAnd64 (wallMaskToBits w) 15 < pow2 4 := bitAnd64_15_lt_16 (wallMaskToBits w)
  apply bitAtExtensionality 4 _ _ h1 hLt
  intro i hi
  exact bitAtMask15 (wallMaskToBits w) i hi

theorem wallMaskToBits_fromBits (n : Nat) : wallMaskToBits (wallMaskFromBits n) = bitAnd64 n 15 := by
  have h1 : wallMaskToBits (wallMaskFromBits n) < pow2 4 := wallMaskToBits_lt_16 (wallMaskFromBits n)
  have h2 : bitAnd64 n 15 < pow2 4 := bitAnd64_15_lt_16 n
  have ⟨hb0, hb1, hb2, hb3⟩ := bitAtWallMaskToBits (wallMaskFromBits n)
  apply bitAtExtensionality 4 _ _ h1 h2
  intro i hi
  rw [bitAtMask15 n i hi]
  cases i with
  | zero => exact hb0
  | succ i1 =>
    cases i1 with
    | zero => exact hb1
    | succ i2 =>
      cases i2 with
      | zero => exact hb2
      | succ i3 =>
        cases i3 with
        | zero => exact hb3
        | succ i4 => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i4))))))

theorem wallMaskFromBits_toBits (w : WallMask) : wallMaskFromBits (wallMaskToBits w) = w := by
  have ⟨hb0, hb1, hb2, hb3⟩ := bitAtWallMaskToBits w
  cases w
  unfold wallMaskFromBits
  dsimp only at hb0 hb1 hb2 hb3
  rw [hb0, hb1, hb2, hb3]

theorem bitOr64LtPow2 {x y m : Nat} (hm : m ≤ 64) (hx : x < pow2 m) (hy : y < pow2 m) :
    bitOr64 x y < pow2 m := by
  have hm64 : pow2 m ≤ u64Mod := by rw [← pow2Of64]; exact pow2Mono hm
  have hOr64 : bitOr64 x y < u64Mod := bitOr64Lt (Nat.lt_of_lt_of_le hx hm64) (Nat.lt_of_lt_of_le hy hm64)
  have hDiv : bitOr64 x y / pow2 m = 0 := by
    have hD64 : bitOr64 x y / pow2 m < pow2 64 := by
      rw [pow2Of64]
      exact Nat.lt_of_le_of_lt (natDivLeSelf _ _ (pow2Pos m)) hOr64
    apply bitAtExtensionality 64 _ 0 hD64 (pow2Pos 64)
    intro k _
    rw [bitAtDivPow2 m (bitOr64 x y) k, bitAtZeroFalse k]
    cases Nat.lt_or_ge (k + m) 64 with
    | inl h64 =>
      unfold bitOr64
      rw [bitAtBitOrN 64 x y (k + m) h64]
      rw [bitAtFalseOfLtPow2 hx (Nat.le_add_left m k), bitAtFalseOfLtPow2 hy (Nat.le_add_left m k)]
      rfl
    | inr h64 => exact bitAtFalseOfGe64 hOr64 h64
  have hDec := divModDecomp (pow2Pos m) (bitOr64 x y)
  rw [hDiv, Nat.zero_mul, Nat.zero_add] at hDec
  rw [hDec.1]; exact hDec.2

theorem wallJoinBitsEq (a b : WallMask) :
    bitOr64 (wallMaskToBits a) (wallMaskToBits b) = wallMaskToBits (wallJoin a b) := by
  have ha := wallMaskToBits_lt_16 a
  have hb := wallMaskToBits_lt_16 b
  have hab := wallMaskToBits_lt_16 (wallJoin a b)
  have hOr := bitOr64LtPow2 (natBleTrueIff 4 64 |>.mp rfl) ha hb
  have ⟨ha0, ha1, ha2, ha3⟩ := bitAtWallMaskToBits a
  have ⟨hb0, hb1, hb2, hb3⟩ := bitAtWallMaskToBits b
  have ⟨hj0, hj1, hj2, hj3⟩ := bitAtWallMaskToBits (wallJoin a b)
  apply bitAtExtensionality 4 _ _ hOr hab
  intro i hi
  have hi64 : i < 64 := Nat.lt_trans hi (natBltTrueIff.mp rfl)
  unfold bitOr64
  rw [bitAtBitOrN 64 (wallMaskToBits a) (wallMaskToBits b) i hi64]
  cases i with
  | zero => rw [ha0, hb0, hj0]; rfl
  | succ i1 =>
    cases i1 with
    | zero => rw [ha1, hb1, hj1]; rfl
    | succ i2 =>
      cases i2 with
      | zero => rw [ha2, hb2, hj2]; rfl
      | succ i3 =>
        cases i3 with
        | zero => rw [ha3, hb3, hj3]; rfl
        | succ i4 => exact absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i4))))))

theorem wallLeBitsEq (a b : WallMask) :
    natEq (bitOr64 (wallMaskToBits a) (wallMaskToBits b)) (wallMaskToBits b) = wallLeBool a b := by
  rw [wallJoinBitsEq a b]
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem wallIsPureLiBitsEq (a : WallMask) :
    natEq (wallMaskToBits a) 0 = (!a.yan && !a.yuan && !a.wen && !a.yun) := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

theorem wallAllowsFixBitsEq (w : WallMask) :
    Nat.blt 0 (bitAnd64 (wallMaskToBits w) 8) = w.yun := by
  have h8 : (8 : Nat) = pow2 3 := rfl
  rw [h8, bitAnd64Pow2 (natBltTrueIff.mp rfl : 3 < 64)]
  have ⟨_, _, _, h3⟩ := bitAtWallMaskToBits w
  rw [h3]
  cases w.yun <;> rfl

/-- Pure specification of `wall_item_admit_ok` matching `daoli-wen-li/src/law.rs::check_item`.
    `role`: 0 = Def/Other, 1 = Lv. `bodyKind`: 0 = Shown, 1 = Hidden, 2 = Posited. -/
def wallItemAdmitSpec (wall role bodyKind hasFix : Nat) : Bool :=
  Nat.ble wall 15 &&
  Nat.ble role 1 &&
  Nat.ble bodyKind 2 &&
  (natEq hasFix 0 || Nat.blt 0 (bitAnd64 wall 8)) &&
  !(Nat.blt 0 hasFix && natEq role 1 && natEq bodyKind 1) &&
  !(natEq wall 0 && natEq bodyKind 2)

/-! ### Compiled Wall WASM Functions (fnIdx 0 .. 6) -/

def fnIdxWallValid : Nat := 0
def fnIdxWallJoin : Nat := 1
def fnIdxWallLe : Nat := 2
def fnIdxWallIsPureLi : Nat := 3
def fnIdxWallContains : Nat := 4
def fnIdxWallAllowsFix : Nat := 5
def fnIdxWallItemAdmitOk : Nat := 6

def wasmWallValidBody : List WInstr :=
  [ .localGet 0, .i64Const 15, .i64LeU,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallValid : WFunc :=
  { typeIdx := 0, locals := [], body := wasmWallValidBody }

theorem execWallValidBody (mod : WModule) (fuel raw : Nat) (hRaw : raw < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 raw], mem := mem } wasmWallValidBody =
      .normal { stack := [.i64 (cond (Nat.ble raw 15) 1 0)], locals := [.i64 raw], mem := mem } := by
  unfold wasmWallValidBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64LeU] _ _ (execI64LeU mod fuel raw 15 [] [.i64 raw] mem hRaw (ltU64 15 rfl))) ?_; dsimp only
  exact execBoolToI64 mod fuel (Nat.ble raw 15) 1 0 [] [.i64 raw] mem (ltU64 1 rfl) u64ModPos

def wasmWallJoinBody : List WInstr :=
  [ .localGet 0, .i64Const 15, .i64And,
    .localGet 1, .i64Const 15, .i64And,
    .i64Or ]

def fnWallJoin : WFunc :=
  { typeIdx := 1, locals := [], body := wasmWallJoinBody }

theorem execWallJoinBody (mod : WModule) (fuel a b : Nat) (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 b], mem := mem } wasmWallJoinBody =
      .normal { stack := [.i64 (wallMaskToBits (wallJoin (wallMaskFromBits a) (wallMaskFromBits b)))],
                locals := [.i64 a, .i64 b], mem := mem } := by
  unfold wasmWallJoinBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel a 15 [] _ mem ha (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel b 15 _ _ mem hb (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execI64Or mod fuel (bitAnd64 a 15) (bitAnd64 b 15) [] _ mem (bitAnd64Lt a 15) (bitAnd64Lt b 15)) ?_
  rw [← wallMaskToBits_fromBits a, ← wallMaskToBits_fromBits b, wallJoinBitsEq]

def wasmWallLeBody : List WInstr :=
  [ .localGet 0, .i64Const 15, .i64And,
    .localGet 1, .i64Const 15, .i64And, .i64Or,
    .localGet 1, .i64Const 15, .i64And, .i64Eq,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallLe : WFunc :=
  { typeIdx := 1, locals := [], body := wasmWallLeBody }

theorem execWallLeBody (mod : WModule) (fuel a b : Nat) (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 b], mem := mem } wasmWallLeBody =
      .normal { stack := [.i64 (cond (wallLeBool (wallMaskFromBits a) (wallMaskFromBits b)) 1 0)],
                locals := [.i64 a, .i64 b], mem := mem } := by
  unfold wasmWallLeBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel a 15 [] _ mem ha (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel b 15 _ _ mem hb (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Or] _ _ (execI64Or mod fuel (bitAnd64 a 15) (bitAnd64 b 15) [] _ mem (bitAnd64Lt a 15) (bitAnd64Lt b 15))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel b 15 _ _ mem hb (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _
    (execI64Eq mod fuel (bitOr64 (bitAnd64 a 15) (bitAnd64 b 15)) (bitAnd64 b 15) [] _ mem
      (bitOr64Lt (bitAnd64Lt a 15) (bitAnd64Lt b 15)) (bitAnd64Lt b 15))) ?_; dsimp only
  rw [← wallMaskToBits_fromBits a, ← wallMaskToBits_fromBits b, wallLeBitsEq]
  exact execBoolToI64 mod fuel _ 1 0 [] _ mem (ltU64 1 rfl) u64ModPos

def wasmWallIsPureLiBody : List WInstr :=
  [ .localGet 0, .i64Const 15, .i64And, .i64Eqz,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallIsPureLi : WFunc :=
  { typeIdx := 0, locals := [], body := wasmWallIsPureLiBody }

theorem execWallIsPureLiBody (mod : WModule) (fuel a : Nat) (ha : a < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a], mem := mem } wasmWallIsPureLiBody =
      .normal { stack := [.i64 (cond (natEq (wallMaskToBits (wallMaskFromBits a)) 0) 1 0)],
                locals := [.i64 a], mem := mem } := by
  unfold wasmWallIsPureLiBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel a 15 [] _ mem ha (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eqz] _ _ (execI64Eqz mod fuel (bitAnd64 a 15) [] _ mem (bitAnd64Lt a 15))) ?_; dsimp only
  rw [← wallMaskToBits_fromBits a]
  exact execBoolToI64 mod fuel _ 1 0 [] _ mem (ltU64 1 rfl) u64ModPos

def wasmWallContainsBody : List WInstr :=
  [ .localGet 1, .i64Const 15, .i64And,
    .localGet 0, .i64Const 15, .i64And, .i64Or,
    .localGet 0, .i64Const 15, .i64And, .i64Eq,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallContains : WFunc :=
  { typeIdx := 1, locals := [], body := wasmWallContainsBody }

theorem execWallContainsBody (mod : WModule) (fuel a bit : Nat) (ha : a < u64Mod) (hb : bit < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 a, .i64 bit], mem := mem } wasmWallContainsBody =
      .normal { stack := [.i64 (cond (wallLeBool (wallMaskFromBits bit) (wallMaskFromBits a)) 1 0)],
                locals := [.i64 a, .i64 bit], mem := mem } := by
  unfold wasmWallContainsBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel bit 15 [] _ mem hb (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel a 15 _ _ mem ha (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Or] _ _ (execI64Or mod fuel (bitAnd64 bit 15) (bitAnd64 a 15) [] _ mem (bitAnd64Lt bit 15) (bitAnd64Lt a 15))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel a 15 _ _ mem ha (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _
    (execI64Eq mod fuel (bitOr64 (bitAnd64 bit 15) (bitAnd64 a 15)) (bitAnd64 a 15) [] _ mem
      (bitOr64Lt (bitAnd64Lt bit 15) (bitAnd64Lt a 15)) (bitAnd64Lt a 15))) ?_; dsimp only
  rw [← wallMaskToBits_fromBits bit, ← wallMaskToBits_fromBits a, wallLeBitsEq]
  exact execBoolToI64 mod fuel _ 1 0 [] _ mem (ltU64 1 rfl) u64ModPos

def wasmWallAllowsFixBody : List WInstr :=
  [ .localGet 0, .i64Const 8, .i64And, .i64Const 0, .i64GtU,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallAllowsFix : WFunc :=
  { typeIdx := 0, locals := [], body := wasmWallAllowsFixBody }

theorem execWallAllowsFixBody (mod : WModule) (fuel w : Nat) (hw : w < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 w], mem := mem } wasmWallAllowsFixBody =
      .normal { stack := [.i64 (cond (wallMaskFromBits w).yun 1 0)],
                locals := [.i64 w], mem := mem } := by
  unfold wasmWallAllowsFixBody
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 8] _ _ (execI64Const mod fuel 8 _ (ltU64 8 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel w 8 [] _ mem hw (ltU64 8 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel (bitAnd64 w 8) 0 [] _ mem (bitAnd64Lt w 8) u64ModPos)) ?_; dsimp only
  have hBit8 : Nat.blt 0 (bitAnd64 w 8) = (wallMaskFromBits w).yun := by
    have h8 : (8 : Nat) = pow2 3 := rfl
    rw [h8, bitAnd64Pow2 (natBltTrueIff.mp rfl : 3 < 64)]
    unfold wallMaskFromBits
    dsimp only
    cases bitAt w 3 <;> rfl
  rw [hBit8]
  exact execBoolToI64 mod fuel _ 1 0 [] _ mem (ltU64 1 rfl) u64ModPos

def wasmWallItemAdmitOkBody : List WInstr :=
  [ .localGet 0, .i64Const 15, .i64LeU,
    .localGet 1, .i64Const 1, .i64LeU, .i32And,
    .localGet 2, .i64Const 2, .i64LeU, .i32And,
    .localGet 3, .i64Eqz,
    .localGet 0, .i64Const 8, .i64And, .i64Const 0, .i64GtU, .i32Or, .i32And,
    .localGet 3, .i64Const 0, .i64GtU,
    .localGet 1, .i64Const 1, .i64Eq, .i32And,
    .localGet 2, .i64Const 1, .i64Eq, .i32And, .i32Eqz, .i32And,
    .localGet 0, .i64Eqz,
    .localGet 2, .i64Const 2, .i64Eq, .i32And, .i32Eqz, .i32And,
    .ifElse (.val .i64) [.i64Const 1] [.i64Const 0] ]

def fnWallItemAdmitOk : WFunc :=
  { typeIdx := 2, locals := [], body := wasmWallItemAdmitOkBody }

theorem execWallItemAdmitOkBody (mod : WModule) (fuel wall role bk hf : Nat)
    (hW : wall < u64Mod) (hR : role < u64Mod) (hB : bk < u64Mod) (hF : hf < u64Mod) (mem : WMem) :
    execInstrs mod fuel { stack := [], locals := [.i64 wall, .i64 role, .i64 bk, .i64 hf], mem := mem }
        wasmWallItemAdmitOkBody =
      .normal { stack := [.i64 (cond (wallItemAdmitSpec wall role bk hf) 1 0)],
                locals := [.i64 wall, .i64 role, .i64 bk, .i64 hf], mem := mem } := by
  unfold wasmWallItemAdmitOkBody wallItemAdmitSpec
  let ls : List WVal := [.i64 wall, .i64 role, .i64 bk, .i64 hf]
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 15] _ _ (execI64Const mod fuel 15 _ (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64LeU] _ _ (execI64LeU mod fuel wall 15 [] ls mem hW (ltU64 15 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64LeU] _ _ (execI64LeU mod fuel role 1 _ ls mem hR (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ [] ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 2] _ _ (execI64Const mod fuel 2 _ (ltU64 2 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64LeU] _ _ (execI64LeU mod fuel bk 2 _ ls mem hB (ltU64 2 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ [] ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eqz] _ _ (execI64Eqz mod fuel hf _ ls mem hF)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 8] _ _ (execI64Const mod fuel 8 _ (ltU64 8 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel wall 8 _ ls mem hW (ltU64 8 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel (bitAnd64 wall 8) 0 _ ls mem (bitAnd64Lt wall 8) u64ModPos)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel _ _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ [] ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64GtU] _ _ (execI64GtU mod fuel hf 0 _ ls mem hF u64ModPos)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel role 1 _ ls mem hR (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel bk 1 _ ls mem hB (ltU64 1 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Eqz] _ _ (execI32EqzBool mod fuel _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ [] ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eqz] _ _ (execI64Eqz mod fuel wall _ ls mem hW)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 2] _ _ (execI64Const mod fuel 2 _ (ltU64 2 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel bk 2 _ ls mem hB (ltU64 2 rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Eqz] _ _ (execI32EqzBool mod fuel _ _ ls mem)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ [] ls mem)) ?_; dsimp only
  exact execBoolToI64 mod fuel _ 1 0 [] ls mem (ltU64 1 rfl) u64ModPos

/-! ## 3. Pure Semantic Universe-Level DAG Model & Soundness Proofs -/

/-- Flat topological universe-level DAG node (24 bytes in linear memory: 3 × `u64`).
    Tags: 0 = zero, 1 = param a (< 16), 2 = succ a (< i), 3 = max a b (< i), 4 = imax a b (< i). -/
structure LevelNode where
  tag : Nat
  a : Nat
  b : Nat

def levelNodeWf (i : Nat) (n : LevelNode) : Bool :=
  (natEq n.tag 0) ||
  (natEq n.tag 1 && Nat.blt n.a maxLevelParams) ||
  (natEq n.tag 2 && Nat.blt n.a i) ||
  ((natEq n.tag 3 || natEq n.tag 4) && Nat.blt n.a i && Nat.blt n.b i)

def levelDagWfFrom : Nat → List LevelNode → Bool
  | _, [] => true
  | i, n :: rest => levelNodeWf i n && levelDagWfFrom (i + 1) rest

def levelDagWf (nodes : List LevelNode) : Bool :=
  Nat.ble nodes.length maxLevelNodes && levelDagWfFrom 0 nodes

theorem levelDagWfGet :
    ∀ (nodes : List LevelNode) (start i : Nat) (n : LevelNode),
      levelDagWfFrom start nodes = true →
      listGetOpt nodes i = some n →
      levelNodeWf (start + i) n = true
  | [], _, _, _, _, hGet => by cases hGet
  | x :: rest, start, 0, n, hWf, hGet => by
    unfold levelDagWfFrom at hWf
    have hX := (andTrueIff.mp hWf).1
    injection hGet with hEq
    rw [← hEq, Nat.add_zero]
    exact hX
  | _ :: rest, start, i + 1, n, hWf, hGet => by
    unfold levelDagWfFrom at hWf
    have hRest := (andTrueIff.mp hWf).2
    have hRec := levelDagWfGet rest (start + 1) i n hRest hGet
    rw [Nat.add_assoc start 1 i, Nat.add_comm 1 i, ← Nat.add_assoc start i 1] at hRec
    exact hRec

theorem levelDagWfNode {nodes : List LevelNode} {i : Nat} {n : LevelNode}
    (hWf : levelDagWf nodes = true) (hGet : listGetOpt nodes i = some n) :
    levelNodeWf i n = true := by
  have hFrom := (andTrueIff.mp hWf).2
  have h := levelDagWfGet nodes 0 i n hFrom hGet
  rw [Nat.zero_add] at h
  exact h

/-- Fueled topological decoding of node `i` into a `XingLevel` tree. -/
def decodeLevelAux (nodes : List LevelNode) : Nat → Nat → XingLevel
  | 0, _ => .zero
  | fuel + 1, i =>
    match listGetOpt nodes i with
    | none => .zero
    | some n =>
      match n.tag with
      | 0 => .zero
      | 1 => .param n.a
      | 2 => .succ (decodeLevelAux nodes fuel n.a)
      | 3 => .max (decodeLevelAux nodes fuel n.a) (decodeLevelAux nodes fuel n.b)
      | 4 => .imax (decodeLevelAux nodes fuel n.a) (decodeLevelAux nodes fuel n.b)
      | _ => .zero

def decodeLevel (nodes : List LevelNode) (i : Nat) : XingLevel :=
  decodeLevelAux nodes (i + 1) i

theorem levelNodeWfParam {i : Nat} {n : LevelNode} (hT : n.tag = 1) (hWf : levelNodeWf i n = true) :
    n.a < maxLevelParams := by
  unfold levelNodeWf at hWf
  rw [hT] at hWf
  exact natBltTrueIff.mp (by
    change (false || true && n.a.blt maxLevelParams || false && n.a.blt i || (false || false) && n.a.blt i && n.b.blt i) = true at hWf
    cases h : n.a.blt maxLevelParams with
    | true => rfl
    | false => rw [h] at hWf; exact Bool.noConfusion hWf)

theorem levelNodeWfSucc {i : Nat} {n : LevelNode} (hT : n.tag = 2) (hWf : levelNodeWf i n = true) :
    n.a < i := by
  unfold levelNodeWf at hWf
  rw [hT] at hWf
  exact natBltTrueIff.mp (by
    change (false || false && n.a.blt maxLevelParams || true && n.a.blt i || (false || false) && n.a.blt i && n.b.blt i) = true at hWf
    cases h : n.a.blt i with
    | true => rfl
    | false => rw [h] at hWf; exact Bool.noConfusion hWf)

theorem levelNodeWfBin {i : Nat} {n : LevelNode} (hT : n.tag = 3 ∨ n.tag = 4)
    (hWf : levelNodeWf i n = true) : n.a < i ∧ n.b < i := by
  unfold levelNodeWf at hWf
  cases hT with
  | inl h3 =>
    rw [h3] at hWf
    change (false || false && n.a.blt maxLevelParams || false && n.a.blt i || (true || false) && n.a.blt i && n.b.blt i) = true at hWf
    cases ha : n.a.blt i with
    | false => rw [ha] at hWf; exact Bool.noConfusion hWf
    | true =>
      rw [ha] at hWf
      cases hb : n.b.blt i with
      | false => rw [hb] at hWf; exact Bool.noConfusion hWf
      | true => exact ⟨natBltTrueIff.mp ha, natBltTrueIff.mp hb⟩
  | inr h4 =>
    rw [h4] at hWf
    change (false || false && n.a.blt maxLevelParams || false && n.a.blt i || (false || true) && n.a.blt i && n.b.blt i) = true at hWf
    cases ha : n.a.blt i with
    | false => rw [ha] at hWf; exact Bool.noConfusion hWf
    | true =>
      rw [ha] at hWf
      cases hb : n.b.blt i with
      | false => rw [hb] at hWf; exact Bool.noConfusion hWf
      | true => exact ⟨natBltTrueIff.mp ha, natBltTrueIff.mp hb⟩

private theorem congr2L {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with | rfl, rfl => rfl

theorem decodeLevelAuxFuelIrrel (nodes : List LevelNode) (hWf : levelDagWf nodes = true) :
    ∀ (f1 f2 i : Nat), i < f1 → i < f2 →
      decodeLevelAux nodes f1 i = decodeLevelAux nodes f2 i
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, i, h1, h2 => by
    unfold decodeLevelAux
    cases hGet : listGetOpt nodes i with
    | none => rfl
    | some n =>
      dsimp only
      have hNWf := levelDagWfNode hWf hGet
      cases hTag : n.tag with
      | zero => rfl
      | succ t1 =>
        cases t1 with
        | zero => rfl
        | succ t2 =>
          cases t2 with
          | zero =>
            have hA := levelNodeWfSucc hTag hNWf
            exact congrArg XingLevel.succ (decodeLevelAuxFuelIrrel nodes hWf f1 f2 n.a
              (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h1))
              (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h2)))
          | succ t3 =>
            cases t3 with
            | zero =>
              have ⟨hA, hB⟩ := levelNodeWfBin (Or.inl hTag) hNWf
              exact congr2L XingLevel.max
                (decodeLevelAuxFuelIrrel nodes hWf f1 f2 n.a
                  (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h1))
                  (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h2)))
                (decodeLevelAuxFuelIrrel nodes hWf f1 f2 n.b
                  (Nat.lt_of_lt_of_le hB (Nat.le_of_succ_le_succ h1))
                  (Nat.lt_of_lt_of_le hB (Nat.le_of_succ_le_succ h2)))
            | succ t4 =>
              cases t4 with
              | zero =>
                have ⟨hA, hB⟩ := levelNodeWfBin (Or.inr hTag) hNWf
                exact congr2L XingLevel.imax
                  (decodeLevelAuxFuelIrrel nodes hWf f1 f2 n.a
                    (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h1))
                    (Nat.lt_of_lt_of_le hA (Nat.le_of_succ_le_succ h2)))
                  (decodeLevelAuxFuelIrrel nodes hWf f1 f2 n.b
                    (Nat.lt_of_lt_of_le hB (Nat.le_of_succ_le_succ h1))
                    (Nat.lt_of_lt_of_le hB (Nat.le_of_succ_le_succ h2)))
              | succ _ => rfl

theorem decodeLevelUnfold {nodes : List LevelNode} {i : Nat} {n : LevelNode}
    (hWf : levelDagWf nodes = true) (hGet : listGetOpt nodes i = some n) :
    decodeLevel nodes i =
      match n.tag with
      | 0 => .zero
      | 1 => .param n.a
      | 2 => .succ (decodeLevel nodes n.a)
      | 3 => .max (decodeLevel nodes n.a) (decodeLevel nodes n.b)
      | 4 => .imax (decodeLevel nodes n.a) (decodeLevel nodes n.b)
      | _ => .zero := by
  unfold decodeLevel
  change (match listGetOpt nodes i with
    | none => XingLevel.zero
    | some n =>
      match n.tag with
      | 0 => XingLevel.zero
      | 1 => XingLevel.param n.a
      | 2 => XingLevel.succ (decodeLevelAux nodes i n.a)
      | 3 => XingLevel.max (decodeLevelAux nodes i n.a) (decodeLevelAux nodes i n.b)
      | 4 => XingLevel.imax (decodeLevelAux nodes i n.a) (decodeLevelAux nodes i n.b)
      | _ => XingLevel.zero) = _
  rw [hGet]
  dsimp only
  have hNWf := levelDagWfNode hWf hGet
  cases hTag : n.tag with
  | zero => rfl
  | succ t1 =>
    cases t1 with
    | zero => rfl
    | succ t2 =>
      cases t2 with
      | zero =>
        have hA := levelNodeWfSucc hTag hNWf
        exact congrArg XingLevel.succ (decodeLevelAuxFuelIrrel nodes hWf i (n.a + 1) n.a hA (Nat.lt_succ_self n.a))
      | succ t3 =>
        cases t3 with
        | zero =>
          have ⟨hA, hB⟩ := levelNodeWfBin (Or.inl hTag) hNWf
          exact congr2L XingLevel.max
            (decodeLevelAuxFuelIrrel nodes hWf i (n.a + 1) n.a hA (Nat.lt_succ_self n.a))
            (decodeLevelAuxFuelIrrel nodes hWf i (n.b + 1) n.b hB (Nat.lt_succ_self n.b))
        | succ t4 =>
          cases t4 with
          | zero =>
            have ⟨hA, hB⟩ := levelNodeWfBin (Or.inr hTag) hNWf
            exact congr2L XingLevel.imax
              (decodeLevelAuxFuelIrrel nodes hWf i (n.a + 1) n.a hA (Nat.lt_succ_self n.a))
              (decodeLevelAuxFuelIrrel nodes hWf i (n.b + 1) n.b hB (Nat.lt_succ_self n.b))
          | succ _ => rfl

/-- Monotonicity of `evalLevel` in parameter valuations (`0` is the minimum valuation). -/
theorem xMaxMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    xMax a₁ b₁ ≤ xMax a₂ b₂ := by
  rw [xMaxEqCond a₁ b₁, xMaxEqCond a₂ b₂]
  cases h1 : Nat.blt b₁ a₁ with
  | true =>
    cases h2 : Nat.blt b₂ a₂ with
    | true => exact ha
    | false =>
      have hGe : a₂ ≤ b₂ := by
        cases Nat.lt_or_ge b₂ a₂ with
        | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [h2]; exact Bool.noConfusion)
        | inr hG => exact hG
      exact Nat.le_trans ha hGe
  | false =>
    cases h2 : Nat.blt b₂ a₂ with
    | true => exact Nat.le_trans hb (Nat.le_of_lt (natBltTrueIff.mp h2))
    | false => exact hb

theorem imaxNatMono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    imaxNat a₁ b₁ ≤ imaxNat a₂ b₂ := by
  cases b₁ with
  | zero => exact Nat.zero_le _
  | succ b₁' =>
    cases b₂ with
    | zero => exact absurd hb (Nat.not_succ_le_zero b₁')
    | succ b₂' => exact xMaxMono ha hb

theorem evalLevelMono {v₁ v₂ : Nat → Nat} (hv : ∀ p, v₁ p ≤ v₂ p) :
    ∀ l : XingLevel, evalLevel v₁ l ≤ evalLevel v₂ l
  | .zero => Nat.le_refl 0
  | .param p => hv p
  | .succ a => Nat.succ_le_succ (evalLevelMono hv a)
  | .max a b => xMaxMono (evalLevelMono hv a) (evalLevelMono hv b)
  | .imax a b => imaxNatMono (evalLevelMono hv a) (evalLevelMono hv b)

theorem levelCanBeZeroSoundFalse {l : XingLevel} (hPos : 0 < evalLevel (fun _ => 0) l) :
    levelNeverZero l := by
  intro val hZero
  have hLe := evalLevelMono (v₁ := fun _ => 0) (v₂ := val) (fun _ => Nat.zero_le _) l
  rw [hZero] at hLe
  exact absurd (Nat.lt_of_lt_of_le hPos hLe) (Nat.lt_irrefl 0)

theorem levelCanBeZeroSoundTrue {l : XingLevel} (hZero : evalLevel (fun _ => 0) l = 0) :
    ¬ levelNeverZero l :=
  fun hNever => hNever (fun _ => 0) hZero

/-! ### Fixed-Parameter Symbolic Normal Form (`FlatNorm`) & Soundness -/

/-- Symbolic normal form over bounded universe parameters `p ∈ 0 .. 15`:
    `max(c, max_{p < 16, bitAt pmask p = true} (val p + ks p))`. -/
structure FlatNorm where
  c : Nat
  pmask : Nat
  ks : Nat → Nat

def evalFlatPs (val : Nat → Nat) (pmask : Nat) (ks : Nat → Nat) : Nat → Nat
  | 0 => 0
  | p + 1 =>
    let rest := evalFlatPs val pmask ks p
    cond (bitAt pmask p) (xMax (val p + ks p) rest) rest

def evalFlatNorm (val : Nat → Nat) (fn : FlatNorm) : Nat :=
  xMax fn.c (evalFlatPs val fn.pmask fn.ks maxLevelParams)

def flatNormZero : FlatNorm :=
  { c := 0, pmask := 0, ks := fun _ => 0 }

def flatNormParam (p : Nat) (splitMask posMask : Nat) : FlatNorm :=
  cond (bitAt splitMask p)
    (cond (bitAt posMask p)
      { c := 1, pmask := pow2 p, ks := fun _ => 0 }
      flatNormZero)
    { c := 0, pmask := pow2 p, ks := fun _ => 0 }

def flatNormSucc (a : FlatNorm) : FlatNorm :=
  { c := a.c + 1
    pmask := a.pmask
    ks := fun p => cond (bitAt a.pmask p) (a.ks p + 1) 0 }

def flatNormMax (a b : FlatNorm) : FlatNorm :=
  { c := xMax a.c b.c
    pmask := bitOr64 a.pmask b.pmask
    ks := fun p =>
      cond (bitAt a.pmask p)
        (cond (bitAt b.pmask p) (xMax (a.ks p) (b.ks p)) (a.ks p))
        (cond (bitAt b.pmask p) (b.ks p) 0) }

def flatNormLeqPs (a b : FlatNorm) : Nat → Bool
  | 0 => true
  | p + 1 =>
    flatNormLeqPs a b p &&
    (!(bitAt a.pmask p) || (bitAt b.pmask p && Nat.ble (a.ks p) (b.ks p)))

def flatNormLeq (a b : FlatNorm) : Bool :=
  Nat.ble a.c b.c &&
  natEq (bitAnd64 a.pmask b.pmask) a.pmask &&
  flatNormLeqPs a b maxLevelParams

theorem xMaxLeftLeC (a b : Nat) : a ≤ xMax a b := by
  rw [xMaxEqCond]
  cases h : Nat.blt b a with
  | true => exact Nat.le_refl a
  | false =>
    cases Nat.lt_or_ge b a with
    | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [h]; exact Bool.noConfusion)
    | inr hGe => exact hGe

theorem xMaxRightLeC (a b : Nat) : b ≤ xMax a b := by
  rw [xMaxEqCond]
  cases h : Nat.blt b a with
  | true => exact Nat.le_of_lt (natBltTrueIff.mp h)
  | false => exact Nat.le_refl b

theorem xMaxLubC {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : xMax a b ≤ c := by
  rw [xMaxEqCond]
  cases Nat.blt b a with
  | true => exact ha
  | false => exact hb

theorem evalFlatPsZero (val : Nat → Nat) (ks : Nat → Nat) :
    ∀ n : Nat, evalFlatPs val 0 ks n = 0
  | 0 => rfl
  | p + 1 => by
    unfold evalFlatPs
    rw [bitAtZeroFalse p]
    exact evalFlatPsZero val ks p

theorem evalFlatNormZero (val : Nat → Nat) : evalFlatNorm val flatNormZero = 0 := by
  unfold evalFlatNorm flatNormZero
  rw [evalFlatPsZero]
  rfl

theorem evalFlatPsPow2 (val : Nat → Nat) (p : Nat) :
    ∀ n : Nat, evalFlatPs val (pow2 p) (fun _ => 0) n = cond (Nat.blt p n) (val p) 0
  | 0 => rfl
  | q + 1 => by
    unfold evalFlatPs
    have ih := evalFlatPsPow2 val p q
    rw [ih]
    cases Nat.lt_or_ge p q with
    | inl hLt =>
      have hNe : q ≠ p := Nat.ne_of_gt hLt
      rw [bitAtPow2Ne p q hNe]
      dsimp only [cond]
      rw [natBltTrueOfLt hLt, natBltTrueOfLt (Nat.lt_trans hLt (Nat.lt_succ_self q))]
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        subst hEq
        rw [bitAtPow2Self q, natBltFalseOfLe (Nat.le_refl q), natBltTrueOfLt (Nat.lt_succ_self q)]
        dsimp only [cond]
        rw [Nat.add_zero]
        cases val q <;> rfl
      | inr hGt =>
        have hNe : q ≠ p := Nat.ne_of_lt hGt
        rw [bitAtPow2Ne p q hNe]
        dsimp only [cond]
        rw [natBltFalseOfLe (Nat.le_of_lt hGt), natBltFalseOfLe hGt]

/-- Valuation `val` agrees with branch bitmasks `(splitMask, posMask)` on `0..15`. -/
def BranchMatchMask (splitMask posMask : Nat) (val : Nat → Nat) : Prop :=
  ∀ p, p < maxLevelParams → bitAt splitMask p = true →
    (bitAt posMask p = false → val p = 0) ∧
    (bitAt posMask p = true → 1 ≤ val p)

theorem evalFlatNormParam (val : Nat → Nat) (splitMask posMask p : Nat)
    (hp : p < maxLevelParams) (hMatch : BranchMatchMask splitMask posMask val) :
    evalFlatNorm val (flatNormParam p splitMask posMask) = val p := by
  unfold flatNormParam
  cases hSp : bitAt splitMask p with
  | false =>
    unfold evalFlatNorm
    dsimp only [cond]
    rw [evalFlatPsPow2 val p maxLevelParams, natBltTrueOfLt hp]
    rfl
  | true =>
    cases hPos : bitAt posMask p with
    | false =>
      dsimp only [cond]
      rw [evalFlatNormZero]
      exact ((hMatch p hp hSp).1 hPos).symm
    | true =>
      unfold evalFlatNorm
      dsimp only [cond]
      rw [evalFlatPsPow2 val p maxLevelParams, natBltTrueOfLt hp]
      dsimp only [cond]
      have h1 := (hMatch p hp hSp).2 hPos
      rw [xMaxEqCond, natBltFalseOfLe h1]
      rfl

theorem evalFlatNormSuccAux (val : Nat → Nat) (pmask : Nat) (ks : Nat → Nat) :
    ∀ n c : Nat,
      xMax (c + 1) (evalFlatPs val pmask (fun p => cond (bitAt pmask p) (ks p + 1) 0) n) =
        xMax c (evalFlatPs val pmask ks n) + 1
  | 0, c => by
    change xMax (c + 1) 0 = xMax c 0 + 1
    cases c <;> rfl
  | q + 1, c => by
    unfold evalFlatPs
    cases hB : bitAt pmask q with
    | false =>
      dsimp only [cond]
      exact evalFlatNormSuccAux val pmask ks q c
    | true =>
      dsimp only [cond]
      have hSwap1 : ∀ x y z : Nat, xMax x (xMax y z) = xMax (xMax x y) z := by
        intro x y z
        apply Nat.le_antisymm
        · exact xMaxLubC (Nat.le_trans (xMaxLeftLeC x y) (xMaxLeftLeC _ z))
            (xMaxLubC (Nat.le_trans (xMaxRightLeC x y) (xMaxLeftLeC _ z)) (xMaxRightLeC _ z))
        · exact xMaxLubC (xMaxLubC (xMaxLeftLeC x _) (Nat.le_trans (xMaxLeftLeC y z) (xMaxRightLeC x _)))
            (Nat.le_trans (xMaxRightLeC y z) (xMaxRightLeC x _))
      rw [hSwap1 (c + 1) (val q + (ks q + 1)) _, hSwap1 c (val q + ks q) _]
      have hStep : xMax (c + 1) (val q + (ks q + 1)) = xMax c (val q + ks q) + 1 := rfl
      rw [hStep]
      exact evalFlatNormSuccAux val pmask ks q (xMax c (val q + ks q))

theorem evalFlatNormSucc (val : Nat → Nat) (a : FlatNorm) :
    evalFlatNorm val (flatNormSucc a) = evalFlatNorm val a + 1 :=
  evalFlatNormSuccAux val a.pmask a.ks maxLevelParams a.c

theorem evalFlatPsMaxAux (val : Nat → Nat) (a b : FlatNorm) :
    ∀ n : Nat, n ≤ maxLevelParams →
      evalFlatPs val (bitOr64 a.pmask b.pmask) (flatNormMax a b).ks n =
        xMax (evalFlatPs val a.pmask a.ks n) (evalFlatPs val b.pmask b.ks n)
  | 0, _ => rfl
  | q + 1, hLe => by
    unfold evalFlatPs
    have hq16 : q < maxLevelParams := hLe
    have hq64 : q < 64 := Nat.lt_trans hq16 (natBltTrueIff.mp rfl)
    have hOr : bitAt (bitOr64 a.pmask b.pmask) q = (bitAt a.pmask q || bitAt b.pmask q) :=
      bitAtBitOrN 64 a.pmask b.pmask q hq64
    rw [hOr]
    have ih := evalFlatPsMaxAux val a b q (Nat.le_of_lt hq16)
    rw [ih]
    unfold flatNormMax
    dsimp only
    cases hA : bitAt a.pmask q with
    | false =>
      cases hB : bitAt b.pmask q with
      | false => rfl
      | true =>
        dsimp only [cond, Bool.false_or]
        apply Nat.le_antisymm
        · exact xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _))
            (xMaxLubC (xMaxLeftLeC _ _) (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))
        · exact xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _))
            (xMaxLubC (xMaxLeftLeC _ _) (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))
    | true =>
      cases hB : bitAt b.pmask q with
      | false =>
        dsimp only [cond, Bool.true_or]
        apply Nat.le_antisymm
        · exact xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxLeftLeC _ _))
            (xMaxLubC (Nat.le_trans (xMaxRightLeC _ _) (xMaxLeftLeC _ _)) (xMaxRightLeC _ _))
        · exact xMaxLubC (xMaxLubC (xMaxLeftLeC _ _) (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _)))
            (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _))
      | true =>
        dsimp only [cond, Bool.true_or]
        have hDist : val q + xMax (a.ks q) (b.ks q) = xMax (val q + a.ks q) (val q + b.ks q) := by
          rw [xMaxEqCond (a.ks q) (b.ks q), xMaxEqCond (val q + a.ks q) (val q + b.ks q)]
          cases hCmp : Nat.blt (b.ks q) (a.ks q) with
          | true =>
            have h1 : val q + b.ks q < val q + a.ks q := Nat.add_lt_add_left (natBltTrueIff.mp hCmp) (val q)
            rw [natBltTrueOfLt h1]; rfl
          | false =>
            have hGe : a.ks q ≤ b.ks q := by
              cases Nat.lt_or_ge (b.ks q) (a.ks q) with
              | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [hCmp]; exact Bool.noConfusion)
              | inr hG => exact hG
            rw [natBltFalseOfLe (Nat.add_le_add_left hGe (val q))]; rfl
        rw [hDist]
        apply Nat.le_antisymm
        · exact xMaxLubC
            (xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxLeftLeC _ _))
              (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _)))
            (xMaxLubC (Nat.le_trans (xMaxRightLeC _ _) (xMaxLeftLeC _ _))
              (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))
        · exact xMaxLubC
            (xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxLeftLeC _ _))
              (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _)))
            (xMaxLubC (Nat.le_trans (xMaxRightLeC _ _) (xMaxLeftLeC _ _))
              (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))

theorem evalFlatNormMax (val : Nat → Nat) (a b : FlatNorm) :
    evalFlatNorm val (flatNormMax a b) = xMax (evalFlatNorm val a) (evalFlatNorm val b) := by
  unfold evalFlatNorm
  have hPs := evalFlatPsMaxAux val a b maxLevelParams (Nat.le_refl maxLevelParams)
  change xMax (xMax a.c b.c) (evalFlatPs val (bitOr64 a.pmask b.pmask) (flatNormMax a b).ks maxLevelParams) = _
  rw [hPs]
  apply Nat.le_antisymm
  · exact xMaxLubC
      (xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxLeftLeC _ _))
        (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _)))
      (xMaxLubC (Nat.le_trans (xMaxRightLeC _ _) (xMaxLeftLeC _ _))
        (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))
  · exact xMaxLubC
      (xMaxLubC (Nat.le_trans (xMaxLeftLeC _ _) (xMaxLeftLeC _ _))
        (Nat.le_trans (xMaxLeftLeC _ _) (xMaxRightLeC _ _)))
      (xMaxLubC (Nat.le_trans (xMaxRightLeC _ _) (xMaxLeftLeC _ _))
        (Nat.le_trans (xMaxRightLeC _ _) (xMaxRightLeC _ _)))

theorem flatNormLeqPsSound (val : Nat → Nat) (a b : FlatNorm) :
    ∀ n : Nat, flatNormLeqPs a b n = true →
      evalFlatPs val a.pmask a.ks n ≤ evalFlatPs val b.pmask b.ks n
  | 0, _ => Nat.le_refl 0
  | q + 1, h => by
    unfold flatNormLeqPs at h
    have ⟨hRec, hQ⟩ := andTrueIff.mp h
    have ih := flatNormLeqPsSound val a b q hRec
    unfold evalFlatPs
    cases hA : bitAt a.pmask q with
    | false =>
      dsimp only [cond]
      cases hB : bitAt b.pmask q with
      | false => exact ih
      | true => exact Nat.le_trans ih (xMaxRightLeC _ _)
    | true =>
      rw [hA] at hQ
      have ⟨hB, hK⟩ := andTrueIff.mp hQ
      rw [hB]
      dsimp only [cond]
      exact xMaxMono (Nat.add_le_add_left ((natBleTrueIff _ _).mp hK) (val q)) ih

theorem flatNormLeqSound (val : Nat → Nat) {a b : FlatNorm} (h : flatNormLeq a b = true) :
    evalFlatNorm val a ≤ evalFlatNorm val b := by
  unfold flatNormLeq at h
  have ⟨h12, hPs⟩ := andTrueIff.mp h
  have ⟨hC, _⟩ := andTrueIff.mp h12
  exact xMaxMono ((natBleTrueIff _ _).mp hC) (flatNormLeqPsSound val a b maxLevelParams hPs)

theorem flatNormIsZeroSound (val : Nat → Nat) {a : FlatNorm}
    (hC : a.c = 0) (hM : a.pmask = 0) : evalFlatNorm val a = 0 := by
  unfold evalFlatNorm
  rw [hC, hM, evalFlatPsZero]
  rfl

/-! ### Branching DAG Decider Specification & Soundness -/

/-- Bottom-up concrete evaluation of `nodes` under valuation `val` with `u64` overflow check. -/
def evalLevelDagStep (val : Nat → Nat) (n : LevelNode) (prev : List Nat) : Option Nat :=
  if natEq n.tag 0 then some 0
  else if natEq n.tag 1 then
    let v := val n.a
    cond (Nat.blt v u64Mod) (some v) none
  else if natEq n.tag 2 then
    match listGetOpt prev n.a with
    | none => none
    | some va => cond (Nat.blt va u64MaxVal) (some (va + 1)) none
  else if natEq n.tag 3 then
    match listGetOpt prev n.a with
    | none => none
    | some va =>
      match listGetOpt prev n.b with
      | none => none
      | some vb => some (xMax va vb)
  else if natEq n.tag 4 then
    match listGetOpt prev n.a with
    | none => none
    | some va =>
      match listGetOpt prev n.b with
      | none => none
      | some vb => some (imaxNat va vb)
  else none

def evalLevelDagAux (val : Nat → Nat) : List LevelNode → List Nat → Option (List Nat)
  | [], acc => some acc
  | n :: rest, acc =>
    match evalLevelDagStep val n acc with
    | none => none
    | some v => evalLevelDagAux val rest (acc ++ [v])

def evalLevelDag (val : Nat → Nat) (nodes : List LevelNode) : Option (List Nat) :=
  evalLevelDagAux val nodes []

def flatNormSuccOkPs (na : FlatNorm) : Nat → Bool
  | 0 => true
  | p + 1 =>
    flatNormSuccOkPs na p && (!(bitAt na.pmask p) || Nat.blt (na.ks p) u64MaxVal)

def flatNormSuccOk (na : FlatNorm) : Bool :=
  Nat.blt na.c u64MaxVal && flatNormSuccOkPs na maxLevelParams

/-- Single node step of symbolic branch evaluation (returning `none` on `u64` overflow,
    `some none` on ambiguous `imax`, `some (some fn)` on resolved `FlatNorm`). -/
def evalBranchNodeStep (splitMask posMask : Nat) (n : LevelNode)
    (prev : List (Option FlatNorm)) : Option (Option FlatNorm) :=
  if natEq n.tag 0 then some (some flatNormZero)
  else if natEq n.tag 1 then some (some (flatNormParam n.a splitMask posMask))
  else if natEq n.tag 2 then
    match listGetOpt prev n.a with
    | none => none
    | some none => some none
    | some (some na) =>
      cond (flatNormSuccOk na) (some (some (flatNormSucc na))) none
  else if natEq n.tag 3 then
    match listGetOpt prev n.a with
    | none => none
    | some oa =>
      match listGetOpt prev n.b with
      | none => none
      | some ob =>
        match oa with
        | none => some none
        | some na =>
          match ob with
          | none => some none
          | some nb => some (some (flatNormMax na nb))
  else if natEq n.tag 4 then
    match listGetOpt prev n.b with
    | none => none
    | some none => some none
    | some (some nb) =>
      if natEq nb.c 0 && natEq nb.pmask 0 then some (some flatNormZero)
      else if Nat.ble 1 nb.c then
        match listGetOpt prev n.a with
        | some (some na) => some (some (flatNormMax na nb))
        | some none => some none
        | none => none
      else some none
  else none

def evalBranchDagAux (splitMask posMask : Nat) :
    List LevelNode → List (Option FlatNorm) → Option (List (Option FlatNorm))
  | [], acc => some acc
  | n :: rest, acc =>
    match evalBranchNodeStep splitMask posMask n acc with
    | none => none
    | some res => evalBranchDagAux splitMask posMask rest (acc ++ [res])

def evalBranchDag (splitMask posMask : Nat) (nodes : List LevelNode) :
    Option (List (Option FlatNorm)) :=
  evalBranchDagAux splitMask posMask nodes []

theorem listGetOptAppendLeft {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → listGetOpt (xs ++ ys) i = listGetOpt xs i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => listGetOptAppendLeft xs ys i (Nat.lt_of_succ_lt_succ h)

theorem listGetOptAppendSelf {α : Type} :
    ∀ (xs : List α) (x : α), listGetOpt (xs ++ [x]) xs.length = some x
  | [], _ => rfl
  | _ :: xs, x => listGetOptAppendSelf xs x

theorem listLengthAppend {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

theorem evalBranchNodeStepSound (nodes : List LevelNode) (hWf : levelDagWf nodes = true)
    (splitMask posMask : Nat) (val : Nat → Nat) (hMatch : BranchMatchMask splitMask posMask val)
    (i : Nat) (n : LevelNode) (prev : List (Option FlatNorm))
    (_hLen : prev.length = i) (hGet : listGetOpt nodes i = some n)
    (hPrev : ∀ j fn, j < i → listGetOpt prev j = some (some fn) →
      evalFlatNorm val fn = evalLevel val (decodeLevel nodes j))
    (res : Option FlatNorm) (hStep : evalBranchNodeStep splitMask posMask n prev = some res) :
    ∀ fn, res = some fn → evalFlatNorm val fn = evalLevel val (decodeLevel nodes i) := by
  intro fn hEq
  subst hEq
  rw [decodeLevelUnfold hWf hGet]
  have hNWf := levelDagWfNode hWf hGet
  unfold evalBranchNodeStep at hStep
  cases hTag : n.tag with
  | zero =>
    rw [hTag] at hStep
    injection hStep with hS; injection hS with hF
    rw [← hF]; exact evalFlatNormZero val
  | succ t1 =>
    cases t1 with
    | zero =>
      rw [hTag] at hStep
      injection hStep with hS; injection hS with hF
      rw [← hF]
      exact evalFlatNormParam val splitMask posMask n.a (levelNodeWfParam hTag hNWf) hMatch
    | succ t2 =>
      cases t2 with
      | zero =>
        rw [hTag] at hStep
        have hAi := levelNodeWfSucc hTag hNWf
        change (match listGetOpt prev n.a with
          | none => none | some none => some none
          | some (some na) =>
            cond (flatNormSuccOk na) (some (some (flatNormSucc na))) none) = some (some fn) at hStep
        cases hGa : listGetOpt prev n.a with
        | none => rw [hGa] at hStep; cases hStep
        | some oa =>
          rw [hGa] at hStep
          cases oa with
          | none => cases hStep
          | some na =>
            dsimp only at hStep
            cases hOk : flatNormSuccOk na with
            | false => rw [hOk] at hStep; cases hStep
            | true =>
              rw [hOk] at hStep; dsimp only [cond] at hStep
              injection hStep with hS; injection hS with hF
              rw [← hF, evalFlatNormSucc, hPrev n.a na hAi hGa]; rfl
      | succ t3 =>
        cases t3 with
        | zero =>
          rw [hTag] at hStep
          have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
          change (match listGetOpt prev n.a with
            | none => none
            | some oa =>
              match listGetOpt prev n.b with
              | none => none
              | some ob =>
                match oa with
                | none => some none
                | some na => match ob with | none => some none | some nb => some (some (flatNormMax na nb))) = some (some fn) at hStep
          cases hGa : listGetOpt prev n.a with
          | none => rw [hGa] at hStep; cases hStep
          | some oa =>
            rw [hGa] at hStep
            cases hGb : listGetOpt prev n.b with
            | none => rw [hGb] at hStep; cases oa <;> cases hStep
            | some ob =>
              rw [hGb] at hStep
              cases oa with
              | none => cases hStep
              | some na =>
                cases ob with
                | none => cases hStep
                | some nb =>
                  injection hStep with hS; injection hS with hF
                  rw [← hF, evalFlatNormMax, hPrev n.a na hAi hGa, hPrev n.b nb hBi hGb]; rfl
        | succ t4 =>
          cases t4 with
          | zero =>
            rw [hTag] at hStep
            have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
            change (match listGetOpt prev n.b with
              | none => none | some none => some none
              | some (some nb) =>
                if natEq nb.c 0 && natEq nb.pmask 0 then some (some flatNormZero)
                else if Nat.ble 1 nb.c then
                  match listGetOpt prev n.a with
                  | some (some na) => some (some (flatNormMax na nb))
                  | some none => some none | none => none
                else some none) = some (some fn) at hStep
            cases hGb : listGetOpt prev n.b with
            | none => rw [hGb] at hStep; cases hStep
            | some ob =>
              rw [hGb] at hStep
              cases ob with
              | none => cases hStep
              | some nb =>
                dsimp only at hStep
                have hValB := hPrev n.b nb hBi hGb
                cases hZ : (natEq nb.c 0 && natEq nb.pmask 0) with
                | true =>
                  rw [hZ, if_pos rfl] at hStep
                  injection hStep with hS; injection hS with hF
                  rw [← hF, evalFlatNormZero]
                  have ⟨hC0, hM0⟩ := andTrueIff.mp hZ
                  have hB0 : evalLevel val (decodeLevel nodes n.b) = 0 :=
                    hValB.symm.trans (flatNormIsZeroSound val (natEqSound hC0) (natEqSound hM0))
                  change 0 = imaxNat (evalLevel val (decodeLevel nodes n.a)) (evalLevel val (decodeLevel nodes n.b))
                  rw [hB0]; rfl
                | false =>
                  rw [hZ, if_neg Bool.noConfusion] at hStep
                  cases hPos : Nat.ble 1 nb.c with
                  | false => rw [hPos, if_neg Bool.noConfusion] at hStep; cases hStep
                  | true =>
                    rw [hPos, if_pos rfl] at hStep
                    cases hGa : listGetOpt prev n.a with
                    | none => rw [hGa] at hStep; cases hStep
                    | some oa =>
                      rw [hGa] at hStep
                      cases oa with
                      | none => cases hStep
                      | some na =>
                        injection hStep with hS; injection hS with hF
                        rw [← hF, evalFlatNormMax, hPrev n.a na hAi hGa, hValB]
                        have hGe1 : 1 ≤ evalLevel val (decodeLevel nodes n.b) :=
                          Nat.le_trans ((natBleTrueIff 1 nb.c).mp hPos)
                            (hValB ▸ xMaxLeftLeC nb.c _)
                        change xMax (evalLevel val (decodeLevel nodes n.a)) (evalLevel val (decodeLevel nodes n.b)) =
                          imaxNat (evalLevel val (decodeLevel nodes n.a)) (evalLevel val (decodeLevel nodes n.b))
                        cases hEv : evalLevel val (decodeLevel nodes n.b) with
                        | zero => rw [hEv] at hGe1; exact absurd hGe1 (Nat.not_succ_le_zero 0)
                        | succ k => rfl
          | succ _ =>
            rw [hTag] at hStep
            cases hStep

theorem evalBranchDagAuxSound (nodes : List LevelNode) (hWf : levelDagWf nodes = true)
    (splitMask posMask : Nat) (val : Nat → Nat) (hMatch : BranchMatchMask splitMask posMask val) :
    ∀ (rest : List LevelNode) (acc out : List (Option FlatNorm)),
      (∀ k n, listGetOpt rest k = some n → listGetOpt nodes (acc.length + k) = some n) →
      (∀ j fn, j < acc.length → listGetOpt acc j = some (some fn) →
        evalFlatNorm val fn = evalLevel val (decodeLevel nodes j)) →
      evalBranchDagAux splitMask posMask rest acc = some out →
      out.length = acc.length + rest.length ∧
      (∀ j fn, j < out.length → listGetOpt out j = some (some fn) →
        evalFlatNorm val fn = evalLevel val (decodeLevel nodes j))
  | [], acc, out, _, hPrev, hEq => by
    injection hEq with hO
    rw [← hO]
    exact ⟨(Nat.add_zero acc.length).symm, hPrev⟩
  | n :: rest, acc, out, hAlign, hPrev, hEq => by
    unfold evalBranchDagAux at hEq
    cases hStep : evalBranchNodeStep splitMask posMask n acc with
    | none => rw [hStep] at hEq; cases hEq
    | some res =>
      rw [hStep] at hEq
      have hGetN : listGetOpt nodes acc.length = some n := by
        have h := hAlign 0 n rfl
        rw [Nat.add_zero] at h
        exact h
      have hStepSound := evalBranchNodeStepSound nodes hWf splitMask posMask val hMatch
        acc.length n acc rfl hGetN hPrev res hStep
      have hNextPrev : ∀ j fn, j < (acc ++ [res]).length →
          listGetOpt (acc ++ [res]) j = some (some fn) →
          evalFlatNorm val fn = evalLevel val (decodeLevel nodes j) := by
        intro j fn hj hGetJ
        rw [listLengthAppend] at hj
        cases Nat.lt_or_ge j acc.length with
        | inl hLt =>
          rw [listGetOptAppendLeft acc [res] j hLt] at hGetJ
          exact hPrev j fn hLt hGetJ
        | inr hGe =>
          have hEqJ : j = acc.length := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEqJ
          rw [listGetOptAppendSelf acc res] at hGetJ
          injection hGetJ with hRes
          exact hStepSound fn hRes
      have hNextAlign : ∀ k m, listGetOpt rest k = some m →
          listGetOpt nodes ((acc ++ [res]).length + k) = some m := by
        intro k m hRk
        rw [listLengthAppend]
        change listGetOpt nodes ((acc.length + 1) + k) = some m
        rw [Nat.add_assoc acc.length 1 k, Nat.add_comm 1 k, ← Nat.add_assoc acc.length k 1]
        exact hAlign (k + 1) m hRk
      have ⟨hLen, hOut⟩ := evalBranchDagAuxSound nodes hWf splitMask posMask val hMatch
        rest (acc ++ [res]) out hNextAlign hNextPrev hEq
      rw [listLengthAppend] at hLen
      have hLen' : out.length = acc.length + (rest.length + 1) := by
        change out.length = acc.length + 1 + rest.length at hLen
        rw [hLen, Nat.add_assoc, Nat.add_comm 1 rest.length]
      exact ⟨hLen', hOut⟩

theorem evalBranchDagSound {nodes : List LevelNode} {splitMask posMask : Nat}
    {val : Nat → Nat} {out : List (Option FlatNorm)}
    (hWf : levelDagWf nodes = true)
    (hMatch : BranchMatchMask splitMask posMask val)
    (hRun : evalBranchDag splitMask posMask nodes = some out) :
    out.length = nodes.length ∧
    ∀ j fn, j < out.length → listGetOpt out j = some (some fn) →
      evalFlatNorm val fn = evalLevel val (decodeLevel nodes j) := by
  have ⟨hLen, hSound⟩ := evalBranchDagAuxSound nodes hWf splitMask posMask val hMatch
    nodes [] out (fun k n h => by change listGetOpt nodes (0 + k) = some n; rw [Nat.zero_add]; exact h)
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) hRun
  change out.length = 0 + nodes.length at hLen
  rw [Nat.zero_add] at hLen
  exact ⟨hLen, hSound⟩

/-! ### Split-Bit Mask Extraction, Branch Enumeration & Top-Level Decider Soundness -/

def extractSplitListFrom (splitMask : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let prev := extractSplitListFrom splitMask n
    cond (bitAt splitMask n) (prev ++ [n]) prev

def extractSplitList (splitMask : Nat) : List Nat :=
  extractSplitListFrom splitMask maxLevelParams

def buildPosMaskAux (splitList : List Nat) (branch : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let acc' :=
      match listGetOpt splitList j with
      | some p => cond (bitAt branch j) (bitOr64 acc (pow2 p)) acc
      | none => acc
    buildPosMaskAux splitList branch j acc'

def buildPosMask (splitList : List Nat) (branch : Nat) : Nat :=
  buildPosMaskAux splitList branch splitList.length 0

/-- Construct the branch index `< 2^(splitList.length)` corresponding to a valuation `val`. -/
def branchOfValAux (val : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, j =>
    let rest := branchOfValAux val ps (j + 1)
    cond (Nat.blt 0 (val p)) (bitOr64 rest (pow2 j)) rest

def branchOfVal (val : Nat → Nat) (splitList : List Nat) : Nat :=
  branchOfValAux val splitList 0

theorem extractSplitListFromSpec (splitMask : Nat) :
    ∀ n : Nat,
      (∀ j p, listGetOpt (extractSplitListFrom splitMask n) j = some p →
        p < n ∧ bitAt splitMask p = true) ∧
      (∀ p, p < n → bitAt splitMask p = true →
        ∃ j, j < (extractSplitListFrom splitMask n).length ∧
          listGetOpt (extractSplitListFrom splitMask n) j = some p) := by
  intro n
  induction n with
  | zero => exact ⟨(fun _ _ h => by cases h), (fun _ h _ => absurd h (Nat.not_lt_zero _))⟩
  | succ n ih =>
    have ⟨ih1, ih2⟩ := ih
    have hStep : extractSplitListFrom splitMask (n + 1) =
        cond (bitAt splitMask n) (extractSplitListFrom splitMask n ++ [n]) (extractSplitListFrom splitMask n) := rfl
    cases hBit : bitAt splitMask n with
    | false =>
      have hEqL : extractSplitListFrom splitMask (n + 1) = extractSplitListFrom splitMask n := by
        rw [hStep, hBit]; rfl
      refine ⟨fun j p hG => ?_, fun p hp hBp => ?_⟩
      · rw [hEqL] at hG
        have ⟨hLt, hT⟩ := ih1 j p hG
        exact ⟨Nat.lt_trans hLt (Nat.lt_succ_self n), hT⟩
      · rw [hEqL]
        cases Nat.lt_or_ge p n with
        | inl hLt => exact ih2 p hLt hBp
        | inr hGe =>
          have hEq : p = n := Nat.le_antisymm (Nat.le_of_lt_succ hp) hGe
          subst hEq; rw [hBit] at hBp; exact Bool.noConfusion hBp
    | true =>
      let prev := extractSplitListFrom splitMask n
      have hEqL : extractSplitListFrom splitMask (n + 1) = prev ++ [n] := by
        rw [hStep, hBit]; rfl
      refine ⟨fun j p hG => ?_, fun p hp hBp => ?_⟩
      · rw [hEqL] at hG
        cases Nat.lt_or_ge j prev.length with
        | inl hLt =>
          rw [listGetOptAppendLeft prev [n] j hLt] at hG
          have ⟨hPn, hT⟩ := ih1 j p hG
          exact ⟨Nat.lt_trans hPn (Nat.lt_succ_self n), hT⟩
        | inr hGe =>
          cases Nat.eq_or_lt_of_le hGe with
          | inl hEq =>
            subst hEq
            rw [listGetOptAppendSelf prev n] at hG
            injection hG with hP
            rw [← hP]
            exact ⟨Nat.lt_succ_self n, hBit⟩
          | inr hGt =>
            have hNone : listGetOpt (prev ++ [n]) j = none := by
              have hG2 : (prev ++ [n]).length ≤ j := by
                rw [listLengthAppend]
                exact hGt
              have aux2 : ∀ (xs : List Nat) (k : Nat), xs.length ≤ k → listGetOpt xs k = none := by
                intro xs
                induction xs with
                | nil => intro _ _; rfl
                | cons _ ys ihy =>
                  intro k hk
                  cases k with
                  | zero => exact absurd hk (Nat.not_succ_le_zero _)
                  | succ k' => exact ihy k' (Nat.le_of_succ_le_succ hk)
              exact aux2 (prev ++ [n]) j hG2
            rw [hNone] at hG; cases hG
      · rw [hEqL]
        cases Nat.lt_or_ge p n with
        | inl hLt =>
          obtain ⟨j, hj, hG⟩ := ih2 p hLt hBp
          refine ⟨j, ?_, ?_⟩
          · rw [listLengthAppend]; exact Nat.lt_trans hj (Nat.lt_succ_self _)
          · rw [listGetOptAppendLeft prev [n] j hj]; exact hG
        | inr hGe =>
          have hEq : p = n := Nat.le_antisymm (Nat.le_of_lt_succ hp) hGe
          subst hEq
          refine ⟨prev.length, ?_, listGetOptAppendSelf prev p⟩
          rw [listLengthAppend]; exact Nat.lt_succ_self prev.length

theorem extractSplitListLenLe (splitMask : Nat) :
    ∀ n : Nat, (extractSplitListFrom splitMask n).length ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold extractSplitListFrom
    cases bitAt splitMask n with
    | false => exact Nat.le_trans (extractSplitListLenLe splitMask n) (Nat.le_succ n)
    | true =>
      dsimp only [cond]
      rw [listLengthAppend]
      exact Nat.succ_le_succ (extractSplitListLenLe splitMask n)

theorem extractSplitListNoDup (splitMask : Nat) :
    ∀ n j1 j2 p1 p2 : Nat,
      listGetOpt (extractSplitListFrom splitMask n) j1 = some p1 →
      listGetOpt (extractSplitListFrom splitMask n) j2 = some p2 →
      j1 < j2 → p1 < p2
  | 0, _, _, _, _, h1, _, _ => by cases h1
  | n + 1, j1, j2, p1, p2, h1, h2, hLt => by
    unfold extractSplitListFrom at h1 h2
    cases hB : bitAt splitMask n with
    | false =>
      rw [hB] at h1 h2; dsimp only [cond] at h1 h2
      exact extractSplitListNoDup splitMask n j1 j2 p1 p2 h1 h2 hLt
    | true =>
      rw [hB] at h1 h2; dsimp only [cond] at h1 h2
      let prev := extractSplitListFrom splitMask n
      have hGetLt : ∀ (xs : List Nat) (k v : Nat), listGetOpt xs k = some v → k < xs.length := by
        intro xs
        induction xs with
        | nil => intro _ _ h; cases h
        | cons _ ys ih =>
          intro k v h
          cases k with
          | zero => exact Nat.zero_lt_succ _
          | succ k' => exact Nat.succ_lt_succ (ih k' v h)
      have hJ2Len := hGetLt (prev ++ [n]) j2 p2 h2
      rw [listLengthAppend] at hJ2Len
      have hJ1Prev : j1 < prev.length := Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ hJ2Len)
      rw [listGetOptAppendLeft prev [n] j1 hJ1Prev] at h1
      cases Nat.lt_or_ge j2 prev.length with
      | inl hJ2Prev =>
        rw [listGetOptAppendLeft prev [n] j2 hJ2Prev] at h2
        exact extractSplitListNoDup splitMask n j1 j2 p1 p2 h1 h2 hLt
      | inr hJ2Ge =>
        have hEq : j2 = prev.length := Nat.le_antisymm (Nat.le_of_lt_succ hJ2Len) hJ2Ge
        subst hEq
        rw [listGetOptAppendSelf prev n] at h2
        injection h2 with hP2
        rw [← hP2]
        exact ((extractSplitListFromSpec splitMask n).1 j1 p1 h1).1

theorem branchOfValAuxLt (val : Nat → Nat) :
    ∀ (ps : List Nat) (j : Nat), j + ps.length ≤ 16 →
      branchOfValAux val ps j < pow2 (j + ps.length)
  | [], j, _ => by
    change 0 < pow2 (j + 0)
    rw [Nat.add_zero]; exact pow2Pos j
  | p :: ps, j, hLe => by
    unfold branchOfValAux
    have hLe' : (j + 1) + ps.length ≤ 16 := by
      rw [Nat.add_assoc j 1 ps.length, Nat.add_comm 1 ps.length, ← Nat.add_assoc j ps.length 1]
      exact hLe
    have ih := branchOfValAuxLt val ps (j + 1) hLe'
    have hEqPow : j + (ps.length + 1) = (j + 1) + ps.length := by
      rw [Nat.add_assoc j 1 ps.length, Nat.add_comm 1 ps.length, ← Nat.add_assoc j ps.length 1]
    change (let rest := branchOfValAux val ps (j + 1);
      cond (Nat.blt 0 (val p)) (bitOr64 rest (pow2 j)) rest) < pow2 (j + (ps.length + 1))
    rw [hEqPow]
    dsimp only
    cases Nat.blt 0 (val p) with
    | false => exact ih
    | true =>
      dsimp only [cond]
      have hPowLt : pow2 j < pow2 ((j + 1) + ps.length) :=
        pow2LtOfLt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right (j + 1) ps.length))
      exact bitOr64LtPow2 (Nat.le_trans hLe' (natBleTrueIff 16 64 |>.mp rfl)) ih hPowLt

theorem bitAtBranchOfValAux (val : Nat → Nat) :
    ∀ (ps : List Nat) (base k : Nat), base + ps.length ≤ 16 →
      bitAt (branchOfValAux val ps base) k =
        if Nat.ble base k then
          match listGetOpt ps (k - base) with
          | some p => Nat.blt 0 (val p)
          | none => false
        else false
  | [], base, k, _ => by
    unfold branchOfValAux
    rw [bitAtZeroFalse k]
    cases Nat.ble base k <;> rfl
  | p :: ps, base, k, hLe => by
    unfold branchOfValAux
    have hLe' : (base + 1) + ps.length ≤ 16 := by
      rw [Nat.add_assoc base 1 ps.length, Nat.add_comm 1 ps.length, ← Nat.add_assoc base ps.length 1]
      exact hLe
    have ih := bitAtBranchOfValAux val ps (base + 1) k hLe'
    cases hLt : Nat.blt k base with
    | true =>
      have hKltB : k < base := natBltTrueIff.mp hLt
      have hKltB1 : k < base + 1 := Nat.lt_trans hKltB (Nat.lt_succ_self base)
      rw [natBleFalseOfGt hKltB]
      rw [if_neg Bool.noConfusion]
      rw [natBleFalseOfGt hKltB1, if_neg Bool.noConfusion] at ih
      cases Nat.blt 0 (val p) with
      | false => exact ih
      | true =>
        dsimp only [cond]
        have hk64 : k < 64 := Nat.lt_trans hKltB (Nat.lt_of_le_of_lt (Nat.le_add_right base _) (Nat.lt_of_le_of_lt hLe (natBltTrueIff.mp rfl)))
        unfold bitOr64
        rw [bitAtBitOrN 64 _ _ k hk64, ih, bitAtPow2Ne base k (Nat.ne_of_lt hKltB)]; rfl
    | false =>
      have hBle : base ≤ k := by
        cases Nat.lt_or_ge k base with
        | inl h => exact absurd (natBltTrueOfLt h) (by rw [hLt]; exact Bool.noConfusion)
        | inr h => exact h
      rw [natBleTrueOfLe hBle, if_pos rfl]
      cases Nat.eq_or_lt_of_le hBle with
      | inl hEq =>
        subst hEq
        rw [natBleFalseOfGt (Nat.lt_succ_self base), if_neg Bool.noConfusion] at ih
        rw [Nat.sub_self]
        change bitAt (cond (Nat.blt 0 (val p)) (bitOr64 (branchOfValAux val ps (base + 1)) (pow2 base)) (branchOfValAux val ps (base + 1))) base =
          Nat.blt 0 (val p)
        have hPos : bitAt (branchOfValAux val ps (base + 1)) base = false := ih
        cases hP : Nat.blt 0 (val p) with
        | false => exact hPos
        | true =>
          dsimp only [cond]
          have hb64 : base < 64 := Nat.lt_of_le_of_lt (Nat.le_add_right base _) (Nat.lt_of_le_of_lt hLe (natBltTrueIff.mp rfl))
          unfold bitOr64
          rw [bitAtBitOrN 64 _ _ base hb64, bitAtPow2Self base, Bool.or_true]
      | inr hGt =>
        have hB1le : base + 1 ≤ k := hGt
        rw [natBleTrueOfLe hB1le, if_pos rfl] at ih
        have hSub : k - base = (k - (base + 1)) + 1 := by
          have h1 : (k - (base + 1)) + (base + 1) = k := natSubAddCancel hB1le
          have h2 : ((k - (base + 1)) + 1) + base = k := by
            rw [Nat.add_assoc, Nat.add_comm 1 base, ← Nat.add_assoc]
            exact h1
          exact (congrArg (· - base) h2.symm).trans (addSubCancel ((k - (base + 1)) + 1) base)
        rw [hSub]
        change bitAt (cond (Nat.blt 0 (val p)) (bitOr64 (branchOfValAux val ps (base + 1)) (pow2 base)) (branchOfValAux val ps (base + 1))) k = _
        cases hPos : Nat.blt 0 (val p) with
        | false => exact ih
        | true =>
          dsimp only [cond]
          cases Nat.lt_or_ge k 64 with
          | inl hk64 =>
            unfold bitOr64
            rw [bitAtBitOrN 64 _ _ k hk64, bitAtPow2Ne base k (Nat.ne_of_gt hGt), Bool.or_false]
            exact ih
          | inr hk64 =>
            have hKge : ps.length ≤ k - (base + 1) := by
              have h1 : base + 1 + ps.length ≤ 16 := hLe'
              have h2 : base + 1 + ps.length ≤ k := Nat.le_trans h1 (Nat.le_trans (natBleTrueIff 16 64 |>.mp rfl) hk64)
              have h3 : (k - (base + 1)) + (base + 1) = k := natSubAddCancel hB1le
              have h4 : ps.length + (base + 1) ≤ (k - (base + 1)) + (base + 1) := by
                rw [Nat.add_comm ps.length (base + 1), h3]; exact h2
              exact natLeOfAddLeAddRight h4
            have hNone : listGetOpt ps (k - (base + 1)) = none := by
              have aux : ∀ (xs : List Nat) (m : Nat), xs.length ≤ m → listGetOpt xs m = none := by
                intro xs
                induction xs with
                | nil => intro _ _; rfl
                | cons _ ys ihy =>
                  intro m hm
                  cases m with
                  | zero => exact absurd hm (Nat.not_succ_le_zero _)
                  | succ m' => exact ihy m' (Nat.le_of_succ_le_succ hm)
              exact aux ps (k - (base + 1)) hKge
            change bitAt (bitOr64 (branchOfValAux val ps (base + 1)) (pow2 base)) k =
              match listGetOpt ps (k - (base + 1)) with | some p => Nat.blt 0 (val p) | none => false
            rw [hNone]
            have hBnd := branchOfValAuxLt val ps (base + 1) hLe'
            have hU : pow2 ((base + 1) + ps.length) ≤ u64Mod := by
              rw [← pow2Of64]; exact pow2Mono (Nat.le_trans hLe' (natBleTrueIff 16 64 |>.mp rfl))
            have hP : pow2 base < u64Mod := by
              rw [← pow2Of64]
              exact pow2LtOfLt (Nat.lt_of_le_of_lt (Nat.le_add_right base _) (Nat.lt_of_le_of_lt hLe (natBltTrueIff.mp rfl : 16 < 64)))
            exact bitAtFalseOfGe64 (bitOr64Lt (Nat.lt_of_lt_of_le hBnd hU) hP) hk64

def anyRangeMatch (splitList : List Nat) (branch p : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    anyRangeMatch splitList branch p k ||
    (bitAt branch k && match listGetOpt splitList k with | some q => natEq q p | none => false)

theorem bitAtBuildPosMaskAux (splitList : List Nat) (branch : Nat) :
    ∀ (k acc p : Nat), p < 16 →
      bitAt (buildPosMaskAux splitList branch k acc) p =
        (bitAt acc p || anyRangeMatch splitList branch p k)
  | 0, acc, p, _ => by
    unfold buildPosMaskAux anyRangeMatch
    rw [Bool.or_false]
  | k + 1, acc, p, hp => by
    unfold buildPosMaskAux anyRangeMatch
    have hp64 : p < 64 := Nat.lt_trans hp (natBltTrueIff.mp rfl)
    let step := match listGetOpt splitList k with
      | some q => cond (bitAt branch k) (bitOr64 acc (pow2 q)) acc
      | none => acc
    have ih := bitAtBuildPosMaskAux splitList branch k step p hp
    have hStepBit : bitAt step p =
        (bitAt acc p || (bitAt branch k && match listGetOpt splitList k with | some q => natEq q p | none => false)) := by
      show bitAt (match listGetOpt splitList k with
        | some q => cond (bitAt branch k) (bitOr64 acc (pow2 q)) acc
        | none => acc) p = _
      cases hGk : listGetOpt splitList k with
      | none =>
        rw [Bool.and_false, Bool.or_false]
      | some q =>
        dsimp only
        cases hBk : bitAt branch k with
        | false =>
          dsimp only [cond]
          rw [Bool.false_and, Bool.or_false]
        | true =>
          dsimp only [cond]
          rw [Bool.true_and]
          unfold bitOr64
          rw [bitAtBitOrN 64 acc (pow2 q) p hp64]
          cases hEq : natEq q p with
          | true => rw [natEqSound hEq, bitAtPow2Self p]
          | false => rw [bitAtPow2Ne q p (fun h => (natEqFalseIff.mp hEq) h.symm)]
    rw [ih, hStepBit]
    cases bitAt acc p <;> cases anyRangeMatch splitList branch p k <;>
      cases (bitAt branch k && match listGetOpt splitList k with | some q => natEq q p | none => false) <;> rfl

theorem anyRangeMatchOfSome (splitList : List Nat) (branch p : Nat) :
    ∀ (k j : Nat), j < k → listGetOpt splitList j = some p →
      (∀ j' q, j' < k → j' ≠ j → listGetOpt splitList j' = some q → q ≠ p) →
      anyRangeMatch splitList branch p k = bitAt branch j
  | 0, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj, hGetJ, hUniq => by
    unfold anyRangeMatch
    cases Nat.lt_or_ge j k with
    | inl hLt =>
      have ih := anyRangeMatchOfSome splitList branch p k j hLt hGetJ
        (fun j' q hj' hNe hG => hUniq j' q (Nat.lt_trans hj' (Nat.lt_succ_self k)) hNe hG)
      rw [ih]
      cases hGk : listGetOpt splitList k with
      | none => dsimp only; rw [Bool.and_false, Bool.or_false]
      | some q =>
        dsimp only
        have hNeQ : q ≠ p := hUniq k q (Nat.lt_succ_self k) (Nat.ne_of_gt hLt) hGk
        rw [natEqFalseOfNe hNeQ, Bool.and_false, Bool.or_false]
    | inr hGe =>
      have hEq : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
      subst hEq
      have hPrevFalse : ∀ m, m ≤ j → anyRangeMatch splitList branch p m = false := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hm
          unfold anyRangeMatch
          rw [ihm (Nat.le_trans (Nat.le_succ m') hm)]
          cases hGm : listGetOpt splitList m' with
          | none => dsimp only; rw [Bool.and_false]; rfl
          | some q =>
            dsimp only
            have hMltJ : m' < j := hm
            have hNeQ : q ≠ p := hUniq m' q (Nat.lt_trans hMltJ (Nat.lt_succ_self j)) (Nat.ne_of_lt hMltJ) hGm
            rw [natEqFalseOfNe hNeQ, Bool.and_false]; rfl
      rw [hPrevFalse j (Nat.le_refl j), hGetJ]
      dsimp only
      rw [natEqRefl p, Bool.and_true, Bool.false_or]

theorem branchMatchBuildPosMask (splitMask : Nat) (val : Nat → Nat) :
    let sl := extractSplitList splitMask
    let b := branchOfVal val sl
    b < pow2 sl.length ∧ BranchMatchMask splitMask (buildPosMask sl b) val := by
  let sl := extractSplitList splitMask
  let b := branchOfVal val sl
  have hLen : sl.length ≤ 16 := extractSplitListLenLe splitMask maxLevelParams
  have hBLt : b < pow2 sl.length := by
    have h := branchOfValAuxLt val sl 0 (by rw [Nat.zero_add]; exact hLen)
    rw [Nat.zero_add] at h
    exact h
  refine ⟨hBLt, ?_⟩
  intro p hp hSp
  obtain ⟨j, hj, hGetJ⟩ := (extractSplitListFromSpec splitMask maxLevelParams).2 p hp hSp
  have hUniq : ∀ j' q, j' < sl.length → j' ≠ j → listGetOpt sl j' = some q → q ≠ p := by
    intro j' q _ hNe hGj'
    cases Nat.lt_or_gt_of_ne hNe with
    | inl hLt => exact Nat.ne_of_lt (extractSplitListNoDup splitMask maxLevelParams j' j q p hGj' hGetJ hLt)
    | inr hGt => exact Nat.ne_of_gt (extractSplitListNoDup splitMask maxLevelParams j j' p q hGetJ hGj' hGt)
  have hBitPos : bitAt (buildPosMask sl b) p = Nat.blt 0 (val p) := by
    unfold buildPosMask
    rw [bitAtBuildPosMaskAux sl b sl.length 0 p hp, bitAtZeroFalse p, Bool.false_or]
    rw [anyRangeMatchOfSome sl b p sl.length j hj hGetJ hUniq]
    have hB := bitAtBranchOfValAux val sl 0 j (by rw [Nat.zero_add]; exact hLen)
    rw [natBleTrueOfLe (Nat.zero_le j), if_pos rfl] at hB
    rw [Nat.sub_zero] at hB
    have hGetJ' : listGetOpt sl j = some p := hGetJ
    rw [hGetJ'] at hB
    exact hB
  refine ⟨fun hFalse => ?_, fun hTrue => ?_⟩
  · rw [hBitPos] at hFalse
    cases hV : val p with
    | zero => rfl
    | succ k =>
      rw [hV] at hFalse
      have hT : Nat.blt 0 (k + 1) = true := natBltTrueOfLt (Nat.zero_lt_succ k)
      rw [hT] at hFalse; exact Bool.noConfusion hFalse
  · rw [hBitPos] at hTrue
    exact natBltTrueIff.mp hTrue

/-- Compute bottom-up `params[i]` and `imaxRhs[i]` bitmasks over a level DAG. -/
def computeMasksStep (n : LevelNode) (paramsAcc rhsAcc : List Nat) : Nat × Nat :=
  if natEq n.tag 0 then (0, 0)
  else if natEq n.tag 1 then (pow2 n.a, 0)
  else if natEq n.tag 2 then
    (match listGetOpt paramsAcc n.a with | some v => v | none => 0,
     match listGetOpt rhsAcc n.a with | some v => v | none => 0)
  else if natEq n.tag 3 then
    let pa := match listGetOpt paramsAcc n.a with | some v => v | none => 0
    let pb := match listGetOpt paramsAcc n.b with | some v => v | none => 0
    let ra := match listGetOpt rhsAcc n.a with | some v => v | none => 0
    let rb := match listGetOpt rhsAcc n.b with | some v => v | none => 0
    (bitOr64 pa pb, bitOr64 ra rb)
  else if natEq n.tag 4 then
    let pa := match listGetOpt paramsAcc n.a with | some v => v | none => 0
    let pb := match listGetOpt paramsAcc n.b with | some v => v | none => 0
    let ra := match listGetOpt rhsAcc n.a with | some v => v | none => 0
    let rb := match listGetOpt rhsAcc n.b with | some v => v | none => 0
    (bitOr64 pa pb, bitOr64 (bitOr64 pb ra) rb)
  else (0, 0)

def computeMasksAux : List LevelNode → List Nat → List Nat → List Nat × List Nat
  | [], pa, ra => (pa, ra)
  | n :: rest, pa, ra =>
    let (p, r) := computeMasksStep n pa ra
    computeMasksAux rest (pa ++ [p]) (ra ++ [r])

def computeMasks (nodes : List LevelNode) : List Nat × List Nat :=
  computeMasksAux nodes [] []

/-- Check all branches `0 .. count - 1` for `levelLeqDag` (`0` = overflow, `1` = false, `2` = true). -/
def checkBranchesLeqAux (nodes : List LevelNode) (splitMask : Nat) (splitList : List Nat)
    (rootA rootB : Nat) : Nat → Nat → Nat
  | 0, _ => 2
  | rem + 1, branch =>
    let posMask := buildPosMask splitList branch
    match evalBranchDag splitMask posMask nodes with
    | none => 0
    | some norms =>
      match listGetOpt norms rootA with
      | none => 1
      | some oa =>
        match oa with
        | none => 1
        | some na =>
          match listGetOpt norms rootB with
          | none => 1
          | some ob =>
            match ob with
            | none => 1
            | some nb =>
              if flatNormLeq na nb then checkBranchesLeqAux nodes splitMask splitList rootA rootB rem (branch + 1)
              else 1

/-- Check all branches `0 .. count - 1` for `levelIsAlwaysZeroDag`. -/
def checkBranchesZeroAux (nodes : List LevelNode) (splitMask : Nat) (splitList : List Nat)
    (root : Nat) : Nat → Nat → Nat
  | 0, _ => 2
  | rem + 1, branch =>
    let posMask := buildPosMask splitList branch
    match evalBranchDag splitMask posMask nodes with
    | none => 0
    | some norms =>
      match listGetOpt norms root with
      | none => 1
      | some o =>
        match o with
        | none => 1
        | some nr =>
          if natEq nr.c 0 && natEq nr.pmask 0 then
            checkBranchesZeroAux nodes splitMask splitList root rem (branch + 1)
          else 1

def levelLeqDagCore (nodes : List LevelNode) (rootA rootB : Nat) : Nat :=
  let (_, rhs) := computeMasks nodes
  let ra := match listGetOpt rhs rootA with | some v => v | none => 0
  let rb := match listGetOpt rhs rootB with | some v => v | none => 0
  let splitMask := bitOr64 ra rb
  let splitList := extractSplitList splitMask
  if Nat.ble splitList.length maxLevelSplitParams then
    checkBranchesLeqAux nodes splitMask splitList rootA rootB (pow2 splitList.length) 0
  else 0

def levelLeqDag (nodes : List LevelNode) (rootA rootB : Nat) : Nat :=
  if levelDagWf nodes && Nat.blt rootA nodes.length && Nat.blt rootB nodes.length then
    levelLeqDagCore nodes rootA rootB
  else 0

def levelEqDag (nodes : List LevelNode) (rootA rootB : Nat) : Nat :=
  if levelDagWf nodes && Nat.blt rootA nodes.length && Nat.blt rootB nodes.length then
    let r1 := levelLeqDagCore nodes rootA rootB
    if natEq r1 2 then levelLeqDagCore nodes rootB rootA else r1
  else 0

def levelIsAlwaysZeroDagCore (nodes : List LevelNode) (root : Nat) : Nat :=
  let (_, rhs) := computeMasks nodes
  let splitMask := match listGetOpt rhs root with | some v => v | none => 0
  let splitList := extractSplitList splitMask
  if Nat.ble splitList.length maxLevelSplitParams then
    checkBranchesZeroAux nodes splitMask splitList root (pow2 splitList.length) 0
  else 0

def levelIsAlwaysZeroDag (nodes : List LevelNode) (root : Nat) : Nat :=
  if levelDagWf nodes && Nat.blt root nodes.length then
    levelIsAlwaysZeroDagCore nodes root
  else 0

theorem checkBranchesLeqAuxSound (nodes : List LevelNode) (splitMask : Nat)
    (splitList : List Nat) (rootA rootB : Nat) :
    ∀ (rem start b : Nat),
      start ≤ b → b < start + rem →
      checkBranchesLeqAux nodes splitMask splitList rootA rootB rem start = 2 →
      ∃ norms na nb,
        evalBranchDag splitMask (buildPosMask splitList b) nodes = some norms ∧
        listGetOpt norms rootA = some (some na) ∧
        listGetOpt norms rootB = some (some nb) ∧
        flatNormLeq na nb = true
  | 0, start, b, hGe, hLt, _ => by
    rw [Nat.add_zero] at hLt
    exact absurd hLt (Nat.not_lt_of_ge hGe)
  | rem + 1, start, b, hGe, hLt, hRes => by
    unfold checkBranchesLeqAux at hRes
    dsimp only at hRes
    cases hEv : evalBranchDag splitMask (buildPosMask splitList start) nodes with
    | none => rw [hEv] at hRes; exact Nat.noConfusion hRes
    | some norms =>
      rw [hEv] at hRes; dsimp only at hRes
      cases hA : listGetOpt norms rootA with
      | none => rw [hA] at hRes; exact Nat.noConfusion (Nat.succ.inj hRes)
      | some oa =>
        rw [hA] at hRes
        cases oa with
        | none => exact Nat.noConfusion (Nat.succ.inj hRes)
        | some na =>
          cases hB : listGetOpt norms rootB with
          | none => rw [hB] at hRes; exact Nat.noConfusion (Nat.succ.inj hRes)
          | some ob =>
            rw [hB] at hRes
            cases ob with
            | none => exact Nat.noConfusion (Nat.succ.inj hRes)
            | some nb =>
              dsimp only at hRes
              cases hLeq : flatNormLeq na nb with
              | false => rw [hLeq, if_neg Bool.noConfusion] at hRes; exact Nat.noConfusion (Nat.succ.inj hRes)
              | true =>
                rw [hLeq, if_pos rfl] at hRes
                cases Nat.eq_or_lt_of_le hGe with
                | inl hEq =>
                  subst hEq
                  exact ⟨norms, na, nb, hEv, hA, hB, hLeq⟩
                | inr hGt =>
                  have hLt' : b < (start + 1) + rem := by
                    rw [Nat.add_assoc start 1 rem, Nat.add_comm 1 rem, ← Nat.add_assoc start rem 1]
                    exact hLt
                  exact checkBranchesLeqAuxSound nodes splitMask splitList rootA rootB rem (start + 1) b hGt hLt' hRes

theorem levelLeqDagCoreSound {nodes : List LevelNode} {rootA rootB : Nat}
    (hWf : levelDagWf nodes = true)
    (hA : rootA < nodes.length) (hB : rootB < nodes.length)
    (hRes : levelLeqDagCore nodes rootA rootB = 2) :
    levelLeq (decodeLevel nodes rootA) (decodeLevel nodes rootB) := by
  unfold levelLeqDagCore at hRes
  let rhs := (computeMasks nodes).2
  let ra := match listGetOpt rhs rootA with | some v => v | none => 0
  let rb := match listGetOpt rhs rootB with | some v => v | none => 0
  let splitMask := bitOr64 ra rb
  let splitList := extractSplitList splitMask
  cases hCap : Nat.ble splitList.length maxLevelSplitParams with
  | false =>
    change (if Nat.ble splitList.length maxLevelSplitParams then _ else 0) = 2 at hRes
    rw [hCap, if_neg Bool.noConfusion] at hRes; cases hRes
  | true =>
    change (if Nat.ble splitList.length maxLevelSplitParams then _ else 0) = 2 at hRes
    rw [hCap, if_pos rfl] at hRes
    intro val
    have ⟨hBLt, hMatch⟩ := branchMatchBuildPosMask splitMask val
    obtain ⟨norms, na, nb, hEv, hGa, hGb, hLeq⟩ :=
      checkBranchesLeqAuxSound nodes splitMask splitList rootA rootB
        (pow2 splitList.length) 0 (branchOfVal val splitList)
        (Nat.zero_le _) (by rw [Nat.zero_add]; exact hBLt) hRes
    have ⟨hLen, hSound⟩ := evalBranchDagSound hWf hMatch hEv
    rw [← hSound rootA na (hLen.symm ▸ hA) hGa, ← hSound rootB nb (hLen.symm ▸ hB) hGb]
    exact flatNormLeqSound val hLeq

/-- Main theorem: whenever `levelLeqDag` returns `2`, semantic `levelLeq` holds for all valuations. -/
theorem levelLeqDagSound {nodes : List LevelNode} {rootA rootB : Nat}
    (hRes : levelLeqDag nodes rootA rootB = 2) :
    levelLeq (decodeLevel nodes rootA) (decodeLevel nodes rootB) := by
  unfold levelLeqDag at hRes
  cases hG : (levelDagWf nodes && Nat.blt rootA nodes.length && Nat.blt rootB nodes.length) with
  | false => rw [hG, if_neg Bool.noConfusion] at hRes; cases hRes
  | true =>
    rw [hG, if_pos rfl] at hRes
    have ⟨h12, hB⟩ := andTrueIff.mp hG
    have ⟨hWf, hA⟩ := andTrueIff.mp h12
    exact levelLeqDagCoreSound hWf (natBltTrueIff.mp hA) (natBltTrueIff.mp hB) hRes

theorem levelEqDagSound {nodes : List LevelNode} {rootA rootB : Nat}
    (hRes : levelEqDag nodes rootA rootB = 2) :
    LevelEq (decodeLevel nodes rootA) (decodeLevel nodes rootB) := by
  unfold levelEqDag at hRes
  cases hG : (levelDagWf nodes && Nat.blt rootA nodes.length && Nat.blt rootB nodes.length) with
  | false => rw [hG, if_neg Bool.noConfusion] at hRes; cases hRes
  | true =>
    rw [hG, if_pos rfl] at hRes
    dsimp only at hRes
    have ⟨h12, hB⟩ := andTrueIff.mp hG
    have ⟨hWf, hA⟩ := andTrueIff.mp h12
    cases h1 : natEq (levelLeqDagCore nodes rootA rootB) 2 with
    | false =>
      rw [h1, if_neg Bool.noConfusion] at hRes
      exact absurd (natEqTrueOfEq hRes) (by rw [h1]; exact Bool.noConfusion)
    | true =>
      rw [h1, if_pos rfl] at hRes
      have hAB := levelLeqDagCoreSound hWf (natBltTrueIff.mp hA) (natBltTrueIff.mp hB) (natEqSound h1)
      have hBA := levelLeqDagCoreSound hWf (natBltTrueIff.mp hB) (natBltTrueIff.mp hA) hRes
      intro val
      exact Nat.le_antisymm (hAB val) (hBA val)

theorem checkBranchesZeroAuxSound (nodes : List LevelNode) (splitMask : Nat)
    (splitList : List Nat) (root : Nat) :
    ∀ (rem start b : Nat),
      start ≤ b → b < start + rem →
      checkBranchesZeroAux nodes splitMask splitList root rem start = 2 →
      ∃ norms nr,
        evalBranchDag splitMask (buildPosMask splitList b) nodes = some norms ∧
        listGetOpt norms root = some (some nr) ∧
        nr.c = 0 ∧ nr.pmask = 0
  | 0, start, b, hGe, hLt, _ => by
    rw [Nat.add_zero] at hLt
    exact absurd hLt (Nat.not_lt_of_ge hGe)
  | rem + 1, start, b, hGe, hLt, hRes => by
    unfold checkBranchesZeroAux at hRes
    dsimp only at hRes
    cases hEv : evalBranchDag splitMask (buildPosMask splitList start) nodes with
    | none => rw [hEv] at hRes; exact Nat.noConfusion hRes
    | some norms =>
      rw [hEv] at hRes; dsimp only at hRes
      cases hR : listGetOpt norms root with
      | none => rw [hR] at hRes; exact Nat.noConfusion (Nat.succ.inj hRes)
      | some or =>
        rw [hR] at hRes
        cases or with
        | none => exact Nat.noConfusion (Nat.succ.inj hRes)
        | some nr =>
          dsimp only at hRes
          cases hZ : (natEq nr.c 0 && natEq nr.pmask 0) with
          | false => rw [hZ, if_neg Bool.noConfusion] at hRes; exact Nat.noConfusion (Nat.succ.inj hRes)
          | true =>
            rw [hZ, if_pos rfl] at hRes
            cases Nat.eq_or_lt_of_le hGe with
            | inl hEq =>
              subst hEq
              have ⟨hC0, hM0⟩ := andTrueIff.mp hZ
              exact ⟨norms, nr, hEv, hR, natEqSound hC0, natEqSound hM0⟩
            | inr hGt =>
              have hLt' : b < (start + 1) + rem := by
                rw [Nat.add_assoc start 1 rem, Nat.add_comm 1 rem, ← Nat.add_assoc start rem 1]
                exact hLt
              exact checkBranchesZeroAuxSound nodes splitMask splitList root rem (start + 1) b hGt hLt' hRes

theorem levelIsAlwaysZeroDagCoreSound {nodes : List LevelNode} {root : Nat}
    (hWf : levelDagWf nodes = true) (hR : root < nodes.length)
    (hRes : levelIsAlwaysZeroDagCore nodes root = 2) :
    levelIsAlwaysZero (decodeLevel nodes root) := by
  unfold levelIsAlwaysZeroDagCore at hRes
  let splitMask := match listGetOpt (computeMasks nodes).2 root with | some v => v | none => 0
  let splitList := extractSplitList splitMask
  cases hCap : Nat.ble splitList.length maxLevelSplitParams with
  | false =>
    change (if Nat.ble splitList.length maxLevelSplitParams then _ else 0) = 2 at hRes
    rw [hCap, if_neg Bool.noConfusion] at hRes; cases hRes
  | true =>
    change (if Nat.ble splitList.length maxLevelSplitParams then _ else 0) = 2 at hRes
    rw [hCap, if_pos rfl] at hRes
    intro val
    have ⟨hBLt, hMatch⟩ := branchMatchBuildPosMask splitMask val
    obtain ⟨norms, nr, hEv, hGr, hC0, hM0⟩ :=
      checkBranchesZeroAuxSound nodes splitMask splitList root
        (pow2 splitList.length) 0 (branchOfVal val splitList)
        (Nat.zero_le _) (by rw [Nat.zero_add]; exact hBLt) hRes
    have ⟨hLen, hSound⟩ := evalBranchDagSound hWf hMatch hEv
    rw [← hSound root nr (hLen.symm ▸ hR) hGr]
    exact flatNormIsZeroSound val hC0 hM0

theorem levelIsAlwaysZeroDagSound {nodes : List LevelNode} {root : Nat}
    (hRes : levelIsAlwaysZeroDag nodes root = 2) :
    levelIsAlwaysZero (decodeLevel nodes root) := by
  unfold levelIsAlwaysZeroDag at hRes
  cases hG : (levelDagWf nodes && Nat.blt root nodes.length) with
  | false => rw [hG, if_neg Bool.noConfusion] at hRes; cases hRes
  | true =>
    rw [hG, if_pos rfl] at hRes
    have ⟨hWf, hR⟩ := andTrueIff.mp hG
    exact levelIsAlwaysZeroDagCoreSound hWf (natBltTrueIff.mp hR) hRes

theorem evalLevelDagStepSound (nodes : List LevelNode) (hWf : levelDagWf nodes = true)
    (val : Nat → Nat) (i : Nat) (n : LevelNode) (prev : List Nat)
    (hGet : listGetOpt nodes i = some n)
    (hPrev : ∀ j v, j < i → listGetOpt prev j = some v →
      v < u64Mod ∧ v = evalLevel val (decodeLevel nodes j))
    (v : Nat) (hStep : evalLevelDagStep val n prev = some v) :
    v < u64Mod ∧ v = evalLevel val (decodeLevel nodes i) := by
  rw [decodeLevelUnfold hWf hGet]
  have hNWf := levelDagWfNode hWf hGet
  unfold evalLevelDagStep at hStep
  cases hTag : n.tag with
  | zero =>
    rw [hTag] at hStep
    injection hStep with hV; rw [← hV]
    exact ⟨u64ModPos, rfl⟩
  | succ t1 =>
    cases t1 with
    | zero =>
      rw [hTag] at hStep
      change cond (Nat.blt (val n.a) u64Mod) (some (val n.a)) none = some v at hStep
      cases hLt : Nat.blt (val n.a) u64Mod with
      | false => rw [hLt] at hStep; cases hStep
      | true =>
        rw [hLt] at hStep; dsimp only [cond] at hStep
        injection hStep with hV; rw [← hV]
        exact ⟨natBltTrueIff.mp hLt, rfl⟩
    | succ t2 =>
      cases t2 with
      | zero =>
        rw [hTag] at hStep
        have hAi := levelNodeWfSucc hTag hNWf
        change (match listGetOpt prev n.a with
          | none => none
          | some va => cond (Nat.blt va u64MaxVal) (some (va + 1)) none) = some v at hStep
        cases hGa : listGetOpt prev n.a with
        | none => rw [hGa] at hStep; cases hStep
        | some va =>
          rw [hGa] at hStep; dsimp only at hStep
          cases hOv : Nat.blt va u64MaxVal with
          | false => rw [hOv] at hStep; cases hStep
          | true =>
            rw [hOv] at hStep; dsimp only [cond] at hStep
            injection hStep with hV; rw [← hV]
            have ⟨_, hEqA⟩ := hPrev n.a va hAi hGa
            exact ⟨Nat.succ_lt_succ (natBltTrueIff.mp hOv), congrArg Nat.succ hEqA⟩
      | succ t3 =>
        cases t3 with
        | zero =>
          rw [hTag] at hStep
          have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inl hTag) hNWf
          change (match listGetOpt prev n.a with
            | none => none
            | some va => match listGetOpt prev n.b with | none => none | some vb => some (xMax va vb)) = some v at hStep
          cases hGa : listGetOpt prev n.a with
          | none => rw [hGa] at hStep; cases hStep
          | some va =>
            rw [hGa] at hStep
            cases hGb : listGetOpt prev n.b with
            | none => rw [hGb] at hStep; cases hStep
            | some vb =>
              rw [hGb] at hStep; dsimp only at hStep
              injection hStep with hV; rw [← hV]
              have ⟨hLtA, hEqA⟩ := hPrev n.a va hAi hGa
              have ⟨hLtB, hEqB⟩ := hPrev n.b vb hBi hGb
              exact ⟨xMaxLt hLtA hLtB, congr2L xMax hEqA hEqB⟩
        | succ t4 =>
          cases t4 with
          | zero =>
            rw [hTag] at hStep
            have ⟨hAi, hBi⟩ := levelNodeWfBin (Or.inr hTag) hNWf
            change (match listGetOpt prev n.a with
              | none => none
              | some va => match listGetOpt prev n.b with | none => none | some vb => some (imaxNat va vb)) = some v at hStep
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hStep; cases hStep
            | some va =>
              rw [hGa] at hStep
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hStep; cases hStep
              | some vb =>
                rw [hGb] at hStep; dsimp only at hStep
                injection hStep with hV; rw [← hV]
                have ⟨hLtA, hEqA⟩ := hPrev n.a va hAi hGa
                have ⟨hLtB, hEqB⟩ := hPrev n.b vb hBi hGb
                have hImLt : imaxNat va vb < u64Mod := by
                  cases vb with
                  | zero => exact u64ModPos
                  | succ vb' => exact xMaxLt hLtA hLtB
                exact ⟨hImLt, congr2L imaxNat hEqA hEqB⟩
          | succ _ => rw [hTag] at hStep; cases hStep

theorem evalLevelDagAuxSound (nodes : List LevelNode) (hWf : levelDagWf nodes = true)
    (val : Nat → Nat) :
    ∀ (rest : List LevelNode) (acc out : List Nat),
      (∀ k n, listGetOpt rest k = some n → listGetOpt nodes (acc.length + k) = some n) →
      (∀ j v, j < acc.length → listGetOpt acc j = some v →
        v < u64Mod ∧ v = evalLevel val (decodeLevel nodes j)) →
      evalLevelDagAux val rest acc = some out →
      out.length = acc.length + rest.length ∧
      (∀ j v, j < out.length → listGetOpt out j = some v →
        v < u64Mod ∧ v = evalLevel val (decodeLevel nodes j))
  | [], acc, out, _, hPrev, hEq => by
    injection hEq with hO; rw [← hO]
    exact ⟨(Nat.add_zero acc.length).symm, hPrev⟩
  | n :: rest, acc, out, hAlign, hPrev, hEq => by
    unfold evalLevelDagAux at hEq
    cases hStep : evalLevelDagStep val n acc with
    | none => rw [hStep] at hEq; cases hEq
    | some v =>
      rw [hStep] at hEq
      have hGetN : listGetOpt nodes acc.length = some n := by
        have h := hAlign 0 n rfl; rw [Nat.add_zero] at h; exact h
      have hStepSound := evalLevelDagStepSound nodes hWf val acc.length n acc hGetN hPrev v hStep
      have hNextPrev : ∀ j w, j < (acc ++ [v]).length → listGetOpt (acc ++ [v]) j = some w →
          w < u64Mod ∧ w = evalLevel val (decodeLevel nodes j) := by
        intro j w hj hGj
        rw [listLengthAppend] at hj
        cases Nat.lt_or_ge j acc.length with
        | inl hLt =>
          rw [listGetOptAppendLeft acc [v] j hLt] at hGj
          exact hPrev j w hLt hGj
        | inr hGe =>
          have hEqJ : j = acc.length := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEqJ
          rw [listGetOptAppendSelf acc v] at hGj
          injection hGj with hW; rw [← hW]
          exact hStepSound
      have hNextAlign : ∀ k m, listGetOpt rest k = some m →
          listGetOpt nodes ((acc ++ [v]).length + k) = some m := by
        intro k m hRk
        rw [listLengthAppend]
        change listGetOpt nodes ((acc.length + 1) + k) = some m
        rw [Nat.add_assoc acc.length 1 k, Nat.add_comm 1 k, ← Nat.add_assoc acc.length k 1]
        exact hAlign (k + 1) m hRk
      have ⟨hLen, hOut⟩ := evalLevelDagAuxSound nodes hWf val rest (acc ++ [v]) out hNextAlign hNextPrev hEq
      rw [listLengthAppend] at hLen
      change out.length = acc.length + 1 + rest.length at hLen
      have hLen' : out.length = acc.length + (rest.length + 1) := by
        rw [hLen, Nat.add_assoc, Nat.add_comm 1 rest.length]
      exact ⟨hLen', hOut⟩

theorem evalLevelDagSound {nodes : List LevelNode} {val : Nat → Nat} {out : List Nat}
    (hWf : levelDagWf nodes = true)
    (hRun : evalLevelDag val nodes = some out) :
    out.length = nodes.length ∧
    ∀ j v, j < out.length → listGetOpt out j = some v →
      v < u64Mod ∧ v = evalLevel val (decodeLevel nodes j) := by
  have ⟨hLen, hOut⟩ := evalLevelDagAuxSound nodes hWf val nodes [] out
    (fun k n h => by change listGetOpt nodes (0 + k) = some n; rw [Nat.zero_add]; exact h)
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) hRun
  change out.length = 0 + nodes.length at hLen
  rw [Nat.zero_add] at hLen
  exact ⟨hLen, hOut⟩

/-! ### Shared WASM Function Type & Function Index Table for `verifiedXingWasmModule` -/

def xingWasmTypes : List WFuncType :=
  [ { params := [.i64], results := [.i64] },                                -- 0
    { params := [.i64, .i64], results := [.i64] },                          -- 1
    { params := [.i64, .i64, .i64, .i64], results := [.i64] },              -- 2
    { params := [.i32, .i32], results := [.i64] },                          -- 3
    { params := [.i32, .i32, .i32, .i32, .i32], results := [.i64] },        -- 4
    { params := [.i32, .i32, .i32], results := [.i64] },                    -- 5
    { params := [.i32], results := [] },                                    -- 6
    { params := [.i32, .i32, .i32], results := [] },                        -- 7
    { params := [.i32, .i32, .i64, .i64], results := [.i64] },              -- 8
    { params := [.i32, .i32], results := [] },                              -- 9
    { params := [.i64, .i32], results := [.i64] },                          -- 10
    { params := [.i32, .i32, .i32, .i32], results := [.i64] },              -- 11
    { params := [.i32, .i32, .i32, .i32, .i32, .i32], results := [.i64] },  -- 12
    { params := [.i32, .i32, .i32, .i32, .i32, .i64], results := [.i64] },  -- 13
    { params := [.i32, .i32, .i32, .i64], results := [.i64] },              -- 14
    { params := [.i32, .i32, .i32, .i32, .i32, .i32, .i32], results := [.i64] } -- 15
  ]

def fnIdxValidateLevelDag : Nat := 7
def fnIdxLevelEval : Nat := 8
def fnIdxLevelCanBeZero : Nat := 9
def fnIdxNormZero : Nat := 10
def fnIdxNormNone : Nat := 11
def fnIdxNormSucc : Nat := 12
def fnIdxNormMax : Nat := 13
def fnIdxNormLeq : Nat := 14
def fnIdxEvalBranchDag : Nat := 15
def fnIdxComputeImaxRhs : Nat := 16
def fnIdxExtractSplitBits : Nat := 17
def fnIdxBuildPosMask : Nat := 18
def fnIdxLevelLeqCore : Nat := 19
def fnIdxLevelLeqDec : Nat := 20
def fnIdxLevelEqDec : Nat := 21
def fnIdxLevelIsAlwaysZeroCore : Nat := 22
def fnIdxLevelIsAlwaysZero : Nat := 23
def fnIdxValidateTmDag : Nat := 24
def fnIdxTmWallOf : Nat := 25
def fnIdxTmWallOk : Nat := 26
def fnIdxTmIsClosed : Nat := 27
def fnIdxTmPrescanItem : Nat := 28
def fnIdxSortOfCore : Nat := 29
def fnIdxXingCheckPropType : Nat := 30
def fnIdxXingCheckSortEq : Nat := 31

end Dao.Alignment.Runtime.XingWasmCore
