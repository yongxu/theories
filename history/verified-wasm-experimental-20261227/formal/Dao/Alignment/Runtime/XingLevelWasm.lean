import Dao.Core.Kernel.Arithmetic
import Dao.Core.WenSemantics.XingUnifiedMeta
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.VerdictWasmScalars
import Dao.Alignment.Runtime.XingWasmCore

set_option autoImplicit false
set_option genInjectivity false

/-!
# Verified Xing WASM universe-level kernel (`validate_level_dag` .. `level_is_always_zero`)

**Main theorem.** `execValidateLevelDagBodyOk`: Running `fnValidateLevelDag` on any encoded
`LevelNode` DAG refines `XingWasmCore.levelDagWf` bit-for-bit without modifying memory.

**Proved inside this model:**
1. Linear-memory layout predicates (`memHasLevelDag`, `memHasValArray`, `memHasFlatNorm`,
   `memHasFlatNormList`, `memHasU64List`) and disjoint-range frame preservation lemmas.
2. Compiled WASM functions and universal refinement proofs for:
   - `fnValidateLevelDag` (`validate_level_dag`),
   - `fnNormZero`, `fnNormNone`, `fnNormSucc`, `fnNormMax`, `fnNormLeq`,
   - `fnComputeImaxRhs` (`compute_imax_rhs` code), `fnExtractSplitBits`, `fnBuildPosMask`.
   - `fnLevelLeqCore`, `fnLevelLeqDec`, `fnLevelEqDec`,
   - `fnLevelIsAlwaysZeroCore`, `fnLevelIsAlwaysZero`.

**External assumptions & scope:**
Operates over the 1-page (`65536`-byte) flat linear-memory ABI with explicit topological DAG,
parameter (`< 16`), split-budget (`≤ 12`), and `u64` overflow fail-closed guards (`return 0`).

**Contract:** `Init`-only; zero `Mathlib`, zero `IO`, zero `UInt64`, zero `deriving`,
zero `omega`/`simp`, no `sorry`, no `axiom`, no `native_decide`.
-/

namespace Dao.Alignment.Runtime.XingLevelWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel LevelEq levelLeq levelIsAlwaysZero levelNeverZero imaxNat
)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore

/-! ## 1. Linear-Memory Layout Predicates, Frame Preservation & Call Combinators -/

def memHasLevelNode (mem : WMem) (addr : Nat) (n : LevelNode) : Prop :=
  loadU64LE mem (addr + 0) = some n.tag ∧
  loadU64LE mem (addr + 8) = some n.a ∧
  loadU64LE mem (addr + 16) = some n.b

def memHasLevelDag (mem : WMem) (ptr : Nat) (nodes : List LevelNode) : Prop :=
  ∀ i n, listGetOpt nodes i = some n → memHasLevelNode mem (ptr + i * levelNodeSize) n

def memHasU64List (mem : WMem) (ptr : Nat) (xs : List Nat) : Prop :=
  ∀ i v, listGetOpt xs i = some v → loadU64LE mem (ptr + i * 8) = some v

def memHasValArray (mem : WMem) (ptr : Nat) (val : Nat → Nat) : Prop :=
  ∀ p, p < maxLevelParams → loadU64LE mem (ptr + p * 8) = some (val p)

def memHasFlatNorm (mem : WMem) (ptr : Nat) : Option FlatNorm → Prop
  | none => loadU64LE mem (ptr + 8) = some noneMaskSentinel
  | some fn =>
    fn.c < u64Mod ∧
    fn.pmask < noneMaskSentinel ∧
    loadU64LE mem (ptr + 0) = some fn.c ∧
    loadU64LE mem (ptr + 8) = some fn.pmask ∧
    ∀ p, p < maxLevelParams → bitAt fn.pmask p = true →
      loadU64LE mem (ptr + 16 + p * 8) = some (fn.ks p)

def memHasFlatNormList (mem : WMem) (ptr : Nat) (xs : List (Option FlatNorm)) : Prop :=
  ∀ i o, listGetOpt xs i = some o → memHasFlatNorm mem (ptr + i * flatNormSize) o

theorem listGetOptLtLen {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), listGetOpt xs i = some v → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, v, h => Nat.succ_lt_succ (listGetOptLtLen xs i v h)

theorem listGetOptSomeOfLt {α : Type} :
    ∀ (xs : List α) (i : Nat), i < xs.length → ∃ v, listGetOpt xs i = some v
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => listGetOptSomeOfLt xs i (Nat.lt_of_succ_lt_succ h)

theorem memPreservesRangeSub {m1 m2 : WMem} {lo hi lo' hi' : Nat}
    (hPres : memPreservesRange m1 m2 lo hi) (hLo : lo ≤ lo') (hHi : hi' ≤ hi) :
    memPreservesRange m1 m2 lo' hi' :=
  fun a ha1 ha2 => hPres a (Nat.le_trans hLo ha1) (Nat.le_trans ha2 hHi)

theorem memPreservesRangeStoreDisj {m m' : WMem} {addr val lo hi : Nat}
    (hStore : storeU64LE m addr val = some m')
    (hDisj : addr + 8 ≤ lo ∨ hi ≤ addr) :
    memPreservesRange m m' lo hi := by
  intro a ha1 ha2
  apply loadU64LEStoreU64LEDisjoint hStore
  cases hDisj with
  | inl hL => exact Or.inl (Nat.le_trans hL ha1)
  | inr hR => exact Or.inr (Nat.le_trans ha2 hR)

theorem memPreservesLevelDag {m1 m2 : WMem} {ptr lo hi : Nat} {nodes : List LevelNode}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + nodes.length * levelNodeSize ≤ hi)
    (hDag : memHasLevelDag m1 ptr nodes) :
    memHasLevelDag m2 ptr nodes := by
  intro i n hGet
  have hiLt : i < nodes.length := listGetOptLtLen nodes i n hGet
  have hN := hDag i n hGet
  have hStep : (i + 1) * levelNodeSize ≤ nodes.length * levelNodeSize :=
    Nat.mul_le_mul_right levelNodeSize hiLt
  have hEnd : ptr + i * levelNodeSize + 24 ≤ hi := by
    have h1 : (i + 1) * levelNodeSize = i * levelNodeSize + 24 := Nat.succ_mul i levelNodeSize
    rw [h1] at hStep
    exact Nat.le_trans (Nat.add_assoc ptr (i * levelNodeSize) 24 ▸ Nat.add_le_add_left hStep ptr) hHi
  have hBase : lo ≤ ptr + i * levelNodeSize := Nat.le_trans hLo (Nat.le_add_right ptr _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hPres _ (Nat.le_trans hBase (Nat.le_add_right _ 0))
      (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) hEnd)]
    exact hN.1
  · rw [hPres _ (Nat.le_trans hBase (Nat.le_add_right _ 8))
      (Nat.le_trans (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) hEnd)]
    exact hN.2.1
  · rw [hPres _ (Nat.le_trans hBase (Nat.le_add_right _ 16))
      (Nat.le_trans (Nat.add_assoc _ 16 8 ▸ Nat.le_refl _) hEnd)]
    exact hN.2.2

theorem memPreservesU64List {m1 m2 : WMem} {ptr lo hi : Nat} {xs : List Nat}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + xs.length * 8 ≤ hi)
    (hXs : memHasU64List m1 ptr xs) :
    memHasU64List m2 ptr xs := by
  intro i v hGet
  have hiLt : i < xs.length := listGetOptLtLen xs i v hGet
  have hStep : (i + 1) * 8 ≤ xs.length * 8 := Nat.mul_le_mul_right 8 hiLt
  rw [Nat.succ_mul] at hStep
  have hEnd : ptr + i * 8 + 8 ≤ hi :=
    Nat.le_trans (Nat.add_assoc ptr (i * 8) 8 ▸ Nat.add_le_add_left hStep ptr) hHi
  rw [hPres _ (Nat.le_trans hLo (Nat.le_add_right ptr _)) hEnd]
  exact hXs i v hGet

theorem memPreservesValArray {m1 m2 : WMem} {ptr lo hi : Nat} {val : Nat → Nat}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + maxLevelParams * 8 ≤ hi)
    (hVal : memHasValArray m1 ptr val) :
    memHasValArray m2 ptr val := by
  intro p hp
  have hStep : (p + 1) * 8 ≤ maxLevelParams * 8 := Nat.mul_le_mul_right 8 hp
  rw [Nat.succ_mul] at hStep
  have hEnd : ptr + p * 8 + 8 ≤ hi :=
    Nat.le_trans (Nat.add_assoc ptr (p * 8) 8 ▸ Nat.add_le_add_left hStep ptr) hHi
  rw [hPres _ (Nat.le_trans hLo (Nat.le_add_right ptr _)) hEnd]
  exact hVal p hp

theorem memPreservesFlatNorm {m1 m2 : WMem} {ptr lo hi : Nat} {o : Option FlatNorm}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + flatNormSize ≤ hi)
    (hO : memHasFlatNorm m1 ptr o) :
    memHasFlatNorm m2 ptr o := by
  cases o with
  | none =>
    unfold memHasFlatNorm at hO ⊢
    rw [hPres _ (Nat.le_trans hLo (Nat.le_add_right ptr 8))
      (Nat.le_trans (Nat.add_assoc ptr 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) ptr) hHi)]
    exact hO
  | some fn =>
    unfold memHasFlatNorm at hO ⊢
    refine ⟨hO.1, hO.2.1, ?_, ?_, ?_⟩
    · rw [hPres _ (Nat.le_trans hLo (Nat.le_add_right ptr 0))
        (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) ptr) hHi)]
      exact hO.2.2.1
    · rw [hPres _ (Nat.le_trans hLo (Nat.le_add_right ptr 8))
        (Nat.le_trans (Nat.add_assoc ptr 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) ptr) hHi)]
      exact hO.2.2.2.1
    · intro p hp hBit
      have hStep : (p + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hp
      rw [Nat.succ_mul] at hStep
      have hEnd : ptr + 16 + p * 8 + 8 ≤ hi := by
        have h1 : 16 + (p * 8 + 8) ≤ 144 := Nat.add_le_add_left hStep 16
        have h2 : ptr + 16 + p * 8 + 8 = ptr + (16 + (p * 8 + 8)) := by
          rw [Nat.add_assoc ptr 16 (p * 8), Nat.add_assoc ptr (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
        rw [h2]
        exact Nat.le_trans (Nat.add_le_add_left h1 ptr) hHi
      rw [hPres _ (Nat.le_trans hLo (Nat.le_trans (Nat.le_add_right ptr 16) (Nat.le_add_right _ _))) hEnd]
      exact hO.2.2.2.2 p hp hBit

theorem memPreservesFlatNormList {m1 m2 : WMem} {ptr lo hi : Nat} {xs : List (Option FlatNorm)}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + xs.length * flatNormSize ≤ hi)
    (hXs : memHasFlatNormList m1 ptr xs) :
    memHasFlatNormList m2 ptr xs := by
  intro i o hGet
  have hiLt : i < xs.length := listGetOptLtLen xs i o hGet
  have hStep : (i + 1) * flatNormSize ≤ xs.length * flatNormSize := Nat.mul_le_mul_right flatNormSize hiLt
  rw [Nat.succ_mul] at hStep
  have hEnd : ptr + i * flatNormSize + flatNormSize ≤ hi :=
    Nat.le_trans (Nat.add_assoc ptr (i * flatNormSize) flatNormSize ▸ Nat.add_le_add_left hStep ptr) hHi
  exact memPreservesFlatNorm hPres (Nat.le_trans hLo (Nat.le_add_right ptr _)) hEnd (hXs i o hGet)

/-- Helper: `storeU64LE` succeeds inside `[0, 65536)` when `1 ≤ mem.pages`. -/
theorem storeU64LEPageOk {m : WMem} {addr val : Nat} (hPages : 1 ≤ m.pages)
    (hBnd : addr + 8 ≤ xingPageBytes) :
    ∃ m', storeU64LE m addr val = some m' ∧ m'.pages = m.pages := by
  have hMem : xingPageBytes ≤ memByteSize m := by
    unfold memByteSize xingPageBytes pageBytes
    have h := Nat.mul_le_mul_right 65536 hPages
    rw [Nat.one_mul] at h
    exact h
  have hS := storeU64LEBounds (m := m) (addr := addr) (val := val) (Nat.le_trans hBnd hMem)
  exact ⟨storeBytesLE m addr val 8, hS, storeBytesLEPages m addr val 8⟩

/-- Generic call helper: `(.i32) → ()`. -/
theorem modOkCallVoid1 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32]) (hRes : ft.results = [])
    (fuel a0 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody
  rw [hB]; rfl

theorem modOkCallVoid2 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32]) (hRes : ft.results = [])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hB⟩ := hBody
  rw [hB]; rfl

theorem modOkCallVoid3 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32]) (hRes : ft.results = [])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_1i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64]) (hRes : ft.results = [.i64])
    (fuel a0 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_i64i32 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_2i32 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_3i32 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_4i32 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

theorem modOkCallI64_2i32_2i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i64, .i64]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a3 :: .i64 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

/-! ## 2. `validate_level_dag` (fnIdx 7) -/

-- Params: 0=ptr(i32), 1=n(i32). Locals: 2=i(i32), 3=addr(i32), 4=tag(i64), 5=a(i64), 6=b(i64), 7=i64i(i64)
def wasmValidateLevelDagCheck : List WInstr :=
  [ .localGet 0, .localGet 2, .i32Const 24, .i32Mul, .i32Add, .localTee 3,
    .i64Load 0, .localSet 4,
    .localGet 3, .i64Load 8, .localSet 5,
    .localGet 3, .i64Load 16, .localSet 6,
    .localGet 4, .i64Eqz,
    .localGet 4, .i64Const 1, .i64Eq,
    .localGet 5, .i64Const 16, .i64LtU, .i32And, .i32Or,
    .localGet 4, .i64Const 2, .i64Eq,
    .localGet 5, .localGet 7, .i64LtU, .i32And, .i32Or,
    .localGet 4, .i64Const 3, .i64Eq,
    .localGet 4, .i64Const 4, .i64Eq, .i32Or,
    .localGet 5, .localGet 7, .i64LtU, .i32And,
    .localGet 6, .localGet 7, .i64LtU, .i32And, .i32Or,
    .i32Eqz ]

def wasmValidateLevelDagStep : List WInstr :=
  wasmValidateLevelDagCheck ++
  [ .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 7, .i64Const 1, .i64Add, .localSet 7 ]

def wasmValidateLevelDagGuards : List WInstr :=
  [ .localGet 1, .i32Const 128, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .localGet 1, .i32Const 24, .i32Mul, .i32Add,
    .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [],
    .i64Const 0, .localSet 7 ]

def wasmValidateLevelDagBody : List WInstr :=
  wasmValidateLevelDagGuards ++
  wasmForLoop 2 1 wasmValidateLevelDagStep ++
  [ .i64Const 1 ]

def fnValidateLevelDag : WFunc :=
  { typeIdx := 3, locals := [.i32, .i32, .i64, .i64, .i64, .i64], body := wasmValidateLevelDagBody }

theorem execValidateLevelDagStepOk (mod : WModule) (fuel ptr n i : Nat) (node : LevelNode)
    (ls : List WVal) (mem : WMem)
    (hLen : ls.length = 8)
    (h0 : listGetOpt ls 0 = some (.i32 ptr))
    (h1 : listGetOpt ls 1 = some (.i32 n))
    (h2 : listGetOpt ls 2 = some (.i32 i))
    (h7 : listGetOpt ls 7 = some (.i64 i))
    (hi : i < n) (hn : n ≤ maxLevelNodes) (hEnd : ptr + n * levelNodeSize ≤ xingCallerEnd)
    (hNode : memHasLevelNode mem (ptr + i * levelNodeSize) node) :
    ∃ ls',
      (levelNodeWf i node = true →
        execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmValidateLevelDagStep =
          .normal { stack := [], locals := ls', mem := mem } ∧
        ls'.length = 8 ∧
        listGetOpt ls' 0 = some (.i32 ptr) ∧
        listGetOpt ls' 1 = some (.i32 n) ∧
        listGetOpt ls' 2 = some (.i32 i) ∧
        listGetOpt ls' 7 = some (.i64 (i + 1))) ∧
      (levelNodeWf i node = false →
        ∃ lsR,
          execInstrs mod fuel { stack := [], locals := ls, mem := mem } wasmValidateLevelDagStep =
            .ret { stack := [.i64 0], locals := lsR, mem := mem }) := by
  have hILe : i ≤ 128 := Nat.le_trans (Nat.le_of_lt hi) hn
  have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans hILe (natBleTrueIff 128 65536 |>.mp rfl))
  have hI64 : i < u64Mod := ltU64 i (natBltTrueOfLt (Nat.lt_of_le_of_lt hILe (natBltTrueIff.mp rfl : 128 < 1024)))
  have hI1_64 : i + 1 < u64Mod := ltU64 (i + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hILe) (natBltTrueIff.mp rfl : 129 < 1024)))
  have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  have hPtrLe : ptr ≤ xingCallerEnd := Nat.le_trans (Nat.le_add_right ptr _) hEnd
  have hPtr32 : ptr < u32Mod := ltU32OfLeCaller hPtrLe
  have hMulLe : i * 24 ≤ n * 24 := Nat.mul_le_mul_right 24 (Nat.le_of_lt hi)
  have hMul32 : i * 24 < u32Mod := ltU32OfLeCaller (Nat.le_trans hMulLe (Nat.le_trans (Nat.le_add_left _ ptr) hEnd))
  have hAddrLe : ptr + i * 24 ≤ xingCallerEnd := Nat.le_trans (Nat.add_le_add_left hMulLe ptr) hEnd
  have hAddr32 : ptr + i * 24 < u32Mod := ltU32OfLeCaller hAddrLe
  have hTagLt : node.tag < u64Mod := loadU64LELt hNode.1
  have hALt : node.a < u64Mod := loadU64LELt hNode.2.1
  have hBLt : node.b < u64Mod := loadU64LELt hNode.2.2
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls 3 (.i32 (ptr + i * 24)) (hLen ▸ (natBltTrueIff.mp rfl : 3 < 8))
  have hLen3 := (listSetLength _ _ _ _ hSet3).trans hLen
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i64 node.tag) (hLen3 ▸ (natBltTrueIff.mp rfl : 4 < 8))
  have hLen4 := (listSetLength _ _ _ _ hSet4).trans hLen3
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 node.a) (hLen4 ▸ (natBltTrueIff.mp rfl : 5 < 8))
  have hLen5 := (listSetLength _ _ _ _ hSet5).trans hLen4
  obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 node.b) (hLen5 ▸ (natBltTrueIff.mp rfl : 6 < 8))
  have hLen6 := (listSetLength _ _ _ _ hSet6).trans hLen5
  obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 (i + 1)) (hLen6 ▸ (natBltTrueIff.mp rfl : 7 < 8))
  have hLen7 := (listSetLength _ _ _ _ hSet7).trans hLen6
  have hGet3_4 : listGetOpt ls4 3 = some (.i32 (ptr + i * 24)) :=
    (listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3)
  have hGet3_5 : listGetOpt ls5 3 = some (.i32 (ptr + i * 24)) :=
    (listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans hGet3_4
  have hGet4_6 : listGetOpt ls6 4 = some (.i64 node.tag) :=
    (listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans
      ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4))
  have hGet5_6 : listGetOpt ls6 5 = some (.i64 node.a) :=
    (listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)
  have hGet6_6 : listGetOpt ls6 6 = some (.i64 node.b) := listGetOptSetSelf _ _ _ _ hSet6
  have hGet7_6 : listGetOpt ls6 7 = some (.i64 i) :=
    (listGetOptSetNe _ _ 6 7 _ hSet6 (by decide)).trans
      ((listGetOptSetNe _ _ 5 7 _ hSet5 (by decide)).trans
        ((listGetOptSetNe _ _ 4 7 _ hSet4 (by decide)).trans
          ((listGetOptSetNe _ _ 3 7 _ hSet3 (by decide)).trans h7)))
  have hPrefix : execInstrs mod fuel { stack := [], locals := ls, mem := mem }
      wasmValidateLevelDagCheck =
      .normal { stack := [.i32 (cond (!(levelNodeWf i node)) 1 0)], locals := ls6, mem := mem } := by
    unfold wasmValidateLevelDagCheck
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ h0)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ h2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel i 24 _ ls mem hI32 h24_32 hMul32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ptr (i * 24) [] ls mem hPtr32 hMul32 hAddr32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localTee 3] _ _ (execLocalTee mod fuel 3 _ [] ls ls3 mem hSet3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 (ptr + i * 24) node.tag [] ls3 mem hAddr32 hNode.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 4] _ _ (execLocalSet mod fuel 4 (.i64 node.tag) [] ls3 ls4 mem hSet4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ hGet3_4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 (ptr + i * 24) node.a [] ls4 mem hAddr32 hNode.2.1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 5] _ _ (execLocalSet mod fuel 5 (.i64 node.a) [] ls4 ls5 mem hSet5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ hGet3_5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 16] _ _ (execI64Load mod fuel 16 (ptr + i * 24) node.b [] ls5 mem hAddr32 hNode.2.2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 6] _ _ (execLocalSet mod fuel 6 (.i64 node.b) [] ls5 ls6 mem hSet6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eqz] _ _ (execI64Eqz mod fuel node.tag [] ls6 mem hTagLt)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel node.tag 1 _ ls6 mem hTagLt (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 16] _ _ (execI64Const mod fuel 16 _ (ltU64 16 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64LtU] _ _ (execI64LtU mod fuel node.a 16 _ ls6 mem hALt (ltU64 16 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel _ _ [] ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 2] _ _ (execI64Const mod fuel 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel node.tag 2 _ ls6 mem hTagLt (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 7] _ _ (execLocalGet mod fuel 7 _ hGet7_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64LtU] _ _ (execI64LtU mod fuel node.a i _ ls6 mem hALt hI64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel _ _ [] ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 3] _ _ (execI64Const mod fuel 3 _ (ltU64 3 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel node.tag 3 _ ls6 mem hTagLt (ltU64 3 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 4] _ _ (execI64Const mod fuel 4 _ (ltU64 4 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel node.tag 4 _ ls6 mem hTagLt (ltU64 4 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel _ _ _ ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 7] _ _ (execLocalGet mod fuel 7 _ hGet7_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64LtU] _ _ (execI64LtU mod fuel node.a i _ ls6 mem hALt hI64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 6] _ _ (execLocalGet mod fuel 6 _ hGet6_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 7] _ _ (execLocalGet mod fuel 7 _ hGet7_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64LtU] _ _ (execI64LtU mod fuel node.b i _ ls6 mem hBLt hI64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32And] _ _ (execI32AndBool mod fuel _ _ _ ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel _ _ [] ls6 mem)) ?_; dsimp only
    exact execI32EqzBool mod fuel (levelNodeWf i node) [] ls6 mem
  refine ⟨ls7, fun hT => ?_, fun hF => ?_⟩
  · have hPres7 : ∀ k, k < 3 → listGetOpt ls7 k = listGetOpt ls k := fun k hk => by
      have hk7 : k ≠ 7 := Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 3 < 7))
      have hk6 : k ≠ 6 := Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 3 < 6))
      have hk5 : k ≠ 5 := Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 3 < 5))
      have hk4 : k ≠ 4 := Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 3 < 4))
      have hk3 : k ≠ 3 := Nat.ne_of_lt hk
      exact (listGetOptSetNe _ _ 7 k _ hSet7 hk7).trans
        ((listGetOptSetNe _ _ 6 k _ hSet6 hk6).trans
          ((listGetOptSetNe _ _ 5 k _ hSet5 hk5).trans
            ((listGetOptSetNe _ _ 4 k _ hSet4 hk4).trans
              (listGetOptSetNe _ _ 3 k _ hSet3 hk3))))
    refine ⟨?_, hLen7, (hPres7 0 (natBltTrueIff.mp rfl)).trans h0,
      (hPres7 1 (natBltTrueIff.mp rfl)).trans h1,
      (hPres7 2 (natBltTrueIff.mp rfl)).trans h2, listGetOptSetSelf _ _ _ _ hSet7⟩
    unfold wasmValidateLevelDagStep
    refine Eq.trans (execInstrSeq mod fuel _ wasmValidateLevelDagCheck _ _ hPrefix) ?_; dsimp only
    rw [hT]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _
      (execGuardRetZero mod fuel false [] ls6 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 7] _ _ (execLocalGet mod fuel 7 _ hGet7_6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Add] _ _ (execI64Add mod fuel i 1 [] ls6 mem hI64 (ltU64 1 rfl) hI1_64)) ?_; dsimp only
    exact execLocalSet mod fuel 7 (.i64 (i + 1)) [] ls6 ls7 mem hSet7
  · refine ⟨ls6, ?_⟩
    unfold wasmValidateLevelDagStep
    refine Eq.trans (execInstrSeq mod fuel _ wasmValidateLevelDagCheck _ _ hPrefix) ?_; dsimp only
    rw [hF]
    exact execInstrsAppendRet mod fuel [.ifElse .empty [.i64Const 0, .ret] []]
      [.localGet 7, .i64Const 1, .i64Add, .localSet 7] _ _ (execGuardRetZero mod fuel true [] ls6 mem)

theorem execValidateLevelDagBodyOk (mod : WModule) (fuel ptr : Nat) (nodes : List LevelNode)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : ptr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hFuel : nodes.length + 1 ≤ fuel)
    (mem : WMem) (hDag : memHasLevelDag mem ptr nodes) :
    ∃ lsOut,
      (levelDagWf nodes = true →
        execInstrs mod fuel
            { stack := [], locals := [.i32 ptr, .i32 nodes.length] ++ fnValidateLevelDag.locals.map wValDefault, mem := mem }
            wasmValidateLevelDagBody =
          .normal { stack := [.i64 1], locals := lsOut, mem := mem }) ∧
      (levelDagWf nodes = false →
        ∃ lsR,
          execInstrs mod fuel
              { stack := [], locals := [.i32 ptr, .i32 nodes.length] ++ fnValidateLevelDag.locals.map wValDefault, mem := mem }
              wasmValidateLevelDagBody =
            .ret { stack := [.i64 0], locals := lsR, mem := mem }) := by
  let ls0 : List WVal := [.i32 ptr, .i32 nodes.length] ++ fnValidateLevelDag.locals.map wValDefault
  have hPtrLe : ptr ≤ xingCallerEnd := Nat.le_trans (Nat.le_add_right ptr _) hEnd
  have hPtr32 : ptr < u32Mod := ltU32OfLeCaller hPtrLe
  have hN32 : nodes.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  have hMul32 : nodes.length * 24 < u32Mod := ltU32OfLeCaller (Nat.le_trans (Nat.le_add_left _ ptr) hEnd)
  have hEnd32 : ptr + nodes.length * 24 < u32Mod := ltU32OfLeCaller hEnd
  have h128_32 : 128 < u32Mod := ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)
  have h32768_32 : 32768 < u32Mod := ltU32OfLeCaller (Nat.le_refl 32768)
  have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls0 7 (.i64 0) (natBltTrueIff.mp rfl : 7 < 8)
  have hLen7 : ls7.length = 8 := (listSetLength _ _ _ _ hSet7).trans rfl
  obtain ⟨lsInit, hSet2, _⟩ := listSetSomeOfLt ls7 2 (.i32 0) (hLen7 ▸ (natBltTrueIff.mp rfl : 2 < 8))
  have hLenInit : lsInit.length = 8 := (listSetLength _ _ _ _ hSet2).trans hLen7
  have hGuardPrefix : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      wasmValidateLevelDagGuards =
      .normal { stack := [], locals := ls7, mem := mem } := by
    unfold wasmValidateLevelDagGuards
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 128] _ _ (execI32Const mod fuel 128 _ h128_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel nodes.length 128 [] ls0 mem hN32 h128_32)) ?_; dsimp only
    rw [show Nat.blt 128 nodes.length = false from natBltFalseOfLe hLen]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 32768] _ _ (execI32Const mod fuel 32768 _ h32768_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel ptr 32768 [] ls0 mem hPtr32 h32768_32)) ?_; dsimp only
    rw [show Nat.blt 32768 ptr = false from natBltFalseOfLe hPtrLe]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel nodes.length 24 _ ls0 mem hN32 h24_32 hMul32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ptr (nodes.length * 24) [] ls0 mem hPtr32 hMul32 hEnd32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 32768] _ _ (execI32Const mod fuel 32768 _ h32768_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (ptr + nodes.length * 24) 32768 [] ls0 mem hEnd32 h32768_32)) ?_; dsimp only
    rw [show Nat.blt 32768 (ptr + nodes.length * 24) = false from natBltFalseOfLe hEnd]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod fuel 7 (.i64 0) [] ls0 ls7 mem hSet7
  -- Loop invariant: at iteration i, all nodes j < i are well-formed and locals hold ptr, n, i, i
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ ls.length = 8 ∧
    listGetOpt ls 0 = some (.i32 ptr) ∧
    listGetOpt ls 1 = some (.i32 nodes.length) ∧
    listGetOpt ls 7 = some (.i64 i) ∧
    ∀ j nd, j < i → listGetOpt nodes j = some nd → levelNodeWf j nd = true
  let Done : WStepResult → Prop := fun r =>
    (levelDagWf nodes = true → ∃ lsN, r = .normal { stack := [], locals := lsN, mem := mem }) ∧
    (levelDagWf nodes = false → ∃ lsR, r = .ret { stack := [.i64 0], locals := lsR, mem := mem })
  have hInv0 : Inv 0 lsInit mem := by
    refine ⟨rfl, hLenInit, ?_, ?_, ?_, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    · exact (listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 7 0 _ hSet7 (by decide)).trans rfl)
    · exact (listGetOptSetNe _ _ 2 1 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 7 1 _ hSet7 (by decide)).trans rfl)
    · exact (listGetOptSetNe _ _ 2 7 _ hSet2 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)
  have hWfAll : ∀ (xs : List LevelNode) (start : Nat),
      (∀ k nd, listGetOpt xs k = some nd → levelNodeWf (start + k) nd = true) →
      levelDagWfFrom start xs = true := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro start hAll
      unfold levelDagWfFrom
      have h0 := hAll 0 x rfl
      rw [Nat.add_zero] at h0
      rw [h0, Bool.true_and]
      apply ih (start + 1)
      intro k nd hRk
      have h := hAll (k + 1) nd hRk
      rw [Nat.add_assoc start 1 k, Nat.add_comm 1 k, ← Nat.add_assoc start k 1]
      exact h
  have hLoop : Done (execInstrs mod fuel { stack := [], locals := ls7, mem := mem }
      (wasmForLoop 2 1 wasmValidateLevelDagStep)) := by
    apply execWasmForLoopDone mod 2 1 nodes.length fuel wasmValidateLevelDagStep Inv Done 0 hN32
      (by rw [Nat.add_zero]; exact hFuel) ls7 lsInit mem hSet2 hInv0.2.2.2.1 hInv0
    · intro ls m hInv
      have hWfTrue : levelDagWf nodes = true := by
        unfold levelDagWf
        rw [natBleTrueOfLe hLen, Bool.true_and]
        apply hWfAll nodes 0
        intro k nd hGk
        rw [Nat.zero_add]
        exact hInv.2.2.2.2.2 k nd (listGetOptLtLen nodes k nd hGk) hGk
      rw [hInv.1]
      exact ⟨fun _ => ⟨ls, rfl⟩, fun hF => absurd hWfTrue (by rw [hF]; exact Bool.noConfusion)⟩
    · intro f i ls m hi _ hInv hGetI hGetLim
      rw [hInv.1]
      obtain ⟨nd, hGetNd⟩ := listGetOptSomeOfLt nodes i hi
      obtain ⟨ls', hOk, hBad⟩ := execValidateLevelDagStepOk mod f ptr nodes.length i nd ls mem
        hInv.2.1 hInv.2.2.1 hInv.2.2.2.1 hGetI hInv.2.2.2.2.1 hi hLen hEnd (hDag i nd hGetNd)
      cases hWfI : levelNodeWf i nd with
      | true =>
        have ⟨hEx, hL', h0', h1', h2', h7'⟩ := hOk hWfI
        obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls' 2 (.i32 (i + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 2 < 8))
        refine Or.inl ⟨ls', mem, hEx, h2', h1', lsNext, hSetNext, ?_⟩
        refine ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL',
          (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans h0',
          (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans h1',
          (listGetOptSetNe _ _ 2 7 _ hSetNext (by decide)).trans h7',
          fun j mnd hj hGj => ?_⟩
        cases Nat.lt_or_ge j i with
        | inl hLt => exact hInv.2.2.2.2.2 j mnd hLt hGj
        | inr hGe =>
          have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEq
          rw [hGetNd] at hGj; injection hGj with hM; rw [← hM]; exact hWfI
      | false =>
        obtain ⟨lsR, hRet⟩ := hBad hWfI
        refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := lsR, mem := mem }, hRet, ?_⟩)
        have hWfFalse : levelDagWf nodes = false := by
          cases hW : levelDagWf nodes with
          | false => rfl
          | true => exact absurd (levelDagWfNode hW hGetNd) (by rw [hWfI]; exact Bool.noConfusion)
        exact ⟨fun hT => absurd hWfFalse (by rw [hT]; exact Bool.noConfusion), fun _ => ⟨lsR, rfl⟩⟩
  cases hWf : levelDagWf nodes with
  | true =>
    obtain ⟨lsN, hLoopN⟩ := hLoop.1 hWf
    refine ⟨lsN, fun _ => ?_, fun hF => Bool.noConfusion hF⟩
    unfold wasmValidateLevelDagBody
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod fuel _ wasmValidateLevelDagGuards _ _ hGuardPrefix) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 2 1 wasmValidateLevelDagStep) [.i64Const 1] _ hLoopN) ?_; dsimp only
    exact execI64Const mod fuel 1 _ (ltU64 1 rfl)
  | false =>
    obtain ⟨lsR, hLoopR⟩ := hLoop.2 hWf
    refine ⟨ls0, fun hT => Bool.noConfusion hT, fun _ => ⟨lsR, ?_⟩⟩
    unfold wasmValidateLevelDagBody
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod fuel _ wasmValidateLevelDagGuards _ _ hGuardPrefix) ?_; dsimp only
    exact execInstrsAppendRet mod fuel _ _ _ _ hLoopR

/-! ## 3. `norm_zero` (fnIdx 10), `norm_none` (fnIdx 11), `norm_succ` (fnIdx 12), `norm_max` (fnIdx 13), `norm_leq` (fnIdx 14) -/

def wasmNormZeroBody : List WInstr :=
  [ .localGet 0, .i64Const 0, .i64Store 0,
    .localGet 0, .i64Const 0, .i64Store 8 ]

def fnNormZero : WFunc :=
  { typeIdx := 6, locals := [], body := wasmNormZeroBody }

theorem execNormZeroBody (mod : WModule) (fuel dst : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages) (hDst : dst + flatNormSize ≤ xingPageBytes) :
    ∃ memOut,
      execInstrs mod fuel { stack := [], locals := [.i32 dst], mem := mem } wasmNormZeroBody =
        .normal { stack := [], locals := [.i32 dst], mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 dst ∧
      memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
      memHasFlatNorm memOut dst (some flatNormZero) := by
  have hDst32 : dst < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDst)
  have hB0 : dst + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst) hDst
  have hB8 : (dst + 8) + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst) hDst
  obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB0
  obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk (hPg1.symm ▸ hPages) hB8
  refine ⟨m2, ?_, hPg2.trans hPg1, ?_, ?_, ?_⟩
  · unfold wasmNormZeroBody
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 0] _ _ (execI64Store mod fuel 0 dst 0 [] [.i32 dst] mem m1 hDst32 u64ModPos hS1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execI64Store mod fuel 8 dst 0 [] [.i32 dst] m1 m2 hDst32 u64ModPos hS2
  · exact memPreservesRangeTrans
      (memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_refl dst)))
      (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_add_right dst 8)))
  · exact memPreservesRangeTrans
      (memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst)))
      (memPreservesRangeStoreDisj hS2 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst)))
  · unfold memHasFlatNorm flatNormZero
    refine ⟨u64ModPos, natBltTrueIff.mp rfl, ?_, ?_, fun p _ hBit => by rw [bitAtZeroFalse p] at hBit; exact Bool.noConfusion hBit⟩
    · rw [Nat.add_zero, loadU64LEStoreU64LEDisjoint hS2 (Or.inr (Nat.le_refl (dst + 8))), loadU64LEStoreU64LESelf hS1]; rfl
    · rw [loadU64LEStoreU64LESelf hS2]; rfl

def wasmNormNoneBody : List WInstr :=
  [ .localGet 0, .i64Const noneMaskSentinel, .i64Store 8 ]

def fnNormNone : WFunc :=
  { typeIdx := 6, locals := [], body := wasmNormNoneBody }

theorem execNormNoneBody (mod : WModule) (fuel dst : Nat) (mem : WMem)
    (hPages : 1 ≤ mem.pages) (hDst : dst + flatNormSize ≤ xingPageBytes) :
    ∃ memOut,
      execInstrs mod fuel { stack := [], locals := [.i32 dst], mem := mem } wasmNormNoneBody =
        .normal { stack := [], locals := [.i32 dst], mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 dst ∧
      memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
      memHasFlatNorm memOut dst none := by
  have hDst32 : dst < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDst)
  have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
  have hB8 : (dst + 8) + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst) hDst
  obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB8
  refine ⟨m1, ?_, hPg1, memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right dst 8)),
    memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst)), ?_⟩
  · unfold wasmNormNoneBody
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
    exact execI64Store mod fuel 8 dst noneMaskSentinel [] [.i32 dst] mem m1 hDst32 hSent64 hS1
  · unfold memHasFlatNorm
    rw [loadU64LEStoreU64LESelf hS1, i64MaskId hSent64]

/-! ### Compact Reusable Address & Dynamic-Bit Step Helpers -/

def wasmTestBitDyn (maskLoc idxLoc : Nat) : List WInstr :=
  [ .localGet maskLoc, .i64Const 1, .localGet idxLoc, .i64Shl, .i64And, .i64Const 0, .i64Ne ]

def wasmIdxAddr (baseLoc idxLoc stride : Nat) : List WInstr :=
  [ .localGet baseLoc, .localGet idxLoc, .i32Const stride, .i32Mul, .i32Add ]

def wasmConstIdxAddr (baseConst idxLoc stride : Nat) : List WInstr :=
  [ .i32Const baseConst, .localGet idxLoc, .i32Const stride, .i32Mul, .i32Add ]

theorem execIdxAddr (mod : WModule) (fuel baseLoc idxLoc stride base idx : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hBase : listGetOpt locals baseLoc = some (.i32 base))
    (hIdx : listGetOpt locals idxLoc = some (.i32 idx))
    (hB32 : base < u32Mod) (hI32 : idx < u32Mod) (hS32 : stride < u32Mod)
    (hM32 : idx * stride < u32Mod) (hA32 : base + idx * stride < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wasmIdxAddr baseLoc idxLoc stride) =
      .normal { stack := .i32 (base + idx * stride) :: rest, locals := locals, mem := mem } := by
  unfold wasmIdxAddr
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet baseLoc] _ _ (execLocalGet mod fuel baseLoc _ hBase)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet idxLoc] _ _ (execLocalGet mod fuel idxLoc _ hIdx)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const stride] _ _ (execI32Const mod fuel stride _ hS32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel idx stride _ locals mem hI32 hS32 hM32)) ?_; dsimp only
  exact execI32Add mod fuel base (idx * stride) rest locals mem hB32 hM32 hA32

theorem execConstIdxAddr (mod : WModule) (fuel baseConst idxLoc stride idx : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hIdx : listGetOpt locals idxLoc = some (.i32 idx))
    (hB32 : baseConst < u32Mod) (hI32 : idx < u32Mod) (hS32 : stride < u32Mod)
    (hM32 : idx * stride < u32Mod) (hA32 : baseConst + idx * stride < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wasmConstIdxAddr baseConst idxLoc stride) =
      .normal { stack := .i32 (baseConst + idx * stride) :: rest, locals := locals, mem := mem } := by
  unfold wasmConstIdxAddr
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const baseConst] _ _ (execI32Const mod fuel baseConst _ hB32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet idxLoc] _ _ (execLocalGet mod fuel idxLoc _ hIdx)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const stride] _ _ (execI32Const mod fuel stride _ hS32)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel idx stride _ locals mem hI32 hS32 hM32)) ?_; dsimp only
  exact execI32Add mod fuel baseConst (idx * stride) rest locals mem hB32 hM32 hA32

theorem add16Comm (base off : Nat) : base + 16 + off = base + off + 16 := by
  rw [Nat.add_assoc base 16 off, Nat.add_comm 16 off, ← Nat.add_assoc base off 16]

theorem add16Le (base off : Nat) : base + 16 ≤ base + off + 16 := by
  rw [← add16Comm]; exact Nat.le_add_right (base + 16) off

theorem add8Le16 (base off : Nat) : base + 8 ≤ base + off + 16 :=
  Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) base) (add16Le base off)

-- `norm_succ(src : i32, dst : i32) -> i64` (returns 1 on success, 0 on u64 overflow)
-- Params: 0=src(i32), 1=dst(i32). Locals: 2=p(i32), 3=lim(i32), 4=c(i64), 5=pmask(i64), 6=p64(i64), 7=k(i64)
def wasmNormSuccArm : List WInstr :=
  wasmIdxAddr 0 2 8 ++
  [ .i64Load 16, .localTee 7,
    .i64Const u64MaxVal, .i64Eq, .ifElse .empty [.i64Const 0, .ret] [] ] ++
  wasmIdxAddr 1 2 8 ++
  [ .localGet 7, .i64Const 1, .i64Add, .i64Store 16 ]

def wasmNormSuccStep : List WInstr :=
  wasmTestBitDyn 5 6 ++
  [ .ifElse .empty wasmNormSuccArm [],
    .localGet 6, .i64Const 1, .i64Add, .localSet 6 ]

def wasmNormSuccHead : List WInstr :=
  [ .localGet 0, .i64Load 8, .localTee 5,
    .i64Const noneMaskSentinel, .i64Eq,
    .ifElse .empty [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] [],
    .localGet 0, .i64Load 0, .localTee 4,
    .i64Const u64MaxVal, .i64Eq, .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 1, .localGet 4, .i64Const 1, .i64Add, .i64Store 0,
    .localGet 1, .localGet 5, .i64Store 8,
    .i32Const 16, .localSet 3,
    .i64Const 0, .localSet 6 ]

def wasmNormSuccBody : List WInstr :=
  wasmNormSuccHead ++ wasmForLoop 2 3 wasmNormSuccStep ++ [ .i64Const 1 ]

def fnNormSucc : WFunc :=
  { typeIdx := 3, locals := [.i32, .i32, .i64, .i64, .i64, .i64], body := wasmNormSuccBody }

theorem execNormSuccBody (mod : WModule) (fuel src dst : Nat) (oa : Option FlatNorm) (mem : WMem)
    (hPages : 1 ≤ mem.pages) (hFuel : 17 ≤ fuel)
    (hSrc : src + flatNormSize ≤ xingPageBytes)
    (hDst : dst + flatNormSize ≤ xingPageBytes)
    (hDisj : src + flatNormSize ≤ dst ∨ dst + flatNormSize ≤ src)
    (hMem : memHasFlatNorm mem src oa) :
    match oa with
    | none =>
      ∃ lsOut memOut,
        execInstrs mod fuel { stack := [], locals := [.i32 src, .i32 dst] ++ fnNormSucc.locals.map wValDefault, mem := mem }
            wasmNormSuccBody = .ret { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
        memOut.pages = mem.pages ∧
        memPreservesRange mem memOut 0 dst ∧
        memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
        memHasFlatNorm memOut dst none
    | some na =>
      (flatNormSuccOk na = true →
        ∃ lsOut memOut,
          execInstrs mod fuel { stack := [], locals := [.i32 src, .i32 dst] ++ fnNormSucc.locals.map wValDefault, mem := mem }
              wasmNormSuccBody = .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
          memOut.pages = mem.pages ∧
          memPreservesRange mem memOut 0 dst ∧
          memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
          memHasFlatNorm memOut dst (some (flatNormSucc na))) ∧
      (flatNormSuccOk na = false →
        ∃ lsOut memOut,
          execInstrs mod fuel { stack := [], locals := [.i32 src, .i32 dst] ++ fnNormSucc.locals.map wValDefault, mem := mem }
              wasmNormSuccBody = .ret { stack := [.i64 0], locals := lsOut, mem := memOut } ∧
          memOut.pages = mem.pages ∧
          memPreservesRange mem memOut 0 dst ∧
          memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes) := by
  let ls0 : List WVal := [.i32 src, .i32 dst] ++ fnNormSucc.locals.map wValDefault
  have hSrc32 : src < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right src flatNormSize) hSrc)
  have hDst32 : dst < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDst)
  have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
  have hB0 : dst + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst) hDst
  have hB8 : (dst + 8) + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst) hDst
  cases oa with
  | none =>
    unfold memHasFlatNorm at hMem
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls0 5 (.i64 noneMaskSentinel) (natBltTrueIff.mp rfl : 5 < 8)
    obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB8
    have hGet1_5 : listGetOpt ls5 1 = some (.i32 dst) :=
      (listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans rfl
    refine ⟨ls5, m1, ?_, hPg1,
      memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right dst 8)),
      memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst)), ?_⟩
    · unfold wasmNormSuccBody
      rw [listAppendAssoc]
      apply execInstrsAppendRet
      unfold wasmNormSuccHead
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 src noneMaskSentinel [] ls0 mem hSrc32 hMem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 _ [] ls0 ls5 mem hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel noneMaskSentinel noneMaskSentinel [] ls5 mem hSent64 hSent64)) ?_; dsimp only
      rw [natEqRefl noneMaskSentinel]; dsimp only [cond]
      apply execInstrsAppendRet mod fuel [.ifElse .empty [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] []]
      rw [execIfElseTrue mod fuel 1 [] ls5 mem .empty _ [] (by decide)]
      have hArm : execInstrs mod fuel { stack := [], locals := ls5, mem := mem }
          [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] =
          .ret { stack := [.i64 1], locals := ls5, mem := m1 } := by
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 8] _ _ (execI64Store mod fuel 8 dst noneMaskSentinel [] ls5 mem m1 hDst32 hSent64 hS1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
        exact execRet mod fuel _
      rw [hArm]; rfl
    · unfold memHasFlatNorm
      rw [loadU64LEStoreU64LESelf hS1, i64MaskId hSent64]
  | some na =>
    have hNaC := hMem.1
    have hNaM := hMem.2.1
    have hNaM64 : na.pmask < u64Mod := Nat.lt_trans hNaM hSent64
    have hLoadC := hMem.2.2.1
    have hLoadM := hMem.2.2.2.1
    have hLoadKs := hMem.2.2.2.2
    have hMNeSent : natEq na.pmask noneMaskSentinel = false := natEqFalseOfNe (Nat.ne_of_lt hNaM)
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls0 5 (.i64 na.pmask) (natBltTrueIff.mp rfl : 5 < 8)
    have hLen5 : ls5.length = 8 := (listSetLength _ _ _ _ hSet5).trans rfl
    obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls5 4 (.i64 na.c) (hLen5 ▸ (natBltTrueIff.mp rfl : 4 < 8))
    have hLen4 : ls4.length = 8 := (listSetLength _ _ _ _ hSet4).trans hLen5
    have hGet0_5 : listGetOpt ls5 0 = some (.i32 src) := (listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans rfl
    have hPreC : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .i64Load 8, .localTee 5,
          .i64Const noneMaskSentinel, .i64Eq,
          .ifElse .empty [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] [],
          .localGet 0, .i64Load 0, .localTee 4,
          .i64Const u64MaxVal, .i64Eq ] =
        .normal { stack := [.i32 (cond (natEq na.c u64MaxVal) 1 0)], locals := ls4, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 src na.pmask [] ls0 mem hSrc32 hLoadM)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 _ [] ls0 ls5 mem hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel na.pmask noneMaskSentinel [] ls5 mem hNaM64 hSent64)) ?_; dsimp only
      rw [hMNeSent]; dsimp only [cond]
      refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty _ []] _ _
        (by rw [execIfElseFalse mod fuel 0 [] ls5 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hGet0_5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 src na.c [] ls5 mem hSrc32 hLoadC)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localTee 4] _ _ (execLocalTee mod fuel 4 _ [] ls5 ls4 mem hSet4)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Const u64MaxVal] _ _ (execI64Const mod fuel u64MaxVal _ u64MaxValLt)) ?_; dsimp only
      exact execI64Eq mod fuel na.c u64MaxVal [] ls4 mem hNaC u64MaxValLt
    cases hCOv : Nat.blt na.c u64MaxVal with
    | false =>
      have hCEq : na.c = u64MaxVal := by
        cases Nat.lt_or_ge na.c u64MaxVal with
        | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [hCOv]; exact Bool.noConfusion)
        | inr hGe => exact Nat.le_antisymm (Nat.le_of_lt_succ hNaC) hGe
      have hOkF : flatNormSuccOk na = false := by unfold flatNormSuccOk; rw [hCOv]; rfl
      refine ⟨fun hT => by rw [hOkF] at hT; exact Bool.noConfusion hT, fun _ => ?_⟩
      refine ⟨ls4, mem, ?_, rfl, memPreservesRangeRefl mem 0 dst, memPreservesRangeRefl mem (dst + flatNormSize) xingPageBytes⟩
      unfold wasmNormSuccBody
      rw [listAppendAssoc]
      apply execInstrsAppendRet
      unfold wasmNormSuccHead
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .i64Load 8, .localTee 5,
            .i64Const noneMaskSentinel, .i64Eq,
            .ifElse .empty [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] [],
            .localGet 0, .i64Load 0, .localTee 4,
            .i64Const u64MaxVal, .i64Eq ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hPreC) ?_; dsimp only
      rw [natEqTrueOfEq hCEq]
      exact execGuardRetZero mod fuel true [] ls4 mem
    | true =>
      have hCLtMax : na.c < u64MaxVal := natBltTrueIff.mp hCOv
      have hC1Lt : na.c + 1 < u64Mod := Nat.succ_lt_succ hCLtMax
      have hCNeMax : natEq na.c u64MaxVal = false := natEqFalseOfNe (Nat.ne_of_lt hCLtMax)
      obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB0
      obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk (hPg1.symm ▸ hPages) hB8
      have hPg2Eq : m2.pages = mem.pages := hPg2.trans hPg1
      have hPres2Pre : memPreservesRange mem m2 0 dst :=
        memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_refl dst)))
          (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_add_right dst 8)))
      have hPres2Post : memPreservesRange mem m2 (dst + flatNormSize) xingPageBytes :=
        memPreservesRangeTrans
          (memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst)))
          (memPreservesRangeStoreDisj hS2 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst)))
      obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls4 3 (.i32 16) (hLen4 ▸ (natBltTrueIff.mp rfl : 3 < 8))
      have hLen3 : ls3.length = 8 := (listSetLength _ _ _ _ hSet3).trans hLen4
      obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls3 6 (.i64 0) (hLen3 ▸ (natBltTrueIff.mp rfl : 6 < 8))
      have hLen6 : ls6.length = 8 := (listSetLength _ _ _ _ hSet6).trans hLen3
      obtain ⟨lsInit, hSet2, _⟩ := listSetSomeOfLt ls6 2 (.i32 0) (hLen6 ▸ (natBltTrueIff.mp rfl : 2 < 8))
      have hLenInit : lsInit.length = 8 := (listSetLength _ _ _ _ hSet2).trans hLen6
      have hGet1_4 : listGetOpt ls4 1 = some (.i32 dst) :=
        (listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans rfl)
      have hGet4_4 : listGetOpt ls4 4 = some (.i64 na.c) := listGetOptSetSelf _ _ _ _ hSet4
      have hGet5_4 : listGetOpt ls4 5 = some (.i64 na.pmask) :=
        (listGetOptSetNe _ _ 4 5 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)
      have hHeadOk : execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmNormSuccHead =
          .normal { stack := [], locals := ls6, mem := m2 } := by
        unfold wasmNormSuccHead
        change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .i64Load 8, .localTee 5,
             .i64Const noneMaskSentinel, .i64Eq,
             .ifElse .empty [ .localGet 1, .i64Const noneMaskSentinel, .i64Store 8, .i64Const 1, .ret ] [],
             .localGet 0, .i64Load 0, .localTee 4,
             .i64Const u64MaxVal, .i64Eq ] ++
           [ .ifElse .empty [.i64Const 0, .ret] [],
             .localGet 1, .localGet 4, .i64Const 1, .i64Add, .i64Store 0,
             .localGet 1, .localGet 5, .i64Store 8,
             .i32Const 16, .localSet 3,
             .i64Const 0, .localSet 6 ]) = _
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hPreC) ?_; dsimp only
        rw [hCNeMax]
        refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls4 mem)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Add] _ _ (execI64Add mod fuel na.c 1 _ ls4 mem hNaC (ltU64 1 rfl) hC1Lt)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 0] _ _ (execI64Store mod fuel 0 dst (na.c + 1) [] ls4 mem m1 hDst32 hC1Lt hS1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 8] _ _ (execI64Store mod fuel 8 dst na.pmask [] ls4 m1 m2 hDst32 hNaM64 hS2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localSet 3] _ _ (execLocalSet mod fuel 3 (.i32 16) [] ls4 ls3 m2 hSet3)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
        exact execLocalSet mod fuel 6 (.i64 0) [] ls3 ls6 m2 hSet6
      -- Loop invariant over p = 0..16
      let Inv : Nat → List WVal → WMem → Prop := fun p ls m =>
        m.pages = mem.pages ∧
        memPreservesRange mem m 0 dst ∧
        memPreservesRange mem m (dst + flatNormSize) xingPageBytes ∧
        loadU64LE m (dst + 0) = some (na.c + 1) ∧
        loadU64LE m (dst + 8) = some na.pmask ∧
        ls.length = 8 ∧
        listGetOpt ls 0 = some (.i32 src) ∧
        listGetOpt ls 1 = some (.i32 dst) ∧
        listGetOpt ls 3 = some (.i32 16) ∧
        listGetOpt ls 5 = some (.i64 na.pmask) ∧
        listGetOpt ls 6 = some (.i64 p) ∧
        flatNormSuccOkPs na p = true ∧
        (∀ q, q < p → bitAt na.pmask q = true → loadU64LE m (dst + 16 + q * 8) = some (na.ks q + 1))
      let Done : WStepResult → Prop := fun r =>
        (flatNormSuccOkPs na maxLevelParams = true →
          ∃ lsN mN, r = .normal { stack := [], locals := lsN, mem := mN } ∧
            mN.pages = mem.pages ∧
            memPreservesRange mem mN 0 dst ∧
            memPreservesRange mem mN (dst + flatNormSize) xingPageBytes ∧
            memHasFlatNorm mN dst (some (flatNormSucc na))) ∧
        (flatNormSuccOkPs na maxLevelParams = false →
          ∃ lsR mR, r = .ret { stack := [.i64 0], locals := lsR, mem := mR } ∧
            mR.pages = mem.pages ∧
            memPreservesRange mem mR 0 dst ∧
            memPreservesRange mem mR (dst + flatNormSize) xingPageBytes)
      have hInv0 : Inv 0 lsInit m2 := by
        refine ⟨hPg2Eq, hPres2Pre, hPres2Post, ?_, ?_, hLenInit, ?_, ?_, ?_, ?_, ?_, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [Nat.add_zero, loadU64LEStoreU64LEDisjoint hS2 (Or.inr (Nat.le_refl (dst + 8))),
              loadU64LEStoreU64LESelf hS1, i64MaskId hC1Lt]
        · rw [loadU64LEStoreU64LESelf hS2, i64MaskId hNaM64]
        · exact (listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans
            ((listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans
              ((listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans
                ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans hGet0_5)))
        · exact (listGetOptSetNe _ _ 2 1 _ hSet2 (by decide)).trans
            ((listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans
              ((listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans hGet1_4))
        · exact (listGetOptSetNe _ _ 2 3 _ hSet2 (by decide)).trans
            ((listGetOptSetNe _ _ 6 3 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3))
        · exact (listGetOptSetNe _ _ 2 5 _ hSet2 (by decide)).trans
            ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans
              ((listGetOptSetNe _ _ 3 5 _ hSet3 (by decide)).trans hGet5_4))
        · exact (listGetOptSetNe _ _ 2 6 _ hSet2 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)
      have hLoop : Done (execInstrs mod fuel { stack := [], locals := ls6, mem := m2 } (wasmForLoop 2 3 wasmNormSuccStep)) := by
        apply execWasmForLoopDone mod 2 3 16 fuel wasmNormSuccStep Inv Done 0
          (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)) (by rw [Nat.add_zero]; exact hFuel)
          ls6 lsInit m2 hSet2 hInv0.2.2.2.2.2.2.2.2.1 hInv0
        · intro ls m hI
          have hOk16 : flatNormSuccOkPs na maxLevelParams = true := hI.2.2.2.2.2.2.2.2.2.2.2.1
          refine ⟨fun _ => ⟨ls, m, rfl, hI.1, hI.2.1, hI.2.2.1, ?_⟩,
            fun hF => by rw [hOk16] at hF; exact Bool.noConfusion hF⟩
          unfold memHasFlatNorm flatNormSucc
          refine ⟨hC1Lt, hNaM, hI.2.2.2.1, hI.2.2.2.2.1, fun q hq hBq => ?_⟩
          dsimp only; rw [hBq]; dsimp only [cond]
          exact hI.2.2.2.2.2.2.2.2.2.2.2.2 q hq hBq
        · intro f p ls m hp _ hI hGetP hGetLim
          have hP32 : p < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hp) (natBleTrueIff 16 65536 |>.mp rfl))
          have hP64 : p < u64Mod := ltU64 p (natBltTrueOfLt (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 1024)))
          have hP1_64 : p + 1 < u64Mod := ltU64 (p + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hp (natBltTrueIff.mp rfl : 16 < 1024)))
          have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
          have hP8Le : p * 8 + 8 ≤ 128 := by
            have h1 : (p + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hp
            rw [Nat.succ_mul] at h1; exact h1
          have hP8_32 : p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hP8Le) (natBleTrueIff 128 65536 |>.mp rfl))
          have hSrcP_32 : src + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) src) hSrc)
          have hDstP_32 : dst + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) dst) hDst)
          have hL := hI.2.2.2.2.2.1
          have hGet0 := hI.2.2.2.2.2.2.1
          have hGet1 := hI.2.2.2.2.2.2.2.1
          have hGet5 := hI.2.2.2.2.2.2.2.2.2.1
          have hGet6 := hI.2.2.2.2.2.2.2.2.2.2.1
          have hTest := execTestDynBit64 mod f 5 6 { stack := [], locals := ls, mem := m } na.pmask p hGet5 hGet6 hNaM64 (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 64))
          cases hBit : bitAt na.pmask p with
          | false =>
            obtain ⟨ls6', hSet6', _⟩ := listSetSomeOfLt ls 6 (.i64 (p + 1)) (hL ▸ (natBltTrueIff.mp rfl : 6 < 8))
            have hL' := (listSetLength _ _ _ _ hSet6').trans hL
            obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls6' 2 (.i32 (p + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 2 < 8))
            refine Or.inl ⟨ls6', m, ?_, (listGetOptSetNe _ _ 6 2 _ hSet6' (by decide)).trans hGetP,
              (listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim, lsNext, hSetNext, ?_⟩
            · unfold wasmNormSuccStep
              refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 5 6) _ _ hTest) ?_; dsimp only
              rw [hBit]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty wasmNormSuccArm []] _ _
                (by rw [execIfElseFalse mod f 0 [] ls m .empty wasmNormSuccArm [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hGet6)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls m hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
              exact execLocalSet mod f 6 (.i64 (p + 1)) [] ls ls6' m hSet6'
            · refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, (listSetLength _ _ _ _ hSetNext).trans hL',
                (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6' (by decide)).trans hGet0),
                (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6' (by decide)).trans hGet1),
                (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim),
                (listGetOptSetNe _ _ 2 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6' (by decide)).trans hGet5),
                (listGetOptSetNe _ _ 2 6 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6'),
                by unfold flatNormSuccOkPs; rw [hI.2.2.2.2.2.2.2.2.2.2.2.1, hBit]; rfl,
                fun q hq hBq => ?_⟩
              cases Nat.lt_or_ge q p with
              | inl hLt => exact hI.2.2.2.2.2.2.2.2.2.2.2.2 q hLt hBq
              | inr hGe =>
                have hEq : q = p := Nat.le_antisymm (Nat.le_of_lt_succ hq) hGe
                subst hEq; rw [hBit] at hBq; exact Bool.noConfusion hBq
          | true =>
            -- load src + p * 8 + 16 (which equals src + 16 + p * 8), preserved from mem because src disjoint from dst!
            have hLoadKP : loadU64LE m (src + p * 8 + 16) = some (na.ks p) := by
              have hAddrEq : src + p * 8 + 16 = src + 16 + p * 8 := by
                rw [Nat.add_assoc src (p * 8) 16, Nat.add_comm (p * 8) 16, ← Nat.add_assoc src 16 (p * 8)]
              rw [hAddrEq]
              have hInSrc : src + 16 + p * 8 + 8 ≤ src + flatNormSize := by
                have h1 : src + 16 + p * 8 + 8 = src + (16 + (p * 8 + 8)) := by
                  rw [Nat.add_assoc src 16 (p * 8), Nat.add_assoc src (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
                rw [h1]
                exact Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) src
              cases hDisj with
              | inl hL =>
                rw [hI.2.1 _ (Nat.zero_le _) (Nat.le_trans hInSrc hL)]
                exact hLoadKs p hp hBit
              | inr hR =>
                rw [hI.2.2.1 _ (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right src 16) (Nat.le_add_right _ _))) (Nat.le_trans hInSrc hSrc)]
                exact hLoadKs p hp hBit
            have hKLt : na.ks p < u64Mod := loadU64LELt hLoadKP
            obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls 7 (.i64 (na.ks p)) (hL ▸ (natBltTrueIff.mp rfl : 7 < 8))
            have hL7 := (listSetLength _ _ _ _ hSet7).trans hL
            have hArmPre : execInstrs mod f { stack := [], locals := ls, mem := m }
                (wasmIdxAddr 0 2 8 ++ [ .i64Load 16, .localTee 7, .i64Const u64MaxVal, .i64Eq ]) =
                .normal { stack := [.i32 (cond (natEq (na.ks p) u64MaxVal) 1 0)], locals := ls7, mem := m } := by
              refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 2 8) _ _
                (execIdxAddr mod f 0 2 8 src p [] ls m hGet0 hGetP hSrc32 hP32 h8_32 hP8_32 hSrcP_32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (src + p * 8) (na.ks p) [] ls m hSrcP_32 hLoadKP)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localTee 7] _ _ (execLocalTee mod f 7 _ [] ls ls7 m hSet7)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const u64MaxVal] _ _ (execI64Const mod f u64MaxVal _ u64MaxValLt)) ?_; dsimp only
              exact execI64Eq mod f (na.ks p) u64MaxVal [] ls7 m hKLt u64MaxValLt
            cases hKOv : Nat.blt (na.ks p) u64MaxVal with
            | false =>
              have hKEq : na.ks p = u64MaxVal := by
                cases Nat.lt_or_ge (na.ks p) u64MaxVal with
                | inl hLt => exact absurd (natBltTrueOfLt hLt) (by rw [hKOv]; exact Bool.noConfusion)
                | inr hGe => exact Nat.le_antisymm (Nat.le_of_lt_succ hKLt) hGe
              have hOkFalse : flatNormSuccOkPs na maxLevelParams = false := by
                have aux : ∀ n, p < n → flatNormSuccOkPs na n = false := by
                  intro n
                  induction n with
                  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
                  | succ n' ihn =>
                    intro hpn
                    unfold flatNormSuccOkPs
                    cases Nat.lt_or_ge p n' with
                    | inl hLt => rw [ihn hLt]; rfl
                    | inr hGe =>
                      have hEq : p = n' := Nat.le_antisymm (Nat.le_of_lt_succ hpn) hGe
                      subst hEq; rw [hBit, hKOv]; rw [Bool.not_true, Bool.false_or, Bool.and_false]
                exact aux maxLevelParams hp
              refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls7, mem := m }, ?_,
                ⟨fun hT => by rw [hOkFalse] at hT; exact Bool.noConfusion hT, fun _ => ⟨ls7, m, rfl, hI.1, hI.2.1, hI.2.2.1⟩⟩⟩)
              unfold wasmNormSuccStep
              refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 5 6) _ _ hTest) ?_; dsimp only
              rw [hBit]; dsimp only [cond]
              apply execInstrsAppendRet mod f [.ifElse .empty wasmNormSuccArm []]
              rw [execIfElseTrue mod f 1 [] ls m .empty wasmNormSuccArm [] (by decide)]
              have hArmRet : execInstrs mod f { stack := [], locals := ls, mem := m } wasmNormSuccArm =
                  .ret { stack := [.i64 0], locals := ls7, mem := m } := by
                unfold wasmNormSuccArm
                rw [listAppendAssoc]
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  (((wasmIdxAddr 0 2 8 ++ [.i64Load 16, .localTee 7, .i64Const u64MaxVal, .i64Eq]) ++
                    [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
                apply execInstrsAppendRet
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hArmPre) ?_; dsimp only
                rw [natEqTrueOfEq hKEq]
                exact execGuardRetZero mod f true [] ls7 m
              rw [hArmRet]; rfl
            | true =>
              have hK1Lt : na.ks p + 1 < u64Mod := Nat.succ_lt_succ (natBltTrueIff.mp hKOv)
              have hKNeMax : natEq (na.ks p) u64MaxVal = false := natEqFalseOfNe (Nat.ne_of_lt (natBltTrueIff.mp hKOv))
              have hStoreBnd : (dst + p * 8 + 16) + 8 ≤ xingPageBytes := by
                have h1 : dst + p * 8 + 16 + 8 = dst + (16 + (p * 8 + 8)) := by
                  rw [Nat.add_assoc dst (p * 8) 16, Nat.add_comm (p * 8) 16,
                      ← Nat.add_assoc dst 16 (p * 8), Nat.add_assoc dst 16 (p * 8),
                      Nat.add_assoc dst (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
                rw [h1]
                exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) dst) hDst
              obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
              obtain ⟨ls6', hSet6', _⟩ := listSetSomeOfLt ls7 6 (.i64 (p + 1)) (hL7 ▸ (natBltTrueIff.mp rfl : 6 < 8))
              have hL6' := (listSetLength _ _ _ _ hSet6').trans hL7
              obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls6' 2 (.i32 (p + 1)) (hL6' ▸ (natBltTrueIff.mp rfl : 2 < 8))
              have hGet1_7 : listGetOpt ls7 1 = some (.i32 dst) := (listGetOptSetNe _ _ 7 1 _ hSet7 (by decide)).trans hGet1
              have hGet2_7 : listGetOpt ls7 2 = some (.i32 p) := (listGetOptSetNe _ _ 7 2 _ hSet7 (by decide)).trans hGetP
              have hGet6_7 : listGetOpt ls7 6 = some (.i64 p) := (listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans hGet6
              have hGet7_7 : listGetOpt ls7 7 = some (.i64 (na.ks p)) := listGetOptSetSelf _ _ _ _ hSet7
              have hArmOk : execInstrs mod f { stack := [], locals := ls, mem := m } wasmNormSuccArm =
                  .normal { stack := [], locals := ls7, mem := m' } := by
                unfold wasmNormSuccArm
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  ((wasmIdxAddr 0 2 8 ++ [.i64Load 16, .localTee 7, .i64Const u64MaxVal, .i64Eq]) ++
                   ([.ifElse .empty [.i64Const 0, .ret] []] ++
                    (wasmIdxAddr 1 2 8 ++ [.localGet 7, .i64Const 1, .i64Add, .i64Store 16]))) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hArmPre) ?_; dsimp only
                rw [hKNeMax]
                refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod f false [] ls7 m)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 1 2 8) _ _
                  (execIdxAddr mod f 1 2 8 dst p [] ls7 m hGet1_7 hGet2_7 hDst32 hP32 h8_32 hP8_32 hDstP_32)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hGet7_7)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f (na.ks p) 1 _ ls7 m hKLt (ltU64 1 rfl) hK1Lt)) ?_; dsimp only
                exact execI64Store mod f 16 (dst + p * 8) (na.ks p + 1) [] ls7 m m' hDstP_32 hK1Lt hS'
              refine Or.inl ⟨ls6', m', ?_, (listGetOptSetNe _ _ 6 2 _ hSet6' (by decide)).trans hGet2_7,
                (listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans ((listGetOptSetNe _ _ 7 3 _ hSet7 (by decide)).trans hGetLim),
                lsNext, hSetNext, ?_⟩
              · unfold wasmNormSuccStep
                refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 5 6) _ _ hTest) ?_; dsimp only
                rw [hBit]; dsimp only [cond]
                refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty wasmNormSuccArm []] _ _
                  (by rw [execIfElseTrue mod f 1 [] ls m .empty wasmNormSuccArm [] (by decide), hArmOk]; rfl)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hGet6_7)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls7 m' hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
                exact execLocalSet mod f 6 (.i64 (p + 1)) [] ls7 ls6' m' hSet6'
              · have hDPre : dst ≤ dst + p * 8 + 16 := Nat.le_trans (Nat.le_add_right dst _) (Nat.le_add_right _ 16)
                have hDPost : dst + p * 8 + 16 + 8 ≤ dst + flatNormSize := by
                  have h1 : dst + p * 8 + 16 + 8 = dst + (16 + (p * 8 + 8)) := by
                    rw [Nat.add_assoc dst (p * 8) 16, Nat.add_comm (p * 8) 16,
                        ← Nat.add_assoc dst 16 (p * 8), Nat.add_assoc dst 16 (p * 8),
                        Nat.add_assoc dst (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
                  rw [h1]; exact Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) dst
                refine ⟨hPg'.trans hI.1,
                  memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr hDPre)),
                  memPreservesRangeTrans hI.2.2.1 (memPreservesRangeStoreDisj hS' (Or.inl hDPost)), ?_, ?_,
                  (listSetLength _ _ _ _ hSetNext).trans hL6',
                  (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6' (by decide)).trans ((listGetOptSetNe _ _ 7 0 _ hSet7 (by decide)).trans hGet0)),
                  (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6' (by decide)).trans hGet1_7),
                  (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans ((listGetOptSetNe _ _ 7 3 _ hSet7 (by decide)).trans hGetLim)),
                  (listGetOptSetNe _ _ 2 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6' (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans hGet5)),
                  (listGetOptSetNe _ _ 2 6 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6'),
                  by unfold flatNormSuccOkPs; rw [hI.2.2.2.2.2.2.2.2.2.2.2.1, hBit, hKOv]; rfl,
                  fun q hq hBq => ?_⟩
                · rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr (by rw [Nat.add_zero]; exact add8Le16 dst (p * 8)))]
                  exact hI.2.2.2.1
                · rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr (by rw [Nat.add_assoc dst 8 8]; exact add16Le dst (p * 8)))]
                  exact hI.2.2.2.2.1
                · cases Nat.lt_or_ge q p with
                  | inl hLt =>
                    have hQDisj : dst + 16 + q * 8 + 8 ≤ dst + p * 8 + 16 := by
                      have h1 : (q + 1) * 8 ≤ p * 8 := Nat.mul_le_mul_right 8 hLt
                      rw [Nat.succ_mul] at h1
                      have h2 : dst + 16 + q * 8 + 8 = dst + 16 + (q * 8 + 8) := Nat.add_assoc _ _ 8
                      have h3 : dst + p * 8 + 16 = dst + 16 + p * 8 := by
                        rw [Nat.add_assoc dst (p * 8) 16, Nat.add_comm (p * 8) 16, ← Nat.add_assoc dst 16 (p * 8)]
                      rw [h2, h3]; exact Nat.add_le_add_left h1 (dst + 16)
                    rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hQDisj)]
                    exact hI.2.2.2.2.2.2.2.2.2.2.2.2 q hLt hBq
                  | inr hGe =>
                    have hEq : q = p := Nat.le_antisymm (Nat.le_of_lt_succ hq) hGe
                    subst hEq
                    have hAddrEq : dst + 16 + q * 8 = dst + q * 8 + 16 := by
                      rw [Nat.add_assoc dst 16 (q * 8), Nat.add_comm 16 (q * 8), ← Nat.add_assoc dst (q * 8) 16]
                    rw [hAddrEq, loadU64LEStoreU64LESelf hS', i64MaskId hK1Lt]
      have hOkEq : flatNormSuccOk na = flatNormSuccOkPs na maxLevelParams := by
        unfold flatNormSuccOk; rw [hCOv]; rfl
      refine ⟨fun hT => ?_, fun hF => ?_⟩
      · rw [hOkEq] at hT
        obtain ⟨lsN, mN, hLN, hPgN, hPr1, hPr2, hMN⟩ := hLoop.1 hT
        refine ⟨lsN, mN, ?_, hPgN, hPr1, hPr2, hMN⟩
        unfold wasmNormSuccBody
        rw [listAppendAssoc]
        refine Eq.trans (execInstrSeq mod fuel _ wasmNormSuccHead _ _ hHeadOk) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 2 3 wasmNormSuccStep) [.i64Const 1] _ hLN) ?_; dsimp only
        exact execI64Const mod fuel 1 _ (ltU64 1 rfl)
      · rw [hOkEq] at hF
        obtain ⟨lsR, mR, hLR, hPgR, hPr1, hPr2⟩ := hLoop.2 hF
        refine ⟨lsR, mR, ?_, hPgR, hPr1, hPr2⟩
        unfold wasmNormSuccBody
        rw [listAppendAssoc]
        refine Eq.trans (execInstrSeq mod fuel _ wasmNormSuccHead _ _ hHeadOk) ?_; dsimp only
        exact execInstrsAppendRet mod fuel _ _ _ _ hLR

-- `norm_max(srcA : i32, srcB : i32, dst : i32) -> ()`
-- Params: 0=srcA(i32), 1=srcB(i32), 2=dst(i32).
-- Locals: 3=p(i32), 4=lim(i32), 5=ma(i64), 6=mb(i64), 7=ca(i64), 8=cb(i64), 9=p64(i64), 10=ba(i32), 11=bb(i32), 12=ka(i64), 13=kb(i64)
def wasmNormMaxStep : List WInstr :=
  wasmTestBitDyn 5 9 ++ [ .localSet 10 ] ++
  wasmTestBitDyn 6 9 ++ [ .localSet 11,
    .localGet 10,
    .ifElse .empty
      (wasmIdxAddr 0 3 8 ++ [ .i64Load 16, .localSet 12,
        .localGet 11,
        .ifElse .empty
          (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
           wasmIdxAddr 2 3 8 ++ wasmMaxU64 12 13 ++ [ .i64Store 16 ])
          (wasmIdxAddr 2 3 8 ++ [ .localGet 12, .i64Store 16 ]) ])
      [ .localGet 11,
        .ifElse .empty
          (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
           wasmIdxAddr 2 3 8 ++ [ .localGet 13, .i64Store 16 ])
          [] ],
    .localGet 9, .i64Const 1, .i64Add, .localSet 9 ]

def wasmNormMaxHead : List WInstr :=
  [ .localGet 0, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq,
    .localGet 1, .i64Load 8, .localTee 6, .i64Const noneMaskSentinel, .i64Eq, .i32Or,
    .ifElse .empty [ .localGet 2, .i64Const noneMaskSentinel, .i64Store 8, .ret ] [],
    .localGet 0, .i64Load 0, .localSet 7,
    .localGet 1, .i64Load 0, .localSet 8,
    .localGet 2 ] ++ wasmMaxU64 7 8 ++
  [ .i64Store 0,
    .localGet 2, .localGet 5, .localGet 6, .i64Or, .i64Store 8,
    .i32Const 16, .localSet 4,
    .i64Const 0, .localSet 9 ]

def wasmNormMaxBody : List WInstr :=
  wasmNormMaxHead ++ wasmForLoop 3 4 wasmNormMaxStep

def fnNormMax : WFunc :=
  { typeIdx := 7,
    locals := [.i32, .i32, .i64, .i64, .i64, .i64, .i64, .i32, .i32, .i64, .i64],
    body := wasmNormMaxBody }

-- `norm_leq(ptrA : i32, ptrB : i32) -> i64` (returns 1 iff both `some` and `flatNormLeq a b = true`, else 0)
-- Params: 0=ptrA(i32), 1=ptrB(i32). Locals: 2=p(i32), 3=lim(i32), 4=ma(i64), 5=mb(i64), 6=p64(i64)
def wasmNormLeqArm : List WInstr :=
  wasmIdxAddr 0 2 8 ++ [ .i64Load 16 ] ++
  wasmIdxAddr 1 2 8 ++ [ .i64Load 16,
    .i64GtU, .ifElse .empty [.i64Const 0, .ret] [] ]

def wasmNormLeqStep : List WInstr :=
  wasmTestBitDyn 4 6 ++
  [ .ifElse .empty wasmNormLeqArm [],
    .localGet 6, .i64Const 1, .i64Add, .localSet 6 ]

def wasmNormLeqHead : List WInstr :=
  [ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
    .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU,
    .ifElse .empty [.i64Const 0, .ret] [],
    .localGet 4, .localGet 5, .i64And, .localGet 4, .i64Ne,
    .ifElse .empty [.i64Const 0, .ret] [],
    .i32Const 16, .localSet 3,
    .i64Const 0, .localSet 6 ]

def wasmNormLeqBody : List WInstr :=
  wasmNormLeqHead ++ wasmForLoop 2 3 wasmNormLeqStep ++ [ .i64Const 1 ]

def fnNormLeq : WFunc :=
  { typeIdx := 3, locals := [.i32, .i32, .i64, .i64, .i64], body := wasmNormLeqBody }

theorem execNormMaxBody (mod : WModule) (fuel srcA srcB dst : Nat)
    (oa ob : Option FlatNorm) (mem : WMem)
    (hPages : 1 ≤ mem.pages) (hFuel : 17 ≤ fuel)
    (hSrcA : srcA + flatNormSize ≤ xingPageBytes)
    (hSrcB : srcB + flatNormSize ≤ xingPageBytes)
    (hDst : dst + flatNormSize ≤ xingPageBytes)
    (hDisjA : srcA + flatNormSize ≤ dst ∨ dst + flatNormSize ≤ srcA)
    (hDisjB : srcB + flatNormSize ≤ dst ∨ dst + flatNormSize ≤ srcB)
    (hMemA : memHasFlatNorm mem srcA oa)
    (hMemB : memHasFlatNorm mem srcB ob) :
    let resOpt : Option FlatNorm := match oa with
      | none => none
      | some na => match ob with | none => none | some nb => some (flatNormMax na nb)
    ∃ lsOut memOut,
      (execInstrs mod fuel { stack := [], locals := [.i32 srcA, .i32 srcB, .i32 dst] ++ fnNormMax.locals.map wValDefault, mem := mem }
          wasmNormMaxBody = .normal { stack := [], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel { stack := [], locals := [.i32 srcA, .i32 srcB, .i32 dst] ++ fnNormMax.locals.map wValDefault, mem := mem }
          wasmNormMaxBody = .ret { stack := [], locals := lsOut, mem := memOut }) ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 dst ∧
      memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
      memHasFlatNorm memOut dst resOpt := by
  let ls0 : List WVal := [.i32 srcA, .i32 srcB, .i32 dst] ++ fnNormMax.locals.map wValDefault
  have hSrcA32 : srcA < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right srcA flatNormSize) hSrcA)
  have hSrcB32 : srcB < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right srcB flatNormSize) hSrcB)
  have hDst32 : dst < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right dst flatNormSize) hDst)
  have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
  have hB0 : dst + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst) hDst
  have hB8 : (dst + 8) + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst) hDst
  have hMaskValA : ∃ ma, ma < u64Mod ∧ loadU64LE mem (srcA + 8) = some ma ∧
      (match oa with | none => ma = noneMaskSentinel | some na => ma = na.pmask ∧ na.pmask < noneMaskSentinel) := by
    cases oa with
    | none => exact ⟨noneMaskSentinel, hSent64, hMemA, rfl⟩
    | some na => exact ⟨na.pmask, Nat.lt_trans hMemA.2.1 hSent64, hMemA.2.2.2.1, ⟨rfl, hMemA.2.1⟩⟩
  have hMaskValB : ∃ mb, mb < u64Mod ∧ loadU64LE mem (srcB + 8) = some mb ∧
      (match ob with | none => mb = noneMaskSentinel | some nb => mb = nb.pmask ∧ nb.pmask < noneMaskSentinel) := by
    cases ob with
    | none => exact ⟨noneMaskSentinel, hSent64, hMemB, rfl⟩
    | some nb => exact ⟨nb.pmask, Nat.lt_trans hMemB.2.1 hSent64, hMemB.2.2.2.1, ⟨rfl, hMemB.2.1⟩⟩
  obtain ⟨ma, hMa64, hLoadMA, hMaSpec⟩ := hMaskValA
  obtain ⟨mb, hMb64, hLoadMB, hMbSpec⟩ := hMaskValB
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls0 5 (.i64 ma) (natBltTrueIff.mp rfl : 5 < 14)
  have hLen5 : ls5.length = 14 := (listSetLength _ _ _ _ hSet5).trans rfl
  obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 mb) (hLen5 ▸ (natBltTrueIff.mp rfl : 6 < 14))
  have hLen6 : ls6.length = 14 := (listSetLength _ _ _ _ hSet6).trans hLen5
  have hGet1_5 : listGetOpt ls5 1 = some (.i32 srcB) := (listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans rfl
  have hGet2_6 : listGetOpt ls6 2 = some (.i32 dst) :=
    (listGetOptSetNe _ _ 6 2 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5 (by decide)).trans rfl)
  have hOrCheck : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq,
        .localGet 1, .i64Load 8, .localTee 6, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] =
      .normal { stack := [.i32 (cond (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) 1 0)], locals := ls6, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 srcA ma [] ls0 mem hSrcA32 hLoadMA)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 _ [] ls0 ls5 mem hSet5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel ma noneMaskSentinel [] ls5 mem hMa64 hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 srcB mb _ ls5 mem hSrcB32 hLoadMB)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localTee 6] _ _ (execLocalTee mod fuel 6 _ _ ls5 ls6 mem hSet6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel mb noneMaskSentinel _ ls6 mem hMb64 hSent64)) ?_; dsimp only
    exact execI32OrBool mod fuel (natEq ma noneMaskSentinel) (natEq mb noneMaskSentinel) [] ls6 mem
  have hRetNone : (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) = true →
      ∃ lsOut memOut,
        execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmNormMaxBody =
          .ret { stack := [], locals := lsOut, mem := memOut } ∧
        memOut.pages = mem.pages ∧
        memPreservesRange mem memOut 0 dst ∧
        memPreservesRange mem memOut (dst + flatNormSize) xingPageBytes ∧
        memHasFlatNorm memOut dst none := by
    intro hOrT
    obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB8
    refine ⟨ls6, m1, ?_, hPg1,
      memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right dst 8)),
      memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst)), ?_⟩
    · unfold wasmNormMaxBody
      apply execInstrsAppendRet
      unfold wasmNormMaxHead
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        (([ .localGet 0, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq,
            .localGet 1, .i64Load 8, .localTee 6, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
          [.ifElse .empty [ .localGet 2, .i64Const noneMaskSentinel, .i64Store 8, .ret ] []]) ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hOrCheck) ?_; dsimp only
      rw [hOrT]; dsimp only [cond]
      rw [execIfElseTrue mod fuel 1 [] ls6 mem .empty _ [] (by decide)]
      have hArm : execInstrs mod fuel { stack := [], locals := ls6, mem := mem }
          [ .localGet 2, .i64Const noneMaskSentinel, .i64Store 8, .ret ] =
          .ret { stack := [], locals := ls6, mem := m1 } := by
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ hGet2_6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 8] _ _ (execI64Store mod fuel 8 dst noneMaskSentinel [] ls6 mem m1 hDst32 hSent64 hS1)) ?_; dsimp only
        exact execRet mod fuel _
      rw [hArm]; rfl
    · unfold memHasFlatNorm
      rw [loadU64LEStoreU64LESelf hS1, i64MaskId hSent64]
  cases oa with
  | none =>
    have hOrT : (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) = true := by
      rw [hMaSpec, natEqRefl noneMaskSentinel]; rfl
    obtain ⟨lsOut, memOut, hR, hPg, hP1, hP2, hN⟩ := hRetNone hOrT
    exact ⟨lsOut, memOut, Or.inr hR, hPg, hP1, hP2, hN⟩
  | some na =>
    cases ob with
    | none =>
      have hOrT : (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) = true := by
        rw [hMbSpec, natEqRefl noneMaskSentinel, Bool.or_true]
      obtain ⟨lsOut, memOut, hR, hPg, hP1, hP2, hN⟩ := hRetNone hOrT
      exact ⟨lsOut, memOut, Or.inr hR, hPg, hP1, hP2, hN⟩
    | some nb =>
      dsimp only at hMaSpec hMbSpec
      have hEqMa : ma = na.pmask := hMaSpec.1
      have hEqMb : mb = nb.pmask := hMbSpec.1
      subst hEqMa; subst hEqMb
      have hOrF : (natEq na.pmask noneMaskSentinel || natEq nb.pmask noneMaskSentinel) = false := by
        rw [natEqFalseOfNe (Nat.ne_of_lt hMaSpec.2), natEqFalseOfNe (Nat.ne_of_lt hMbSpec.2)]; rfl
      have hOrLtSent : bitOr64 na.pmask nb.pmask < noneMaskSentinel :=
        bitOr64LtPow2 (natBleTrueIff 16 64 |>.mp rfl) hMaSpec.2 hMbSpec.2
      have hOr64 : bitOr64 na.pmask nb.pmask < u64Mod := Nat.lt_trans hOrLtSent hSent64
      have hMaxCLt : xMax na.c nb.c < u64Mod := xMaxLt hMemA.1 hMemB.1
      obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 na.c) (hLen6 ▸ (natBltTrueIff.mp rfl : 7 < 14))
      have hLen7 := (listSetLength _ _ _ _ hSet7).trans hLen6
      obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i64 nb.c) (hLen7 ▸ (natBltTrueIff.mp rfl : 8 < 14))
      have hLen8 := (listSetLength _ _ _ _ hSet8).trans hLen7
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls8 4 (.i32 16) (hLen8 ▸ (natBltTrueIff.mp rfl : 4 < 14))
      have hLen4 := (listSetLength _ _ _ _ hSet4).trans hLen8
      obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls4 9 (.i64 0) (hLen4 ▸ (natBltTrueIff.mp rfl : 9 < 14))
      have hLen9 := (listSetLength _ _ _ _ hSet9).trans hLen4
      obtain ⟨lsInit, hSet3, _⟩ := listSetSomeOfLt ls9 3 (.i32 0) (hLen9 ▸ (natBltTrueIff.mp rfl : 3 < 14))
      have hLenInit := (listSetLength _ _ _ _ hSet3).trans hLen9
      obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB0
      obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk (hPg1.symm ▸ hPages) hB8
      have hGet0_6 : listGetOpt ls6 0 = some (.i32 srcA) :=
        (listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans rfl)
      have hGet1_7 : listGetOpt ls7 1 = some (.i32 srcB) :=
        (listGetOptSetNe _ _ 7 1 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans hGet1_5)
      have hGet2_8 : listGetOpt ls8 2 = some (.i32 dst) :=
        (listGetOptSetNe _ _ 8 2 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 2 _ hSet7 (by decide)).trans hGet2_6)
      have hGet5_8 : listGetOpt ls8 5 = some (.i64 na.pmask) :=
        (listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans
          ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans
            ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))
      have hGet6_8 : listGetOpt ls8 6 = some (.i64 nb.pmask) :=
        (listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans
          ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))
      have hGet7_8 : listGetOpt ls8 7 = some (.i64 na.c) :=
        (listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)
      have hGet8_8 : listGetOpt ls8 8 = some (.i64 nb.c) := listGetOptSetSelf _ _ _ _ hSet8
      have hHeadOk : execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmNormMaxHead =
          .normal { stack := [], locals := ls9, mem := m2 } := by
        unfold wasmNormMaxHead
        change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq,
             .localGet 1, .i64Load 8, .localTee 6, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
           ([ .ifElse .empty [ .localGet 2, .i64Const noneMaskSentinel, .i64Store 8, .ret ] [],
              .localGet 0, .i64Load 0, .localSet 7,
              .localGet 1, .i64Load 0, .localSet 8,
              .localGet 2 ] ++
            (wasmMaxU64 7 8 ++
             [ .i64Store 0,
               .localGet 2, .localGet 5, .localGet 6, .i64Or, .i64Store 8,
               .i32Const 16, .localSet 4,
               .i64Const 0, .localSet 9 ]))) = _
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hOrCheck) ?_; dsimp only
        rw [hOrF]; dsimp only [cond]
        refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty _ []] _ _
          (by rw [execIfElseFalse mod fuel 0 [] ls6 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hGet0_6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 srcA na.c [] ls6 mem hSrcA32 hMemA.2.2.1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localSet 7] _ _ (execLocalSet mod fuel 7 (.i64 na.c) [] ls6 ls7 mem hSet7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 srcB nb.c [] ls7 mem hSrcB32 hMemB.2.2.1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localSet 8] _ _ (execLocalSet mod fuel 8 (.i64 nb.c) [] ls7 ls8 mem hSet8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ hGet2_8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ (wasmMaxU64 7 8) _ _
          (execMaxU64 mod fuel 7 8 na.c nb.c [.i32 dst] ls8 mem hMemA.1 hMemB.1 hGet7_8 hGet8_8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 0] _ _ (execI64Store mod fuel 0 dst (xMax na.c nb.c) [] ls8 mem m1 hDst32 hMaxCLt hS1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ hGet2_8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 6] _ _ (execLocalGet mod fuel 6 _ hGet6_8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Or] _ _ (execI64Or mod fuel na.pmask nb.pmask _ ls8 m1 hMa64 hMb64)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Store 8] _ _ (execI64Store mod fuel 8 dst (bitOr64 na.pmask nb.pmask) [] ls8 m1 m2 hDst32 hOr64 hS2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localSet 4] _ _ (execLocalSet mod fuel 4 (.i32 16) [] ls8 ls4 m2 hSet4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
        exact execLocalSet mod fuel 9 (.i64 0) [] ls4 ls9 m2 hSet9
      -- Loop over p = 0..15 computing ks[p]
      let Inv : Nat → List WVal → WMem → Prop := fun p ls m =>
        m.pages = mem.pages ∧
        memPreservesRange mem m 0 dst ∧
        memPreservesRange mem m (dst + flatNormSize) xingPageBytes ∧
        loadU64LE m (dst + 0) = some (xMax na.c nb.c) ∧
        loadU64LE m (dst + 8) = some (bitOr64 na.pmask nb.pmask) ∧
        ls.length = 14 ∧
        listGetOpt ls 0 = some (.i32 srcA) ∧
        listGetOpt ls 1 = some (.i32 srcB) ∧
        listGetOpt ls 2 = some (.i32 dst) ∧
        listGetOpt ls 4 = some (.i32 16) ∧
        listGetOpt ls 5 = some (.i64 na.pmask) ∧
        listGetOpt ls 6 = some (.i64 nb.pmask) ∧
        listGetOpt ls 9 = some (.i64 p) ∧
        ∀ q, q < p → bitAt (bitOr64 na.pmask nb.pmask) q = true →
          loadU64LE m (dst + 16 + q * 8) = some ((flatNormMax na nb).ks q)
      have hInv0 : Inv 0 lsInit m2 := by
        refine ⟨hPg2.trans hPg1,
          memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_refl dst))) (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_add_right dst 8))),
          memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inl (Nat.add_le_add_left (natBleTrueIff 8 144 |>.mp rfl) dst)))
            (memPreservesRangeStoreDisj hS2 (Or.inl (Nat.add_assoc dst 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 144 |>.mp rfl) dst))),
          ?_, ?_, hLenInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [Nat.add_zero, loadU64LEStoreU64LEDisjoint hS2 (Or.inr (Nat.le_refl (dst + 8))),
              loadU64LEStoreU64LESelf hS1, i64MaskId hMaxCLt]
        · rw [loadU64LEStoreU64LESelf hS2, i64MaskId hOr64]
        · exact (listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 8 0 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 0 _ hSet7 (by decide)).trans hGet0_6))))
        · exact (listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 8 1 _ hSet8 (by decide)).trans hGet1_7)))
        · exact (listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans hGet2_8))
        · exact (listGetOptSetNe _ _ 3 4 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4))
        · exact (listGetOptSetNe _ _ 3 5 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 4 5 _ hSet4 (by decide)).trans hGet5_8))
        · exact (listGetOptSetNe _ _ 3 6 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 4 6 _ hSet4 (by decide)).trans hGet6_8))
        · exact (listGetOptSetNe _ _ 3 9 _ hSet3 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9)
      obtain ⟨lsOut, memOut, hLoop, hInvEnd⟩ :=
        execWasmForLoop mod 3 4 16 fuel wasmNormMaxStep Inv 0
          (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)) (by rw [Nat.add_zero]; exact hFuel)
          ls9 lsInit m2 hSet3 hInv0.2.2.2.2.2.2.2.2.2.1 hInv0 (fun f p ls m hp _ hI hGetP hGetLim => by
            have hP32 : p < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hp) (natBleTrueIff 16 65536 |>.mp rfl))
            have hP64 : p < u64Mod := ltU64 p (natBltTrueOfLt (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 1024)))
            have hP1_64 : p + 1 < u64Mod := ltU64 (p + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hp (natBltTrueIff.mp rfl : 16 < 1024)))
            have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
            have hP8Le : p * 8 + 8 ≤ 128 := by
              have h1 : (p + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hp
              rw [Nat.succ_mul] at h1; exact h1
            have hP8_32 : p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hP8Le) (natBleTrueIff 128 65536 |>.mp rfl))
            have hSrcAP_32 : srcA + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) srcA) hSrcA)
            have hSrcBP_32 : srcB + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) srcB) hSrcB)
            have hDstP_32 : dst + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) dst) hDst)
            have hL := hI.2.2.2.2.2.1
            have hGet0 := hI.2.2.2.2.2.2.1
            have hGet1 := hI.2.2.2.2.2.2.2.1
            have hGet2 := hI.2.2.2.2.2.2.2.2.1
            have hGet5 := hI.2.2.2.2.2.2.2.2.2.2.1
            have hGet6 := hI.2.2.2.2.2.2.2.2.2.2.2.1
            have hGet9 := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hP64Lt : p < 64 := Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 64)
            obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls 10 (.i32 (cond (bitAt na.pmask p) 1 0)) (hL ▸ (natBltTrueIff.mp rfl : 10 < 14))
            have hL10 := (listSetLength _ _ _ _ hSet10).trans hL
            obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i32 (cond (bitAt nb.pmask p) 1 0)) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 14))
            have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
            have hPres11 : ∀ k, k < 10 → listGetOpt ls11 k = listGetOpt ls k := fun k hk =>
              (listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 10 < 11)))).trans
                (listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt hk))
            have hGet10_11 : listGetOpt ls11 10 = some (.i32 (cond (bitAt na.pmask p) 1 0)) :=
              (listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10)
            have hGet11_11 : listGetOpt ls11 11 = some (.i32 (cond (bitAt nb.pmask p) 1 0)) :=
              listGetOptSetSelf _ _ _ _ hSet11
            have hBitPrefix : execInstrs mod f { stack := [], locals := ls, mem := m }
                (wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10]) =
                .normal { stack := [.i32 (cond (bitAt na.pmask p) 1 0)], locals := ls11, mem := m } := by
              rw [listAppendAssoc, listAppendAssoc]
              refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 5 9) _ _
                (execTestDynBit64 mod f 5 9 _ na.pmask p hGet5 hGet9 hMa64 hP64Lt)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 10] _ _ (execLocalSet mod f 10 _ [] ls ls10 m hSet10)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 6 9) _ _
                (execTestDynBit64 mod f 6 9 _ nb.pmask p
                  ((listGetOptSetNe _ _ 10 6 _ hSet10 (by decide)).trans hGet6)
                  ((listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)).trans hGet9) hMb64 hP64Lt)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls10 ls11 m hSet11)) ?_; dsimp only
              exact execLocalGet mod f 10 _ hGet10_11
            have hLoadAP : bitAt na.pmask p = true → loadU64LE m (srcA + p * 8 + 16) = some (na.ks p) := fun hBa => by
              rw [← add16Comm srcA (p * 8)]
              have hIn : srcA + 16 + p * 8 + 8 ≤ srcA + flatNormSize := by
                have h1 : srcA + 16 + p * 8 + 8 = srcA + (16 + (p * 8 + 8)) := by
                  rw [Nat.add_assoc srcA 16 (p * 8), Nat.add_assoc srcA (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
                rw [h1]; exact Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) srcA
              cases hDisjA with
              | inl hL => rw [hI.2.1 _ (Nat.zero_le _) (Nat.le_trans hIn hL)]; exact hMemA.2.2.2.2 p hp hBa
              | inr hR => rw [hI.2.2.1 _ (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right srcA 16) (Nat.le_add_right _ _))) (Nat.le_trans hIn hSrcA)]; exact hMemA.2.2.2.2 p hp hBa
            have hLoadBP : bitAt nb.pmask p = true → loadU64LE m (srcB + p * 8 + 16) = some (nb.ks p) := fun hBb => by
              rw [← add16Comm srcB (p * 8)]
              have hIn : srcB + 16 + p * 8 + 8 ≤ srcB + flatNormSize := by
                have h1 : srcB + 16 + p * 8 + 8 = srcB + (16 + (p * 8 + 8)) := by
                  rw [Nat.add_assoc srcB 16 (p * 8), Nat.add_assoc srcB (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
                rw [h1]; exact Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) srcB
              cases hDisjB with
              | inl hL => rw [hI.2.1 _ (Nat.zero_le _) (Nat.le_trans hIn hL)]; exact hMemB.2.2.2.2 p hp hBb
              | inr hR => rw [hI.2.2.1 _ (Nat.le_trans hR (Nat.le_trans (Nat.le_add_right srcB 16) (Nat.le_add_right _ _))) (Nat.le_trans hIn hSrcB)]; exact hMemB.2.2.2.2 p hp hBb
            have hStoreBnd : (dst + p * 8 + 16) + 8 ≤ xingPageBytes := by
              rw [← add16Comm dst (p * 8)]
              have h1 : dst + 16 + p * 8 + 8 = dst + (16 + (p * 8 + 8)) := by
                rw [Nat.add_assoc dst 16 (p * 8), Nat.add_assoc dst (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
              rw [h1]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) dst) hDst
            have hDPre : dst ≤ dst + p * 8 + 16 := Nat.le_trans (Nat.le_add_right dst _) (Nat.le_add_right _ 16)
            have hDPost : dst + p * 8 + 16 + 8 ≤ dst + flatNormSize := by
              rw [← add16Comm dst (p * 8)]
              have h1 : dst + 16 + p * 8 + 8 = dst + (16 + (p * 8 + 8)) := by
                rw [Nat.add_assoc dst 16 (p * 8), Nat.add_assoc dst (16 + p * 8) 8, Nat.add_assoc 16 (p * 8) 8]
              rw [h1]; exact Nat.add_le_add_left (Nat.add_le_add_left hP8Le 16) dst
            have hFinishStore : ∀ (lsMid : List WVal) (m' : WMem) (valP : Nat),
                lsMid.length = 14 →
                (∀ k, k < 10 → listGetOpt lsMid k = listGetOpt ls k) →
                storeU64LE m (dst + p * 8 + 16) valP = some m' →
                valP < u64Mod →
                (bitAt (bitOr64 na.pmask nb.pmask) p = true → valP = (flatNormMax na nb).ks p) →
                execInstrs mod f { stack := [], locals := ls, mem := m }
                  (wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10,
                    .ifElse .empty
                      (wasmIdxAddr 0 3 8 ++ [ .i64Load 16, .localSet 12,
                        .localGet 11,
                        .ifElse .empty
                          (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                           wasmIdxAddr 2 3 8 ++ wasmMaxU64 12 13 ++ [ .i64Store 16 ])
                          (wasmIdxAddr 2 3 8 ++ [ .localGet 12, .i64Store 16 ]) ])
                      [ .localGet 11,
                        .ifElse .empty
                          (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                           wasmIdxAddr 2 3 8 ++ [ .localGet 13, .i64Store 16 ])
                          [] ]]) =
                  .normal { stack := [], locals := lsMid, mem := m' } →
                ∃ ls' mOut,
                  execInstrs mod f { stack := [], locals := ls, mem := m } wasmNormMaxStep =
                    .normal { stack := [], locals := ls', mem := mOut } ∧
                  listGetOpt ls' 3 = some (.i32 p) ∧ listGetOpt ls' 4 = some (.i32 16) ∧
                  ∃ lsNext, listSet ls' 3 (.i32 (p + 1)) = some lsNext ∧ Inv (p + 1) lsNext mOut := by
              intro lsMid m' valP hLMid hPresMid hS' hVLt hVEq hMidEx
              obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt lsMid 9 (.i64 (p + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 9 < 14))
              have hL9' := (listSetLength _ _ _ _ hSet9').trans hLMid
              obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls9' 3 (.i32 (p + 1)) (hL9' ▸ (natBltTrueIff.mp rfl : 3 < 14))
              refine ⟨ls9', m', ?_, (listGetOptSetNe _ _ 9 3 _ hSet9' (by decide)).trans ((hPresMid 3 (natBltTrueIff.mp rfl)).trans hGetP),
                (listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((hPresMid 4 (natBltTrueIff.mp rfl)).trans hGetLim),
                lsNext, hSetNext, ?_⟩
              · unfold wasmNormMaxStep
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  ((wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10, _]) ++
                   [.localGet 9, .i64Const 1, .i64Add, .localSet 9]) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hMidEx) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ ((hPresMid 9 (natBltTrueIff.mp rfl)).trans hGet9))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] lsMid m' hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
                exact execLocalSet mod f 9 (.i64 (p + 1)) [] lsMid ls9' m' hSet9'
              · refine ⟨(storeU64LEPages hS').trans hI.1,
                  memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr hDPre)),
                  memPreservesRangeTrans hI.2.2.1 (memPreservesRangeStoreDisj hS' (Or.inl hDPost)), ?_, ?_,
                  (listSetLength _ _ _ _ hSetNext).trans hL9',
                  (listGetOptSetNe _ _ 3 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9' (by decide)).trans ((hPresMid 0 (natBltTrueIff.mp rfl)).trans hGet0)),
                  (listGetOptSetNe _ _ 3 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9' (by decide)).trans ((hPresMid 1 (natBltTrueIff.mp rfl)).trans hGet1)),
                  (listGetOptSetNe _ _ 3 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9' (by decide)).trans ((hPresMid 2 (natBltTrueIff.mp rfl)).trans hGet2)),
                  (listGetOptSetNe _ _ 3 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((hPresMid 4 (natBltTrueIff.mp rfl)).trans hGetLim)),
                  (listGetOptSetNe _ _ 3 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9' (by decide)).trans ((hPresMid 5 (natBltTrueIff.mp rfl)).trans hGet5)),
                  (listGetOptSetNe _ _ 3 6 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9' (by decide)).trans ((hPresMid 6 (natBltTrueIff.mp rfl)).trans hGet6)),
                  (listGetOptSetNe _ _ 3 9 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9'),
                  fun q hq hBq => ?_⟩
                · rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr (by rw [Nat.add_zero]; exact add8Le16 dst (p * 8)))]; exact hI.2.2.2.1
                · rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr (by rw [Nat.add_assoc dst 8 8]; exact add16Le dst (p * 8)))]; exact hI.2.2.2.2.1
                · cases Nat.lt_or_ge q p with
                  | inl hLt =>
                    have hQDisj : dst + 16 + q * 8 + 8 ≤ dst + p * 8 + 16 := by
                      have h1 : (q + 1) * 8 ≤ p * 8 := Nat.mul_le_mul_right 8 hLt
                      rw [Nat.succ_mul] at h1
                      rw [Nat.add_assoc (dst + 16) (q * 8) 8, ← add16Comm dst (p * 8)]
                      exact Nat.add_le_add_left h1 (dst + 16)
                    rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hQDisj)]
                    exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2 q hLt hBq
                  | inr hGe =>
                    have hEq : q = p := Nat.le_antisymm (Nat.le_of_lt_succ hq) hGe
                    subst hEq
                    rw [add16Comm dst (q * 8), loadU64LEStoreU64LESelf hS', i64MaskId hVLt, hVEq hBq]
            cases hBa : bitAt na.pmask p with
            | true =>
              have hLA := hLoadAP hBa
              have hKaLt : na.ks p < u64Mod := loadU64LELt hLA
              obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 (na.ks p)) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 14))
              have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
              have hPres12 : ∀ k, k < 10 → listGetOpt ls12 k = listGetOpt ls k := fun k hk =>
                (listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 10 < 12)))).trans (hPres11 k hk)
              cases hBb : bitAt nb.pmask p with
              | true =>
                have hLB := hLoadBP hBb
                have hKbLt : nb.ks p < u64Mod := loadU64LELt hLB
                have hMaxKLt : xMax (na.ks p) (nb.ks p) < u64Mod := xMaxLt hKaLt hKbLt
                obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 (nb.ks p)) (hL12 ▸ (natBltTrueIff.mp rfl : 13 < 14))
                have hL13 := (listSetLength _ _ _ _ hSet13).trans hL12
                have hPres13 : ∀ k, k < 10 → listGetOpt ls13 k = listGetOpt ls k := fun k hk =>
                  (listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 10 < 13)))).trans (hPres12 k hk)
                obtain ⟨m', hS', _⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
                apply hFinishStore ls13 m' (xMax (na.ks p) (nb.ks p)) hL13 hPres13 hS' hMaxKLt
                  (fun _ => by unfold flatNormMax; dsimp only; rw [hBa, hBb]; rfl)
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  ((wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10]) ++ [.ifElse .empty _ _]) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hBitPrefix) ?_; dsimp only
                rw [hBa]; dsimp only [cond]
                rw [execIfElseTrue mod f 1 [] ls11 m .empty _ _ (by decide)]
                have hThen : execInstrs mod f { stack := [], locals := ls11, mem := m }
                    (wasmIdxAddr 0 3 8 ++ [ .i64Load 16, .localSet 12, .localGet 11,
                      .ifElse .empty
                        (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                         wasmIdxAddr 2 3 8 ++ wasmMaxU64 12 13 ++ [ .i64Store 16 ])
                        (wasmIdxAddr 2 3 8 ++ [ .localGet 12, .i64Store 16 ]) ]) =
                    .normal { stack := [], locals := ls13, mem := m' } := by
                  refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 3 8) _ _
                    (execIdxAddr mod f 0 3 8 srcA p [] ls11 m ((hPres11 0 (natBltTrueIff.mp rfl)).trans hGet0)
                      ((hPres11 3 (natBltTrueIff.mp rfl)).trans hGetP) hSrcA32 hP32 h8_32 hP8_32 hSrcAP_32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (srcA + p * 8) (na.ks p) [] ls11 m hSrcAP_32 hLA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 (.i64 (na.ks p)) [] ls11 ls12 m hSet12)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _
                    (execLocalGet mod f 11 _ ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans hGet11_11))) ?_; dsimp only
                  rw [hBb]; dsimp only [cond]
                  rw [execIfElseTrue mod f 1 [] ls12 m .empty _ _ (by decide)]
                  have hInner : execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                       wasmIdxAddr 2 3 8 ++ wasmMaxU64 12 13 ++ [ .i64Store 16 ]) =
                      .normal { stack := [], locals := ls13, mem := m' } := by
                    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
                    refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 1 3 8) _ _
                      (execIdxAddr mod f 1 3 8 srcB p [] ls12 m ((hPres12 1 (natBltTrueIff.mp rfl)).trans hGet1)
                        ((hPres12 3 (natBltTrueIff.mp rfl)).trans hGetP) hSrcB32 hP32 h8_32 hP8_32 hSrcBP_32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (srcB + p * 8) (nb.ks p) [] ls12 m hSrcBP_32 hLB)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localSet 13] _ _ (execLocalSet mod f 13 (.i64 (nb.ks p)) [] ls12 ls13 m hSet13)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 2 3 8) _ _
                      (execIdxAddr mod f 2 3 8 dst p [] ls13 m ((hPres13 2 (natBltTrueIff.mp rfl)).trans hGet2)
                        ((hPres13 3 (natBltTrueIff.mp rfl)).trans hGetP) hDst32 hP32 h8_32 hP8_32 hDstP_32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 12 13) _ _
                      (execMaxU64 mod f 12 13 (na.ks p) (nb.ks p) [.i32 (dst + p * 8)] ls13 m hKaLt hKbLt
                        ((listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet12))
                        (listGetOptSetSelf _ _ _ _ hSet13))) ?_; dsimp only
                    exact execI64Store mod f 16 (dst + p * 8) (xMax (na.ks p) (nb.ks p)) [] ls13 m m' hDstP_32 hMaxKLt hS'
                  rw [hInner]; rfl
                rw [hThen]; rfl
              | false =>
                obtain ⟨m', hS', _⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
                apply hFinishStore ls12 m' (na.ks p) hL12 hPres12 hS' hKaLt
                  (fun _ => by unfold flatNormMax; dsimp only; rw [hBa, hBb]; rfl)
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  ((wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10]) ++ [.ifElse .empty _ _]) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hBitPrefix) ?_; dsimp only
                rw [hBa]; dsimp only [cond]
                rw [execIfElseTrue mod f 1 [] ls11 m .empty _ _ (by decide)]
                have hThen : execInstrs mod f { stack := [], locals := ls11, mem := m }
                    (wasmIdxAddr 0 3 8 ++ [ .i64Load 16, .localSet 12, .localGet 11,
                      .ifElse .empty
                        (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                         wasmIdxAddr 2 3 8 ++ wasmMaxU64 12 13 ++ [ .i64Store 16 ])
                        (wasmIdxAddr 2 3 8 ++ [ .localGet 12, .i64Store 16 ]) ]) =
                    .normal { stack := [], locals := ls12, mem := m' } := by
                  refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 3 8) _ _
                    (execIdxAddr mod f 0 3 8 srcA p [] ls11 m ((hPres11 0 (natBltTrueIff.mp rfl)).trans hGet0)
                      ((hPres11 3 (natBltTrueIff.mp rfl)).trans hGetP) hSrcA32 hP32 h8_32 hP8_32 hSrcAP_32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (srcA + p * 8) (na.ks p) [] ls11 m hSrcAP_32 hLA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 (.i64 (na.ks p)) [] ls11 ls12 m hSet12)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _
                    (execLocalGet mod f 11 _ ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans hGet11_11))) ?_; dsimp only
                  rw [hBb]; dsimp only [cond]
                  rw [execIfElseFalse mod f 0 [] ls12 m .empty _ _ rfl]
                  have hElse : execInstrs mod f { stack := [], locals := ls12, mem := m }
                      (wasmIdxAddr 2 3 8 ++ [ .localGet 12, .i64Store 16 ]) =
                      .normal { stack := [], locals := ls12, mem := m' } := by
                    refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 2 3 8) _ _
                      (execIdxAddr mod f 2 3 8 dst p [] ls12 m ((hPres12 2 (natBltTrueIff.mp rfl)).trans hGet2)
                        ((hPres12 3 (natBltTrueIff.mp rfl)).trans hGetP) hDst32 hP32 h8_32 hP8_32 hDstP_32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
                    exact execI64Store mod f 16 (dst + p * 8) (na.ks p) [] ls12 m m' hDstP_32 hKaLt hS'
                  rw [hElse]; rfl
                rw [hThen]; rfl
            | false =>
              cases hBb : bitAt nb.pmask p with
              | true =>
                have hLB := hLoadBP hBb
                have hKbLt : nb.ks p < u64Mod := loadU64LELt hLB
                obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls11 13 (.i64 (nb.ks p)) (hL11 ▸ (natBltTrueIff.mp rfl : 13 < 14))
                have hL13 := (listSetLength _ _ _ _ hSet13).trans hL11
                have hPres13 : ∀ k, k < 10 → listGetOpt ls13 k = listGetOpt ls k := fun k hk =>
                  (listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl : 10 < 13)))).trans (hPres11 k hk)
                obtain ⟨m', hS', _⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
                apply hFinishStore ls13 m' (nb.ks p) hL13 hPres13 hS' hKbLt
                  (fun _ => by unfold flatNormMax; dsimp only; rw [hBa, hBb]; rfl)
                change execInstrs mod f { stack := [], locals := ls, mem := m }
                  ((wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10]) ++ [.ifElse .empty _ _]) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _ hBitPrefix) ?_; dsimp only
                rw [hBa]; dsimp only [cond]
                rw [execIfElseFalse mod f 0 [] ls11 m .empty _ _ rfl]
                have hElse : execInstrs mod f { stack := [], locals := ls11, mem := m }
                    [ .localGet 11,
                      .ifElse .empty
                        (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                         wasmIdxAddr 2 3 8 ++ [ .localGet 13, .i64Store 16 ])
                        [] ] = .normal { stack := [], locals := ls13, mem := m' } := by
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _ (execLocalGet mod f 11 _ hGet11_11)) ?_; dsimp only
                  rw [hBb]; dsimp only [cond]
                  rw [execIfElseTrue mod f 1 [] ls11 m .empty _ [] (by decide)]
                  have hIn : execInstrs mod f { stack := [], locals := ls11, mem := m }
                      (wasmIdxAddr 1 3 8 ++ [ .i64Load 16, .localSet 13 ] ++
                       wasmIdxAddr 2 3 8 ++ [ .localGet 13, .i64Store 16 ]) =
                      .normal { stack := [], locals := ls13, mem := m' } := by
                    rw [listAppendAssoc, listAppendAssoc]
                    refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 1 3 8) _ _
                      (execIdxAddr mod f 1 3 8 srcB p [] ls11 m ((hPres11 1 (natBltTrueIff.mp rfl)).trans hGet1)
                        ((hPres11 3 (natBltTrueIff.mp rfl)).trans hGetP) hSrcB32 hP32 h8_32 hP8_32 hSrcBP_32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (srcB + p * 8) (nb.ks p) [] ls11 m hSrcBP_32 hLB)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localSet 13] _ _ (execLocalSet mod f 13 (.i64 (nb.ks p)) [] ls11 ls13 m hSet13)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 2 3 8) _ _
                      (execIdxAddr mod f 2 3 8 dst p [] ls13 m ((hPres13 2 (natBltTrueIff.mp rfl)).trans hGet2)
                        ((hPres13 3 (natBltTrueIff.mp rfl)).trans hGetP) hDst32 hP32 h8_32 hP8_32 hDstP_32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq mod f _ [.localGet 13] _ _ (execLocalGet mod f 13 _ (listGetOptSetSelf _ _ _ _ hSet13))) ?_; dsimp only
                    exact execI64Store mod f 16 (dst + p * 8) (nb.ks p) [] ls13 m m' hDstP_32 hKbLt hS'
                  rw [hIn]; rfl
                rw [hElse]; rfl
              | false =>
                obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls11 9 (.i64 (p + 1)) (hL11 ▸ (natBltTrueIff.mp rfl : 9 < 14))
                have hL9' := (listSetLength _ _ _ _ hSet9').trans hL11
                obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls9' 3 (.i32 (p + 1)) (hL9' ▸ (natBltTrueIff.mp rfl : 3 < 14))
                refine ⟨ls9', m, ?_, (listGetOptSetNe _ _ 9 3 _ hSet9' (by decide)).trans ((hPres11 3 (natBltTrueIff.mp rfl)).trans hGetP),
                  (listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((hPres11 4 (natBltTrueIff.mp rfl)).trans hGetLim),
                  lsNext, hSetNext, ?_⟩
                · unfold wasmNormMaxStep
                  change execInstrs mod f { stack := [], locals := ls, mem := m }
                    ((wasmTestBitDyn 5 9 ++ [.localSet 10] ++ wasmTestBitDyn 6 9 ++ [.localSet 11, .localGet 10]) ++
                     ([.ifElse .empty _ _] ++ [.localGet 9, .i64Const 1, .i64Add, .localSet 9])) = _
                  refine Eq.trans (execInstrSeq mod f _ _ _ _ hBitPrefix) ?_; dsimp only
                  rw [hBa]; dsimp only [cond]
                  have hBothF : ∀ tb1 tb2, execInstrs mod f { stack := [.i32 0], locals := ls11, mem := m }
                      [.ifElse .empty tb1 [ .localGet 11, .ifElse .empty tb2 [] ]] =
                      .normal { stack := [], locals := ls11, mem := m } := fun tb1 tb2 => by
                    rw [execIfElseFalse mod f 0 [] ls11 m .empty tb1 _ rfl]
                    have hE : execInstrs mod f { stack := [], locals := ls11, mem := m }
                        [.localGet 11, .ifElse .empty tb2 []] = .normal { stack := [], locals := ls11, mem := m } := by
                      refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _ (execLocalGet mod f 11 _ hGet11_11)) ?_; dsimp only
                      rw [hBb]; dsimp only [cond]
                      rw [execIfElseFalse mod f 0 [] ls11 m .empty tb2 [] rfl, execInstrsNil]; rfl
                    rw [hE]; rfl
                  refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ _] _ _ (hBothF _ _)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ ((hPres11 9 (natBltTrueIff.mp rfl)).trans hGet9))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls11 m hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
                  exact execLocalSet mod f 9 (.i64 (p + 1)) [] ls11 ls9' m hSet9'
                · refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
                    (listSetLength _ _ _ _ hSetNext).trans hL9',
                    (listGetOptSetNe _ _ 3 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9' (by decide)).trans ((hPres11 0 (natBltTrueIff.mp rfl)).trans hGet0)),
                    (listGetOptSetNe _ _ 3 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9' (by decide)).trans ((hPres11 1 (natBltTrueIff.mp rfl)).trans hGet1)),
                    (listGetOptSetNe _ _ 3 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9' (by decide)).trans ((hPres11 2 (natBltTrueIff.mp rfl)).trans hGet2)),
                    (listGetOptSetNe _ _ 3 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9' (by decide)).trans ((hPres11 4 (natBltTrueIff.mp rfl)).trans hGetLim)),
                    (listGetOptSetNe _ _ 3 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9' (by decide)).trans ((hPres11 5 (natBltTrueIff.mp rfl)).trans hGet5)),
                    (listGetOptSetNe _ _ 3 6 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9' (by decide)).trans ((hPres11 6 (natBltTrueIff.mp rfl)).trans hGet6)),
                    (listGetOptSetNe _ _ 3 9 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9'),
                    fun q hq hBq => ?_⟩
                  cases Nat.lt_or_ge q p with
                  | inl hLt => exact hI.2.2.2.2.2.2.2.2.2.2.2.2.2 q hLt hBq
                  | inr hGe =>
                    have hEq : q = p := Nat.le_antisymm (Nat.le_of_lt_succ hq) hGe
                    subst hEq
                    unfold bitOr64 at hBq
                    rw [bitAtBitOrN 64 na.pmask nb.pmask q hP64Lt, hBa, hBb] at hBq
                    exact Bool.noConfusion hBq)
      refine ⟨lsOut, memOut, Or.inl ?_, hInvEnd.1, hInvEnd.2.1, hInvEnd.2.2.1,
        ⟨hMaxCLt, hOrLtSent, hInvEnd.2.2.2.1, hInvEnd.2.2.2.2.1, hInvEnd.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      unfold wasmNormMaxBody
      refine Eq.trans (execInstrSeq mod fuel _ wasmNormMaxHead _ _ hHeadOk) ?_; dsimp only
      exact hLoop

theorem execNormLeqBody (mod : WModule) (fuel ptrA ptrB : Nat)
    (oa ob : Option FlatNorm) (mem : WMem) (hFuel : 17 ≤ fuel)
    (hPtrA : ptrA + flatNormSize ≤ xingPageBytes)
    (hPtrB : ptrB + flatNormSize ≤ xingPageBytes)
    (hMemA : memHasFlatNorm mem ptrA oa)
    (hMemB : memHasFlatNorm mem ptrB ob) :
    let expected : Bool := match oa with
      | none => false
      | some na => match ob with | none => false | some nb => flatNormLeq na nb
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 ptrA, .i32 ptrB] ++ fnNormLeq.locals.map wValDefault, mem := mem }
          wasmNormLeqBody = .normal { stack := [.i64 (cond expected 1 0)], locals := lsOut, mem := mem } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 ptrA, .i32 ptrB] ++ fnNormLeq.locals.map wValDefault, mem := mem }
          wasmNormLeqBody = .ret { stack := [.i64 (cond expected 1 0)], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 ptrA, .i32 ptrB] ++ fnNormLeq.locals.map wValDefault
  have hPtrA32 : ptrA < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ptrA flatNormSize) hPtrA)
  have hPtrB32 : ptrB < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right ptrB flatNormSize) hPtrB)
  have hSent64 : noneMaskSentinel < u64Mod := ltU64OfLtPage (Nat.le_refl 65536)
  have hMaskValA : ∃ ma, ma < u64Mod ∧ loadU64LE mem (ptrA + 8) = some ma ∧
      (match oa with | none => ma = noneMaskSentinel | some na => ma = na.pmask ∧ na.pmask < noneMaskSentinel) := by
    cases oa with
    | none => exact ⟨noneMaskSentinel, hSent64, hMemA, rfl⟩
    | some na => exact ⟨na.pmask, Nat.lt_trans hMemA.2.1 hSent64, hMemA.2.2.2.1, ⟨rfl, hMemA.2.1⟩⟩
  have hMaskValB : ∃ mb, mb < u64Mod ∧ loadU64LE mem (ptrB + 8) = some mb ∧
      (match ob with | none => mb = noneMaskSentinel | some nb => mb = nb.pmask ∧ nb.pmask < noneMaskSentinel) := by
    cases ob with
    | none => exact ⟨noneMaskSentinel, hSent64, hMemB, rfl⟩
    | some nb => exact ⟨nb.pmask, Nat.lt_trans hMemB.2.1 hSent64, hMemB.2.2.2.1, ⟨rfl, hMemB.2.1⟩⟩
  obtain ⟨ma, hMa64, hLoadMA, hMaSpec⟩ := hMaskValA
  obtain ⟨mb, hMb64, hLoadMB, hMbSpec⟩ := hMaskValB
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i64 ma) (natBltTrueIff.mp rfl : 4 < 7)
  have hLen4 : ls4.length = 7 := (listSetLength _ _ _ _ hSet4).trans rfl
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 mb) (hLen4 ▸ (natBltTrueIff.mp rfl : 5 < 7))
  have hLen5 : ls5.length = 7 := (listSetLength _ _ _ _ hSet5).trans hLen4
  have hGet1_4 : listGetOpt ls4 1 = some (.i32 ptrB) := (listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans rfl
  have hOrCheck : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
        .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] =
      .normal { stack := [.i32 (cond (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) 1 0)], locals := ls5, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 ptrA ma [] ls0 mem hPtrA32 hLoadMA)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localTee 4] _ _ (execLocalTee mod fuel 4 _ [] ls0 ls4 mem hSet4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel ma noneMaskSentinel [] ls4 mem hMa64 hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 8] _ _ (execI64Load mod fuel 8 ptrB mb _ ls4 mem hPtrB32 hLoadMB)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localTee 5] _ _ (execLocalTee mod fuel 5 _ _ ls4 ls5 mem hSet5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const noneMaskSentinel] _ _ (execI64Const mod fuel noneMaskSentinel _ hSent64)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Eq] _ _ (execI64Eq mod fuel mb noneMaskSentinel _ ls5 mem hMb64 hSent64)) ?_; dsimp only
    exact execI32OrBool mod fuel (natEq ma noneMaskSentinel) (natEq mb noneMaskSentinel) [] ls5 mem
  have hRet0OfOr : (natEq ma noneMaskSentinel || natEq mb noneMaskSentinel) = true →
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmNormLeqBody =
        .ret { stack := [.i64 0], locals := ls5, mem := mem } := by
    intro hOrT
    unfold wasmNormLeqBody
    rw [listAppendAssoc]
    apply execInstrsAppendRet
    unfold wasmNormLeqHead
    change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      (([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
          .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
        [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hOrCheck) ?_; dsimp only
    rw [hOrT]
    exact execGuardRetZero mod fuel true [] ls5 mem
  cases oa with
  | none =>
    exact ⟨ls5, Or.inr (hRet0OfOr (by rw [hMaSpec, natEqRefl noneMaskSentinel]; rfl))⟩
  | some na =>
    cases ob with
    | none =>
      exact ⟨ls5, Or.inr (hRet0OfOr (by rw [hMbSpec, natEqRefl noneMaskSentinel, Bool.or_true]))⟩
    | some nb =>
      dsimp only at hMaSpec hMbSpec
      have hEqMa : ma = na.pmask := hMaSpec.1
      have hEqMb : mb = nb.pmask := hMbSpec.1
      subst hEqMa; subst hEqMb
      have hOrF : (natEq na.pmask noneMaskSentinel || natEq nb.pmask noneMaskSentinel) = false := by
        rw [natEqFalseOfNe (Nat.ne_of_lt hMaSpec.2), natEqFalseOfNe (Nat.ne_of_lt hMbSpec.2)]; rfl
      have hGet0_5 : listGetOpt ls5 0 = some (.i32 ptrA) :=
        (listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans rfl)
      have hGet1_5 : listGetOpt ls5 1 = some (.i32 ptrB) :=
        (listGetOptSetNe _ _ 5 1 _ hSet5 (by decide)).trans hGet1_4
      have hGet4_5 : listGetOpt ls5 4 = some (.i64 na.pmask) :=
        (listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)
      have hGet5_5 : listGetOpt ls5 5 = some (.i64 nb.pmask) := listGetOptSetSelf _ _ _ _ hSet5
      have hCheckC : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
             .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
           [ .ifElse .empty [.i64Const 0, .ret] [],
             .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU ]) =
          .normal { stack := [.i32 (cond (Nat.blt nb.c na.c) 1 0)], locals := ls5, mem := mem } := by
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hOrCheck) ?_; dsimp only
        rw [hOrF]
        refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls5 mem)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ hGet0_5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 ptrA na.c [] ls5 mem hPtrA32 hMemA.2.2.1)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ hGet1_5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i64Load 0] _ _ (execI64Load mod fuel 0 ptrB nb.c _ ls5 mem hPtrB32 hMemB.2.2.1)) ?_; dsimp only
        exact execI64GtU mod fuel na.c nb.c [] ls5 mem hMemA.1 hMemB.1
      cases hC : Nat.ble na.c nb.c with
      | false =>
        have hGt : nb.c < na.c := by
          cases Nat.lt_or_ge nb.c na.c with
          | inl h => exact h
          | inr h => exact absurd (natBleTrueOfLe h) (by rw [hC]; exact Bool.noConfusion)
        have hF : flatNormLeq na nb = false := by unfold flatNormLeq; rw [hC]; rfl
        refine ⟨ls5, Or.inr ?_⟩
        dsimp only; rw [hF]; dsimp only [cond]
        unfold wasmNormLeqBody
        rw [listAppendAssoc]
        apply execInstrsAppendRet
        unfold wasmNormLeqHead
        change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ((([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
               .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
             [ .ifElse .empty [.i64Const 0, .ret] [],
               .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU ]) ++
            [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hCheckC) ?_; dsimp only
        rw [natBltTrueOfLt hGt]
        exact execGuardRetZero mod fuel true [] ls5 mem
      | true =>
        have hCLe : na.c ≤ nb.c := (natBleTrueIff na.c nb.c).mp hC
        have hCheckM : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
            (([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
                .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
              [ .ifElse .empty [.i64Const 0, .ret] [],
                .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU ]) ++
             [ .ifElse .empty [.i64Const 0, .ret] [],
               .localGet 4, .localGet 5, .i64And, .localGet 4, .i64Ne ]) =
            .normal { stack := [.i32 (cond (!(natEq (bitAnd64 na.pmask nb.pmask) na.pmask)) 1 0)], locals := ls5, mem := mem } := by
          refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hCheckC) ?_; dsimp only
          rw [natBltFalseOfLe hCLe]
          refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls5 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_5)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.localGet 5] _ _ (execLocalGet mod fuel 5 _ hGet5_5)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.i64And] _ _ (execI64And mod fuel na.pmask nb.pmask [] ls5 mem hMa64 hMb64)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.localGet 4] _ _ (execLocalGet mod fuel 4 _ hGet4_5)) ?_; dsimp only
          exact execI64Ne mod fuel (bitAnd64 na.pmask nb.pmask) na.pmask [] ls5 mem (bitAnd64Lt na.pmask nb.pmask) hMa64
        cases hM : natEq (bitAnd64 na.pmask nb.pmask) na.pmask with
        | false =>
          have hF : flatNormLeq na nb = false := by unfold flatNormLeq; rw [hC, hM]; rfl
          refine ⟨ls5, Or.inr ?_⟩
          dsimp only; rw [hF]; dsimp only [cond]
          unfold wasmNormLeqBody
          rw [listAppendAssoc]
          apply execInstrsAppendRet
          unfold wasmNormLeqHead
          change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
            (((([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
                  .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
                [ .ifElse .empty [.i64Const 0, .ret] [],
                  .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU ]) ++
               [ .ifElse .empty [.i64Const 0, .ret] [],
                 .localGet 4, .localGet 5, .i64And, .localGet 4, .i64Ne ]) ++
              [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hCheckM) ?_; dsimp only
          rw [hM, Bool.not_false]
          exact execGuardRetZero mod fuel true [] ls5 mem
        | true =>
          have hAndEq : bitAnd64 na.pmask nb.pmask = na.pmask := natEqSound hM
          have hSubBit : ∀ p, p < maxLevelParams → bitAt na.pmask p = true → bitAt nb.pmask p = true := by
            intro p hp hBa
            have h1 : bitAt (bitAnd64 na.pmask nb.pmask) p = bitAt na.pmask p := congrArg (fun x => bitAt x p) hAndEq
            unfold bitAnd64 at h1
            rw [bitAtBitAndN 64 na.pmask nb.pmask p (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 64)), hBa] at h1
            exact h1
          obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls5 3 (.i32 16) (hLen5 ▸ (natBltTrueIff.mp rfl : 3 < 7))
          have hLen3 := (listSetLength _ _ _ _ hSet3).trans hLen5
          obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls3 6 (.i64 0) (hLen3 ▸ (natBltTrueIff.mp rfl : 6 < 7))
          have hLen6 := (listSetLength _ _ _ _ hSet6).trans hLen3
          obtain ⟨lsInit, hSet2, _⟩ := listSetSomeOfLt ls6 2 (.i32 0) (hLen6 ▸ (natBltTrueIff.mp rfl : 2 < 7))
          have hLenInit := (listSetLength _ _ _ _ hSet2).trans hLen6
          have hHeadOk : execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmNormLeqHead =
              .normal { stack := [], locals := ls6, mem := mem } := by
            unfold wasmNormLeqHead
            change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
              ((([ .localGet 0, .i64Load 8, .localTee 4, .i64Const noneMaskSentinel, .i64Eq,
                   .localGet 1, .i64Load 8, .localTee 5, .i64Const noneMaskSentinel, .i64Eq, .i32Or ] ++
                 [ .ifElse .empty [.i64Const 0, .ret] [],
                   .localGet 0, .i64Load 0, .localGet 1, .i64Load 0, .i64GtU ]) ++
                [ .ifElse .empty [.i64Const 0, .ret] [],
                  .localGet 4, .localGet 5, .i64And, .localGet 4, .i64Ne ]) ++
               [ .ifElse .empty [.i64Const 0, .ret] [],
                 .i32Const 16, .localSet 3,
                 .i64Const 0, .localSet 6 ]) = _
            refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hCheckM) ?_; dsimp only
            rw [hM, Bool.not_true]
            refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls5 mem)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod fuel _ [.localSet 3] _ _ (execLocalSet mod fuel 3 (.i32 16) [] ls5 ls3 mem hSet3)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
            exact execLocalSet mod fuel 6 (.i64 0) [] ls3 ls6 mem hSet6
          let Inv : Nat → List WVal → WMem → Prop := fun p ls m =>
            m = mem ∧ ls.length = 7 ∧
            listGetOpt ls 0 = some (.i32 ptrA) ∧
            listGetOpt ls 1 = some (.i32 ptrB) ∧
            listGetOpt ls 3 = some (.i32 16) ∧
            listGetOpt ls 4 = some (.i64 na.pmask) ∧
            listGetOpt ls 6 = some (.i64 p) ∧
            flatNormLeqPs na nb p = true
          let Done : WStepResult → Prop := fun r =>
            (flatNormLeqPs na nb maxLevelParams = true → ∃ lsN, r = .normal { stack := [], locals := lsN, mem := mem }) ∧
            (flatNormLeqPs na nb maxLevelParams = false → ∃ lsR, r = .ret { stack := [.i64 0], locals := lsR, mem := mem })
          have hInv0 : Inv 0 lsInit mem := by
            refine ⟨rfl, hLenInit, ?_, ?_, ?_, ?_, ?_, rfl⟩
            · exact (listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans hGet0_5))
            · exact (listGetOptSetNe _ _ 2 1 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans hGet1_5))
            · exact (listGetOptSetNe _ _ 2 3 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3))
            · exact (listGetOptSetNe _ _ 2 4 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 3 4 _ hSet3 (by decide)).trans hGet4_5))
            · exact (listGetOptSetNe _ _ 2 6 _ hSet2 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)
          have hLoop : Done (execInstrs mod fuel { stack := [], locals := ls6, mem := mem } (wasmForLoop 2 3 wasmNormLeqStep)) := by
            apply execWasmForLoopDone mod 2 3 16 fuel wasmNormLeqStep Inv Done 0
              (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)) (by rw [Nat.add_zero]; exact hFuel)
              ls6 lsInit mem hSet2 hInv0.2.2.2.2.1 hInv0
            · intro ls m hI
              rw [hI.1]
              exact ⟨fun _ => ⟨ls, rfl⟩, fun hF => by change flatNormLeqPs na nb 16 = false at hF; rw [hI.2.2.2.2.2.2.2] at hF; exact Bool.noConfusion hF⟩
            · intro f p ls m hp _ hI hGetP hGetLim
              rw [hI.1]
              have hP32 : p < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hp) (natBleTrueIff 16 65536 |>.mp rfl))
              have hP64 : p < u64Mod := ltU64 p (natBltTrueOfLt (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 1024)))
              have hP1_64 : p + 1 < u64Mod := ltU64 (p + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hp (natBltTrueIff.mp rfl : 16 < 1024)))
              have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
              have hP8Le : p * 8 + 8 ≤ 128 := by
                have h1 : (p + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hp
                rw [Nat.succ_mul] at h1; exact h1
              have hP8_32 : p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hP8Le) (natBleTrueIff 128 65536 |>.mp rfl))
              have hPtrAP_32 : ptrA + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) ptrA) hPtrA)
              have hPtrBP_32 : ptrB + p * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hP8Le (natBleTrueIff 128 144 |>.mp rfl))) ptrB) hPtrB)
              have hL := hI.2.1
              have hGet0 := hI.2.2.1
              have hGet1 := hI.2.2.2.1
              have hGet4 := hI.2.2.2.2.2.1
              have hGet6 := hI.2.2.2.2.2.2.1
              have hTest := execTestDynBit64 mod f 4 6 { stack := [], locals := ls, mem := mem } na.pmask p hGet4 hGet6 hMa64 (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 64))
              cases hBa : bitAt na.pmask p with
              | false =>
                obtain ⟨ls6', hSet6', _⟩ := listSetSomeOfLt ls 6 (.i64 (p + 1)) (hL ▸ (natBltTrueIff.mp rfl : 6 < 7))
                have hL' := (listSetLength _ _ _ _ hSet6').trans hL
                obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls6' 2 (.i32 (p + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 2 < 7))
                refine Or.inl ⟨ls6', mem, ?_, (listGetOptSetNe _ _ 6 2 _ hSet6' (by decide)).trans hGetP,
                  (listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim, lsNext, hSetNext,
                  ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL',
                   (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6' (by decide)).trans hGet0),
                   (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6' (by decide)).trans hGet1),
                   (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim),
                   (listGetOptSetNe _ _ 2 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 4 _ hSet6' (by decide)).trans hGet4),
                   (listGetOptSetNe _ _ 2 6 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6'),
                   by unfold flatNormLeqPs; rw [hI.2.2.2.2.2.2.2, hBa]; rfl⟩⟩
                unfold wasmNormLeqStep
                refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 4 6) _ _ hTest) ?_; dsimp only
                rw [hBa]; dsimp only [cond]
                refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty wasmNormLeqArm []] _ _
                  (by rw [execIfElseFalse mod f 0 [] ls mem .empty wasmNormLeqArm [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hGet6)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls mem hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
                exact execLocalSet mod f 6 (.i64 (p + 1)) [] ls ls6' mem hSet6'
              | true =>
                have hBb := hSubBit p hp hBa
                have hLA : loadU64LE mem (ptrA + p * 8 + 16) = some (na.ks p) := by
                  rw [← add16Comm ptrA (p * 8)]; exact hMemA.2.2.2.2 p hp hBa
                have hLB : loadU64LE mem (ptrB + p * 8 + 16) = some (nb.ks p) := by
                  rw [← add16Comm ptrB (p * 8)]; exact hMemB.2.2.2.2 p hp hBb
                have hKaLt : na.ks p < u64Mod := loadU64LELt hLA
                have hKbLt : nb.ks p < u64Mod := loadU64LELt hLB
                have hArmPre : execInstrs mod f { stack := [], locals := ls, mem := mem }
                    (wasmIdxAddr 0 2 8 ++ [.i64Load 16] ++ wasmIdxAddr 1 2 8 ++ [.i64Load 16, .i64GtU]) =
                    .normal { stack := [.i32 (cond (Nat.blt (nb.ks p) (na.ks p)) 1 0)], locals := ls, mem := mem } := by
                  rw [listAppendAssoc, listAppendAssoc]
                  refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 2 8) _ _
                    (execIdxAddr mod f 0 2 8 ptrA p [] ls mem hGet0 hGetP hPtrA32 hP32 h8_32 hP8_32 hPtrAP_32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (ptrA + p * 8) (na.ks p) [] ls mem hPtrAP_32 hLA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 1 2 8) _ _
                    (execIdxAddr mod f 1 2 8 ptrB p [.i64 (na.ks p)] ls mem hGet1 hGetP hPtrB32 hP32 h8_32 hP8_32 hPtrBP_32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (ptrB + p * 8) (nb.ks p) [.i64 (na.ks p)] ls mem hPtrBP_32 hLB)) ?_; dsimp only
                  exact execI64GtU mod f (na.ks p) (nb.ks p) [] ls mem hKaLt hKbLt
                cases hKLe : Nat.ble (na.ks p) (nb.ks p) with
                | false =>
                  have hKGt : nb.ks p < na.ks p := by
                    cases Nat.lt_or_ge (nb.ks p) (na.ks p) with
                    | inl h => exact h
                    | inr h => exact absurd (natBleTrueOfLe h) (by rw [hKLe]; exact Bool.noConfusion)
                  have hPsFalse : flatNormLeqPs na nb maxLevelParams = false := by
                    have aux : ∀ n, p < n → flatNormLeqPs na nb n = false := by
                      intro n
                      induction n with
                      | zero => intro h; exact absurd h (Nat.not_lt_zero _)
                      | succ n' ihn =>
                        intro hpn
                        unfold flatNormLeqPs
                        cases Nat.lt_or_ge p n' with
                        | inl hLt => rw [ihn hLt]; rfl
                        | inr hGe =>
                          have hEq : p = n' := Nat.le_antisymm (Nat.le_of_lt_succ hpn) hGe
                          subst hEq; rw [hBa, hBb, hKLe]; rw [Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_false]
                    exact aux maxLevelParams hp
                  refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls, mem := mem }, ?_,
                    ⟨fun hT => by rw [hPsFalse] at hT; exact Bool.noConfusion hT, fun _ => ⟨ls, rfl⟩⟩⟩)
                  unfold wasmNormLeqStep
                  refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 4 6) _ _ hTest) ?_; dsimp only
                  rw [hBa]; dsimp only [cond]
                  apply execInstrsAppendRet mod f [.ifElse .empty wasmNormLeqArm []]
                  rw [execIfElseTrue mod f 1 [] ls mem .empty wasmNormLeqArm [] (by decide)]
                  have hArmRet : execInstrs mod f { stack := [], locals := ls, mem := mem } wasmNormLeqArm =
                      .ret { stack := [.i64 0], locals := ls, mem := mem } := by
                    unfold wasmNormLeqArm
                    change execInstrs mod f { stack := [], locals := ls, mem := mem }
                      ((wasmIdxAddr 0 2 8 ++ [.i64Load 16] ++ wasmIdxAddr 1 2 8 ++ [.i64Load 16, .i64GtU]) ++
                       [.ifElse .empty [.i64Const 0, .ret] []]) = _
                    refine Eq.trans (execInstrSeq mod f _ _ _ _ hArmPre) ?_; dsimp only
                    rw [natBltTrueOfLt hKGt]
                    exact execGuardRetZero mod f true [] ls mem
                  rw [hArmRet]; rfl
                | true =>
                  have hKLeN : na.ks p ≤ nb.ks p := (natBleTrueIff _ _).mp hKLe
                  obtain ⟨ls6', hSet6', _⟩ := listSetSomeOfLt ls 6 (.i64 (p + 1)) (hL ▸ (natBltTrueIff.mp rfl : 6 < 7))
                  have hL' := (listSetLength _ _ _ _ hSet6').trans hL
                  obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls6' 2 (.i32 (p + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 2 < 7))
                  have hArmOk : execInstrs mod f { stack := [], locals := ls, mem := mem } wasmNormLeqArm =
                      .normal { stack := [], locals := ls, mem := mem } := by
                    unfold wasmNormLeqArm
                    change execInstrs mod f { stack := [], locals := ls, mem := mem }
                      ((wasmIdxAddr 0 2 8 ++ [.i64Load 16] ++ wasmIdxAddr 1 2 8 ++ [.i64Load 16, .i64GtU]) ++
                       [.ifElse .empty [.i64Const 0, .ret] []]) = _
                    refine Eq.trans (execInstrSeq mod f _ _ _ _ hArmPre) ?_; dsimp only
                    rw [natBltFalseOfLe hKLeN]
                    exact execGuardRetZero mod f false [] ls mem
                  refine Or.inl ⟨ls6', mem, ?_, (listGetOptSetNe _ _ 6 2 _ hSet6' (by decide)).trans hGetP,
                    (listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim, lsNext, hSetNext,
                    ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL',
                     (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 0 _ hSet6' (by decide)).trans hGet0),
                     (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 1 _ hSet6' (by decide)).trans hGet1),
                     (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 3 _ hSet6' (by decide)).trans hGetLim),
                     (listGetOptSetNe _ _ 2 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 6 4 _ hSet6' (by decide)).trans hGet4),
                     (listGetOptSetNe _ _ 2 6 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6'),
                     by unfold flatNormLeqPs; rw [hI.2.2.2.2.2.2.2, hBa, hBb, hKLe]; rfl⟩⟩
                  unfold wasmNormLeqStep
                  refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 4 6) _ _ hTest) ?_; dsimp only
                  rw [hBa]; dsimp only [cond]
                  refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty wasmNormLeqArm []] _ _
                    (by rw [execIfElseTrue mod f 1 [] ls mem .empty wasmNormLeqArm [] (by decide), hArmOk]; rfl)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hGet6)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls mem hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
                  exact execLocalSet mod f 6 (.i64 (p + 1)) [] ls ls6' mem hSet6'
          have hLeqEq : flatNormLeq na nb = flatNormLeqPs na nb maxLevelParams := by
            unfold flatNormLeq; rw [hC, hM]; rfl
          cases hPs : flatNormLeqPs na nb maxLevelParams with
          | true =>
            obtain ⟨lsN, hLN⟩ := hLoop.1 hPs
            refine ⟨lsN, Or.inl ?_⟩
            dsimp only; rw [hLeqEq, hPs]; dsimp only [cond]
            unfold wasmNormLeqBody
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod fuel _ wasmNormLeqHead _ _ hHeadOk) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 2 3 wasmNormLeqStep) [.i64Const 1] _ hLN) ?_; dsimp only
            exact execI64Const mod fuel 1 _ (ltU64 1 rfl)
          | false =>
            obtain ⟨lsR, hLR⟩ := hLoop.2 hPs
            refine ⟨lsR, Or.inr ?_⟩
            dsimp only; rw [hLeqEq, hPs]; dsimp only [cond]
            unfold wasmNormLeqBody
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod fuel _ wasmNormLeqHead _ _ hHeadOk) ?_; dsimp only
            exact execInstrsAppendRet mod fuel _ _ _ _ hLR

/-! ## 4. `extract_split_bits` (fnIdx 17), `build_pos_mask` (fnIdx 18), `compute_imax_rhs` (fnIdx 16) -/

-- `extract_split_bits(splitMask : i64) -> i64` (writes `extractSplitList splitMask` to `scratchSplit`, returns length)
-- Params: 0=splitMask(i64). Locals: 1=p(i32), 2=lim(i32), 3=cnt(i32), 4=p64(i64), 5=cnt64(i64)
def wasmExtractSplitStep : List WInstr :=
  wasmTestBitDyn 0 4 ++
  [ .ifElse .empty
      (wasmConstIdxAddr scratchSplit 3 8 ++
       [ .localGet 4, .i64Store 0,
         .localGet 3, .i32Const 1, .i32Add, .localSet 3,
         .localGet 5, .i64Const 1, .i64Add, .localSet 5 ])
      [],
    .localGet 4, .i64Const 1, .i64Add, .localSet 4 ]

def wasmExtractSplitBody : List WInstr :=
  [ .i32Const 16, .localSet 2,
    .i32Const 0, .localSet 3,
    .i64Const 0, .localSet 4,
    .i64Const 0, .localSet 5 ] ++
  wasmForLoop 1 2 wasmExtractSplitStep ++
  [ .localGet 5 ]

def fnExtractSplitBits : WFunc :=
  { typeIdx := 0, locals := [.i32, .i32, .i32, .i64, .i64], body := wasmExtractSplitBody }

theorem execExtractSplitBitsBody (mod : WModule) (fuel splitMask : Nat) (mem : WMem)
    (hMask : splitMask < u64Mod) (hPages : 1 ≤ mem.pages) (hFuel : 17 ≤ fuel) :
    ∃ lsOut memOut,
      execInstrs mod fuel { stack := [], locals := [.i64 splitMask] ++ fnExtractSplitBits.locals.map wValDefault, mem := mem }
          wasmExtractSplitBody =
        .normal { stack := [.i64 (extractSplitList splitMask).length], locals := lsOut, mem := memOut } ∧
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchSplit ∧
      memPreservesRange mem memOut (scratchSplit + 128) xingPageBytes ∧
      memHasU64List memOut scratchSplit (extractSplitList splitMask) := by
  let ls0 : List WVal := [.i64 splitMask] ++ fnExtractSplitBits.locals.map wValDefault
  obtain ⟨ls2, hSet2, _⟩ := listSetSomeOfLt ls0 2 (.i32 16) (natBltTrueIff.mp rfl : 2 < 6)
  have hLen2 : ls2.length = 6 := (listSetLength _ _ _ _ hSet2).trans rfl
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls2 3 (.i32 0) (hLen2 ▸ (natBltTrueIff.mp rfl : 3 < 6))
  have hLen3 := (listSetLength _ _ _ _ hSet3).trans hLen2
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i64 0) (hLen3 ▸ (natBltTrueIff.mp rfl : 4 < 6))
  have hLen4 := (listSetLength _ _ _ _ hSet4).trans hLen3
  obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 0) (hLen4 ▸ (natBltTrueIff.mp rfl : 5 < 6))
  have hLen5 := (listSetLength _ _ _ _ hSet5).trans hLen4
  obtain ⟨lsInit, hSet1, _⟩ := listSetSomeOfLt ls5 1 (.i32 0) (hLen5 ▸ (natBltTrueIff.mp rfl : 1 < 6))
  have hLenInit := (listSetLength _ _ _ _ hSet1).trans hLen5
  have hInitEx : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .i32Const 16, .localSet 2, .i32Const 0, .localSet 3, .i64Const 0, .localSet 4, .i64Const 0, .localSet 5 ] =
      .normal { stack := [], locals := ls5, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 16] _ _ (execI32Const mod fuel 16 _ (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 2] _ _ (execLocalSet mod fuel 2 (.i32 16) [] ls0 ls2 mem hSet2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 0] _ _ (execI32Const mod fuel 0 _ u32ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 3] _ _ (execLocalSet mod fuel 3 (.i32 0) [] ls2 ls3 mem hSet3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 4] _ _ (execLocalSet mod fuel 4 (.i64 0) [] ls3 ls4 mem hSet4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod fuel 5 (.i64 0) [] ls4 ls5 mem hSet5
  let Inv : Nat → List WVal → WMem → Prop := fun p ls m =>
    let cur := extractSplitListFrom splitMask p
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchSplit ∧
    memPreservesRange mem m (scratchSplit + 128) xingPageBytes ∧
    memHasU64List m scratchSplit cur ∧
    ls.length = 6 ∧
    listGetOpt ls 0 = some (.i64 splitMask) ∧
    listGetOpt ls 2 = some (.i32 16) ∧
    listGetOpt ls 3 = some (.i32 cur.length) ∧
    listGetOpt ls 4 = some (.i64 p) ∧
    listGetOpt ls 5 = some (.i64 cur.length)
  have hInv0 : Inv 0 lsInit mem := by
    refine ⟨rfl, memPreservesRangeRefl mem 0 scratchSplit, memPreservesRangeRefl mem (scratchSplit + 128) xingPageBytes,
      (fun _ _ h => by cases h), hLenInit, ?_, ?_, ?_, ?_, ?_⟩
    · exact (listGetOptSetNe _ _ 1 0 _ hSet1 (by decide)).trans ((listGetOptSetNe _ _ 5 0 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans rfl))))
    · exact (listGetOptSetNe _ _ 1 2 _ hSet1 (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet2))))
    · exact (listGetOptSetNe _ _ 1 3 _ hSet1 (by decide)).trans ((listGetOptSetNe _ _ 5 3 _ hSet5 (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3)))
    · exact (listGetOptSetNe _ _ 1 4 _ hSet1 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4))
    · exact (listGetOptSetNe _ _ 1 5 _ hSet1 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)
  obtain ⟨lsOut, memOut, hLoop, hInvEnd⟩ :=
    execWasmForLoop mod 1 2 16 fuel wasmExtractSplitStep Inv 0
      (ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)) (by rw [Nat.add_zero]; exact hFuel)
      ls5 lsInit mem hSet1 hInv0.2.2.2.2.2.2.1 hInv0 (fun f p ls m hp _ hI hGetP hGetLim => by
        let cur := extractSplitListFrom splitMask p
        have hCurLe : cur.length ≤ p := extractSplitListLenLe splitMask p
        have hCurLt16 : cur.length < 16 := Nat.lt_of_le_of_lt hCurLe hp
        have hP64 : p < u64Mod := ltU64 p (natBltTrueOfLt (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 1024)))
        have hP1_64 : p + 1 < u64Mod := ltU64 (p + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hp (natBltTrueIff.mp rfl : 16 < 1024)))
        have hL := hI.2.2.2.2.1
        have hGet0 := hI.2.2.2.2.2.1
        have hGet3 := hI.2.2.2.2.2.2.2.1
        have hGet4 := hI.2.2.2.2.2.2.2.2.1
        have hGet5 := hI.2.2.2.2.2.2.2.2.2
        have hTest := execTestDynBit64 mod f 0 4 { stack := [], locals := ls, mem := m } splitMask p hGet0 hGet4 hMask (Nat.lt_trans hp (natBltTrueIff.mp rfl : 16 < 64))
        cases hBit : bitAt splitMask p with
        | false =>
          obtain ⟨ls4', hSet4', _⟩ := listSetSomeOfLt ls 4 (.i64 (p + 1)) (hL ▸ (natBltTrueIff.mp rfl : 4 < 6))
          have hL' := (listSetLength _ _ _ _ hSet4').trans hL
          obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls4' 1 (.i32 (p + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 1 < 6))
          refine ⟨ls4', m, ?_, (listGetOptSetNe _ _ 4 1 _ hSet4' (by decide)).trans hGetP,
            (listGetOptSetNe _ _ 4 2 _ hSet4' (by decide)).trans hGetLim, lsNext, hSetNext, ?_⟩
          · unfold wasmExtractSplitStep
            refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 0 4) _ _ hTest) ?_; dsimp only
            rw [hBit]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _
              (by rw [execIfElseFalse mod f 0 [] ls m .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ hGet4)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls m hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
            exact execLocalSet mod f 4 (.i64 (p + 1)) [] ls ls4' m hSet4'
          · have hCurEq : extractSplitListFrom splitMask (p + 1) = cur := by unfold extractSplitListFrom; rw [hBit]; rfl
            dsimp only [Inv]; rw [hCurEq]
            exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, (listSetLength _ _ _ _ hSetNext).trans hL',
              (listGetOptSetNe _ _ 1 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4' (by decide)).trans hGet0),
              (listGetOptSetNe _ _ 1 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4' (by decide)).trans hGetLim),
              (listGetOptSetNe _ _ 1 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4' (by decide)).trans hGet3),
              (listGetOptSetNe _ _ 1 4 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4'),
              (listGetOptSetNe _ _ 1 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 5 _ hSet4' (by decide)).trans hGet5)⟩
        | true =>
          have hC32 : cur.length < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hCurLt16) (natBleTrueIff 16 65536 |>.mp rfl))
          have hC1_32 : cur.length + 1 < u32Mod := ltU32OfLePage (Nat.le_trans hCurLt16 (natBleTrueIff 16 65536 |>.mp rfl))
          have hC64 : cur.length < u64Mod := ltU64 cur.length (natBltTrueOfLt (Nat.lt_trans hCurLt16 (natBltTrueIff.mp rfl : 16 < 1024)))
          have hC1_64 : cur.length + 1 < u64Mod := ltU64 (cur.length + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hCurLt16 (natBltTrueIff.mp rfl : 16 < 1024)))
          have hC8Le : cur.length * 8 + 8 ≤ 128 := by
            have h1 : (cur.length + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hCurLt16
            rw [Nat.succ_mul] at h1; exact h1
          have hC8_32 : cur.length * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hC8Le) (natBleTrueIff 128 65536 |>.mp rfl))
          have hAddr32 : scratchSplit + cur.length * 8 < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hC8Le) scratchSplit) (natBleTrueIff 54400 65536 |>.mp rfl))
          have hStoreBnd : (scratchSplit + cur.length * 8) + 8 ≤ xingPageBytes :=
            Nat.le_trans (Nat.add_assoc scratchSplit (cur.length * 8) 8 ▸ Nat.add_le_add_left hC8Le scratchSplit) (natBleTrueIff 54400 65536 |>.mp rfl)
          obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
          obtain ⟨ls3', hSet3', _⟩ := listSetSomeOfLt ls 3 (.i32 (cur.length + 1)) (hL ▸ (natBltTrueIff.mp rfl : 3 < 6))
          have hL3' := (listSetLength _ _ _ _ hSet3').trans hL
          obtain ⟨ls5', hSet5', _⟩ := listSetSomeOfLt ls3' 5 (.i64 (cur.length + 1)) (hL3' ▸ (natBltTrueIff.mp rfl : 5 < 6))
          have hL5' := (listSetLength _ _ _ _ hSet5').trans hL3'
          obtain ⟨ls4', hSet4', _⟩ := listSetSomeOfLt ls5' 4 (.i64 (p + 1)) (hL5' ▸ (natBltTrueIff.mp rfl : 4 < 6))
          have hL4' := (listSetLength _ _ _ _ hSet4').trans hL5'
          obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls4' 1 (.i32 (p + 1)) (hL4' ▸ (natBltTrueIff.mp rfl : 1 < 6))
          have hArmOk : execInstrs mod f { stack := [], locals := ls, mem := m }
              (wasmConstIdxAddr scratchSplit 3 8 ++
               [ .localGet 4, .i64Store 0,
                 .localGet 3, .i32Const 1, .i32Add, .localSet 3,
                 .localGet 5, .i64Const 1, .i64Add, .localSet 5 ]) =
              .normal { stack := [], locals := ls5', mem := m' } := by
            refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchSplit 3 8) _ _
              (execConstIdxAddr mod f scratchSplit 3 8 cur.length [] ls m hGet3
                (ltU32OfLePage (natBleTrueIff 54272 65536 |>.mp rfl)) hC32 (ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)) hC8_32 hAddr32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ hGet4)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Store 0] _ _ (execI64Store mod f 0 (scratchSplit + cur.length * 8) p [] ls m m' hAddr32 hP64 hS')) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ hGet3)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Const 1] _ _ (execI32Const mod f 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Add] _ _ (execI32Add mod f cur.length 1 [] ls m' hC32 (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)) hC1_32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localSet 3] _ _ (execLocalSet mod f 3 (.i32 (cur.length + 1)) [] ls ls3' m' hSet3')) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 3 5 _ hSet3' (by decide)).trans hGet5))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f cur.length 1 [] ls3' m' hC64 (ltU64 1 rfl) hC1_64)) ?_; dsimp only
            exact execLocalSet mod f 5 (.i64 (cur.length + 1)) [] ls3' ls5' m' hSet5'
          refine ⟨ls4', m', ?_,
            (listGetOptSetNe _ _ 4 1 _ hSet4' (by decide)).trans ((listGetOptSetNe _ _ 5 1 _ hSet5' (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3' (by decide)).trans hGetP)),
            (listGetOptSetNe _ _ 4 2 _ hSet4' (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5' (by decide)).trans ((listGetOptSetNe _ _ 3 2 _ hSet3' (by decide)).trans hGetLim)),
            lsNext, hSetNext, ?_⟩
          · unfold wasmExtractSplitStep
            refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 0 4) _ _ hTest) ?_; dsimp only
            rw [hBit]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _
              (by rw [execIfElseTrue mod f 1 [] ls m .empty _ [] (by decide), hArmOk]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _
              (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 5 4 _ hSet5' (by decide)).trans ((listGetOptSetNe _ _ 3 4 _ hSet3' (by decide)).trans hGet4)))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f p 1 [] ls5' m' hP64 (ltU64 1 rfl) hP1_64)) ?_; dsimp only
            exact execLocalSet mod f 4 (.i64 (p + 1)) [] ls5' ls4' m' hSet4'
          · have hCurEq : extractSplitListFrom splitMask (p + 1) = cur ++ [p] := by unfold extractSplitListFrom; rw [hBit]; rfl
            have hCurLen : (cur ++ [p]).length = cur.length + 1 := listLengthAppend cur [p]
            dsimp only [Inv]; rw [hCurEq, hCurLen]
            refine ⟨hPg'.trans hI.1,
              memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchSplit _))),
              memPreservesRangeTrans hI.2.2.1 (memPreservesRangeStoreDisj hS' (Or.inl (Nat.add_assoc scratchSplit (cur.length * 8) 8 ▸ Nat.add_le_add_left hC8Le scratchSplit))),
              ?_, (listSetLength _ _ _ _ hSetNext).trans hL4',
              (listGetOptSetNe _ _ 1 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4' (by decide)).trans ((listGetOptSetNe _ _ 5 0 _ hSet5' (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3' (by decide)).trans hGet0))),
              (listGetOptSetNe _ _ 1 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4' (by decide)).trans ((listGetOptSetNe _ _ 5 2 _ hSet5' (by decide)).trans ((listGetOptSetNe _ _ 3 2 _ hSet3' (by decide)).trans hGetLim))),
              (listGetOptSetNe _ _ 1 3 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4' (by decide)).trans ((listGetOptSetNe _ _ 5 3 _ hSet5' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3'))),
              (listGetOptSetNe _ _ 1 4 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4'),
              (listGetOptSetNe _ _ 1 5 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 4 5 _ hSet4' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5'))⟩
            intro j v hGj
            have hJLt := listGetOptLtLen (cur ++ [p]) j v hGj
            rw [hCurLen] at hJLt
            cases Nat.lt_or_ge j cur.length with
            | inl hLt =>
              rw [listGetOptAppendLeft cur [p] j hLt] at hGj
              have hDisjJ : scratchSplit + j * 8 + 8 ≤ scratchSplit + cur.length * 8 := by
                have h1 : (j + 1) * 8 ≤ cur.length * 8 := Nat.mul_le_mul_right 8 hLt
                rw [Nat.succ_mul] at h1
                rw [Nat.add_assoc scratchSplit (j * 8) 8]
                exact Nat.add_le_add_left h1 scratchSplit
              rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]
              exact hI.2.2.2.1 j v hGj
            | inr hGe =>
              have hEq : j = cur.length := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
              subst hEq
              rw [listGetOptAppendSelf cur p] at hGj
              have hV : p = v := Option.some.inj hGj
              rw [← hV, loadU64LEStoreU64LESelf hS', i64MaskId hP64])
  refine ⟨lsOut, memOut, ?_, hInvEnd.1, hInvEnd.2.1, hInvEnd.2.2.1, hInvEnd.2.2.2.1⟩
  unfold wasmExtractSplitBody
  rw [listAppendAssoc]
  refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hInitEx) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 1 2 wasmExtractSplitStep) [.localGet 5] _ hLoop) ?_; dsimp only
  exact execLocalGet mod fuel 5 _ hInvEnd.2.2.2.2.2.2.2.2.2

/-- Upward-iterating `buildPosMask` matching `wasmBuildPosMaskBody`. -/
def buildPosMaskUp (splitList : List Nat) (branch : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let prev := buildPosMaskUp splitList branch j
    match listGetOpt splitList j with
    | some p => cond (bitAt branch j) (bitOr64 prev (pow2 p)) prev
    | none => prev

theorem buildPosMaskUpLt (splitList : List Nat) (branch : Nat)
    (hBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams) :
    ∀ k, buildPosMaskUp splitList branch k < pow2 maxLevelParams
  | 0 => pow2Pos maxLevelParams
  | j + 1 => by
    unfold buildPosMaskUp
    have ih := buildPosMaskUpLt splitList branch hBnd j
    cases hG : listGetOpt splitList j with
    | none => exact ih
    | some p =>
      cases bitAt branch j with
      | false => exact ih
      | true =>
        dsimp only [cond]
        exact bitOr64LtPow2 (natBleTrueIff 16 64 |>.mp rfl) ih (pow2LtOfLt (hBnd j p hG))

theorem bitAtBuildPosMaskUp (splitList : List Nat) (branch : Nat) :
    ∀ (k p : Nat), p < maxLevelParams →
      bitAt (buildPosMaskUp splitList branch k) p = anyRangeMatch splitList branch p k
  | 0, p, _ => bitAtZeroFalse p
  | j + 1, p, hp => by
    unfold buildPosMaskUp anyRangeMatch
    have ih := bitAtBuildPosMaskUp splitList branch j p hp
    have hp64 : p < 64 := Nat.lt_trans hp (natBltTrueIff.mp rfl)
    cases hG : listGetOpt splitList j with
    | none => dsimp only; rw [Bool.and_false, Bool.or_false]; exact ih
    | some q =>
      dsimp only
      cases hBj : bitAt branch j with
      | false => dsimp only [cond]; rw [Bool.false_and, Bool.or_false]; exact ih
      | true =>
        dsimp only [cond]; rw [Bool.true_and]
        unfold bitOr64
        rw [bitAtBitOrN 64 _ (pow2 q) p hp64, ih]
        cases hEq : natEq q p with
        | true => rw [natEqSound hEq, bitAtPow2Self p]
        | false => rw [bitAtPow2Ne q p (fun h => (natEqFalseIff.mp hEq) h.symm)]

theorem buildPosMaskAuxLt (splitList : List Nat) (branch : Nat)
    (hBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams) :
    ∀ k acc, acc < pow2 maxLevelParams → buildPosMaskAux splitList branch k acc < pow2 maxLevelParams
  | 0, _, hAcc => hAcc
  | j + 1, acc, hAcc => by
    unfold buildPosMaskAux
    apply buildPosMaskAuxLt splitList branch hBnd j
    cases hG : listGetOpt splitList j with
    | none => exact hAcc
    | some p =>
      cases bitAt branch j with
      | false => exact hAcc
      | true =>
        dsimp only [cond]
        exact bitOr64LtPow2 (natBleTrueIff 16 64 |>.mp rfl) hAcc (pow2LtOfLt (hBnd j p hG))

theorem buildPosMaskUpEq (splitList : List Nat) (branch : Nat)
    (hBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams) :
    buildPosMaskUp splitList branch splitList.length = buildPosMask splitList branch := by
  apply bitAtExtensionality maxLevelParams _ _
    (buildPosMaskUpLt splitList branch hBnd splitList.length)
    (buildPosMaskAuxLt splitList branch hBnd splitList.length 0 (pow2Pos maxLevelParams))
  intro p hp
  rw [bitAtBuildPosMaskUp splitList branch splitList.length p hp,
      bitAtBuildPosMaskAux splitList branch splitList.length 0 p hp,
      bitAtZeroFalse p, Bool.false_or]

-- `build_pos_mask(branch : i64, k : i32) -> i64`
-- Params: 0=branch(i64), 1=k(i32). Locals: 2=j(i32), 3=j64(i64), 4=acc(i64)
def wasmBuildPosMaskStep : List WInstr :=
  wasmTestBitDyn 0 3 ++
  [ .ifElse .empty
      ([ .localGet 4, .i64Const 1 ] ++ wasmConstIdxAddr scratchSplit 2 8 ++
       [ .i64Load 0, .i64Shl, .i64Or, .localSet 4 ])
      [],
    .localGet 3, .i64Const 1, .i64Add, .localSet 3 ]

def wasmBuildPosMaskBody : List WInstr :=
  [ .i64Const 0, .localSet 3,
    .i64Const 0, .localSet 4 ] ++
  wasmForLoop 2 1 wasmBuildPosMaskStep ++
  [ .localGet 4 ]

def fnBuildPosMask : WFunc :=
  { typeIdx := 10, locals := [.i32, .i64, .i64], body := wasmBuildPosMaskBody }

theorem execBuildPosMaskBody (mod : WModule) (fuel branch : Nat) (splitList : List Nat) (mem : WMem)
    (hBranch : branch < u64Mod) (hLen : splitList.length ≤ maxLevelParams)
    (hBnd : ∀ j p, listGetOpt splitList j = some p → p < maxLevelParams)
    (hFuel : splitList.length + 1 ≤ fuel)
    (hMem : memHasU64List mem scratchSplit splitList) :
    ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i64 branch, .i32 splitList.length] ++ fnBuildPosMask.locals.map wValDefault, mem := mem }
          wasmBuildPosMaskBody =
        .normal { stack := [.i64 (buildPosMask splitList branch)], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i64 branch, .i32 splitList.length] ++ fnBuildPosMask.locals.map wValDefault
  have hK32 : splitList.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 16 65536 |>.mp rfl))
  obtain ⟨ls3, hSet3, _⟩ := listSetSomeOfLt ls0 3 (.i64 0) (natBltTrueIff.mp rfl : 3 < 5)
  have hLen3 : ls3.length = 5 := (listSetLength _ _ _ _ hSet3).trans rfl
  obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls3 4 (.i64 0) (hLen3 ▸ (natBltTrueIff.mp rfl : 4 < 5))
  have hLen4 := (listSetLength _ _ _ _ hSet4).trans hLen3
  obtain ⟨lsInit, hSet2, _⟩ := listSetSomeOfLt ls4 2 (.i32 0) (hLen4 ▸ (natBltTrueIff.mp rfl : 2 < 5))
  have hLenInit := (listSetLength _ _ _ _ hSet2).trans hLen4
  have hInitEx : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [.i64Const 0, .localSet 3, .i64Const 0, .localSet 4] =
      .normal { stack := [], locals := ls4, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localSet 3] _ _ (execLocalSet mod fuel 3 (.i64 0) [] ls0 ls3 mem hSet3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod fuel 4 (.i64 0) [] ls3 ls4 mem hSet4
  let Inv : Nat → List WVal → WMem → Prop := fun j ls m =>
    m = mem ∧ ls.length = 5 ∧
    listGetOpt ls 0 = some (.i64 branch) ∧
    listGetOpt ls 1 = some (.i32 splitList.length) ∧
    listGetOpt ls 3 = some (.i64 j) ∧
    listGetOpt ls 4 = some (.i64 (buildPosMaskUp splitList branch j))
  have hInv0 : Inv 0 lsInit mem := by
    refine ⟨rfl, hLenInit, ?_, ?_, ?_, ?_⟩
    · exact (listGetOptSetNe _ _ 2 0 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans rfl))
    · exact (listGetOptSetNe _ _ 2 1 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans rfl))
    · exact (listGetOptSetNe _ _ 2 3 _ hSet2 (by decide)).trans ((listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3))
    · exact (listGetOptSetNe _ _ 2 4 _ hSet2 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)
  obtain ⟨lsOut, mOut, hLoop, hInvEnd⟩ :=
    execWasmForLoop mod 2 1 splitList.length fuel wasmBuildPosMaskStep Inv 0 hK32
      (by rw [Nat.add_zero]; exact hFuel) ls4 lsInit mem hSet2 hInv0.2.2.2.1 hInv0 (fun f j ls m hj _ hI hGetJ hGetLim => by
        rw [hI.1]
        have hJ16 : j < 16 := Nat.lt_of_lt_of_le hj hLen
        have hJ32 : j < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hJ16) (natBleTrueIff 16 65536 |>.mp rfl))
        have hJ64 : j < u64Mod := ltU64 j (natBltTrueOfLt (Nat.lt_trans hJ16 (natBltTrueIff.mp rfl : 16 < 1024)))
        have hJ1_64 : j + 1 < u64Mod := ltU64 (j + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hJ16 (natBltTrueIff.mp rfl : 16 < 1024)))
        have hL := hI.2.1
        have hGet0 := hI.2.2.1
        have hGet3 := hI.2.2.2.2.1
        have hGet4 := hI.2.2.2.2.2
        have hTest := execTestDynBit64 mod f 0 3 { stack := [], locals := ls, mem := mem } branch j hGet0 hGet3 hBranch (Nat.lt_trans hJ16 (natBltTrueIff.mp rfl : 16 < 64))
        obtain ⟨p, hGetP⟩ := listGetOptSomeOfLt splitList j hj
        have hP16 : p < 16 := hBnd j p hGetP
        have hP64 : p < 64 := Nat.lt_trans hP16 (natBltTrueIff.mp rfl)
        have hPU64 : p < u64Mod := ltU64 p (natBltTrueOfLt (Nat.lt_trans hP16 (natBltTrueIff.mp rfl : 16 < 1024)))
        have hPrevLt : buildPosMaskUp splitList branch j < u64Mod :=
          Nat.lt_trans (buildPosMaskUpLt splitList branch hBnd j) (ltU64OfLtPage (Nat.le_refl 65536))
        cases hBit : bitAt branch j with
        | false =>
          obtain ⟨ls3', hSet3', _⟩ := listSetSomeOfLt ls 3 (.i64 (j + 1)) (hL ▸ (natBltTrueIff.mp rfl : 3 < 5))
          have hL' := (listSetLength _ _ _ _ hSet3').trans hL
          obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls3' 2 (.i32 (j + 1)) (hL' ▸ (natBltTrueIff.mp rfl : 2 < 5))
          refine ⟨ls3', mem, ?_, (listGetOptSetNe _ _ 3 2 _ hSet3' (by decide)).trans hGetJ,
            (listGetOptSetNe _ _ 3 1 _ hSet3' (by decide)).trans hGetLim, lsNext, hSetNext, ?_⟩
          · unfold wasmBuildPosMaskStep
            refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 0 3) _ _ hTest) ?_; dsimp only
            rw [hBit]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _
              (by rw [execIfElseFalse mod f 0 [] ls mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ hGet3)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f j 1 [] ls mem hJ64 (ltU64 1 rfl) hJ1_64)) ?_; dsimp only
            exact execLocalSet mod f 3 (.i64 (j + 1)) [] ls ls3' mem hSet3'
          · have hUpEq : buildPosMaskUp splitList branch (j + 1) = buildPosMaskUp splitList branch j := by
              change (match listGetOpt splitList j with | some p => cond (bitAt branch j) (bitOr64 (buildPosMaskUp splitList branch j) (pow2 p)) (buildPosMaskUp splitList branch j) | none => buildPosMaskUp splitList branch j) = _
              rw [hGetP, hBit]; rfl
            dsimp only [Inv]; rw [hUpEq]
            exact ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL',
              (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3' (by decide)).trans hGet0),
              (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3' (by decide)).trans hGetLim),
              (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3'),
              (listGetOptSetNe _ _ 2 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 4 _ hSet3' (by decide)).trans hGet4)⟩
        | true =>
          have hJ8Le : j * 8 + 8 ≤ 128 := by
            have h1 : (j + 1) * 8 ≤ 16 * 8 := Nat.mul_le_mul_right 8 hJ16
            rw [Nat.succ_mul] at h1; exact h1
          have hJ8_32 : j * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hJ8Le) (natBleTrueIff 128 65536 |>.mp rfl))
          have hAddr32 : scratchSplit + j * 8 < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hJ8Le) scratchSplit) (natBleTrueIff 54400 65536 |>.mp rfl))
          obtain ⟨ls4', hSet4', _⟩ := listSetSomeOfLt ls 4 (.i64 (bitOr64 (buildPosMaskUp splitList branch j) (pow2 p))) (hL ▸ (natBltTrueIff.mp rfl : 4 < 5))
          have hL4' := (listSetLength _ _ _ _ hSet4').trans hL
          obtain ⟨ls3', hSet3', _⟩ := listSetSomeOfLt ls4' 3 (.i64 (j + 1)) (hL4' ▸ (natBltTrueIff.mp rfl : 3 < 5))
          have hL3' := (listSetLength _ _ _ _ hSet3').trans hL4'
          obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls3' 2 (.i32 (j + 1)) (hL3' ▸ (natBltTrueIff.mp rfl : 2 < 5))
          have hArmOk : execInstrs mod f { stack := [], locals := ls, mem := mem }
              ([ .localGet 4, .i64Const 1 ] ++ wasmConstIdxAddr scratchSplit 2 8 ++ [ .i64Load 0, .i64Shl, .i64Or, .localSet 4 ]) =
              .normal { stack := [], locals := ls4', mem := mem } := by
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ hGet4)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchSplit 2 8) _ _
              (execConstIdxAddr mod f scratchSplit 2 8 j _ ls mem hGetJ
                (ltU32OfLePage (natBleTrueIff 54272 65536 |>.mp rfl)) hJ32 (ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)) hJ8_32 hAddr32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchSplit + j * 8) p _ ls mem hAddr32 (hMem j p hGetP))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Shl] _ _ (execI64Shl mod f 1 p _ ls mem (ltU64 1 rfl) hPU64)) ?_; dsimp only
            rw [wShl64One hP64]
            refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f (buildPosMaskUp splitList branch j) (pow2 p) [] ls mem hPrevLt (pow2LtU64 hP64))) ?_; dsimp only
            exact execLocalSet mod f 4 _ [] ls ls4' mem hSet4'
          refine ⟨ls3', mem, ?_, (listGetOptSetNe _ _ 3 2 _ hSet3' (by decide)).trans ((listGetOptSetNe _ _ 4 2 _ hSet4' (by decide)).trans hGetJ),
            (listGetOptSetNe _ _ 3 1 _ hSet3' (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4' (by decide)).trans hGetLim),
            lsNext, hSetNext, ?_⟩
          · unfold wasmBuildPosMaskStep
            refine Eq.trans (execInstrSeq mod f _ (wasmTestBitDyn 0 3) _ _ hTest) ?_; dsimp only
            rw [hBit]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _
              (by rw [execIfElseTrue mod f 1 [] ls mem .empty _ [] (by decide), hArmOk]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 3] _ _ (execLocalGet mod f 3 _ ((listGetOptSetNe _ _ 4 3 _ hSet4' (by decide)).trans hGet3))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f j 1 [] ls4' mem hJ64 (ltU64 1 rfl) hJ1_64)) ?_; dsimp only
            exact execLocalSet mod f 3 (.i64 (j + 1)) [] ls4' ls3' mem hSet3'
          · have hUpEq : buildPosMaskUp splitList branch (j + 1) = bitOr64 (buildPosMaskUp splitList branch j) (pow2 p) := by
              change (match listGetOpt splitList j with | some p => cond (bitAt branch j) (bitOr64 (buildPosMaskUp splitList branch j) (pow2 p)) (buildPosMaskUp splitList branch j) | none => buildPosMaskUp splitList branch j) = _
              rw [hGetP, hBit]; rfl
            dsimp only [Inv]; rw [hUpEq]
            exact ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL3',
              (listGetOptSetNe _ _ 2 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 0 _ hSet3' (by decide)).trans ((listGetOptSetNe _ _ 4 0 _ hSet4' (by decide)).trans hGet0)),
              (listGetOptSetNe _ _ 2 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 1 _ hSet3' (by decide)).trans ((listGetOptSetNe _ _ 4 1 _ hSet4' (by decide)).trans hGetLim)),
              (listGetOptSetNe _ _ 2 3 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet3'),
              (listGetOptSetNe _ _ 2 4 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 3 4 _ hSet3' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4'))⟩)
  refine ⟨lsOut, ?_⟩
  rw [hInvEnd.1] at hLoop
  unfold wasmBuildPosMaskBody
  rw [listAppendAssoc]
  refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hInitEx) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 2 1 wasmBuildPosMaskStep) [.localGet 4] _ hLoop) ?_; dsimp only
  rw [← buildPosMaskUpEq splitList branch hBnd]
  exact execLocalGet mod fuel 4 _ hInvEnd.2.2.2.2.2

-- `compute_imax_rhs(nodesPtr : i32, numNodes : i32) -> ()`
-- Writes `computeMasks nodes` into `scratchParams` and `scratchRhs`.
-- Params: 0=nodesPtr(i32), 1=numNodes(i32).
-- Locals: 2=i(i32), 3=addr(i32), 4=tag(i64), 5=a(i32), 6=b(i32), 7=a64(i64), 8=pVal(i64), 9=rVal(i64)
def wasmComputeMasksStep : List WInstr :=
  wasmIdxAddr 0 2 24 ++
  [ .localTee 3, .i64Load 0, .localSet 4,
    .localGet 3, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 5,
    .localGet 3, .i64Load 16, .i32WrapI64, .localSet 6,
    .i64Const 0, .localSet 8,
    .i64Const 0, .localSet 9,
    .localGet 4, .i64Const 1, .i64Eq,
    .ifElse .empty [ .i64Const 1, .localGet 7, .i64Shl, .localSet 8 ] [],
    .localGet 4, .i64Const 2, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0, .localSet 8 ] ++
       wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .localSet 9 ])
      [],
    .localGet 4, .i64Const 3, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
       wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ])
      [],
    .localGet 4, .i64Const 4, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchParams 5 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0, .i64Or, .localSet 8 ] ++
       wasmConstIdxAddr scratchParams 6 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchRhs 5 8 ++ [ .i64Load 0, .i64Or ] ++
       wasmConstIdxAddr scratchRhs 6 8 ++ [ .i64Load 0, .i64Or, .localSet 9 ])
      [] ] ++
  wasmConstIdxAddr scratchParams 2 8 ++ [ .localGet 8, .i64Store 0 ] ++
  wasmConstIdxAddr scratchRhs 2 8 ++ [ .localGet 9, .i64Store 0 ]

def wasmComputeMasksBody : List WInstr :=
  wasmForLoop 2 1 wasmComputeMasksStep

def fnComputeImaxRhs : WFunc :=
  { typeIdx := 9, locals := [.i32, .i32, .i64, .i32, .i32, .i64, .i64, .i64], body := wasmComputeMasksBody }

end Dao.Alignment.Runtime.XingLevelWasm
