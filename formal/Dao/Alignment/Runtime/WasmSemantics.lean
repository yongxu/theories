import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst

set_option autoImplicit false
set_option genInjectivity false

/-!
# WebAssembly 1.0 linear memory and operational semantics

**Main theorem.** `execIfElseTrue`: When the top stack condition is nonzero modulo `2^32`, the WASM operational semantics executes the `then` branch.

**Proved inside this model:**
Byte-addressed linear memory, fuel-indexed big-step operational semantics for the integer-only
WASM 1.0 subset, and compositionality lemmas.

**External assumptions & scope:**
Abstract fuel-indexed semantics over `List Nat` bytes; host runtime conformance (e.g. Wasmtime)
is tested externally rather than proved here.

**Contract:** `Init`-only; zero dependency on `VerdictKernel`.
-/

namespace Dao.Alignment.Runtime.WasmSemantics

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst

/-! ## 3. Byte-Addressed Linear Memory & Fuel-Indexed Operational Semantics -/

inductive WVal where
  | i32 (v : Nat)
  | i64 (v : Nat)

def wValDefault : WValType → WVal
  | .i32 => .i32 0
  | .i64 => .i64 0

def wValMatchesType : WVal → WValType → Bool
  | .i32 _, .i32 => true
  | .i32 _, .i64 => false
  | .i64 _, .i32 => false
  | .i64 _, .i64 => true

structure WMem where
  pages : Nat
  bytes : Nat → Nat

def initMem (pages : Nat) : WMem :=
  { pages := pages, bytes := fun _ => 0 }

def memByteSize (m : WMem) : Nat := m.pages * pageBytes

def storeByte (m : WMem) (addr val : Nat) : WMem :=
  { pages := m.pages, bytes := fun i => cond (natEq i addr) (val % 256) (m.bytes i) }

def storeBytesLE (m : WMem) (addr val : Nat) : Nat → WMem
  | 0 => m
  | k + 1 => storeByte (storeBytesLE m (addr + 1) (val / 256) k) addr (val % 256)

def loadBytesLE (m : WMem) (addr : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m.bytes addr % 256) + 256 * loadBytesLE m (addr + 1) k

def loadU32LE (m : WMem) (addr : Nat) : Option Nat :=
  cond (Nat.ble (addr + 4) (memByteSize m)) (some (loadBytesLE m addr 4)) none

def storeU32LE (m : WMem) (addr val : Nat) : Option WMem :=
  cond (Nat.ble (addr + 4) (memByteSize m)) (some (storeBytesLE m addr val 4)) none

def loadU64LE (m : WMem) (addr : Nat) : Option Nat :=
  cond (Nat.ble (addr + 8) (memByteSize m)) (some (loadBytesLE m addr 8)) none

def storeU64LE (m : WMem) (addr val : Nat) : Option WMem :=
  cond (Nat.ble (addr + 8) (memByteSize m)) (some (storeBytesLE m addr val 8)) none

theorem storeBytesLEPages (m : WMem) (addr val : Nat) :
    ∀ k : Nat, (storeBytesLE m addr val k).pages = m.pages
  | 0 => rfl
  | k + 1 => storeBytesLEPages m (addr + 1) (val / 256) k

theorem storeU32LEPages {m m' : WMem} {addr val : Nat}
    (h : storeU32LE m addr val = some m') : m'.pages = m.pages := by
  unfold storeU32LE at h
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    dsimp only [cond] at h
    injection h with hEq
    rw [← hEq]
    exact storeBytesLEPages m addr val 4

theorem storeU64LEPages {m m' : WMem} {addr val : Nat}
    (h : storeU64LE m addr val = some m') : m'.pages = m.pages := by
  unfold storeU64LE at h
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    dsimp only [cond] at h
    injection h with hEq
    rw [← hEq]
    exact storeBytesLEPages m addr val 8

theorem loadBytesLELt : ∀ (k : Nat) (m : WMem) (addr : Nat),
    loadBytesLE m addr k < pow2 (8 * k)
  | 0, _, _ => Nat.zero_lt_succ 0
  | k + 1, m, addr => by
    unfold loadBytesLE
    have hByte : m.bytes addr % 256 < 256 := Nat.mod_lt _ (Nat.zero_lt_succ 255)
    have hTail := loadBytesLELt k m (addr + 1)
    have hPow : pow2 (8 * (k + 1)) = 256 * pow2 (8 * k) := by
      rw [Nat.mul_add 8 k 1, Nat.mul_one, pow2Add (8 * k) 8, pow2Of8, Nat.mul_comm]
    rw [hPow]
    have hTailLe : 256 * (loadBytesLE m (addr + 1) k + 1) ≤ 256 * pow2 (8 * k) :=
      Nat.mul_le_mul_left 256 hTail
    have hAdd : (m.bytes addr % 256) + 256 * loadBytesLE m (addr + 1) k <
        256 * loadBytesLE m (addr + 1) k + 256 := by
      rw [Nat.add_comm]
      exact Nat.add_lt_add_left hByte _
    have hMulStep : 256 * loadBytesLE m (addr + 1) k + 256 =
        256 * (loadBytesLE m (addr + 1) k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hAdd (hMulStep ▸ hTailLe)

theorem loadU32LELt {m : WMem} {addr v : Nat} (h : loadU32LE m addr = some v) : v < u32Mod := by
  unfold loadU32LE at h
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    injection h with hEq
    rw [← hEq, ← pow2Of32]
    exact loadBytesLELt 4 m addr

theorem loadU64LELt {m : WMem} {addr v : Nat} (h : loadU64LE m addr = some v) : v < u64Mod := by
  unfold loadU64LE at h
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    injection h with hEq
    rw [← hEq, ← pow2Of64]
    exact loadBytesLELt 8 m addr

private theorem storeBytesLEOutLeft : ∀ (k : Nat) (m : WMem) (addr1 val addr2 : Nat),
    addr2 < addr1 → (storeBytesLE m addr1 val k).bytes addr2 = m.bytes addr2
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, addr1, val, addr2, hLt => by
    unfold storeBytesLE storeByte
    dsimp only
    have hNe : natEq addr2 addr1 = false := natEqFalseIff.mpr (Nat.ne_of_lt hLt)
    rw [hNe]
    dsimp only [cond]
    exact storeBytesLEOutLeft k m (addr1 + 1) (val / 256) addr2 (Nat.lt_trans hLt (Nat.lt_succ_self addr1))

private theorem storeBytesLEOutRight : ∀ (k : Nat) (m : WMem) (addr1 val addr2 : Nat),
    addr1 + k ≤ addr2 → (storeBytesLE m addr1 val k).bytes addr2 = m.bytes addr2
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, addr1, val, addr2, hGe => by
    unfold storeBytesLE storeByte
    dsimp only
    have hLt : addr1 < addr2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hGe
    have hNe : natEq addr2 addr1 = false := natEqFalseIff.mpr (Nat.ne_of_gt hLt)
    rw [hNe]
    dsimp only [cond]
    have hGe' : (addr1 + 1) + k ≤ addr2 := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
      exact hGe
    exact storeBytesLEOutRight k m (addr1 + 1) (val / 256) addr2 hGe'

private theorem loadBytesLECongr (k : Nat) (m1 m2 : WMem) (addr : Nat)
    (hSame : ∀ j, j < k → m1.bytes (addr + j) = m2.bytes (addr + j)) :
    loadBytesLE m1 addr k = loadBytesLE m2 addr k := by
  induction k generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold loadBytesLE
    have hHead := hSame 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at hHead
    have hTail := ih (addr + 1) (fun j hj => by
      have hj' := hSame (j + 1) (Nat.succ_lt_succ hj)
      have hIdx : addr + (j + 1) = (addr + 1) + j := by
        rw [Nat.add_comm j 1, ← Nat.add_assoc addr 1 j]
      rw [hIdx] at hj'
      exact hj')
    rw [hHead, hTail]

theorem loadBytesLEStoreBytesLESelf : ∀ (k : Nat) (m : WMem) (addr val : Nat),
    loadBytesLE (storeBytesLE m addr val k) addr k = val % pow2 (8 * k)
  | 0, _, _, val => by
    change 0 = val % 1
    exact (Nat.mod_one val).symm
  | k + 1, m, addr, val => by
    unfold loadBytesLE
    have hByteAt : (storeBytesLE m addr val (k + 1)).bytes addr = val % 256 := by
      unfold storeBytesLE storeByte
      dsimp only
      rw [natEqRefl addr]
      dsimp only [cond]
      exact modEqSelfOfLt (Nat.zero_lt_succ 255) (Nat.mod_lt val (Nat.zero_lt_succ 255))
    have hByteMod : (storeBytesLE m addr val (k + 1)).bytes addr % 256 = val % 256 := by
      rw [hByteAt]
      exact modEqSelfOfLt (Nat.zero_lt_succ 255) (Nat.mod_lt val (Nat.zero_lt_succ 255))
    have hTailSame : loadBytesLE (storeBytesLE m addr val (k + 1)) (addr + 1) k =
        loadBytesLE (storeBytesLE m (addr + 1) (val / 256) k) (addr + 1) k := by
      apply loadBytesLECongr k
      intro j _
      have hLt : addr < (addr + 1) + j :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self addr) (Nat.le_add_right (addr + 1) j)
      have hNe : natEq ((addr + 1) + j) addr = false := natEqFalseIff.mpr (Nat.ne_of_gt hLt)
      change cond (natEq ((addr + 1) + j) addr) (val % 256 % 256)
        ((storeBytesLE m (addr + 1) (val / 256) k).bytes ((addr + 1) + j)) =
        (storeBytesLE m (addr + 1) (val / 256) k).bytes ((addr + 1) + j)
      rw [hNe]
      rfl
    rw [hByteMod, hTailSame, loadBytesLEStoreBytesLESelf k m (addr + 1) (val / 256)]
    have h256Pos : 0 < 256 := Nat.zero_lt_succ 255
    have hPowPos := pow2Pos (8 * k)
    have hDecompVal := divModDecomp h256Pos val
    have hDecompDiv := divModDecomp hPowPos (val / 256)
    have hPowEq : pow2 (8 * (k + 1)) = 256 * pow2 (8 * k) := by
      rw [Nat.mul_add 8 k 1, Nat.mul_one, pow2Add (8 * k) 8, pow2Of8, Nat.mul_comm]
    have hMulPos : 0 < 256 * pow2 (8 * k) := by
      have hS := Nat.mul_le_mul_left 256 hPowPos
      rw [Nat.mul_one] at hS
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 255) hS
    have hValEq : val = (256 * pow2 (8 * k)) * ((val / 256) / pow2 (8 * k)) +
        (val % 256 + 256 * ((val / 256) % pow2 (8 * k))) := by
      calc val = (val / 256) * 256 + val % 256 := hDecompVal.1
        _ = 256 * (val / 256) + val % 256 := by rw [Nat.mul_comm (val / 256) 256]
        _ = 256 * (((val / 256) / pow2 (8 * k)) * pow2 (8 * k) + (val / 256) % pow2 (8 * k)) + val % 256 := by
          rw [← hDecompDiv.1]
        _ = 256 * (((val / 256) / pow2 (8 * k)) * pow2 (8 * k)) + 256 * ((val / 256) % pow2 (8 * k)) + val % 256 := by
          rw [Nat.mul_add]
        _ = (256 * pow2 (8 * k)) * ((val / 256) / pow2 (8 * k)) + (val % 256 + 256 * ((val / 256) % pow2 (8 * k))) := by
          rw [Nat.add_assoc, ← mulAssocNat, Nat.mul_comm 256 ((val / 256) / pow2 (8 * k)), mulAssocNat,
              Nat.mul_comm ((val / 256) / pow2 (8 * k)) (256 * pow2 (8 * k)),
              Nat.add_comm (256 * ((val / 256) % pow2 (8 * k))) (val % 256)]
    have hRemLt : val % 256 + 256 * ((val / 256) % pow2 (8 * k)) < 256 * pow2 (8 * k) := by
      have hS : 256 * ((val / 256) % pow2 (8 * k) + 1) ≤ 256 * pow2 (8 * k) :=
        Nat.mul_le_mul_left 256 hDecompDiv.2
      have hStep : 256 * ((val / 256) % pow2 (8 * k)) + 256 =
          256 * ((val / 256) % pow2 (8 * k) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hAdd : val % 256 + 256 * ((val / 256) % pow2 (8 * k)) <
          256 * ((val / 256) % pow2 (8 * k)) + 256 := by
        rw [Nat.add_comm (val % 256)]
        exact Nat.add_lt_add_left hDecompVal.2 _
      exact Nat.lt_of_lt_of_le hAdd (hStep ▸ hS)
    rw [hPowEq]
    exact ((congrArg (· % (256 * pow2 (8 * k))) hValEq).trans
      (modMulAddOfLt hMulPos hRemLt ((val / 256) / pow2 (8 * k)))).symm

theorem loadBytesLEStoreBytesLEDisjoint (k1 k2 : Nat) (m : WMem) (addr1 val addr2 : Nat)
    (hDisj : addr1 + k1 ≤ addr2 ∨ addr2 + k2 ≤ addr1) :
    loadBytesLE (storeBytesLE m addr1 val k1) addr2 k2 = loadBytesLE m addr2 k2 := by
  apply loadBytesLECongr k2
  intro j hj
  cases hDisj with
  | inl h1 =>
    exact storeBytesLEOutRight k1 m addr1 val (addr2 + j) (Nat.le_trans h1 (Nat.le_add_right addr2 j))
  | inr h2 =>
    have hLt : addr2 + j < addr1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj addr2) h2
    exact storeBytesLEOutLeft k1 m addr1 val (addr2 + j) hLt

theorem loadU64LEStoreU64LESelf {m m' : WMem} {addr val : Nat}
    (hStore : storeU64LE m addr val = some m') :
    loadU64LE m' addr = some (i64Mask val) := by
  unfold storeU64LE at hStore
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr val 8) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU64LE
    rw [hSize, hB]
    dsimp only [cond]
    rw [loadBytesLEStoreBytesLESelf 8 m addr val]
    rfl

theorem loadU32LEStoreU32LESelf {m m' : WMem} {addr val : Nat}
    (hStore : storeU32LE m addr val = some m') :
    loadU32LE m' addr = some (i32Mask val) := by
  unfold storeU32LE at hStore
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr val 4) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU32LE
    rw [hSize, hB]
    dsimp only [cond]
    rw [loadBytesLEStoreBytesLESelf 4 m addr val]
    rfl

theorem loadU64LEStoreU64LEDisjoint {m m' : WMem} {addr1 val addr2 : Nat}
    (hStore : storeU64LE m addr1 val = some m')
    (hDisj : addr1 + 8 ≤ addr2 ∨ addr2 + 8 ≤ addr1) :
    loadU64LE m' addr2 = loadU64LE m addr2 := by
  unfold storeU64LE at hStore
  cases hB : Nat.ble (addr1 + 8) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr1 val 8) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU64LE
    rw [hSize]
    cases Nat.ble (addr2 + 8) (memByteSize m) with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [loadBytesLEStoreBytesLEDisjoint 8 8 m addr1 val addr2 hDisj]

theorem loadU32LEStoreU32LEDisjoint {m m' : WMem} {addr1 val addr2 : Nat}
    (hStore : storeU32LE m addr1 val = some m')
    (hDisj : addr1 + 4 ≤ addr2 ∨ addr2 + 4 ≤ addr1) :
    loadU32LE m' addr2 = loadU32LE m addr2 := by
  unfold storeU32LE at hStore
  cases hB : Nat.ble (addr1 + 4) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr1 val 4) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU32LE
    rw [hSize]
    cases Nat.ble (addr2 + 4) (memByteSize m) with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [loadBytesLEStoreBytesLEDisjoint 4 4 m addr1 val addr2 hDisj]

theorem storeU64LEBounds {m : WMem} {addr val : Nat}
    (h : addr + 8 ≤ memByteSize m) :
    storeU64LE m addr val = some (storeBytesLE m addr val 8) := by
  unfold storeU64LE
  rw [(natBleTrueIff (addr + 8) (memByteSize m)).mpr h]
  rfl

theorem storeU32LEBounds {m : WMem} {addr val : Nat}
    (h : addr + 4 ≤ memByteSize m) :
    storeU32LE m addr val = some (storeBytesLE m addr val 4) := by
  unfold storeU32LE
  rw [(natBleTrueIff (addr + 4) (memByteSize m)).mpr h]
  rfl

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

def listSet {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, i + 1, v =>
    match listSet xs i v with
    | some xs' => some (x :: xs')
    | none => none

theorem listGetOptSetSelf {α : Type} : ∀ (xs xs' : List α) (i : Nat) (v : α),
    listSet xs i v = some xs' → listGetOpt xs' i = some v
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
      exact listGetOptSetSelf xs rest i v hRec

theorem listGetOptSetNe {α : Type} : ∀ (xs xs' : List α) (i j : Nat) (v : α),
    listSet xs i v = some xs' → j ≠ i → listGetOpt xs' j = listGetOpt xs j
  | [], _, _, _, _, h, _ => by cases h
  | _ :: xs, xs', 0, 0, _, _, hNe => absurd rfl hNe
  | _ :: xs, xs', 0, j + 1, v, h, _ => by
    unfold listSet at h
    injection h with hEq
    rw [← hEq]
    rfl
  | x :: xs, xs', i + 1, 0, v, h, _ => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      rfl
  | x :: xs, xs', i + 1, j + 1, v, h, hNe => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      exact listGetOptSetNe xs rest i j v hRec (fun hEq' => hNe (hEq' ▸ rfl))

structure WState where
  stack : List WVal
  locals : List WVal
  mem : WMem

inductive WStepResult where
  | normal (st : WState)
  | branch (depth : Nat) (st : WState)
  | ret (st : WState)
  | trap
  | outOfFuel

inductive WExecResult where
  | ok (vals : List WVal) (mem : WMem)
  | trap
  | outOfFuel

private def popArgsRev : List WValType → List WVal → List WVal → Option (List WVal × List WVal)
  | [] => fun stack acc => some (acc, stack)
  | t :: ts => fun stack acc =>
    match stack with
    | [] => none
    | v :: rest => cond (wValMatchesType v t) (popArgsRev ts rest (v :: acc)) none

private def popArgs (types : List WValType) (stack : List WVal) : Option (List WVal × List WVal) :=
  popArgsRev types.reverse stack []

private def pushValsRev : List WVal → List WVal → List WVal
  | [], stack => stack
  | v :: vs, stack => pushValsRev vs (v :: stack)

private def unwindBlockStack (bt : WBlockType) (entryStack targetStack : List WVal) : Option (List WVal) :=
  match bt with
  | .empty => some entryStack
  | .val t =>
    match targetStack with
    | v :: _ => cond (wValMatchesType v t) (some (v :: entryStack)) none
    | [] => none

private def handleBlockResult (bt : WBlockType) (entryStack : List WVal) : WStepResult → WStepResult
  | .normal st => .normal st
  | .branch d st =>
    match d with
    | 0 =>
      match unwindBlockStack bt entryStack st.stack with
      | some s => .normal { stack := s, locals := st.locals, mem := st.mem }
      | none => .trap
    | d' + 1 => .branch d' st
  | .ret st => .ret st
  | .trap => .trap
  | .outOfFuel => .outOfFuel

private def popI32 : List WVal → Option (Nat × List WVal)
  | [] => none
  | v :: rest =>
    match v with
    | .i32 n => some (n, rest)
    | .i64 _ => none

private def popI64 : List WVal → Option (Nat × List WVal)
  | [] => none
  | v :: rest =>
    match v with
    | .i64 n => some (n, rest)
    | .i32 _ => none

private def popAny : List WVal → Option (WVal × List WVal)
  | [] => none
  | v :: rest => some (v, rest)

private def execI32Bin (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI32 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI32 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i32 (i32Mask (f (i32Mask lhs) (i32Mask rhs))) :: rest, locals := st.locals, mem := st.mem }

private def execI64Bin (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI64 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI64 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i64 (i64Mask (f (i64Mask lhs) (i64Mask rhs))) :: rest, locals := st.locals, mem := st.mem }

private def execI64Cmp (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI64 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI64 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i32 (f (i64Mask lhs) (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem }

mutual
  def execInstrAux (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult) :
      WInstr → WState → WStepResult
    | .unreachable => fun _ => .trap
    | .nop => fun st => .normal st
    | .block bt body => fun st =>
      handleBlockResult bt st.stack (execInstrsAux mod runNextFuel st body)
    | .loop bt body => fun st =>
      match runNextFuel st body with
      | .normal st' => .normal st'
      | .branch d st' =>
        match d with
        | 0 => runNextFuel { stack := st.stack, locals := st'.locals, mem := st'.mem } [.loop bt body]
        | d' + 1 => .branch d' st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ifElse bt tb eb => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest) =>
        let entrySt : WState := { stack := rest, locals := st.locals, mem := st.mem }
        let res :=
          cond (natEq (i32Mask c) 0)
            (execInstrsAux mod runNextFuel entrySt eb)
            (execInstrsAux mod runNextFuel entrySt tb)
        handleBlockResult bt rest res
    | .br d => fun st => .branch d st
    | .brIf d => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest) =>
        let st' : WState := { stack := rest, locals := st.locals, mem := st.mem }
        cond (natEq (i32Mask c) 0) (.normal st') (.branch d st')
    | .ret => fun st => .ret st
    | .call fIdx => fun st =>
      match listGetOpt mod.funcs fIdx with
      | none => .trap
      | some fn =>
        match listGetOpt mod.types fn.typeIdx with
        | none => .trap
        | some ft =>
          match popArgs ft.params st.stack with
          | none => .trap
          | some (args, callerRest) =>
            let calleeLocals := args ++ fn.locals.map wValDefault
            let calleeInit : WState := { stack := [], locals := calleeLocals, mem := st.mem }
            match runNextFuel calleeInit fn.body with
            | .normal resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .ret resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .branch d resSt =>
              match d with
              | 0 =>
                match popArgs ft.results resSt.stack with
                | some (resVals, _) =>
                  .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
                | none => .trap
              | _ + 1 => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel
    | .drop => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (_, rest) => .normal { stack := rest, locals := st.locals, mem := st.mem }
    | .select => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest1) =>
        match popAny rest1 with
        | none => .trap
        | some (v2, rest2) =>
          match popAny rest2 with
          | none => .trap
          | some (v1, rest) =>
            let chosen := cond (natEq (i32Mask c) 0) v2 v1
            .normal { stack := chosen :: rest, locals := st.locals, mem := st.mem }
    | .localGet idx => fun st =>
      match listGetOpt st.locals idx with
      | some v => .normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => .trap
    | .localSet idx => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (v, rest) =>
        match listSet st.locals idx v with
        | some ls' => .normal { stack := rest, locals := ls', mem := st.mem }
        | none => .trap
    | .localTee idx => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (v, rest) =>
        match listSet st.locals idx v with
        | some ls' => .normal { stack := v :: rest, locals := ls', mem := st.mem }
        | none => .trap
    | .i32Load offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (base, rest) =>
        match loadU32LE st.mem (i32Mask base + offset) with
        | some v => .normal { stack := .i32 v :: rest, locals := st.locals, mem := st.mem }
        | none => .trap
    | .i64Load offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (base, rest) =>
        match loadU64LE st.mem (i32Mask base + offset) with
        | some v => .normal { stack := .i64 v :: rest, locals := st.locals, mem := st.mem }
        | none => .trap
    | .i32Store offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (val, rest1) =>
        match popI32 rest1 with
        | none => .trap
        | some (base, rest) =>
          match storeU32LE st.mem (i32Mask base + offset) (i32Mask val) with
          | some m' => .normal { stack := rest, locals := st.locals, mem := m' }
          | none => .trap
    | .i64Store offset => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (val, rest1) =>
        match popI32 rest1 with
        | none => .trap
        | some (base, rest) =>
          match storeU64LE st.mem (i32Mask base + offset) (i64Mask val) with
          | some m' => .normal { stack := rest, locals := st.locals, mem := m' }
          | none => .trap
    | .i32Const v => fun st => .normal { stack := .i32 (i32Mask v) :: st.stack, locals := st.locals, mem := st.mem }
    | .i64Const v => fun st => .normal { stack := .i64 (i64Mask v) :: st.stack, locals := st.locals, mem := st.mem }
    | .i32Eqz => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (a, rest) => .normal { stack := .i32 (wEqz (i32Mask a)) :: rest, locals := st.locals, mem := st.mem }
    | .i32Eq => fun st => execI32Bin st wEq
    | .i32Ne => fun st => execI32Bin st wNe
    | .i32LtU => fun st => execI32Bin st wLtU
    | .i32GtU => fun st => execI32Bin st wGtU
    | .i32LeU => fun st => execI32Bin st wLeU
    | .i32GeU => fun st => execI32Bin st wGeU
    | .i32Add => fun st => execI32Bin st (fun a b => a + b)
    | .i32Sub => fun st => execI32Bin st (fun a b => a + (u32Mod - b))
    | .i32Mul => fun st => execI32Bin st (fun a b => a * b)
    | .i32And => fun st => execI32Bin st bitAnd32
    | .i32Or => fun st => execI32Bin st bitOr32
    | .i32Xor => fun st => execI32Bin st bitXor32
    | .i32Shl => fun st => execI32Bin st wShl32
    | .i32ShrU => fun st => execI32Bin st wShrU32
    | .i64Eqz => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (a, rest) => .normal { stack := .i32 (wEqz (i64Mask a)) :: rest, locals := st.locals, mem := st.mem }
    | .i64Eq => fun st => execI64Cmp st wEq
    | .i64Ne => fun st => execI64Cmp st wNe
    | .i64LtU => fun st => execI64Cmp st wLtU
    | .i64GtU => fun st => execI64Cmp st wGtU
    | .i64LeU => fun st => execI64Cmp st wLeU
    | .i64GeU => fun st => execI64Cmp st wGeU
    | .i64Add => fun st => execI64Bin st (fun a b => a + b)
    | .i64Sub => fun st => execI64Bin st (fun a b => a + (u64Mod - b))
    | .i64Mul => fun st => execI64Bin st (fun a b => a * b)
    | .i64DivU => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (rhs, rest1) =>
        match popI64 rest1 with
        | none => .trap
        | some (lhs, rest) =>
          cond (natEq (i64Mask rhs) 0) .trap
            (.normal { stack := .i64 ((i64Mask lhs) / (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem })
    | .i64RemU => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (rhs, rest1) =>
        match popI64 rest1 with
        | none => .trap
        | some (lhs, rest) =>
          cond (natEq (i64Mask rhs) 0) .trap
            (.normal { stack := .i64 ((i64Mask lhs) % (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem })
    | .i64And => fun st => execI64Bin st bitAnd64
    | .i64Or => fun st => execI64Bin st bitOr64
    | .i64Xor => fun st => execI64Bin st bitXor64
    | .i64Shl => fun st => execI64Bin st wShl64
    | .i64ShrU => fun st => execI64Bin st wShrU64
    | .i32WrapI64 => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (v, rest) => .normal { stack := .i32 (i32Mask v) :: rest, locals := st.locals, mem := st.mem }

  def execInstrsAux (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult)
      (st : WState) : List WInstr → WStepResult
    | [] => .normal st
    | i :: rest =>
      match execInstrAux mod runNextFuel i st with
      | .normal st' => execInstrsAux mod runNextFuel st' rest
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
end

def execInstrs (mod : WModule) (fuel : Nat) (st : WState) (instrs : List WInstr) : WStepResult :=
  match fuel with
  | 0 => execInstrsAux mod (fun _ _ => .outOfFuel) st instrs
  | f + 1 => execInstrsAux mod (execInstrs mod f) st instrs

def execFunc (mod : WModule) (fuel funcIdx : Nat) (args : List WVal) (mem : WMem) : WExecResult :=
  match listGetOpt mod.funcs funcIdx with
  | none => .trap
  | some fn =>
    match listGetOpt mod.types fn.typeIdx with
    | none => .trap
    | some ft =>
      match popArgs ft.params (pushValsRev args []) with
      | none => .trap
      | some (checkedArgs, _) =>
        let initLocals := checkedArgs ++ fn.locals.map wValDefault
        let initSt : WState := { stack := [], locals := initLocals, mem := mem }
        match execInstrs mod fuel initSt fn.body with
        | .normal resSt =>
          match popArgs ft.results resSt.stack with
          | some (resVals, _) => .ok resVals resSt.mem
          | none => .trap
        | .ret resSt =>
          match popArgs ft.results resSt.stack with
          | some (resVals, _) => .ok resVals resSt.mem
          | none => .trap
        | .branch d resSt =>
          match d with
          | 0 =>
            match popArgs ft.results resSt.stack with
            | some (resVals, _) => .ok resVals resSt.mem
            | none => .trap
          | _ + 1 => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel

def listNatEq : List Nat → List Nat → Bool
  | [] => fun ys => match ys with | [] => true | _ :: _ => false
  | x :: xs => fun ys => match ys with | [] => false | y :: ys => natEq x y && listNatEq xs ys

def findExportFuncIdx (exports : List WExport) (name : List Nat) : Option Nat :=
  match exports with
  | [] => none
  | e :: rest =>
    match e.desc with
    | .func idx => cond (listNatEq e.name name) (some idx) (findExportFuncIdx rest name)
    | .memory _ => findExportFuncIdx rest name

def execModule (mod : WModule) (fuel : Nat) (exportName : List Nat) (args : List WVal) (mem : WMem) :
    WExecResult :=
  match findExportFuncIdx mod.exports exportName with
  | some fIdx => execFunc mod fuel fIdx args mem
  | none => .trap

/-! ### Operational Compositionality Lemmas -/

theorem execInstrsAuxAppend (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult) :
    ∀ (xs ys : List WInstr) (st : WState),
      execInstrsAux mod runNextFuel st (xs ++ ys) =
        match execInstrsAux mod runNextFuel st xs with
        | .normal st' => execInstrsAux mod runNextFuel st' ys
        | .branch d st' => .branch d st'
        | .ret st' => .ret st'
        | .trap => .trap
        | .outOfFuel => .outOfFuel
  | [] => fun _ _ => rfl
  | i :: xs => fun ys st => by
    change (match execInstrAux mod runNextFuel i st with
      | .normal st' => execInstrsAux mod runNextFuel st' (xs ++ ys)
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) =
      match (match execInstrAux mod runNextFuel i st with
        | .normal st' => execInstrsAux mod runNextFuel st' xs
        | .branch d st' => .branch d st'
        | .ret st' => .ret st'
        | .trap => .trap
        | .outOfFuel => .outOfFuel) with
      | .normal st' => execInstrsAux mod runNextFuel st' ys
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    cases execInstrAux mod runNextFuel i st with
    | normal st' => exact execInstrsAuxAppend mod runNextFuel xs ys st'
    | branch d st' => rfl
    | ret st' => rfl
    | trap => rfl
    | outOfFuel => rfl

theorem execInstrsAppend (mod : WModule) (fuel : Nat) (xs ys : List WInstr) (st : WState) :
    execInstrs mod fuel st (xs ++ ys) =
      match execInstrs mod fuel st xs with
      | .normal st' => execInstrs mod fuel st' ys
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  cases fuel with
  | zero => exact execInstrsAuxAppend mod (fun _ _ => .outOfFuel) xs ys st
  | succ f => exact execInstrsAuxAppend mod (execInstrs mod f) xs ys st

theorem execInstrsNil (mod : WModule) (fuel : Nat) (st : WState) :
    execInstrs mod fuel st [] = .normal st := by
  cases fuel <;> rfl

theorem execInstrsSingleton (mod : WModule) (fuel : Nat) (i : WInstr) (st : WState) :
    execInstrs mod fuel st [i] =
      match fuel with
      | 0 => execInstrAux mod (fun _ _ => .outOfFuel) i st
      | f + 1 => execInstrAux mod (execInstrs mod f) i st := by
  cases fuel with
  | zero =>
    change (match execInstrAux mod (fun _ _ => .outOfFuel) i st with
      | .normal st' => execInstrsAux mod (fun _ _ => .outOfFuel) st' []
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) = execInstrAux mod (fun _ _ => .outOfFuel) i st
    cases execInstrAux mod (fun _ _ => .outOfFuel) i st <;> rfl
  | succ f =>
    change (match execInstrAux mod (execInstrs mod f) i st with
      | .normal st' => execInstrsAux mod (execInstrs mod f) st' []
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) = execInstrAux mod (execInstrs mod f) i st
    cases execInstrAux mod (execInstrs mod f) i st <;> rfl

theorem execLocalGet (mod : WModule) (fuel idx : Nat) (st : WState) {v : WVal}
    (h : listGetOpt st.locals idx = some v) :
    execInstrs mod fuel st [.localGet idx] =
      .normal { stack := v :: st.stack, locals := st.locals, mem := st.mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listGetOpt st.locals idx with
      | some v => WStepResult.normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listGetOpt st.locals idx with
      | some v => WStepResult.normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execLocalSet (mod : WModule) (fuel idx : Nat) (v : WVal) (rest : List WVal)
    (ls ls' : List WVal) (mem : WMem)
    (h : listSet ls idx v = some ls') :
    execInstrs mod fuel { stack := v :: rest, locals := ls, mem := mem } [.localSet idx] =
      .normal { stack := rest, locals := ls', mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execLocalTee (mod : WModule) (fuel idx : Nat) (v : WVal) (rest : List WVal)
    (ls ls' : List WVal) (mem : WMem)
    (h : listSet ls idx v = some ls') :
    execInstrs mod fuel { stack := v :: rest, locals := ls, mem := mem } [.localTee idx] =
      .normal { stack := v :: rest, locals := ls', mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := v :: rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := v :: rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execIfElseTrue (mod : WModule) (fuel c : Nat) (rest locals : List WVal) (mem : WMem)
    (bt : WBlockType) (tb eb : List WInstr)
    (hTrue : i32Mask c ≠ 0) :
    execInstrs mod fuel { stack := .i32 c :: rest, locals := locals, mem := mem } [.ifElse bt tb eb] =
      handleBlockResult bt rest (execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb) := by
  rw [execInstrsSingleton]
  have hNe : natEq (i32Mask c) 0 = false := natEqFalseIff.mpr hTrue
  cases fuel with
  | zero =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hNe]
    rfl
  | succ f =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hNe]
    rfl

theorem execIfElseFalse (mod : WModule) (fuel c : Nat) (rest locals : List WVal) (mem : WMem)
    (bt : WBlockType) (tb eb : List WInstr)
    (hFalse : i32Mask c = 0) :
    execInstrs mod fuel { stack := .i32 c :: rest, locals := locals, mem := mem } [.ifElse bt tb eb] =
      handleBlockResult bt rest (execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb) := by
  rw [execInstrsSingleton]
  have hEq : natEq (i32Mask c) 0 = true := by rw [hFalse]; exact natEqRefl 0
  cases fuel with
  | zero =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hEq]
    rfl
  | succ f =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hEq]
    rfl

theorem execBlock (mod : WModule) (fuel : Nat) (bt : WBlockType) (body : List WInstr) (st : WState) :
    execInstrs mod fuel st [.block bt body] =
      handleBlockResult bt st.stack (execInstrs mod fuel st body) := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem execLoopUnroll (mod : WModule) (fuel : Nat) (bt : WBlockType) (body : List WInstr) (st : WState) :
    execInstrs mod (fuel + 1) st [.loop bt body] =
      match execInstrs mod fuel st body with
      | .normal st' => .normal st'
      | .branch 0 st' => execInstrs mod fuel { stack := st.stack, locals := st'.locals, mem := st'.mem } [.loop bt body]
      | .branch (d + 1) st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  rw [execInstrsSingleton]
  dsimp only
  unfold execInstrAux
  cases execInstrs mod fuel st body with
  | normal _ => rfl
  | branch d _ => cases d <;> rfl
  | ret _ => rfl
  | trap => rfl
  | outOfFuel => rfl

theorem execCall (mod : WModule) (fuel fIdx : Nat) (st : WState) :
    execInstrs mod (fuel + 1) st [.call fIdx] =
      match listGetOpt mod.funcs fIdx with
      | none => .trap
      | some fn =>
        match listGetOpt mod.types fn.typeIdx with
        | none => .trap
        | some ft =>
          match popArgs ft.params st.stack with
          | none => .trap
          | some (args, callerRest) =>
            let calleeLocals := args ++ fn.locals.map wValDefault
            let calleeInit : WState := { stack := [], locals := calleeLocals, mem := st.mem }
            match execInstrs mod fuel calleeInit fn.body with
            | .normal resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .ret resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .branch d resSt =>
              match d with
              | 0 =>
                match popArgs ft.results resSt.stack with
                | some (resVals, _) =>
                  .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
                | none => .trap
              | _ + 1 => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel := by
  rw [execInstrsSingleton]
  dsimp only
  rfl


end Dao.Alignment.Runtime.WasmSemantics
