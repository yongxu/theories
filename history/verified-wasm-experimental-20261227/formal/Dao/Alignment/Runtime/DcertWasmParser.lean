import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.VerdictWasmScalars

set_option autoImplicit false
set_option genInjectivity false

/-!
# Verified WebAssembly binary parser for canonical DCERT v1 certificates

**Main theorem.** `dcertParserWasm_refines_parseDcertSpec`: The emitted zero-import, integer-only
WebAssembly 1.0 module `dcertParserWasmModule` (`parse_dcert_bin`) accepts a byte slice in linear
memory and writes the exact 10-word summary record if and only if the pure Lean specification
`parseDcertSpec` accepts that byte slice; on any rejected or out-of-bounds input it returns `0`
without mutating any byte of linear memory.

**Proved inside this model:**
- Pure byte-oracle and byte-list specification of the canonical `DCERT\x01` binary envelope,
  RFC 3629 UTF-8 string validation, strictly ascending `TaintSet` decoding, `TaintEffect`,
  prefix-Polish `Level` and `Term` validation, `Constraints`, all five declaration tags (`Def`,
  `Thm`, `Inductive`, `Offer`, `Reading`), arity bounds (`≤ 256`), and exact payload consumption.
- Self-contained one-page (65536-byte) WebAssembly 1.0 module exporting `memory` and eight
  functions (`skip_str`, `skip_taint_set`, `skip_taint`, `skip_level`, `skip_constraints`,
  `skip_term`, `skip_decl`, `parse_dcert_bin`).
- Structural bytecode theorems (`dcertParserWasmModuleWf`, `dcertParserWasm_zero_imports`,
  `dcertParserWasm_roundtrip`, `dcertParserWasm_zero_floats`).
- Exact soundness, completeness, memory-framing, and fail-closed corollaries
  (`dcertParserWasm_refines_parseDcertSpec`, `dcertParserWasm_bounds_overflow_fails_closed`,
  `dcertParserWasm_truncated_fails_closed`, `dcertParserWasm_bad_magic_fails_closed`,
  `dcertParserWasm_reject_fails_closed`).

**External assumptions & scope:**
This module proves canonical binary framing, RFC 3629 UTF-8 validity, arity/tag bounds, and full
structural grammar of `DCERT\x01` certificates inside the abstract fuel-indexed `WasmSemantics`
model, subject to two intentional wire-decoder scope boundaries relative to `dcert_referee.py`:
1. Single-page 32 KiB input buffer cap (`inPtr + len ≤ maxDcertBytes = 32768`; larger certificates
   fail closed with `0` rather than truncating).
2. No separate explicit AST nesting depth cap (`DEFAULT_MAX_DEPTH = 1024`); nesting is implicitly
   bounded only by remaining payload bytes (`≤ 32768`).
SHA-256 digest verification of the 32-byte trailer (at `trailer_offset`), kernel-stage checks
(duplicate `decl_id`, `root_id` existence/kind, `TaintEffect.validate`, μCIC type-checking), and
external WASM engine conformance (e.g. V8) remain host/kernel responsibilities outside this parser.

**Contract:** `Init`-only runtime parser module with zero imports and zero floating-point ops.
-/

namespace Dao.Alignment.Runtime.DcertWasmParser

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

/-! ## 1. Arithmetic, Byte-Mask, and Memory Helpers -/

def maxDcertBytes : Nat := 32768
def outBufMin : Nat := 32768
def outBufMax : Nat := 65496
def minDcertBytes : Nat := 50
def maxArityVal : Nat := 256

private theorem natEqTrueIff {a b : Nat} : natEq a b = true ↔ a = b :=
  ⟨natEqSound, fun h => h ▸ natEqRefl a⟩

private theorem natBltFalseLe {a b : Nat} (h : Nat.blt a b = false) : b ≤ a :=
  natBltFalseIff.mp h

private theorem natBleOfLe {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  (natBleTrueIff a b).mpr h

private theorem natBleFalseLt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases hLt : Nat.blt b a with
  | true => exact natBltTrueIff.mp hLt
  | false =>
    have hLe : a ≤ b := natBltFalseLe hLt
    have hT : Nat.ble a b = true := natBleOfLe hLe
    rw [hT] at h; cases h

private theorem natSubAddCancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => exact Nat.add_zero (a - 0)
  | succ b ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      have h' : b ≤ a' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih h')

private theorem natAddSubCancelLeft (a b : Nat) : a + b - a = b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.sub_zero b
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem natAddSubCancelRight (a b : Nat) : a + b - b = a := by
  rw [Nat.add_comm a b]
  exact natAddSubCancelLeft b a

private theorem natLeOfAddLeAddRight {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem natSubLeLeft (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans (Nat.pred_le (a - b)) ih

private theorem natSubLtOfPos {a b : Nat} (h : b < a) : 0 < a - b := by
  induction b generalizing a with
  | zero => exact h
  | succ b ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.lt_of_succ_lt_succ h)

private theorem natSubSub (a b c : Nat) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.add_succ]
    change Nat.pred (a - b - c) = Nat.pred (a - (b + c))
    exact congrArg Nat.pred ih

private theorem natAddLeOfSubLe {a b c : Nat} (h1 : b ≤ a) (h2 : c ≤ a - b) : b + c ≤ a := by
  have h3 := Nat.add_le_add_right h2 b
  rw [natSubAddCancel h1, Nat.add_comm c b] at h3
  exact h3

private theorem natSubLeSubLeft {a b c : Nat} (h : b ≤ c) : a - c ≤ a - b := by
  induction a generalizing b c with
  | zero =>
    rw [Nat.zero_sub, Nat.zero_sub]
    exact Nat.le_refl 0
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.sub_zero]
      exact natSubLeLeft (a + 1) c
    | succ b' =>
      cases c with
      | zero => cases h
      | succ c' =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.le_of_succ_le_succ h)

private theorem natSubLtSubLeft {a b c : Nat} (h1 : b < c) (h2 : c ≤ a) : a - c < a - b := by
  have hS : b + 1 ≤ c := h1
  have hLe : a - c ≤ a - (b + 1) := natSubLeSubLeft hS
  have hPos : 0 < a - b := natSubLtOfPos (Nat.lt_of_lt_of_le h1 h2)
  have hPred : a - (b + 1) < a - b := by
    change Nat.pred (a - b) < a - b
    cases hX : a - b with
    | zero => rw [hX] at hPos; cases hPos
    | succ k => exact Nat.lt_succ_self k
  exact Nat.lt_of_le_of_lt hLe hPred

private theorem natLtOfLeOfLt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.lt_of_le_of_lt h1 h2

private theorem natLtOfSub {a b c : Nat} (h : b + c ≤ a) : c ≤ a - b := by
  have h1 : b + c - b ≤ a - b := by
    induction b generalizing a with
    | zero =>
      rw [Nat.zero_add] at h
      rw [Nat.zero_add, Nat.sub_zero, Nat.sub_zero]
      exact h
    | succ b ih =>
      cases a with
      | zero => rw [Nat.succ_add] at h; cases h
      | succ a' =>
        rw [Nat.succ_add] at h
        rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.le_of_succ_le_succ h)
  rw [natAddSubCancelLeft] at h1
  exact h1

private theorem natLtPageBytesOfLe65536 {n : Nat} (h : n ≤ 65536) : n < u32Mod :=
  Nat.lt_of_le_of_lt h (natBltTrueIff.mp rfl)

private theorem natLtU32OfLe32768 {n : Nat} (h : n ≤ 32768) : n < u32Mod :=
  natLtPageBytesOfLe65536 (Nat.le_trans h (natBleTrueIff 32768 65536 |>.mp rfl))

private theorem natAdd4LePageBytes {p : Nat} (h : p ≤ 32768) : p + 4 ≤ pageBytes :=
  Nat.le_trans (Nat.add_le_add_right h 4) (natBleTrueIff 32772 pageBytes |>.mp rfl)

private theorem pageBytesLeMemSize {mem : WMem} (hP : 1 ≤ mem.pages) : pageBytes ≤ memByteSize mem := by
  unfold memByteSize
  have h := Nat.mul_le_mul_right pageBytes hP
  rw [Nat.one_mul] at h
  exact h

private theorem i32SubExact {a b : Nat} (ha : a < u32Mod) (hb : b ≤ a) :
    i32Mask (i32Mask a + (u32Mod - i32Mask b)) = a - b := by
  have hbLt : b < u32Mod := Nat.lt_of_le_of_lt hb ha
  rw [i32MaskId ha, i32MaskId hbLt]
  have hSum : a + (u32Mod - b) = u32Mod + (a - b) := by
    have h1 : a + (u32Mod - b) + b = u32Mod + (a - b) + b := by
      rw [Nat.add_assoc a (u32Mod - b) b, natSubAddCancel (Nat.le_of_lt hbLt)]
      rw [Nat.add_assoc u32Mod (a - b) b, natSubAddCancel hb]
      exact Nat.add_comm a u32Mod
    exact Nat.le_antisymm (natLeOfAddLeAddRight (Nat.le_of_eq h1))
      (natLeOfAddLeAddRight (Nat.le_of_eq h1.symm))
  rw [hSum]
  unfold i32Mask
  have hSubLt : a - b < u32Mod := Nat.lt_of_le_of_lt (natSubLeLeft a b) ha
  have hMod : (u32Mod + (a - b)) % u32Mod = (a - b) % u32Mod := by
    have h1 : u32Mod + (a - b) = u32Mod * 1 + (a - b) := by rw [Nat.mul_one]
    rw [h1]
    exact (modMulAddOfLt u32ModPos hSubLt 1).trans (modEqSelfOfLt u32ModPos hSubLt).symm
  rw [hMod]
  exact modEqSelfOfLt u32ModPos hSubLt

private theorem bitAt255Lt8 : ∀ (i : Nat), i < 8 → bitAt 255 i = true
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | k + 8, h => by
    have hF : Nat.blt (k + 8) 8 = true := natBltTrueIff.mpr h
    have hGe : 8 ≤ k + 8 := Nat.le_add_left 8 k
    have hNot : ¬ (k + 8 < 8) := Nat.not_lt.mpr hGe
    exact False.elim (hNot h)

private theorem div2LtOfLtPow2 {i m : Nat} (h : m < pow2 (i + 1)) : m / 2 < pow2 i := by
  have hD := divModDecomp (Nat.zero_lt_succ 1) m
  have h2 : 2 * (m / 2) < 2 * pow2 i := by
    have hLe : 2 * (m / 2) ≤ m := by
      rw [Nat.mul_comm 2 (m / 2)]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm)
    exact Nat.lt_of_le_of_lt hLe h
  cases hLt : Nat.blt (m / 2) (pow2 i) with
  | true => exact natBltTrueIff.mp hLt
  | false =>
    have hGe : pow2 i ≤ m / 2 := natBltFalseIff.mp hLt
    exact False.elim (Nat.not_lt.mpr (Nat.mul_le_mul_left 2 hGe) h2)

private theorem bitAtFalseOfLtPow2 : ∀ (i m : Nat), m < pow2 i → bitAt m i = false
  | 0, m, h => by
    have hm : m = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le m)
    rw [hm]; rfl
  | i + 1, m, h => bitAtFalseOfLtPow2 i (m / 2) (div2LtOfLtPow2 h)

private theorem bitAt255Ge8 {i : Nat} (h : 8 ≤ i) : bitAt 255 i = false :=
  bitAtFalseOfLtPow2 i 255 (Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl : 255 < pow2 8) (pow2Mono h))

private theorem bitAnd32Mask255 (x : Nat) : bitAnd32 x 255 = x % 256 := by
  have h256Lt : x % 256 < u32Mod :=
    Nat.lt_trans (Nat.mod_lt x (Nat.zero_lt_succ 255)) (natBltTrueIff.mp rfl)
  apply bitAtExtensionality 32 _ _ (bitAnd32Lt x 255) h256Lt
  intro i hi
  unfold bitAnd32
  rw [bitAtBitAndN 32 x 255 i hi]
  cases hLt8 : Nat.blt i 8 with
  | true =>
    have hi8 : i < 8 := natBltTrueIff.mp hLt8
    rw [bitAt255Lt8 i hi8, Bool.and_true]
    have hPow8 : pow2 8 = 256 := rfl
    rw [← hPow8]
    exact (bitAtModPow2 8 x i hi8).symm
  | false =>
    have hiGe8 : 8 ≤ i := natBltFalseLe hLt8
    rw [bitAt255Ge8 hiGe8, Bool.and_false]
    have hLtPow : x % 256 < pow2 i :=
      Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.zero_lt_succ 255)) (pow2Mono hiGe8)
    exact (bitAtFalseOfLtPow2 i (x % 256) hLtPow).symm

private theorem loadBytesLE4Mod256 (mem : WMem) (p : Nat) :
    loadBytesLE mem p 4 % 256 = mem.bytes p % 256 := by
  unfold loadBytesLE
  have hPos : 0 < 256 := Nat.zero_lt_succ 255
  have hLt : mem.bytes p % 256 < 256 := Nat.mod_lt _ hPos
  rw [Nat.add_comm]
  exact modMulAddOfLt hPos hLt _

private theorem wShrU32By2 {x : Nat} (hx : x < u32Mod) : wShrU32 x 2 = x / 4 := by
  unfold wShrU32
  rw [i32MaskId hx]
  rfl

/-- Canonical byte reader over linear memory (`mem.bytes p % 256`). -/
def memByte (mem : WMem) (p : Nat) : Nat := mem.bytes p % 256

/-- Extract a contiguous byte slice `[base, base + len)` from linear memory. -/
def memSliceAux (mem : WMem) (base : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => memByte mem base :: memSliceAux mem (base + 1) k

def memSlice (mem : WMem) (base len : Nat) : List Nat :=
  memSliceAux mem base len

private theorem memSliceLength (mem : WMem) : ∀ (base len : Nat), (memSlice mem base len).length = len
  | _, 0 => rfl
  | base, k + 1 => congrArg Nat.succ (memSliceLength mem (base + 1) k)

private theorem memSliceGetOpt (mem : WMem) :
    ∀ (base len i : Nat), i < len → listGetOpt (memSlice mem base len) i = some (memByte mem (base + i))
  | _, 0, _, hi => nomatch hi
  | base, _ + 1, 0, _ => by
    unfold memSlice memSliceAux listGetOpt
    rw [Nat.add_zero]
  | base, k + 1, i + 1, hi => by
    unfold memSlice memSliceAux listGetOpt
    have hIdx : base + (i + 1) = (base + 1) + i := by
      rw [Nat.add_comm i 1, ← Nat.add_assoc]
    rw [hIdx]
    exact memSliceGetOpt mem (base + 1) k i (Nat.lt_of_succ_lt_succ hi)

/-- Byte-oracle adapter for a `List Nat` byte slice. -/
def listByte (bs : List Nat) (i : Nat) : Nat :=
  match listGetOpt bs i with
  | some b => b % 256
  | none => 0

private theorem listByteMemSlice {mem : WMem} {base len p : Nat}
    (hGe : base ≤ p) (hLt : p < base + len) :
    listByte (memSlice mem base len) (p - base) = memByte mem p := by
  have hi : p - base < len := by
    have hAdd : p - base + base < len + base := by
      rw [natSubAddCancel hGe, Nat.add_comm len base]; exact hLt
    cases hB : Nat.blt (p - base) len with
    | true => exact natBltTrueIff.mp hB
    | false =>
      have hGeL : len ≤ p - base := natBltFalseLe hB
      have hGeA : len + base ≤ p - base + base := Nat.add_le_add_right hGeL base
      exact False.elim (Nat.not_lt.mpr hGeA hAdd)
  unfold listByte
  rw [memSliceGetOpt mem base len (p - base) hi]
  dsimp only
  have hP : base + (p - base) = p := by
    rw [Nat.add_comm]; exact natSubAddCancel hGe
  rw [hP]
  exact modEqSelfOfLt (Nat.zero_lt_succ 255) (Nat.mod_lt _ (Nat.zero_lt_succ 255))

/-- Read a 32-bit little-endian unsigned integer from byte oracle `rd` at offset `p`. -/
def readU32Oracle (rd : Nat → Nat) (p : Nat) : Nat :=
  rd p + 256 * (rd (p + 1) + 256 * (rd (p + 2) + 256 * rd (p + 3)))

private theorem loadBytesLE4EqOracle (mem : WMem) (p : Nat) :
    loadBytesLE mem p 4 = readU32Oracle (memByte mem) p := by
  change mem.bytes p % 256 + 256 * (mem.bytes (p + 1) % 256 +
      256 * (mem.bytes (p + 1 + 1) % 256 + 256 * (mem.bytes (p + 1 + 1 + 1) % 256 + 256 * 0))) =
    mem.bytes p % 256 + 256 * (mem.bytes (p + 1) % 256 +
      256 * (mem.bytes (p + 2) % 256 + 256 * (mem.bytes (p + 3) % 256)))
  rw [Nat.mul_zero, Nat.add_zero]
  rfl

/-- Memory range preservation: bytes in `[lo, hi)` are identical between `m1` and `m2`. -/
def memPreservesRange (m1 m2 : WMem) (lo hi : Nat) : Prop :=
  ∀ addr, lo ≤ addr → addr < hi → m2.bytes addr = m1.bytes addr

/-! ## 2. Pure Canonical `DCERT\x01` Binary Specification -/

/-- Decoded structural summary of a canonical `DCERT\x01` certificate. -/
structure DcertSummary where
  version : Nat
  rootId : Nat
  declCount : Nat
  payloadBytes : Nat
  trailerOffset : Nat
  defCount : Nat
  thmCount : Nat
  indCount : Nat
  offerCount : Nat
  readingCount : Nat

/-- Check whether byte `b` is a valid UTF-8 continuation byte (`0x80..0xBF`). -/
def isUtf8Cont (b : Nat) : Bool :=
  Nat.ble 128 b && Nat.ble b 191

def isUtf8Seq3Ok (b0 b1 b2 : Nat) : Bool :=
  (cond (natEq b0 224) (Nat.ble 160 b1 && Nat.ble b1 191) <|
   cond (natEq b0 237) (Nat.ble 128 b1 && Nat.ble b1 159)
     (isUtf8Cont b1)) && isUtf8Cont b2

def isUtf8Seq4Ok (b0 b1 b2 b3 : Nat) : Bool :=
  (cond (natEq b0 240) (Nat.ble 144 b1 && Nat.ble b1 191) <|
   cond (natEq b0 244) (Nat.ble 128 b1 && Nat.ble b1 143)
     (isUtf8Cont b1)) && isUtf8Cont b2 && isUtf8Cont b3

/-- Pure RFC 3629 UTF-8 loop over `[p, strEnd)` driven by remaining-bytes fuel `rem`. -/
def skipUtf8Loop (rd : Nat → Nat) (strEnd : Nat) : Nat → Nat → Option Nat
  | 0, p => cond (natEq p strEnd) (some p) none
  | rem + 1, p =>
    cond (natEq p strEnd) (some p) <|
      let b0 := rd p
      cond (Nat.blt b0 128) (skipUtf8Loop rd strEnd rem (p + 1)) <|
      cond (Nat.ble 194 b0 && Nat.ble b0 223)
        (cond (Nat.ble 2 (strEnd - p))
          (cond (isUtf8Cont (rd (p + 1)))
            (skipUtf8Loop rd strEnd rem (p + 2))
            none)
          none) <|
      cond (Nat.ble 224 b0 && Nat.ble b0 239)
        (cond (Nat.ble 3 (strEnd - p))
          (cond (isUtf8Seq3Ok b0 (rd (p + 1)) (rd (p + 2)))
            (skipUtf8Loop rd strEnd rem (p + 3))
            none)
          none) <|
      cond (Nat.ble 240 b0 && Nat.ble b0 244)
        (cond (Nat.ble 4 (strEnd - p))
          (cond (isUtf8Seq4Ok b0 (rd (p + 1)) (rd (p + 2)) (rd (p + 3)))
            (skipUtf8Loop rd strEnd rem (p + 4))
            none)
          none)
      none

def skipStrOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (cond (Nat.ble 4 (endPos - pos))
      (let slen := readU32Oracle rd pos
       let p := pos + 4
       cond (Nat.ble slen (endPos - p))
         (skipUtf8Loop rd (p + slen) slen p)
         none)
      none)
    none

/-- Pure strictly-ascending `TaintSet` loop after reading the first element `prev`. -/
def skipTaintSetLoop (rd : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, p => some p
  | left + 1, prev, p =>
    let cur := readU32Oracle rd p
    cond (Nat.blt prev cur)
      (skipTaintSetLoop rd left cur (p + 4))
      none

def skipTaintSetOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (cond (Nat.ble 4 (endPos - pos))
      (let cnt := readU32Oracle rd pos
       let p := pos + 4
       cond (Nat.ble cnt ((endPos - p) / 4))
         (match cnt with
          | 0 => some p
          | k + 1 => skipTaintSetLoop rd k (readU32Oracle rd p) (p + 4))
         none)
      none)
    none

def skipTaintOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (cond (Nat.ble 1 (endPos - pos))
      (let s := rd pos
       cond (Nat.ble 1 s && Nat.ble s 4)
         (match skipTaintSetOracle rd (pos + 1) endPos with
          | none => none
          | some p1 => skipTaintSetOracle rd p1 endPos)
         none)
      none)
    none

/-- Pure Polish-prefix `Level` validation loop with explicit `pending` counter. -/
def skipLevelLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, p, 0 => some p
  | 0, _, _ + 1 => none
  | fuel + 1, p, pending + 1 =>
    cond (Nat.blt p endPos)
      (let tag := rd p
       let p1 := p + 1
       match tag with
       | 0 =>
         cond (Nat.ble pending (endPos - p1))
           (skipLevelLoop rd endPos fuel p1 pending) none
       | 1 =>
         cond (Nat.ble (pending + 1) (endPos - p1))
           (skipLevelLoop rd endPos fuel p1 (pending + 1)) none
       | 2 =>
         cond (Nat.ble (pending + 2) (endPos - p1))
           (skipLevelLoop rd endPos fuel p1 (pending + 2)) none
       | 3 =>
         cond (Nat.ble (pending + 2) (endPos - p1))
           (skipLevelLoop rd endPos fuel p1 (pending + 2)) none
       | 4 =>
         cond (Nat.ble 4 (endPos - p1))
           (let p2 := p1 + 4
            cond (Nat.ble pending (endPos - p2))
              (skipLevelLoop rd endPos fuel p2 pending) none)
           none
       | _ => none)
      none

def skipLevelOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (skipLevelLoop rd endPos (endPos - pos) pos 1)
    none

def skipConstraintsLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, 0, p => some p
  | 0, _ + 1, _ => none
  | fuel + 1, left + 1, p =>
    cond (Nat.ble 4 (endPos - p))
      (match skipLevelOracle rd (p + 4) endPos with
       | none => none
       | some p' => skipConstraintsLoop rd endPos fuel left p')
      none

def skipConstraintsOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (cond (Nat.ble 4 (endPos - pos))
      (let n := readU32Oracle rd pos
       let p := pos + 4
       skipConstraintsLoop rd endPos (endPos - p) n p)
      none)
    none

def skipLevelListLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, 0, p => some p
  | 0, _ + 1, _ => none
  | fuel + 1, left + 1, p =>
    match skipLevelOracle rd p endPos with
    | none => none
    | some p' => skipLevelListLoop rd endPos fuel left p'

def skipTaintListLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, 0, p => some p
  | 0, _ + 1, _ => none
  | fuel + 1, left + 1, p =>
    match skipTaintOracle rd p endPos with
    | none => none
    | some p' => skipTaintListLoop rd endPos fuel left p'

/-- Pure Polish-prefix `Term` validation loop with explicit `pending` counter. -/
def skipTermLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, p, 0 => some p
  | 0, _, _ + 1 => none
  | fuel + 1, p, pending + 1 =>
    cond (Nat.blt p endPos)
      (let tag := rd p
       let p1 := p + 1
       match tag with
       | 0 =>
         match skipLevelOracle rd p1 endPos with
         | none => none
         | some p2 =>
           cond (Nat.ble pending (endPos - p2))
             (skipTermLoop rd endPos fuel p2 pending) none
       | 1 =>
         cond (Nat.ble 4 (endPos - p1))
           (let p2 := p1 + 4
            cond (Nat.ble pending (endPos - p2))
              (skipTermLoop rd endPos fuel p2 pending) none)
           none
       | 2 =>
         cond (Nat.ble 8 (endPos - p1))
           (let lvlCnt := readU32Oracle rd (p1 + 4)
            let p2 := p1 + 8
            match skipLevelListLoop rd endPos (endPos - p2) lvlCnt p2 with
            | none => none
            | some p3 =>
              cond (Nat.ble 4 (endPos - p3))
                (let effCnt := readU32Oracle rd p3
                 let p4 := p3 + 4
                 match skipTaintListLoop rd endPos (endPos - p4) effCnt p4 with
                 | none => none
                 | some p5 =>
                   cond (Nat.ble pending (endPos - p5))
                     (skipTermLoop rd endPos fuel p5 pending) none)
                none)
           none
       | 3 =>
         cond (Nat.blt p1 endPos)
           (cond (Nat.ble (rd p1) 7)
             (match skipTaintOracle rd (p1 + 1) endPos with
              | none => none
              | some p2 =>
                match skipTaintOracle rd p2 endPos with
                | none => none
                | some p3 =>
                  cond (Nat.ble (pending + 2) (endPos - p3))
                    (skipTermLoop rd endPos fuel p3 (pending + 2)) none)
             none)
           none
       | 4 =>
         cond (Nat.blt p1 endPos)
           (cond (Nat.ble (rd p1) 7)
             (match skipTaintOracle rd (p1 + 1) endPos with
              | none => none
              | some p2 =>
                match skipTaintOracle rd p2 endPos with
                | none => none
                | some p3 =>
                  cond (Nat.ble (pending + 2) (endPos - p3))
                    (skipTermLoop rd endPos fuel p3 (pending + 2)) none)
             none)
           none
       | 5 =>
         cond (Nat.ble (pending + 2) (endPos - p1))
           (skipTermLoop rd endPos fuel p1 (pending + 2)) none
       | 6 =>
         cond (Nat.ble (pending + 3) (endPos - p1))
           (skipTermLoop rd endPos fuel p1 (pending + 3)) none
       | _ => none)
      none

def skipTermOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (skipTermLoop rd endPos (endPos - pos) pos 1)
    none

def skipBoolOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.blt pos endPos)
    (cond (Nat.ble (rd pos) 1) (some (pos + 1)) none)
    none

def skipArityOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble 4 (endPos - pos))
    (cond (Nat.ble (readU32Oracle rd pos) maxArityVal) (some (pos + 4)) none)
    none

def skipCtorsLoop (rd : Nat → Nat) (endPos : Nat) : Nat → Nat → Nat → Option Nat
  | _, 0, p => some p
  | 0, _ + 1, _ => none
  | fuel + 1, left + 1, p =>
    cond (Nat.ble 4 (endPos - p))
      (match skipStrOracle rd (p + 4) endPos with
       | none => none
       | some p1 =>
         match skipTermOracle rd p1 endPos with
         | none => none
         | some p2 => skipCtorsLoop rd endPos fuel left p2)
      none

def skipDeclOracle (rd : Nat → Nat) (pos endPos : Nat) : Option Nat :=
  cond (Nat.ble pos endPos && Nat.ble endPos maxDcertBytes)
    (cond (Nat.blt pos endPos)
      (let tag := rd pos
       let p0 := pos + 1
       cond (Nat.ble 1 tag && Nat.ble tag 5)
         (cond (Nat.ble 4 (endPos - p0))
           (match skipStrOracle rd (p0 + 4) endPos with
            | none => none
            | some p1 =>
              match tag with
              | 4 =>
                match skipStrOracle rd p1 endPos with
                | none => none
                | some p2 => skipBoolOracle rd p2 endPos
              | 5 => skipStrOracle rd p1 endPos
              | _ =>
                match skipArityOracle rd p1 endPos with
                | none => none
                | some p2 =>
                  match skipArityOracle rd p2 endPos with
                  | none => none
                  | some p3 =>
                    match skipTaintOracle rd p3 endPos with
                    | none => none
                    | some p4 =>
                      match tag with
                      | 1 =>
                        match skipBoolOracle rd p4 endPos with
                        | none => none
                        | some p5 =>
                          match skipBoolOracle rd p5 endPos with
                          | none => none
                          | some p6 =>
                            match skipConstraintsOracle rd p6 endPos with
                            | none => none
                            | some p7 =>
                              match skipTermOracle rd p7 endPos with
                              | none => none
                              | some p8 => skipTermOracle rd p8 endPos
                      | 2 =>
                        match skipBoolOracle rd p4 endPos with
                        | none => none
                        | some p5 =>
                          match skipConstraintsOracle rd p5 endPos with
                          | none => none
                          | some p6 =>
                            match skipTermOracle rd p6 endPos with
                            | none => none
                            | some p7 => skipTermOracle rd p7 endPos
                      | _ =>
                        -- tag == 3 (Inductive)
                        match skipArityOracle rd p4 endPos with
                        | none => none
                        | some p5 =>
                          cond (Nat.ble 8 (endPos - p5))
                            (match skipStrOracle rd (p5 + 8) endPos with
                             | none => none
                             | some p6 =>
                               match skipConstraintsOracle rd p6 endPos with
                               | none => none
                               | some p7 =>
                                 match skipTermOracle rd p7 endPos with
                                 | none => none
                                 | some p8 =>
                                   cond (Nat.ble 4 (endPos - p8))
                                     (let ctorCnt := readU32Oracle rd p8
                                      cond (Nat.ble ctorCnt maxArityVal)
                                        (skipCtorsLoop rd endPos (endPos - (p8 + 4)) ctorCnt (p8 + 4))
                                        none)
                                     none)
                            none)
           none)
         none)
      none)
    none

/-- Tally counts for all five `DCERT\x01` declaration kinds. -/
structure DeclTallies where
  defs : Nat
  thms : Nat
  inds : Nat
  offers : Nat
  readings : Nat

def bumpTally (tag : Nat) (t : DeclTallies) : DeclTallies :=
  match tag with
  | 1 => { t with defs := t.defs + 1 }
  | 2 => { t with thms := t.thms + 1 }
  | 3 => { t with inds := t.inds + 1 }
  | 4 => { t with offers := t.offers + 1 }
  | 5 => { t with readings := t.readings + 1 }
  | _ => t

def parseDeclsLoop (rd : Nat → Nat) (payloadEnd : Nat) :
    Nat → Nat → Nat → DeclTallies → Option (Nat × DeclTallies)
  | _, 0, p, acc => some (p, acc)
  | 0, _ + 1, _, _ => none
  | fuel + 1, left + 1, p, acc =>
    cond (Nat.blt p payloadEnd)
      (let tag := rd p
       match skipDeclOracle rd p payloadEnd with
       | none => none
       | some p' => parseDeclsLoop rd payloadEnd fuel left p' (bumpTally tag acc))
      none

def magicOkOracle (rd : Nat → Nat) (base : Nat) : Bool :=
  natEq (rd base) 68 &&
  natEq (rd (base + 1)) 67 &&
  natEq (rd (base + 2)) 69 &&
  natEq (rd (base + 3)) 82 &&
  natEq (rd (base + 4)) 84 &&
  natEq (rd (base + 5)) 1

def parseDcertOracle (rd : Nat → Nat) (inPtr len : Nat) : Option DcertSummary :=
  cond (Nat.ble inPtr maxDcertBytes && Nat.ble len maxDcertBytes &&
        Nat.ble (inPtr + len) maxDcertBytes && Nat.ble minDcertBytes len)
    (cond (magicOkOracle rd inPtr)
      (let ver := readU32Oracle rd (inPtr + 6)
       cond (natEq ver 1)
         (let rootId := readU32Oracle rd (inPtr + 10)
          let declCount := readU32Oracle rd (inPtr + 14)
          let payloadBytes := len - 32
          let payloadEnd := inPtr + payloadBytes
          let startPos := inPtr + 18
          match parseDeclsLoop rd payloadEnd (payloadEnd - startPos) declCount startPos
              { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 } with
          | none => none
          | some (endCursor, acc) =>
            cond (natEq endCursor payloadEnd)
              (some {
                version := ver
                rootId := rootId
                declCount := declCount
                payloadBytes := payloadBytes
                trailerOffset := payloadEnd
                defCount := acc.defs
                thmCount := acc.thms
                indCount := acc.inds
                offerCount := acc.offers
                readingCount := acc.readings
              })
              none)
         none)
      none)
    none

/-- Pure byte-list `DCERT\x01` specification (independent of memory offset). -/
def parseDcertSpec (bs : List Nat) : Option DcertSummary :=
  parseDcertOracle (listByte bs) 0 bs.length

/-- Output buffer predicate: `mem` holds the 10-word summary record at `outPtr + 0..36`,
    where word 4 (`trailer_offset`) is `inPtr + s.payloadBytes`. -/
def memHasDcertSummary (mem : WMem) (outPtr inPtr : Nat) (s : DcertSummary) : Prop :=
  loadU32LE mem (outPtr + 0) = some s.version ∧
  loadU32LE mem (outPtr + 4) = some s.rootId ∧
  loadU32LE mem (outPtr + 8) = some s.declCount ∧
  loadU32LE mem (outPtr + 12) = some s.payloadBytes ∧
  loadU32LE mem (outPtr + 16) = some (inPtr + s.payloadBytes) ∧
  loadU32LE mem (outPtr + 20) = some s.defCount ∧
  loadU32LE mem (outPtr + 24) = some s.thmCount ∧
  loadU32LE mem (outPtr + 28) = some s.indCount ∧
  loadU32LE mem (outPtr + 32) = some s.offerCount ∧
  loadU32LE mem (outPtr + 36) = some s.readingCount

/-! ## 3. Shift-Invariance and Monotonicity of Pure Specification -/

private theorem skipUtf8LoopShift (rd1 rd2 : Nat → Nat) (base strEnd : Nat)
    (hBase : base ≤ strEnd)
    (hEq : ∀ p, base ≤ p → p < strEnd → rd1 p = rd2 (p - base)) :
    ∀ (rem p : Nat), base ≤ p → p ≤ strEnd →
      skipUtf8Loop rd1 strEnd rem p =
        match skipUtf8Loop rd2 (strEnd - base) rem (p - base) with
        | none => none
        | some q => some (base + q)
  | 0, p, hGe, hLe => by
    unfold skipUtf8Loop
    have hEqP : natEq p strEnd = natEq (p - base) (strEnd - base) := by
      cases h1 : natEq p strEnd with
      | true =>
        have hp : p = strEnd := natEqTrueIff.mp h1
        rw [hp]; exact (natEqRefl _).symm
      | false =>
        have hne : p ≠ strEnd := natEqFalseIff.mp h1
        symm; apply natEqFalseIff.mpr; intro hSub
        have hA : p - base + base = strEnd - base + base := congrArg (· + base) hSub
        rw [natSubAddCancel hGe, natSubAddCancel hBase] at hA
        exact hne hA
    rw [hEqP]
    cases h1 : natEq (p - base) (strEnd - base) with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [Nat.add_comm base (p - base), natSubAddCancel hGe]
  | rem + 1, p, hGe, hLe => by
    unfold skipUtf8Loop
    have hEqP : natEq p strEnd = natEq (p - base) (strEnd - base) := by
      cases h1 : natEq p strEnd with
      | true =>
        have hp : p = strEnd := natEqTrueIff.mp h1
        rw [hp]; exact (natEqRefl _).symm
      | false =>
        have hne : p ≠ strEnd := natEqFalseIff.mp h1
        symm; apply natEqFalseIff.mpr; intro hSub
        have hA : p - base + base = strEnd - base + base := congrArg (· + base) hSub
        rw [natSubAddCancel hGe, natSubAddCancel hBase] at hA
        exact hne hA
    rw [hEqP]
    cases hDone : natEq (p - base) (strEnd - base) with
    | true =>
      dsimp only [cond]
      rw [Nat.add_comm base (p - base), natSubAddCancel hGe]
    | false =>
      dsimp only [cond]
      have hNe : p ≠ strEnd := by
        intro h; apply natEqFalseIff.mp hDone; rw [h]
      have hLt : p < strEnd := by
        cases Nat.eq_or_lt_of_le hLe with
        | inl he => exact False.elim (hNe he)
        | inr hlt => exact hlt
      have hSubEq : strEnd - p = (strEnd - base) - (p - base) := by
        have hB : (strEnd - p) + (p - base) + base = (strEnd - base) + base := by
          rw [Nat.add_assoc, natSubAddCancel hGe, natSubAddCancel hLe, natSubAddCancel hBase]
        have hC : (strEnd - p) + (p - base) = strEnd - base :=
          Nat.le_antisymm (natLeOfAddLeAddRight (Nat.le_of_eq hB)) (natLeOfAddLeAddRight (Nat.le_of_eq hB.symm))
        rw [← hC, natAddSubCancelRight]
      have hB0 : rd1 p = rd2 (p - base) := hEq p hGe hLt
      have hStep : ∀ k, p + k - base = p - base + k := fun k => by
        have h1 : p - base + k + base = p + k := by
          rw [Nat.add_assoc, Nat.add_comm k base, ← Nat.add_assoc, natSubAddCancel hGe]
        rw [← h1, natAddSubCancelRight]
      rw [hB0, hSubEq]
      cases Nat.blt (rd2 (p - base)) 128 with
      | true =>
        dsimp only [cond]
        rw [← hStep 1]
        exact skipUtf8LoopShift rd1 rd2 base strEnd hBase hEq rem (p + 1)
          (Nat.le_trans hGe (Nat.le_succ p)) hLt
      | false =>
        dsimp only [cond]
        cases Nat.ble 194 (rd2 (p - base)) && Nat.ble (rd2 (p - base)) 223 with
        | true =>
          dsimp only [cond]
          cases hR2 : Nat.ble 2 (strEnd - base - (p - base)) with
          | false => rfl
          | true =>
            dsimp only [cond]
            have h2Le : p + 2 ≤ strEnd := natAddLeOfSubLe hLe (hSubEq.symm ▸ (natBleTrueIff 2 _).mp hR2)
            have h1Lt : p + 1 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 1)) h2Le
            rw [hEq (p + 1) (Nat.le_trans hGe (Nat.le_succ p)) h1Lt, hStep 1]
            cases isUtf8Cont (rd2 (p - base + 1)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              rw [← hStep 2]
              exact skipUtf8LoopShift rd1 rd2 base strEnd hBase hEq rem (p + 2)
                (Nat.le_trans hGe (Nat.le_add_right p 2)) h2Le
        | false =>
          dsimp only [cond]
          cases Nat.ble 224 (rd2 (p - base)) && Nat.ble (rd2 (p - base)) 239 with
          | true =>
            dsimp only [cond]
            cases hR3 : Nat.ble 3 (strEnd - base - (p - base)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              have h3Le : p + 3 ≤ strEnd := natAddLeOfSubLe hLe (hSubEq.symm ▸ (natBleTrueIff 3 _).mp hR3)
              have h1Lt : p + 1 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (p + 1))) h3Le
              have h2Lt : p + 2 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 2)) h3Le
              rw [hEq (p + 1) (Nat.le_trans hGe (Nat.le_add_right p 1)) h1Lt,
                  hEq (p + 2) (Nat.le_trans hGe (Nat.le_add_right p 2)) h2Lt,
                  hStep 1, hStep 2]
              cases isUtf8Seq3Ok (rd2 (p - base)) (rd2 (p - base + 1)) (rd2 (p - base + 2)) with
              | false => rfl
              | true =>
                dsimp only [cond]
                rw [← hStep 3]
                exact skipUtf8LoopShift rd1 rd2 base strEnd hBase hEq rem (p + 3)
                  (Nat.le_trans hGe (Nat.le_add_right p 3)) h3Le
          | false =>
            dsimp only [cond]
            cases Nat.ble 240 (rd2 (p - base)) && Nat.ble (rd2 (p - base)) 244 with
            | false => rfl
            | true =>
              dsimp only [cond]
              cases hR4 : Nat.ble 4 (strEnd - base - (p - base)) with
              | false => rfl
              | true =>
                dsimp only [cond]
                have h4Le : p + 4 ≤ strEnd := natAddLeOfSubLe hLe (hSubEq.symm ▸ (natBleTrueIff 4 _).mp hR4)
                have h1Lt : p + 1 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (p + 1)))) h4Le
                have h2Lt : p + 2 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (p + 2))) h4Le
                have h3Lt : p + 3 < strEnd := Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 3)) h4Le
                rw [hEq (p + 1) (Nat.le_trans hGe (Nat.le_add_right p 1)) h1Lt,
                    hEq (p + 2) (Nat.le_trans hGe (Nat.le_add_right p 2)) h2Lt,
                    hEq (p + 3) (Nat.le_trans hGe (Nat.le_add_right p 3)) h3Lt,
                    hStep 1, hStep 2, hStep 3]
                cases isUtf8Seq4Ok (rd2 (p - base)) (rd2 (p - base + 1)) (rd2 (p - base + 2)) (rd2 (p - base + 3)) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  rw [← hStep 4]
                  exact skipUtf8LoopShift rd1 rd2 base strEnd hBase hEq rem (p + 4)
                    (Nat.le_trans hGe (Nat.le_add_right p 4)) h4Le

private theorem readU32OracleShift (rd1 rd2 : Nat → Nat) (base endPos p : Nat)
    (hGe : base ≤ p) (hLe : p + 4 ≤ endPos)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    readU32Oracle rd1 p = readU32Oracle rd2 (p - base) := by
  have hStep : ∀ k, p + k - base = p - base + k := fun k => by
    have h1 : p - base + k + base = p + k := by
      rw [Nat.add_assoc, Nat.add_comm k base, ← Nat.add_assoc, natSubAddCancel hGe]
    rw [← h1, natAddSubCancelRight]
  have h0 : p < endPos := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) hLe
  have h1 : p + 1 < endPos := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (p + 1)))) hLe
  have h2 : p + 2 < endPos := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (p + 2))) hLe
  have h3 : p + 3 < endPos := Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 3)) hLe
  unfold readU32Oracle
  rw [hEq p hGe h0,
      hEq (p + 1) (Nat.le_trans hGe (Nat.le_add_right p 1)) h1,
      hEq (p + 2) (Nat.le_trans hGe (Nat.le_add_right p 2)) h2,
      hEq (p + 3) (Nat.le_trans hGe (Nat.le_add_right p 3)) h3,
      hStep 1, hStep 2, hStep 3]

/-! ### Strict Progress Bounds for Pure Parsers (ensuring linear fuel sufficiency) -/

private theorem skipUtf8LoopRange (rd : Nat → Nat) (strEnd : Nat) :
    ∀ (rem p q : Nat), p ≤ strEnd → skipUtf8Loop rd strEnd rem p = some q → p ≤ q ∧ q = strEnd
  | 0, p, q, _, h => by
    unfold skipUtf8Loop at h
    cases hEq : natEq p strEnd with
    | false => rw [hEq] at h; cases h
    | true =>
      rw [hEq] at h; dsimp only [cond] at h
      injection h with hq; subst hq
      exact ⟨Nat.le_refl _, natEqTrueIff.mp hEq⟩
  | rem + 1, p, q, hLe, h => by
    unfold skipUtf8Loop at h
    cases hEq : natEq p strEnd with
    | true =>
      rw [hEq] at h; dsimp only [cond] at h
      injection h with hq; subst hq
      exact ⟨Nat.le_refl _, natEqTrueIff.mp hEq⟩
    | false =>
      rw [hEq] at h; dsimp only [cond] at h
      have hLt : p < strEnd := by
        cases Nat.eq_or_lt_of_le hLe with
        | inl he => exact False.elim (natEqFalseIff.mp hEq he)
        | inr hlt => exact hlt
      cases h1 : Nat.blt (rd p) 128 with
      | true =>
        rw [h1] at h; dsimp only [cond] at h
        have ⟨hPq, hQ⟩ := skipUtf8LoopRange rd strEnd rem (p + 1) q hLt h
        exact ⟨Nat.le_trans (Nat.le_succ p) hPq, hQ⟩
      | false =>
        rw [h1] at h; dsimp only [cond] at h
        cases h2 : Nat.ble 194 (rd p) && Nat.ble (rd p) 223 with
        | true =>
          rw [h2] at h; dsimp only [cond] at h
          cases hR2 : Nat.ble 2 (strEnd - p) with
          | false => rw [hR2] at h; cases h
          | true =>
            rw [hR2] at h; dsimp only [cond] at h
            cases hC1 : isUtf8Cont (rd (p + 1)) with
            | false => rw [hC1] at h; cases h
            | true =>
              rw [hC1] at h; dsimp only [cond] at h
              have h2Le : p + 2 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 2 _).mp hR2)
              have ⟨hPq, hQ⟩ := skipUtf8LoopRange rd strEnd rem (p + 2) q h2Le h
              exact ⟨Nat.le_trans (Nat.le_add_right p 2) hPq, hQ⟩
        | false =>
          rw [h2] at h; dsimp only [cond] at h
          cases h3 : Nat.ble 224 (rd p) && Nat.ble (rd p) 239 with
          | true =>
            rw [h3] at h; dsimp only [cond] at h
            cases hR3 : Nat.ble 3 (strEnd - p) with
            | false => rw [hR3] at h; cases h
            | true =>
              rw [hR3] at h; dsimp only [cond] at h
              cases hOk3 : isUtf8Seq3Ok (rd p) (rd (p + 1)) (rd (p + 2)) with
              | false => rw [hOk3] at h; cases h
              | true =>
                rw [hOk3] at h; dsimp only [cond] at h
                have h3Le : p + 3 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 3 _).mp hR3)
                have ⟨hPq, hQ⟩ := skipUtf8LoopRange rd strEnd rem (p + 3) q h3Le h
                exact ⟨Nat.le_trans (Nat.le_add_right p 3) hPq, hQ⟩
          | false =>
            rw [h3] at h; dsimp only [cond] at h
            cases h4 : Nat.ble 240 (rd p) && Nat.ble (rd p) 244 with
            | false => rw [h4] at h; cases h
            | true =>
              rw [h4] at h; dsimp only [cond] at h
              cases hR4 : Nat.ble 4 (strEnd - p) with
              | false => rw [hR4] at h; cases h
              | true =>
                rw [hR4] at h; dsimp only [cond] at h
                cases hOk4 : isUtf8Seq4Ok (rd p) (rd (p + 1)) (rd (p + 2)) (rd (p + 3)) with
                | false => rw [hOk4] at h; cases h
                | true =>
                  rw [hOk4] at h; dsimp only [cond] at h
                  have h4Le : p + 4 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 4 _).mp hR4)
                  have ⟨hPq, hQ⟩ := skipUtf8LoopRange rd strEnd rem (p + 4) q h4Le h
                  exact ⟨Nat.le_trans (Nat.le_add_right p 4) hPq, hQ⟩

private theorem skipStrOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipStrOracle rd pos endPos = some q) : pos + 4 ≤ q ∧ q ≤ endPos := by
  unfold skipStrOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (by cases h1 : Nat.ble pos endPos with | true => rfl | false => rw [h1] at hB; cases hB)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false => rw [h4] at h; cases h
    | true =>
      rw [h4] at h; dsimp only [cond] at h
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      cases hS : Nat.ble (readU32Oracle rd pos) (endPos - (pos + 4)) with
      | false => rw [hS] at h; cases h
      | true =>
        rw [hS] at h; dsimp only [cond] at h
        have hEnd : pos + 4 + readU32Oracle rd pos ≤ endPos :=
          natAddLeOfSubLe hP4 ((natBleTrueIff _ _).mp hS)
        have ⟨hLo, hEq⟩ := skipUtf8LoopRange rd (pos + 4 + readU32Oracle rd pos)
          (readU32Oracle rd pos) (pos + 4) q (Nat.le_add_right _ _) h
        exact ⟨hLo, hEq ▸ hEnd⟩

private theorem skipTaintSetLoopEq (rd : Nat → Nat) :
    ∀ (left prev p q : Nat), skipTaintSetLoop rd left prev p = some q → q = p + 4 * left
  | 0, _, p, q, h => by
    unfold skipTaintSetLoop at h
    injection h with hq; rw [← hq, Nat.mul_zero, Nat.add_zero]
  | left + 1, prev, p, q, h => by
    unfold skipTaintSetLoop at h
    dsimp only at h
    cases hLt : Nat.blt prev (readU32Oracle rd p) with
    | false => rw [hLt] at h; cases h
    | true =>
      rw [hLt] at h; dsimp only [cond] at h
      have ih := skipTaintSetLoopEq rd left (readU32Oracle rd p) (p + 4) q h
      rw [ih, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * left)]

private theorem mul4LeOfLeDiv4 {cnt rem : Nat} (h : cnt ≤ rem / 4) : 4 * cnt ≤ rem := by
  have hD := divModDecomp (Nat.zero_lt_succ 3) rem
  have h1 := Nat.mul_le_mul_left 4 h
  rw [Nat.mul_comm 4 (rem / 4)] at h1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm))

private theorem skipTaintSetOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipTaintSetOracle rd pos endPos = some q) : pos + 4 ≤ q ∧ q ≤ endPos := by
  unfold skipTaintSetOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (by cases h1 : Nat.ble pos endPos with | true => rfl | false => rw [h1] at hB; cases hB)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false => rw [h4] at h; cases h
    | true =>
      rw [h4] at h; dsimp only [cond] at h
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      cases hC : Nat.ble (readU32Oracle rd pos) ((endPos - (pos + 4)) / 4) with
      | false => rw [hC] at h; cases h
      | true =>
        rw [hC] at h; dsimp only [cond] at h
        have hMul : 4 * readU32Oracle rd pos ≤ endPos - (pos + 4) :=
          mul4LeOfLeDiv4 ((natBleTrueIff _ _).mp hC)
        cases hCnt : readU32Oracle rd pos with
        | zero =>
          rw [hCnt] at h; dsimp only at h
          injection h with hq; subst hq
          exact ⟨Nat.le_refl _, hP4⟩
        | succ k =>
          rw [hCnt] at h hMul; dsimp only at h
          have hEq := skipTaintSetLoopEq rd k (readU32Oracle rd (pos + 4)) (pos + 4 + 4) q h
          rw [hEq]
          have h4k : pos + 4 + 4 + 4 * k = pos + 4 + 4 * (k + 1) := by
            rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * k)]
          rw [h4k]
          exact ⟨Nat.le_add_right _ _, natAddLeOfSubLe hP4 hMul⟩

private theorem skipTaintOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipTaintOracle rd pos endPos = some q) : pos + 9 ≤ q ∧ q ≤ endPos := by
  unfold skipTaintOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    cases h1 : Nat.ble 1 (endPos - pos) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; dsimp only [cond] at h
      cases hS : Nat.ble 1 (rd pos) && Nat.ble (rd pos) 4 with
      | false => rw [hS] at h; cases h
      | true =>
        rw [hS] at h; dsimp only [cond] at h
        cases hO1 : skipTaintSetOracle rd (pos + 1) endPos with
        | none => rw [hO1] at h; cases h
        | some p1 =>
          rw [hO1] at h; dsimp only at h
          have ⟨hLo1, _⟩ := skipTaintSetOracleProgress hO1
          have ⟨hLo2, hHi2⟩ := skipTaintSetOracleProgress h
          have hSum : pos + 9 ≤ p1 + 4 := by
            have hA : pos + 1 + 4 + 4 ≤ p1 + 4 := Nat.add_le_add_right hLo1 4
            exact hA
          exact ⟨Nat.le_trans hSum hLo2, hHi2⟩

private theorem skipLevelLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel p pending q : Nat), p ≤ endPos →
      skipLevelLoop rd endPos fuel p pending = some q → p + pending ≤ q ∧ q ≤ endPos
  | _, p, 0, q, hLe, h => by
    unfold skipLevelLoop at h
    injection h with hq; subst hq
    exact ⟨Nat.le_refl _, hLe⟩
  | 0, _, _ + 1, _, _, h => by cases h
  | fuel + 1, p, pending + 1, q, hLe, h => by
    unfold skipLevelLoop at h
    cases hLtB : Nat.blt p endPos with
    | false => rw [hLtB] at h; cases h
    | true =>
      rw [hLtB] at h; dsimp only [cond] at h
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      cases hTag : rd p with
      | zero =>
        rw [hTag] at h; dsimp only at h
        cases hG : Nat.ble pending (endPos - (p + 1)) with
        | false => rw [hG] at h; cases h
        | true =>
          rw [hG] at h; dsimp only [cond] at h
          have ⟨hLo, hHi⟩ := skipLevelLoopProgress rd endPos fuel (p + 1) pending q hLt h
          have hEq : p + (pending + 1) = p + 1 + pending := by
            rw [Nat.add_succ, Nat.succ_add]
          exact ⟨hEq.symm ▸ hLo, hHi⟩
      | succ t1 =>
        cases t1 with
        | zero =>
          rw [hTag] at h; dsimp only at h
          cases hG : Nat.ble (pending + 1) (endPos - (p + 1)) with
          | false => rw [hG] at h; cases h
          | true =>
            rw [hG] at h; dsimp only [cond] at h
            have ⟨hLo, hHi⟩ := skipLevelLoopProgress rd endPos fuel (p + 1) (pending + 1) q hLt h
            exact ⟨Nat.le_trans (Nat.le_succ _) (by rw [Nat.succ_add] at hLo; exact hLo), hHi⟩
        | succ t2 =>
          cases t2 with
          | zero =>
            rw [hTag] at h; dsimp only at h
            cases hG : Nat.ble (pending + 2) (endPos - (p + 1)) with
            | false => rw [hG] at h; cases h
            | true =>
              rw [hG] at h; dsimp only [cond] at h
              have ⟨hLo, hHi⟩ := skipLevelLoopProgress rd endPos fuel (p + 1) (pending + 2) q hLt h
              have hStep : p + (pending + 1) ≤ p + 1 + (pending + 2) := by
                rw [Nat.succ_add]; exact Nat.le_add_right _ 2
              exact ⟨Nat.le_trans hStep hLo, hHi⟩
          | succ t3 =>
            cases t3 with
            | zero =>
              rw [hTag] at h; dsimp only at h
              cases hG : Nat.ble (pending + 2) (endPos - (p + 1)) with
              | false => rw [hG] at h; cases h
              | true =>
                rw [hG] at h; dsimp only [cond] at h
                have ⟨hLo, hHi⟩ := skipLevelLoopProgress rd endPos fuel (p + 1) (pending + 2) q hLt h
                have hStep : p + (pending + 1) ≤ p + 1 + (pending + 2) := by
                  rw [Nat.succ_add]; exact Nat.le_add_right _ 2
                exact ⟨Nat.le_trans hStep hLo, hHi⟩
            | succ t4 =>
              cases t4 with
              | zero =>
                rw [hTag] at h; dsimp only at h
                cases hR4 : Nat.ble 4 (endPos - (p + 1)) with
                | false => rw [hR4] at h; cases h
                | true =>
                  rw [hR4] at h; dsimp only [cond] at h
                  have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 4 _).mp hR4)
                  cases hG : Nat.ble pending (endPos - (p + 1 + 4)) with
                  | false => rw [hG] at h; cases h
                  | true =>
                    rw [hG] at h; dsimp only [cond] at h
                    have ⟨hLo, hHi⟩ := skipLevelLoopProgress rd endPos fuel (p + 1 + 4) pending q hP5 h
                    have hStep : p + (pending + 1) ≤ p + 1 + 4 + pending := by
                      rw [Nat.add_succ, ← Nat.succ_add]
                      exact Nat.add_le_add_right (Nat.le_add_right (p + 1) 4) pending
                    exact ⟨Nat.le_trans hStep hLo, hHi⟩
              | succ _ => rw [hTag] at h; cases h

private theorem skipLevelOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipLevelOracle rd pos endPos = some q) : pos + 1 ≤ q ∧ q ≤ endPos := by
  unfold skipLevelOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (by cases h1 : Nat.ble pos endPos with | true => rfl | false => rw [h1] at hB; cases hB)
    exact skipLevelLoopProgress rd endPos (endPos - pos) pos 1 q hPe h

private theorem skipConstraintsLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel left p q : Nat), p ≤ endPos →
      skipConstraintsLoop rd endPos fuel left p = some q → p ≤ q ∧ q ≤ endPos
  | _, 0, p, q, hLe, h => by
    unfold skipConstraintsLoop at h
    injection h with hq; subst hq
    exact ⟨Nat.le_refl _, hLe⟩
  | 0, _ + 1, _, _, _, h => by cases h
  | fuel + 1, left + 1, p, q, hLe, h => by
    unfold skipConstraintsLoop at h
    cases hR4 : Nat.ble 4 (endPos - p) with
    | false => rw [hR4] at h; cases h
    | true =>
      rw [hR4] at h; dsimp only [cond] at h
      cases hL : skipLevelOracle rd (p + 4) endPos with
      | none => rw [hL] at h; cases h
      | some p' =>
        rw [hL] at h; dsimp only at h
        have ⟨hLo1, hHi1⟩ := skipLevelOracleProgress hL
        have ⟨hLo2, hHi2⟩ := skipConstraintsLoopProgress rd endPos fuel left p' q hHi1 h
        exact ⟨Nat.le_trans (Nat.le_add_right p 5) (Nat.le_trans hLo1 hLo2), hHi2⟩

private theorem skipConstraintsOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipConstraintsOracle rd pos endPos = some q) : pos + 4 ≤ q ∧ q ≤ endPos := by
  unfold skipConstraintsOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (by cases h1 : Nat.ble pos endPos with | true => rfl | false => rw [h1] at hB; cases hB)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false => rw [h4] at h; cases h
    | true =>
      rw [h4] at h; dsimp only [cond] at h
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      exact skipConstraintsLoopProgress rd endPos (endPos - (pos + 4)) (readU32Oracle rd pos) (pos + 4) q hP4 h

private theorem skipLevelListLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel left p q : Nat), p ≤ endPos →
      skipLevelListLoop rd endPos fuel left p = some q → p ≤ q ∧ q ≤ endPos
  | _, 0, p, q, hLe, h => by
    unfold skipLevelListLoop at h; injection h with hq; subst hq; exact ⟨Nat.le_refl _, hLe⟩
  | 0, _ + 1, _, _, _, h => by cases h
  | fuel + 1, left + 1, p, q, _, h => by
    unfold skipLevelListLoop at h
    cases hL : skipLevelOracle rd p endPos with
    | none => rw [hL] at h; cases h
    | some p' =>
      rw [hL] at h; dsimp only at h
      have ⟨hLo1, hHi1⟩ := skipLevelOracleProgress hL
      have ⟨hLo2, hHi2⟩ := skipLevelListLoopProgress rd endPos fuel left p' q hHi1 h
      exact ⟨Nat.le_trans (Nat.le_succ p) (Nat.le_trans hLo1 hLo2), hHi2⟩

private theorem skipTaintListLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel left p q : Nat), p ≤ endPos →
      skipTaintListLoop rd endPos fuel left p = some q → p ≤ q ∧ q ≤ endPos
  | _, 0, p, q, hLe, h => by
    unfold skipTaintListLoop at h; injection h with hq; subst hq; exact ⟨Nat.le_refl _, hLe⟩
  | 0, _ + 1, _, _, _, h => by cases h
  | fuel + 1, left + 1, p, q, _, h => by
    unfold skipTaintListLoop at h
    cases hT : skipTaintOracle rd p endPos with
    | none => rw [hT] at h; cases h
    | some p' =>
      rw [hT] at h; dsimp only at h
      have ⟨hLo1, hHi1⟩ := skipTaintOracleProgress hT
      have ⟨hLo2, hHi2⟩ := skipTaintListLoopProgress rd endPos fuel left p' q hHi1 h
      exact ⟨Nat.le_trans (Nat.le_add_right p 9) (Nat.le_trans hLo1 hLo2), hHi2⟩

private theorem skipTermLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel p pending q : Nat), p ≤ endPos →
      skipTermLoop rd endPos fuel p pending = some q → p + pending ≤ q ∧ q ≤ endPos
  | _, p, 0, q, hLe, h => by
    unfold skipTermLoop at h; injection h with hq; subst hq; exact ⟨Nat.le_refl _, hLe⟩
  | 0, _, _ + 1, _, _, h => by cases h
  | fuel + 1, p, pending + 1, q, _, h => by
    unfold skipTermLoop at h
    cases hLtB : Nat.blt p endPos with
    | false => rw [hLtB] at h; cases h
    | true =>
      rw [hLtB] at h; dsimp only [cond] at h
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      cases hTag : rd p with
      | zero =>
        rw [hTag] at h; dsimp only at h
        cases hL : skipLevelOracle rd (p + 1) endPos with
        | none => rw [hL] at h; cases h
        | some p2 =>
          rw [hL] at h; dsimp only at h
          cases hG : Nat.ble pending (endPos - p2) with
          | false => rw [hG] at h; cases h
          | true =>
            rw [hG] at h; dsimp only [cond] at h
            have ⟨hLo1, hHi1⟩ := skipLevelOracleProgress hL
            have ⟨hLo2, hHi2⟩ := skipTermLoopProgress rd endPos fuel p2 pending q hHi1 h
            have hS : p + (pending + 1) ≤ p2 + pending := by
              rw [Nat.add_succ, ← Nat.succ_add]
              exact Nat.add_le_add_right (Nat.le_trans (Nat.le_succ _) hLo1) pending
            exact ⟨Nat.le_trans hS hLo2, hHi2⟩
      | succ t1 =>
        cases t1 with
        | zero =>
          rw [hTag] at h; dsimp only at h
          cases h4 : Nat.ble 4 (endPos - (p + 1)) with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h; dsimp only [cond] at h
            have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 4 _).mp h4)
            cases hG : Nat.ble pending (endPos - (p + 1 + 4)) with
            | false => rw [hG] at h; cases h
            | true =>
              rw [hG] at h; dsimp only [cond] at h
              have ⟨hLo2, hHi2⟩ := skipTermLoopProgress rd endPos fuel (p + 1 + 4) pending q hP5 h
              have hS : p + (pending + 1) ≤ p + 1 + 4 + pending := by
                rw [Nat.add_succ, ← Nat.succ_add]
                exact Nat.add_le_add_right (Nat.le_add_right (p + 1) 4) pending
              exact ⟨Nat.le_trans hS hLo2, hHi2⟩
        | succ t2 =>
          cases t2 with
          | zero =>
            rw [hTag] at h; dsimp only at h
            cases h8 : Nat.ble 8 (endPos - (p + 1)) with
            | false => rw [h8] at h; cases h
            | true =>
              rw [h8] at h; dsimp only [cond] at h
              have hP9 : p + 1 + 8 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 8 _).mp h8)
              cases hLL : skipLevelListLoop rd endPos (endPos - (p + 1 + 8)) (readU32Oracle rd (p + 1 + 4)) (p + 1 + 8) with
              | none => rw [hLL] at h; cases h
              | some p3 =>
                rw [hLL] at h; dsimp only at h
                have ⟨hLo3, hHi3⟩ := skipLevelListLoopProgress rd endPos _ _ _ _ hP9 hLL
                cases h4 : Nat.ble 4 (endPos - p3) with
                | false => rw [h4] at h; cases h
                | true =>
                  rw [h4] at h; dsimp only [cond] at h
                  have hP4 : p3 + 4 ≤ endPos := natAddLeOfSubLe hHi3 ((natBleTrueIff 4 _).mp h4)
                  cases hTL : skipTaintListLoop rd endPos (endPos - (p3 + 4)) (readU32Oracle rd p3) (p3 + 4) with
                  | none => rw [hTL] at h; cases h
                  | some p5 =>
                    rw [hTL] at h; dsimp only at h
                    have ⟨hLo5, hHi5⟩ := skipTaintListLoopProgress rd endPos _ _ _ _ hP4 hTL
                    cases hG : Nat.ble pending (endPos - p5) with
                    | false => rw [hG] at h; cases h
                    | true =>
                      rw [hG] at h; dsimp only [cond] at h
                      have ⟨hLoQ, hHiQ⟩ := skipTermLoopProgress rd endPos fuel p5 pending q hHi5 h
                      have hP1P5 : p + 1 ≤ p5 :=
                        Nat.le_trans (Nat.le_add_right (p + 1) 8) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right p3 4) hLo5))
                      have hS : p + (pending + 1) ≤ p5 + pending := by
                        rw [Nat.add_succ, ← Nat.succ_add]; exact Nat.add_le_add_right hP1P5 pending
                      exact ⟨Nat.le_trans hS hLoQ, hHiQ⟩
          | succ t3 =>
            cases t3 with
            | zero =>
              rw [hTag] at h; dsimp only at h
              cases hLt1 : Nat.blt (p + 1) endPos with
              | false => rw [hLt1] at h; cases h
              | true =>
                rw [hLt1] at h; dsimp only [cond] at h
                cases hR : Nat.ble (rd (p + 1)) 7 with
                | false => rw [hR] at h; cases h
                | true =>
                  rw [hR] at h; dsimp only [cond] at h
                  cases hT1 : skipTaintOracle rd (p + 1 + 1) endPos with
                  | none => rw [hT1] at h; cases h
                  | some p2 =>
                    rw [hT1] at h; dsimp only at h
                    cases hT2 : skipTaintOracle rd p2 endPos with
                    | none => rw [hT2] at h; cases h
                    | some p3 =>
                      rw [hT2] at h; dsimp only at h
                      cases hG : Nat.ble (pending + 2) (endPos - p3) with
                      | false => rw [hG] at h; cases h
                      | true =>
                        rw [hG] at h; dsimp only [cond] at h
                        have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                        have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                        have ⟨hLoQ, hHiQ⟩ := skipTermLoopProgress rd endPos fuel p3 (pending + 2) q hHi2 h
                        have hP1P3 : p + 1 ≤ p3 :=
                          Nat.le_trans (Nat.le_add_right (p + 1) 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right p2 9) hLo2))
                        have hS : p + (pending + 1) ≤ p3 + (pending + 2) := by
                          rw [Nat.add_succ, ← Nat.succ_add]
                          exact Nat.le_trans (Nat.add_le_add_right hP1P3 pending) (Nat.le_add_right _ 2)
                        exact ⟨Nat.le_trans hS hLoQ, hHiQ⟩
            | succ t4 =>
              cases t4 with
              | zero =>
                rw [hTag] at h; dsimp only at h
                cases hLt1 : Nat.blt (p + 1) endPos with
                | false => rw [hLt1] at h; cases h
                | true =>
                  rw [hLt1] at h; dsimp only [cond] at h
                  cases hR : Nat.ble (rd (p + 1)) 7 with
                  | false => rw [hR] at h; cases h
                  | true =>
                    rw [hR] at h; dsimp only [cond] at h
                    cases hT1 : skipTaintOracle rd (p + 1 + 1) endPos with
                    | none => rw [hT1] at h; cases h
                    | some p2 =>
                      rw [hT1] at h; dsimp only at h
                      cases hT2 : skipTaintOracle rd p2 endPos with
                      | none => rw [hT2] at h; cases h
                      | some p3 =>
                        rw [hT2] at h; dsimp only at h
                        cases hG : Nat.ble (pending + 2) (endPos - p3) with
                        | false => rw [hG] at h; cases h
                        | true =>
                          rw [hG] at h; dsimp only [cond] at h
                          have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                          have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                          have ⟨hLoQ, hHiQ⟩ := skipTermLoopProgress rd endPos fuel p3 (pending + 2) q hHi2 h
                          have hP1P3 : p + 1 ≤ p3 :=
                            Nat.le_trans (Nat.le_add_right (p + 1) 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right p2 9) hLo2))
                          have hS : p + (pending + 1) ≤ p3 + (pending + 2) := by
                            rw [Nat.add_succ, ← Nat.succ_add]
                            exact Nat.le_trans (Nat.add_le_add_right hP1P3 pending) (Nat.le_add_right _ 2)
                          exact ⟨Nat.le_trans hS hLoQ, hHiQ⟩
              | succ t5 =>
                cases t5 with
                | zero =>
                  rw [hTag] at h; dsimp only at h
                  cases hG : Nat.ble (pending + 2) (endPos - (p + 1)) with
                  | false => rw [hG] at h; cases h
                  | true =>
                    rw [hG] at h; dsimp only [cond] at h
                    have ⟨hLoQ, hHiQ⟩ := skipTermLoopProgress rd endPos fuel (p + 1) (pending + 2) q hLt h
                    have hS : p + (pending + 1) ≤ p + 1 + (pending + 2) := by
                      rw [Nat.add_succ, ← Nat.succ_add]; exact Nat.le_add_right _ 2
                    exact ⟨Nat.le_trans hS hLoQ, hHiQ⟩
                | succ t6 =>
                  cases t6 with
                  | zero =>
                    rw [hTag] at h; dsimp only at h
                    cases hG : Nat.ble (pending + 3) (endPos - (p + 1)) with
                    | false => rw [hG] at h; cases h
                    | true =>
                      rw [hG] at h; dsimp only [cond] at h
                      have ⟨hLoQ, hHiQ⟩ := skipTermLoopProgress rd endPos fuel (p + 1) (pending + 3) q hLt h
                      have hS : p + (pending + 1) ≤ p + 1 + (pending + 3) := by
                        rw [Nat.add_succ, ← Nat.succ_add]; exact Nat.le_add_right _ 3
                      exact ⟨Nat.le_trans hS hLoQ, hHiQ⟩
                  | succ _ => rw [hTag] at h; cases h

private theorem skipTermOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipTermOracle rd pos endPos = some q) : pos + 1 ≤ q ∧ q ≤ endPos := by
  unfold skipTermOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (by cases h1 : Nat.ble pos endPos with | true => rfl | false => rw [h1] at hB; cases hB)
    exact skipTermLoopProgress rd endPos (endPos - pos) pos 1 q hPe h

private theorem skipBoolOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipBoolOracle rd pos endPos = some q) : pos + 1 ≤ q ∧ q ≤ endPos := by
  unfold skipBoolOracle at h
  cases hLt : Nat.blt pos endPos with
  | false => rw [hLt] at h; cases h
  | true =>
    rw [hLt] at h; dsimp only [cond] at h
    cases hV : Nat.ble (rd pos) 1 with
    | false => rw [hV] at h; cases h
    | true =>
      rw [hV] at h; dsimp only [cond] at h
      injection h with hq; subst hq
      exact ⟨Nat.le_refl _, natBltTrueIff.mp hLt⟩

private theorem skipArityOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (hPe : pos ≤ endPos) (h : skipArityOracle rd pos endPos = some q) : pos + 4 ≤ q ∧ q ≤ endPos := by
  unfold skipArityOracle at h
  cases h4 : Nat.ble 4 (endPos - pos) with
  | false => rw [h4] at h; cases h
  | true =>
    rw [h4] at h; dsimp only [cond] at h
    cases hA : Nat.ble (readU32Oracle rd pos) maxArityVal with
    | false => rw [hA] at h; cases h
    | true =>
      rw [hA] at h; dsimp only [cond] at h
      injection h with hq; subst hq
      exact ⟨Nat.le_refl _, natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)⟩

private theorem skipCtorsLoopProgress (rd : Nat → Nat) (endPos : Nat) :
    ∀ (fuel left p q : Nat), p ≤ endPos →
      skipCtorsLoop rd endPos fuel left p = some q → p ≤ q ∧ q ≤ endPos
  | _, 0, p, q, hLe, h => by
    unfold skipCtorsLoop at h; injection h with hq; subst hq; exact ⟨Nat.le_refl _, hLe⟩
  | 0, _ + 1, _, _, _, h => by cases h
  | fuel + 1, left + 1, p, q, _, h => by
    unfold skipCtorsLoop at h
    cases h4 : Nat.ble 4 (endPos - p) with
    | false => rw [h4] at h; cases h
    | true =>
      rw [h4] at h; dsimp only [cond] at h
      cases hS : skipStrOracle rd (p + 4) endPos with
      | none => rw [hS] at h; cases h
      | some p1 =>
        rw [hS] at h; dsimp only at h
        cases hT : skipTermOracle rd p1 endPos with
        | none => rw [hT] at h; cases h
        | some p2 =>
          rw [hT] at h; dsimp only at h
          have ⟨hLo1, _⟩ := skipStrOracleProgress hS
          have ⟨hLo2, hHi2⟩ := skipTermOracleProgress hT
          have ⟨hLoQ, hHiQ⟩ := skipCtorsLoopProgress rd endPos fuel left p2 q hHi2 h
          exact ⟨Nat.le_trans (Nat.le_add_right p 8) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo2 hLoQ))), hHiQ⟩

private theorem skipDeclOracleProgress {rd : Nat → Nat} {pos endPos q : Nat}
    (h : skipDeclOracle rd pos endPos = some q) : pos + 1 ≤ q ∧ q ≤ endPos := by
  unfold skipDeclOracle at h
  cases hB : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    cases hLt : Nat.blt pos endPos with
    | false => rw [hLt] at h; cases h
    | true =>
      rw [hLt] at h; dsimp only [cond] at h
      cases hTg : Nat.ble 1 (rd pos) && Nat.ble (rd pos) 5 with
      | false => rw [hTg] at h; cases h
      | true =>
        rw [hTg] at h; dsimp only [cond] at h
        cases h4 : Nat.ble 4 (endPos - (pos + 1)) with
        | false => rw [h4] at h; cases h
        | true =>
          rw [h4] at h; dsimp only [cond] at h
          cases hName : skipStrOracle rd (pos + 1 + 4) endPos with
          | none => rw [hName] at h; cases h
          | some p1 =>
            rw [hName] at h; dsimp only at h
            have ⟨hLoN, hHiN⟩ := skipStrOracleProgress hName
            have hP1Ge : pos + 1 ≤ p1 := Nat.le_trans (Nat.le_add_right _ 8) hLoN
            cases hT : rd pos with
            | zero => rw [hT] at hTg; cases hTg
            | succ t1 =>
              cases t1 with
              | zero =>
                rw [hT] at h; dsimp only at h
                cases hA1 : skipArityOracle rd p1 endPos with | none => rw [hA1] at h; cases h | some p2 =>
                rw [hA1] at h; dsimp only at h
                have ⟨hLo2, hHi2⟩ := skipArityOracleProgress hHiN hA1
                cases hA2 : skipArityOracle rd p2 endPos with | none => rw [hA2] at h; cases h | some p3 =>
                rw [hA2] at h; dsimp only at h
                have ⟨hLo3, hHi3⟩ := skipArityOracleProgress hHi2 hA2
                cases hEf : skipTaintOracle rd p3 endPos with | none => rw [hEf] at h; cases h | some p4 =>
                rw [hEf] at h; dsimp only at h
                have ⟨hLo4, _⟩ := skipTaintOracleProgress hEf
                cases hB1 : skipBoolOracle rd p4 endPos with | none => rw [hB1] at h; cases h | some p5 =>
                rw [hB1] at h; dsimp only at h
                have ⟨hLo5, _⟩ := skipBoolOracleProgress hB1
                cases hB2 : skipBoolOracle rd p5 endPos with | none => rw [hB2] at h; cases h | some p6 =>
                rw [hB2] at h; dsimp only at h
                have ⟨hLo6, _⟩ := skipBoolOracleProgress hB2
                cases hCs : skipConstraintsOracle rd p6 endPos with | none => rw [hCs] at h; cases h | some p7 =>
                rw [hCs] at h; dsimp only at h
                have ⟨hLo7, _⟩ := skipConstraintsOracleProgress hCs
                cases hTy : skipTermOracle rd p7 endPos with | none => rw [hTy] at h; cases h | some p8 =>
                rw [hTy] at h; dsimp only at h
                have ⟨hLo8, _⟩ := skipTermOracleProgress hTy
                have ⟨hLo9, hHi9⟩ := skipTermOracleProgress h
                exact ⟨Nat.le_trans hP1Ge (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo2
                  (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right _ 9)
                  (Nat.le_trans hLo4 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo5
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo6 (Nat.le_trans (Nat.le_add_right _ 4)
                  (Nat.le_trans hLo7 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo8
                  (Nat.le_trans (Nat.le_succ _) hLo9))))))))))))))), hHi9⟩
              | succ t2 =>
                cases t2 with
                | zero =>
                  rw [hT] at h; dsimp only at h
                  cases hA1 : skipArityOracle rd p1 endPos with | none => rw [hA1] at h; cases h | some p2 =>
                  rw [hA1] at h; dsimp only at h
                  have ⟨hLo2, hHi2⟩ := skipArityOracleProgress hHiN hA1
                  cases hA2 : skipArityOracle rd p2 endPos with | none => rw [hA2] at h; cases h | some p3 =>
                  rw [hA2] at h; dsimp only at h
                  have ⟨hLo3, _⟩ := skipArityOracleProgress hHi2 hA2
                  cases hEf : skipTaintOracle rd p3 endPos with | none => rw [hEf] at h; cases h | some p4 =>
                  rw [hEf] at h; dsimp only at h
                  have ⟨hLo4, _⟩ := skipTaintOracleProgress hEf
                  cases hB1 : skipBoolOracle rd p4 endPos with | none => rw [hB1] at h; cases h | some p5 =>
                  rw [hB1] at h; dsimp only at h
                  have ⟨hLo5, _⟩ := skipBoolOracleProgress hB1
                  cases hCs : skipConstraintsOracle rd p5 endPos with | none => rw [hCs] at h; cases h | some p6 =>
                  rw [hCs] at h; dsimp only at h
                  have ⟨hLo6, _⟩ := skipConstraintsOracleProgress hCs
                  cases hTy : skipTermOracle rd p6 endPos with | none => rw [hTy] at h; cases h | some p7 =>
                  rw [hTy] at h; dsimp only at h
                  have ⟨hLo7, _⟩ := skipTermOracleProgress hTy
                  have ⟨hLo8, hHi8⟩ := skipTermOracleProgress h
                  exact ⟨Nat.le_trans hP1Ge (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo2
                    (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right _ 9)
                    (Nat.le_trans hLo4 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo5
                    (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo6 (Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans hLo7 (Nat.le_trans (Nat.le_succ _) hLo8))))))))))))), hHi8⟩
                | succ t3 =>
                  cases t3 with
                  | zero =>
                    rw [hT] at h; dsimp only at h
                    cases hA1 : skipArityOracle rd p1 endPos with | none => rw [hA1] at h; cases h | some p2 =>
                    rw [hA1] at h; dsimp only at h
                    have ⟨hLo2, hHi2⟩ := skipArityOracleProgress hHiN hA1
                    cases hA2 : skipArityOracle rd p2 endPos with | none => rw [hA2] at h; cases h | some p3 =>
                    rw [hA2] at h; dsimp only at h
                    have ⟨hLo3, _⟩ := skipArityOracleProgress hHi2 hA2
                    cases hEf : skipTaintOracle rd p3 endPos with | none => rw [hEf] at h; cases h | some p4 =>
                    rw [hEf] at h; dsimp only at h
                    have ⟨hLo4, hHi4⟩ := skipTaintOracleProgress hEf
                    cases hNp : skipArityOracle rd p4 endPos with | none => rw [hNp] at h; cases h | some p5 =>
                    rw [hNp] at h; dsimp only at h
                    have ⟨hLo5, _⟩ := skipArityOracleProgress hHi4 hNp
                    cases h8 : Nat.ble 8 (endPos - p5) with | false => rw [h8] at h; cases h | true =>
                    rw [h8] at h; dsimp only [cond] at h
                    cases hRn : skipStrOracle rd (p5 + 8) endPos with | none => rw [hRn] at h; cases h | some p6 =>
                    rw [hRn] at h; dsimp only at h
                    have ⟨hLo6, _⟩ := skipStrOracleProgress hRn
                    cases hCs : skipConstraintsOracle rd p6 endPos with | none => rw [hCs] at h; cases h | some p7 =>
                    rw [hCs] at h; dsimp only at h
                    have ⟨hLo7, _⟩ := skipConstraintsOracleProgress hCs
                    cases hTy : skipTermOracle rd p7 endPos with | none => rw [hTy] at h; cases h | some p8 =>
                    rw [hTy] at h; dsimp only at h
                    have ⟨hLo8, hHi8⟩ := skipTermOracleProgress hTy
                    cases hCc4 : Nat.ble 4 (endPos - p8) with | false => rw [hCc4] at h; cases h | true =>
                    rw [hCc4] at h; dsimp only [cond] at h
                    have hP84 : p8 + 4 ≤ endPos := natAddLeOfSubLe hHi8 ((natBleTrueIff 4 _).mp hCc4)
                    cases hCc : Nat.ble (readU32Oracle rd p8) maxArityVal with | false => rw [hCc] at h; cases h | true =>
                    rw [hCc] at h; dsimp only [cond] at h
                    have ⟨hLo9, hHi9⟩ := skipCtorsLoopProgress rd endPos _ _ _ _ hP84 h
                    exact ⟨Nat.le_trans hP1Ge (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo2
                      (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right _ 9)
                      (Nat.le_trans hLo4 (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo5
                      (Nat.le_trans (Nat.le_add_right _ 12) (Nat.le_trans hLo6 (Nat.le_trans (Nat.le_add_right _ 4)
                      (Nat.le_trans hLo7 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLo8
                      (Nat.le_trans (Nat.le_add_right _ 4) hLo9))))))))))))))), hHi9⟩
                  | succ t4 =>
                    cases t4 with
                    | zero =>
                      rw [hT] at h; dsimp only at h
                      cases hSum : skipStrOracle rd p1 endPos with | none => rw [hSum] at h; cases h | some p2 =>
                      rw [hSum] at h; dsimp only at h
                      have ⟨hLo2, _⟩ := skipStrOracleProgress hSum
                      have ⟨hLo3, hHi3⟩ := skipBoolOracleProgress h
                      exact ⟨Nat.le_trans hP1Ge (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans hLo2 (Nat.le_trans (Nat.le_succ _) hLo3))), hHi3⟩
                    | succ t5 =>
                      cases t5 with
                      | zero =>
                        rw [hT] at h; dsimp only at h
                        have ⟨hLo2, hHi2⟩ := skipStrOracleProgress h
                        exact ⟨Nat.le_trans hP1Ge (Nat.le_trans (Nat.le_add_right _ 4) hLo2), hHi2⟩
                      | succ _ => rw [hT] at hTg; cases hTg

/-! ### Fuel-Sufficiency Monotonicity for Pure Loops -/

private theorem skipLevelLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 p pending : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipLevelLoop rd endPos f1 p pending = skipLevelLoop rd endPos f2 p pending
  | f1, f2, _, 0, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, p, pending + 1, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold skipLevelLoop
      have hF : Nat.blt p p = false := natBltFalseIff.mpr (Nat.le_refl p)
      rw [hF]; rfl
  | f1 + 1, 0, p, pending + 1, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipLevelLoop
    have hF : Nat.blt p p = false := natBltFalseIff.mpr (Nat.le_refl p)
    rw [hF]; rfl
  | f1 + 1, f2 + 1, p, pending + 1, hLe, hf1, hf2 => by
    unfold skipLevelLoop
    cases hLtB : Nat.blt p endPos with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      have hf1' : endPos - (p + 1) ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hf1)
      have hf2' : endPos - (p + 1) ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hf2)
      cases rd p with
      | zero =>
        cases Nat.ble pending (endPos - (p + 1)) with
        | false => rfl
        | true => dsimp only [cond]; exact skipLevelLoopFuelEq rd endPos f1 f2 (p + 1) pending hLt hf1' hf2'
      | succ t1 => cases t1 with
        | zero =>
          cases Nat.ble (pending + 1) (endPos - (p + 1)) with
          | false => rfl
          | true => dsimp only [cond]; exact skipLevelLoopFuelEq rd endPos f1 f2 (p + 1) (pending + 1) hLt hf1' hf2'
        | succ t2 => cases t2 with
          | zero =>
            cases Nat.ble (pending + 2) (endPos - (p + 1)) with
            | false => rfl
            | true => dsimp only [cond]; exact skipLevelLoopFuelEq rd endPos f1 f2 (p + 1) (pending + 2) hLt hf1' hf2'
          | succ t3 => cases t3 with
            | zero =>
              cases Nat.ble (pending + 2) (endPos - (p + 1)) with
              | false => rfl
              | true => dsimp only [cond]; exact skipLevelLoopFuelEq rd endPos f1 f2 (p + 1) (pending + 2) hLt hf1' hf2'
            | succ t4 => cases t4 with
              | zero =>
                cases hR4 : Nat.ble 4 (endPos - (p + 1)) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 4 _).mp hR4)
                  have hf1'' : endPos - (p + 1 + 4) ≤ f1 := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right _ 4)) hf1'
                  have hf2'' : endPos - (p + 1 + 4) ≤ f2 := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right _ 4)) hf2'
                  cases Nat.ble pending (endPos - (p + 1 + 4)) with
                  | false => rfl
                  | true => dsimp only [cond]; exact skipLevelLoopFuelEq rd endPos f1 f2 (p + 1 + 4) pending hP5 hf1'' hf2''
              | succ _ => rfl

private theorem skipConstraintsLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 left p : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipConstraintsLoop rd endPos f1 left p = skipConstraintsLoop rd endPos f2 left p
  | f1, f2, 0, _, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, left + 1, p, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold skipConstraintsLoop
      rw [Nat.sub_self]
      rfl
  | f1 + 1, 0, left + 1, p, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipConstraintsLoop
    rw [Nat.sub_self]
    rfl
  | f1 + 1, f2 + 1, left + 1, p, hLe, hf1, hf2 => by
    unfold skipConstraintsLoop
    cases hR4 : Nat.ble 4 (endPos - p) with
    | false => rfl
    | true =>
      dsimp only [cond]
      cases hL : skipLevelOracle rd (p + 4) endPos with
      | none => rfl
      | some p' =>
        dsimp only
        have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
        have hLt : p < p' := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 4)) hLo
        have hf1' : endPos - p' ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi) hf1)
        have hf2' : endPos - p' ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi) hf2)
        exact skipConstraintsLoopFuelEq rd endPos f1 f2 left p' hHi hf1' hf2'

private theorem skipLevelListLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 left p : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipLevelListLoop rd endPos f1 left p = skipLevelListLoop rd endPos f2 left p
  | f1, f2, 0, _, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, left + 1, p, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold skipLevelListLoop
      cases hL : skipLevelOracle rd p p with
      | none => rfl
      | some q =>
        have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
        exact False.elim (Nat.not_lt.mpr hHi hLo)
  | f1 + 1, 0, left + 1, p, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipLevelListLoop
    cases hL : skipLevelOracle rd p p with
    | none => rfl
    | some q =>
      have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
      exact False.elim (Nat.not_lt.mpr hHi hLo)
  | f1 + 1, f2 + 1, left + 1, p, _, hf1, hf2 => by
    unfold skipLevelListLoop
    cases hL : skipLevelOracle rd p endPos with
    | none => rfl
    | some p' =>
      dsimp only
      have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
      have hf1' : endPos - p' ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLo hHi) hf1)
      have hf2' : endPos - p' ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLo hHi) hf2)
      exact skipLevelListLoopFuelEq rd endPos f1 f2 left p' hHi hf1' hf2'

private theorem skipTaintListLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 left p : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipTaintListLoop rd endPos f1 left p = skipTaintListLoop rd endPos f2 left p
  | f1, f2, 0, _, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, left + 1, p, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold skipTaintListLoop
      cases hT : skipTaintOracle rd p p with
      | none => rfl
      | some q =>
        have ⟨hLo, hHi⟩ := skipTaintOracleProgress hT
        exact False.elim (Nat.not_lt.mpr hHi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 8)) hLo))
  | f1 + 1, 0, left + 1, p, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipTaintListLoop
    cases hT : skipTaintOracle rd p p with
    | none => rfl
    | some q =>
      have ⟨hLo, hHi⟩ := skipTaintOracleProgress hT
      exact False.elim (Nat.not_lt.mpr hHi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 8)) hLo))
  | f1 + 1, f2 + 1, left + 1, p, _, hf1, hf2 => by
    unfold skipTaintListLoop
    cases hT : skipTaintOracle rd p endPos with
    | none => rfl
    | some p' =>
      dsimp only
      have ⟨hLo, hHi⟩ := skipTaintOracleProgress hT
      have hLt : p < p' := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 8)) hLo
      have hf1' : endPos - p' ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi) hf1)
      have hf2' : endPos - p' ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi) hf2)
      exact skipTaintListLoopFuelEq rd endPos f1 f2 left p' hHi hf1' hf2'

private theorem skipTermLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 p pending : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipTermLoop rd endPos f1 p pending = skipTermLoop rd endPos f2 p pending
  | f1, f2, _, 0, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, p, pending + 1, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold skipTermLoop
      rw [natBltFalseIff.mpr (Nat.le_refl p)]; rfl
  | f1 + 1, 0, p, pending + 1, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipTermLoop
    rw [natBltFalseIff.mpr (Nat.le_refl p)]; rfl
  | f1 + 1, f2 + 1, p, pending + 1, _, hf1, hf2 => by
    unfold skipTermLoop
    cases hLtB : Nat.blt p endPos with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      have hf1' : endPos - (p + 1) ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hf1)
      have hf2' : endPos - (p + 1) ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hf2)
      cases rd p with
      | zero =>
        cases hL : skipLevelOracle rd (p + 1) endPos with
        | none => rfl
        | some p2 =>
          dsimp only
          have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
          have h1 : endPos - p2 ≤ f1 := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_succ _) hLo)) hf1'
          have h2 : endPos - p2 ≤ f2 := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_succ _) hLo)) hf2'
          cases Nat.ble pending (endPos - p2) with
          | false => rfl
          | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 p2 pending hHi h1 h2
      | succ t1 => cases t1 with
        | zero =>
          cases h4 : Nat.ble 4 (endPos - (p + 1)) with
          | false => rfl
          | true =>
            dsimp only [cond]
            have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 4 _).mp h4)
            have h1 : endPos - (p + 1 + 4) ≤ f1 := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right _ 4)) hf1'
            have h2 : endPos - (p + 1 + 4) ≤ f2 := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right _ 4)) hf2'
            cases Nat.ble pending (endPos - (p + 1 + 4)) with
            | false => rfl
            | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 (p + 1 + 4) pending hP5 h1 h2
        | succ t2 => cases t2 with
          | zero =>
            cases h8 : Nat.ble 8 (endPos - (p + 1)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              have hP9 : p + 1 + 8 ≤ endPos := natAddLeOfSubLe hLt ((natBleTrueIff 8 _).mp h8)
              cases hLL : skipLevelListLoop rd endPos (endPos - (p + 1 + 8)) (readU32Oracle rd (p + 1 + 4)) (p + 1 + 8) with
              | none => rfl
              | some p3 =>
                dsimp only
                have ⟨hLo3, hHi3⟩ := skipLevelListLoopProgress rd endPos _ _ _ _ hP9 hLL
                cases h4 : Nat.ble 4 (endPos - p3) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  have hP4 : p3 + 4 ≤ endPos := natAddLeOfSubLe hHi3 ((natBleTrueIff 4 _).mp h4)
                  cases hTL : skipTaintListLoop rd endPos (endPos - (p3 + 4)) (readU32Oracle rd p3) (p3 + 4) with
                  | none => rfl
                  | some p5 =>
                    dsimp only
                    have ⟨hLo5, hHi5⟩ := skipTaintListLoopProgress rd endPos _ _ _ _ hP4 hTL
                    have hP1P5 : p + 1 ≤ p5 :=
                      Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right _ 4) hLo5))
                    have h1 : endPos - p5 ≤ f1 := Nat.le_trans (natSubLeSubLeft hP1P5) hf1'
                    have h2 : endPos - p5 ≤ f2 := Nat.le_trans (natSubLeSubLeft hP1P5) hf2'
                    cases Nat.ble pending (endPos - p5) with
                    | false => rfl
                    | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 p5 pending hHi5 h1 h2
          | succ t3 => cases t3 with
            | zero =>
              cases Nat.blt (p + 1) endPos with
              | false => rfl
              | true =>
                dsimp only [cond]
                cases Nat.ble (rd (p + 1)) 7 with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  cases hT1 : skipTaintOracle rd (p + 1 + 1) endPos with
                  | none => rfl
                  | some p2 =>
                    dsimp only
                    cases hT2 : skipTaintOracle rd p2 endPos with
                    | none => rfl
                    | some p3 =>
                      dsimp only
                      have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                      have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                      have hP1P3 : p + 1 ≤ p3 :=
                        Nat.le_trans (Nat.le_add_right _ 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right _ 9) hLo2))
                      have h1 : endPos - p3 ≤ f1 := Nat.le_trans (natSubLeSubLeft hP1P3) hf1'
                      have h2 : endPos - p3 ≤ f2 := Nat.le_trans (natSubLeSubLeft hP1P3) hf2'
                      cases Nat.ble (pending + 2) (endPos - p3) with
                      | false => rfl
                      | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 p3 (pending + 2) hHi2 h1 h2
            | succ t4 => cases t4 with
              | zero =>
                cases Nat.blt (p + 1) endPos with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  cases Nat.ble (rd (p + 1)) 7 with
                  | false => rfl
                  | true =>
                    dsimp only [cond]
                    cases hT1 : skipTaintOracle rd (p + 1 + 1) endPos with
                    | none => rfl
                    | some p2 =>
                      dsimp only
                      cases hT2 : skipTaintOracle rd p2 endPos with
                      | none => rfl
                      | some p3 =>
                        dsimp only
                        have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                        have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                        have hP1P3 : p + 1 ≤ p3 :=
                          Nat.le_trans (Nat.le_add_right _ 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right _ 9) hLo2))
                        have h1 : endPos - p3 ≤ f1 := Nat.le_trans (natSubLeSubLeft hP1P3) hf1'
                        have h2 : endPos - p3 ≤ f2 := Nat.le_trans (natSubLeSubLeft hP1P3) hf2'
                        cases Nat.ble (pending + 2) (endPos - p3) with
                        | false => rfl
                        | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 p3 (pending + 2) hHi2 h1 h2
              | succ t5 => cases t5 with
                | zero =>
                  cases Nat.ble (pending + 2) (endPos - (p + 1)) with
                  | false => rfl
                  | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 (p + 1) (pending + 2) hLt hf1' hf2'
                | succ t6 => cases t6 with
                  | zero =>
                    cases Nat.ble (pending + 3) (endPos - (p + 1)) with
                    | false => rfl
                    | true => dsimp only [cond]; exact skipTermLoopFuelEq rd endPos f1 f2 (p + 1) (pending + 3) hLt hf1' hf2'
                  | succ _ => rfl

private theorem skipCtorsLoopFuelEq (rd : Nat → Nat) (endPos : Nat) :
    ∀ (f1 f2 left p : Nat), p ≤ endPos → endPos - p ≤ f1 → endPos - p ≤ f2 →
      skipCtorsLoop rd endPos f1 left p = skipCtorsLoop rd endPos f2 left p
  | f1, f2, 0, _, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, left + 1, p, hLe, hf1, _ => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ _ => unfold skipCtorsLoop; rw [Nat.sub_self]; rfl
  | f1 + 1, 0, left + 1, p, hLe, _, hf2 => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold skipCtorsLoop; rw [Nat.sub_self]; rfl
  | f1 + 1, f2 + 1, left + 1, p, _, hf1, hf2 => by
    unfold skipCtorsLoop
    cases Nat.ble 4 (endPos - p) with
    | false => rfl
    | true =>
      dsimp only [cond]
      cases hS : skipStrOracle rd (p + 4) endPos with
      | none => rfl
      | some p1 =>
        dsimp only
        cases hT : skipTermOracle rd p1 endPos with
        | none => rfl
        | some p2 =>
          dsimp only
          have ⟨hLo1, _⟩ := skipStrOracleProgress hS
          have ⟨hLo2, hHi2⟩ := skipTermOracleProgress hT
          have hLt : p < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 7)) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_succ _) hLo2))
          have hf1' : endPos - p2 ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi2) hf1)
          have hf2' : endPos - p2 ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi2) hf2)
          exact skipCtorsLoopFuelEq rd endPos f1 f2 left p2 hHi2 hf1' hf2'

private theorem parseDeclsLoopFuelEq (rd : Nat → Nat) (payloadEnd : Nat) :
    ∀ (f1 f2 left p : Nat) (acc : DeclTallies), p ≤ payloadEnd → payloadEnd - p ≤ f1 → payloadEnd - p ≤ f2 →
      parseDeclsLoop rd payloadEnd f1 left p acc = parseDeclsLoop rd payloadEnd f2 left p acc
  | f1, f2, 0, _, _, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, f2, left + 1, p, _, hLe, hf1, _ => by
    have hEq : p = payloadEnd := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf1 (natSubLtOfPos hlt))
    subst hEq
    cases f2 with
    | zero => rfl
    | succ _ => unfold parseDeclsLoop; rw [natBltFalseIff.mpr (Nat.le_refl p)]; rfl
  | f1 + 1, 0, left + 1, p, _, hLe, _, hf2 => by
    have hEq : p = payloadEnd := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hf2 (natSubLtOfPos hlt))
    subst hEq
    unfold parseDeclsLoop; rw [natBltFalseIff.mpr (Nat.le_refl p)]; rfl
  | f1 + 1, f2 + 1, left + 1, p, acc, _, hf1, hf2 => by
    unfold parseDeclsLoop
    cases Nat.blt p payloadEnd with
    | false => rfl
    | true =>
      dsimp only [cond]
      cases hD : skipDeclOracle rd p payloadEnd with
      | none => rfl
      | some p' =>
        dsimp only
        have ⟨hLo, hHi⟩ := skipDeclOracleProgress hD
        have hf1' : payloadEnd - p' ≤ f1 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLo hHi) hf1)
        have hf2' : payloadEnd - p' ≤ f2 := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLo hHi) hf2)
        exact parseDeclsLoopFuelEq rd payloadEnd f1 f2 left p' (bumpTally (rd p) acc) hHi hf1' hf2'

/-! ### Shift-Invariance Connecting `parseDcertOracle (memByte mem) inPtr len` to `parseDcertSpec (memSlice mem inPtr len)` -/

private theorem subEqShift {base p endPos : Nat} (hGe : base ≤ p) (hLe : p ≤ endPos) :
    endPos - p = (endPos - base) - (p - base) := by
  have hB : (endPos - p) + (p - base) + base = (endPos - base) + base := by
    rw [Nat.add_assoc, natSubAddCancel hGe, natSubAddCancel hLe, natSubAddCancel (Nat.le_trans hGe hLe)]
  have hC : (endPos - p) + (p - base) = endPos - base :=
    Nat.le_antisymm (natLeOfAddLeAddRight (Nat.le_of_eq hB)) (natLeOfAddLeAddRight (Nat.le_of_eq hB.symm))
  rw [← hC, natAddSubCancelRight]

private theorem addSubBase {base p k : Nat} (hGe : base ≤ p) : p + k - base = p - base + k := by
  have h1 : p - base + k + base = p + k := by
    rw [Nat.add_assoc, Nat.add_comm k base, ← Nat.add_assoc, natSubAddCancel hGe]
  rw [← h1, natAddSubCancelRight]

private theorem bltShift {base p endPos : Nat} (hGe : base ≤ p) (hLe : p ≤ endPos) :
    Nat.blt p endPos = Nat.blt (p - base) (endPos - base) := by
  cases h : Nat.blt p endPos with
  | true =>
    have hLt := natBltTrueIff.mp h
    symm; apply natBltTrueIff.mpr
    have hA : p - base + base < endPos - base + base := by
      rw [natSubAddCancel hGe, natSubAddCancel (Nat.le_trans hGe hLe)]; exact hLt
    cases h2 : Nat.blt (p - base) (endPos - base) with
    | true => exact natBltTrueIff.mp h2
    | false =>
      exact False.elim (Nat.not_lt.mpr (Nat.add_le_add_right (natBltFalseLe h2) base) hA)
  | false =>
    have hGeE := natBltFalseLe h
    have hEq := Nat.le_antisymm hLe hGeE
    subst hEq
    exact (natBltFalseIff.mpr (Nat.le_refl _)).symm

private theorem skipStrOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipStrOracle rd1 p endPos =
      match skipStrOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipStrOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base := by
    have hA : p - base + base ≤ endPos - base + base := by
      rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe
    exact natLeOfAddLeAddRight hA
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
    rw [readU32OracleShift rd1 rd2 base endPos p hGe hP4 hEq]
    rw [subEqShift (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
    cases hS : Nat.ble (readU32Oracle rd2 (p - base)) (endPos - base - (p - base + 4)) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hEnd : p + 4 + readU32Oracle rd2 (p - base) ≤ endPos :=
        natAddLeOfSubLe hP4 ((subEqShift (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4).symm ▸
          (addSubBase hGe ▸ (natBleTrueIff _ _).mp hS))
      have hBaseStr : base ≤ p + 4 + readU32Oracle rd2 (p - base) :=
        Nat.le_trans hGe (Nat.le_trans (Nat.le_add_right p 4) (Nat.le_add_right _ _))
      have hStrSub : p + 4 + readU32Oracle rd2 (p - base) - base = p - base + 4 + readU32Oracle rd2 (p - base) := by
        rw [addSubBase (Nat.le_trans hGe (Nat.le_add_right p 4)), addSubBase hGe]
      have hRes := skipUtf8LoopShift rd1 rd2 base (p + 4 + readU32Oracle rd2 (p - base)) hBaseStr
        (fun q hq1 hq2 => hEq q hq1 (Nat.lt_of_lt_of_le hq2 hEnd))
        (readU32Oracle rd2 (p - base)) (p + 4) (Nat.le_trans hGe (Nat.le_add_right p 4)) (Nat.le_add_right _ _)
      rw [hStrSub, addSubBase hGe] at hRes
      exact hRes

private theorem skipTaintSetLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (left prev p : Nat), base ≤ p → p + 4 * left ≤ endPos →
      skipTaintSetLoop rd1 left prev p =
        match skipTaintSetLoop rd2 left prev (p - base) with
        | none => none
        | some q => some (base + q)
  | 0, _, p, hGe, _ => by
    unfold skipTaintSetLoop; dsimp only
    rw [Nat.add_comm base (p - base), natSubAddCancel hGe]
  | left + 1, prev, p, hGe, hLe => by
    unfold skipTaintSetLoop; dsimp only
    have hP4 : p + 4 ≤ endPos := Nat.le_trans (by rw [Nat.mul_succ, Nat.add_comm (4 * left) 4, ← Nat.add_assoc]; exact Nat.le_add_right (p + 4) (4 * left)) hLe
    rw [readU32OracleShift rd1 rd2 base endPos p hGe hP4 hEq]
    cases Nat.blt prev (readU32Oracle rd2 (p - base)) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLe' : p + 4 + 4 * left ≤ endPos := by
        rw [Nat.mul_succ, Nat.add_comm (4 * left) 4, ← Nat.add_assoc] at hLe; exact hLe
      have ih := skipTaintSetLoopShift rd1 rd2 base endPos hEq left (readU32Oracle rd2 (p - base)) (p + 4)
        (Nat.le_trans hGe (Nat.le_add_right p 4)) hLe'
      rw [addSubBase hGe] at ih
      exact ih

private theorem skipTaintSetOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipTaintSetOracle rd1 p endPos =
      match skipTaintSetOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipTaintSetOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
    rw [readU32OracleShift rd1 rd2 base endPos p hGe hP4 hEq]
    rw [subEqShift (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
    cases hC : Nat.ble (readU32Oracle rd2 (p - base)) ((endPos - base - (p - base + 4)) / 4) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hMul : 4 * readU32Oracle rd2 (p - base) ≤ endPos - (p + 4) := by
        rw [subEqShift (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
        exact mul4LeOfLeDiv4 ((natBleTrueIff _ _).mp hC)
      cases hCnt : readU32Oracle rd2 (p - base) with
      | zero =>
        rw [Bool.true_and]; dsimp only
        rw [← addSubBase hGe, Nat.add_comm base, natSubAddCancel (Nat.le_trans hGe (Nat.le_add_right p 4))]
      | succ k =>
        dsimp only
        rw [hCnt] at hMul
        have hEnd : p + 4 + 4 * (k + 1) ≤ endPos := natAddLeOfSubLe hP4 hMul
        have hP8 : p + 4 + 4 ≤ endPos :=
          Nat.le_trans (by rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, ← Nat.add_assoc]; exact Nat.le_add_right _ _) hEnd
        rw [readU32OracleShift rd1 rd2 base endPos (p + 4) (Nat.le_trans hGe (Nat.le_add_right p 4)) hP8 hEq, addSubBase hGe]
        have hRest : p + 4 + 4 + 4 * k ≤ endPos := by
          rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, ← Nat.add_assoc] at hEnd; exact hEnd
        have hRes := skipTaintSetLoopShift rd1 rd2 base endPos hEq k (readU32Oracle rd2 (p - base + 4)) (p + 4 + 4)
          (Nat.le_trans hGe (Nat.le_add_right p 8)) hRest
        rw [addSubBase (Nat.le_trans hGe (Nat.le_add_right p 4)), addSubBase hGe] at hRes
        exact hRes

private theorem skipTaintOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipTaintOracle rd1 p endPos =
      match skipTaintOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipTaintOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  cases h1 : Nat.ble 1 (endPos - base - (p - base)) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hP1 : p + 1 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 1 _).mp h1)
    rw [hEq p hGe hP1]
    cases Nat.ble 1 (rd2 (p - base)) && Nat.ble (rd2 (p - base)) 4 with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [skipTaintSetOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 1) (Nat.le_trans hGe (Nat.le_succ p)) hP1,
          addSubBase hGe]
      cases hO1 : skipTaintSetOracle rd2 (p - base + 1) (endPos - base) with
      | none => rfl
      | some q1 =>
        dsimp only
        have ⟨_, hHi1⟩ := skipTaintSetOracleProgress hO1
        have hBq1 : base + q1 ≤ endPos := by
          have hA := Nat.add_le_add_left hHi1 base
          rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA
          exact hA
        have hRes := skipTaintSetOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q1) (Nat.le_add_right base q1) hBq1
        rw [natAddSubCancelLeft] at hRes
        exact hRes

private theorem skipLevelLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel p pending : Nat), base ≤ p → p ≤ endPos →
      skipLevelLoop rd1 endPos fuel p pending =
        match skipLevelLoop rd2 (endPos - base) fuel (p - base) pending with
        | none => none
        | some q => some (base + q)
  | f, p, 0, hGe, _ => by
    cases f <;> (unfold skipLevelLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _, _ + 1, _, _ => rfl
  | fuel + 1, p, pending + 1, hGe, hLe => by
    unfold skipLevelLoop
    rw [bltShift hGe hLe]
    cases hLtB : Nat.blt (p - base) (endPos - base) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLt : p < endPos := natBltTrueIff.mp ((bltShift hGe hLe).trans hLtB)
      have hP1 : p + 1 ≤ endPos := hLt
      rw [hEq p hGe hLt]
      have hSub1 : endPos - (p + 1) = endPos - base - (p - base + 1) := by
        rw [subEqShift (Nat.le_trans hGe (Nat.le_add_right p 1)) hP1, addSubBase hGe]
      cases rd2 (p - base) with
      | zero =>
        rw [hSub1]
        cases Nat.ble pending (endPos - base - (p - base + 1)) with
        | false => rfl
        | true =>
          dsimp only [cond]
          have ih := skipLevelLoopShift rd1 rd2 base endPos hBase hEq fuel (p + 1) pending (Nat.le_trans hGe (Nat.le_succ p)) hLt
          rw [addSubBase hGe] at ih; exact ih
      | succ t1 => cases t1 with
        | zero =>
          rw [hSub1]
          cases Nat.ble (pending + 1) (endPos - base - (p - base + 1)) with
          | false => rfl
          | true =>
            dsimp only [cond]
            have ih := skipLevelLoopShift rd1 rd2 base endPos hBase hEq fuel (p + 1) (pending + 1) (Nat.le_trans hGe (Nat.le_succ p)) hLt
            rw [addSubBase hGe] at ih; exact ih
        | succ t2 => cases t2 with
          | zero =>
            rw [hSub1]
            cases Nat.ble (pending + 2) (endPos - base - (p - base + 1)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              have ih := skipLevelLoopShift rd1 rd2 base endPos hBase hEq fuel (p + 1) (pending + 2) (Nat.le_trans hGe (Nat.le_succ p)) hLt
              rw [addSubBase hGe] at ih; exact ih
          | succ t3 => cases t3 with
            | zero =>
              rw [hSub1]
              cases Nat.ble (pending + 2) (endPos - base - (p - base + 1)) with
              | false => rfl
              | true =>
                dsimp only [cond]
                have ih := skipLevelLoopShift rd1 rd2 base endPos hBase hEq fuel (p + 1) (pending + 2) (Nat.le_trans hGe (Nat.le_succ p)) hLt
                rw [addSubBase hGe] at ih; exact ih
            | succ t4 => cases t4 with
              | zero =>
                rw [hSub1]
                cases hR4 : Nat.ble 4 (endPos - base - (p - base + 1)) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hP1 (hSub1.symm ▸ (natBleTrueIff 4 _).mp hR4)
                  have hSub5 : endPos - (p + 1 + 4) = endPos - base - (p - base + 1 + 4) := by
                    have hGe5 : base ≤ p + 1 + 4 := Nat.le_trans hGe (Nat.le_trans (Nat.le_add_right p 1) (Nat.le_add_right (p + 1) 4))
                    rw [subEqShift hGe5 hP5,
                        addSubBase (Nat.le_trans hGe (Nat.le_add_right p 1)), addSubBase hGe]
                  rw [hSub5]
                  cases Nat.ble pending (endPos - base - (p - base + 1 + 4)) with
                  | false => rfl
                  | true =>
                    dsimp only [cond]
                    have hGe5 : base ≤ p + 1 + 4 := Nat.le_trans hGe (Nat.le_trans (Nat.le_add_right p 1) (Nat.le_add_right (p + 1) 4))
                    have ih := skipLevelLoopShift rd1 rd2 base endPos hBase hEq fuel (p + 1 + 4) pending hGe5 hP5
                    rw [addSubBase (Nat.le_trans hGe (Nat.le_add_right p 1)), addSubBase hGe] at ih; exact ih
              | succ _ => rfl

private theorem skipLevelOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipLevelOracle rd1 p endPos =
      match skipLevelOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipLevelOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  exact skipLevelLoopShift rd1 rd2 base endPos hBase hEq (endPos - base - (p - base)) p 1 hGe hLe

private theorem skipConstraintsLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel left p : Nat), base ≤ p → p ≤ endPos →
      skipConstraintsLoop rd1 endPos fuel left p =
        match skipConstraintsLoop rd2 (endPos - base) fuel left (p - base) with
        | none => none
        | some q => some (base + q)
  | f, 0, p, hGe, _ => by cases f <;> (unfold skipConstraintsLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _ + 1, _, _, _ => rfl
  | fuel + 1, left + 1, p, hGe, hLe => by
    unfold skipConstraintsLoop
    rw [subEqShift hGe hLe]
    cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
      rw [skipLevelOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 4) (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
      cases hL : skipLevelOracle rd2 (p - base + 4) (endPos - base) with
      | none => rfl
      | some q1 =>
        dsimp only
        have ⟨_, hHi1⟩ := skipLevelOracleProgress hL
        have hBq1 : base + q1 ≤ endPos := by
          have hA := Nat.add_le_add_left hHi1 base
          rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
        have ih := skipConstraintsLoopShift rd1 rd2 base endPos hBase hMax hEq fuel left (base + q1) (Nat.le_add_right base q1) hBq1
        rw [natAddSubCancelLeft] at ih; exact ih

private theorem skipConstraintsOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipConstraintsOracle rd1 p endPos =
      match skipConstraintsOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipConstraintsOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
    rw [readU32OracleShift rd1 rd2 base endPos p hGe hP4 hEq,
        subEqShift (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
    have hRes := skipConstraintsLoopShift rd1 rd2 base endPos hBase hMax hEq
      (endPos - base - (p - base + 4)) (readU32Oracle rd2 (p - base)) (p + 4)
      (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4
    rw [addSubBase hGe] at hRes; exact hRes

private theorem skipLevelListLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel left p : Nat), base ≤ p → p ≤ endPos →
      skipLevelListLoop rd1 endPos fuel left p =
        match skipLevelListLoop rd2 (endPos - base) fuel left (p - base) with
        | none => none
        | some q => some (base + q)
  | f, 0, p, hGe, _ => by cases f <;> (unfold skipLevelListLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _ + 1, _, _, _ => rfl
  | fuel + 1, left + 1, p, hGe, hLe => by
    unfold skipLevelListLoop
    rw [skipLevelOracleShift rd1 rd2 base endPos hBase hMax hEq p hGe hLe]
    cases hL : skipLevelOracle rd2 (p - base) (endPos - base) with
    | none => rfl
    | some q1 =>
      dsimp only
      have ⟨_, hHi1⟩ := skipLevelOracleProgress hL
      have hBq1 : base + q1 ≤ endPos := by
        have hA := Nat.add_le_add_left hHi1 base
        rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
      have ih := skipLevelListLoopShift rd1 rd2 base endPos hBase hMax hEq fuel left (base + q1) (Nat.le_add_right base q1) hBq1
      rw [natAddSubCancelLeft] at ih; exact ih

private theorem skipTaintListLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel left p : Nat), base ≤ p → p ≤ endPos →
      skipTaintListLoop rd1 endPos fuel left p =
        match skipTaintListLoop rd2 (endPos - base) fuel left (p - base) with
        | none => none
        | some q => some (base + q)
  | f, 0, p, hGe, _ => by cases f <;> (unfold skipTaintListLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _ + 1, _, _, _ => rfl
  | fuel + 1, left + 1, p, hGe, hLe => by
    unfold skipTaintListLoop
    rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq p hGe hLe]
    cases hT : skipTaintOracle rd2 (p - base) (endPos - base) with
    | none => rfl
    | some q1 =>
      dsimp only
      have ⟨_, hHi1⟩ := skipTaintOracleProgress hT
      have hBq1 : base + q1 ≤ endPos := by
        have hA := Nat.add_le_add_left hHi1 base
        rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
      have ih := skipTaintListLoopShift rd1 rd2 base endPos hBase hMax hEq fuel left (base + q1) (Nat.le_add_right base q1) hBq1
      rw [natAddSubCancelLeft] at ih; exact ih

private theorem skipTermLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel p pending : Nat), base ≤ p → p ≤ endPos →
      skipTermLoop rd1 endPos fuel p pending =
        match skipTermLoop rd2 (endPos - base) fuel (p - base) pending with
        | none => none
        | some q => some (base + q)
  | f, p, 0, hGe, _ => by cases f <;> (unfold skipTermLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _, _ + 1, _, _ => rfl
  | fuel + 1, p, pending + 1, hGe, hLe => by
    unfold skipTermLoop
    rw [bltShift hGe hLe]
    cases hLtB : Nat.blt (p - base) (endPos - base) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLt : p < endPos := natBltTrueIff.mp ((bltShift hGe hLe).trans hLtB)
      rw [hEq p hGe hLt]
      have hGe1 : base ≤ p + 1 := Nat.le_trans hGe (Nat.le_succ p)
      have hSub1 : endPos - (p + 1) = endPos - base - (p - base + 1) := by
        rw [subEqShift hGe1 hLt, addSubBase hGe]
      have hBq : ∀ q, q ≤ endPos - base → base + q ≤ endPos := fun q hq => by
        have hA := Nat.add_le_add_left hq base
        rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
      cases rd2 (p - base) with
      | zero =>
        rw [skipLevelOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 1) hGe1 hLt, addSubBase hGe]
        cases hL : skipLevelOracle rd2 (p - base + 1) (endPos - base) with
        | none => rfl
        | some q2 =>
          dsimp only
          have ⟨_, hHi2⟩ := skipLevelOracleProgress hL
          have hS2 : endPos - (base + q2) = endPos - base - q2 := by
            rw [subEqShift (Nat.le_add_right base q2) (hBq q2 hHi2), natAddSubCancelLeft]
          rw [hS2]
          cases Nat.ble pending (endPos - base - q2) with
          | false => rfl
          | true =>
            dsimp only [cond]
            have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (base + q2) pending (Nat.le_add_right base q2) (hBq q2 hHi2)
            rw [natAddSubCancelLeft] at ih; exact ih
      | succ t1 => cases t1 with
        | zero =>
          rw [hSub1]
          cases h4 : Nat.ble 4 (endPos - base - (p - base + 1)) with
          | false => rfl
          | true =>
            dsimp only [cond]
            have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt (hSub1.symm ▸ (natBleTrueIff 4 _).mp h4)
            have hSub5 : endPos - (p + 1 + 4) = endPos - base - (p - base + 1 + 4) := by
              rw [subEqShift (Nat.le_trans hGe1 (Nat.le_add_right _ 4)) hP5, addSubBase hGe1, addSubBase hGe]
            rw [hSub5]
            cases Nat.ble pending (endPos - base - (p - base + 1 + 4)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (p + 1 + 4) pending (Nat.le_trans hGe1 (Nat.le_add_right _ 4)) hP5
              rw [addSubBase hGe1, addSubBase hGe] at ih; exact ih
        | succ t2 => cases t2 with
          | zero =>
            rw [hSub1]
            cases h8 : Nat.ble 8 (endPos - base - (p - base + 1)) with
            | false => rfl
            | true =>
              dsimp only [cond]
              have hP9 : p + 1 + 8 ≤ endPos := natAddLeOfSubLe hLt (hSub1.symm ▸ (natBleTrueIff 8 _).mp h8)
              have hP8 : p + 1 + 4 + 4 ≤ endPos := hP9
              rw [readU32OracleShift rd1 rd2 base endPos (p + 1 + 4) (Nat.le_trans hGe1 (Nat.le_add_right _ 4)) hP8 hEq,
                  addSubBase hGe1, addSubBase hGe]
              have hSub9 : endPos - (p + 1 + 8) = endPos - base - (p - base + 1 + 8) := by
                rw [subEqShift (Nat.le_trans hGe1 (Nat.le_add_right _ 8)) hP9, addSubBase hGe1, addSubBase hGe]
              rw [hSub9]
              have hLLs := skipLevelListLoopShift rd1 rd2 base endPos hBase hMax hEq
                (endPos - base - (p - base + 1 + 8)) (readU32Oracle rd2 (p - base + 1 + 4)) (p + 1 + 8)
                (Nat.le_trans hGe1 (Nat.le_add_right _ 8)) hP9
              rw [addSubBase hGe1, addSubBase hGe] at hLLs
              rw [hLLs]
              cases hLL : skipLevelListLoop rd2 (endPos - base) (endPos - base - (p - base + 1 + 8)) (readU32Oracle rd2 (p - base + 1 + 4)) (p - base + 1 + 8) with
              | none => rfl
              | some q3 =>
                dsimp only
                have ⟨_, hHi3⟩ := skipLevelListLoopProgress rd2 (endPos - base) _ _ _ _
                  (natLeOfAddLeAddRight (by rw [← addSubBase hGe, ← addSubBase hGe1, natSubAddCancel (Nat.le_trans hGe1 (Nat.le_add_right _ 8)), natSubAddCancel hBase]; exact hP9)) hLL
                have hBq3 := hBq q3 hHi3
                have hSub3 : endPos - (base + q3) = endPos - base - q3 := by
                  rw [subEqShift (Nat.le_add_right base q3) hBq3, natAddSubCancelLeft]
                rw [hSub3]
                cases h4 : Nat.ble 4 (endPos - base - q3) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  have hBq34 : base + q3 + 4 ≤ endPos := natAddLeOfSubLe hBq3 (hSub3.symm ▸ (natBleTrueIff 4 _).mp h4)
                  rw [readU32OracleShift rd1 rd2 base endPos (base + q3) (Nat.le_add_right base q3) hBq34 hEq, natAddSubCancelLeft]
                  have hSub4 : endPos - (base + q3 + 4) = endPos - base - (q3 + 4) := by
                    rw [subEqShift (Nat.le_trans (Nat.le_add_right base q3) (Nat.le_add_right _ 4)) hBq34,
                        addSubBase (Nat.le_add_right base q3), natAddSubCancelLeft]
                  rw [hSub4]
                  have hTLs := skipTaintListLoopShift rd1 rd2 base endPos hBase hMax hEq
                    (endPos - base - (q3 + 4)) (readU32Oracle rd2 q3) (base + q3 + 4)
                    (Nat.le_trans (Nat.le_add_right base q3) (Nat.le_add_right _ 4)) hBq34
                  rw [addSubBase (Nat.le_add_right base q3), natAddSubCancelLeft] at hTLs
                  rw [hTLs]
                  cases hTL : skipTaintListLoop rd2 (endPos - base) (endPos - base - (q3 + 4)) (readU32Oracle rd2 q3) (q3 + 4) with
                  | none => rfl
                  | some q5 =>
                    dsimp only
                    have ⟨_, hHi5⟩ := skipTaintListLoopProgress rd2 (endPos - base) _ _ _ _
                      (natAddLeOfSubLe hHi3 ((natBleTrueIff 4 _).mp h4)) hTL
                    have hBq5 := hBq q5 hHi5
                    have hSub5 : endPos - (base + q5) = endPos - base - q5 := by
                      rw [subEqShift (Nat.le_add_right base q5) hBq5, natAddSubCancelLeft]
                    rw [hSub5]
                    cases Nat.ble pending (endPos - base - q5) with
                    | false => rfl
                    | true =>
                      dsimp only [cond]
                      have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (base + q5) pending (Nat.le_add_right base q5) hBq5
                      rw [natAddSubCancelLeft] at ih; exact ih
          | succ t3 => cases t3 with
            | zero =>
              rw [bltShift hGe1 hLt, addSubBase hGe]
              cases hLt1 : Nat.blt (p - base + 1) (endPos - base) with
              | false => rfl
              | true =>
                dsimp only [cond]
                have hP2 : p + 1 < endPos := natBltTrueIff.mp ((bltShift hGe1 hLt).trans (addSubBase hGe ▸ hLt1))
                rw [hEq (p + 1) hGe1 hP2, addSubBase hGe]
                cases Nat.ble (rd2 (p - base + 1)) 7 with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 1 + 1) (Nat.le_trans hGe1 (Nat.le_succ _)) hP2,
                      addSubBase hGe1, addSubBase hGe]
                  cases hT1 : skipTaintOracle rd2 (p - base + 1 + 1) (endPos - base) with
                  | none => rfl
                  | some q2 =>
                    dsimp only
                    have ⟨_, hHi2⟩ := skipTaintOracleProgress hT1
                    have hBq2 := hBq q2 hHi2
                    rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q2) (Nat.le_add_right base q2) hBq2,
                        natAddSubCancelLeft]
                    cases hT2 : skipTaintOracle rd2 q2 (endPos - base) with
                    | none => rfl
                    | some q3 =>
                      dsimp only
                      have ⟨_, hHi3⟩ := skipTaintOracleProgress hT2
                      have hBq3 := hBq q3 hHi3
                      have hSub3 : endPos - (base + q3) = endPos - base - q3 := by
                        rw [subEqShift (Nat.le_add_right base q3) hBq3, natAddSubCancelLeft]
                      rw [hSub3]
                      cases Nat.ble (pending + 2) (endPos - base - q3) with
                      | false => rfl
                      | true =>
                        dsimp only [cond]
                        have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (base + q3) (pending + 2) (Nat.le_add_right base q3) hBq3
                        rw [natAddSubCancelLeft] at ih; exact ih
            | succ t4 => cases t4 with
              | zero =>
                rw [bltShift hGe1 hLt, addSubBase hGe]
                cases hLt1 : Nat.blt (p - base + 1) (endPos - base) with
                | false => rfl
                | true =>
                  dsimp only [cond]
                  have hP2 : p + 1 < endPos := natBltTrueIff.mp ((bltShift hGe1 hLt).trans (addSubBase hGe ▸ hLt1))
                  rw [hEq (p + 1) hGe1 hP2, addSubBase hGe]
                  cases Nat.ble (rd2 (p - base + 1)) 7 with
                  | false => rfl
                  | true =>
                    dsimp only [cond]
                    rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 1 + 1) (Nat.le_trans hGe1 (Nat.le_succ _)) hP2,
                        addSubBase hGe1, addSubBase hGe]
                    cases hT1 : skipTaintOracle rd2 (p - base + 1 + 1) (endPos - base) with
                    | none => rfl
                    | some q2 =>
                      dsimp only
                      have ⟨_, hHi2⟩ := skipTaintOracleProgress hT1
                      have hBq2 := hBq q2 hHi2
                      rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q2) (Nat.le_add_right base q2) hBq2,
                          natAddSubCancelLeft]
                      cases hT2 : skipTaintOracle rd2 q2 (endPos - base) with
                      | none => rfl
                      | some q3 =>
                        dsimp only
                        have ⟨_, hHi3⟩ := skipTaintOracleProgress hT2
                        have hBq3 := hBq q3 hHi3
                        have hSub3 : endPos - (base + q3) = endPos - base - q3 := by
                          rw [subEqShift (Nat.le_add_right base q3) hBq3, natAddSubCancelLeft]
                        rw [hSub3]
                        cases Nat.ble (pending + 2) (endPos - base - q3) with
                        | false => rfl
                        | true =>
                          dsimp only [cond]
                          have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (base + q3) (pending + 2) (Nat.le_add_right base q3) hBq3
                          rw [natAddSubCancelLeft] at ih; exact ih
              | succ t5 => cases t5 with
                | zero =>
                  rw [hSub1]
                  cases Nat.ble (pending + 2) (endPos - base - (p - base + 1)) with
                  | false => rfl
                  | true =>
                    dsimp only [cond]
                    have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (p + 1) (pending + 2) hGe1 hLt
                    rw [addSubBase hGe] at ih; exact ih
                | succ t6 => cases t6 with
                  | zero =>
                    rw [hSub1]
                    cases Nat.ble (pending + 3) (endPos - base - (p - base + 1)) with
                    | false => rfl
                    | true =>
                      dsimp only [cond]
                      have ih := skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq fuel (p + 1) (pending + 3) hGe1 hLt
                      rw [addSubBase hGe] at ih; exact ih
                  | succ _ => rfl

private theorem skipTermOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipTermOracle rd1 p endPos =
      match skipTermOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipTermOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [subEqShift hGe hLe]
  exact skipTermLoopShift rd1 rd2 base endPos hBase hMax hEq (endPos - base - (p - base)) p 1 hGe hLe

private theorem skipBoolOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipBoolOracle rd1 p endPos =
      match skipBoolOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipBoolOracle
  rw [bltShift hGe hLe]
  cases hLtB : Nat.blt (p - base) (endPos - base) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hLt : p < endPos := natBltTrueIff.mp ((bltShift hGe hLe).trans hLtB)
    rw [hEq p hGe hLt]
    cases Nat.ble (rd2 (p - base)) 1 with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [← addSubBase hGe, Nat.add_comm base, natSubAddCancel (Nat.le_trans hGe (Nat.le_succ p))]

private theorem skipArityOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipArityOracle rd1 p endPos =
      match skipArityOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipArityOracle
  rw [subEqShift hGe hLe]
  cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
    rw [readU32OracleShift rd1 rd2 base endPos p hGe hP4 hEq]
    cases Nat.ble (readU32Oracle rd2 (p - base)) maxArityVal with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [← addSubBase hGe, Nat.add_comm base, natSubAddCancel (Nat.le_trans hGe (Nat.le_add_right p 4))]

private theorem skipCtorsLoopShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base)) :
    ∀ (fuel left p : Nat), base ≤ p → p ≤ endPos →
      skipCtorsLoop rd1 endPos fuel left p =
        match skipCtorsLoop rd2 (endPos - base) fuel left (p - base) with
        | none => none
        | some q => some (base + q)
  | f, 0, p, hGe, _ => by cases f <;> (unfold skipCtorsLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _ + 1, _, _, _ => rfl
  | fuel + 1, left + 1, p, hGe, hLe => by
    unfold skipCtorsLoop
    rw [subEqShift hGe hLe]
    cases h4 : Nat.ble 4 (endPos - base - (p - base)) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((subEqShift hGe hLe).symm ▸ (natBleTrueIff 4 _).mp h4)
      have hBq : ∀ q, q ≤ endPos - base → base + q ≤ endPos := fun q hq => by
        have hA := Nat.add_le_add_left hq base
        rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
      rw [skipStrOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 4) (Nat.le_trans hGe (Nat.le_add_right p 4)) hP4, addSubBase hGe]
      cases hS : skipStrOracle rd2 (p - base + 4) (endPos - base) with
      | none => rfl
      | some q1 =>
        dsimp only
        have ⟨_, hHi1⟩ := skipStrOracleProgress hS
        rw [skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1), natAddSubCancelLeft]
        cases hT : skipTermOracle rd2 q1 (endPos - base) with
        | none => rfl
        | some q2 =>
          dsimp only
          have ⟨_, hHi2⟩ := skipTermOracleProgress hT
          have ih := skipCtorsLoopShift rd1 rd2 base endPos hBase hMax hEq fuel left (base + q2) (Nat.le_add_right base q2) (hBq q2 hHi2)
          rw [natAddSubCancelLeft] at ih; exact ih

private theorem skipDeclOracleShift (rd1 rd2 : Nat → Nat) (base endPos : Nat)
    (hBase : base ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < endPos → rd1 q = rd2 (q - base))
    (p : Nat) (hGe : base ≤ p) (hLe : p ≤ endPos) :
    skipDeclOracle rd1 p endPos =
      match skipDeclOracle rd2 (p - base) (endPos - base) with
      | none => none
      | some q => some (base + q) := by
  unfold skipDeclOracle
  have hEndSub : endPos - base ≤ maxDcertBytes := Nat.le_trans (natSubLeLeft endPos base) hMax
  have hPSubLe : p - base ≤ endPos - base :=
    natLeOfAddLeAddRight (by rw [natSubAddCancel hGe, natSubAddCancel hBase]; exact hLe)
  have hBq : ∀ q, q ≤ endPos - base → base + q ≤ endPos := fun q hq => by
    have hA := Nat.add_le_add_left hq base
    rw [Nat.add_comm base (endPos - base), natSubAddCancel hBase] at hA; exact hA
  rw [natBleOfLe hLe, natBleOfLe hMax,
      natBleOfLe hPSubLe, natBleOfLe hEndSub]
  dsimp only [Bool.and_self, cond]
  rw [bltShift hGe hLe]
  cases hLtB : Nat.blt (p - base) (endPos - base) with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hLt : p < endPos := natBltTrueIff.mp ((bltShift hGe hLe).trans hLtB)
    rw [hEq p hGe hLt]
    cases hTg : Nat.ble 1 (rd2 (p - base)) && Nat.ble (rd2 (p - base)) 5 with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hGe1 : base ≤ p + 1 := Nat.le_trans hGe (Nat.le_succ p)
      have hSub1 : endPos - (p + 1) = endPos - base - (p - base + 1) := by
        rw [subEqShift hGe1 hLt, addSubBase hGe]
      rw [hSub1]
      cases h4 : Nat.ble 4 (endPos - base - (p - base + 1)) with
      | false => rfl
      | true =>
        dsimp only [cond]
        have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hLt (hSub1.symm ▸ (natBleTrueIff 4 _).mp h4)
        rw [skipStrOracleShift rd1 rd2 base endPos hBase hMax hEq (p + 1 + 4) (Nat.le_trans hGe1 (Nat.le_add_right _ 4)) hP5,
            addSubBase hGe1, addSubBase hGe]
        cases hNm : skipStrOracle rd2 (p - base + 1 + 4) (endPos - base) with
        | none => rfl
        | some q1 =>
          dsimp only
          have ⟨_, hHi1⟩ := skipStrOracleProgress hNm
          cases hTag : rd2 (p - base) with
          | zero => rw [hTag] at hTg; cases hTg
          | succ t1 => cases t1 with
            | zero =>
              dsimp only
              rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1), natAddSubCancelLeft]
              cases hA1 : skipArityOracle rd2 q1 (endPos - base) with | none => rfl | some q2 =>
              dsimp only; have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hA1
              rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q2) (Nat.le_add_right base q2) (hBq q2 hHi2), natAddSubCancelLeft]
              cases hA2 : skipArityOracle rd2 q2 (endPos - base) with | none => rfl | some q3 =>
              dsimp only; have ⟨_, hHi3⟩ := skipArityOracleProgress hHi2 hA2
              rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q3) (Nat.le_add_right base q3) (hBq q3 hHi3), natAddSubCancelLeft]
              cases hEf : skipTaintOracle rd2 q3 (endPos - base) with | none => rfl | some q4 =>
              dsimp only; have ⟨_, hHi4⟩ := skipTaintOracleProgress hEf
              rw [skipBoolOracleShift rd1 rd2 base endPos hEq (base + q4) (Nat.le_add_right base q4) (hBq q4 hHi4), natAddSubCancelLeft]
              cases hB1 : skipBoolOracle rd2 q4 (endPos - base) with | none => rfl | some q5 =>
              dsimp only; have ⟨_, hHi5⟩ := skipBoolOracleProgress hB1
              rw [skipBoolOracleShift rd1 rd2 base endPos hEq (base + q5) (Nat.le_add_right base q5) (hBq q5 hHi5), natAddSubCancelLeft]
              cases hB2 : skipBoolOracle rd2 q5 (endPos - base) with | none => rfl | some q6 =>
              dsimp only; have ⟨_, hHi6⟩ := skipBoolOracleProgress hB2
              rw [skipConstraintsOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q6) (Nat.le_add_right base q6) (hBq q6 hHi6), natAddSubCancelLeft]
              cases hCs : skipConstraintsOracle rd2 q6 (endPos - base) with | none => rfl | some q7 =>
              dsimp only; have ⟨_, hHi7⟩ := skipConstraintsOracleProgress hCs
              rw [skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q7) (Nat.le_add_right base q7) (hBq q7 hHi7), natAddSubCancelLeft]
              cases hTy : skipTermOracle rd2 q7 (endPos - base) with | none => rfl | some q8 =>
              dsimp only; have ⟨_, hHi8⟩ := skipTermOracleProgress hTy
              have hRes := skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q8) (Nat.le_add_right base q8) (hBq q8 hHi8)
              rw [natAddSubCancelLeft] at hRes; exact hRes
            | succ t2 => cases t2 with
              | zero =>
                dsimp only
                rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1), natAddSubCancelLeft]
                cases hA1 : skipArityOracle rd2 q1 (endPos - base) with | none => rfl | some q2 =>
                dsimp only; have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hA1
                rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q2) (Nat.le_add_right base q2) (hBq q2 hHi2), natAddSubCancelLeft]
                cases hA2 : skipArityOracle rd2 q2 (endPos - base) with | none => rfl | some q3 =>
                dsimp only; have ⟨_, hHi3⟩ := skipArityOracleProgress hHi2 hA2
                rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q3) (Nat.le_add_right base q3) (hBq q3 hHi3), natAddSubCancelLeft]
                cases hEf : skipTaintOracle rd2 q3 (endPos - base) with | none => rfl | some q4 =>
                dsimp only; have ⟨_, hHi4⟩ := skipTaintOracleProgress hEf
                rw [skipBoolOracleShift rd1 rd2 base endPos hEq (base + q4) (Nat.le_add_right base q4) (hBq q4 hHi4), natAddSubCancelLeft]
                cases hB1 : skipBoolOracle rd2 q4 (endPos - base) with | none => rfl | some q5 =>
                dsimp only; have ⟨_, hHi5⟩ := skipBoolOracleProgress hB1
                rw [skipConstraintsOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q5) (Nat.le_add_right base q5) (hBq q5 hHi5), natAddSubCancelLeft]
                cases hCs : skipConstraintsOracle rd2 q5 (endPos - base) with | none => rfl | some q6 =>
                dsimp only; have ⟨_, hHi6⟩ := skipConstraintsOracleProgress hCs
                rw [skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q6) (Nat.le_add_right base q6) (hBq q6 hHi6), natAddSubCancelLeft]
                cases hTy : skipTermOracle rd2 q6 (endPos - base) with | none => rfl | some q7 =>
                dsimp only; have ⟨_, hHi7⟩ := skipTermOracleProgress hTy
                have hRes := skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q7) (Nat.le_add_right base q7) (hBq q7 hHi7)
                rw [natAddSubCancelLeft] at hRes; exact hRes
              | succ t3 => cases t3 with
                | zero =>
                  dsimp only
                  rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1), natAddSubCancelLeft]
                  cases hA1 : skipArityOracle rd2 q1 (endPos - base) with | none => rfl | some q2 =>
                  dsimp only; have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hA1
                  rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q2) (Nat.le_add_right base q2) (hBq q2 hHi2), natAddSubCancelLeft]
                  cases hA2 : skipArityOracle rd2 q2 (endPos - base) with | none => rfl | some q3 =>
                  dsimp only; have ⟨_, hHi3⟩ := skipArityOracleProgress hHi2 hA2
                  rw [skipTaintOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q3) (Nat.le_add_right base q3) (hBq q3 hHi3), natAddSubCancelLeft]
                  cases hEf : skipTaintOracle rd2 q3 (endPos - base) with | none => rfl | some q4 =>
                  dsimp only; have ⟨_, hHi4⟩ := skipTaintOracleProgress hEf
                  rw [skipArityOracleShift rd1 rd2 base endPos hEq (base + q4) (Nat.le_add_right base q4) (hBq q4 hHi4), natAddSubCancelLeft]
                  cases hNp : skipArityOracle rd2 q4 (endPos - base) with | none => rfl | some q5 =>
                  dsimp only; have ⟨_, hHi5⟩ := skipArityOracleProgress hHi4 hNp
                  have hSub5 : endPos - (base + q5) = endPos - base - q5 := by
                    rw [subEqShift (Nat.le_add_right base q5) (hBq q5 hHi5), natAddSubCancelLeft]
                  rw [hSub5]
                  cases h8 : Nat.ble 8 (endPos - base - q5) with | false => rfl | true =>
                  dsimp only [cond]
                  have hBq58 : base + q5 + 8 ≤ endPos := natAddLeOfSubLe (hBq q5 hHi5) (hSub5.symm ▸ (natBleTrueIff 8 _).mp h8)
                  rw [skipStrOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q5 + 8) (Nat.le_trans (Nat.le_add_right base q5) (Nat.le_add_right _ 8)) hBq58,
                      addSubBase (Nat.le_add_right base q5), natAddSubCancelLeft]
                  cases hRn : skipStrOracle rd2 (q5 + 8) (endPos - base) with | none => rfl | some q6 =>
                  dsimp only; have ⟨_, hHi6⟩ := skipStrOracleProgress hRn
                  rw [skipConstraintsOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q6) (Nat.le_add_right base q6) (hBq q6 hHi6), natAddSubCancelLeft]
                  cases hCs : skipConstraintsOracle rd2 q6 (endPos - base) with | none => rfl | some q7 =>
                  dsimp only; have ⟨_, hHi7⟩ := skipConstraintsOracleProgress hCs
                  rw [skipTermOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q7) (Nat.le_add_right base q7) (hBq q7 hHi7), natAddSubCancelLeft]
                  cases hTy : skipTermOracle rd2 q7 (endPos - base) with | none => rfl | some q8 =>
                  dsimp only; have ⟨_, hHi8⟩ := skipTermOracleProgress hTy
                  have hSub8 : endPos - (base + q8) = endPos - base - q8 := by
                    rw [subEqShift (Nat.le_add_right base q8) (hBq q8 hHi8), natAddSubCancelLeft]
                  rw [hSub8]
                  cases hC4 : Nat.ble 4 (endPos - base - q8) with | false => rfl | true =>
                  dsimp only [cond]
                  have hBq84 : base + q8 + 4 ≤ endPos := natAddLeOfSubLe (hBq q8 hHi8) (hSub8.symm ▸ (natBleTrueIff 4 _).mp hC4)
                  rw [readU32OracleShift rd1 rd2 base endPos (base + q8) (Nat.le_add_right base q8) hBq84 hEq, natAddSubCancelLeft]
                  cases Nat.ble (readU32Oracle rd2 q8) maxArityVal with | false => rfl | true =>
                  dsimp only [cond]
                  have hSub84 : endPos - (base + q8 + 4) = endPos - base - (q8 + 4) := by
                    rw [subEqShift (Nat.le_trans (Nat.le_add_right base q8) (Nat.le_add_right _ 4)) hBq84,
                        addSubBase (Nat.le_add_right base q8), natAddSubCancelLeft]
                  rw [hSub84]
                  have hRes := skipCtorsLoopShift rd1 rd2 base endPos hBase hMax hEq
                    (endPos - base - (q8 + 4)) (readU32Oracle rd2 q8) (base + q8 + 4)
                    (Nat.le_trans (Nat.le_add_right base q8) (Nat.le_add_right _ 4)) hBq84
                  rw [addSubBase (Nat.le_add_right base q8), natAddSubCancelLeft] at hRes; exact hRes
                | succ t4 => cases t4 with
                  | zero =>
                    dsimp only
                    rw [skipStrOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1), natAddSubCancelLeft]
                    cases hSum : skipStrOracle rd2 q1 (endPos - base) with | none => rfl | some q2 =>
                    dsimp only; have ⟨_, hHi2⟩ := skipStrOracleProgress hSum
                    have hRes := skipBoolOracleShift rd1 rd2 base endPos hEq (base + q2) (Nat.le_add_right base q2) (hBq q2 hHi2)
                    rw [natAddSubCancelLeft] at hRes; exact hRes
                  | succ t5 => cases t5 with
                    | zero =>
                      dsimp only
                      have hRes := skipStrOracleShift rd1 rd2 base endPos hBase hMax hEq (base + q1) (Nat.le_add_right base q1) (hBq q1 hHi1)
                      rw [natAddSubCancelLeft] at hRes; exact hRes
                    | succ _ => rw [hTag] at hTg; cases hTg

private theorem parseDeclsLoopShift (rd1 rd2 : Nat → Nat) (base payloadEnd : Nat)
    (hBase : base ≤ payloadEnd) (hMax : payloadEnd ≤ maxDcertBytes)
    (hEq : ∀ q, base ≤ q → q < payloadEnd → rd1 q = rd2 (q - base)) :
    ∀ (fuel left p : Nat) (acc : DeclTallies), base ≤ p → p ≤ payloadEnd →
      parseDeclsLoop rd1 payloadEnd fuel left p acc =
        match parseDeclsLoop rd2 (payloadEnd - base) fuel left (p - base) acc with
        | none => none
        | some (q, acc') => some (base + q, acc')
  | f, 0, p, acc, hGe, _ => by
    cases f <;> (unfold parseDeclsLoop; dsimp only; rw [Nat.add_comm base, natSubAddCancel hGe])
  | 0, _ + 1, _, _, _, _ => rfl
  | fuel + 1, left + 1, p, acc, hGe, hLe => by
    unfold parseDeclsLoop
    rw [bltShift hGe hLe]
    cases hLtB : Nat.blt (p - base) (payloadEnd - base) with
    | false => rfl
    | true =>
      dsimp only [cond]
      have hLt : p < payloadEnd := natBltTrueIff.mp ((bltShift hGe hLe).trans hLtB)
      rw [hEq p hGe hLt, skipDeclOracleShift rd1 rd2 base payloadEnd hBase hMax hEq p hGe hLe]
      cases hD : skipDeclOracle rd2 (p - base) (payloadEnd - base) with
      | none => rfl
      | some q1 =>
        dsimp only
        have ⟨_, hHi1⟩ := skipDeclOracleProgress hD
        have hBq1 : base + q1 ≤ payloadEnd := by
          have hA := Nat.add_le_add_left hHi1 base
          rw [Nat.add_comm base (payloadEnd - base), natSubAddCancel hBase] at hA; exact hA
        have ih := parseDeclsLoopShift rd1 rd2 base payloadEnd hBase hMax hEq fuel left (base + q1)
          (bumpTally (rd2 (p - base)) acc) (Nat.le_add_right base q1) hBq1
        rw [natAddSubCancelLeft] at ih; exact ih

/-- Shift invariance: parsing `[inPtr, inPtr + len)` in `mem` produces the exact same `DcertSummary`
    (with `trailerOffset` shifted by `+ inPtr`) as `parseDcertSpec (memSlice mem inPtr len)`. -/
private theorem parseDcertOracleMemSliceEq (mem : WMem) (inPtr len : Nat)
    (hIn : inPtr ≤ maxDcertBytes) (hLen : len ≤ maxDcertBytes) (hEnd : inPtr + len ≤ maxDcertBytes) :
    parseDcertOracle (memByte mem) inPtr len =
      match parseDcertSpec (memSlice mem inPtr len) with
      | none => none
      | some s => some { s with trailerOffset := inPtr + s.payloadBytes } := by
  unfold parseDcertSpec parseDcertOracle
  rw [memSliceLength mem inPtr len, Nat.zero_add]
  rw [natBleOfLe hIn, natBleOfLe hLen, natBleOfLe hEnd,
      natBleOfLe (Nat.zero_le maxDcertBytes)]
  dsimp only [Bool.true_and, Bool.and_true]
  cases h50 : Nat.ble minDcertBytes len with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hLen50 : 50 ≤ len := (natBleTrueIff 50 len).mp h50
    have hEq : ∀ q, inPtr ≤ q → q < inPtr + len → memByte mem q = listByte (memSlice mem inPtr len) (q - inPtr) :=
      fun q h1 h2 => (listByteMemSlice h1 h2).symm
    have hMagic : magicOkOracle (memByte mem) inPtr = magicOkOracle (listByte (memSlice mem inPtr len)) 0 := by
      unfold magicOkOracle
      have h0 : inPtr < inPtr + len := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 49)) (Nat.add_le_add_left hLen50 inPtr)
      have h1 : inPtr + 1 < inPtr + len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (natBltTrueIff.mp rfl : 1 < 50) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h2 : inPtr + 2 < inPtr + len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (natBltTrueIff.mp rfl : 2 < 50) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h3 : inPtr + 3 < inPtr + len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (natBltTrueIff.mp rfl : 3 < 50) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h4 : inPtr + 4 < inPtr + len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (natBltTrueIff.mp rfl : 4 < 50) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h5 : inPtr + 5 < inPtr + len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (natBltTrueIff.mp rfl : 5 < 50) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      rw [hEq inPtr (Nat.le_refl _) h0, Nat.sub_self,
          hEq (inPtr + 1) (Nat.le_add_right _ 1) h1, natAddSubCancelLeft,
          hEq (inPtr + 2) (Nat.le_add_right _ 2) h2, natAddSubCancelLeft,
          hEq (inPtr + 3) (Nat.le_add_right _ 3) h3, natAddSubCancelLeft,
          hEq (inPtr + 4) (Nat.le_add_right _ 4) h4, natAddSubCancelLeft,
          hEq (inPtr + 5) (Nat.le_add_right _ 5) h5, natAddSubCancelLeft]
    rw [hMagic]
    cases magicOkOracle (listByte (memSlice mem inPtr len)) 0 with
    | false => rfl
    | true =>
      dsimp only [cond]
      have h10 : inPtr + 6 + 4 ≤ inPtr + len :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 10 50 |>.mp rfl) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h14 : inPtr + 10 + 4 ≤ inPtr + len :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 14 50 |>.mp rfl) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      have h18 : inPtr + 14 + 4 ≤ inPtr + len :=
        Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 18 50 |>.mp rfl) inPtr) (Nat.add_le_add_left hLen50 inPtr)
      rw [readU32OracleShift _ _ inPtr (inPtr + len) (inPtr + 6) (Nat.le_add_right _ 6) h10 hEq, natAddSubCancelLeft]
      cases natEq (readU32Oracle (listByte (memSlice mem inPtr len)) 6) 1 with
      | false => rfl
      | true =>
        dsimp only [cond]
        rw [readU32OracleShift _ _ inPtr (inPtr + len) (inPtr + 10) (Nat.le_add_right _ 10) h14 hEq, natAddSubCancelLeft,
            readU32OracleShift _ _ inPtr (inPtr + len) (inPtr + 14) (Nat.le_add_right _ 14) h18 hEq, natAddSubCancelLeft]
        have hPbGe18 : 18 ≤ len - 32 := natLtOfSub (by rw [Nat.add_comm]; exact hLen50)
        have hPeMax : inPtr + (len - 32) ≤ maxDcertBytes :=
          Nat.le_trans (Nat.add_le_add_left (natSubLeLeft len 32) inPtr) hEnd
        have hPeLe : inPtr + (len - 32) ≤ inPtr + len := Nat.add_le_add_left (natSubLeLeft len 32) inPtr
        have hSubStart : inPtr + (len - 32) - (inPtr + 18) = len - 32 - 18 := by
          rw [subEqShift (Nat.le_add_right inPtr 18) (Nat.add_le_add_left hPbGe18 inPtr), natAddSubCancelLeft, natAddSubCancelLeft]
        rw [hSubStart]
        have hLoop := parseDeclsLoopShift (memByte mem) (listByte (memSlice mem inPtr len))
          inPtr (inPtr + (len - 32)) (Nat.le_add_right _ _) hPeMax
          (fun q hq1 hq2 => hEq q hq1 (Nat.lt_of_lt_of_le hq2 hPeLe))
          (len - 32 - 18) (readU32Oracle (listByte (memSlice mem inPtr len)) 14) (inPtr + 18)
          { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 }
          (Nat.le_add_right _ 18) (Nat.add_le_add_left hPbGe18 inPtr)
        rw [natAddSubCancelLeft, natAddSubCancelLeft] at hLoop
        rw [hLoop, Nat.zero_add, Nat.zero_add]
        cases parseDeclsLoop (listByte (memSlice mem inPtr len)) (len - 32) (len - 32 - 18)
            (readU32Oracle (listByte (memSlice mem inPtr len)) 14) 18
            { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 } with
        | none => rfl
        | some res =>
          cases res with
          | mk endCur acc =>
            dsimp only
            have hEqEnd : natEq (inPtr + endCur) (inPtr + (len - 32)) = natEq endCur (len - 32) := by
              cases h1 : natEq endCur (len - 32) with
              | true => rw [natEqTrueIff.mp h1]; exact natEqRefl _
              | false =>
                apply natEqFalseIff.mpr; intro hAdd
                have h2 : endCur + inPtr = (len - 32) + inPtr := by rw [Nat.add_comm endCur, Nat.add_comm (len - 32)]; exact hAdd
                exact natEqFalseIff.mp h1 (Nat.le_antisymm (natLeOfAddLeAddRight (Nat.le_of_eq h2)) (natLeOfAddLeAddRight (Nat.le_of_eq h2.symm)))
            rw [hEqEnd]
            cases natEq endCur (len - 32) with
            | false => rfl
            | true => rfl

/-! ## 4. Extra WASM Primitive Step Lemmas & Reusable Combinators -/

private theorem execI32Sub (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b ≤ a) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Sub] =
      .normal { stack := .i32 (a - b) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (i32Mask a + (u32Mod - i32Mask b)) = a - b := i32SubExact ha hb
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (i32Mask a + (u32Mod - i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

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
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wNe (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem execI32LeU (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32LeU] =
      .normal { stack := .i32 (cond (Nat.ble a b) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : i32Mask (wLeU (i32Mask a) (i32Mask b)) = cond (Nat.ble a b) 1 0 := by
    rw [i32MaskId ha, i32MaskId hb]; exact i32MaskCondBool _
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wLeU (i32Mask a) (i32Mask b))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem execI32Eqz (mod : WModule) (fuel a : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) :
    execInstrs mod fuel { stack := .i32 a :: rest, locals := locals, mem := mem } [.i32Eqz] =
      .normal { stack := .i32 (cond (natEq a 0) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hMod : wEqz (i32Mask a) = cond (natEq a 0) 1 0 := by
    rw [i32MaskId ha]; rfl
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (wEqz (i32Mask a)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (wEqz (i32Mask a)) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem execI32And255 (mod : WModule) (fuel a : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) :
    execInstrs mod fuel { stack := .i32 255 :: .i32 a :: rest, locals := locals, mem := mem } [.i32And] =
      .normal { stack := .i32 (a % 256) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have h255 : 255 < u32Mod := natBltTrueIff.mp rfl
  have hMod : i32Mask (bitAnd32 (i32Mask a) (i32Mask 255)) = a % 256 := by
    rw [i32MaskId ha, i32MaskId h255, bitAnd32Mask255 a]
    exact i32MaskId (Nat.lt_trans (Nat.mod_lt a (Nat.zero_lt_succ 255)) (natBltTrueIff.mp rfl))
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitAnd32 (i32Mask a) (i32Mask 255))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (bitAnd32 (i32Mask a) (i32Mask 255))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem execI32ShrU2 (mod : WModule) (fuel a : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) :
    execInstrs mod fuel { stack := .i32 2 :: .i32 a :: rest, locals := locals, mem := mem } [.i32ShrU] =
      .normal { stack := .i32 (a / 4) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have h2 : 2 < u32Mod := natBltTrueIff.mp rfl
  have hMod : i32Mask (wShrU32 (i32Mask a) (i32Mask 2)) = a / 4 := by
    rw [i32MaskId ha, i32MaskId h2, wShrU32By2 ha]
    have hLt : a / 4 < u32Mod := by
      have h1 := wShrU32Lt a 2; rw [wShrU32By2 ha] at h1; exact h1
    exact i32MaskId hLt
  cases fuel with
  | zero =>
    change WStepResult.normal { stack := .i32 (i32Mask (wShrU32 (i32Mask a) (i32Mask 2))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]
  | succ _ =>
    change WStepResult.normal { stack := .i32 (i32Mask (wShrU32 (i32Mask a) (i32Mask 2))) :: rest, locals := locals, mem := mem } = _
    rw [hMod]

private theorem execI32Load (mod : WModule) (fuel off base v : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hBase : base < u32Mod) (hLoad : loadU32LE mem (base + off) = some v) :
    execInstrs mod fuel { stack := .i32 base :: rest, locals := locals, mem := mem } [.i32Load off] =
      .normal { stack := .i32 v :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  have hAux : ∀ rnf, execInstrAux mod rnf (.i32Load off) { stack := .i32 base :: rest, locals := locals, mem := mem } =
      .normal { stack := .i32 v :: rest, locals := locals, mem := mem } := by
    intro rnf
    change (match loadU32LE mem (i32Mask base + off) with
      | some v => WStepResult.normal { stack := .i32 v :: rest, locals := locals, mem := mem }
      | none => .trap) = _
    rw [i32MaskId hBase, hLoad]
  cases fuel with
  | zero => exact hAux _
  | succ _ => exact hAux _

private theorem execI32Store (mod : WModule) (fuel off base val : Nat)
    (rest locals : List WVal) (mem mem' : WMem)
    (hBase : base < u32Mod) (hVal : val < u32Mod)
    (hStore : storeU32LE mem (base + off) val = some mem') :
    execInstrs mod fuel { stack := .i32 val :: .i32 base :: rest, locals := locals, mem := mem } [.i32Store off] =
      .normal { stack := rest, locals := locals, mem := mem' } := by
  rw [execInstrsSingleton]
  have hAux : ∀ rnf, execInstrAux mod rnf (.i32Store off) { stack := .i32 val :: .i32 base :: rest, locals := locals, mem := mem } =
      .normal { stack := rest, locals := locals, mem := mem' } := by
    intro rnf
    change (match storeU32LE mem (i32Mask base + off) (i32Mask val) with
      | some m' => WStepResult.normal { stack := rest, locals := locals, mem := m' }
      | none => .trap) = _
    rw [i32MaskId hBase, i32MaskId hVal, hStore]
  cases fuel with
  | zero => exact hAux _
  | succ _ => exact hAux _

private theorem execBlockNormal (mod : WModule) (fuel : Nat) (body : List WInstr) (st st' : WState)
    (h : execInstrs mod fuel st body = .normal st') :
    execInstrs mod fuel st [.block .empty body] = .normal st' := by
  rw [execBlock, h]; rfl

private theorem execBlockBranch0 (mod : WModule) (fuel : Nat) (body : List WInstr) (st st' : WState)
    (h : execInstrs mod fuel st body = .branch 0 st') :
    execInstrs mod fuel st [.block .empty body] = .normal { stack := st.stack, locals := st'.locals, mem := st'.mem } := by
  rw [execBlock, h]; rfl

private theorem execBlockRet (mod : WModule) (fuel : Nat) (body : List WInstr) (st st' : WState)
    (h : execInstrs mod fuel st body = .ret st') :
    execInstrs mod fuel st [.block .empty body] = .ret st' := by
  rw [execBlock, h]; rfl

private theorem execInstrsAppendBranch (mod : WModule) (fuel d : Nat) (xs ys : List WInstr) (st st' : WState)
    (h : execInstrs mod fuel st xs = .branch d st') :
    execInstrs mod fuel st (xs ++ ys) = .branch d st' := by
  rw [execInstrsAppend, h]

private theorem loadU32LEOfBound {mem : WMem} {p : Nat} (hP : 1 ≤ mem.pages) (hLe : p + 4 ≤ pageBytes) :
    loadU32LE mem p = some (readU32Oracle (memByte mem) p) := by
  unfold loadU32LE
  rw [natBleOfLe (Nat.le_trans hLe (pageBytesLeMemSize hP))]
  dsimp only [cond]
  rw [loadBytesLE4EqOracle]

private theorem readU32OracleLt (mem : WMem) (p : Nat) : readU32Oracle (memByte mem) p < u32Mod := by
  rw [← loadBytesLE4EqOracle, ← pow2Of32]
  exact loadBytesLELt 4 mem p

private theorem memByteLt256 (mem : WMem) (p : Nat) : memByte mem p < 256 :=
  Nat.mod_lt _ (Nat.zero_lt_succ 255)

private theorem memByteLtU32 (mem : WMem) (p : Nat) : memByte mem p < u32Mod :=
  Nat.lt_trans (memByteLt256 mem p) (natBltTrueIff.mp rfl)

/-! ### Reusable Zero-Write WASM Parser Combinators -/

/-- Read byte at `local[pLoc] + off` into i32 on stack (requires `p + off + 4 ≤ pageBytes`). -/
def wLoadByteOff (pLoc off : Nat) : List WInstr :=
  [.localGet pLoc, .i32Load off, .i32Const 255, .i32And]

/-- Guard: if `b == true`, immediately return `0` (fail-closed); otherwise continue. -/
def wRetZeroIf (condInstrs : List WInstr) : List WInstr :=
  condInstrs ++ [.ifElse .empty [.i32Const 0, .ret] []]

/-- Check `end - p < n` (returns `0` if true). -/
def wCheckRem (pLoc endLoc n : Nat) : List WInstr :=
  wRetZeroIf [.localGet endLoc, .localGet pLoc, .i32Sub, .i32Const n, .i32LtU]

/-- Check `p > end || end > 32768` (entry bounds guard for exported `skip_*` helpers). -/
def wGuardRange (pLoc endLoc : Nat) : List WInstr :=
  wRetZeroIf [.localGet pLoc, .localGet endLoc, .i32GtU] ++
  wRetZeroIf [.localGet endLoc, .i32Const maxDcertBytes, .i32GtU]

/-- Call sub-parser `fnIdx(p, end)`; if `0`, return `0`; else set `p := res - 1`. -/
def wCallAdvance (fnIdx pLoc endLoc tmpLoc : Nat) : List WInstr :=
  [.localGet pLoc, .localGet endLoc, .call fnIdx, .localTee tmpLoc, .i32Eqz,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet tmpLoc, .i32Const 1, .i32Sub, .localSet pLoc]

/-- Skip a `u32` (4 bytes) after checking `end - p ≥ 4`. -/
def wSkipU32 (pLoc endLoc : Nat) : List WInstr :=
  wCheckRem pLoc endLoc 4 ++ [.localGet pLoc, .i32Const 4, .i32Add, .localSet pLoc]

/-- Skip a `bool` (`∈ {0, 1}`) after checking `p < end`. -/
def wSkipBool (pLoc endLoc : Nat) : List WInstr :=
  wRetZeroIf [.localGet pLoc, .localGet endLoc, .i32GeU] ++
  wRetZeroIf (wLoadByteOff pLoc 0 ++ [.i32Const 1, .i32GtU]) ++
  [.localGet pLoc, .i32Const 1, .i32Add, .localSet pLoc]

/-- Skip an `arity` (`u32 ≤ 256`) after checking `end - p ≥ 4`. -/
def wSkipArity (pLoc endLoc : Nat) : List WInstr :=
  wCheckRem pLoc endLoc 4 ++
  wRetZeroIf [.localGet pLoc, .i32Load 0, .i32Const maxArityVal, .i32GtU] ++
  [.localGet pLoc, .i32Const 4, .i32Add, .localSet pLoc]

/-- Read an `arity` (`u32 ≤ 256`) into `dstLoc` and advance `p` by 4. -/
def wReadArity (pLoc endLoc dstLoc : Nat) : List WInstr :=
  wCheckRem pLoc endLoc 4 ++
  [.localGet pLoc, .i32Load 0, .localTee dstLoc, .i32Const maxArityVal, .i32GtU,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet pLoc, .i32Const 4, .i32Add, .localSet pLoc]

/-- Return `p + 1` (success encoding for `skip_*`). -/
def wRetSucc (pLoc : Nat) : List WInstr :=
  [.localGet pLoc, .i32Const 1, .i32Add, .ret]

private theorem execWLoadByteOff (mod : WModule) (fuel pLoc off p : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hP : 1 ≤ mem.pages) (hLoc : listGetOpt locals pLoc = some (.i32 p))
    (hPLt : p < u32Mod) (hBound : p + off + 4 ≤ pageBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wLoadByteOff pLoc off) =
      .normal { stack := .i32 (memByte mem (p + off)) :: rest, locals := locals, mem := mem } := by
  unfold wLoadByteOff
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLoc)) ?_; dsimp only
  have hLoad := loadU32LEOfBound hP hBound
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Load off] _ _ (execI32Load mod fuel off p _ rest locals mem hPLt hLoad)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 255] _ _ (execI32Const mod fuel 255 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  have hAnd := execI32And255 mod fuel (readU32Oracle (memByte mem) (p + off)) rest locals mem (readU32OracleLt mem (p + off))
  rw [← loadBytesLE4EqOracle, loadBytesLE4Mod256] at hAnd
  exact hAnd

private theorem execGuardRetI32Zero (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i32Const 0, .ret] []] =
      cond b (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | true =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i32Const 0, .ret] []] = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty [.i32Const 0, .ret] [] (condBoolNeZero rfl)]
    have hBody : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } [.i32Const 0, .ret] =
        .ret { stack := .i32 0 :: rest, locals := locals, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 0] [.ret] _ (execI32Const mod fuel 0 _ u32ModPos)) ?_; dsimp only
      exact execRet mod fuel _
    rw [hBody]
    rfl
  | false =>
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem }
        [.ifElse .empty [.i32Const 0, .ret] []] = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty [.i32Const 0, .ret] [] (condBoolEqZero rfl)]
    rw [execInstrsNil]
    rfl

private theorem execWRetZeroIfTrue (mod : WModule) (fuel : Nat) (condInstrs : List WInstr)
    (rest locals : List WVal) (mem : WMem)
    (hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } condInstrs =
      .normal { stack := .i32 1 :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wRetZeroIf condInstrs) =
      .ret { stack := .i32 0 :: rest, locals := locals, mem := mem } := by
  unfold wRetZeroIf
  refine Eq.trans (execInstrSeq mod fuel _ condInstrs _ _ hCond) ?_; dsimp only
  exact execGuardRetI32Zero mod fuel true rest locals mem

private theorem execWRetZeroIfFalse (mod : WModule) (fuel : Nat) (condInstrs : List WInstr)
    (rest locals : List WVal) (mem : WMem)
    (hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } condInstrs =
      .normal { stack := .i32 0 :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wRetZeroIf condInstrs) =
      .normal { stack := rest, locals := locals, mem := mem } := by
  unfold wRetZeroIf
  refine Eq.trans (execInstrSeq mod fuel _ condInstrs _ _ hCond) ?_; dsimp only
  exact execGuardRetI32Zero mod fuel false rest locals mem

private theorem execWRetZeroIfBool (mod : WModule) (fuel : Nat) (condInstrs : List WInstr)
    (b : Bool) (rest locals : List WVal) (mem : WMem)
    (hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } condInstrs =
      .normal { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wRetZeroIf condInstrs) =
      cond b (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem })
             (.normal { stack := rest, locals := locals, mem := mem }) := by
  cases b with
  | true => exact execWRetZeroIfTrue mod fuel condInstrs rest locals mem hCond
  | false => exact execWRetZeroIfFalse mod fuel condInstrs rest locals mem hCond

private theorem execWCheckRem (mod : WModule) (fuel pLoc endLoc n p endPos : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hPe : p ≤ endPos) (hELt : endPos < u32Mod) (hNLt : n < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wCheckRem pLoc endLoc n) =
      cond (Nat.ble n (endPos - p))
        (.normal { stack := rest, locals := locals, mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  unfold wCheckRem
  have hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet endLoc, .localGet pLoc, .i32Sub, .i32Const n, .i32LtU] =
      .normal { stack := .i32 (cond (Nat.blt (endPos - p) n) 1 0) :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Sub] _ _ (execI32Sub mod fuel endPos p rest locals mem hELt hPe)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const n] _ _ (execI32Const mod fuel n _ hNLt)) ?_; dsimp only
    exact execI32LtU mod fuel (endPos - p) n rest locals mem (Nat.lt_of_le_of_lt (natSubLeLeft endPos p) hELt) hNLt
  rw [execWRetZeroIfBool mod fuel _ (Nat.blt (endPos - p) n) rest locals mem hCond]
  cases hBle : Nat.ble n (endPos - p) with
  | true =>
    have hF : Nat.blt (endPos - p) n = false := natBltFalseIff.mpr ((natBleTrueIff n _).mp hBle)
    rw [hF]; rfl
  | false =>
    have hT : Nat.blt (endPos - p) n = true := natBltTrueIff.mpr (natBleFalseLt hBle)
    rw [hT]; rfl

private theorem execWGuardRangeOk (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hPe : p ≤ endPos) (hMax : endPos ≤ maxDcertBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wGuardRange pLoc endLoc) =
      .normal { stack := rest, locals := locals, mem := mem } := by
  unfold wGuardRange
  have hELt := natLtU32OfLe32768 hMax
  have hPLt := natLtU32OfLe32768 (Nat.le_trans hPe hMax)
  have hC1 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet pLoc, .localGet endLoc, .i32GtU] =
      .normal { stack := .i32 0 :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    have h := execI32GtU mod fuel p endPos rest locals mem hPLt hELt
    rw [natBltFalseIff.mpr hPe] at h; exact h
  have hC2 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet endLoc, .i32Const maxDcertBytes, .i32GtU] =
      .normal { stack := .i32 0 :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const mod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32GtU mod fuel endPos maxDcertBytes rest locals mem hELt (natBltTrueIff.mp rfl)
    rw [natBltFalseIff.mpr hMax] at h; exact h
  refine Eq.trans (execInstrSeq mod fuel _ (wRetZeroIf _) _ _ (execWRetZeroIfFalse mod fuel _ rest locals mem hC1)) ?_; dsimp only
  exact execWRetZeroIfFalse mod fuel _ rest locals mem hC2

private theorem execWRetSucc (mod : WModule) (fuel pLoc p : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p)) (hPLt : p + 1 < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wRetSucc pLoc) =
      .ret { stack := .i32 (p + 1) :: rest, locals := locals, mem := mem } := by
  unfold wRetSucc
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 1] _ _ (execI32Const mod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel p 1 rest locals mem (Nat.lt_trans (Nat.lt_succ_self p) hPLt) (natBltTrueIff.mp rfl) hPLt)) ?_; dsimp only
  exact execRet mod fuel _

def optPosEncode : Option Nat → Nat
  | none => 0
  | some q => q + 1

private theorem execWCallAdvance (mod : WModule) (fuel fnIdx pLoc endLoc tmpLoc p endPos : Nat)
    (rest locals localsT localsP : List WVal) (mem : WMem) (res : Option Nat)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hCall : execInstrs mod (fuel + 1) { stack := .i32 endPos :: .i32 p :: rest, locals := locals, mem := mem } [.call fnIdx] =
      .normal { stack := .i32 (optPosEncode res) :: rest, locals := locals, mem := mem })
    (hSetT : listSet locals tmpLoc (.i32 (optPosEncode res)) = some localsT)
    (hGetT : listGetOpt localsT tmpLoc = some (.i32 (optPosEncode res)))
    (hSetP : ∀ q, res = some q → listSet localsT pLoc (.i32 q) = some localsP)
    (hResLt : ∀ q, res = some q → q + 1 < u32Mod) :
    execInstrs mod (fuel + 1) { stack := rest, locals := locals, mem := mem } (wCallAdvance fnIdx pLoc endLoc tmpLoc) =
      match res with
      | none => .ret { stack := .i32 0 :: rest, locals := localsT, mem := mem }
      | some _ => .normal { stack := rest, locals := localsP, mem := mem } := by
  unfold wCallAdvance
  refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.localGet pLoc] _ _ (execLocalGet mod (fuel + 1) pLoc _ hLocP)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.localGet endLoc] _ _ (execLocalGet mod (fuel + 1) endLoc _ hLocE)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.call fnIdx] _ _ hCall) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.localTee tmpLoc] _ _ (execLocalTee mod (fuel + 1) tmpLoc _ rest locals localsT mem hSetT)) ?_; dsimp only
  cases res with
  | none =>
    dsimp only [optPosEncode] at hSetT hGetT ⊢
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.i32Eqz] _ _ (execI32Eqz mod (fuel + 1) 0 rest localsT mem u32ModPos)) ?_; dsimp only
    exact execInstrsAppendRet mod (fuel + 1) [.ifElse .empty [.i32Const 0, .ret] []] _ _ _
      (execGuardRetI32Zero mod (fuel + 1) true rest localsT mem)
  | some q =>
    dsimp only [optPosEncode] at hSetT hGetT ⊢
    have hQLt : q + 1 < u32Mod := hResLt q rfl
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.i32Eqz] _ _ (execI32Eqz mod (fuel + 1) (q + 1) rest localsT mem hQLt)) ?_; dsimp only
    have hNe : natEq (q + 1) 0 = false := natEqFalseIff.mpr Nat.noConfusion
    rw [hNe]; dsimp only [cond]
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.ifElse .empty [.i32Const 0, .ret] []] _ _ (execGuardRetI32Zero mod (fuel + 1) false rest localsT mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.localGet tmpLoc] _ _ (execLocalGet mod (fuel + 1) tmpLoc _ hGetT)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel + 1) _ [.i32Sub] _ _ (execI32Sub mod (fuel + 1) (q + 1) 1 rest localsT mem hQLt (Nat.le_add_left 1 q))) ?_; dsimp only
    rw [natAddSubCancelRight]
    exact execLocalSet mod (fuel + 1) pLoc (.i32 q) rest localsT localsP mem (hSetP q rfl)

/-! ## 5. Verified WASM Module (`dcertParserWasmModule`, 1 Page, 0 Imports, 0 Floats) -/

/-- `fn 0`: `skip_str(pos:0, end:1) -> i32`
    Locals: `2:slen, 3:strEnd, 4:b0, 5:b1`. -/
def fnSkipStr : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32, .i32, .i32]
    body :=
      wGuardRange 0 1 ++
      wCheckRem 0 1 4 ++
      [.localGet 0, .i32Load 0, .localSet 2,
       .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
      wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
      [.localGet 0, .localGet 2, .i32Add, .localSet 3,
       .block .empty [
         .loop .empty (
           [.localGet 0, .localGet 3, .i32GeU, .brIf 1] ++
           wLoadByteOff 0 0 ++ [.localTee 4, .i32Const 128, .i32LtU,
           .ifElse .empty
             [.localGet 0, .i32Const 1, .i32Add, .localSet 0, .br 1]
             [],
           .localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And,
           .ifElse .empty (
             wCheckRem 0 3 2 ++
             wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] [],
             .localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1])
             [],
           .localGet 4, .i32Const 224, .i32GeU, .localGet 4, .i32Const 239, .i32LeU, .i32And,
           .ifElse .empty (
             wCheckRem 0 3 3 ++
             wLoadByteOff 0 1 ++ [.localSet 5,
             .localGet 4, .i32Const 224, .i32Eq,
             .ifElse .empty
               [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
                .ifElse .empty [.i32Const 0, .ret] []]
               [.localGet 4, .i32Const 237, .i32Eq,
                .ifElse .empty
                  [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or,
                   .ifElse .empty [.i32Const 0, .ret] []]
                  [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
                   .ifElse .empty [.i32Const 0, .ret] []]]] ++
             wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] [],
             .localGet 0, .i32Const 3, .i32Add, .localSet 0, .br 1])
             [],
           .localGet 4, .i32Const 240, .i32GeU, .localGet 4, .i32Const 244, .i32LeU, .i32And,
           .ifElse .empty (
             wCheckRem 0 3 4 ++
             wLoadByteOff 0 1 ++ [.localSet 5,
             .localGet 4, .i32Const 240, .i32Eq,
             .ifElse .empty
               [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
                .ifElse .empty [.i32Const 0, .ret] []]
               [.localGet 4, .i32Const 244, .i32Eq,
                .ifElse .empty
                  [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or,
                   .ifElse .empty [.i32Const 0, .ret] []]
                  [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
                   .ifElse .empty [.i32Const 0, .ret] []]]] ++
             wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] []] ++
             wLoadByteOff 0 3 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] [],
             .localGet 0, .i32Const 4, .i32Add, .localSet 0, .br 1])
             [],
           .i32Const 0, .ret])]] ++
      wRetSucc 0 }

/-- `fn 1`: `skip_taint_set(pos:0, end:1) -> i32`
    Locals: `2:cnt, 3:prev, 4:cur, 5:left`. -/
def fnSkipTaintSet : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32, .i32, .i32]
    body :=
      wGuardRange 0 1 ++
      wCheckRem 0 1 4 ++
      [.localGet 0, .i32Load 0, .localSet 2,
       .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
      wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32Const 2, .i32ShrU, .i32GtU] ++
      [.localGet 2, .i32Eqz,
       .ifElse .empty (wRetSucc 0) [],
       .localGet 0, .i32Load 0, .localSet 3,
       .localGet 0, .i32Const 4, .i32Add, .localSet 0,
       .localGet 2, .i32Const 1, .i32Sub, .localSet 5,
       .block .empty [
         .loop .empty (
           [.localGet 5, .i32Eqz, .brIf 1,
            .localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU,
            .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 4, .localSet 3,
            .localGet 0, .i32Const 4, .i32Add, .localSet 0,
            .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
            .br 0])]] ++
      wRetSucc 0 }

/-- `fn 2`: `skip_taint(pos:0, end:1) -> i32`
    Locals: `2:stratum, 3:tmp`. -/
def fnSkipTaint : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32]
    body :=
      wGuardRange 0 1 ++
      wCheckRem 0 1 1 ++
      wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 4, .i32GtU, .i32Or,
       .ifElse .empty [.i32Const 0, .ret] [],
       .localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
      wCallAdvance 1 0 1 3 ++
      wCallAdvance 1 0 1 3 ++
      wRetSucc 0 }

/-- `fn 3`: `skip_level(pos:0, end:1) -> i32`
    Locals: `2:pending, 3:tag`. -/
def fnSkipLevel : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32]
    body :=
      wGuardRange 0 1 ++
      [.i32Const 1, .localSet 2,
       .block .empty [
         .loop .empty (
           [.localGet 2, .i32Eqz, .brIf 1] ++
           wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
           wLoadByteOff 0 0 ++ [.localSet 3,
            .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
            .localGet 3, .i32Eqz,
            .ifElse .empty []
              [.localGet 3, .i32Const 1, .i32Eq,
               .ifElse .empty
                 [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
                 [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
                  .ifElse .empty
                    [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                    [.localGet 3, .i32Const 4, .i32Eq,
                     .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]] ++
           wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
           [.br 0])]] ++
      wRetSucc 0 }

/-- `fn 4`: `skip_constraints(pos:0, end:1) -> i32`
    Locals: `2:left, 3:tmp`. -/
def fnSkipConstraints : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32]
    body :=
      wGuardRange 0 1 ++
      wCheckRem 0 1 4 ++
      [.localGet 0, .i32Load 0, .localSet 2,
       .localGet 0, .i32Const 4, .i32Add, .localSet 0,
       .block .empty [
         .loop .empty (
           [.localGet 2, .i32Eqz, .brIf 1] ++
           wSkipU32 0 1 ++
           wCallAdvance 3 0 1 3 ++
           [.localGet 2, .i32Const 1, .i32Sub, .localSet 2,
            .br 0])]] ++
      wRetSucc 0 }

/-- `fn 5`: `skip_term(pos:0, end:1) -> i32`
    Locals: `2:pending, 3:tag, 4:cnt, 5:tmp`. -/
def fnSkipTerm : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32, .i32, .i32]
    body :=
      wGuardRange 0 1 ++
      [.i32Const 1, .localSet 2,
       .block .empty [
         .loop .empty (
           [.localGet 2, .i32Eqz, .brIf 1] ++
           wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
           wLoadByteOff 0 0 ++ [.localSet 3,
            .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
            .localGet 3, .i32Eqz,
            .ifElse .empty (wCallAdvance 3 0 1 5)
              [.localGet 3, .i32Const 1, .i32Eq,
               .ifElse .empty (wSkipU32 0 1)
                 [.localGet 3, .i32Const 2, .i32Eq,
                  .ifElse .empty (
                    wCheckRem 0 1 8 ++
                    [.localGet 0, .i32Load 4, .localSet 4,
                     .localGet 0, .i32Const 8, .i32Add, .localSet 0,
                     .block .empty [
                       .loop .empty (
                         [.localGet 4, .i32Eqz, .brIf 1] ++
                         wCallAdvance 3 0 1 5 ++
                         [.localGet 4, .i32Const 1, .i32Sub, .localSet 4, .br 0])]] ++
                    wCheckRem 0 1 4 ++
                    [.localGet 0, .i32Load 0, .localSet 4,
                     .localGet 0, .i32Const 4, .i32Add, .localSet 0,
                     .block .empty [
                       .loop .empty (
                         [.localGet 4, .i32Eqz, .brIf 1] ++
                         wCallAdvance 2 0 1 5 ++
                         [.localGet 4, .i32Const 1, .i32Sub, .localSet 4, .br 0])]])
                  [.localGet 3, .i32Const 3, .i32Eq, .localGet 3, .i32Const 4, .i32Eq, .i32Or,
                   .ifElse .empty (
                     wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
                     wRetZeroIf (wLoadByteOff 0 0 ++ [.i32Const 7, .i32GtU]) ++
                     [.localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
                     wCallAdvance 2 0 1 5 ++
                     wCallAdvance 2 0 1 5 ++
                     [.localGet 2, .i32Const 2, .i32Add, .localSet 2])
                   [.localGet 3, .i32Const 5, .i32Eq,
                    .ifElse .empty
                      [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                      [.localGet 3, .i32Const 6, .i32Eq,
                       .ifElse .empty
                         [.localGet 2, .i32Const 3, .i32Add, .localSet 2]
                         [.i32Const 0, .ret]]]]]]] ++
           wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
           [.br 0])]] ++
      wRetSucc 0 }

/-- `fn 6`: `skip_decl(pos:0, end:1) -> i32`
    Locals: `2:tag, 3:cnt, 4:tmp`. -/
def fnSkipDecl : WFunc :=
  { typeIdx := 0
    locals := [.i32, .i32, .i32]
    body :=
      wGuardRange 0 1 ++
      wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
      wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 5, .i32GtU, .i32Or,
       .ifElse .empty [.i32Const 0, .ret] [],
       .localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
      wSkipU32 0 1 ++
      wCallAdvance 0 0 1 4 ++
      [.localGet 2, .i32Const 4, .i32Eq,
       .ifElse .empty (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) [],
       .localGet 2, .i32Const 5, .i32Eq,
       .ifElse .empty (wCallAdvance 0 0 1 4 ++ wRetSucc 0) []] ++
      wSkipArity 0 1 ++
      wSkipArity 0 1 ++
      wCallAdvance 2 0 1 4 ++
      [.localGet 2, .i32Const 1, .i32Eq,
       .ifElse .empty
         (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++
          wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0)
         [],
       .localGet 2, .i32Const 2, .i32Eq,
       .ifElse .empty
         (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++
          wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0)
         []] ++
      -- tag == 3 (Inductive)
      wSkipArity 0 1 ++
      wCheckRem 0 1 8 ++
      [.localGet 0, .i32Const 8, .i32Add, .localSet 0] ++
      wCallAdvance 0 0 1 4 ++
      wCallAdvance 4 0 1 4 ++
      wCallAdvance 5 0 1 4 ++
      wReadArity 0 1 3 ++
      [.block .empty [
        .loop .empty (
          [.localGet 3, .i32Eqz, .brIf 1] ++
          wSkipU32 0 1 ++
          wCallAdvance 0 0 1 4 ++
          wCallAdvance 5 0 1 4 ++
          [.localGet 3, .i32Const 1, .i32Sub, .localSet 3, .br 0])]] ++
      wRetSucc 0 }

/-- `fn 7`: `parse_dcert_bin(in_ptr:0, len:1, out_ptr:2) -> i32`
    Locals: `3:pos, 4:payloadEnd, 5:rootId, 6:declCount, 7:left, 8:tag, 9:tmp,
             10:defs, 11:thms, 12:inds, 13:offers, 14:readings`. -/
def fnParseDcertBin : WFunc :=
  { typeIdx := 1
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32]
    body :=
      -- Bounds checks (zero memory reads or writes before all 6 checks pass!)
      wRetZeroIf [.localGet 0, .i32Const maxDcertBytes, .i32GtU] ++
      wRetZeroIf [.localGet 1, .i32Const maxDcertBytes, .i32GtU] ++
      wRetZeroIf [.localGet 0, .localGet 1, .i32Add, .i32Const maxDcertBytes, .i32GtU] ++
      wRetZeroIf [.localGet 2, .i32Const outBufMin, .i32LtU] ++
      wRetZeroIf [.localGet 2, .i32Const outBufMax, .i32GtU] ++
      wRetZeroIf [.localGet 1, .i32Const minDcertBytes, .i32LtU] ++
      -- Magic check "DCERT\x01" = [68, 67, 69, 82, 84, 1]
      wRetZeroIf (wLoadByteOff 0 0 ++ [.i32Const 68, .i32Ne]) ++
      wRetZeroIf (wLoadByteOff 0 1 ++ [.i32Const 67, .i32Ne]) ++
      wRetZeroIf (wLoadByteOff 0 2 ++ [.i32Const 69, .i32Ne]) ++
      wRetZeroIf (wLoadByteOff 0 3 ++ [.i32Const 82, .i32Ne]) ++
      wRetZeroIf (wLoadByteOff 0 4 ++ [.i32Const 84, .i32Ne]) ++
      wRetZeroIf (wLoadByteOff 0 5 ++ [.i32Const 1, .i32Ne]) ++
      -- Version check (== 1)
      wRetZeroIf [.localGet 0, .i32Load 6, .i32Const 1, .i32Ne] ++
      -- Header fields
      [.localGet 0, .i32Load 10, .localSet 5,
       .localGet 0, .i32Load 14, .localTee 6, .localSet 7,
       .localGet 0, .localGet 1, .i32Const 32, .i32Sub, .i32Add, .localSet 4,
       .localGet 0, .i32Const 18, .i32Add, .localSet 3,
       .block .empty [
         .loop .empty (
           [.localGet 7, .i32Eqz, .brIf 1] ++
           wRetZeroIf [.localGet 3, .localGet 4, .i32GeU] ++
           wLoadByteOff 3 0 ++ [.localSet 8] ++
           wCallAdvance 6 3 4 9 ++
           [.localGet 8, .i32Const 1, .i32Eq,
            .ifElse .empty [.localGet 10, .i32Const 1, .i32Add, .localSet 10]
              [.localGet 8, .i32Const 2, .i32Eq,
               .ifElse .empty [.localGet 11, .i32Const 1, .i32Add, .localSet 11]
                 [.localGet 8, .i32Const 3, .i32Eq,
                  .ifElse .empty [.localGet 12, .i32Const 1, .i32Add, .localSet 12]
                    [.localGet 8, .i32Const 4, .i32Eq,
                     .ifElse .empty [.localGet 13, .i32Const 1, .i32Add, .localSet 13]
                       [.localGet 8, .i32Const 5, .i32Eq,
                        .ifElse .empty [.localGet 14, .i32Const 1, .i32Add, .localSet 14] []]]]],
            .localGet 7, .i32Const 1, .i32Sub, .localSet 7,
            .br 0])]] ++
      -- Exact consumption check (zero trailing bytes)
      wRetZeroIf [.localGet 3, .localGet 4, .i32Ne] ++
      -- Commit 10 u32 LE words to output buffer [out_ptr, out_ptr + 40)
      [.localGet 2, .i32Const 1, .i32Store 0,
       .localGet 2, .localGet 5, .i32Store 4,
       .localGet 2, .localGet 6, .i32Store 8,
       .localGet 2, .localGet 1, .i32Const 32, .i32Sub, .i32Store 12,
       .localGet 2, .localGet 4, .i32Store 16,
       .localGet 2, .localGet 10, .i32Store 20,
       .localGet 2, .localGet 11, .i32Store 24,
       .localGet 2, .localGet 12, .i32Store 28,
       .localGet 2, .localGet 13, .i32Store 32,
       .localGet 2, .localGet 14, .i32Store 36,
       .i32Const 1] }

-- ASCII export names
def expBytesMemory : List Nat := [109, 101, 109, 111, 114, 121]
def expBytesSkipStr : List Nat := [115, 107, 105, 112, 95, 115, 116, 114]
def expBytesSkipTaintSet : List Nat := [115, 107, 105, 112, 95, 116, 97, 105, 110, 116, 95, 115, 101, 116]
def expBytesSkipTaint : List Nat := [115, 107, 105, 112, 95, 116, 97, 105, 110, 116]
def expBytesSkipLevel : List Nat := [115, 107, 105, 112, 95, 108, 101, 118, 101, 108]
def expBytesSkipConstraints : List Nat := [115, 107, 105, 112, 95, 99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115]
def expBytesSkipTerm : List Nat := [115, 107, 105, 112, 95, 116, 101, 114, 109]
def expBytesSkipDecl : List Nat := [115, 107, 105, 112, 95, 100, 101, 99, 108]
def expBytesParseDcertBin : List Nat := [112, 97, 114, 115, 101, 95, 100, 99, 101, 114, 116, 95, 98, 105, 110]

/-- The complete verified 1-page, 0-import, 0-float WebAssembly 1.0 `DCERT\x01` parser module. -/
def dcertParserWasmModule : WModule :=
  { types :=
      [ { params := [.i32, .i32], results := [.i32] },
        { params := [.i32, .i32, .i32], results := [.i32] } ]
    funcs :=
      [ fnSkipStr, fnSkipTaintSet, fnSkipTaint, fnSkipLevel,
        fnSkipConstraints, fnSkipTerm, fnSkipDecl, fnParseDcertBin ]
    memMinPages := 1
    memMaxPages := some 1
    exports :=
      [ { name := expBytesMemory, desc := .memory 0 },
        { name := expBytesSkipStr, desc := .func 0 },
        { name := expBytesSkipTaintSet, desc := .func 1 },
        { name := expBytesSkipTaint, desc := .func 2 },
        { name := expBytesSkipLevel, desc := .func 3 },
        { name := expBytesSkipConstraints, desc := .func 4 },
        { name := expBytesSkipTerm, desc := .func 5 },
        { name := expBytesSkipDecl, desc := .func 6 },
        { name := expBytesParseDcertBin, desc := .func 7 } ] }

/-- Canonical WebAssembly 1.0 binary bytes of `dcertParserWasmModule`. -/
def dcertParserWasmBytes : List Nat :=
  encodeModule dcertParserWasmModule

/-! ## 6. Structural Bytecode Theorems (`zero_imports`, `roundtrip`, `zero_floats`) -/

private def smallBound : Nat := 1000000

private theorem ltPow2_112OfBlt {n : Nat} (h : Nat.blt n smallBound = true) : n < pow2 112 :=
  ltPow2OfLt1M h

private def allBoolWfList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBoolWfList p xs

private theorem boolAndTrueLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => cases h

private theorem boolAndTrueRight {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => cases h

private theorem allBoolWfListMem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), allBoolWfList p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, h => nomatch h
  | y :: ys, hAll, x, hMem => by
    unfold allBoolWfList at hAll
    cases hMem with
    | head => exact boolAndTrueLeft hAll
    | tail _ hTail => exact allBoolWfListMem p ys (boolAndTrueRight hAll) x hTail

mutual
  private def instrWfBool : WInstr → Bool
    | .unreachable | .nop | .ret | .drop | .select
    | .i32Eqz | .i32Eq | .i32Ne | .i32LtU | .i32GtU | .i32LeU | .i32GeU
    | .i32Add | .i32Sub | .i32Mul | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrU
    | .i64Eqz | .i64Eq | .i64Ne | .i64LtU | .i64GtU | .i64LeU | .i64GeU
    | .i64Add | .i64Sub | .i64Mul | .i64DivU | .i64RemU | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrU
    | .i32WrapI64 => true
    | .br d | .brIf d | .call d | .localGet d | .localSet d | .localTee d
    | .i32Load d | .i64Load d | .i32Store d | .i64Store d => Nat.blt d smallBound
    | .i32Const v => Nat.blt v u32Mod
    | .i64Const v => Nat.blt v u64Mod
    | .block _ body => instrListWfBool body
    | .loop _ body => instrListWfBool body
    | .ifElse _ tb eb => instrListWfBool tb && instrListWfBool eb

  private def instrListWfBool : List WInstr → Bool
    | [] => true
    | i :: rest => instrWfBool i && instrListWfBool rest
end

mutual
  private theorem instrWfOfBool : ∀ i : WInstr, instrWfBool i = true → instrWf i
    | .unreachable, _ | .nop, _ | .ret, _ | .drop, _ | .select, _
    | .i32Eqz, _ | .i32Eq, _ | .i32Ne, _ | .i32LtU, _ | .i32GtU, _ | .i32LeU, _ | .i32GeU, _
    | .i32Add, _ | .i32Sub, _ | .i32Mul, _ | .i32And, _ | .i32Or, _ | .i32Xor, _ | .i32Shl, _ | .i32ShrU, _
    | .i64Eqz, _ | .i64Eq, _ | .i64Ne, _ | .i64LtU, _ | .i64GtU, _ | .i64LeU, _ | .i64GeU, _
    | .i64Add, _ | .i64Sub, _ | .i64Mul, _ | .i64DivU, _ | .i64RemU, _ | .i64And, _ | .i64Or, _ | .i64Xor, _ | .i64Shl, _ | .i64ShrU, _
    | .i32WrapI64, _ => trivial
    | .br _, h | .brIf _, h | .call _, h | .localGet _, h | .localSet _, h | .localTee _, h
    | .i32Load _, h | .i64Load _, h | .i32Store _, h | .i64Store _, h => ltPow2_112OfBlt h
    | .i32Const _, h => natBltTrueIff.mp h
    | .i64Const _, h => natBltTrueIff.mp h
    | .block _ body, h => instrListWfOfBool body h
    | .loop _ body, h => instrListWfOfBool body h
    | .ifElse _ tb eb, h =>
      ⟨instrListWfOfBool tb (boolAndTrueLeft h), instrListWfOfBool eb (boolAndTrueRight h)⟩

  private theorem instrListWfOfBool : ∀ xs : List WInstr, instrListWfBool xs = true → instrListWf xs
    | [], _ => trivial
    | i :: rest, h => ⟨instrWfOfBool i (boolAndTrueLeft h), instrListWfOfBool rest (boolAndTrueRight h)⟩
end

private def funcTypeWfBool (ft : WFuncType) : Bool :=
  Nat.blt ft.params.length smallBound && Nat.blt ft.results.length smallBound

private theorem funcTypeWfOfBool (ft : WFuncType) (h : funcTypeWfBool ft = true) : funcTypeWf ft :=
  ⟨ltPow2_112OfBlt (boolAndTrueLeft h), ltPow2_112OfBlt (boolAndTrueRight h)⟩

private def funcWfBool (fn : WFunc) : Bool :=
  Nat.blt fn.typeIdx smallBound &&
  Nat.blt fn.locals.length smallBound &&
  Nat.blt (encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]).length smallBound &&
  instrListWfBool fn.body

private theorem funcWfOfBool (fn : WFunc) (h : funcWfBool fn = true) : funcWf fn := by
  unfold funcWfBool at h
  have h1 := boolAndTrueLeft h; have r1 := boolAndTrueRight h
  have h2 := boolAndTrueLeft h1; have r2 := boolAndTrueRight h1
  have h3 := boolAndTrueLeft h2; have r3 := boolAndTrueRight h2
  exact ⟨ltPow2_112OfBlt h3, ltPow2_112OfBlt r3, ltPow2_112OfBlt r2, instrListWfOfBool fn.body r1⟩

private def exportWfBool (e : WExport) : Bool :=
  Nat.blt e.name.length smallBound &&
  allBoolWfList (fun b => Nat.blt b 256) e.name &&
  match e.desc with
  | .func idx => Nat.blt idx smallBound
  | .memory idx => Nat.blt idx smallBound

private theorem exportWfOfBool (e : WExport) (h : exportWfBool e = true) : exportWf e := by
  unfold exportWfBool at h
  have h1 := boolAndTrueLeft h; have r1 := boolAndTrueRight h
  have h2 := boolAndTrueLeft h1; have r2 := boolAndTrueRight h1
  refine ⟨ltPow2_112OfBlt h2, fun b hb => natBltTrueIff.mp (allBoolWfListMem _ e.name r2 b hb), ?_⟩
  cases hD : e.desc with
  | func idx => rw [hD] at r1; exact ltPow2_112OfBlt r1
  | memory idx => rw [hD] at r1; exact ltPow2_112OfBlt r1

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
theorem dcertParserWasmModuleWf : moduleWf dcertParserWasmModule :=
  moduleWfOfBool dcertParserWasmModule rfl

theorem dcertParserWasm_zero_imports :
    ∃ ids, decodeModuleSections dcertParserWasmBytes = some ids ∧ ¬ (2 ∈ ids) :=
  (encodeModuleZeroFloatAndNoImports dcertParserWasmModule dcertParserWasmModuleWf).1

theorem dcertParserWasm_roundtrip :
    decodeModule dcertParserWasmBytes = some dcertParserWasmModule :=
  (encodeModuleZeroFloatAndNoImports dcertParserWasmModule dcertParserWasmModuleWf).2.1

theorem dcertParserWasm_zero_floats :
    scanWasmZeroFloat dcertParserWasmBytes = true :=
  (encodeModuleZeroFloatAndNoImports dcertParserWasmModule dcertParserWasmModuleWf).2.2

/-! ## 7. Per-Function Operational Refinement Proofs (`fn 0..7`) & Main Theorems -/

/-! ### 7.0 Common Stepping, Combinator, and Call Helpers -/

private abbrev dMod : WModule := dcertParserWasmModule

private theorem listAppendAssoc {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (listAppendAssoc xs ys zs)

private theorem natDivLeSelf (a b : Nat) (hb : 0 < b) : a / b ≤ a := by
  have hD := (divModDecomp hb a).1
  have h1 : a / b ≤ (a / b) * b := Nat.le_mul_of_pos_right (a / b) hb
  have h2 : (a / b) * b ≤ (a / b) * b + a % b := Nat.le_add_right _ _
  rw [← hD] at h2
  exact Nat.le_trans h1 h2

private theorem natNeOfBoolFalse {a b : Nat} (hB : natEq a b = false) : a ≠ b :=
  fun hEq => by
    rw [hEq, natEqTrueIff.mpr rfl] at hB
    exact Bool.noConfusion hB

private theorem lePageBytesOfMax {p off : Nat} (hP : p ≤ maxDcertBytes) (hOff : off ≤ 32) :
    p + off + 4 ≤ pageBytes :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hP hOff) 4) (natBleTrueIff 32804 65536 |>.mp rfl)

private theorem ltU32OfLe65536 {n : Nat} (h : n ≤ pageBytes) : n < u32Mod :=
  Nat.lt_of_le_of_lt h (natBltTrueIff.mp rfl)

private theorem natBleFalseOfLt {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  cases hB : Nat.ble b a with
  | false => rfl
  | true => exact False.elim (Nat.not_lt.mpr ((natBleTrueIff b a).mp hB) h)

private theorem execIfElseEmptyRet (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (st' : WState)
    (h : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (cond b tb eb) = .ret st') :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] = .ret st' := by
  cases b with
  | true =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty tb eb (condBoolNeZero rfl), h]; rfl
  | false =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty tb eb (condBoolEqZero rfl), h]; rfl

private theorem execIfElseEmptyNormal (mod : WModule) (fuel : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (st' : WState)
    (h : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (cond b tb eb) = .normal st') :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] = .normal st' := by
  cases b with
  | true =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty tb eb (condBoolNeZero rfl), h]; rfl
  | false =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty tb eb (condBoolEqZero rfl), h]; rfl

private theorem execIfElseEmptyBranchSucc (mod : WModule) (fuel d : Nat) (b : Bool)
    (rest locals : List WVal) (mem : WMem) (tb eb : List WInstr) (st' : WState)
    (h : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (cond b tb eb) = .branch (d + 1) st') :
    execInstrs mod fuel { stack := .i32 (cond b 1 0) :: rest, locals := locals, mem := mem }
        [.ifElse .empty tb eb] = .branch d st' := by
  cases b with
  | true =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseTrue mod fuel 1 rest locals mem .empty tb eb (condBoolNeZero rfl), h]; rfl
  | false =>
    dsimp only [cond] at h
    change execInstrs mod fuel { stack := .i32 0 :: rest, locals := locals, mem := mem } [.ifElse .empty tb eb] = _
    rw [execIfElseFalse mod fuel 0 rest locals mem .empty tb eb (condBoolEqZero rfl), h]; rfl

private theorem execSeq {mod : WModule} {fuel : Nat} {st st' : WState} {xs ys : List WInstr}
    (h : execInstrs mod fuel st xs = .normal st') :
    execInstrs mod fuel st (xs ++ ys) = execInstrs mod fuel st' ys := by
  rw [execInstrsAppend, h]

private theorem execSeqRet {mod : WModule} {fuel : Nat} {st st' : WState} {xs ys : List WInstr}
    (h : execInstrs mod fuel st xs = .ret st') :
    execInstrs mod fuel st (xs ++ ys) = .ret st' := by
  rw [execInstrsAppend, h]

private theorem execSeqBr {mod : WModule} {fuel d : Nat} {st st' : WState} {xs ys : List WInstr}
    (h : execInstrs mod fuel st xs = .branch d st') :
    execInstrs mod fuel st (xs ++ ys) = .branch d st' := by
  rw [execInstrsAppend, h]

private theorem execWGuardRange (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hPLt : p < u32Mod) (hELt : endPos < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wGuardRange pLoc endLoc) =
      cond (Nat.ble p endPos && Nat.ble endPos maxDcertBytes)
        (.normal { stack := rest, locals := locals, mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  unfold wGuardRange
  have hC1 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet pLoc, .localGet endLoc, .i32GtU] =
      .normal { stack := .i32 (cond (Nat.blt endPos p) 1 0) :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    exact execI32GtU mod fuel p endPos rest locals mem hPLt hELt
  cases hPe : Nat.ble p endPos with
  | false =>
    have hGt : Nat.blt endPos p = true := natBltTrueIff.mpr (natBleFalseLt hPe)
    rw [hGt] at hC1
    exact execInstrsAppendRet mod fuel (wRetZeroIf _) _ _ _ (execWRetZeroIfTrue mod fuel _ rest locals mem hC1)
  | true =>
    have hGt : Nat.blt endPos p = false := natBltFalseIff.mpr ((natBleTrueIff p endPos).mp hPe)
    rw [hGt] at hC1
    refine Eq.trans (execInstrSeq mod fuel _ (wRetZeroIf _) _ _ (execWRetZeroIfFalse mod fuel _ rest locals mem hC1)) ?_; dsimp only
    have hC2 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        [.localGet endLoc, .i32Const maxDcertBytes, .i32GtU] =
        .normal { stack := .i32 (cond (Nat.blt maxDcertBytes endPos) 1 0) :: rest, locals := locals, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const mod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU mod fuel endPos maxDcertBytes rest locals mem hELt (natBltTrueIff.mp rfl)
    cases hMx : Nat.ble endPos maxDcertBytes with
    | false =>
      have hGt2 : Nat.blt maxDcertBytes endPos = true := natBltTrueIff.mpr (natBleFalseLt hMx)
      rw [hGt2] at hC2
      exact execWRetZeroIfTrue mod fuel _ rest locals mem hC2
    | true =>
      have hGt2 : Nat.blt maxDcertBytes endPos = false := natBltFalseIff.mpr ((natBleTrueIff endPos maxDcertBytes).mp hMx)
      rw [hGt2] at hC2
      exact execWRetZeroIfFalse mod fuel _ rest locals mem hC2

private theorem execGeRetZero (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hPLt : p < u32Mod) (hELt : endPos < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        (wRetZeroIf [.localGet pLoc, .localGet endLoc, .i32GeU]) =
      cond (Nat.blt p endPos)
        (.normal { stack := rest, locals := locals, mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  have hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet pLoc, .localGet endLoc, .i32GeU] =
      .normal { stack := .i32 (cond (Nat.ble endPos p) 1 0) :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    exact execI32GeU mod fuel p endPos rest locals mem hPLt hELt
  rw [execWRetZeroIfBool mod fuel _ (Nat.ble endPos p) rest locals mem hCond]
  cases hLt : Nat.blt p endPos with
  | true =>
    rw [natBleFalseOfLt (natBltTrueIff.mp hLt)]; rfl
  | false =>
    rw [natBleOfLe (natBltFalseIff.mp hLt)]; rfl

private theorem execGtSubRetZero (mod : WModule) (fuel xLoc endLoc pLoc x p endPos : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLocX : listGetOpt locals xLoc = some (.i32 x))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hXLt : x < u32Mod) (hPe : p ≤ endPos) (hELt : endPos < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        (wRetZeroIf [.localGet xLoc, .localGet endLoc, .localGet pLoc, .i32Sub, .i32GtU]) =
      cond (Nat.ble x (endPos - p))
        (.normal { stack := rest, locals := locals, mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  have hCond : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
      [.localGet xLoc, .localGet endLoc, .localGet pLoc, .i32Sub, .i32GtU] =
      .normal { stack := .i32 (cond (Nat.blt (endPos - p) x) 1 0) :: rest, locals := locals, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet xLoc] _ _ (execLocalGet mod fuel xLoc _ hLocX)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet endLoc] _ _ (execLocalGet mod fuel endLoc _ hLocE)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Sub] _ _ (execI32Sub mod fuel endPos p _ locals mem hELt hPe)) ?_; dsimp only
    exact execI32GtU mod fuel x (endPos - p) rest locals mem hXLt (Nat.lt_of_le_of_lt (natSubLeLeft endPos p) hELt)
  rw [execWRetZeroIfBool mod fuel _ (Nat.blt (endPos - p) x) rest locals mem hCond]
  cases hB : Nat.ble x (endPos - p) with
  | true => rw [natBltFalseIff.mpr ((natBleTrueIff x _).mp hB)]; rfl
  | false => rw [natBltTrueIff.mpr (natBleFalseLt hB)]; rfl

private theorem execByteInRange (mod : WModule) (fuel loc v lo hi : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLoc : listGetOpt locals loc = some (.i32 v))
    (hVLt : v < u32Mod) (hLoLt : lo < u32Mod) (hHiLt : hi < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        [.localGet loc, .i32Const lo, .i32GeU, .localGet loc, .i32Const hi, .i32LeU, .i32And] =
      .normal { stack := .i32 (cond (Nat.ble lo v && Nat.ble v hi) 1 0) :: rest, locals := locals, mem := mem } := by
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet loc] _ _ (execLocalGet mod fuel loc _ hLoc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const lo] _ _ (execI32Const mod fuel lo _ hLoLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GeU] _ _ (execI32GeU mod fuel v lo rest locals mem hVLt hLoLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet loc] _ _ (execLocalGet mod fuel loc _ hLoc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const hi] _ _ (execI32Const mod fuel hi _ hHiLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32LeU] _ _ (execI32LeU mod fuel v hi _ locals mem hVLt hHiLt)) ?_; dsimp only
  exact execI32AndBool mod fuel (Nat.ble lo v) (Nat.ble v hi) rest locals mem

private theorem execRangeGuardRetZero (mod : WModule) (fuel loc v lo hi : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hLoc : listGetOpt locals loc = some (.i32 v))
    (hVLt : v < u32Mod) (hLoLt : lo < u32Mod) (hHiLt : hi < u32Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        [.localGet loc, .i32Const lo, .i32LtU, .localGet loc, .i32Const hi, .i32GtU, .i32Or,
         .ifElse .empty [.i32Const 0, .ret] []] =
      cond (Nat.ble lo v && Nat.ble v hi)
        (.normal { stack := rest, locals := locals, mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet loc] _ _ (execLocalGet mod fuel loc _ hLoc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const lo] _ _ (execI32Const mod fuel lo _ hLoLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32LtU] _ _ (execI32LtU mod fuel v lo rest locals mem hVLt hLoLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet loc] _ _ (execLocalGet mod fuel loc _ hLoc)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Const hi] _ _ (execI32Const mod fuel hi _ hHiLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel v hi _ locals mem hVLt hHiLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel (Nat.blt v lo) (Nat.blt hi v) rest locals mem)) ?_; dsimp only
  rw [execGuardRetI32Zero mod fuel (Nat.blt v lo || Nat.blt hi v) rest locals mem]
  cases hLo : Nat.ble lo v with
  | false =>
    have h1 : Nat.blt v lo = true := natBltTrueIff.mpr (natBleFalseLt hLo)
    rw [h1]; rfl
  | true =>
    have h1 : Nat.blt v lo = false := natBltFalseIff.mpr ((natBleTrueIff lo v).mp hLo)
    rw [h1]
    cases hHi : Nat.ble v hi with
    | false =>
      have h2 : Nat.blt hi v = true := natBltTrueIff.mpr (natBleFalseLt hHi)
      rw [h2]; rfl
    | true =>
      have h2 : Nat.blt hi v = false := natBltFalseIff.mpr ((natBleTrueIff v hi).mp hHi)
      rw [h2]; rfl

private theorem execWSkipU32 (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals locals' : List WVal) (mem : WMem)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hSetP : listSet locals pLoc (.i32 (p + 4)) = some locals')
    (hPe : p ≤ endPos) (hMax : endPos ≤ maxDcertBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wSkipU32 pLoc endLoc) =
      cond (Nat.ble 4 (endPos - p))
        (.normal { stack := rest, locals := locals', mem := mem })
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  unfold wSkipU32
  have hELt := natLtU32OfLe32768 hMax
  have hCheck := execWCheckRem mod fuel pLoc endLoc 4 p endPos rest locals mem hLocP hLocE hPe hELt (natBltTrueIff.mp rfl)
  cases h4 : Nat.ble 4 (endPos - p) with
  | false =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    exact execInstrsAppendRet mod fuel (wCheckRem pLoc endLoc 4) _ _ _ hCheck
  | true =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    refine Eq.trans (execInstrSeq mod fuel _ (wCheckRem pLoc endLoc 4) _ _ hCheck) ?_; dsimp only
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hPe hMax)
    have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 4] _ _ (execI32Const mod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel p 4 rest locals mem hPLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
    exact execLocalSet mod fuel pLoc (.i32 (p + 4)) rest locals locals' mem hSetP

private theorem execWSkipBool (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals locals' : List WVal) (mem : WMem)
    (hP : 1 ≤ mem.pages)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hSetP : listSet locals pLoc (.i32 (p + 1)) = some locals')
    (hPe : p ≤ endPos) (hMax : endPos ≤ maxDcertBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wSkipBool pLoc endLoc) =
      match skipBoolOracle (memByte mem) p endPos with
      | none => .ret { stack := .i32 0 :: rest, locals := locals, mem := mem }
      | some _ => .normal { stack := rest, locals := locals', mem := mem } := by
  unfold wSkipBool skipBoolOracle
  have hELt := natLtU32OfLe32768 hMax
  have hPLt := natLtU32OfLe32768 (Nat.le_trans hPe hMax)
  have hGe := execGeRetZero mod fuel pLoc endLoc p endPos rest locals mem hLocP hLocE hPLt hELt
  cases hLt : Nat.blt p endPos with
  | false =>
    rw [hLt] at hGe; dsimp only [cond] at hGe ⊢
    exact execInstrsAppendRet mod fuel _ _ _ _ (execInstrsAppendRet mod fuel _ _ _ _ hGe)
  | true =>
    rw [hLt] at hGe; dsimp only [cond] at hGe ⊢
    refine Eq.trans (execInstrSeq mod fuel _ (wRetZeroIf [.localGet pLoc, .localGet endLoc, .i32GeU]) _ _ hGe) ?_; dsimp only
    have hP1 : p + 1 ≤ endPos := natBltTrueIff.mp hLt
    have hBound : p + 0 + 4 ≤ pageBytes := lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32)
    have hC2 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        (wLoadByteOff pLoc 0 ++ [.i32Const 1, .i32GtU]) =
        .normal { stack := .i32 (cond (Nat.blt 1 (memByte mem p)) 1 0) :: rest, locals := locals, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ (wLoadByteOff pLoc 0) _ _ (execWLoadByteOff mod fuel pLoc 0 p rest locals mem hP hLocP hPLt hBound)) ?_; dsimp only
      rw [Nat.add_zero]
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 1] _ _ (execI32Const mod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU mod fuel (memByte mem p) 1 rest locals mem (memByteLtU32 mem p) (natBltTrueIff.mp rfl)
    cases hB : Nat.ble (memByte mem p) 1 with
    | false =>
      have hGt : Nat.blt 1 (memByte mem p) = true := natBltTrueIff.mpr (natBleFalseLt hB)
      rw [hGt] at hC2
      exact execInstrsAppendRet mod fuel (wRetZeroIf _) _ _ _ (execWRetZeroIfTrue mod fuel _ rest locals mem hC2)
    | true =>
      have hGt : Nat.blt 1 (memByte mem p) = false := natBltFalseIff.mpr ((natBleTrueIff _ 1).mp hB)
      rw [hGt] at hC2
      refine Eq.trans (execInstrSeq mod fuel _ (wRetZeroIf _) _ _ (execWRetZeroIfFalse mod fuel _ rest locals mem hC2)) ?_; dsimp only
      have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hP1 hMax)
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 1] _ _ (execI32Const mod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel p 1 rest locals mem hPLt (natBltTrueIff.mp rfl) hP1Lt)) ?_; dsimp only
      exact execLocalSet mod fuel pLoc (.i32 (p + 1)) rest locals locals' mem hSetP

private theorem execWSkipArity (mod : WModule) (fuel pLoc endLoc p endPos : Nat)
    (rest locals locals' : List WVal) (mem : WMem)
    (hP : 1 ≤ mem.pages)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hSetP : listSet locals pLoc (.i32 (p + 4)) = some locals')
    (hPe : p ≤ endPos) (hMax : endPos ≤ maxDcertBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wSkipArity pLoc endLoc) =
      match skipArityOracle (memByte mem) p endPos with
      | none => .ret { stack := .i32 0 :: rest, locals := locals, mem := mem }
      | some _ => .normal { stack := rest, locals := locals', mem := mem } := by
  unfold wSkipArity skipArityOracle
  have hELt := natLtU32OfLe32768 hMax
  have hPLt := natLtU32OfLe32768 (Nat.le_trans hPe hMax)
  have hCheck := execWCheckRem mod fuel pLoc endLoc 4 p endPos rest locals mem hLocP hLocE hPe hELt (natBltTrueIff.mp rfl)
  cases h4 : Nat.ble 4 (endPos - p) with
  | false =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    exact execInstrsAppendRet mod fuel _ _ _ _ (execInstrsAppendRet mod fuel _ _ _ _ hCheck)
  | true =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    refine Eq.trans (execInstrSeq mod fuel _ (wCheckRem pLoc endLoc 4) _ _ hCheck) ?_; dsimp only
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
    have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))
    rw [Nat.add_zero] at hLoad
    have hC2 : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        [.localGet pLoc, .i32Load 0, .i32Const maxArityVal, .i32GtU] =
        .normal { stack := .i32 (cond (Nat.blt maxArityVal (readU32Oracle (memByte mem) p)) 1 0) :: rest, locals := locals, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Load 0] _ _ (execI32Load mod fuel 0 p _ rest locals mem hPLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxArityVal] _ _ (execI32Const mod fuel maxArityVal _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU mod fuel (readU32Oracle (memByte mem) p) maxArityVal rest locals mem (readU32OracleLt mem p) (natBltTrueIff.mp rfl)
    cases hA : Nat.ble (readU32Oracle (memByte mem) p) maxArityVal with
    | false =>
      have hGt : Nat.blt maxArityVal (readU32Oracle (memByte mem) p) = true := natBltTrueIff.mpr (natBleFalseLt hA)
      rw [hGt] at hC2
      exact execInstrsAppendRet mod fuel (wRetZeroIf _) _ _ _ (execWRetZeroIfTrue mod fuel _ rest locals mem hC2)
    | true =>
      have hGt : Nat.blt maxArityVal (readU32Oracle (memByte mem) p) = false := natBltFalseIff.mpr ((natBleTrueIff _ maxArityVal).mp hA)
      rw [hGt] at hC2
      refine Eq.trans (execInstrSeq mod fuel _ (wRetZeroIf _) _ _ (execWRetZeroIfFalse mod fuel _ rest locals mem hC2)) ?_; dsimp only
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 4] _ _ (execI32Const mod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel p 4 rest locals mem hPLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
      exact execLocalSet mod fuel pLoc (.i32 (p + 4)) rest locals locals' mem hSetP

private theorem execCallFn2 (fIdx : Nat) (fn : WFunc) (fuel p endPos res : Nat)
    (rest locals : List WVal) (mem : WMem)
    (hFn : listGetOpt dMod.funcs fIdx = some fn)
    (hTy : fn.typeIdx = 0)
    (hBody : ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos] ++ fn.locals.map wValDefault, mem := mem } fn.body =
      .ret { stack := [.i32 res], locals := lsOut, mem := mem }) :
    execInstrs dMod (fuel + 1) { stack := .i32 endPos :: .i32 p :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i32 res :: rest, locals := locals, mem := mem } := by
  rw [execCall, hFn]
  dsimp only
  rw [hTy]
  dsimp only [dMod, dcertParserWasmModule, listGetOpt]
  have ⟨lsOut, hB⟩ := hBody
  change (match execInstrs dMod fuel { stack := [], locals := [.i32 p, .i32 endPos] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal resSt => _ | .ret resSt => _ | .branch _ _ => _ | .trap => _ | .outOfFuel => _) = _
  rw [hB]
  rfl

/-! ### 7.1 `fn 0` (`fnSkipStr`) Operational Refinement -/

private def skipStrLoopBody : List WInstr :=
  [.localGet 0, .localGet 3, .i32GeU, .brIf 1] ++
  wLoadByteOff 0 0 ++ [.localTee 4, .i32Const 128, .i32LtU,
  .ifElse .empty
    [.localGet 0, .i32Const 1, .i32Add, .localSet 0, .br 1]
    [],
  .localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And,
  .ifElse .empty (
    wCheckRem 0 3 2 ++
    wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1])
    [],
  .localGet 4, .i32Const 224, .i32GeU, .localGet 4, .i32Const 239, .i32LeU, .i32And,
  .ifElse .empty (
    wCheckRem 0 3 3 ++
    wLoadByteOff 0 1 ++ [.localSet 5,
    .localGet 4, .i32Const 224, .i32Eq,
    .ifElse .empty
      [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
       .ifElse .empty [.i32Const 0, .ret] []]
      [.localGet 4, .i32Const 237, .i32Eq,
       .ifElse .empty
         [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]
         [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]]] ++
    wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .i32Const 3, .i32Add, .localSet 0, .br 1])
    [],
  .localGet 4, .i32Const 240, .i32GeU, .localGet 4, .i32Const 244, .i32LeU, .i32And,
  .ifElse .empty (
    wCheckRem 0 3 4 ++
    wLoadByteOff 0 1 ++ [.localSet 5,
    .localGet 4, .i32Const 240, .i32Eq,
    .ifElse .empty
      [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
       .ifElse .empty [.i32Const 0, .ret] []]
      [.localGet 4, .i32Const 244, .i32Eq,
       .ifElse .empty
         [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]
         [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]]] ++
    wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
    .ifElse .empty [.i32Const 0, .ret] []] ++
    wLoadByteOff 0 3 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .i32Const 4, .i32Add, .localSet 0, .br 1])
    [],
  .i32Const 0, .ret]

private theorem execSkipStrSeq3Check (fuel endPos slen strEnd p b0 b1 : Nat) (mem : WMem)
    (hB0Lt : b0 < u32Mod) (hB1Lt : b1 < u32Mod) :
    execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }
      [.localGet 4, .i32Const 224, .i32Eq,
       .ifElse .empty
         [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]
         [.localGet 4, .i32Const 237, .i32Eq,
          .ifElse .empty
            [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] []]
            [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] []]]] =
      cond (cond (natEq b0 224) (Nat.ble 160 b1 && Nat.ble b1 191)
              (cond (natEq b0 237) (Nat.ble 128 b1 && Nat.ble b1 159)
                (Nat.ble 128 b1 && Nat.ble b1 191)))
        (.normal { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem })
        (.ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }) := by
  let ls : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1]
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 224] _ _ (execI32Const dMod fuel 224 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel b0 224 [] ls mem hB0Lt (natBltTrueIff.mp rfl))) ?_; dsimp only
  cases h224 : natEq b0 224 with
  | true =>
    dsimp only [cond]
    have hR := execRangeGuardRetZero dMod fuel 5 b1 160 191 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
    cases hOk : Nat.ble 160 b1 && Nat.ble b1 191 with
    | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ hR
    | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel true [] ls mem _ _ _ hR
  | false =>
    dsimp only [cond]
    have hElse : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 4, .i32Const 237, .i32Eq,
         .ifElse .empty
           [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] []]
           [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] []]] =
        cond (cond (natEq b0 237) (Nat.ble 128 b1 && Nat.ble b1 159) (Nat.ble 128 b1 && Nat.ble b1 191))
          (.normal { stack := [], locals := ls, mem := mem })
          (.ret { stack := [.i32 0], locals := ls, mem := mem }) := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 237] _ _ (execI32Const dMod fuel 237 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel b0 237 [] ls mem hB0Lt (natBltTrueIff.mp rfl))) ?_; dsimp only
      cases h237 : natEq b0 237 with
      | true =>
        dsimp only [cond]
        have hR := execRangeGuardRetZero dMod fuel 5 b1 128 159 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
        cases hOk : Nat.ble 128 b1 && Nat.ble b1 159 with
        | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ hR
        | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel true [] ls mem _ _ _ hR
      | false =>
        dsimp only [cond]
        have hR := execRangeGuardRetZero dMod fuel 5 b1 128 191 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
        cases hOk : Nat.ble 128 b1 && Nat.ble b1 191 with
        | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel false [] ls mem _ _ _ hR
        | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel false [] ls mem _ _ _ hR
    change execInstrs dMod fuel { stack := .i32 0 :: [], locals := ls, mem := mem } _ = _
    rw [execIfElseFalse dMod fuel 0 [] ls mem .empty _ _ rfl, hElse]
    cases h237 : natEq b0 237 <;> dsimp only [cond]
    · cases Nat.ble 128 b1 <;> cases Nat.ble b1 191 <;> rfl
    · cases Nat.ble 128 b1 <;> cases Nat.ble b1 159 <;> rfl

private theorem execSkipStrSeq4Check (fuel endPos slen strEnd p b0 b1 : Nat) (mem : WMem)
    (hB0Lt : b0 < u32Mod) (hB1Lt : b1 < u32Mod) :
    execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }
      [.localGet 4, .i32Const 240, .i32Eq,
       .ifElse .empty
         [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
          .ifElse .empty [.i32Const 0, .ret] []]
         [.localGet 4, .i32Const 244, .i32Eq,
          .ifElse .empty
            [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] []]
            [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
             .ifElse .empty [.i32Const 0, .ret] []]]] =
      cond (cond (natEq b0 240) (Nat.ble 144 b1 && Nat.ble b1 191)
              (cond (natEq b0 244) (Nat.ble 128 b1 && Nat.ble b1 143)
                (Nat.ble 128 b1 && Nat.ble b1 191)))
        (.normal { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem })
        (.ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }) := by
  let ls : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1]
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 240] _ _ (execI32Const dMod fuel 240 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel b0 240 [] ls mem hB0Lt (natBltTrueIff.mp rfl))) ?_; dsimp only
  cases h240 : natEq b0 240 with
  | true =>
    dsimp only [cond]
    have hR := execRangeGuardRetZero dMod fuel 5 b1 144 191 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
    cases hOk : Nat.ble 144 b1 && Nat.ble b1 191 with
    | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ hR
    | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel true [] ls mem _ _ _ hR
  | false =>
    dsimp only [cond]
    have hElse : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 4, .i32Const 244, .i32Eq,
         .ifElse .empty
           [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] []]
           [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
            .ifElse .empty [.i32Const 0, .ret] []]] =
        cond (cond (natEq b0 244) (Nat.ble 128 b1 && Nat.ble b1 143) (Nat.ble 128 b1 && Nat.ble b1 191))
          (.normal { stack := [], locals := ls, mem := mem })
          (.ret { stack := [.i32 0], locals := ls, mem := mem }) := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 244] _ _ (execI32Const dMod fuel 244 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel b0 244 [] ls mem hB0Lt (natBltTrueIff.mp rfl))) ?_; dsimp only
      cases h244 : natEq b0 244 with
      | true =>
        dsimp only [cond]
        have hR := execRangeGuardRetZero dMod fuel 5 b1 128 143 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
        cases hOk : Nat.ble 128 b1 && Nat.ble b1 143 with
        | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ hR
        | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel true [] ls mem _ _ _ hR
      | false =>
        dsimp only [cond]
        have hR := execRangeGuardRetZero dMod fuel 5 b1 128 191 [] ls mem rfl hB1Lt (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
        cases hOk : Nat.ble 128 b1 && Nat.ble b1 191 with
        | true => rw [hOk] at hR; exact execIfElseEmptyNormal dMod fuel false [] ls mem _ _ _ hR
        | false => rw [hOk] at hR; exact execIfElseEmptyRet dMod fuel false [] ls mem _ _ _ hR
    change execInstrs dMod fuel { stack := .i32 0 :: [], locals := ls, mem := mem } _ = _
    rw [execIfElseFalse dMod fuel 0 [] ls mem .empty _ _ rfl, hElse]
    cases h244 : natEq b0 244 <;> dsimp only [cond]
    · cases Nat.ble 128 b1 <;> cases Nat.ble b1 191 <;> rfl
    · cases Nat.ble 128 b1 <;> cases Nat.ble b1 143 <;> rfl

private theorem execSkipStrContCheck (fuel off endPos slen strEnd p b0 b1 : Nat) (mem : WMem)
    (hP : 1 ≤ mem.pages) (hPLt : p < u32Mod) (hBound : p + off + 4 ≤ pageBytes) :
    execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }
      (wLoadByteOff 0 off ++
        [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
         .ifElse .empty [.i32Const 0, .ret] []]) =
      cond (isUtf8Cont (memByte mem (p + off)))
        (.normal { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 (memByte mem (p + off))], mem := mem })
        (.ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 (memByte mem (p + off))], mem := mem }) := by
  let b := memByte mem (p + off)
  let ls0 : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1]
  let ls1 : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b]
  refine Eq.trans (execInstrSeq dMod fuel _ (wLoadByteOff 0 off) _ _ (execWLoadByteOff dMod fuel 0 off p [] ls0 mem hP rfl hPLt hBound)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 5] _ _ (execLocalTee dMod fuel 5 (.i32 b) [] ls0 ls1 mem rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 128] _ _ (execI32Const dMod fuel 128 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32LtU] _ _ (execI32LtU dMod fuel b 128 [] ls1 mem (memByteLtU32 mem _) (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5] _ _ (execLocalGet dMod fuel 5 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 191] _ _ (execI32Const dMod fuel 191 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32GtU] _ _ (execI32GtU dMod fuel b 191 _ ls1 mem (memByteLtU32 mem _) (natBltTrueIff.mp rfl))) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel (Nat.blt b 128) (Nat.blt 191 b) [] ls1 mem)) ?_; dsimp only
  rw [execGuardRetI32Zero dMod fuel (Nat.blt b 128 || Nat.blt 191 b) [] ls1 mem]
  unfold isUtf8Cont
  cases hLo : Nat.ble 128 b with
  | false => rw [natBltTrueIff.mpr (natBleFalseLt hLo)]; rfl
  | true =>
    rw [natBltFalseIff.mpr ((natBleTrueIff 128 b).mp hLo)]
    cases hHi : Nat.ble b 191 with
    | false => rw [natBltTrueIff.mpr (natBleFalseLt hHi)]; rfl
    | true => rw [natBltFalseIff.mpr ((natBleTrueIff b 191).mp hHi)]; rfl

private def skipStrCase1 : List WInstr :=
  [.ifElse .empty [.localGet 0, .i32Const 1, .i32Add, .localSet 0, .br 1] []]

private def skipStrCase2 : List WInstr :=
  [.localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And,
   .ifElse .empty (
     wCheckRem 0 3 2 ++
     wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
     .ifElse .empty [.i32Const 0, .ret] [],
     .localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1]) []]

private def skipStrCase3 : List WInstr :=
  [.localGet 4, .i32Const 224, .i32GeU, .localGet 4, .i32Const 239, .i32LeU, .i32And,
   .ifElse .empty (
     wCheckRem 0 3 3 ++
     wLoadByteOff 0 1 ++ [.localSet 5,
     .localGet 4, .i32Const 224, .i32Eq,
     .ifElse .empty
       [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
        .ifElse .empty [.i32Const 0, .ret] []]
       [.localGet 4, .i32Const 237, .i32Eq,
        .ifElse .empty
          [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or,
           .ifElse .empty [.i32Const 0, .ret] []]
          [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
           .ifElse .empty [.i32Const 0, .ret] []]]] ++
     wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
     .ifElse .empty [.i32Const 0, .ret] [],
     .localGet 0, .i32Const 3, .i32Add, .localSet 0, .br 1]) []]

private def skipStrCase4 : List WInstr :=
  [.localGet 4, .i32Const 240, .i32GeU, .localGet 4, .i32Const 244, .i32LeU, .i32And,
   .ifElse .empty (
     wCheckRem 0 3 4 ++
     wLoadByteOff 0 1 ++ [.localSet 5,
     .localGet 4, .i32Const 240, .i32Eq,
     .ifElse .empty
       [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
        .ifElse .empty [.i32Const 0, .ret] []]
       [.localGet 4, .i32Const 244, .i32Eq,
        .ifElse .empty
          [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or,
           .ifElse .empty [.i32Const 0, .ret] []]
          [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
           .ifElse .empty [.i32Const 0, .ret] []]]] ++
     wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
     .ifElse .empty [.i32Const 0, .ret] []] ++
     wLoadByteOff 0 3 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or,
     .ifElse .empty [.i32Const 0, .ret] [],
     .localGet 0, .i32Const 4, .i32Add, .localSet 0, .br 1]) []]

private theorem skipStrLoopBodyEq :
    skipStrLoopBody =
      ([.localGet 0, .localGet 3, .i32GeU, .brIf 1] ++ wLoadByteOff 0 0 ++ [.localTee 4, .i32Const 128, .i32LtU]) ++
      (skipStrCase1 ++ (skipStrCase2 ++ (skipStrCase3 ++ (skipStrCase4 ++ [.i32Const 0, .ret])))) := by
  rfl

private theorem execSkipStrLoop (mem : WMem) (endPos slen strEnd : Nat)
    (hP : 1 ≤ mem.pages) (hMax : strEnd ≤ maxDcertBytes) :
    ∀ (rem fuel p b0 b1 : Nat), p ≤ strEnd → strEnd - p ≤ rem → rem + 1 ≤ fuel →
      match skipUtf8Loop (memByte mem) strEnd rem p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }
          [.loop .empty skipStrLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ b0' b1', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1], mem := mem }
          [.loop .empty skipStrLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0', .i32 b1'], mem := mem }
  | rem, 0, _, _, _, _, _, hFuel => False.elim (Nat.not_lt_zero _ hFuel)
  | 0, fuel + 1, p, b0, b1, hLe, hRem, _ => by
    have hEq : p = strEnd := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipUtf8Loop
    rw [natEqRefl]; dsimp only [cond]
    refine ⟨b0, b1, ?_⟩
    rw [execLoopUnroll]
    have hPLt := natLtU32OfLe32768 hMax
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 p, .i32 b0, .i32 b1]
    have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 0, .localGet 3, .i32GeU, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32GeU] _ _ (execI32GeU dMod fuel p p [] ls mem hPLt hPLt)) ?_; dsimp only
      rw [natBleOfLe (Nat.le_refl p)]
      exact execBrIfBool dMod fuel 1 true [] ls mem
    have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
        .branch 1 { stack := [], locals := ls, mem := mem } := by
      rw [skipStrLoopBodyEq]; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
    rw [hB]
  | rem + 1, fuel + 1, p, b0, b1, hLe, hRem, hFuel => by
    unfold skipUtf8Loop
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hSLt := natLtU32OfLe32768 hMax
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 b0, .i32 b1]
    cases hEqB : natEq p strEnd with
    | true =>
      dsimp only [cond]
      have hEq : p = strEnd := natEqTrueIff.mp hEqB
      subst hEq
      refine ⟨b0, b1, ?_⟩
      rw [execLoopUnroll]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 0, .localGet 3, .i32GeU, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32GeU] _ _ (execI32GeU dMod fuel p p [] ls mem hPLt hPLt)) ?_; dsimp only
        rw [natBleOfLe (Nat.le_refl p)]
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        rw [skipStrLoopBodyEq]; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB]
    | false =>
      dsimp only [cond]
      have hLt : p < strEnd := by
        cases Nat.eq_or_lt_of_le hLe with
        | inl he => exact False.elim (natEqFalseIff.mp hEqB he)
        | inr hlt => exact hlt
      have hFuel' : rem + 1 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      have hRem1 : strEnd - (p + 1) ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hRem)
      let c0 := memByte mem p
      let ls1 : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 b1]
      have hPrefix : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 0, .localGet 3, .i32GeU, .brIf 1] ++ wLoadByteOff 0 0 ++ [.localTee 4, .i32Const 128, .i32LtU]) =
          .normal { stack := [.i32 (cond (Nat.blt c0 128) 1 0)], locals := ls1, mem := mem } := by
        rw [listAppendAssoc]
        refine Eq.trans (execSeq (st' := { stack := [], locals := ls, mem := mem }) ?_) ?_
        · refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32GeU] _ _ (execI32GeU dMod fuel p strEnd [] ls mem hPLt hSLt)) ?_; dsimp only
          rw [natBleFalseOfLt hLt]
          exact execBrIfBool dMod fuel 1 false [] ls mem
        refine Eq.trans (execSeq (execWLoadByteOff dMod fuel 0 0 p [] ls mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (Nat.zero_le 32)))) ?_
        rw [Nat.add_zero]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 4] _ _ (execLocalTee dMod fuel 4 (.i32 c0) [] ls ls1 mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 128] _ _ (execI32Const dMod fuel 128 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        exact execI32LtU dMod fuel c0 128 [] ls1 mem (memByteLtU32 mem p) (natBltTrueIff.mp rfl)
      cases h1 : Nat.blt c0 128 with
      | true =>
        dsimp only [cond]
        have hC1 : execInstrs dMod fuel { stack := [.i32 1], locals := ls1, mem := mem } skipStrCase1 =
            .branch 0 { stack := [], locals := [.i32 (p + 1), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 b1], mem := mem } := by
          unfold skipStrCase1
          apply execIfElseEmptyBranchSucc dMod fuel 0 true [] ls1 mem
          have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hLt hMax)
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 1 [] ls1 mem hPLt (natBltTrueIff.mp rfl) hP1Lt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 1)) [] ls1 _ mem rfl)) ?_; dsimp only
          exact execBr dMod fuel 1 _
        have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
            .branch 0 { stack := [], locals := [.i32 (p + 1), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 b1], mem := mem } := by
          rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; exact execSeqBr hC1
        have ih := execSkipStrLoop mem endPos slen strEnd hP hMax rem fuel (p + 1) c0 b1 hLt hRem1 hFuel'
        cases hRec : skipUtf8Loop (memByte mem) strEnd rem (p + 1) with
        | none =>
          rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
          refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
        | some q =>
          rw [hRec] at ih; have ⟨b0', b1', hIh⟩ := ih
          refine ⟨b0', b1', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
      | false =>
        dsimp only [cond]
        have hSkip1 : execInstrs dMod fuel { stack := [.i32 0], locals := ls1, mem := mem } skipStrCase1 =
            .normal { stack := [], locals := ls1, mem := mem } :=
          execIfElseEmptyNormal dMod fuel false [] ls1 mem _ _ _ (execInstrsNil dMod fuel _)
        have hCond2 := execByteInRange dMod fuel 4 c0 194 223 [] ls1 mem rfl (memByteLtU32 mem p) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
        cases h2 : Nat.ble 194 c0 && Nat.ble c0 223 with
        | true =>
          dsimp only [cond]
          have hCk2 := execWCheckRem dMod fuel 0 3 2 p strEnd [] ls1 mem rfl rfl hLe hSLt (natBltTrueIff.mp rfl)
          cases hR2 : Nat.ble 2 (strEnd - p) with
          | false =>
            dsimp only [cond]
            rw [hR2] at hCk2; dsimp only [cond] at hCk2
            refine ⟨ls1, ?_⟩
            rw [execLoopUnroll]
            have hC2 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase2 =
                .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
              have hEq2 : skipStrCase2 = [.localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And] ++
                  [.ifElse .empty (wCheckRem 0 3 2 ++ (wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] [], .localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1])) []] := by
                rfl
              rw [hEq2, execSeq hCond2, h2]
              exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ (execSeqRet hCk2)
            rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeqRet hC2]
          | true =>
            dsimp only [cond]
            rw [hR2] at hCk2; dsimp only [cond] at hCk2
            have h2Le : p + 2 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 2 _).mp hR2)
            have hContCheck := execSkipStrContCheck fuel 1 endPos slen strEnd p c0 b1 mem hP hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 1 32 |>.mp rfl))
            have hEq2 : skipStrCase2 = [.localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And] ++
                [.ifElse .empty (wCheckRem 0 3 2 ++ ((wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++ [.localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1])) []] := by
              rfl
            cases hCont1 : isUtf8Cont (memByte mem (p + 1)) with
            | false =>
              dsimp only [cond]
              rw [hCont1] at hContCheck; dsimp only [cond] at hContCheck
              refine ⟨[.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 (memByte mem (p + 1))], ?_⟩
              rw [execLoopUnroll]
              have hC2 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase2 =
                  .ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 (memByte mem (p + 1))], mem := mem } := by
                rw [hEq2, execSeq hCond2, h2]
                apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                dsimp only [cond]; rw [execSeq hCk2]; exact execSeqRet hContCheck
              rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeqRet hC2]
            | true =>
              dsimp only [cond]
              rw [hCont1] at hContCheck; dsimp only [cond] at hContCheck
              let c1 := memByte mem (p + 1)
              have hC2 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase2 =
                  .branch 0 { stack := [], locals := [.i32 (p + 2), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c1], mem := mem } := by
                rw [hEq2, execSeq hCond2, h2]
                apply execIfElseEmptyBranchSucc dMod fuel 0 true [] ls1 mem
                dsimp only [cond]; rw [execSeq hCk2, execSeq hContCheck]
                have hP2Lt := natLtU32OfLe32768 (Nat.le_trans h2Le hMax)
                refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 2 [] _ mem hPLt (natBltTrueIff.mp rfl) hP2Lt)) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 2)) [] _ _ mem rfl)) ?_; dsimp only
                exact execBr dMod fuel 1 _
              have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
                  .branch 0 { stack := [], locals := [.i32 (p + 2), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c1], mem := mem } := by
                rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1]; exact execSeqBr hC2
              have hRem2 : strEnd - (p + 2) ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_succ (p + 1))) hRem1
              have ih := execSkipStrLoop mem endPos slen strEnd hP hMax rem fuel (p + 2) c0 c1 h2Le hRem2 hFuel'
              cases hRec : skipUtf8Loop (memByte mem) strEnd rem (p + 2) with
              | none =>
                rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
                refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
              | some q =>
                rw [hRec] at ih; have ⟨b0', b1', hIh⟩ := ih
                refine ⟨b0', b1', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
        | false =>
          dsimp only [cond]
          have hSkip2 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase2 =
              .normal { stack := [], locals := ls1, mem := mem } := by
            have hEq2 : skipStrCase2 = [.localGet 4, .i32Const 194, .i32GeU, .localGet 4, .i32Const 223, .i32LeU, .i32And] ++
                [.ifElse .empty (wCheckRem 0 3 2 ++ wLoadByteOff 0 1 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] [], .localGet 0, .i32Const 2, .i32Add, .localSet 0, .br 1]) []] := rfl
            rw [hEq2, execSeq hCond2, h2]
            exact execIfElseEmptyNormal dMod fuel false [] ls1 mem _ _ _ (execInstrsNil dMod fuel _)
          have hCond3 := execByteInRange dMod fuel 4 c0 224 239 [] ls1 mem rfl (memByteLtU32 mem p) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
          cases h3 : Nat.ble 224 c0 && Nat.ble c0 239 with
          | true =>
            dsimp only [cond]
            have hCk3 := execWCheckRem dMod fuel 0 3 3 p strEnd [] ls1 mem rfl rfl hLe hSLt (natBltTrueIff.mp rfl)
            have hEq3 : skipStrCase3 = [.localGet 4, .i32Const 224, .i32GeU, .localGet 4, .i32Const 239, .i32LeU, .i32And] ++
                [.ifElse .empty (wCheckRem 0 3 3 ++ ((wLoadByteOff 0 1 ++ [.localSet 5]) ++
                  ([.localGet 4, .i32Const 224, .i32Eq,
                    .ifElse .empty [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]
                      [.localGet 4, .i32Const 237, .i32Eq,
                       .ifElse .empty [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]
                         [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]]] ++
                   ((wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++
                    [.localGet 0, .i32Const 3, .i32Add, .localSet 0, .br 1])))) []] := by
              rfl
            cases hR3 : Nat.ble 3 (strEnd - p) with
            | false =>
              dsimp only [cond]
              rw [hR3] at hCk3; dsimp only [cond] at hCk3
              refine ⟨ls1, ?_⟩
              rw [execLoopUnroll]
              have hC3 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase3 =
                  .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
                rw [hEq3, execSeq hCond3, h3]
                exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ (execSeqRet hCk3)
              rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeqRet hC3]
            | true =>
              dsimp only [cond]
              rw [hR3] at hCk3; dsimp only [cond] at hCk3
              have h3Le : p + 3 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 3 _).mp hR3)
              let c1 := memByte mem (p + 1)
              let c2 := memByte mem (p + 2)
              let ls2 : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c1]
              have hLoad1 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } (wLoadByteOff 0 1 ++ [.localSet 5]) =
                  .normal { stack := [], locals := ls2, mem := mem } := by
                rw [execSeq (execWLoadByteOff dMod fuel 0 1 p [] ls1 mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 1 32 |>.mp rfl)))]
                exact execLocalSet dMod fuel 5 (.i32 c1) [] ls1 ls2 mem rfl
              have hS3 := execSkipStrSeq3Check fuel endPos slen strEnd p c0 c1 mem (memByteLtU32 mem p) (memByteLtU32 mem (p + 1))
              unfold isUtf8Seq3Ok; dsimp only [isUtf8Cont]
              cases hB1Ok : cond (natEq (memByte mem p) 224) (Nat.ble 160 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 191)
                  (cond (natEq (memByte mem p) 237) (Nat.ble 128 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 159)
                    (Nat.ble 128 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 191)) with
              | false =>
                rw [Bool.false_and]; dsimp only [cond]
                dsimp only [c0, c1] at hS3; rw [hB1Ok] at hS3; dsimp only [cond] at hS3
                refine ⟨ls2, ?_⟩
                rw [execLoopUnroll]
                have hC3 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase3 =
                    .ret { stack := [.i32 0], locals := ls2, mem := mem } := by
                  rw [hEq3, execSeq hCond3, h3]
                  apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                  dsimp only [cond]; rw [execSeq hCk3, execSeq hLoad1]; exact execSeqRet hS3
                rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeqRet hC3]
              | true =>
                rw [Bool.true_and]
                dsimp only [c0, c1] at hS3; rw [hB1Ok] at hS3; dsimp only [cond] at hS3
                have hC2Check := execSkipStrContCheck fuel 2 endPos slen strEnd p c0 c1 mem hP hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 2 32 |>.mp rfl))
                cases hCont2 : isUtf8Cont c2 with
                | false =>
                  have hCont2' : (Nat.ble 128 c2 && Nat.ble c2 191) = false := hCont2
                  rw [hCont2']
                  rw [hCont2] at hC2Check
                  refine ⟨[.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], ?_⟩
                  rw [execLoopUnroll]
                  have hC3 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase3 =
                      .ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], mem := mem } := by
                    rw [hEq3, execSeq hCond3, h3]
                    apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                    dsimp only [cond]; rw [execSeq hCk3, execSeq hLoad1, execSeq hS3]; exact execSeqRet hC2Check
                  rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeqRet hC3]
                | true =>
                  have hCont2' : (Nat.ble 128 c2 && Nat.ble c2 191) = true := hCont2
                  rw [hCont2']
                  rw [hCont2] at hC2Check
                  have hC3 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase3 =
                      .branch 0 { stack := [], locals := [.i32 (p + 3), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], mem := mem } := by
                    rw [hEq3, execSeq hCond3, h3]
                    apply execIfElseEmptyBranchSucc dMod fuel 0 true [] ls1 mem
                    dsimp only [cond]; rw [execSeq hCk3, execSeq hLoad1, execSeq hS3, execSeq hC2Check]
                    have hP3Lt := natLtU32OfLe32768 (Nat.le_trans h3Le hMax)
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 3 [] _ mem hPLt (natBltTrueIff.mp rfl) hP3Lt)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 3)) [] _ _ mem rfl)) ?_; dsimp only
                    exact execBr dMod fuel 1 _
                  have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
                      .branch 0 { stack := [], locals := [.i32 (p + 3), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], mem := mem } := by
                    rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2]; exact execSeqBr hC3
                  have hRem3 : strEnd - (p + 3) ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right (p + 1) 2)) hRem1
                  have ih := execSkipStrLoop mem endPos slen strEnd hP hMax rem fuel (p + 3) c0 c2 h3Le hRem3 hFuel'
                  cases hRec : skipUtf8Loop (memByte mem) strEnd rem (p + 3) with
                  | none =>
                    rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
                    refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
                  | some q =>
                    rw [hRec] at ih; have ⟨b0', b1', hIh⟩ := ih
                    refine ⟨b0', b1', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
          | false =>
            dsimp only [cond]
            have hSkip3 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase3 =
                .normal { stack := [], locals := ls1, mem := mem } := by
              have hEq3' : skipStrCase3 = [.localGet 4, .i32Const 224, .i32GeU, .localGet 4, .i32Const 239, .i32LeU, .i32And] ++
                  [.ifElse .empty (wCheckRem 0 3 3 ++ wLoadByteOff 0 1 ++ [.localSet 5, .localGet 4, .i32Const 224, .i32Eq, .ifElse .empty [.localGet 5, .i32Const 160, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []] [.localGet 4, .i32Const 237, .i32Eq, .ifElse .empty [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 159, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []] [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]]] ++ wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] [], .localGet 0, .i32Const 3, .i32Add, .localSet 0, .br 1]) []] := rfl
              rw [hEq3', execSeq hCond3, h3]
              exact execIfElseEmptyNormal dMod fuel false [] ls1 mem _ _ _ (execInstrsNil dMod fuel _)
            have hCond4 := execByteInRange dMod fuel 4 c0 240 244 [] ls1 mem rfl (memByteLtU32 mem p) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
            cases h4 : Nat.ble 240 c0 && Nat.ble c0 244 with
            | false =>
              dsimp only [cond]
              refine ⟨ls1, ?_⟩
              rw [execLoopUnroll]
              have hSkip4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                  .normal { stack := [], locals := ls1, mem := mem } := by
                have hEq4' : skipStrCase4 = [.localGet 4, .i32Const 240, .i32GeU, .localGet 4, .i32Const 244, .i32LeU, .i32And] ++
                    [.ifElse .empty (wCheckRem 0 3 4 ++ wLoadByteOff 0 1 ++ [.localSet 5, .localGet 4, .i32Const 240, .i32Eq, .ifElse .empty [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []] [.localGet 4, .i32Const 244, .i32Eq, .ifElse .empty [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []] [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]]] ++ wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []] ++ wLoadByteOff 0 3 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] [], .localGet 0, .i32Const 4, .i32Add, .localSet 0, .br 1]) []] := rfl
                rw [hEq4', execSeq hCond4, h4]
                exact execIfElseEmptyNormal dMod fuel false [] ls1 mem _ _ _ (execInstrsNil dMod fuel _)
              have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
                  .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
                rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3, execSeq hSkip4]
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 0] [.ret] _ (execI32Const dMod fuel 0 _ u32ModPos)) ?_; dsimp only
                exact execRet dMod fuel _
              rw [hRet]
            | true =>
              dsimp only [cond]
              have hCk4 := execWCheckRem dMod fuel 0 3 4 p strEnd [] ls1 mem rfl rfl hLe hSLt (natBltTrueIff.mp rfl)
              have hEq4 : skipStrCase4 = [.localGet 4, .i32Const 240, .i32GeU, .localGet 4, .i32Const 244, .i32LeU, .i32And] ++
                  [.ifElse .empty (wCheckRem 0 3 4 ++ ((wLoadByteOff 0 1 ++ [.localSet 5]) ++
                    ([.localGet 4, .i32Const 240, .i32Eq,
                      .ifElse .empty [.localGet 5, .i32Const 144, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]
                        [.localGet 4, .i32Const 244, .i32Eq,
                         .ifElse .empty [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 143, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]
                           [.localGet 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]]] ++
                     ((wLoadByteOff 0 2 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++
                      ((wLoadByteOff 0 3 ++ [.localTee 5, .i32Const 128, .i32LtU, .localGet 5, .i32Const 191, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++
                       [.localGet 0, .i32Const 4, .i32Add, .localSet 0, .br 1]))))) []] := by
                rfl
              cases hR4 : Nat.ble 4 (strEnd - p) with
              | false =>
                dsimp only [cond]
                rw [hR4] at hCk4; dsimp only [cond] at hCk4
                refine ⟨ls1, ?_⟩
                rw [execLoopUnroll]
                have hC4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                    .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
                  rw [hEq4, execSeq hCond4, h4]
                  exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ (execSeqRet hCk4)
                rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3, execSeqRet hC4]
              | true =>
                dsimp only [cond]
                rw [hR4] at hCk4; dsimp only [cond] at hCk4
                have h4Le : p + 4 ≤ strEnd := natAddLeOfSubLe hLe ((natBleTrueIff 4 _).mp hR4)
                let c1 := memByte mem (p + 1)
                let c2 := memByte mem (p + 2)
                let c3 := memByte mem (p + 3)
                let ls2 : List WVal := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c1]
                have hLoad1 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } (wLoadByteOff 0 1 ++ [.localSet 5]) =
                    .normal { stack := [], locals := ls2, mem := mem } := by
                  rw [execSeq (execWLoadByteOff dMod fuel 0 1 p [] ls1 mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 1 32 |>.mp rfl)))]
                  exact execLocalSet dMod fuel 5 (.i32 c1) [] ls1 ls2 mem rfl
                have hS4 := execSkipStrSeq4Check fuel endPos slen strEnd p c0 c1 mem (memByteLtU32 mem p) (memByteLtU32 mem (p + 1))
                unfold isUtf8Seq4Ok; dsimp only [isUtf8Cont]
                cases hB1Ok : cond (natEq (memByte mem p) 240) (Nat.ble 144 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 191)
                    (cond (natEq (memByte mem p) 244) (Nat.ble 128 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 143)
                      (Nat.ble 128 (memByte mem (p + 1)) && Nat.ble (memByte mem (p + 1)) 191)) with
                | false =>
                  rw [Bool.false_and, Bool.false_and]; dsimp only [cond]
                  dsimp only [c0, c1] at hS4; rw [hB1Ok] at hS4; dsimp only [cond] at hS4
                  refine ⟨ls2, ?_⟩
                  rw [execLoopUnroll]
                  have hC4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                      .ret { stack := [.i32 0], locals := ls2, mem := mem } := by
                    rw [hEq4, execSeq hCond4, h4]
                    apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                    dsimp only [cond]; rw [execSeq hCk4, execSeq hLoad1]; exact execSeqRet hS4
                  rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3, execSeqRet hC4]
                | true =>
                  rw [Bool.true_and]
                  dsimp only [c0, c1] at hS4; rw [hB1Ok] at hS4; dsimp only [cond] at hS4
                  have hC2Check := execSkipStrContCheck fuel 2 endPos slen strEnd p c0 c1 mem hP hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 2 32 |>.mp rfl))
                  cases hCont2 : isUtf8Cont c2 with
                  | false =>
                    have hCont2' : (Nat.ble 128 c2 && Nat.ble c2 191) = false := hCont2
                    rw [hCont2', Bool.false_and]; dsimp only [cond]
                    rw [hCont2] at hC2Check; dsimp only [cond] at hC2Check
                    refine ⟨[.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], ?_⟩
                    rw [execLoopUnroll]
                    have hC4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                        .ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c2], mem := mem } := by
                      rw [hEq4, execSeq hCond4, h4]
                      apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                      dsimp only [cond]; rw [execSeq hCk4, execSeq hLoad1, execSeq hS4]; exact execSeqRet hC2Check
                    rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3, execSeqRet hC4]
                  | true =>
                    have hCont2' : (Nat.ble 128 c2 && Nat.ble c2 191) = true := hCont2
                    rw [hCont2', Bool.true_and]
                    rw [hCont2] at hC2Check; dsimp only [cond] at hC2Check
                    have hC3Check := execSkipStrContCheck fuel 3 endPos slen strEnd p c0 c2 mem hP hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 3 32 |>.mp rfl))
                    cases hCont3 : isUtf8Cont c3 with
                    | false =>
                      have hCont3' : (Nat.ble 128 c3 && Nat.ble c3 191) = false := hCont3
                      rw [hCont3']
                      rw [hCont3] at hC3Check
                      refine ⟨[.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c3], ?_⟩
                      rw [execLoopUnroll]
                      have hC4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                          .ret { stack := [.i32 0], locals := [.i32 p, .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c3], mem := mem } := by
                        rw [hEq4, execSeq hCond4, h4]
                        apply execIfElseEmptyRet dMod fuel true [] ls1 mem
                        dsimp only [cond]; rw [execSeq hCk4, execSeq hLoad1, execSeq hS4, execSeq hC2Check]; exact execSeqRet hC3Check
                      rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3, execSeqRet hC4]
                    | true =>
                      have hCont3' : (Nat.ble 128 c3 && Nat.ble c3 191) = true := hCont3
                      rw [hCont3']
                      rw [hCont3] at hC3Check
                      have hC4 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipStrCase4 =
                          .branch 0 { stack := [], locals := [.i32 (p + 4), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c3], mem := mem } := by
                        rw [hEq4, execSeq hCond4, h4]
                        apply execIfElseEmptyBranchSucc dMod fuel 0 true [] ls1 mem
                        dsimp only [cond]; rw [execSeq hCk4, execSeq hLoad1, execSeq hS4, execSeq hC2Check, execSeq hC3Check]
                        have hP4Lt := natLtU32OfLe32768 (Nat.le_trans h4Le hMax)
                        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 4 [] _ mem hPLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 4)) [] _ _ mem rfl)) ?_; dsimp only
                        exact execBr dMod fuel 1 _
                      have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipStrLoopBody =
                          .branch 0 { stack := [], locals := [.i32 (p + 4), .i32 endPos, .i32 slen, .i32 strEnd, .i32 c0, .i32 c3], mem := mem } := by
                        rw [skipStrLoopBodyEq, execSeq hPrefix, h1]; dsimp only [cond]; rw [execSeq hSkip1, execSeq hSkip2, execSeq hSkip3]; exact execSeqBr hC4
                      have hRem4 : strEnd - (p + 4) ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right (p + 1) 3)) hRem1
                      have ih := execSkipStrLoop mem endPos slen strEnd hP hMax rem fuel (p + 4) c0 c3 h4Le hRem4 hFuel'
                      cases hRec : skipUtf8Loop (memByte mem) strEnd rem (p + 4) with
                      | none =>
                        rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
                        refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
                      | some q =>
                        rw [hRec] at ih; have ⟨b0', b1', hIh⟩ := ih
                        refine ⟨b0', b1', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private theorem fnSkipStrBodyEq :
    fnSkipStr.body =
      wGuardRange 0 1 ++
      (wCheckRem 0 1 4 ++
      ([.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
      (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
      ([.localGet 0, .localGet 2, .i32Add, .localSet 3] ++
      ([.block .empty [.loop .empty skipStrLoopBody]] ++ wRetSucc 0))))) := by
  rfl

private theorem execFnSkipStrBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 1 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipStr.locals.map wValDefault, mem := mem }
      fnSkipStr.body =
      .ret { stack := [.i32 (optPosEncode (skipStrOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipStr.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipStrBodyEq]
  unfold skipStrOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    have hCk4 := execWCheckRem dMod fuel 0 1 4 pos endPos [] ls0 mem rfl rfl hPe hEndLt (natBltTrueIff.mp rfl)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false =>
      rw [h4] at hCk4; dsimp only [cond, optPosEncode] at hCk4 ⊢
      exact ⟨ls0, by rw [execSeq hG, execSeqRet hCk4]⟩
    | true =>
      rw [h4] at hCk4; dsimp only [cond] at hCk4 ⊢
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      let slen := readU32Oracle (memByte mem) pos
      let ls1 : List WVal := [.i32 (pos + 4), .i32 endPos, .i32 slen, .i32 0, .i32 0, .i32 0]
      have hRead : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          [.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] =
          .normal { stack := [], locals := ls1, mem := mem } := by
        have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))
        rw [Nat.add_zero] at hLoad
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 pos _ [] ls0 mem hPosLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 2] _ _ (execLocalSet dMod fuel 2 (.i32 slen) [] ls0 _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pos 4 [] _ mem hPosLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
        exact execLocalSet dMod fuel 0 (.i32 (pos + 4)) [] _ ls1 mem rfl
      have hGt := execGtSubRetZero dMod fuel 2 1 0 slen (pos + 4) endPos [] ls1 mem rfl rfl rfl (readU32OracleLt mem pos) hP4 hEndLt
      cases hS : Nat.ble slen (endPos - (pos + 4)) with
      | false =>
        rw [hS] at hGt; dsimp only [cond, optPosEncode] at hGt ⊢
        exact ⟨ls1, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeqRet hGt]⟩
      | true =>
        rw [hS] at hGt; dsimp only [cond] at hGt ⊢
        have hStrEndLe : pos + 4 + slen ≤ endPos := natAddLeOfSubLe hP4 ((natBleTrueIff slen _).mp hS)
        have hStrEndLt := natLtU32OfLe32768 (Nat.le_trans hStrEndLe hMax)
        have hSlenLt := natLtU32OfLe32768 (Nat.le_trans (Nat.le_add_left slen (pos + 4)) (Nat.le_trans hStrEndLe hMax))
        let ls2 : List WVal := [.i32 (pos + 4), .i32 endPos, .i32 slen, .i32 (pos + 4 + slen), .i32 0, .i32 0]
        have hSetEnd : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
            [.localGet 0, .localGet 2, .i32Add, .localSet 3] =
            .normal { stack := [], locals := ls2, mem := mem } := by
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel (pos + 4) slen [] ls1 mem hP4Lt hSlenLt hStrEndLt)) ?_; dsimp only
          exact execLocalSet dMod fuel 3 (.i32 (pos + 4 + slen)) [] ls1 ls2 mem rfl
        have hSlenFuel : slen + 1 ≤ fuel := by
          have h1 : slen ≤ endPos - pos := Nat.le_trans ((natBleTrueIff slen _).mp hS) (natSubLeSubLeft (Nat.le_add_right pos 4))
          exact Nat.le_trans (Nat.add_le_add_right h1 1) hFuel
        have hLoop := execSkipStrLoop mem endPos slen (pos + 4 + slen) hP (Nat.le_trans hStrEndLe hMax)
          slen fuel (pos + 4) 0 0 (Nat.le_add_right _ _) (by rw [natAddSubCancelLeft]; exact Nat.le_refl slen) hSlenFuel
        cases hRes : skipUtf8Loop (memByte mem) (pos + 4 + slen) slen (pos + 4) with
        | none =>
          rw [hRes] at hLoop; dsimp only [optPosEncode]
          have ⟨lsOut, hL⟩ := hLoop
          exact ⟨lsOut, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq hGt, execSeq hSetEnd, execSeqRet (execBlockRet dMod fuel _ _ _ hL)]⟩
        | some q =>
          rw [hRes] at hLoop; dsimp only [optPosEncode]
          have ⟨b0', b1', hL⟩ := hLoop
          have ⟨_, hQEq⟩ := skipUtf8LoopRange (memByte mem) (pos + 4 + slen) slen (pos + 4) q (Nat.le_add_right _ _) hRes
          have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (hQEq ▸ Nat.le_trans hStrEndLe hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          refine ⟨[.i32 q, .i32 endPos, .i32 slen, .i32 (pos + 4 + slen), .i32 b0', .i32 b1'], ?_⟩
          rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq hGt, execSeq hSetEnd, execSeq (execBlockBranch0 dMod fuel _ _ _ hL)]
          exact execWRetSucc dMod fuel 0 q [] _ mem rfl hQ1Lt

private theorem execCallSkipStr (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 2 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 0] =
      .normal { stack := .i32 (optPosEncode (skipStrOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 0 fnSkipStr f pos endPos _ rest locals mem rfl rfl
      (execFnSkipStrBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

/-! ### 7.2 `fn 1` (`fnSkipTaintSet`) & `fn 2` (`fnSkipTaint`) Operational Refinement -/

private def skipTaintSetLoopBody : List WInstr :=
  [.localGet 5, .i32Eqz, .brIf 1,
   .localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .localSet 3,
   .localGet 0, .i32Const 4, .i32Add, .localSet 0,
   .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
   .br 0]

private theorem execSkipTaintSetLoop (mem : WMem) (endPos cnt : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (left fuel p prev cur : Nat),
      p + 4 * left ≤ endPos → prev < u32Mod → left < u32Mod → left + 1 ≤ fuel →
      match skipTaintSetLoop (memByte mem) left prev p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 cnt, .i32 prev, .i32 cur, .i32 left], mem := mem }
          [.loop .empty skipTaintSetLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ prev' cur', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 cnt, .i32 prev, .i32 cur, .i32 left], mem := mem }
          [.loop .empty skipTaintSetLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 cnt, .i32 prev', .i32 cur', .i32 0], mem := mem }
  | _, 0, _, _, _, _, _, _, hFuel => False.elim (Nat.not_lt_zero _ hFuel)
  | 0, fuel + 1, p, prev, cur, _, _, _, _ => by
    unfold skipTaintSetLoop
    refine ⟨prev, cur, ?_⟩
    rw [execLoopUnroll]
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 cnt, .i32 prev, .i32 cur, .i32 0]
    have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 5, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5] _ _ (execLocalGet dMod fuel 5 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
      exact execBrIfBool dMod fuel 1 true [] ls mem
    have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTaintSetLoopBody =
        .branch 1 { stack := [], locals := ls, mem := mem } := by
      have hEq : skipTaintSetLoopBody = [.localGet 5, .i32Eqz, .brIf 1] ++
          [.localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU, .ifElse .empty [.i32Const 0, .ret] [],
           .localGet 4, .localSet 3, .localGet 0, .i32Const 4, .i32Add, .localSet 0,
           .localGet 5, .i32Const 1, .i32Sub, .localSet 5, .br 0] := rfl
      rw [hEq]; exact execSeqBr hExit
    rw [hB]
  | left + 1, fuel + 1, p, prev, cur, hBound, hPrevLt, hLeftLt, hFuel => by
    unfold skipTaintSetLoop; dsimp only
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 cnt, .i32 prev, .i32 cur, .i32 (left + 1)]
    let v := readU32Oracle (memByte mem) p
    let ls1 : List WVal := [.i32 p, .i32 endPos, .i32 cnt, .i32 prev, .i32 v, .i32 (left + 1)]
    have hP4Le : p + 4 ≤ endPos :=
      Nat.le_trans (by rw [Nat.mul_succ, Nat.add_comm (4 * left) 4, ← Nat.add_assoc]; exact Nat.le_add_right _ _) hBound
    have hPLt := natLtU32OfLe32768 (Nat.le_trans (Nat.le_trans (Nat.le_add_right p 4) hP4Le) hMax)
    have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4Le hMax)
    have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans (Nat.le_trans (Nat.le_add_right p 4) hP4Le) hMax) (Nat.zero_le 32))
    rw [Nat.add_zero] at hLoad
    have hStep1 : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 5, .i32Eqz, .brIf 1, .localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU] =
        .normal { stack := [.i32 (cond (Nat.ble v prev) 1 0)], locals := ls1, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5] _ _ (execLocalGet dMod fuel 5 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (left + 1) [] ls mem hLeftLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      refine Eq.trans (execInstrSeq dMod fuel _ [.brIf 1] _ _ (execBrIfBool dMod fuel 1 false [] ls mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 p _ [] ls mem hPLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 4] _ _ (execLocalTee dMod fuel 4 (.i32 v) [] ls ls1 mem rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
      exact execI32LeU dMod fuel v prev [] ls1 mem (readU32OracleLt mem p) hPrevLt
    cases hLt : Nat.blt prev v with
    | false =>
      dsimp only [cond]
      have hLe : Nat.ble v prev = true := natBleOfLe (natBltFalseIff.mp hLt)
      rw [hLe] at hStep1
      refine ⟨ls1, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTaintSetLoopBody =
          .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
        unfold skipTaintSetLoopBody
        refine execInstrsAppendRet dMod fuel
          ([.localGet 5, .i32Eqz, .brIf 1, .localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU] ++
           [.ifElse .empty [.i32Const 0, .ret] []]) _ _ _ ?_
        refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStep1) ?_; dsimp only
        exact execGuardRetI32Zero dMod fuel true [] ls1 mem
      rw [hRet]
    | true =>
      dsimp only [cond]
      have hLe : Nat.ble v prev = false := natBleFalseOfLt (natBltTrueIff.mp hLt)
      rw [hLe] at hStep1
      let ls2 : List WVal := [.i32 (p + 4), .i32 endPos, .i32 cnt, .i32 v, .i32 v, .i32 left]
      have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTaintSetLoopBody =
          .branch 0 { stack := [], locals := ls2, mem := mem } := by
        unfold skipTaintSetLoopBody
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5, .i32Eqz, .brIf 1, .localGet 0, .i32Load 0, .localTee 4, .localGet 3, .i32LeU] _ _ hStep1) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.ifElse .empty [.i32Const 0, .ret] []] _ _ (execGuardRetI32Zero dMod fuel false [] ls1 mem)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 3] _ _ (execLocalSet dMod fuel 3 (.i32 v) [] ls1 _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 4 [] _ mem hPLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 4)) [] _ _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5] _ _ (execLocalGet dMod fuel 5 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel (left + 1) 1 [] _ mem hLeftLt (Nat.le_add_left 1 left))) ?_; dsimp only
        rw [natAddSubCancelRight]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 5] _ _ (execLocalSet dMod fuel 5 (.i32 left) [] _ ls2 mem rfl)) ?_; dsimp only
        exact execBr dMod fuel 0 _
      have hBound' : p + 4 + 4 * left ≤ endPos := by
        rw [Nat.mul_succ, Nat.add_comm (4 * left) 4, ← Nat.add_assoc] at hBound; exact hBound
      have ih := execSkipTaintSetLoop mem endPos cnt hP hMax left fuel (p + 4) v v hBound' (readU32OracleLt mem p) (Nat.lt_trans (Nat.lt_succ_self left) hLeftLt) (Nat.le_of_succ_le_succ hFuel)
      cases hRec : skipTaintSetLoop (memByte mem) left v (p + 4) with
      | none =>
        rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
        refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
      | some q =>
        rw [hRec] at ih; have ⟨prev', cur', hIh⟩ := ih
        refine ⟨prev', cur', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private theorem fnSkipTaintSetBodyEq :
    fnSkipTaintSet.body =
      wGuardRange 0 1 ++
      (wCheckRem 0 1 4 ++
      ([.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
      (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32Const 2, .i32ShrU, .i32GtU] ++
      ([.localGet 2, .i32Eqz, .ifElse .empty (wRetSucc 0) []] ++
      ([.localGet 0, .i32Load 0, .localSet 3, .localGet 0, .i32Const 4, .i32Add, .localSet 0, .localGet 2, .i32Const 1, .i32Sub, .localSet 5] ++
      ([.block .empty [.loop .empty skipTaintSetLoopBody]] ++ wRetSucc 0)))))) := by
  rfl

private theorem execFnSkipTaintSetBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 1 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipTaintSet.locals.map wValDefault, mem := mem }
      fnSkipTaintSet.body =
      .ret { stack := [.i32 (optPosEncode (skipTaintSetOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipTaintSet.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipTaintSetBodyEq]
  unfold skipTaintSetOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    have hCk4 := execWCheckRem dMod fuel 0 1 4 pos endPos [] ls0 mem rfl rfl hPe hEndLt (natBltTrueIff.mp rfl)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false =>
      rw [h4] at hCk4; dsimp only [cond, optPosEncode] at hCk4 ⊢
      exact ⟨ls0, by rw [execSeq hG, execSeqRet hCk4]⟩
    | true =>
      rw [h4] at hCk4; dsimp only [cond] at hCk4 ⊢
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      let cnt := readU32Oracle (memByte mem) pos
      let ls1 : List WVal := [.i32 (pos + 4), .i32 endPos, .i32 cnt, .i32 0, .i32 0, .i32 0]
      have hRead : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          [.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] =
          .normal { stack := [], locals := ls1, mem := mem } := by
        have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))
        rw [Nat.add_zero] at hLoad
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 pos _ [] ls0 mem hPosLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 2] _ _ (execLocalSet dMod fuel 2 (.i32 cnt) [] ls0 _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pos 4 [] _ mem hPosLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
        exact execLocalSet dMod fuel 0 (.i32 (pos + 4)) [] _ ls1 mem rfl
      have hShrCond : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
          [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32Const 2, .i32ShrU, .i32GtU] =
          .normal { stack := [.i32 (cond (Nat.blt ((endPos - (pos + 4)) / 4) cnt) 1 0)], locals := ls1, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel endPos (pos + 4) _ ls1 mem hEndLt hP4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        have hSubLt := Nat.lt_of_le_of_lt (natSubLeLeft endPos (pos + 4)) hEndLt
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32ShrU] _ _ (execI32ShrU2 dMod fuel (endPos - (pos + 4)) _ ls1 mem hSubLt)) ?_; dsimp only
        exact execI32GtU dMod fuel cnt ((endPos - (pos + 4)) / 4) [] ls1 mem (readU32OracleLt mem pos) (Nat.lt_of_le_of_lt (natDivLeSelf _ 4 (Nat.zero_lt_succ 3)) hSubLt)
      cases hC : Nat.ble cnt ((endPos - (pos + 4)) / 4) with
      | false =>
        dsimp only [cond, optPosEncode]
        rw [natBltTrueIff.mpr (natBleFalseLt hC)] at hShrCond
        exact ⟨ls1, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls1 mem hShrCond)]⟩
      | true =>
        dsimp only [cond]
        rw [natBltFalseIff.mpr ((natBleTrueIff cnt _).mp hC)] at hShrCond
        have hShrOk := execWRetZeroIfFalse dMod fuel _ [] ls1 mem hShrCond
        have hMul : 4 * cnt ≤ endPos - (pos + 4) := mul4LeOfLeDiv4 ((natBleTrueIff cnt _).mp hC)
        cases hCnt : readU32Oracle (memByte mem) pos with
        | zero =>
          dsimp only [optPosEncode]
          have hP41Lt : pos + 4 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hP4 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          have hRet0 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
              [.localGet 2, .i32Eqz, .ifElse .empty (wRetSucc 0) []] =
              .ret { stack := [.i32 (pos + 4 + 1)], locals := ls1, mem := mem } := by
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ (show listGetOpt ls1 2 = some (.i32 0) by dsimp only [ls1, cnt]; rw [hCnt]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls1 mem u32ModPos)) ?_; dsimp only
            exact execIfElseEmptyRet dMod fuel true [] ls1 mem (wRetSucc 0) [] _ (execWRetSucc dMod fuel 0 (pos + 4) [] ls1 mem rfl hP41Lt)
          exact ⟨ls1, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq hShrOk, execSeqRet hRet0]⟩
        | succ k =>
          dsimp only [cnt] at hMul; rw [hCnt] at hMul
          have hEnd : pos + 4 + 4 * (k + 1) ≤ endPos := natAddLeOfSubLe hP4 hMul
          have hP8 : pos + 4 + 4 ≤ endPos :=
            Nat.le_trans (by rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, ← Nat.add_assoc]; exact Nat.le_add_right _ _) hEnd
          have hP8Lt := natLtU32OfLe32768 (Nat.le_trans hP8 hMax)
          have hCntLt : k + 1 < u32Mod := hCnt ▸ readU32OracleLt mem pos
          let v0 := readU32Oracle (memByte mem) (pos + 4)
          let ls2 : List WVal := [.i32 (pos + 4 + 4), .i32 endPos, .i32 (k + 1), .i32 v0, .i32 0, .i32 k]
          have hLoad0 := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hP4 hMax) (Nat.zero_le 32))
          rw [Nat.add_zero] at hLoad0
          have hNotZero : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
              [.localGet 2, .i32Eqz, .ifElse .empty (wRetSucc 0) []] =
              .normal { stack := [], locals := ls1, mem := mem } := by
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ (show listGetOpt ls1 2 = some (.i32 (k + 1)) by dsimp only [ls1, cnt]; rw [hCnt]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (k + 1) [] ls1 mem hCntLt)) ?_; dsimp only
            rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
            exact execIfElseEmptyNormal dMod fuel false [] ls1 mem _ _ _ (execInstrsNil dMod fuel _)
          have hSetup : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
              [.localGet 0, .i32Load 0, .localSet 3,
               .localGet 0, .i32Const 4, .i32Add, .localSet 0,
               .localGet 2, .i32Const 1, .i32Sub, .localSet 5] =
              .normal { stack := [], locals := ls2, mem := mem } := by
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 (pos + 4) _ [] ls1 mem hP4Lt (by rw [Nat.add_zero]; exact hLoad0))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 3] _ _ (execLocalSet dMod fuel 3 (.i32 v0) [] ls1 _ mem rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel (pos + 4) 4 [] _ mem hP4Lt (natBltTrueIff.mp rfl) hP8Lt)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (pos + 4 + 4)) [] _ _ mem rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ (show listGetOpt _ 2 = some (.i32 (k + 1)) by dsimp only [cnt]; rw [hCnt]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel (k + 1) 1 [] _ mem hCntLt (Nat.le_add_left 1 k))) ?_; dsimp only
            rw [natAddSubCancelRight]
            exact execLocalSet dMod fuel 5 (.i32 k) [] _ ls2 mem (show listSet _ 5 (.i32 k) = some ls2 by dsimp only [ls2, cnt]; rw [hCnt]; rfl)
          have hRest : pos + 4 + 4 + 4 * k ≤ endPos := by
            rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, ← Nat.add_assoc] at hEnd; exact hEnd
          have hKFuel : k + 1 ≤ fuel := by
            have hKLe : k ≤ endPos - pos := by
              have h1 : k ≤ 4 * (k + 1) :=
                Nat.le_trans (Nat.le_succ k)
                  (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (k + 1)).symm)
                    (Nat.mul_le_mul_right (k + 1) (natBleTrueIff 1 4 |>.mp rfl)))
              exact Nat.le_trans h1 (Nat.le_trans hMul (natSubLeSubLeft (Nat.le_add_right pos 4)))
            exact Nat.le_trans (Nat.add_le_add_right hKLe 1) hFuel
          have hLoop := execSkipTaintSetLoop mem endPos (k + 1) hP hMax k fuel (pos + 4 + 4) v0 0
            hRest (readU32OracleLt mem (pos + 4)) (Nat.lt_trans (Nat.lt_succ_self k) hCntLt) hKFuel
          cases hRes : skipTaintSetLoop (memByte mem) k (readU32Oracle (memByte mem) (pos + 4)) (pos + 4 + 4) with
          | none =>
            dsimp only [v0] at hLoop; rw [hRes] at hLoop; dsimp only [optPosEncode]; rw [hRes]
            have ⟨lsOut, hL⟩ := hLoop
            exact ⟨lsOut, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq hShrOk, execSeq hNotZero, execSeq hSetup, execSeqRet (execBlockRet dMod fuel _ _ _ hL)]⟩
          | some q =>
            dsimp only [v0] at hLoop; rw [hRes] at hLoop; dsimp only [optPosEncode]; rw [hRes]
            have ⟨prev', cur', hL⟩ := hLoop
            have hQEq := skipTaintSetLoopEq (memByte mem) k (readU32Oracle (memByte mem) (pos + 4)) (pos + 4 + 4) q hRes
            have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (hQEq ▸ hRest) hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
            refine ⟨[.i32 q, .i32 endPos, .i32 (k + 1), .i32 prev', .i32 cur', .i32 0], ?_⟩
            rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq hShrOk, execSeq hNotZero, execSeq hSetup, execSeq (execBlockBranch0 dMod fuel _ _ _ hL)]
            exact execWRetSucc dMod fuel 0 q [] [.i32 q, .i32 endPos, .i32 (k + 1), .i32 prev', .i32 cur', .i32 0] mem rfl hQ1Lt

private theorem execCallSkipTaintSet (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 2 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 1] =
      .normal { stack := .i32 (optPosEncode (skipTaintSetOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 1 fnSkipTaintSet f pos endPos _ rest locals mem rfl rfl
      (execFnSkipTaintSetBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

private theorem fnSkipTaintBodyEq :
    fnSkipTaint.body =
      wGuardRange 0 1 ++
      (wCheckRem 0 1 1 ++
      ((wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 4, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++
      ([.localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
      (wCallAdvance 1 0 1 3 ++ (wCallAdvance 1 0 1 3 ++ wRetSucc 0))))) := by
  rfl

private theorem execFnSkipTaintBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 2 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipTaint.locals.map wValDefault, mem := mem }
      fnSkipTaint.body =
      .ret { stack := [.i32 (optPosEncode (skipTaintOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipTaint.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipTaintBodyEq]
  unfold skipTaintOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    have hCk1 := execWCheckRem dMod fuel 0 1 1 pos endPos [] ls0 mem rfl rfl hPe hEndLt (natBltTrueIff.mp rfl)
    cases h1 : Nat.ble 1 (endPos - pos) with
    | false =>
      rw [h1] at hCk1; dsimp only [cond, optPosEncode] at hCk1 ⊢
      exact ⟨ls0, by rw [execSeq hG, execSeqRet hCk1]⟩
    | true =>
      rw [h1] at hCk1; dsimp only [cond] at hCk1 ⊢
      have hP1 : pos + 1 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 1 _).mp h1)
      have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hP1 hMax)
      let s := memByte mem pos
      let ls1 : List WVal := [.i32 pos, .i32 endPos, .i32 s, .i32 0]
      have hLoadS : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          (wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 4, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) =
          cond (Nat.ble 1 s && Nat.ble s 4)
            (.normal { stack := [], locals := ls1, mem := mem })
            (.ret { stack := [.i32 0], locals := ls1, mem := mem }) := by
        rw [execSeq (execWLoadByteOff dMod fuel 0 0 pos [] ls0 mem hP rfl hPosLt (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))), Nat.add_zero]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 2] _ _ (execLocalTee dMod fuel 2 (.i32 s) [] ls0 ls1 mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32LtU] _ _ (execI32LtU dMod fuel s 1 [] ls1 mem (memByteLtU32 mem pos) (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32GtU] _ _ (execI32GtU dMod fuel s 4 _ ls1 mem (memByteLtU32 mem pos) (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel (Nat.blt s 1) (Nat.blt 4 s) [] ls1 mem)) ?_; dsimp only
        rw [execGuardRetI32Zero dMod fuel (Nat.blt s 1 || Nat.blt 4 s) [] ls1 mem]
        cases hLo : Nat.ble 1 s with
        | false => rw [natBltTrueIff.mpr (natBleFalseLt hLo)]; rfl
        | true =>
          rw [natBltFalseIff.mpr ((natBleTrueIff 1 s).mp hLo)]
          cases hHi : Nat.ble s 4 with
          | false => rw [natBltTrueIff.mpr (natBleFalseLt hHi)]; rfl
          | true => rw [natBltFalseIff.mpr ((natBleTrueIff s 4).mp hHi)]; rfl
      cases hS : Nat.ble 1 s && Nat.ble s 4 with
      | false =>
        rw [hS] at hLoadS; dsimp only [cond, optPosEncode] at hLoadS ⊢
        exact ⟨ls1, by rw [execSeq hG, execSeq hCk1, execSeqRet hLoadS]⟩
      | true =>
        rw [hS] at hLoadS; dsimp only [cond] at hLoadS ⊢
        let ls2 : List WVal := [.i32 (pos + 1), .i32 endPos, .i32 s, .i32 0]
        have hInc : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
            [.localGet 0, .i32Const 1, .i32Add, .localSet 0] =
            .normal { stack := [], locals := ls2, mem := mem } := by
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pos 1 [] ls1 mem hPosLt (natBltTrueIff.mp rfl) hP1Lt)) ?_; dsimp only
          exact execLocalSet dMod fuel 0 (.i32 (pos + 1)) [] ls1 ls2 mem rfl
        cases fuel with
        | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
        | succ f =>
          have hC1Fuel : endPos - (pos + 1) + 2 ≤ f + 1 := Nat.le_trans (Nat.add_le_add_right (natSubLeSubLeft (Nat.le_succ pos)) 2) hFuel
          have hCall1 := execCallSkipTaintSet mem (f + 1) (pos + 1) endPos [] ls2 hP hP1Lt hEndLt hC1Fuel
          cases hO1 : skipTaintSetOracle (memByte mem) (pos + 1) endPos with
          | none =>
            rw [hO1] at hCall1; dsimp only [optPosEncode]
            let ls3 : List WVal := [.i32 (pos + 1), .i32 endPos, .i32 s, .i32 0]
            have hAdv1 := execWCallAdvance dMod f 1 0 1 3 (pos + 1) endPos [] ls2 ls3 ls3 mem none rfl rfl hCall1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            exact ⟨ls3, by rw [execSeq hG, execSeq hCk1, execSeq hLoadS, execSeq hInc, execSeqRet hAdv1]⟩
          | some p1 =>
            rw [hO1] at hCall1; dsimp only
            have ⟨hLo1, hHi1⟩ := skipTaintSetOracleProgress hO1
            have hP11Lt : p1 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi1 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
            have hP1'Lt := natLtU32OfLe32768 (Nat.le_trans hHi1 hMax)
            let ls3T : List WVal := [.i32 (pos + 1), .i32 endPos, .i32 s, .i32 (p1 + 1)]
            let ls3 : List WVal := [.i32 p1, .i32 endPos, .i32 s, .i32 (p1 + 1)]
            have hAdv1 := execWCallAdvance dMod f 1 0 1 3 (pos + 1) endPos [] ls2 ls3T ls3 mem (some p1) rfl rfl hCall1 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP11Lt)
            have hC2Fuel : endPos - p1 + 2 ≤ f + 1 := Nat.le_trans (Nat.add_le_add_right (natSubLeSubLeft (Nat.le_trans (Nat.le_add_right pos 5) hLo1)) 2) hFuel
            have hCall2 := execCallSkipTaintSet mem (f + 1) p1 endPos [] ls3 hP hP1'Lt hEndLt hC2Fuel
            cases hO2 : skipTaintSetOracle (memByte mem) p1 endPos with
            | none =>
              rw [hO2] at hCall2; dsimp only [optPosEncode]
              let ls4 : List WVal := [.i32 p1, .i32 endPos, .i32 s, .i32 0]
              have hAdv2 := execWCallAdvance dMod f 1 0 1 3 p1 endPos [] ls3 ls4 ls4 mem none rfl rfl hCall2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
              exact ⟨ls4, by rw [execSeq hG, execSeq hCk1, execSeq hLoadS, execSeq hInc, execSeq hAdv1, execSeqRet hAdv2]⟩
            | some p2 =>
              rw [hO2] at hCall2; dsimp only [optPosEncode]
              have ⟨_, hHi2⟩ := skipTaintSetOracleProgress hO2
              have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi2 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
              let ls4T : List WVal := [.i32 p1, .i32 endPos, .i32 s, .i32 (p2 + 1)]
              let ls4 : List WVal := [.i32 p2, .i32 endPos, .i32 s, .i32 (p2 + 1)]
              have hAdv2 := execWCallAdvance dMod f 1 0 1 3 p1 endPos [] ls3 ls4T ls4 mem (some p2) rfl rfl hCall2 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
              refine ⟨ls4, ?_⟩
              rw [execSeq hG, execSeq hCk1, execSeq hLoadS, execSeq hInc, execSeq hAdv1, execSeq hAdv2]
              exact execWRetSucc dMod (f + 1) 0 p2 [] ls4 mem rfl hP21Lt

private theorem execCallSkipTaint (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 3 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 2] =
      .normal { stack := .i32 (optPosEncode (skipTaintOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 2 fnSkipTaint f pos endPos _ rest locals mem rfl rfl
      (execFnSkipTaintBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

/-! ### 7.3 `fn 3` (`fnSkipLevel`) & `fn 4` (`fnSkipConstraints`) Operational Refinement -/

private def skipLevelLoopBody : List WInstr :=
  [.localGet 2, .i32Eqz, .brIf 1] ++
  wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
  wLoadByteOff 0 0 ++ [.localSet 3,
   .localGet 0, .i32Const 1, .i32Add, .localSet 0,
   .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
   .localGet 3, .i32Eqz,
   .ifElse .empty []
     [.localGet 3, .i32Const 1, .i32Eq,
      .ifElse .empty
        [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
        [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
         .ifElse .empty
           [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
           [.localGet 3, .i32Const 4, .i32Eq,
            .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]] ++
  wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
  [.br 0]

private theorem execSkipLevelLoop (mem : WMem) (endPos : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel p pending tag : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 1 ≤ fuel → pending ≤ maxDcertBytes →
      match skipLevelLoop (memByte mem) endPos rem p pending with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pending, .i32 tag], mem := mem }
          [.loop .empty skipLevelLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tag', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pending, .i32 tag], mem := mem }
          [.loop .empty skipLevelLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 0, .i32 tag'], mem := mem }
  | _, 0, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, p, 0, tag, _, _, _, _ => by
    cases rem <;> (
      unfold skipLevelLoop
      refine ⟨tag, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 0, .i32 tag]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 2, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipLevelLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, p, pending + 1, tag, hLe, hRem, _, hPendMax => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipLevelLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 (pending + 1), .i32 tag]
    have hPLt := natLtU32OfLe32768 hMax
    have hPendLt := natLtU32OfLe32768 hPendMax
    refine ⟨ls, ?_⟩
    rw [execLoopUnroll]
    unfold skipLevelLoopBody
    have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU]) =
        .ret { stack := [.i32 0], locals := ls, mem := mem } := by
      refine Eq.trans (execSeq (st' := { stack := [], locals := ls, mem := mem }) ?_) ?_
      · refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (pending + 1) [] ls mem hPendLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod fuel 1 false [] ls mem
      have hGe := execGeRetZero dMod fuel 0 1 p p [] ls mem rfl rfl hPLt hPLt
      rw [natBltFalseIff.mpr (Nat.le_refl p)] at hGe; exact hGe
    rw [execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ hRet)))]
  | rem + 1, fuel + 1, p, pending + 1, tag, hLe, hRem, hFuel, hPendMax => by
    unfold skipLevelLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 (pending + 1), .i32 tag]
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hELt := natLtU32OfLe32768 hMax
    have hPendLt := natLtU32OfLe32768 hPendMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 2, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (pending + 1) [] ls mem hPendLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hGe := execGeRetZero dMod fuel 0 1 p endPos [] ls mem rfl rfl hPLt hELt
    cases hLtB : Nat.blt p endPos with
    | false =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      refine ⟨ls, ?_⟩
      rw [execLoopUnroll]; unfold skipLevelLoopBody
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU]) =
          .ret { stack := [.i32 0], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2, .i32Eqz, .brIf 1] _ _ hNotDone) ?_; dsimp only
        exact hGe
      rw [execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ hRet)))]
    | true =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      have hP1 : p + 1 ≤ endPos := hLt
      have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hP1 hMax)
      have hFuel' : rem + 1 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      have hRem1 : endPos - (p + 1) ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hRem)
      let t := memByte mem p
      let ls1 : List WVal := [.i32 (p + 1), .i32 endPos, .i32 pending, .i32 t]
      have hStepHead : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
           wLoadByteOff 0 0 ++ [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]) =
          .normal { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2, .i32Eqz, .brIf 1] _ _ hNotDone) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ (wRetZeroIf [.localGet 0, .localGet 1, .i32GeU]) _ _ hGe) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ (wLoadByteOff 0 0) _ _ (execWLoadByteOff dMod fuel 0 0 p [] ls mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (Nat.zero_le 32)))) ?_; dsimp only
        rw [Nat.add_zero]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 3] _ _ (execLocalSet dMod fuel 3 (.i32 t) [] ls _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 1 [] _ mem hPLt (natBltTrueIff.mp rfl) hP1Lt)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 1)) [] _ _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel (pending + 1) 1 [] _ mem hPendLt (Nat.le_add_left 1 pending))) ?_; dsimp only
        rw [natAddSubCancelRight]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 2] _ _ (execLocalSet dMod fuel 2 (.i32 pending) [] _ ls1 mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
        exact execI32Eqz dMod fuel t [] ls1 mem (memByteLtU32 mem p)
      -- Helper to finish the post-dispatch guard + branch 0 + IH
      have hFinish : ∀ (pNext pendNext : Nat), pNext ≤ endPos → endPos - pNext ≤ rem → pendNext < u32Mod →
          execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
            (([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
              wLoadByteOff 0 0 ++ [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
               .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]) ++
             [.ifElse .empty []
                [.localGet 3, .i32Const 1, .i32Eq,
                 .ifElse .empty [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
                   [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
                    .ifElse .empty [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                      [.localGet 3, .i32Const 4, .i32Eq,
                       .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]]) =
            .normal { stack := [], locals := [.i32 pNext, .i32 endPos, .i32 pendNext, .i32 t], mem := mem } →
          match cond (Nat.ble pendNext (endPos - pNext)) (skipLevelLoop (memByte mem) endPos rem pNext pendNext) none with
          | none => ∃ lsOut, execInstrs dMod (fuel + 1) { stack := [], locals := ls, mem := mem } [.loop .empty skipLevelLoopBody] =
              .ret { stack := [.i32 0], locals := lsOut, mem := mem }
          | some q => ∃ tag', execInstrs dMod (fuel + 1) { stack := [], locals := ls, mem := mem } [.loop .empty skipLevelLoopBody] =
              .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 0, .i32 tag'], mem := mem } := by
        intro pNext pendNext hPnLe hPnRem hPnLt hDisp
        let lsN : List WVal := [.i32 pNext, .i32 endPos, .i32 pendNext, .i32 t]
        have hGt := execGtSubRetZero dMod fuel 2 1 0 pendNext pNext endPos [] lsN mem rfl rfl rfl hPnLt hPnLe hELt
        cases hB : Nat.ble pendNext (endPos - pNext) with
        | false =>
          rw [hB] at hGt; dsimp only [cond] at hGt ⊢
          refine ⟨lsN, ?_⟩
          rw [execLoopUnroll]
          have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelLoopBody =
              .ret { stack := [.i32 0], locals := lsN, mem := mem } := by
            change execInstrs dMod fuel _ ((_ ++ wRetZeroIf _) ++ [.br 0]) = _
            refine execInstrsAppendRet dMod fuel _ [.br 0] _ _ ?_
            refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hDisp) ?_; dsimp only
            exact hGt
          rw [hRet]
        | true =>
          rw [hB] at hGt; dsimp only [cond] at hGt ⊢
          have hPendNextMax : pendNext ≤ maxDcertBytes := Nat.le_trans ((natBleTrueIff pendNext _).mp hB) (Nat.le_trans (natSubLeLeft endPos pNext) hMax)
          have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelLoopBody =
              .branch 0 { stack := [], locals := lsN, mem := mem } := by
            have hEqB : skipLevelLoopBody =
                (([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
                  wLoadByteOff 0 0 ++ [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
                   .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]) ++
                 [.ifElse .empty []
                    [.localGet 3, .i32Const 1, .i32Eq,
                     .ifElse .empty [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
                       [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
                        .ifElse .empty [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                          [.localGet 3, .i32Const 4, .i32Eq,
                           .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]]) ++
                (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++ [.br 0]) := by
              rfl
            rw [hEqB, execSeq hDisp, execSeq hGt]
            exact execBr dMod fuel 0 _
          have ih := execSkipLevelLoop mem endPos hP hMax rem fuel pNext pendNext t hPnLe hPnRem hFuel' hPendNextMax
          cases hRec : skipLevelLoop (memByte mem) endPos rem pNext pendNext with
          | none =>
            rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
            refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
          | some q =>
            rw [hRec] at ih; have ⟨tag', hIh⟩ := ih
            refine ⟨tag', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
      have hPend2Lt : pending + 2 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right hPendMax 1) (natBleTrueIff 32769 65536 |>.mp rfl))
      have hPend0Lt : pending < u32Mod := Nat.lt_trans (Nat.lt_succ_self pending) hPendLt
      cases hT : memByte mem p with
      | zero =>
        apply hFinish (p + 1) pending hP1 hRem1 hPend0Lt
        refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStepHead) ?_; dsimp only
        dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
        exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ (show execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } [] = .normal { stack := [], locals := [.i32 (p + 1), .i32 endPos, .i32 pending, .i32 0], mem := mem } by dsimp only [ls1, t]; rw [hT]; exact execInstrsNil dMod fuel _)
      | succ t1 => cases t1 with
        | zero =>
          apply hFinish (p + 1) (pending + 1) hP1 hRem1 hPendLt
          refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStepHead) ?_; dsimp only
          dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
          apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (show listGetOpt ls1 3 = some (.i32 1) by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 1 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
          apply execIfElseEmptyNormal dMod fuel true [] ls1 mem
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pending 1 [] ls1 mem hPend0Lt (natBltTrueIff.mp rfl) hPendLt)) ?_; dsimp only
          exact execLocalSet dMod fuel 2 (.i32 (pending + 1)) [] ls1 _ mem (by dsimp only [ls1, t]; rw [hT]; rfl)
        | succ t2 => cases t2 with
          | zero =>
            apply hFinish (p + 1) (pending + 2) hP1 hRem1 hPend2Lt
            refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStepHead) ?_; dsimp only
            dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
            apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
            apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 3 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel true false [] ls1 mem)) ?_; dsimp only
            apply execIfElseEmptyNormal dMod fuel true [] ls1 mem
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pending 2 [] ls1 mem hPend0Lt (natBltTrueIff.mp rfl) hPend2Lt)) ?_; dsimp only
            exact execLocalSet dMod fuel 2 (.i32 (pending + 2)) [] ls1 _ mem (by dsimp only [ls1, t]; rw [hT]; rfl)
          | succ t3 => cases t3 with
            | zero =>
              apply hFinish (p + 1) (pending + 2) hP1 hRem1 hPend2Lt
              refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStepHead) ?_; dsimp only
              dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
              apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
              refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
              apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
              refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 3 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false true [] ls1 mem)) ?_; dsimp only
              apply execIfElseEmptyNormal dMod fuel true [] ls1 mem
              refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pending 2 [] ls1 mem hPend0Lt (natBltTrueIff.mp rfl) hPend2Lt)) ?_; dsimp only
              exact execLocalSet dMod fuel 2 (.i32 (pending + 2)) [] ls1 _ mem (by dsimp only [ls1, t]; rw [hT]; rfl)
            | succ t4 => cases t4 with
              | zero =>
                have hU32 := execWSkipU32 dMod fuel 0 1 (p + 1) endPos [] ls1 [.i32 (p + 1 + 4), .i32 endPos, .i32 pending, .i32 4] mem rfl rfl (by dsimp only [ls1, t]; rw [hT]; rfl) hP1 hMax
                cases hR4 : Nat.ble 4 (endPos - (p + 1)) with
                | false =>
                  rw [hR4] at hU32; dsimp only [cond] at hU32 ⊢
                  refine ⟨ls1, ?_⟩
                  rw [execLoopUnroll]
                  have hEqB : skipLevelLoopBody =
                      (([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
                        wLoadByteOff 0 0 ++ [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
                         .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]) ++
                       [.ifElse .empty []
                          [.localGet 3, .i32Const 1, .i32Eq,
                           .ifElse .empty [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
                             [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
                              .ifElse .empty [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                                [.localGet 3, .i32Const 4, .i32Eq,
                                 .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]]) ++
                      (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++ [.br 0]) := by
                    rfl
                  have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelLoopBody =
                      .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
                    rw [hEqB]
                    refine execSeqRet ?_
                    rw [execSeq hStepHead]
                    dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 3 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 4 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ hU32
                  rw [hRet]
                | true =>
                  rw [hR4] at hU32; dsimp only [cond] at hU32 ⊢
                  have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hP1 ((natBleTrueIff 4 _).mp hR4)
                  have hRem5 : endPos - (p + 1 + 4) ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right (p + 1) 4)) hRem1
                  apply hFinish (p + 1 + 4) pending hP5 hRem5 hPend0Lt
                  refine Eq.trans (execInstrSeq dMod fuel _ _ _ _ hStepHead) ?_; dsimp only
                  dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 3 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 4 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ hU32
              | succ t5 =>
                refine ⟨ls1, ?_⟩
                rw [execLoopUnroll]
                have hTLt : t5 + 5 < u32Mod := hT ▸ memByteLtU32 mem p
                have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelLoopBody =
                    .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
                  have hEqB : skipLevelLoopBody =
                      (([.localGet 2, .i32Eqz, .brIf 1] ++ wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
                        wLoadByteOff 0 0 ++ [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
                         .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]) ++
                       [.ifElse .empty []
                          [.localGet 3, .i32Const 1, .i32Eq,
                           .ifElse .empty [.localGet 2, .i32Const 1, .i32Add, .localSet 2]
                             [.localGet 3, .i32Const 2, .i32Eq, .localGet 3, .i32Const 3, .i32Eq, .i32Or,
                              .ifElse .empty [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                                [.localGet 3, .i32Const 4, .i32Eq,
                                 .ifElse .empty (wSkipU32 0 1) [.i32Const 0, .ret]]]]]) ++
                      (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++ [.br 0]) := by
                    rfl
                  rw [hEqB]
                  refine execSeqRet ?_
                  rw [execSeq hStepHead]
                  dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t5 + 5) 1 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                  rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t5 + 5) 2 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                  rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t5 + 5) 3 _ ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                  rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t5 + 5) 4 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                  rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 0] [.ret] _ (execI32Const dMod fuel 0 _ u32ModPos)) ?_; dsimp only
                  exact execRet dMod fuel _
                rw [hRet]

private theorem fnSkipLevelBodyEq :
    fnSkipLevel.body =
      wGuardRange 0 1 ++
      ([.i32Const 1, .localSet 2] ++
      ([.block .empty [.loop .empty skipLevelLoopBody]] ++ wRetSucc 0)) := by
  rfl

private theorem execFnSkipLevelBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 1 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipLevel.locals.map wValDefault, mem := mem }
      fnSkipLevel.body =
      .ret { stack := [.i32 (optPosEncode (skipLevelOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipLevel.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipLevelBodyEq]
  unfold skipLevelOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    let ls1 : List WVal := [.i32 pos, .i32 endPos, .i32 1, .i32 0]
    have hSet1 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } [.i32Const 1, .localSet 2] =
        .normal { stack := [], locals := ls1, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execLocalSet dMod fuel 2 (.i32 1) [] ls0 ls1 mem rfl
    have hLoop := execSkipLevelLoop mem endPos hP hMax (endPos - pos) fuel pos 1 0 hPe (Nat.le_refl _) hFuel (natBleTrueIff 1 maxDcertBytes |>.mp rfl)
    cases hRes : skipLevelLoop (memByte mem) endPos (endPos - pos) pos 1 with
    | none =>
      rw [hRes] at hLoop; dsimp only [optPosEncode]
      have ⟨lsOut, hL⟩ := hLoop
      exact ⟨lsOut, by rw [execSeq hG, execSeq hSet1, execSeqRet (execBlockRet dMod fuel _ _ _ hL)]⟩
    | some q =>
      rw [hRes] at hLoop; dsimp only [optPosEncode]
      have ⟨tag', hL⟩ := hLoop
      have ⟨_, hHi⟩ := skipLevelLoopProgress (memByte mem) endPos (endPos - pos) pos 1 q hPe hRes
      have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
      refine ⟨[.i32 q, .i32 endPos, .i32 0, .i32 tag'], ?_⟩
      rw [execSeq hG, execSeq hSet1, execSeq (execBlockBranch0 dMod fuel _ _ _ hL)]
      exact execWRetSucc dMod fuel 0 q [] _ mem rfl hQ1Lt

private theorem execCallSkipLevel (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 2 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 3] =
      .normal { stack := .i32 (optPosEncode (skipLevelOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 3 fnSkipLevel f pos endPos _ rest locals mem rfl rfl
      (execFnSkipLevelBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

private def skipConstraintsLoopBody : List WInstr :=
  [.localGet 2, .i32Eqz, .brIf 1] ++
  wSkipU32 0 1 ++
  wCallAdvance 3 0 1 3 ++
  [.localGet 2, .i32Const 1, .i32Sub, .localSet 2, .br 0]

private theorem execSkipConstraintsLoop (mem : WMem) (endPos : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel left p tmp : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 2 ≤ fuel → left < u32Mod →
      match skipConstraintsLoop (memByte mem) endPos rem left p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 left, .i32 tmp], mem := mem }
          [.loop .empty skipConstraintsLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tmp', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 left, .i32 tmp], mem := mem }
          [.loop .empty skipConstraintsLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 0, .i32 tmp'], mem := mem }
  | _, 0, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, 0, p, tmp, _, _, _, _ => by
    cases rem <;> (
      unfold skipConstraintsLoop
      refine ⟨tmp, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 0, .i32 tmp]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 2, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipConstraintsLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipConstraintsLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, left + 1, p, tmp, hLe, hRem, _, hLeftLt => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipConstraintsLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 (left + 1), .i32 tmp]
    refine ⟨ls, ?_⟩
    rw [execLoopUnroll]; unfold skipConstraintsLoopBody
    have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        ([.localGet 2, .i32Eqz, .brIf 1] ++ wSkipU32 0 1) =
        .ret { stack := [.i32 0], locals := ls, mem := mem } := by
      refine Eq.trans (execSeq (st' := { stack := [], locals := ls, mem := mem }) ?_) ?_
      · refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (left + 1) [] ls mem hLeftLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod fuel 1 false [] ls mem
      have hU32 := execWSkipU32 dMod fuel 0 1 p p [] ls [.i32 (p + 4), .i32 p, .i32 (left + 1), .i32 tmp] mem rfl rfl rfl (Nat.le_refl p) hMax
      rw [Nat.sub_self] at hU32; exact hU32
    rw [execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ hRet)]
  | rem + 1, fuel + 1, left + 1, p, tmp, hLe, hRem, hFuel, hLeftLt => by
    unfold skipConstraintsLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 (left + 1), .i32 tmp]
    have hELt := natLtU32OfLe32768 hMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 2, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (left + 1) [] ls mem hLeftLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    let ls1 : List WVal := [.i32 (p + 4), .i32 endPos, .i32 (left + 1), .i32 tmp]
    have hU32 := execWSkipU32 dMod fuel 0 1 p endPos [] ls ls1 mem rfl rfl rfl hLe hMax
    cases h4 : Nat.ble 4 (endPos - p) with
    | false =>
      rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
      refine ⟨ls, ?_⟩
      rw [execLoopUnroll]; unfold skipConstraintsLoopBody
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 2, .i32Eqz, .brIf 1] ++ wSkipU32 0 1) = .ret { stack := [.i32 0], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2, .i32Eqz, .brIf 1] _ _ hNotDone) ?_; dsimp only
        exact hU32
      rw [execInstrsAppendRet dMod fuel _ _ _ _ (execInstrsAppendRet dMod fuel _ _ _ _ hRet)]
    | true =>
      rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
      have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((natBleTrueIff 4 _).mp h4)
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      have hFuel' : rem + 2 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      have hSub4 : endPos - (p + 4) ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) hP4) hRem)
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
      | succ f =>
        have hCall := execCallSkipLevel mem (f + 1) (p + 4) endPos [] ls1 hP hP4Lt hELt (Nat.le_trans (Nat.add_le_add_right hSub4 2) hFuel')
        cases hL : skipLevelOracle (memByte mem) (p + 4) endPos with
        | none =>
          rw [hL] at hCall; dsimp only
          let ls2 : List WVal := [.i32 (p + 4), .i32 endPos, .i32 (left + 1), .i32 0]
          have hAdv := execWCallAdvance dMod f 3 0 1 3 (p + 4) endPos [] ls1 ls2 ls2 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          refine ⟨ls2, ?_⟩
          rw [execLoopUnroll]
          have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipConstraintsLoopBody =
              .ret { stack := [.i32 0], locals := ls2, mem := mem } := by
            unfold skipConstraintsLoopBody; (repeat rw [listAppendAssoc])
            rw [execSeq hNotDone, execSeq hU32, execSeqRet hAdv]
          rw [hRet]
        | some p' =>
          rw [hL] at hCall; dsimp only
          have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
          have hP'1Lt : p' + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          let ls2T : List WVal := [.i32 (p + 4), .i32 endPos, .i32 (left + 1), .i32 (p' + 1)]
          let ls2 : List WVal := [.i32 p', .i32 endPos, .i32 (left + 1), .i32 (p' + 1)]
          let ls3 : List WVal := [.i32 p', .i32 endPos, .i32 left, .i32 (p' + 1)]
          have hAdv := execWCallAdvance dMod f 3 0 1 3 (p + 4) endPos [] ls1 ls2T ls2 mem (some p') rfl rfl hCall rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP'1Lt)
          have hBodyBr : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipConstraintsLoopBody =
              .branch 0 { stack := [], locals := ls3, mem := mem } := by
            unfold skipConstraintsLoopBody
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 2, .i32Eqz, .brIf 1] _ _ hNotDone) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ (wSkipU32 0 1) _ _ hU32) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ (wCallAdvance 3 0 1 3) _ _ hAdv) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 2] _ _ (execLocalGet dMod (f + 1) 2 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 1] _ _ (execI32Const dMod (f + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Sub] _ _ (execI32Sub dMod (f + 1) (left + 1) 1 [] ls2 mem hLeftLt (Nat.le_add_left 1 left))) ?_; dsimp only
            rw [natAddSubCancelRight]
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localSet 2] _ _ (execLocalSet dMod (f + 1) 2 (.i32 left) [] ls2 ls3 mem rfl)) ?_; dsimp only
            exact execBr dMod (f + 1) 0 _
          have hSubP' : endPos - p' ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_succ (p + 4)) hLo)) hSub4
          have ih := execSkipConstraintsLoop mem endPos hP hMax rem (f + 1) left p' (p' + 1) hHi hSubP' hFuel' (Nat.lt_trans (Nat.lt_succ_self left) hLeftLt)
          cases hRec : skipConstraintsLoop (memByte mem) endPos rem left p' with
          | none =>
            rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
            refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
          | some q =>
            rw [hRec] at ih; have ⟨tmp', hIh⟩ := ih
            refine ⟨tmp', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private theorem fnSkipConstraintsBodyEq :
    fnSkipConstraints.body =
      wGuardRange 0 1 ++
      (wCheckRem 0 1 4 ++
      ([.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
      ([.block .empty [.loop .empty skipConstraintsLoopBody]] ++ wRetSucc 0))) := by
  rfl

private theorem execFnSkipConstraintsBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 2 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipConstraints.locals.map wValDefault, mem := mem }
      fnSkipConstraints.body =
      .ret { stack := [.i32 (optPosEncode (skipConstraintsOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipConstraints.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipConstraintsBodyEq]
  unfold skipConstraintsOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    have hCk4 := execWCheckRem dMod fuel 0 1 4 pos endPos [] ls0 mem rfl rfl hPe hEndLt (natBltTrueIff.mp rfl)
    cases h4 : Nat.ble 4 (endPos - pos) with
    | false =>
      rw [h4] at hCk4; dsimp only [cond, optPosEncode] at hCk4 ⊢
      exact ⟨ls0, by rw [execSeq hG, execSeqRet hCk4]⟩
    | true =>
      rw [h4] at hCk4; dsimp only [cond] at hCk4 ⊢
      have hP4 : pos + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      let n := readU32Oracle (memByte mem) pos
      let ls1 : List WVal := [.i32 (pos + 4), .i32 endPos, .i32 n, .i32 0]
      have hRead : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          [.localGet 0, .i32Load 0, .localSet 2, .localGet 0, .i32Const 4, .i32Add, .localSet 0] =
          .normal { stack := [], locals := ls1, mem := mem } := by
        have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))
        rw [Nat.add_zero] at hLoad
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 pos _ [] ls0 mem hPosLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 2] _ _ (execLocalSet dMod fuel 2 (.i32 n) [] ls0 _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pos 4 [] _ mem hPosLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
        exact execLocalSet dMod fuel 0 (.i32 (pos + 4)) [] _ ls1 mem rfl
      have hLoopFuel : endPos - (pos + 4) + 2 ≤ fuel := Nat.le_trans (Nat.add_le_add_right (natSubLeSubLeft (Nat.le_add_right pos 4)) 2) hFuel
      have hLoop := execSkipConstraintsLoop mem endPos hP hMax (endPos - (pos + 4)) fuel n (pos + 4) 0 hP4 (Nat.le_refl _) hLoopFuel (readU32OracleLt mem pos)
      cases hRes : skipConstraintsLoop (memByte mem) endPos (endPos - (pos + 4)) n (pos + 4) with
      | none =>
        rw [hRes] at hLoop; dsimp only [optPosEncode]
        have ⟨lsOut, hL⟩ := hLoop
        exact ⟨lsOut, by rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeqRet (execBlockRet dMod fuel _ _ _ hL)]⟩
      | some q =>
        rw [hRes] at hLoop; dsimp only [optPosEncode]
        have ⟨tmp', hL⟩ := hLoop
        have ⟨_, hHi⟩ := skipConstraintsLoopProgress (memByte mem) endPos (endPos - (pos + 4)) n (pos + 4) q hP4 hRes
        have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
        refine ⟨[.i32 q, .i32 endPos, .i32 0, .i32 tmp'], ?_⟩
        rw [execSeq hG, execSeq hCk4, execSeq hRead, execSeq (execBlockBranch0 dMod fuel _ _ _ hL)]
        exact execWRetSucc dMod fuel 0 q [] _ mem rfl hQ1Lt

private theorem execCallSkipConstraints (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 3 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 4] =
      .normal { stack := .i32 (optPosEncode (skipConstraintsOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 4 fnSkipConstraints f pos endPos _ rest locals mem rfl rfl
      (execFnSkipConstraintsBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

/-! ### 7.4 `fn 5` (`fnSkipTerm`) Operational Refinement -/

private def skipLevelListLoopBody : List WInstr :=
  [.localGet 4, .i32Eqz, .brIf 1] ++
  wCallAdvance 3 0 1 5 ++
  [.localGet 4, .i32Const 1, .i32Sub, .localSet 4, .br 0]

private theorem execSkipLevelListLoop (mem : WMem) (endPos pend tag : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel cnt p tmp : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 3 ≤ fuel → cnt < u32Mod →
      match skipLevelListLoop (memByte mem) endPos rem cnt p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipLevelListLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tmp', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipLevelListLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 pend, .i32 tag, .i32 0, .i32 tmp'], mem := mem }
  | _, 0, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, 0, p, tmp, _, _, _, _ => by
    cases rem <;> (
      unfold skipLevelListLoop
      refine ⟨tmp, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 0, .i32 tmp]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipLevelListLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipLevelListLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, cnt + 1, p, tmp, hLe, hRem, hFuel, hCntLt => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipLevelListLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hPLt := natLtU32OfLe32768 hMax
    have hFuel' : 2 ≤ fuel := Nat.le_of_succ_le_succ hFuel
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
    | succ f =>
      have hLNone : skipLevelOracle (memByte mem) p p = none := by
        cases hL : skipLevelOracle (memByte mem) p p with
        | none => rfl
        | some q => have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL; exact False.elim (Nat.not_lt.mpr hHi hLo)
      have hCall := execCallSkipLevel mem (f + 1) p p [] ls hP hPLt hPLt (by rw [Nat.sub_self]; exact hFuel')
      rw [hLNone] at hCall
      let ls1 : List WVal := [.i32 p, .i32 p, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 0]
      have hAdv := execWCallAdvance dMod f 3 0 1 5 p p [] ls ls1 ls1 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
      have hNotDone : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Eqz] _ _ (execI32Eqz dMod (f + 1) (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod (f + 1) 1 false [] ls mem
      refine ⟨ls1, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipLevelListLoopBody =
          .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
        unfold skipLevelListLoopBody; (repeat rw [listAppendAssoc])
        rw [execSeq hNotDone, execSeqRet hAdv]
      rw [hRet]
  | rem + 1, fuel + 1, cnt + 1, p, tmp, hLe, hRem, hFuel, hCntLt => by
    unfold skipLevelListLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hELt := natLtU32OfLe32768 hMax
    have hFuel' : rem + 3 ≤ fuel := Nat.le_of_succ_le_succ hFuel
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
    | succ f =>
      have hNotDone : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Eqz] _ _ (execI32Eqz dMod (f + 1) (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod (f + 1) 1 false [] ls mem
      have hCall := execCallSkipLevel mem (f + 1) p endPos [] ls hP hPLt hELt (Nat.le_trans (Nat.add_le_add_right hRem 2) hFuel')
      cases hL : skipLevelOracle (memByte mem) p endPos with
      | none =>
        rw [hL] at hCall; dsimp only
        let ls1 : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 0]
        have hAdv := execWCallAdvance dMod f 3 0 1 5 p endPos [] ls ls1 ls1 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        refine ⟨ls1, ?_⟩
        rw [execLoopUnroll]
        have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipLevelListLoopBody =
            .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
          unfold skipLevelListLoopBody; (repeat rw [listAppendAssoc])
          rw [execSeq hNotDone, execSeqRet hAdv]
        rw [hRet]
      | some p' =>
        rw [hL] at hCall; dsimp only
        have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
        have hP'1Lt : p' + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
        let ls1T : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 (p' + 1)]
        let ls1 : List WVal := [.i32 p', .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 (p' + 1)]
        let ls2 : List WVal := [.i32 p', .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p' + 1)]
        have hAdv := execWCallAdvance dMod f 3 0 1 5 p endPos [] ls ls1T ls1 mem (some p') rfl rfl hCall rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP'1Lt)
        have hBodyBr : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipLevelListLoopBody =
            .branch 0 { stack := [], locals := ls2, mem := mem } := by
          unfold skipLevelListLoopBody; (repeat rw [listAppendAssoc])
          rw [execSeq hNotDone, execSeq hAdv]
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 1] _ _ (execI32Const dMod (f + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Sub] _ _ (execI32Sub dMod (f + 1) (cnt + 1) 1 [] ls1 mem hCntLt (Nat.le_add_left 1 cnt))) ?_; dsimp only
          rw [natAddSubCancelRight]
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localSet 4] _ _ (execLocalSet dMod (f + 1) 4 (.i32 cnt) [] ls1 ls2 mem rfl)) ?_; dsimp only
          exact execBr dMod (f + 1) 0 _
        have hRem' : endPos - p' ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLo hHi) hRem)
        have ih := execSkipLevelListLoop mem endPos pend tag hP hMax rem (f + 1) cnt p' (p' + 1) hHi hRem' hFuel' (Nat.lt_trans (Nat.lt_succ_self cnt) hCntLt)
        cases hRec : skipLevelListLoop (memByte mem) endPos rem cnt p' with
        | none =>
          rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
          refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
        | some q =>
          rw [hRec] at ih; have ⟨tmp', hIh⟩ := ih
          refine ⟨tmp', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private def skipTaintListLoopBody : List WInstr :=
  [.localGet 4, .i32Eqz, .brIf 1] ++
  wCallAdvance 2 0 1 5 ++
  [.localGet 4, .i32Const 1, .i32Sub, .localSet 4, .br 0]

private theorem execSkipTaintListLoop (mem : WMem) (endPos pend tag : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel cnt p tmp : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 4 ≤ fuel → cnt < u32Mod →
      match skipTaintListLoop (memByte mem) endPos rem cnt p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipTaintListLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tmp', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipTaintListLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 pend, .i32 tag, .i32 0, .i32 tmp'], mem := mem }
  | _, 0, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, 0, p, tmp, _, _, _, _ => by
    cases rem <;> (
      unfold skipTaintListLoop
      refine ⟨tmp, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 0, .i32 tmp]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTaintListLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipTaintListLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, cnt + 1, p, tmp, hLe, hRem, hFuel, hCntLt => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipTaintListLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hPLt := natLtU32OfLe32768 hMax
    have hFuel' : 3 ≤ fuel := Nat.le_of_succ_le_succ hFuel
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
    | succ f =>
      have hTNone : skipTaintOracle (memByte mem) p p = none := by
        cases hT : skipTaintOracle (memByte mem) p p with
        | none => rfl
        | some q => have ⟨hLo, hHi⟩ := skipTaintOracleProgress hT; exact False.elim (Nat.not_lt.mpr hHi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 8)) hLo))
      have hCall := execCallSkipTaint mem (f + 1) p p [] ls hP hPLt hPLt (by rw [Nat.sub_self]; exact hFuel')
      rw [hTNone] at hCall
      let ls1 : List WVal := [.i32 p, .i32 p, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 0]
      have hAdv := execWCallAdvance dMod f 2 0 1 5 p p [] ls ls1 ls1 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
      have hNotDone : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Eqz] _ _ (execI32Eqz dMod (f + 1) (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod (f + 1) 1 false [] ls mem
      refine ⟨ls1, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipTaintListLoopBody =
          .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
        unfold skipTaintListLoopBody; (repeat rw [listAppendAssoc])
        rw [execSeq hNotDone, execSeqRet hAdv]
      rw [hRet]
  | rem + 1, fuel + 1, cnt + 1, p, tmp, hLe, hRem, hFuel, hCntLt => by
    unfold skipTaintListLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hELt := natLtU32OfLe32768 hMax
    have hFuel' : rem + 4 ≤ fuel := Nat.le_of_succ_le_succ hFuel
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
    | succ f =>
      have hNotDone : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem }
          [.localGet 4, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Eqz] _ _ (execI32Eqz dMod (f + 1) (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
        rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
        exact execBrIfBool dMod (f + 1) 1 false [] ls mem
      have hCall := execCallSkipTaint mem (f + 1) p endPos [] ls hP hPLt hELt (Nat.le_trans (Nat.add_le_add_right hRem 3) hFuel')
      cases hT : skipTaintOracle (memByte mem) p endPos with
      | none =>
        rw [hT] at hCall; dsimp only
        let ls1 : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 0]
        have hAdv := execWCallAdvance dMod f 2 0 1 5 p endPos [] ls ls1 ls1 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        refine ⟨ls1, ?_⟩
        rw [execLoopUnroll]
        have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipTaintListLoopBody =
            .ret { stack := [.i32 0], locals := ls1, mem := mem } := by
          unfold skipTaintListLoopBody; (repeat rw [listAppendAssoc])
          rw [execSeq hNotDone, execSeqRet hAdv]
        rw [hRet]
      | some p' =>
        rw [hT] at hCall; dsimp only
        have ⟨hLo, hHi⟩ := skipTaintOracleProgress hT
        have hP'1Lt : p' + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
        let ls1T : List WVal := [.i32 p, .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 (p' + 1)]
        let ls1 : List WVal := [.i32 p', .i32 endPos, .i32 pend, .i32 tag, .i32 (cnt + 1), .i32 (p' + 1)]
        let ls2 : List WVal := [.i32 p', .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p' + 1)]
        have hAdv := execWCallAdvance dMod f 2 0 1 5 p endPos [] ls ls1T ls1 mem (some p') rfl rfl hCall rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP'1Lt)
        have hBodyBr : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipTaintListLoopBody =
            .branch 0 { stack := [], locals := ls2, mem := mem } := by
          unfold skipTaintListLoopBody; (repeat rw [listAppendAssoc])
          rw [execSeq hNotDone, execSeq hAdv]
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 4] _ _ (execLocalGet dMod (f + 1) 4 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 1] _ _ (execI32Const dMod (f + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Sub] _ _ (execI32Sub dMod (f + 1) (cnt + 1) 1 [] ls1 mem hCntLt (Nat.le_add_left 1 cnt))) ?_; dsimp only
          rw [natAddSubCancelRight]
          refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localSet 4] _ _ (execLocalSet dMod (f + 1) 4 (.i32 cnt) [] ls1 ls2 mem rfl)) ?_; dsimp only
          exact execBr dMod (f + 1) 0 _
        have hLt : p < p' := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 8)) hLo
        have hRem' : endPos - p' ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft hLt hHi) hRem)
        have ih := execSkipTaintListLoop mem endPos pend tag hP hMax rem (f + 1) cnt p' (p' + 1) hHi hRem' hFuel' (Nat.lt_trans (Nat.lt_succ_self cnt) hCntLt)
        cases hRec : skipTaintListLoop (memByte mem) endPos rem cnt p' with
        | none =>
          rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
          refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
        | some q =>
          rw [hRec] at ih; have ⟨tmp', hIh⟩ := ih
          refine ⟨tmp', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private def skipTermConstBody : List WInstr :=
  wCheckRem 0 1 8 ++
  [.localGet 0, .i32Load 4, .localSet 4,
   .localGet 0, .i32Const 8, .i32Add, .localSet 0,
   .block .empty [.loop .empty skipLevelListLoopBody]] ++
  wCheckRem 0 1 4 ++
  [.localGet 0, .i32Load 0, .localSet 4,
   .localGet 0, .i32Const 4, .i32Add, .localSet 0,
   .block .empty [.loop .empty skipTaintListLoopBody]]

private def skipTermBinderBody : List WInstr :=
  wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
  wRetZeroIf (wLoadByteOff 0 0 ++ [.i32Const 7, .i32GtU]) ++
  [.localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
  wCallAdvance 2 0 1 5 ++
  wCallAdvance 2 0 1 5 ++
  [.localGet 2, .i32Const 2, .i32Add, .localSet 2]

private def skipTermDispatch : WInstr :=
  .ifElse .empty (wCallAdvance 3 0 1 5)
    [.localGet 3, .i32Const 1, .i32Eq,
     .ifElse .empty (wSkipU32 0 1)
       [.localGet 3, .i32Const 2, .i32Eq,
        .ifElse .empty skipTermConstBody
          [.localGet 3, .i32Const 3, .i32Eq, .localGet 3, .i32Const 4, .i32Eq, .i32Or,
           .ifElse .empty skipTermBinderBody
             [.localGet 3, .i32Const 5, .i32Eq,
              .ifElse .empty [.localGet 2, .i32Const 2, .i32Add, .localSet 2]
                [.localGet 3, .i32Const 6, .i32Eq,
                 .ifElse .empty [.localGet 2, .i32Const 3, .i32Add, .localSet 2]
                   [.i32Const 0, .ret]]]]]]

private def skipTermLoopBody : List WInstr :=
  [.localGet 2, .i32Eqz, .brIf 1] ++
  wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
  wLoadByteOff 0 0 ++ [.localSet 3,
   .localGet 0, .i32Const 1, .i32Add, .localSet 0,
   .localGet 2, .i32Const 1, .i32Sub, .localSet 2,
   .localGet 3, .i32Eqz, skipTermDispatch] ++
  wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++
  [.br 0]

private theorem skipTermLoopBodyEq :
    skipTermLoopBody =
      ([.localGet 2, .i32Eqz, .brIf 1] ++
       (wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
       (wLoadByteOff 0 0 ++
       [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
        .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]))) ++
      ([skipTermDispatch] ++
       (wRetZeroIf [.localGet 2, .localGet 1, .localGet 0, .i32Sub, .i32GtU] ++ [.br 0])) := by
  rfl

private theorem execSkipTermConstBody (mem : WMem) (fuel p1 endPos pend tag cnt tmp : Nat)
    (hP : 1 ≤ mem.pages) (hLe : p1 ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hFuel : endPos - p1 + 5 ≤ fuel) :
    match cond (Nat.ble 8 (endPos - p1))
      (match skipLevelListLoop (memByte mem) endPos (endPos - (p1 + 8)) (readU32Oracle (memByte mem) (p1 + 4)) (p1 + 8) with
       | none => none
       | some p3 =>
         cond (Nat.ble 4 (endPos - p3))
           (skipTaintListLoop (memByte mem) endPos (endPos - (p3 + 4)) (readU32Oracle (memByte mem) p3) (p3 + 4))
           none)
      none with
    | none =>
      ∃ lsOut, execInstrs dMod fuel
        { stack := [], locals := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
        skipTermConstBody =
        .ret { stack := [.i32 0], locals := lsOut, mem := mem }
    | some p5 =>
      ∃ cnt' tmp', execInstrs dMod fuel
        { stack := [], locals := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
        skipTermConstBody =
        .normal { stack := [], locals := [.i32 p5, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt', .i32 tmp'], mem := mem } := by
  have hEqBody : skipTermConstBody =
      wCheckRem 0 1 8 ++
      ([.localGet 0, .i32Load 4, .localSet 4, .localGet 0, .i32Const 8, .i32Add, .localSet 0] ++
      ([.block .empty [.loop .empty skipLevelListLoopBody]] ++
      (wCheckRem 0 1 4 ++
      ([.localGet 0, .i32Load 0, .localSet 4, .localGet 0, .i32Const 4, .i32Add, .localSet 0] ++
       [.block .empty [.loop .empty skipTaintListLoopBody]])))) := by
    rfl
  let ls0 : List WVal := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp]
  have hELt := natLtU32OfLe32768 hMax
  have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
  have hCk8 := execWCheckRem dMod fuel 0 1 8 p1 endPos [] ls0 mem rfl rfl hLe hELt (natBltTrueIff.mp rfl)
  cases h8 : Nat.ble 8 (endPos - p1) with
  | false =>
    rw [h8] at hCk8; dsimp only [cond] at hCk8 ⊢
    exact ⟨ls0, by rw [hEqBody]; exact execSeqRet hCk8⟩
  | true =>
    rw [h8] at hCk8; dsimp only [cond] at hCk8 ⊢
    have hP9 : p1 + 8 ≤ endPos := natAddLeOfSubLe hLe ((natBleTrueIff 8 _).mp h8)
    have hP9Lt := natLtU32OfLe32768 (Nat.le_trans hP9 hMax)
    let lvlCnt := readU32Oracle (memByte mem) (p1 + 4)
    let ls1 : List WVal := [.i32 (p1 + 8), .i32 endPos, .i32 pend, .i32 tag, .i32 lvlCnt, .i32 tmp]
    have hRd1 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
        [.localGet 0, .i32Load 4, .localSet 4, .localGet 0, .i32Const 8, .i32Add, .localSet 0] =
        .normal { stack := [], locals := ls1, mem := mem } := by
      have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hLe hMax) (natBleTrueIff 4 32 |>.mp rfl))
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 4] _ _ (execI32Load dMod fuel 4 p1 _ [] ls0 mem hP1Lt hLoad)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 4] _ _ (execLocalSet dMod fuel 4 (.i32 lvlCnt) [] ls0 _ mem rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 8] _ _ (execI32Const dMod fuel 8 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p1 8 [] _ mem hP1Lt (natBltTrueIff.mp rfl) hP9Lt)) ?_; dsimp only
      exact execLocalSet dMod fuel 0 (.i32 (p1 + 8)) [] _ ls1 mem rfl
    have hLLFuel : endPos - (p1 + 8) + 3 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add (natSubLeSubLeft (Nat.le_add_right p1 8)) (natBleTrueIff 3 5 |>.mp rfl)) hFuel
    have hLL := execSkipLevelListLoop mem endPos pend tag hP hMax (endPos - (p1 + 8)) fuel lvlCnt (p1 + 8) tmp hP9 (Nat.le_refl _) hLLFuel (readU32OracleLt mem (p1 + 4))
    cases hRes1 : skipLevelListLoop (memByte mem) endPos (endPos - (p1 + 8)) (readU32Oracle (memByte mem) (p1 + 4)) (p1 + 8) with
    | none =>
      dsimp only [lvlCnt] at hLL; rw [hRes1] at hLL; dsimp only
      have ⟨lsOut, hL1⟩ := hLL
      exact ⟨lsOut, by rw [hEqBody, execSeq hCk8, execSeq hRd1, execSeqRet (execBlockRet dMod fuel _ _ _ hL1)]⟩
    | some p3 =>
      dsimp only [lvlCnt] at hLL; rw [hRes1] at hLL; dsimp only
      have ⟨tmp1, hL1⟩ := hLL
      have ⟨hLo3, hHi3⟩ := skipLevelListLoopProgress (memByte mem) endPos _ _ _ _ hP9 hRes1
      have hP3Lt := natLtU32OfLe32768 (Nat.le_trans hHi3 hMax)
      let ls2 : List WVal := [.i32 p3, .i32 endPos, .i32 pend, .i32 tag, .i32 0, .i32 tmp1]
      have hBlk1 : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
          [.block .empty [.loop .empty skipLevelListLoopBody]] =
          .normal { stack := [], locals := ls2, mem := mem } :=
        execBlockBranch0 dMod fuel _ _ _ hL1
      have hCk4 := execWCheckRem dMod fuel 0 1 4 p3 endPos [] ls2 mem rfl rfl hHi3 hELt (natBltTrueIff.mp rfl)
      cases h4 : Nat.ble 4 (endPos - p3) with
      | false =>
        rw [h4] at hCk4; dsimp only [cond] at hCk4 ⊢
        exact ⟨ls2, by rw [hEqBody, execSeq hCk8, execSeq hRd1, execSeq hBlk1, execSeqRet hCk4]⟩
      | true =>
        rw [h4] at hCk4; dsimp only [cond] at hCk4 ⊢
        have hP4 : p3 + 4 ≤ endPos := natAddLeOfSubLe hHi3 ((natBleTrueIff 4 _).mp h4)
        have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
        let effCnt := readU32Oracle (memByte mem) p3
        let ls3 : List WVal := [.i32 (p3 + 4), .i32 endPos, .i32 pend, .i32 tag, .i32 effCnt, .i32 tmp1]
        have hRd2 : execInstrs dMod fuel { stack := [], locals := ls2, mem := mem }
            [.localGet 0, .i32Load 0, .localSet 4, .localGet 0, .i32Const 4, .i32Add, .localSet 0] =
            .normal { stack := [], locals := ls3, mem := mem } := by
          have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hHi3 hMax) (Nat.zero_le 32))
          rw [Nat.add_zero] at hLoad
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 0] _ _ (execI32Load dMod fuel 0 p3 _ [] ls2 mem hP3Lt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 4] _ _ (execLocalSet dMod fuel 4 (.i32 effCnt) [] ls2 _ mem rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p3 4 [] _ mem hP3Lt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
          exact execLocalSet dMod fuel 0 (.i32 (p3 + 4)) [] _ ls3 mem rfl
        have hP1P4 : p1 ≤ p3 + 4 := Nat.le_trans (Nat.le_add_right p1 8) (Nat.le_trans hLo3 (Nat.le_add_right p3 4))
        have hTLFuel : endPos - (p3 + 4) + 4 ≤ fuel :=
          Nat.le_trans (Nat.add_le_add (natSubLeSubLeft hP1P4) (natBleTrueIff 4 5 |>.mp rfl)) hFuel
        have hTL := execSkipTaintListLoop mem endPos pend tag hP hMax (endPos - (p3 + 4)) fuel effCnt (p3 + 4) tmp1 hP4 (Nat.le_refl _) hTLFuel (readU32OracleLt mem p3)
        cases hRes2 : skipTaintListLoop (memByte mem) endPos (endPos - (p3 + 4)) (readU32Oracle (memByte mem) p3) (p3 + 4) with
        | none =>
          dsimp only [effCnt] at hTL; rw [hRes2] at hTL; dsimp only
          have ⟨lsOut, hL2⟩ := hTL
          exact ⟨lsOut, by rw [hEqBody, execSeq hCk8, execSeq hRd1, execSeq hBlk1, execSeq hCk4, execSeq hRd2]; exact execBlockRet dMod fuel _ _ _ hL2⟩
        | some p5 =>
          dsimp only [effCnt] at hTL; rw [hRes2] at hTL; dsimp only
          have ⟨tmp2, hL2⟩ := hTL
          refine ⟨0, tmp2, ?_⟩
          rw [hEqBody, execSeq hCk8, execSeq hRd1, execSeq hBlk1, execSeq hCk4, execSeq hRd2]
          exact execBlockBranch0 dMod fuel _ _ _ hL2

private theorem execSkipTermBinderBody (mem : WMem) (fuel p1 endPos pend tag cnt tmp : Nat)
    (hP : 1 ≤ mem.pages) (hLe : p1 ≤ endPos) (hMax : endPos ≤ maxDcertBytes)
    (hPendLt : pend + 2 < u32Mod) (hFuel : endPos - p1 + 5 ≤ fuel) :
    match cond (Nat.blt p1 endPos)
      (cond (Nat.ble (memByte mem p1) 7)
        (match skipTaintOracle (memByte mem) (p1 + 1) endPos with
         | none => none
         | some p2 => skipTaintOracle (memByte mem) p2 endPos)
        none)
      none with
    | none =>
      ∃ lsOut, execInstrs dMod fuel
        { stack := [], locals := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
        skipTermBinderBody =
        .ret { stack := [.i32 0], locals := lsOut, mem := mem }
    | some p3 =>
      ∃ tmp', execInstrs dMod fuel
        { stack := [], locals := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
        skipTermBinderBody =
        .normal { stack := [], locals := [.i32 p3, .i32 endPos, .i32 (pend + 2), .i32 tag, .i32 cnt, .i32 tmp'], mem := mem } := by
  have hEqBody : skipTermBinderBody =
      wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
      (wRetZeroIf (wLoadByteOff 0 0 ++ [.i32Const 7, .i32GtU]) ++
      ([.localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
      (wCallAdvance 2 0 1 5 ++
      (wCallAdvance 2 0 1 5 ++ [.localGet 2, .i32Const 2, .i32Add, .localSet 2])))) := by
    rfl
  let ls0 : List WVal := [.i32 p1, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp]
  have hELt := natLtU32OfLe32768 hMax
  have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
  have hGe := execGeRetZero dMod fuel 0 1 p1 endPos [] ls0 mem rfl rfl hP1Lt hELt
  cases hLt : Nat.blt p1 endPos with
  | false =>
    rw [hLt] at hGe; dsimp only [cond] at hGe ⊢
    exact ⟨ls0, by rw [hEqBody]; exact execSeqRet hGe⟩
  | true =>
    rw [hLt] at hGe; dsimp only [cond] at hGe ⊢
    have hP2 : p1 + 1 ≤ endPos := natBltTrueIff.mp hLt
    have hP2Lt := natLtU32OfLe32768 (Nat.le_trans hP2 hMax)
    have hC7 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
        (wLoadByteOff 0 0 ++ [.i32Const 7, .i32GtU]) =
        .normal { stack := [.i32 (cond (Nat.blt 7 (memByte mem p1)) 1 0)], locals := ls0, mem := mem } := by
      rw [execSeq (execWLoadByteOff dMod fuel 0 0 p1 [] ls0 mem hP rfl hP1Lt (lePageBytesOfMax (Nat.le_trans hLe hMax) (Nat.zero_le 32))), Nat.add_zero]
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 7] _ _ (execI32Const dMod fuel 7 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU dMod fuel (memByte mem p1) 7 [] ls0 mem (memByteLtU32 mem p1) (natBltTrueIff.mp rfl)
    cases hR : Nat.ble (memByte mem p1) 7 with
    | false =>
      dsimp only [cond]
      rw [natBltTrueIff.mpr (natBleFalseLt hR)] at hC7
      exact ⟨ls0, by rw [hEqBody, execSeq hGe, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC7)]⟩
    | true =>
      dsimp only [cond]
      rw [natBltFalseIff.mpr ((natBleTrueIff _ 7).mp hR)] at hC7
      have hR7Ok := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC7
      let ls1 : List WVal := [.i32 (p1 + 1), .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 tmp]
      have hInc : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          [.localGet 0, .i32Const 1, .i32Add, .localSet 0] = .normal { stack := [], locals := ls1, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p1 1 [] ls0 mem hP1Lt (natBltTrueIff.mp rfl) hP2Lt)) ?_; dsimp only
        exact execLocalSet dMod fuel 0 (.i32 (p1 + 1)) [] ls0 ls1 mem rfl
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
      | succ f =>
        have hT1Fuel : endPos - (p1 + 1) + 3 ≤ f + 1 :=
          Nat.le_trans (Nat.add_le_add (natSubLeSubLeft (Nat.le_succ p1)) (natBleTrueIff 3 5 |>.mp rfl)) hFuel
        have hCall1 := execCallSkipTaint mem (f + 1) (p1 + 1) endPos [] ls1 hP hP2Lt hELt hT1Fuel
        cases hT1 : skipTaintOracle (memByte mem) (p1 + 1) endPos with
        | none =>
          rw [hT1] at hCall1; dsimp only
          let ls2 : List WVal := [.i32 (p1 + 1), .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 0]
          have hAdv1 := execWCallAdvance dMod f 2 0 1 5 (p1 + 1) endPos [] ls1 ls2 ls2 mem none rfl rfl hCall1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          exact ⟨ls2, by rw [hEqBody, execSeq hGe, execSeq hR7Ok, execSeq hInc, execSeqRet hAdv1]⟩
        | some p2 =>
          rw [hT1] at hCall1; dsimp only
          have ⟨hLo1, hHi1⟩ := skipTaintOracleProgress hT1
          have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi1 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          have hP2'Lt := natLtU32OfLe32768 (Nat.le_trans hHi1 hMax)
          let ls2T : List WVal := [.i32 (p1 + 1), .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p2 + 1)]
          let ls2 : List WVal := [.i32 p2, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p2 + 1)]
          have hAdv1 := execWCallAdvance dMod f 2 0 1 5 (p1 + 1) endPos [] ls1 ls2T ls2 mem (some p2) rfl rfl hCall1 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
          have hT2Fuel : endPos - p2 + 3 ≤ f + 1 :=
            Nat.le_trans (Nat.add_le_add (natSubLeSubLeft (Nat.le_trans (Nat.le_add_right p1 10) hLo1)) (natBleTrueIff 3 5 |>.mp rfl)) hFuel
          have hCall2 := execCallSkipTaint mem (f + 1) p2 endPos [] ls2 hP hP2'Lt hELt hT2Fuel
          cases hT2 : skipTaintOracle (memByte mem) p2 endPos with
          | none =>
            rw [hT2] at hCall2; dsimp only
            let ls3 : List WVal := [.i32 p2, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 0]
            have hAdv2 := execWCallAdvance dMod f 2 0 1 5 p2 endPos [] ls2 ls3 ls3 mem none rfl rfl hCall2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            exact ⟨ls3, by rw [hEqBody, execSeq hGe, execSeq hR7Ok, execSeq hInc, execSeq hAdv1, execSeqRet hAdv2]⟩
          | some p3 =>
            rw [hT2] at hCall2; dsimp only
            have ⟨_, hHi2⟩ := skipTaintOracleProgress hT2
            have hP31Lt : p3 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi2 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
            let ls3T : List WVal := [.i32 p2, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p3 + 1)]
            let ls3 : List WVal := [.i32 p3, .i32 endPos, .i32 pend, .i32 tag, .i32 cnt, .i32 (p3 + 1)]
            let ls4 : List WVal := [.i32 p3, .i32 endPos, .i32 (pend + 2), .i32 tag, .i32 cnt, .i32 (p3 + 1)]
            have hAdv2 := execWCallAdvance dMod f 2 0 1 5 p2 endPos [] ls2 ls3T ls3 mem (some p3) rfl rfl hCall2 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP31Lt)
            refine ⟨p3 + 1, ?_⟩
            rw [hEqBody, execSeq hGe, execSeq hR7Ok, execSeq hInc, execSeq hAdv1, execSeq hAdv2]
            have hPend0Lt : pend < u32Mod := Nat.lt_trans (Nat.lt_succ_of_lt (Nat.lt_succ_self pend)) hPendLt
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 2] _ _ (execLocalGet dMod (f + 1) 2 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 2] _ _ (execI32Const dMod (f + 1) 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Add] _ _ (execI32Add dMod (f + 1) pend 2 [] ls3 mem hPend0Lt (natBltTrueIff.mp rfl) hPendLt)) ?_; dsimp only
            exact execLocalSet dMod (f + 1) 2 (.i32 (pend + 2)) [] ls3 ls4 mem rfl

private theorem execSkipTermLoop (mem : WMem) (endPos : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel p pending tag cnt tmp : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 5 ≤ fuel → pending ≤ maxDcertBytes →
      match skipTermLoop (memByte mem) endPos rem p pending with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pending, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipTermLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tag' cnt' tmp', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 pending, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipTermLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 0, .i32 tag', .i32 cnt', .i32 tmp'], mem := mem }
  | _, 0, _, _, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, p, 0, tag, cnt, tmp, _, _, _, _ => by
    cases rem <;> (
      unfold skipTermLoop
      refine ⟨tag, cnt, tmp, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 0, .i32 tag, .i32 cnt, .i32 tmp]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 2, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipTermLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, p, pending + 1, tag, cnt, tmp, hLe, hRem, _, hPendMax => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipTermLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 (pending + 1), .i32 tag, .i32 cnt, .i32 tmp]
    have hPLt := natLtU32OfLe32768 hMax
    have hPendLt := natLtU32OfLe32768 hPendMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 2, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (pending + 1) [] ls mem hPendLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hGe := execGeRetZero dMod fuel 0 1 p p [] ls mem rfl rfl hPLt hPLt
    rw [natBltFalseIff.mpr (Nat.le_refl p)] at hGe; dsimp only [cond] at hGe
    refine ⟨ls, ?_⟩
    rw [execLoopUnroll]
    have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
        .ret { stack := [.i32 0], locals := ls, mem := mem } := by
      rw [skipTermLoopBodyEq]; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeqRet hGe]
    rw [hRet]
  | rem + 1, fuel + 1, p, pending + 1, tag, cnt, tmp, hLe, hRem, hFuel, hPendMax => by
    unfold skipTermLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 (pending + 1), .i32 tag, .i32 cnt, .i32 tmp]
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hELt := natLtU32OfLe32768 hMax
    have hPendLt := natLtU32OfLe32768 hPendMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 2, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (pending + 1) [] ls mem hPendLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hGe := execGeRetZero dMod fuel 0 1 p endPos [] ls mem rfl rfl hPLt hELt
    cases hLtB : Nat.blt p endPos with
    | false =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      refine ⟨ls, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
          .ret { stack := [.i32 0], locals := ls, mem := mem } := by
        rw [skipTermLoopBodyEq]; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeqRet hGe]
      rw [hRet]
    | true =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      have hLt : p < endPos := natBltTrueIff.mp hLtB
      have hP1 : p + 1 ≤ endPos := hLt
      have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hP1 hMax)
      have hFuel' : rem + 5 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      have hRem1 : endPos - (p + 1) ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_succ_self p) hLt) hRem)
      let t := memByte mem p
      let ls1 : List WVal := [.i32 (p + 1), .i32 endPos, .i32 pending, .i32 t, .i32 cnt, .i32 tmp]
      have hHead : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          ([.localGet 2, .i32Eqz, .brIf 1] ++
           (wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
           (wLoadByteOff 0 0 ++
           [.localSet 3, .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .localGet 2, .i32Const 1, .i32Sub, .localSet 2, .localGet 3, .i32Eqz]))) =
          .normal { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } := by
        rw [execSeq hNotDone, execSeq hGe, execSeq (execWLoadByteOff dMod fuel 0 0 p [] ls mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (Nat.zero_le 32))), Nat.add_zero]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 3] _ _ (execLocalSet dMod fuel 3 (.i32 t) [] ls _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel p 1 [] _ mem hPLt (natBltTrueIff.mp rfl) hP1Lt)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 0] _ _ (execLocalSet dMod fuel 0 (.i32 (p + 1)) [] _ _ mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel (pending + 1) 1 [] _ mem hPendLt (Nat.le_add_left 1 pending))) ?_; dsimp only
        rw [natAddSubCancelRight]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 2] _ _ (execLocalSet dMod fuel 2 (.i32 pending) [] _ ls1 mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
        exact execI32Eqz dMod fuel t [] ls1 mem (memByteLtU32 mem p)
      have hFinish : ∀ (pNext pendNext cntNext tmpNext : Nat),
          pNext ≤ endPos → endPos - pNext ≤ rem → pendNext < u32Mod →
          execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] =
            .normal { stack := [], locals := [.i32 pNext, .i32 endPos, .i32 pendNext, .i32 t, .i32 cntNext, .i32 tmpNext], mem := mem } →
          match cond (Nat.ble pendNext (endPos - pNext)) (skipTermLoop (memByte mem) endPos rem pNext pendNext) none with
          | none => ∃ lsOut, execInstrs dMod (fuel + 1) { stack := [], locals := ls, mem := mem } [.loop .empty skipTermLoopBody] =
              .ret { stack := [.i32 0], locals := lsOut, mem := mem }
          | some q => ∃ tag' cnt' tmp', execInstrs dMod (fuel + 1) { stack := [], locals := ls, mem := mem } [.loop .empty skipTermLoopBody] =
              .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 0, .i32 tag', .i32 cnt', .i32 tmp'], mem := mem } := by
        intro pNext pendNext cntNext tmpNext hPnLe hPnRem hPnLt hDisp
        let lsN : List WVal := [.i32 pNext, .i32 endPos, .i32 pendNext, .i32 t, .i32 cntNext, .i32 tmpNext]
        have hGt := execGtSubRetZero dMod fuel 2 1 0 pendNext pNext endPos [] lsN mem rfl rfl rfl hPnLt hPnLe hELt
        cases hB : Nat.ble pendNext (endPos - pNext) with
        | false =>
          rw [hB] at hGt; dsimp only [cond] at hGt ⊢
          refine ⟨lsN, ?_⟩
          rw [execLoopUnroll]
          have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
              .ret { stack := [.i32 0], locals := lsN, mem := mem } := by
            rw [skipTermLoopBodyEq, execSeq hHead, execSeq hDisp, execSeqRet hGt]
          rw [hRet]
        | true =>
          rw [hB] at hGt; dsimp only [cond] at hGt ⊢
          have hPendNextMax : pendNext ≤ maxDcertBytes := Nat.le_trans ((natBleTrueIff pendNext _).mp hB) (Nat.le_trans (natSubLeLeft endPos pNext) hMax)
          have hBodyBr : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
              .branch 0 { stack := [], locals := lsN, mem := mem } := by
            rw [skipTermLoopBodyEq, execSeq hHead, execSeq hDisp, execSeq hGt]
            exact execBr dMod fuel 0 _
          have ih := execSkipTermLoop mem endPos hP hMax rem fuel pNext pendNext t cntNext tmpNext hPnLe hPnRem hFuel' hPendNextMax
          cases hRec : skipTermLoop (memByte mem) endPos rem pNext pendNext with
          | none =>
            rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
            refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
          | some q =>
            rw [hRec] at ih; have ⟨tag', cnt', tmp', hIh⟩ := ih
            refine ⟨tag', cnt', tmp', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
      have hPend0Lt : pending < u32Mod := Nat.lt_trans (Nat.lt_succ_self pending) hPendLt
      have hPend2Lt : pending + 2 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right hPendMax 1) (natBleTrueIff 32769 65536 |>.mp rfl))
      have hPend3Lt : pending + 3 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right hPendMax 2) (natBleTrueIff 32770 65536 |>.mp rfl))
      have hRetFromDisp : ∀ lsOut,
          execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] =
            .ret { stack := [.i32 0], locals := lsOut, mem := mem } →
          ∃ lsO, execInstrs dMod (fuel + 1) { stack := [], locals := ls, mem := mem } [.loop .empty skipTermLoopBody] =
            .ret { stack := [.i32 0], locals := lsO, mem := mem } := by
        intro lsOut hD
        refine ⟨lsOut, ?_⟩
        rw [execLoopUnroll]
        have hR : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipTermLoopBody =
            .ret { stack := [.i32 0], locals := lsOut, mem := mem } := by
          rw [skipTermLoopBodyEq, execSeq hHead, execSeqRet hD]
        rw [hR]
      cases hT : memByte mem p with
      | zero =>
        cases fuel with
        | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
        | succ f =>
          have hCall := execCallSkipLevel mem (f + 1) (p + 1) endPos [] ls1 hP hP1Lt hELt (Nat.le_trans (Nat.add_le_add hRem1 (natBleTrueIff 2 5 |>.mp rfl)) hFuel')
          cases hL : skipLevelOracle (memByte mem) (p + 1) endPos with
          | none =>
            rw [hL] at hCall; dsimp only
            let ls2 : List WVal := [.i32 (p + 1), .i32 endPos, .i32 pending, .i32 t, .i32 cnt, .i32 0]
            have hAdv := execWCallAdvance dMod f 3 0 1 5 (p + 1) endPos [] ls1 ls2 ls2 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            apply hRetFromDisp ls2
            dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
            exact execIfElseEmptyRet dMod (f + 1) true [] ls1 mem _ _ _ hAdv
          | some p2 =>
            rw [hL] at hCall; dsimp only
            have ⟨hLo, hHi⟩ := skipLevelOracleProgress hL
            have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
            let ls2T : List WVal := [.i32 (p + 1), .i32 endPos, .i32 pending, .i32 t, .i32 cnt, .i32 (p2 + 1)]
            let ls2 : List WVal := [.i32 p2, .i32 endPos, .i32 pending, .i32 t, .i32 cnt, .i32 (p2 + 1)]
            have hAdv := execWCallAdvance dMod f 3 0 1 5 (p + 1) endPos [] ls1 ls2T ls2 mem (some p2) rfl rfl hCall rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
            have hRem2 : endPos - p2 ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_succ (p + 1)) hLo)) hRem1
            apply hFinish p2 pending cnt (p2 + 1) hHi hRem2 hPend0Lt
            dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
            exact execIfElseEmptyNormal dMod (f + 1) true [] ls1 mem _ _ _ (by dsimp only [ls2, t] at hAdv; rw [hT] at hAdv; exact hAdv)
      | succ t1 => cases t1 with
        | zero =>
          let ls2 : List WVal := [.i32 (p + 1 + 4), .i32 endPos, .i32 pending, .i32 t, .i32 cnt, .i32 tmp]
          have hU32 := execWSkipU32 dMod fuel 0 1 (p + 1) endPos [] ls1 ls2 mem rfl rfl rfl hP1 hMax
          cases h4 : Nat.ble 4 (endPos - (p + 1)) with
          | false =>
            rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
            apply hRetFromDisp ls1
            dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
            apply execIfElseEmptyRet dMod fuel false [] ls1 mem
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 1 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
            exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ hU32
          | true =>
            rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
            have hP5 : p + 1 + 4 ≤ endPos := natAddLeOfSubLe hP1 ((natBleTrueIff 4 _).mp h4)
            have hRem5 : endPos - (p + 1 + 4) ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_add_right (p + 1) 4)) hRem1
            apply hFinish (p + 1 + 4) pending cnt tmp hP5 hRem5 hPend0Lt
            dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
            apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 1 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
            exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ (by dsimp only [ls2, t] at hU32; rw [hT] at hU32; exact hU32)
        | succ t2 => cases t2 with
          | zero =>
            have hC := execSkipTermConstBody mem fuel (p + 1) endPos pending t cnt tmp hP hP1 hMax (Nat.le_trans (Nat.add_le_add_right hRem1 5) hFuel')
            have hDispatch2 : ∀ res,
                execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipTermConstBody = res →
                (match res with | .normal st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .normal st' | .ret st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .ret st' | .branch _ _ => True | .trap => True | .outOfFuel => True) := by
              intro res hRes
              cases res with
              | normal st' =>
                dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ hRes
              | ret st' =>
                dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 2 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ hRes
              | branch _ _ => exact True.intro | trap => exact True.intro | outOfFuel => exact True.intro
            cases h8 : Nat.ble 8 (endPos - (p + 1)) with
            | false =>
              rw [h8] at hC; dsimp only [cond] at hC ⊢
              have ⟨lsOut, hCO⟩ := hC
              exact hRetFromDisp lsOut (hDispatch2 (.ret { stack := [.i32 0], locals := lsOut, mem := mem }) hCO)
            | true =>
              rw [h8] at hC; dsimp only [cond] at hC ⊢
              have hP9 : p + 1 + 8 ≤ endPos := natAddLeOfSubLe hP1 ((natBleTrueIff 8 _).mp h8)
              cases hLL : skipLevelListLoop (memByte mem) endPos (endPos - (p + 1 + 8)) (readU32Oracle (memByte mem) (p + 1 + 4)) (p + 1 + 8) with
              | none =>
                rw [hLL] at hC; dsimp only at hC ⊢
                have ⟨lsOut, hCO⟩ := hC
                exact hRetFromDisp lsOut (hDispatch2 (.ret { stack := [.i32 0], locals := lsOut, mem := mem }) hCO)
              | some p3 =>
                rw [hLL] at hC; dsimp only at hC ⊢
                have ⟨hLo3, hHi3⟩ := skipLevelListLoopProgress (memByte mem) endPos _ _ _ _ hP9 hLL
                cases h4 : Nat.ble 4 (endPos - p3) with
                | false =>
                  rw [h4] at hC; dsimp only [cond] at hC ⊢
                  have ⟨lsOut, hCO⟩ := hC
                  exact hRetFromDisp lsOut (hDispatch2 (.ret { stack := [.i32 0], locals := lsOut, mem := mem }) hCO)
                | true =>
                  rw [h4] at hC; dsimp only [cond] at hC ⊢
                  have hP4 : p3 + 4 ≤ endPos := natAddLeOfSubLe hHi3 ((natBleTrueIff 4 _).mp h4)
                  cases hTL : skipTaintListLoop (memByte mem) endPos (endPos - (p3 + 4)) (readU32Oracle (memByte mem) p3) (p3 + 4) with
                  | none =>
                    rw [hTL] at hC; dsimp only at hC ⊢
                    have ⟨lsOut, hCO⟩ := hC
                    exact hRetFromDisp lsOut (hDispatch2 (.ret { stack := [.i32 0], locals := lsOut, mem := mem }) hCO)
                  | some p5 =>
                    rw [hTL] at hC; dsimp only at hC ⊢
                    have ⟨cnt', tmp', hCO⟩ := hC
                    have ⟨hLo5, hHi5⟩ := skipTaintListLoopProgress (memByte mem) endPos _ _ _ _ hP4 hTL
                    have hP1P5 : p + 1 ≤ p5 := Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hLo3 (Nat.le_trans (Nat.le_add_right _ 4) hLo5))
                    have hRem5 : endPos - p5 ≤ rem := Nat.le_trans (natSubLeSubLeft hP1P5) hRem1
                    exact hFinish p5 pending cnt' tmp' hHi5 hRem5 hPend0Lt
                      (hDispatch2 (.normal { stack := [], locals := [.i32 p5, .i32 endPos, .i32 pending, .i32 t, .i32 cnt', .i32 tmp'], mem := mem }) hCO)
          | succ t3 => cases t3 with
            | zero =>
              have hBnd := execSkipTermBinderBody mem fuel (p + 1) endPos pending t cnt tmp hP hP1 hMax hPend2Lt (Nat.le_trans (Nat.add_le_add_right hRem1 5) hFuel')
              have hDispatch3 : ∀ res,
                  execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipTermBinderBody = res →
                  (match res with | .normal st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .normal st' | .ret st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .ret st' | .branch _ _ => True | .trap => True | .outOfFuel => True) := by
                intro res hRes
                cases res with
                | normal st' =>
                  dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel true false [] ls1 mem)) ?_; dsimp only
                  exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ hRes
                | ret st' =>
                  dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 3 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel true false [] ls1 mem)) ?_; dsimp only
                  exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ hRes
                | branch _ _ => exact True.intro | trap => exact True.intro | outOfFuel => exact True.intro
              cases hLt1 : Nat.blt (p + 1) endPos with
              | false =>
                rw [hLt1] at hBnd; dsimp only [cond] at hBnd ⊢
                have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch3 _ hBO)
              | true =>
                rw [hLt1] at hBnd; dsimp only [cond] at hBnd ⊢
                cases hR : Nat.ble (memByte mem (p + 1)) 7 with
                | false =>
                  rw [hR] at hBnd; dsimp only [cond] at hBnd ⊢
                  have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch3 _ hBO)
                | true =>
                  rw [hR] at hBnd; dsimp only [cond] at hBnd ⊢
                  cases hT1 : skipTaintOracle (memByte mem) (p + 1 + 1) endPos with
                  | none =>
                    rw [hT1] at hBnd; dsimp only at hBnd ⊢
                    have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch3 _ hBO)
                  | some p2 =>
                    rw [hT1] at hBnd; dsimp only at hBnd ⊢
                    cases hT2 : skipTaintOracle (memByte mem) p2 endPos with
                    | none =>
                      rw [hT2] at hBnd; dsimp only at hBnd ⊢
                      have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch3 _ hBO)
                    | some p3 =>
                      rw [hT2] at hBnd; dsimp only at hBnd ⊢
                      have ⟨tmp', hBO⟩ := hBnd
                      have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                      have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                      have hP1P3 : p + 1 ≤ p3 := Nat.le_trans (Nat.le_add_right _ 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right _ 9) hLo2))
                      exact hFinish p3 (pending + 2) cnt tmp' hHi2 (Nat.le_trans (natSubLeSubLeft hP1P3) hRem1) hPend2Lt (hDispatch3 _ hBO)
            | succ t4 => cases t4 with
              | zero =>
                have hBnd := execSkipTermBinderBody mem fuel (p + 1) endPos pending t cnt tmp hP hP1 hMax hPend2Lt (Nat.le_trans (Nat.add_le_add_right hRem1 5) hFuel')
                have hDispatch4 : ∀ res,
                    execInstrs dMod fuel { stack := [], locals := ls1, mem := mem } skipTermBinderBody = res →
                    (match res with | .normal st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .normal st' | .ret st' => execInstrs dMod fuel { stack := [.i32 (cond (natEq t 0) 1 0)], locals := ls1, mem := mem } [skipTermDispatch] = .ret st' | .branch _ _ => True | .trap => True | .outOfFuel => True) := by
                  intro res hRes
                  cases res with
                  | normal st' =>
                    dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false true [] ls1 mem)) ?_; dsimp only
                    exact execIfElseEmptyNormal dMod fuel true [] ls1 mem _ _ _ hRes
                  | ret st' =>
                    dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 4 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false true [] ls1 mem)) ?_; dsimp only
                    exact execIfElseEmptyRet dMod fuel true [] ls1 mem _ _ _ hRes
                  | branch _ _ => exact True.intro | trap => exact True.intro | outOfFuel => exact True.intro
                cases hLt1 : Nat.blt (p + 1) endPos with
                | false =>
                  rw [hLt1] at hBnd; dsimp only [cond] at hBnd ⊢
                  have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch4 _ hBO)
                | true =>
                  rw [hLt1] at hBnd; dsimp only [cond] at hBnd ⊢
                  cases hR : Nat.ble (memByte mem (p + 1)) 7 with
                  | false =>
                    rw [hR] at hBnd; dsimp only [cond] at hBnd ⊢
                    have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch4 _ hBO)
                  | true =>
                    rw [hR] at hBnd; dsimp only [cond] at hBnd ⊢
                    cases hT1 : skipTaintOracle (memByte mem) (p + 1 + 1) endPos with
                    | none =>
                      rw [hT1] at hBnd; dsimp only at hBnd ⊢
                      have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch4 _ hBO)
                    | some p2 =>
                      rw [hT1] at hBnd; dsimp only at hBnd ⊢
                      cases hT2 : skipTaintOracle (memByte mem) p2 endPos with
                      | none =>
                        rw [hT2] at hBnd; dsimp only at hBnd ⊢
                        have ⟨lsOut, hBO⟩ := hBnd; exact hRetFromDisp lsOut (hDispatch4 _ hBO)
                      | some p3 =>
                        rw [hT2] at hBnd; dsimp only at hBnd ⊢
                        have ⟨tmp', hBO⟩ := hBnd
                        have ⟨hLo1, _⟩ := skipTaintOracleProgress hT1
                        have ⟨hLo2, hHi2⟩ := skipTaintOracleProgress hT2
                        have hP1P3 : p + 1 ≤ p3 := Nat.le_trans (Nat.le_add_right _ 10) (Nat.le_trans hLo1 (Nat.le_trans (Nat.le_add_right _ 9) hLo2))
                        exact hFinish p3 (pending + 2) cnt tmp' hHi2 (Nat.le_trans (natSubLeSubLeft hP1P3) hRem1) hPend2Lt (hDispatch4 _ hBO)
              | succ t5 => cases t5 with
                | zero =>
                  apply hFinish (p + 1) (pending + 2) cnt tmp hP1 hRem1 hPend2Lt
                  dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 5 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 5 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 5 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 5 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 5] _ _ (execI32Const dMod fuel 5 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 5 5 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                  apply execIfElseEmptyNormal dMod fuel true [] ls1 mem
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pending 2 [] ls1 mem hPend0Lt (natBltTrueIff.mp rfl) hPend2Lt)) ?_; dsimp only
                  exact execLocalSet dMod fuel 2 (.i32 (pending + 2)) [] ls1 _ mem (by dsimp only [ls1, t]; rw [hT]; rfl)
                | succ t6 => cases t6 with
                  | zero =>
                    apply hFinish (p + 1) (pending + 3) cnt tmp hP1 hRem1 hPend3Lt
                    dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 1 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 2 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 3 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 4 _ ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 5] _ _ (execI32Const dMod fuel 5 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 5 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 6] _ _ (execI32Const dMod fuel 6 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel 6 6 [] ls1 mem (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl))) ?_; dsimp only
                    apply execIfElseEmptyNormal dMod fuel true [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pending 3 [] ls1 mem hPend0Lt (natBltTrueIff.mp rfl) hPend3Lt)) ?_; dsimp only
                    exact execLocalSet dMod fuel 2 (.i32 (pending + 3)) [] ls1 _ mem (by dsimp only [ls1, t]; rw [hT]; rfl)
                  | succ t7 =>
                    have hTLt : t7 + 7 < u32Mod := hT ▸ memByteLtU32 mem p
                    apply hRetFromDisp ls1
                    dsimp only [t]; rw [hT]; dsimp only [natEq, cond]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 1 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 2] _ _ (execI32Const dMod fuel 2 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 2 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 3] _ _ (execI32Const dMod fuel 3 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 3 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 4] _ _ (execI32Const dMod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 4 _ ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel false false [] ls1 mem)) ?_; dsimp only
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 5] _ _ (execI32Const dMod fuel 5 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 5 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ (by dsimp only [ls1, t]; rw [hT]; rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 6] _ _ (execI32Const dMod fuel 6 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel (t7 + 7) 6 [] ls1 mem hTLt (natBltTrueIff.mp rfl))) ?_; dsimp only
                    rw [natEqFalseIff.mpr (natNeOfBoolFalse rfl)]
                    apply execIfElseEmptyRet dMod fuel false [] ls1 mem
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 0] [.ret] _ (execI32Const dMod fuel 0 _ u32ModPos)) ?_; dsimp only
                    exact execRet dMod fuel _

private theorem fnSkipTermBodyEq :
    fnSkipTerm.body =
      wGuardRange 0 1 ++
      ([.i32Const 1, .localSet 2] ++
      ([.block .empty [.loop .empty skipTermLoopBody]] ++ wRetSucc 0)) := by
  rfl

private theorem execFnSkipTermBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 5 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipTerm.locals.map wValDefault, mem := mem }
      fnSkipTerm.body =
      .ret { stack := [.i32 (optPosEncode (skipTermOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipTerm.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipTermBodyEq]
  unfold skipTermOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    let ls1 : List WVal := [.i32 pos, .i32 endPos, .i32 1, .i32 0, .i32 0, .i32 0]
    have hSet1 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } [.i32Const 1, .localSet 2] =
        .normal { stack := [], locals := ls1, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execLocalSet dMod fuel 2 (.i32 1) [] ls0 ls1 mem rfl
    have hLoop := execSkipTermLoop mem endPos hP hMax (endPos - pos) fuel pos 1 0 0 0 hPe (Nat.le_refl _) hFuel (natBleTrueIff 1 maxDcertBytes |>.mp rfl)
    cases hRes : skipTermLoop (memByte mem) endPos (endPos - pos) pos 1 with
    | none =>
      rw [hRes] at hLoop; dsimp only [optPosEncode]
      have ⟨lsOut, hL⟩ := hLoop
      exact ⟨lsOut, by rw [execSeq hG, execSeq hSet1, execSeqRet (execBlockRet dMod fuel _ _ _ hL)]⟩
    | some q =>
      rw [hRes] at hLoop; dsimp only [optPosEncode]
      have ⟨tag', cnt', tmp', hL⟩ := hLoop
      have ⟨_, hHi⟩ := skipTermLoopProgress (memByte mem) endPos (endPos - pos) pos 1 q hPe hRes
      have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
      refine ⟨[.i32 q, .i32 endPos, .i32 0, .i32 tag', .i32 cnt', .i32 tmp'], ?_⟩
      rw [execSeq hG, execSeq hSet1, execSeq (execBlockBranch0 dMod fuel _ _ _ hL)]
      exact execWRetSucc dMod fuel 0 q [] [.i32 q, .i32 endPos, .i32 0, .i32 tag', .i32 cnt', .i32 tmp'] mem rfl hQ1Lt

private theorem execCallSkipTerm (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 6 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 5] =
      .normal { stack := .i32 (optPosEncode (skipTermOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 5 fnSkipTerm f pos endPos _ rest locals mem rfl rfl
      (execFnSkipTermBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

/-! ### 7.5 `fn 6` (`fnSkipDecl`) Operational Refinement -/

private theorem execWReadArity (mod : WModule) (fuel pLoc endLoc dstLoc p endPos : Nat)
    (rest locals localsD localsP : List WVal) (mem : WMem)
    (hP : 1 ≤ mem.pages)
    (hLocP : listGetOpt locals pLoc = some (.i32 p))
    (hLocE : listGetOpt locals endLoc = some (.i32 endPos))
    (hSetD : listSet locals dstLoc (.i32 (readU32Oracle (memByte mem) p)) = some localsD)
    (hGetPD : listGetOpt localsD pLoc = some (.i32 p))
    (hSetP : listSet localsD pLoc (.i32 (p + 4)) = some localsP)
    (hPe : p ≤ endPos) (hMax : endPos ≤ maxDcertBytes) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wReadArity pLoc endLoc dstLoc) =
      cond (Nat.ble 4 (endPos - p))
        (cond (Nat.ble (readU32Oracle (memByte mem) p) maxArityVal)
          (.normal { stack := rest, locals := localsP, mem := mem })
          (.ret { stack := .i32 0 :: rest, locals := localsD, mem := mem }))
        (.ret { stack := .i32 0 :: rest, locals := locals, mem := mem }) := by
  unfold wReadArity
  have hELt := natLtU32OfLe32768 hMax
  have hPLt := natLtU32OfLe32768 (Nat.le_trans hPe hMax)
  have hCheck := execWCheckRem mod fuel pLoc endLoc 4 p endPos rest locals mem hLocP hLocE hPe hELt (natBltTrueIff.mp rfl)
  cases h4 : Nat.ble 4 (endPos - p) with
  | false =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    exact execSeqRet hCheck
  | true =>
    rw [h4] at hCheck; dsimp only [cond] at hCheck ⊢
    rw [execSeq hCheck]
    have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hPe ((natBleTrueIff 4 _).mp h4)
    have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
    have hLoad := loadU32LEOfBound hP (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))
    rw [Nat.add_zero] at hLoad
    let v := readU32Oracle (memByte mem) p
    have hTest : execInstrs mod fuel { stack := rest, locals := locals, mem := mem }
        [.localGet pLoc, .i32Load 0, .localTee dstLoc, .i32Const maxArityVal, .i32GtU] =
        .normal { stack := .i32 (cond (Nat.blt maxArityVal v) 1 0) :: rest, locals := localsD, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hLocP)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Load 0] _ _ (execI32Load mod fuel 0 p _ rest locals mem hPLt (by rw [Nat.add_zero]; exact hLoad))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localTee dstLoc] _ _ (execLocalTee mod fuel dstLoc (.i32 v) rest locals localsD mem hSetD)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxArityVal] _ _ (execI32Const mod fuel maxArityVal _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU mod fuel v maxArityVal rest localsD mem (readU32OracleLt mem p) (natBltTrueIff.mp rfl)
    have hSplit : ([.localGet pLoc, .i32Load 0, .localTee dstLoc, .i32Const maxArityVal, .i32GtU,
        .ifElse .empty [.i32Const 0, .ret] [], .localGet pLoc, .i32Const 4, .i32Add, .localSet pLoc] : List WInstr) =
        [.localGet pLoc, .i32Load 0, .localTee dstLoc, .i32Const maxArityVal, .i32GtU] ++
        ([.ifElse .empty [.i32Const 0, .ret] []] ++ [.localGet pLoc, .i32Const 4, .i32Add, .localSet pLoc]) := rfl
    cases hA : Nat.ble (readU32Oracle (memByte mem) p) maxArityVal with
    | false =>
      dsimp only [cond]
      dsimp only [v] at hTest; rw [natBltTrueIff.mpr (natBleFalseLt hA)] at hTest
      rw [hSplit, execSeq hTest]
      exact execSeqRet (execGuardRetI32Zero mod fuel true rest localsD mem)
    | true =>
      dsimp only [cond]
      dsimp only [v] at hTest; rw [natBltFalseIff.mpr ((natBleTrueIff _ maxArityVal).mp hA)] at hTest
      rw [hSplit, execSeq hTest]
      rw [execSeq (execGuardRetI32Zero mod fuel false rest localsD mem)]
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet pLoc] _ _ (execLocalGet mod fuel pLoc _ hGetPD)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 4] _ _ (execI32Const mod fuel 4 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel p 4 rest localsD mem hPLt (natBltTrueIff.mp rfl) hP4Lt)) ?_; dsimp only
      exact execLocalSet mod fuel pLoc (.i32 (p + 4)) rest localsD localsP mem hSetP

private def skipCtorsLoopBody : List WInstr :=
  [.localGet 3, .i32Eqz, .brIf 1] ++
  wSkipU32 0 1 ++
  wCallAdvance 0 0 1 4 ++
  wCallAdvance 5 0 1 4 ++
  [.localGet 3, .i32Const 1, .i32Sub, .localSet 3, .br 0]

private theorem execSkipCtorsLoop (mem : WMem) (endPos tag : Nat)
    (hP : 1 ≤ mem.pages) (hMax : endPos ≤ maxDcertBytes) :
    ∀ (rem fuel cnt p tmp : Nat),
      p ≤ endPos → endPos - p ≤ rem → rem + 7 ≤ fuel → cnt < u32Mod →
      match skipCtorsLoop (memByte mem) endPos rem cnt p with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipCtorsLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some q =>
        ∃ tmp', execInstrs dMod fuel
          { stack := [], locals := [.i32 p, .i32 endPos, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
          [.loop .empty skipCtorsLoopBody] =
          .branch 0 { stack := [], locals := [.i32 q, .i32 endPos, .i32 tag, .i32 0, .i32 tmp'], mem := mem }
  | _, 0, _, _, _, _, _, hFuel, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, 0, p, tmp, _, _, _, _ => by
    cases rem <;> (
      unfold skipCtorsLoop
      refine ⟨tmp, ?_⟩
      rw [execLoopUnroll]
      let ls : List WVal := [.i32 p, .i32 endPos, .i32 tag, .i32 0, .i32 tmp]
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 3, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc]); exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, cnt + 1, p, tmp, hLe, hRem, _, hCntLt => by
    have hEq : p = endPos := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold skipCtorsLoop
    let ls : List WVal := [.i32 p, .i32 p, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 3, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hU32 := execWSkipU32 dMod fuel 0 1 p p [] ls [.i32 (p + 4), .i32 p, .i32 tag, .i32 (cnt + 1), .i32 tmp] mem rfl rfl rfl (Nat.le_refl p) hMax
    rw [Nat.sub_self] at hU32
    refine ⟨ls, ?_⟩
    rw [execLoopUnroll]
    have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
        .ret { stack := [.i32 0], locals := ls, mem := mem } := by
      unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeqRet hU32]
    rw [hRet]
  | rem + 1, fuel + 1, cnt + 1, p, tmp, hLe, hRem, hFuel, hCntLt => by
    unfold skipCtorsLoop
    let ls : List WVal := [.i32 p, .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hELt := natLtU32OfLe32768 hMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 3, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (cnt + 1) [] ls mem hCntLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    let ls1 : List WVal := [.i32 (p + 4), .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 tmp]
    have hU32 := execWSkipU32 dMod fuel 0 1 p endPos [] ls ls1 mem rfl rfl rfl hLe hMax
    cases h4 : Nat.ble 4 (endPos - p) with
    | false =>
      rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
      refine ⟨ls, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
          .ret { stack := [.i32 0], locals := ls, mem := mem } := by
        unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeqRet hU32]
      rw [hRet]
    | true =>
      rw [h4] at hU32; dsimp only [cond] at hU32 ⊢
      have hP4 : p + 4 ≤ endPos := natAddLeOfSubLe hLe ((natBleTrueIff 4 _).mp h4)
      have hP4Lt := natLtU32OfLe32768 (Nat.le_trans hP4 hMax)
      have hFuel' : rem + 7 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      have hSub4 : endPos - (p + 4) ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans (natSubLtSubLeft (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) hP4) hRem)
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
      | succ f =>
        have hCallS := execCallSkipStr mem (f + 1) (p + 4) endPos [] ls1 hP hP4Lt hELt (Nat.le_trans (Nat.add_le_add hSub4 (natBleTrueIff 2 7 |>.mp rfl)) hFuel')
        cases hS : skipStrOracle (memByte mem) (p + 4) endPos with
        | none =>
          rw [hS] at hCallS; dsimp only
          let ls2 : List WVal := [.i32 (p + 4), .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 0]
          have hAdvS := execWCallAdvance dMod f 0 0 1 4 (p + 4) endPos [] ls1 ls2 ls2 mem none rfl rfl hCallS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          refine ⟨ls2, ?_⟩
          rw [execLoopUnroll]
          have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
              .ret { stack := [.i32 0], locals := ls2, mem := mem } := by
            unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeq hU32, execSeqRet hAdvS]
          rw [hRet]
        | some p1 =>
          rw [hS] at hCallS; dsimp only
          have ⟨hLo1, hHi1⟩ := skipStrOracleProgress hS
          have hP11Lt : p1 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi1 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hHi1 hMax)
          let ls2T : List WVal := [.i32 (p + 4), .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 (p1 + 1)]
          let ls2 : List WVal := [.i32 p1, .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 (p1 + 1)]
          have hAdvS := execWCallAdvance dMod f 0 0 1 4 (p + 4) endPos [] ls1 ls2T ls2 mem (some p1) rfl rfl hCallS rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP11Lt)
          have hSubP1 : endPos - p1 ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_add_right (p + 4) 4) hLo1)) hSub4
          have hCallT := execCallSkipTerm mem (f + 1) p1 endPos [] ls2 hP hP1Lt hELt (Nat.le_trans (Nat.add_le_add hSubP1 (natBleTrueIff 6 7 |>.mp rfl)) hFuel')
          cases hTm : skipTermOracle (memByte mem) p1 endPos with
          | none =>
            rw [hTm] at hCallT; dsimp only
            let ls3 : List WVal := [.i32 p1, .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 0]
            have hAdvT := execWCallAdvance dMod f 5 0 1 4 p1 endPos [] ls2 ls3 ls3 mem none rfl rfl hCallT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            refine ⟨ls3, ?_⟩
            rw [execLoopUnroll]
            have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
                .ret { stack := [.i32 0], locals := ls3, mem := mem } := by
              unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc]); rw [execSeq hNotDone, execSeq hU32, execSeq hAdvS, execSeqRet hAdvT]
            rw [hRet]
          | some p2 =>
            rw [hTm] at hCallT; dsimp only
            have ⟨hLo2, hHi2⟩ := skipTermOracleProgress hTm
            have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi2 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
            let ls3T : List WVal := [.i32 p1, .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 (p2 + 1)]
            let ls3 : List WVal := [.i32 p2, .i32 endPos, .i32 tag, .i32 (cnt + 1), .i32 (p2 + 1)]
            let ls4 : List WVal := [.i32 p2, .i32 endPos, .i32 tag, .i32 cnt, .i32 (p2 + 1)]
            have hAdvT := execWCallAdvance dMod f 5 0 1 4 p1 endPos [] ls2 ls3T ls3 mem (some p2) rfl rfl hCallT rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
            have hBodyBr : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } skipCtorsLoopBody =
                .branch 0 { stack := [], locals := ls4, mem := mem } := by
              unfold skipCtorsLoopBody; (repeat rw [listAppendAssoc])
              rw [execSeq hNotDone, execSeq hU32, execSeq hAdvS, execSeq hAdvT]
              refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 3] _ _ (execLocalGet dMod (f + 1) 3 _ rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 1] _ _ (execI32Const dMod (f + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Sub] _ _ (execI32Sub dMod (f + 1) (cnt + 1) 1 [] ls3 mem hCntLt (Nat.le_add_left 1 cnt))) ?_; dsimp only
              rw [natAddSubCancelRight]
              refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localSet 3] _ _ (execLocalSet dMod (f + 1) 3 (.i32 cnt) [] ls3 ls4 mem rfl)) ?_; dsimp only
              exact execBr dMod (f + 1) 0 _
            have hSubP2 : endPos - p2 ≤ rem := Nat.le_trans (natSubLeSubLeft (Nat.le_trans (Nat.le_succ p1) hLo2)) hSubP1
            have ih := execSkipCtorsLoop mem endPos tag hP hMax rem (f + 1) cnt p2 (p2 + 1) hHi2 hSubP2 hFuel' (Nat.lt_trans (Nat.lt_succ_self cnt) hCntLt)
            cases hRec : skipCtorsLoop (memByte mem) endPos rem cnt p2 with
            | none =>
              rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
              refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
            | some q =>
              rw [hRec] at ih; have ⟨tmp', hIh⟩ := ih
              refine ⟨tmp', ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private def skipDeclIf4 : List WInstr :=
  [.localGet 2, .i32Const 4, .i32Eq, .ifElse .empty (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) []]

private def skipDeclIf5 : List WInstr :=
  [.localGet 2, .i32Const 5, .i32Eq, .ifElse .empty (wCallAdvance 0 0 1 4 ++ wRetSucc 0) []]

private def skipDeclIf1 : List WInstr :=
  [.localGet 2, .i32Const 1, .i32Eq,
   .ifElse .empty (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) []]

private def skipDeclIf2 : List WInstr :=
  [.localGet 2, .i32Const 2, .i32Eq,
   .ifElse .empty (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) []]

private theorem fnSkipDeclBodyEq :
    fnSkipDecl.body =
      wGuardRange 0 1 ++
      (wRetZeroIf [.localGet 0, .localGet 1, .i32GeU] ++
      ((wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 5, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) ++
      ([.localGet 0, .i32Const 1, .i32Add, .localSet 0] ++
      (wSkipU32 0 1 ++
      (wCallAdvance 0 0 1 4 ++
      (skipDeclIf4 ++
      (skipDeclIf5 ++
      (wSkipArity 0 1 ++
      (wSkipArity 0 1 ++
      (wCallAdvance 2 0 1 4 ++
      (skipDeclIf1 ++
      (skipDeclIf2 ++
      (wSkipArity 0 1 ++
      (wCheckRem 0 1 8 ++
      ([.localGet 0, .i32Const 8, .i32Add, .localSet 0] ++
      (wCallAdvance 0 0 1 4 ++
      (wCallAdvance 4 0 1 4 ++
      (wCallAdvance 5 0 1 4 ++
      (wReadArity 0 1 3 ++
      ([.block .empty [.loop .empty skipCtorsLoopBody]] ++ wRetSucc 0)))))))))))))))))))) := by
  rfl

private theorem skipBoolOracleEq {rd : Nat → Nat} {p endPos q : Nat}
    (h : skipBoolOracle rd p endPos = some q) : p + 1 = q := by
  unfold skipBoolOracle at h
  cases hLt : Nat.blt p endPos with
  | false => rw [hLt] at h; cases h
  | true =>
    rw [hLt] at h; dsimp only [cond] at h
    cases hB : Nat.ble (rd p) 1 with
    | false => rw [hB] at h; cases h
    | true => rw [hB] at h; dsimp only [cond] at h; injection h

private theorem skipArityOracleEq {rd : Nat → Nat} {p endPos q : Nat}
    (h : skipArityOracle rd p endPos = some q) : p + 4 = q := by
  unfold skipArityOracle at h
  cases h4 : Nat.ble 4 (endPos - p) with
  | false => rw [h4] at h; cases h
  | true =>
    rw [h4] at h; dsimp only [cond] at h
    cases hA : Nat.ble (readU32Oracle rd p) maxArityVal with
    | false => rw [hA] at h; cases h
    | true => rw [hA] at h; dsimp only [cond] at h; injection h

private theorem execSkipDeclEqSkip (fuel p endPos tag k cnt tmp : Nat) (mem : WMem) (tb : List WInstr)
    (hTagLt : tag < u32Mod) (hKLt : k < u32Mod) (hNe : tag ≠ k) :
    execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos, .i32 tag, .i32 cnt, .i32 tmp], mem := mem }
      [.localGet 2, .i32Const k, .i32Eq, .ifElse .empty tb []] =
      .normal { stack := [], locals := [.i32 p, .i32 endPos, .i32 tag, .i32 cnt, .i32 tmp], mem := mem } := by
  let ls : List WVal := [.i32 p, .i32 endPos, .i32 tag, .i32 cnt, .i32 tmp]
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const k] _ _ (execI32Const dMod fuel k _ hKLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel tag k [] ls mem hTagLt hKLt)) ?_; dsimp only
  rw [natEqFalseIff.mpr hNe]
  exact execIfElseEmptyNormal dMod fuel false [] ls mem _ _ _ (execInstrsNil dMod fuel _)

private theorem execSkipDeclEqRet (fuel p endPos k cnt tmp : Nat) (mem : WMem) (tb : List WInstr)
    (st' : WState) (hKLt : k < u32Mod)
    (hTb : execInstrs dMod fuel { stack := [], locals := [.i32 p, .i32 endPos, .i32 k, .i32 cnt, .i32 tmp], mem := mem } tb = .ret st') :
    execInstrs dMod fuel
      { stack := [], locals := [.i32 p, .i32 endPos, .i32 k, .i32 cnt, .i32 tmp], mem := mem }
      [.localGet 2, .i32Const k, .i32Eq, .ifElse .empty tb []] = .ret st' := by
  let ls : List WVal := [.i32 p, .i32 endPos, .i32 k, .i32 cnt, .i32 tmp]
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const k] _ _ (execI32Const dMod fuel k _ hKLt)) ?_; dsimp only
  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eq] _ _ (execI32Eq dMod fuel k k [] ls mem hKLt hKLt)) ?_; dsimp only
  rw [natEqRefl k]
  exact execIfElseEmptyRet dMod fuel true [] ls mem _ _ _ hTb

private theorem execFnSkipDeclBody (mem : WMem) (fuel pos endPos : Nat)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 7 ≤ fuel) :
    ∃ lsOut, execInstrs dMod fuel
      { stack := [], locals := [.i32 pos, .i32 endPos] ++ fnSkipDecl.locals.map wValDefault, mem := mem }
      fnSkipDecl.body =
      .ret { stack := [.i32 (optPosEncode (skipDeclOracle (memByte mem) pos endPos))], locals := lsOut, mem := mem } := by
  let ls0 : List WVal := [.i32 pos, .i32 endPos, .i32 0, .i32 0, .i32 0]
  have hLoc0 : [.i32 pos, .i32 endPos] ++ fnSkipDecl.locals.map wValDefault = ls0 := rfl
  rw [hLoc0, fnSkipDeclBodyEq]
  unfold skipDeclOracle
  have hG := execWGuardRange dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
  cases hRng : Nat.ble pos endPos && Nat.ble endPos maxDcertBytes with
  | false =>
    rw [hRng] at hG; dsimp only [cond, optPosEncode] at hG ⊢
    exact ⟨ls0, execSeqRet hG⟩
  | true =>
    rw [hRng] at hG; dsimp only [cond] at hG ⊢
    have hPe : pos ≤ endPos := (natBleTrueIff pos endPos).mp (boolAndTrueLeft hRng)
    have hMax : endPos ≤ maxDcertBytes := (natBleTrueIff endPos maxDcertBytes).mp (boolAndTrueRight hRng)
    have hGe := execGeRetZero dMod fuel 0 1 pos endPos [] ls0 mem rfl rfl hPosLt hEndLt
    cases hLt : Nat.blt pos endPos with
    | false =>
      rw [hLt] at hGe; dsimp only [cond, optPosEncode] at hGe ⊢
      exact ⟨ls0, by rw [execSeq hG, execSeqRet hGe]⟩
    | true =>
      rw [hLt] at hGe; dsimp only [cond] at hGe ⊢
      have hP0 : pos + 1 ≤ endPos := natBltTrueIff.mp hLt
      have hP0Lt := natLtU32OfLe32768 (Nat.le_trans hP0 hMax)
      let tag := memByte mem pos
      let ls1 : List WVal := [.i32 pos, .i32 endPos, .i32 tag, .i32 0, .i32 0]
      have hLoadT : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          (wLoadByteOff 0 0 ++ [.localTee 2, .i32Const 1, .i32LtU, .localGet 2, .i32Const 5, .i32GtU, .i32Or, .ifElse .empty [.i32Const 0, .ret] []]) =
          cond (Nat.ble 1 tag && Nat.ble tag 5)
            (.normal { stack := [], locals := ls1, mem := mem })
            (.ret { stack := [.i32 0], locals := ls1, mem := mem }) := by
        rw [execSeq (execWLoadByteOff dMod fuel 0 0 pos [] ls0 mem hP rfl hPosLt (lePageBytesOfMax (Nat.le_trans hPe hMax) (Nat.zero_le 32))), Nat.add_zero]
        refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 2] _ _ (execLocalTee dMod fuel 2 (.i32 tag) [] ls0 ls1 mem rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32LtU] _ _ (execI32LtU dMod fuel tag 1 [] ls1 mem (memByteLtU32 mem pos) (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 5] _ _ (execI32Const dMod fuel 5 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32GtU] _ _ (execI32GtU dMod fuel tag 5 _ ls1 mem (memByteLtU32 mem pos) (natBltTrueIff.mp rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Or] _ _ (execI32OrBool dMod fuel (Nat.blt tag 1) (Nat.blt 5 tag) [] ls1 mem)) ?_; dsimp only
        rw [execGuardRetI32Zero dMod fuel (Nat.blt tag 1 || Nat.blt 5 tag) [] ls1 mem]
        cases hLo : Nat.ble 1 tag with
        | false => rw [natBltTrueIff.mpr (natBleFalseLt hLo)]; rfl
        | true =>
          rw [natBltFalseIff.mpr ((natBleTrueIff 1 tag).mp hLo)]
          cases hHi : Nat.ble tag 5 with
          | false => rw [natBltTrueIff.mpr (natBleFalseLt hHi)]; rfl
          | true => rw [natBltFalseIff.mpr ((natBleTrueIff tag 5).mp hHi)]; rfl
      cases hTg : Nat.ble 1 tag && Nat.ble tag 5 with
      | false =>
        rw [hTg] at hLoadT; dsimp only [cond, optPosEncode] at hLoadT ⊢
        exact ⟨ls1, by rw [execSeq hG, execSeq hGe, execSeqRet hLoadT]⟩
      | true =>
        rw [hTg] at hLoadT; dsimp only [cond] at hLoadT ⊢
        let ls2 : List WVal := [.i32 (pos + 1), .i32 endPos, .i32 tag, .i32 0, .i32 0]
        have hInc : execInstrs dMod fuel { stack := [], locals := ls1, mem := mem }
            [.localGet 0, .i32Const 1, .i32Add, .localSet 0] = .normal { stack := [], locals := ls2, mem := mem } := by
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel pos 1 [] ls1 mem hPosLt (natBltTrueIff.mp rfl) hP0Lt)) ?_; dsimp only
          exact execLocalSet dMod fuel 0 (.i32 (pos + 1)) [] ls1 ls2 mem rfl
        let ls3 : List WVal := [.i32 (pos + 1 + 4), .i32 endPos, .i32 tag, .i32 0, .i32 0]
        have hId := execWSkipU32 dMod fuel 0 1 (pos + 1) endPos [] ls2 ls3 mem rfl rfl rfl hP0 hMax
        cases h4 : Nat.ble 4 (endPos - (pos + 1)) with
        | false =>
          rw [h4] at hId; dsimp only [cond, optPosEncode] at hId ⊢
          exact ⟨ls2, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeqRet hId]⟩
        | true =>
          rw [h4] at hId; dsimp only [cond] at hId ⊢
          have hP5 : pos + 1 + 4 ≤ endPos := natAddLeOfSubLe hP0 ((natBleTrueIff 4 _).mp h4)
          have hP5Lt := natLtU32OfLe32768 (Nat.le_trans hP5 hMax)
          cases fuel with
          | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
          | succ f =>
            have hFuelOf : ∀ q, pos ≤ q → ∀ c, c ≤ 7 → endPos - q + c ≤ f + 1 := fun q hq c hc =>
              Nat.le_trans (Nat.add_le_add (natSubLeSubLeft hq) hc) hFuel
            have hCallNm := execCallSkipStr mem (f + 1) (pos + 1 + 4) endPos [] ls3 hP hP5Lt hEndLt (hFuelOf _ (Nat.le_add_right pos 5) 2 (natBleTrueIff 2 7 |>.mp rfl))
            cases hNm : skipStrOracle (memByte mem) (pos + 1 + 4) endPos with
            | none =>
              rw [hNm] at hCallNm; dsimp only [optPosEncode]
              let ls4 : List WVal := [.i32 (pos + 1 + 4), .i32 endPos, .i32 tag, .i32 0, .i32 0]
              have hAdvNm := execWCallAdvance dMod f 0 0 1 4 (pos + 1 + 4) endPos [] ls3 ls4 ls4 mem none rfl rfl hCallNm rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
              exact ⟨ls4, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeqRet hAdvNm]⟩
            | some p1 =>
              rw [hNm] at hCallNm; dsimp only
              have ⟨hLo1, hHi1⟩ := skipStrOracleProgress hNm
              have hPosP1 : pos ≤ p1 := Nat.le_trans (Nat.le_add_right pos 9) hLo1
              have hP11Lt : p1 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi1 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
              have hP1Lt := natLtU32OfLe32768 (Nat.le_trans hHi1 hMax)
              let ls4T : List WVal := [.i32 (pos + 1 + 4), .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)]
              let ls4 : List WVal := [.i32 p1, .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)]
              have hAdvNm := execWCallAdvance dMod f 0 0 1 4 (pos + 1 + 4) endPos [] ls3 ls4T ls4 mem (some p1) rfl rfl hCallNm rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP11Lt)
              -- Helper for common prefix of tags 1, 2, 3
              have hTag123 : tag ≠ 4 → tag ≠ 5 →
                  match skipArityOracle (memByte mem) p1 endPos with
                  | none =>
                    ∃ lsO, execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                      (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++
                       (skipDeclIf1 ++ (skipDeclIf2 ++ (wSkipArity 0 1 ++ (wCheckRem 0 1 8 ++
                       ([.localGet 0, .i32Const 8, .i32Add, .localSet 0] ++ (wCallAdvance 0 0 1 4 ++
                        (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wReadArity 0 1 3 ++
                         ([.block .empty [.loop .empty skipCtorsLoopBody]] ++ wRetSucc 0))))))))))))))) =
                      .ret { stack := [.i32 0], locals := lsO, mem := mem }
                  | some p2 =>
                    match skipArityOracle (memByte mem) p2 endPos with
                    | none =>
                      ∃ lsO, execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                        (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++
                         (skipDeclIf1 ++ (skipDeclIf2 ++ (wSkipArity 0 1 ++ (wCheckRem 0 1 8 ++
                         ([.localGet 0, .i32Const 8, .i32Add, .localSet 0] ++ (wCallAdvance 0 0 1 4 ++
                          (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wReadArity 0 1 3 ++
                           ([.block .empty [.loop .empty skipCtorsLoopBody]] ++ wRetSucc 0))))))))))))))) =
                        .ret { stack := [.i32 0], locals := lsO, mem := mem }
                    | some p3 =>
                      match skipTaintOracle (memByte mem) p3 endPos with
                      | none =>
                        ∃ lsO, execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                          (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++
                           (skipDeclIf1 ++ (skipDeclIf2 ++ (wSkipArity 0 1 ++ (wCheckRem 0 1 8 ++
                           ([.localGet 0, .i32Const 8, .i32Add, .localSet 0] ++ (wCallAdvance 0 0 1 4 ++
                            (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wReadArity 0 1 3 ++
                             ([.block .empty [.loop .empty skipCtorsLoopBody]] ++ wRetSucc 0))))))))))))))) =
                          .ret { stack := [.i32 0], locals := lsO, mem := mem }
                      | some p4 =>
                        execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                          (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) =
                          .normal { stack := [], locals := [.i32 p4, .i32 endPos, .i32 tag, .i32 0, .i32 (p4 + 1)], mem := mem } := by
                intro hNe4 hNe5
                have hSk4 := execSkipDeclEqSkip (f + 1) p1 endPos tag 4 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) (memByteLtU32 mem pos) (natBltTrueIff.mp rfl) hNe4
                have hSk5 := execSkipDeclEqSkip (f + 1) p1 endPos tag 5 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wRetSucc 0) (memByteLtU32 mem pos) (natBltTrueIff.mp rfl) hNe5
                let lsA1 : List WVal := [.i32 (p1 + 4), .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)]
                have hA1 := execWSkipArity dMod (f + 1) 0 1 p1 endPos [] ls4 lsA1 mem hP rfl rfl rfl hHi1 hMax
                cases hO1 : skipArityOracle (memByte mem) p1 endPos with
                | none =>
                  rw [hO1] at hA1; dsimp only
                  exact ⟨ls4, by dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hSk4, execSeq hSk5, execSeqRet hA1]⟩
                | some p2 =>
                  rw [hO1] at hA1; dsimp only
                  have hEq2 := skipArityOracleEq hO1
                  have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hO1
                  have hPosP2 : pos ≤ p2 := Nat.le_trans hPosP1 (hEq2 ▸ Nat.le_add_right p1 4)
                  let lsA2 : List WVal := [.i32 (p2 + 4), .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)]
                  have hA2 := execWSkipArity dMod (f + 1) 0 1 p2 endPos [] [.i32 p2, .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)] lsA2 mem hP rfl rfl rfl hHi2 hMax
                  have hLsA1Eq : lsA1 = [.i32 p2, .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)] := by dsimp only [lsA1]; rw [hEq2]
                  rw [hLsA1Eq] at hA1
                  cases hO2 : skipArityOracle (memByte mem) p2 endPos with
                  | none =>
                    rw [hO2] at hA2; dsimp only
                    exact ⟨[.i32 p2, .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)], by dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hSk4, execSeq hSk5, execSeq hA1, execSeqRet hA2]⟩
                  | some p3 =>
                    rw [hO2] at hA2; dsimp only
                    have hEq3 := skipArityOracleEq hO2
                    have ⟨_, hHi3⟩ := skipArityOracleProgress hHi2 hO2
                    have hPosP3 : pos ≤ p3 := Nat.le_trans hPosP2 (hEq3 ▸ Nat.le_add_right p2 4)
                    have hP3Lt := natLtU32OfLe32768 (Nat.le_trans hHi3 hMax)
                    let lsA2' : List WVal := [.i32 p3, .i32 endPos, .i32 tag, .i32 0, .i32 (p1 + 1)]
                    have hLsA2Eq : lsA2 = lsA2' := by dsimp only [lsA2, lsA2']; rw [hEq3]
                    rw [hLsA2Eq] at hA2
                    have hCallEf := execCallSkipTaint mem (f + 1) p3 endPos [] lsA2' hP hP3Lt hEndLt (hFuelOf p3 hPosP3 3 (natBleTrueIff 3 7 |>.mp rfl))
                    cases hEf : skipTaintOracle (memByte mem) p3 endPos with
                    | none =>
                      rw [hEf] at hCallEf; dsimp only
                      let lsEfN : List WVal := [.i32 p3, .i32 endPos, .i32 tag, .i32 0, .i32 0]
                      have hAdvEf := execWCallAdvance dMod f 2 0 1 4 p3 endPos [] lsA2' lsEfN lsEfN mem none rfl rfl hCallEf rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                      exact ⟨lsEfN, by dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hSk4, execSeq hSk5, execSeq hA1, execSeq hA2]; exact execSeqRet hAdvEf⟩
                    | some p4 =>
                      rw [hEf] at hCallEf; dsimp only
                      have ⟨_, hHi4⟩ := skipTaintOracleProgress hEf
                      have hP41Lt : p4 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi4 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                      let lsEfT : List WVal := [.i32 p3, .i32 endPos, .i32 tag, .i32 0, .i32 (p4 + 1)]
                      let lsEf : List WVal := [.i32 p4, .i32 endPos, .i32 tag, .i32 0, .i32 (p4 + 1)]
                      have hAdvEf := execWCallAdvance dMod f 2 0 1 4 p3 endPos [] lsA2' lsEfT lsEf mem (some p4) rfl rfl hCallEf rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP41Lt)
                      dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hSk4, execSeq hSk5, execSeq hA1, execSeq hA2]; exact hAdvEf
              -- Helper for common tail `skipConstraints -> skipTerm -> skipTerm -> wRetSucc 0` (used by tag 1 & tag 2)
              have hTailCT2 : ∀ (pStart tagV tmpV : Nat), pos ≤ pStart → pStart ≤ endPos →
                  ∃ lsO, execInstrs dMod (f + 1)
                    { stack := [], locals := [.i32 pStart, .i32 endPos, .i32 tagV, .i32 0, .i32 tmpV], mem := mem }
                    (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ wRetSucc 0))) =
                    .ret { stack := [.i32 (optPosEncode
                      (match skipConstraintsOracle (memByte mem) pStart endPos with
                       | none => none
                       | some pa =>
                         match skipTermOracle (memByte mem) pa endPos with
                         | none => none
                         | some pb => skipTermOracle (memByte mem) pb endPos))], locals := lsO, mem := mem } := by
                intro pStart tagV tmpV hPosS hHiS
                let lsS : List WVal := [.i32 pStart, .i32 endPos, .i32 tagV, .i32 0, .i32 tmpV]
                have hPSLt := natLtU32OfLe32768 (Nat.le_trans hHiS hMax)
                have hCallC := execCallSkipConstraints mem (f + 1) pStart endPos [] lsS hP hPSLt hEndLt (hFuelOf pStart hPosS 3 (natBleTrueIff 3 7 |>.mp rfl))
                cases hCs : skipConstraintsOracle (memByte mem) pStart endPos with
                | none =>
                  rw [hCs] at hCallC; dsimp only [optPosEncode]
                  let lsC0 : List WVal := [.i32 pStart, .i32 endPos, .i32 tagV, .i32 0, .i32 0]
                  have hAdvC := execWCallAdvance dMod f 4 0 1 4 pStart endPos [] lsS lsC0 lsC0 mem none rfl rfl hCallC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                  exact ⟨lsC0, execSeqRet hAdvC⟩
                | some pa =>
                  rw [hCs] at hCallC; dsimp only
                  have ⟨hLoA, hHiA⟩ := skipConstraintsOracleProgress hCs
                  have hPosA : pos ≤ pa := Nat.le_trans hPosS (Nat.le_trans (Nat.le_add_right pStart 4) hLoA)
                  have hPa1Lt : pa + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHiA hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                  have hPaLt := natLtU32OfLe32768 (Nat.le_trans hHiA hMax)
                  let lsAT : List WVal := [.i32 pStart, .i32 endPos, .i32 tagV, .i32 0, .i32 (pa + 1)]
                  let lsA : List WVal := [.i32 pa, .i32 endPos, .i32 tagV, .i32 0, .i32 (pa + 1)]
                  have hAdvC := execWCallAdvance dMod f 4 0 1 4 pStart endPos [] lsS lsAT lsA mem (some pa) rfl rfl hCallC rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hPa1Lt)
                  have hCallT1 := execCallSkipTerm mem (f + 1) pa endPos [] lsA hP hPaLt hEndLt (hFuelOf pa hPosA 6 (natBleTrueIff 6 7 |>.mp rfl))
                  cases hT1 : skipTermOracle (memByte mem) pa endPos with
                  | none =>
                    rw [hT1] at hCallT1; dsimp only [optPosEncode]
                    let lsB0 : List WVal := [.i32 pa, .i32 endPos, .i32 tagV, .i32 0, .i32 0]
                    have hAdvT1 := execWCallAdvance dMod f 5 0 1 4 pa endPos [] lsA lsB0 lsB0 mem none rfl rfl hCallT1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                    exact ⟨lsB0, by rw [execSeq hAdvC, execSeqRet hAdvT1]⟩
                  | some pb =>
                    rw [hT1] at hCallT1; dsimp only
                    have ⟨hLoB, hHiB⟩ := skipTermOracleProgress hT1
                    have hPosB : pos ≤ pb := Nat.le_trans hPosA (Nat.le_trans (Nat.le_succ pa) hLoB)
                    have hPb1Lt : pb + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHiB hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                    have hPbLt := natLtU32OfLe32768 (Nat.le_trans hHiB hMax)
                    let lsBT : List WVal := [.i32 pa, .i32 endPos, .i32 tagV, .i32 0, .i32 (pb + 1)]
                    let lsB : List WVal := [.i32 pb, .i32 endPos, .i32 tagV, .i32 0, .i32 (pb + 1)]
                    have hAdvT1 := execWCallAdvance dMod f 5 0 1 4 pa endPos [] lsA lsBT lsB mem (some pb) rfl rfl hCallT1 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hPb1Lt)
                    have hCallT2 := execCallSkipTerm mem (f + 1) pb endPos [] lsB hP hPbLt hEndLt (hFuelOf pb hPosB 6 (natBleTrueIff 6 7 |>.mp rfl))
                    cases hT2 : skipTermOracle (memByte mem) pb endPos with
                    | none =>
                      rw [hT2] at hCallT2; dsimp only [optPosEncode]
                      let lsC0 : List WVal := [.i32 pb, .i32 endPos, .i32 tagV, .i32 0, .i32 0]
                      have hAdvT2 := execWCallAdvance dMod f 5 0 1 4 pb endPos [] lsB lsC0 lsC0 mem none rfl rfl hCallT2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                      exact ⟨lsC0, by rw [execSeq hAdvC, execSeq hAdvT1, execSeqRet hAdvT2]⟩
                    | some pc =>
                      rw [hT2] at hCallT2; dsimp only [optPosEncode]
                      have ⟨_, hHiC⟩ := skipTermOracleProgress hT2
                      have hPc1Lt : pc + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHiC hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                      let lsCT : List WVal := [.i32 pb, .i32 endPos, .i32 tagV, .i32 0, .i32 (pc + 1)]
                      let lsC : List WVal := [.i32 pc, .i32 endPos, .i32 tagV, .i32 0, .i32 (pc + 1)]
                      have hAdvT2 := execWCallAdvance dMod f 5 0 1 4 pb endPos [] lsB lsCT lsC mem (some pc) rfl rfl hCallT2 rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hPc1Lt)
                      refine ⟨lsC, ?_⟩
                      rw [execSeq hAdvC, execSeq hAdvT1, execSeq hAdvT2]
                      exact execWRetSucc dMod (f + 1) 0 pc [] lsC mem rfl hPc1Lt
              cases hT : memByte mem pos with
              | zero => dsimp only [tag] at hTg; rw [hT] at hTg; cases hTg
              | succ t1 => cases t1 with
                | zero =>
                  -- tag == 1 (Def)
                  have hPre := hTag123 (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl) (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl)
                  cases hO1 : skipArityOracle (memByte mem) p1 endPos with
                  | none =>
                    rw [hO1] at hPre; dsimp only [optPosEncode] at hPre ⊢
                    have ⟨lsO, hP⟩ := hPre
                    exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                  | some p2 =>
                    rw [hO1] at hPre; dsimp only at hPre ⊢
                    cases hO2 : skipArityOracle (memByte mem) p2 endPos with
                    | none =>
                      rw [hO2] at hPre; dsimp only [optPosEncode] at hPre ⊢
                      have ⟨lsO, hP⟩ := hPre
                      exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                    | some p3 =>
                      rw [hO2] at hPre; dsimp only at hPre ⊢
                      cases hEf : skipTaintOracle (memByte mem) p3 endPos with
                      | none =>
                        rw [hEf] at hPre; dsimp only [optPosEncode] at hPre ⊢
                        have ⟨lsO, hP⟩ := hPre
                        exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                      | some p4 =>
                        rw [hEf] at hPre; dsimp only at hPre ⊢
                        have hEq2 := skipArityOracleEq hO1
                        have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hO1
                        have hEq3 := skipArityOracleEq hO2
                        have ⟨_, _⟩ := skipArityOracleProgress hHi2 hO2
                        have ⟨hLo4, hHi4⟩ := skipTaintOracleProgress hEf
                        have hPosP4 : pos ≤ p4 := Nat.le_trans hPosP1 (Nat.le_trans (hEq2 ▸ Nat.le_add_right p1 4) (Nat.le_trans (hEq3 ▸ Nat.le_add_right p2 4) (Nat.le_trans (Nat.le_add_right p3 9) hLo4)))
                        let lsP4 : List WVal := [.i32 p4, .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)]
                        have hPre' : execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                            (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) =
                            .normal { stack := [], locals := lsP4, mem := mem } := by dsimp only [lsP4, tag] at hPre ⊢; rw [hT] at hPre; exact hPre
                        have hB1 := execWSkipBool dMod (f + 1) 0 1 p4 endPos [] lsP4 [.i32 (p4 + 1), .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)] mem hP rfl rfl rfl hHi4 hMax
                        have hIf1Eq : (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) =
                            wSkipBool 0 1 ++ (wSkipBool 0 1 ++ (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ wRetSucc 0)))) := by
                          (repeat rw [listAppendAssoc])
                        have hBodySplit : ∀ (tail : List WInstr),
                            (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++ tail))))) =
                            (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) ++ tail :=
                          fun _ => by (repeat rw [listAppendAssoc])
                        cases hOB1 : skipBoolOracle (memByte mem) p4 endPos with
                        | none =>
                          rw [hOB1] at hB1; dsimp only [optPosEncode]
                          have hIf1 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf1 =
                              .ret { stack := [.i32 0], locals := lsP4, mem := mem } :=
                            execSkipDeclEqRet (f + 1) p4 endPos 1 0 (p4 + 1) mem (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf1Eq]; exact execSeqRet hB1)
                          refine ⟨lsP4, ?_⟩
                          rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                          rw [hBodySplit, execSeq hPre']; exact execSeqRet hIf1
                        | some p5 =>
                          rw [hOB1] at hB1; dsimp only
                          have hEq5 := skipBoolOracleEq hOB1
                          have ⟨_, hHi5⟩ := skipBoolOracleProgress hOB1
                          let lsP5 : List WVal := [.i32 p5, .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)]
                          rw [show ([.i32 (p4 + 1), .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)] : List WVal) = lsP5 by dsimp only [lsP5]; rw [hEq5]] at hB1
                          have hB2 := execWSkipBool dMod (f + 1) 0 1 p5 endPos [] lsP5 [.i32 (p5 + 1), .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)] mem hP rfl rfl rfl hHi5 hMax
                          cases hOB2 : skipBoolOracle (memByte mem) p5 endPos with
                          | none =>
                            rw [hOB2] at hB2; dsimp only [optPosEncode]
                            have hIf1 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf1 =
                                .ret { stack := [.i32 0], locals := lsP5, mem := mem } :=
                              execSkipDeclEqRet (f + 1) p4 endPos 1 0 (p4 + 1) mem (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf1Eq, execSeq hB1]; exact execSeqRet hB2)
                            refine ⟨lsP5, ?_⟩
                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                            rw [hBodySplit, execSeq hPre']; exact execSeqRet hIf1
                          | some p6 =>
                            rw [hOB2] at hB2; dsimp only
                            have hEq6 := skipBoolOracleEq hOB2
                            have ⟨_, hHi6⟩ := skipBoolOracleProgress hOB2
                            let lsP6 : List WVal := [.i32 p6, .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)]
                            rw [show ([.i32 (p5 + 1), .i32 endPos, .i32 1, .i32 0, .i32 (p4 + 1)] : List WVal) = lsP6 by dsimp only [lsP6]; rw [hEq6]] at hB2
                            have hPosP6 : pos ≤ p6 := Nat.le_trans hPosP4 (Nat.le_trans (hEq5 ▸ Nat.le_add_right p4 1) (hEq6 ▸ Nat.le_add_right p5 1))
                            have ⟨lsO, hTail⟩ := hTailCT2 p6 1 (p4 + 1) hPosP6 hHi6
                            have hIf1 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf1 =
                                .ret { stack := [.i32 (optPosEncode _)], locals := lsO, mem := mem } :=
                              execSkipDeclEqRet (f + 1) p4 endPos 1 0 (p4 + 1) mem (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf1Eq, execSeq hB1, execSeq hB2]; exact hTail)
                            refine ⟨lsO, ?_⟩
                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                            rw [hBodySplit, execSeq hPre']; exact execSeqRet hIf1
                | succ t2 => cases t2 with
                  | zero =>
                    -- tag == 2 (Theorem)
                    have hPre := hTag123 (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl) (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl)
                    cases hO1 : skipArityOracle (memByte mem) p1 endPos with
                    | none =>
                      rw [hO1] at hPre; dsimp only [optPosEncode] at hPre ⊢
                      have ⟨lsO, hP⟩ := hPre
                      exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                    | some p2 =>
                      rw [hO1] at hPre; dsimp only at hPre ⊢
                      cases hO2 : skipArityOracle (memByte mem) p2 endPos with
                      | none =>
                        rw [hO2] at hPre; dsimp only [optPosEncode] at hPre ⊢
                        have ⟨lsO, hP⟩ := hPre
                        exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                      | some p3 =>
                        rw [hO2] at hPre; dsimp only at hPre ⊢
                        cases hEf : skipTaintOracle (memByte mem) p3 endPos with
                        | none =>
                          rw [hEf] at hPre; dsimp only [optPosEncode] at hPre ⊢
                          have ⟨lsO, hP⟩ := hPre
                          exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                        | some p4 =>
                          rw [hEf] at hPre; dsimp only at hPre ⊢
                          have hEq2 := skipArityOracleEq hO1
                          have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hO1
                          have hEq3 := skipArityOracleEq hO2
                          have ⟨_, _⟩ := skipArityOracleProgress hHi2 hO2
                          have ⟨hLo4, hHi4⟩ := skipTaintOracleProgress hEf
                          have hPosP4 : pos ≤ p4 := Nat.le_trans hPosP1 (Nat.le_trans (hEq2 ▸ Nat.le_add_right p1 4) (Nat.le_trans (hEq3 ▸ Nat.le_add_right p2 4) (Nat.le_trans (Nat.le_add_right p3 9) hLo4)))
                          let lsP4 : List WVal := [.i32 p4, .i32 endPos, .i32 2, .i32 0, .i32 (p4 + 1)]
                          have hPre' : execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                              (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) =
                              .normal { stack := [], locals := lsP4, mem := mem } := by dsimp only [lsP4, tag] at hPre ⊢; rw [hT] at hPre; exact hPre
                          have hSk1 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf1 =
                              .normal { stack := [], locals := lsP4, mem := mem } :=
                            execSkipDeclEqSkip (f + 1) p4 endPos 2 1 0 (p4 + 1) mem (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natNeOfBoolFalse rfl)
                          have hB1 := execWSkipBool dMod (f + 1) 0 1 p4 endPos [] lsP4 [.i32 (p4 + 1), .i32 endPos, .i32 2, .i32 0, .i32 (p4 + 1)] mem hP rfl rfl rfl hHi4 hMax
                          have hIf2Eq : (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) =
                              wSkipBool 0 1 ++ (wCallAdvance 4 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ (wCallAdvance 5 0 1 4 ++ wRetSucc 0))) := by
                            (repeat rw [listAppendAssoc])
                          have hBodySplit : ∀ (tail : List WInstr),
                              (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++ tail))))) =
                              (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) ++ tail :=
                            fun _ => by (repeat rw [listAppendAssoc])
                          cases hOB1 : skipBoolOracle (memByte mem) p4 endPos with
                          | none =>
                            rw [hOB1] at hB1; dsimp only [optPosEncode]
                            have hIf2 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf2 =
                                .ret { stack := [.i32 0], locals := lsP4, mem := mem } :=
                              execSkipDeclEqRet (f + 1) p4 endPos 2 0 (p4 + 1) mem (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf2Eq]; exact execSeqRet hB1)
                            refine ⟨lsP4, ?_⟩
                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                            rw [hBodySplit, execSeq hPre', execSeq hSk1]; exact execSeqRet hIf2
                          | some p5 =>
                            rw [hOB1] at hB1; dsimp only
                            have hEq5 := skipBoolOracleEq hOB1
                            have ⟨_, hHi5⟩ := skipBoolOracleProgress hOB1
                            let lsP5 : List WVal := [.i32 p5, .i32 endPos, .i32 2, .i32 0, .i32 (p4 + 1)]
                            rw [show ([.i32 (p4 + 1), .i32 endPos, .i32 2, .i32 0, .i32 (p4 + 1)] : List WVal) = lsP5 by dsimp only [lsP5]; rw [hEq5]] at hB1
                            have hPosP5 : pos ≤ p5 := Nat.le_trans hPosP4 (hEq5 ▸ Nat.le_add_right p4 1)
                            have ⟨lsO, hTail⟩ := hTailCT2 p5 2 (p4 + 1) hPosP5 hHi5
                            have hIf2 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf2 =
                                .ret { stack := [.i32 (optPosEncode _)], locals := lsO, mem := mem } :=
                              execSkipDeclEqRet (f + 1) p4 endPos 2 0 (p4 + 1) mem (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf2Eq, execSeq hB1]; exact hTail)
                            refine ⟨lsO, ?_⟩
                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                            rw [hBodySplit, execSeq hPre', execSeq hSk1]; exact execSeqRet hIf2
                  | succ t3 => cases t3 with
                    | zero =>
                      -- tag == 3 (Inductive)
                      have hPre := hTag123 (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl) (by dsimp only [tag]; rw [hT]; exact natNeOfBoolFalse rfl)
                      cases hO1 : skipArityOracle (memByte mem) p1 endPos with
                      | none =>
                        rw [hO1] at hPre; dsimp only [optPosEncode] at hPre ⊢
                        have ⟨lsO, hP⟩ := hPre
                        exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                      | some p2 =>
                        rw [hO1] at hPre; dsimp only at hPre ⊢
                        cases hO2 : skipArityOracle (memByte mem) p2 endPos with
                        | none =>
                          rw [hO2] at hPre; dsimp only [optPosEncode] at hPre ⊢
                          have ⟨lsO, hP⟩ := hPre
                          exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                        | some p3 =>
                          rw [hO2] at hPre; dsimp only at hPre ⊢
                          cases hEf : skipTaintOracle (memByte mem) p3 endPos with
                          | none =>
                            rw [hEf] at hPre; dsimp only [optPosEncode] at hPre ⊢
                            have ⟨lsO, hP⟩ := hPre
                            exact ⟨lsO, by rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]; exact hP⟩
                          | some p4 =>
                            rw [hEf] at hPre; dsimp only at hPre ⊢
                            have hEq2 := skipArityOracleEq hO1
                            have ⟨_, hHi2⟩ := skipArityOracleProgress hHi1 hO1
                            have hEq3 := skipArityOracleEq hO2
                            have ⟨_, _⟩ := skipArityOracleProgress hHi2 hO2
                            have ⟨hLo4, hHi4⟩ := skipTaintOracleProgress hEf
                            have hPosP4 : pos ≤ p4 := Nat.le_trans hPosP1 (Nat.le_trans (hEq2 ▸ Nat.le_add_right p1 4) (Nat.le_trans (hEq3 ▸ Nat.le_add_right p2 4) (Nat.le_trans (Nat.le_add_right p3 9) hLo4)))
                            let lsP4 : List WVal := [.i32 p4, .i32 endPos, .i32 3, .i32 0, .i32 (p4 + 1)]
                            have hPre' : execInstrs dMod (f + 1) { stack := [], locals := ls4, mem := mem }
                                (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) =
                                .normal { stack := [], locals := lsP4, mem := mem } := by dsimp only [lsP4, tag] at hPre ⊢; rw [hT] at hPre; exact hPre
                            have hSk1 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf1 =
                                .normal { stack := [], locals := lsP4, mem := mem } :=
                              execSkipDeclEqSkip (f + 1) p4 endPos 3 1 0 (p4 + 1) mem (wSkipBool 0 1 ++ wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natNeOfBoolFalse rfl)
                            have hSk2 : execInstrs dMod (f + 1) { stack := [], locals := lsP4, mem := mem } skipDeclIf2 =
                                .normal { stack := [], locals := lsP4, mem := mem } :=
                              execSkipDeclEqSkip (f + 1) p4 endPos 3 2 0 (p4 + 1) mem (wSkipBool 0 1 ++ wCallAdvance 4 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wCallAdvance 5 0 1 4 ++ wRetSucc 0) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natNeOfBoolFalse rfl)
                            have hBodySplit : ∀ (tail : List WInstr),
                                (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ (wCallAdvance 2 0 1 4 ++ tail))))) =
                                (skipDeclIf4 ++ (skipDeclIf5 ++ (wSkipArity 0 1 ++ (wSkipArity 0 1 ++ wCallAdvance 2 0 1 4)))) ++ tail :=
                              fun _ => by (repeat rw [listAppendAssoc])
                            have hA3 := execWSkipArity dMod (f + 1) 0 1 p4 endPos [] lsP4 [.i32 (p4 + 4), .i32 endPos, .i32 3, .i32 0, .i32 (p4 + 1)] mem hP rfl rfl rfl hHi4 hMax
                            cases hNp : skipArityOracle (memByte mem) p4 endPos with
                            | none =>
                              rw [hNp] at hA3; dsimp only [optPosEncode]
                              refine ⟨lsP4, ?_⟩
                              rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                              rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2]; exact execSeqRet hA3
                            | some p5 =>
                              rw [hNp] at hA3; dsimp only
                              have hEq5 := skipArityOracleEq hNp
                              have ⟨_, hHi5⟩ := skipArityOracleProgress hHi4 hNp
                              have hPosP5 : pos ≤ p5 := Nat.le_trans hPosP4 (hEq5 ▸ Nat.le_add_right p4 4)
                              have hP5Lt' := natLtU32OfLe32768 (Nat.le_trans hHi5 hMax)
                              let lsP5 : List WVal := [.i32 p5, .i32 endPos, .i32 3, .i32 0, .i32 (p4 + 1)]
                              rw [show ([.i32 (p4 + 4), .i32 endPos, .i32 3, .i32 0, .i32 (p4 + 1)] : List WVal) = lsP5 by dsimp only [lsP5]; rw [hEq5]] at hA3
                              have hCk8 := execWCheckRem dMod (f + 1) 0 1 8 p5 endPos [] lsP5 mem rfl rfl hHi5 hEndLt (natBltTrueIff.mp rfl)
                              cases h8 : Nat.ble 8 (endPos - p5) with
                              | false =>
                                rw [h8] at hCk8; dsimp only [cond, optPosEncode] at hCk8 ⊢
                                refine ⟨lsP5, ?_⟩
                                rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3]; exact execSeqRet hCk8
                              | true =>
                                rw [h8] at hCk8; dsimp only [cond] at hCk8 ⊢
                                have hP58 : p5 + 8 ≤ endPos := natAddLeOfSubLe hHi5 ((natBleTrueIff 8 _).mp h8)
                                have hP58Lt := natLtU32OfLe32768 (Nat.le_trans hP58 hMax)
                                let lsP58 : List WVal := [.i32 (p5 + 8), .i32 endPos, .i32 3, .i32 0, .i32 (p4 + 1)]
                                have hInc8 : execInstrs dMod (f + 1) { stack := [], locals := lsP5, mem := mem }
                                    [.localGet 0, .i32Const 8, .i32Add, .localSet 0] = .normal { stack := [], locals := lsP58, mem := mem } := by
                                  refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 0] _ _ (execLocalGet dMod (f + 1) 0 _ rfl)) ?_; dsimp only
                                  refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 8] _ _ (execI32Const dMod (f + 1) 8 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                                  refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Add] _ _ (execI32Add dMod (f + 1) p5 8 [] lsP5 mem hP5Lt' (natBltTrueIff.mp rfl) hP58Lt)) ?_; dsimp only
                                  exact execLocalSet dMod (f + 1) 0 (.i32 (p5 + 8)) [] lsP5 lsP58 mem rfl
                                have hCallRn := execCallSkipStr mem (f + 1) (p5 + 8) endPos [] lsP58 hP hP58Lt hEndLt (hFuelOf _ (Nat.le_trans hPosP5 (Nat.le_add_right p5 8)) 2 (natBleTrueIff 2 7 |>.mp rfl))
                                cases hRn : skipStrOracle (memByte mem) (p5 + 8) endPos with
                                | none =>
                                  rw [hRn] at hCallRn; dsimp only [optPosEncode]
                                  let lsRn0 : List WVal := [.i32 (p5 + 8), .i32 endPos, .i32 3, .i32 0, .i32 0]
                                  have hAdvRn := execWCallAdvance dMod f 0 0 1 4 (p5 + 8) endPos [] lsP58 lsRn0 lsRn0 mem none rfl rfl hCallRn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                                  refine ⟨lsRn0, ?_⟩
                                  rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                  rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8]; exact execSeqRet hAdvRn
                                | some p6 =>
                                  rw [hRn] at hCallRn; dsimp only
                                  have ⟨hLo6, hHi6⟩ := skipStrOracleProgress hRn
                                  have hPosP6 : pos ≤ p6 := Nat.le_trans hPosP5 (Nat.le_trans (Nat.le_add_right p5 12) hLo6)
                                  have hP61Lt : p6 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi6 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                                  have hP6Lt := natLtU32OfLe32768 (Nat.le_trans hHi6 hMax)
                                  let lsP6T : List WVal := [.i32 (p5 + 8), .i32 endPos, .i32 3, .i32 0, .i32 (p6 + 1)]
                                  let lsP6 : List WVal := [.i32 p6, .i32 endPos, .i32 3, .i32 0, .i32 (p6 + 1)]
                                  have hAdvRn := execWCallAdvance dMod f 0 0 1 4 (p5 + 8) endPos [] lsP58 lsP6T lsP6 mem (some p6) rfl rfl hCallRn rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP61Lt)
                                  have hCallCs := execCallSkipConstraints mem (f + 1) p6 endPos [] lsP6 hP hP6Lt hEndLt (hFuelOf p6 hPosP6 3 (natBleTrueIff 3 7 |>.mp rfl))
                                  cases hCs : skipConstraintsOracle (memByte mem) p6 endPos with
                                  | none =>
                                    rw [hCs] at hCallCs; dsimp only [optPosEncode]
                                    let lsCs0 : List WVal := [.i32 p6, .i32 endPos, .i32 3, .i32 0, .i32 0]
                                    have hAdvCs := execWCallAdvance dMod f 4 0 1 4 p6 endPos [] lsP6 lsCs0 lsCs0 mem none rfl rfl hCallCs rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                                    refine ⟨lsCs0, ?_⟩
                                    rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                    rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn]; exact execSeqRet hAdvCs
                                  | some p7 =>
                                    rw [hCs] at hCallCs; dsimp only
                                    have ⟨hLo7, hHi7⟩ := skipConstraintsOracleProgress hCs
                                    have hPosP7 : pos ≤ p7 := Nat.le_trans hPosP6 (Nat.le_trans (Nat.le_add_right p6 4) hLo7)
                                    have hP71Lt : p7 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi7 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                                    have hP7Lt := natLtU32OfLe32768 (Nat.le_trans hHi7 hMax)
                                    let lsP7T : List WVal := [.i32 p6, .i32 endPos, .i32 3, .i32 0, .i32 (p7 + 1)]
                                    let lsP7 : List WVal := [.i32 p7, .i32 endPos, .i32 3, .i32 0, .i32 (p7 + 1)]
                                    have hAdvCs := execWCallAdvance dMod f 4 0 1 4 p6 endPos [] lsP6 lsP7T lsP7 mem (some p7) rfl rfl hCallCs rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP71Lt)
                                    have hCallTy := execCallSkipTerm mem (f + 1) p7 endPos [] lsP7 hP hP7Lt hEndLt (hFuelOf p7 hPosP7 6 (natBleTrueIff 6 7 |>.mp rfl))
                                    cases hTy : skipTermOracle (memByte mem) p7 endPos with
                                    | none =>
                                      rw [hTy] at hCallTy; dsimp only [optPosEncode]
                                      let lsTy0 : List WVal := [.i32 p7, .i32 endPos, .i32 3, .i32 0, .i32 0]
                                      have hAdvTy := execWCallAdvance dMod f 5 0 1 4 p7 endPos [] lsP7 lsTy0 lsTy0 mem none rfl rfl hCallTy rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                                      refine ⟨lsTy0, ?_⟩
                                      rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                      rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn, execSeq hAdvCs]; exact execSeqRet hAdvTy
                                    | some p8 =>
                                      rw [hTy] at hCallTy; dsimp only
                                      have ⟨hLo8, hHi8⟩ := skipTermOracleProgress hTy
                                      have hPosP8 : pos ≤ p8 := Nat.le_trans hPosP7 (Nat.le_trans (Nat.le_succ p7) hLo8)
                                      have hP81Lt : p8 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi8 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                                      let lsP8T : List WVal := [.i32 p7, .i32 endPos, .i32 3, .i32 0, .i32 (p8 + 1)]
                                      let lsP8 : List WVal := [.i32 p8, .i32 endPos, .i32 3, .i32 0, .i32 (p8 + 1)]
                                      have hAdvTy := execWCallAdvance dMod f 5 0 1 4 p7 endPos [] lsP7 lsP8T lsP8 mem (some p8) rfl rfl hCallTy rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP81Lt)
                                      let cc := readU32Oracle (memByte mem) p8
                                      let lsCcD : List WVal := [.i32 p8, .i32 endPos, .i32 3, .i32 cc, .i32 (p8 + 1)]
                                      let lsCc : List WVal := [.i32 (p8 + 4), .i32 endPos, .i32 3, .i32 cc, .i32 (p8 + 1)]
                                      have hRdCc := execWReadArity dMod (f + 1) 0 1 3 p8 endPos [] lsP8 lsCcD lsCc mem hP rfl rfl rfl rfl rfl hHi8 hMax
                                      cases hC4 : Nat.ble 4 (endPos - p8) with
                                      | false =>
                                        rw [hC4] at hRdCc; dsimp only [cond, optPosEncode] at hRdCc ⊢
                                        refine ⟨lsP8, ?_⟩
                                        rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                        rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn, execSeq hAdvCs, execSeq hAdvTy]; exact execSeqRet hRdCc
                                      | true =>
                                        rw [hC4] at hRdCc; dsimp only [cond] at hRdCc ⊢
                                        have hP84 : p8 + 4 ≤ endPos := natAddLeOfSubLe hHi8 ((natBleTrueIff 4 _).mp hC4)
                                        cases hCcMax : Nat.ble (readU32Oracle (memByte mem) p8) maxArityVal with
                                        | false =>
                                          rw [hCcMax] at hRdCc; dsimp only [cond, optPosEncode] at hRdCc ⊢
                                          refine ⟨lsCcD, ?_⟩
                                          rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                          rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn, execSeq hAdvCs, execSeq hAdvTy]; exact execSeqRet hRdCc
                                        | true =>
                                          rw [hCcMax] at hRdCc; dsimp only [cond] at hRdCc ⊢
                                          have hCLoop := execSkipCtorsLoop mem endPos 3 hP hMax (endPos - (p8 + 4)) (f + 1) (readU32Oracle (memByte mem) p8) (p8 + 4) (p8 + 1)
                                            hP84 (Nat.le_refl _) (hFuelOf _ (Nat.le_trans hPosP8 (Nat.le_add_right p8 4)) 7 (Nat.le_refl 7)) (readU32OracleLt mem p8)
                                          cases hResC : skipCtorsLoop (memByte mem) endPos (endPos - (p8 + 4)) (readU32Oracle (memByte mem) p8) (p8 + 4) with
                                          | none =>
                                            rw [hResC] at hCLoop; dsimp only [optPosEncode]
                                            have ⟨lsO, hLC⟩ := hCLoop
                                            refine ⟨lsO, ?_⟩
                                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                            rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn, execSeq hAdvCs, execSeq hAdvTy, execSeq hRdCc]
                                            exact execSeqRet (execBlockRet dMod (f + 1) _ _ _ hLC)
                                          | some q =>
                                            rw [hResC] at hCLoop; dsimp only [optPosEncode]
                                            have ⟨tmp', hLC⟩ := hCLoop
                                            have ⟨_, hHiQ⟩ := skipCtorsLoopProgress (memByte mem) endPos _ _ _ _ hP84 hResC
                                            have hQ1Lt : q + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHiQ hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                                            refine ⟨[.i32 q, .i32 endPos, .i32 3, .i32 0, .i32 tmp'], ?_⟩
                                            rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm]
                                            rw [hBodySplit, execSeq hPre', execSeq hSk1, execSeq hSk2, execSeq hA3, execSeq hCk8, execSeq hInc8, execSeq hAdvRn, execSeq hAdvCs, execSeq hAdvTy, execSeq hRdCc]
                                            rw [execSeq (execBlockBranch0 dMod (f + 1) _ _ _ hLC)]
                                            exact execWRetSucc dMod (f + 1) 0 q [] [.i32 q, .i32 endPos, .i32 3, .i32 0, .i32 tmp'] mem rfl hQ1Lt
                    | succ t4 => cases t4 with
                      | zero =>
                        -- tag == 4 (Offer)
                        let ls4' : List WVal := [.i32 p1, .i32 endPos, .i32 4, .i32 0, .i32 (p1 + 1)]
                        have hAdvNm' : execInstrs dMod (f + 1) { stack := [], locals := ls3, mem := mem } (wCallAdvance 0 0 1 4) =
                            .normal { stack := [], locals := ls4', mem := mem } := by dsimp only [ls4', ls4, tag] at hAdvNm ⊢; rw [hT] at hAdvNm; exact hAdvNm
                        have hCallSum := execCallSkipStr mem (f + 1) p1 endPos [] ls4' hP hP1Lt hEndLt (hFuelOf p1 hPosP1 2 (natBleTrueIff 2 7 |>.mp rfl))
                        have hIf4Eq : (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) = wCallAdvance 0 0 1 4 ++ (wSkipBool 0 1 ++ wRetSucc 0) := by (repeat rw [listAppendAssoc])
                        cases hSum : skipStrOracle (memByte mem) p1 endPos with
                        | none =>
                          rw [hSum] at hCallSum; dsimp only [optPosEncode]
                          let lsS0 : List WVal := [.i32 p1, .i32 endPos, .i32 4, .i32 0, .i32 0]
                          have hAdvS := execWCallAdvance dMod f 0 0 1 4 p1 endPos [] ls4' lsS0 lsS0 mem none rfl rfl hCallSum rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                          have hIf4 := execSkipDeclEqRet (f + 1) p1 endPos 4 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf4Eq]; exact execSeqRet hAdvS)
                          exact ⟨lsS0, by dsimp only [skipDeclIf4]; rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm', execSeqRet hIf4]⟩
                        | some p2 =>
                          rw [hSum] at hCallSum; dsimp only
                          have ⟨_, hHi2⟩ := skipStrOracleProgress hSum
                          have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi2 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                          let ls2T : List WVal := [.i32 p1, .i32 endPos, .i32 4, .i32 0, .i32 (p2 + 1)]
                          let ls2' : List WVal := [.i32 p2, .i32 endPos, .i32 4, .i32 0, .i32 (p2 + 1)]
                          have hAdvS := execWCallAdvance dMod f 0 0 1 4 p1 endPos [] ls4' ls2T ls2' mem (some p2) rfl rfl hCallSum rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
                          have hB := execWSkipBool dMod (f + 1) 0 1 p2 endPos [] ls2' [.i32 (p2 + 1), .i32 endPos, .i32 4, .i32 0, .i32 (p2 + 1)] mem hP rfl rfl rfl hHi2 hMax
                          cases hOB : skipBoolOracle (memByte mem) p2 endPos with
                          | none =>
                            rw [hOB] at hB; dsimp only [optPosEncode]
                            have hIf4 := execSkipDeclEqRet (f + 1) p1 endPos 4 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf4Eq, execSeq hAdvS]; exact execSeqRet hB)
                            exact ⟨ls2', by dsimp only [skipDeclIf4]; rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm', execSeqRet hIf4]⟩
                          | some p3 =>
                            rw [hOB] at hB; dsimp only [optPosEncode]
                            have hEq3 := skipBoolOracleEq hOB
                            have ⟨_, hHi3⟩ := skipBoolOracleProgress hOB
                            have hP31Lt : p3 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi3 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                            let ls3' : List WVal := [.i32 p3, .i32 endPos, .i32 4, .i32 0, .i32 (p2 + 1)]
                            rw [show ([.i32 (p2 + 1), .i32 endPos, .i32 4, .i32 0, .i32 (p2 + 1)] : List WVal) = ls3' by dsimp only [ls3']; rw [hEq3]] at hB
                            have hIf4 := execSkipDeclEqRet (f + 1) p1 endPos 4 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [hIf4Eq, execSeq hAdvS, execSeq hB]; exact execWRetSucc dMod (f + 1) 0 p3 [] ls3' mem rfl hP31Lt)
                            exact ⟨ls3', by dsimp only [skipDeclIf4]; rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm', execSeqRet hIf4]⟩
                      | succ t5 => cases t5 with
                        | zero =>
                          -- tag == 5 (Reading)
                          let ls4' : List WVal := [.i32 p1, .i32 endPos, .i32 5, .i32 0, .i32 (p1 + 1)]
                          have hAdvNm' : execInstrs dMod (f + 1) { stack := [], locals := ls3, mem := mem } (wCallAdvance 0 0 1 4) =
                              .normal { stack := [], locals := ls4', mem := mem } := by dsimp only [ls4', ls4, tag] at hAdvNm ⊢; rw [hT] at hAdvNm; exact hAdvNm
                          have hSk4 := execSkipDeclEqSkip (f + 1) p1 endPos 5 4 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wSkipBool 0 1 ++ wRetSucc 0) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natNeOfBoolFalse rfl)
                          have hCallSum := execCallSkipStr mem (f + 1) p1 endPos [] ls4' hP hP1Lt hEndLt (hFuelOf p1 hPosP1 2 (natBleTrueIff 2 7 |>.mp rfl))
                          cases hSum : skipStrOracle (memByte mem) p1 endPos with
                          | none =>
                            rw [hSum] at hCallSum; dsimp only [optPosEncode]
                            let lsS0 : List WVal := [.i32 p1, .i32 endPos, .i32 5, .i32 0, .i32 0]
                            have hAdvS := execWCallAdvance dMod f 0 0 1 4 p1 endPos [] ls4' lsS0 lsS0 mem none rfl rfl hCallSum rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
                            have hIf5 := execSkipDeclEqRet (f + 1) p1 endPos 5 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (execSeqRet hAdvS)
                            exact ⟨lsS0, by dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm', execSeq hSk4, execSeqRet hIf5]⟩
                          | some p2 =>
                            rw [hSum] at hCallSum; dsimp only [optPosEncode]
                            have ⟨_, hHi2⟩ := skipStrOracleProgress hSum
                            have hP21Lt : p2 + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi2 hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
                            let ls2T : List WVal := [.i32 p1, .i32 endPos, .i32 5, .i32 0, .i32 (p2 + 1)]
                            let ls2' : List WVal := [.i32 p2, .i32 endPos, .i32 5, .i32 0, .i32 (p2 + 1)]
                            have hAdvS := execWCallAdvance dMod f 0 0 1 4 p1 endPos [] ls4' ls2T ls2' mem (some p2) rfl rfl hCallSum rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP21Lt)
                            have hIf5 := execSkipDeclEqRet (f + 1) p1 endPos 5 0 (p1 + 1) mem (wCallAdvance 0 0 1 4 ++ wRetSucc 0) _ (natBltTrueIff.mp rfl) (by rw [execSeq hAdvS]; exact execWRetSucc dMod (f + 1) 0 p2 [] ls2' mem rfl hP21Lt)
                            exact ⟨ls2', by dsimp only [skipDeclIf4, skipDeclIf5]; rw [execSeq hG, execSeq hGe, execSeq hLoadT, execSeq hInc, execSeq hId, execSeq hAdvNm', execSeq hSk4, execSeqRet hIf5]⟩
                        | succ _ => dsimp only [tag] at hTg; rw [hT] at hTg; cases hTg

private theorem execCallSkipDecl (mem : WMem) (fuel pos endPos : Nat)
    (rest locals : List WVal)
    (hP : 1 ≤ mem.pages) (hPosLt : pos < u32Mod) (hEndLt : endPos < u32Mod)
    (hFuel : endPos - pos + 8 ≤ fuel) :
    execInstrs dMod fuel { stack := .i32 endPos :: .i32 pos :: rest, locals := locals, mem := mem } [.call 6] =
      .normal { stack := .i32 (optPosEncode (skipDeclOracle (memByte mem) pos endPos)) :: rest, locals := locals, mem := mem } := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero _ hFuel)
  | succ f =>
    exact execCallFn2 6 fnSkipDecl f pos endPos _ rest locals mem rfl rfl
      (execFnSkipDeclBody mem f pos endPos hP hPosLt hEndLt (Nat.le_of_succ_le_succ hFuel))

/-! ### 7.6 `fn 7` (`fnParseDcertBin`) Operational Refinement & Output Framing -/

private def mkParseLocals (inPtr len outPtr pos payloadEnd rootId declCount left tag tmp : Nat)
    (acc : DeclTallies) : List WVal :=
  [.i32 inPtr, .i32 len, .i32 outPtr, .i32 pos, .i32 payloadEnd,
   .i32 rootId, .i32 declCount, .i32 left, .i32 tag, .i32 tmp,
   .i32 acc.defs, .i32 acc.thms, .i32 acc.inds, .i32 acc.offers, .i32 acc.readings]

private def talliesBound (acc : DeclTallies) (rem : Nat) : Prop :=
  acc.defs + rem < u32Mod ∧
  acc.thms + rem < u32Mod ∧
  acc.inds + rem < u32Mod ∧
  acc.offers + rem < u32Mod ∧
  acc.readings + rem < u32Mod

private theorem talliesBoundStep {acc : DeclTallies} {r1 r2 tag : Nat}
    (h : talliesBound acc r1) (hStep : r2 + 1 ≤ r1) :
    talliesBound (bumpTally tag acc) r2 := by
  have ⟨hd, ht, hi, ho, hr⟩ := h
  have hLe : r2 ≤ r1 := Nat.le_trans (Nat.le_succ r2) hStep
  have hBump : ∀ x, x + r1 < u32Mod → (x + 1) + r2 < u32Mod := fun x hx =>
    Nat.lt_of_le_of_lt (by rw [Nat.add_assoc, Nat.add_comm 1 r2]; exact Nat.add_le_add_left hStep x) hx
  have hKeep : ∀ x, x + r1 < u32Mod → x + r2 < u32Mod := fun x hx =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hLe x) hx
  unfold bumpTally
  cases tag with
  | zero => exact ⟨hKeep _ hd, hKeep _ ht, hKeep _ hi, hKeep _ ho, hKeep _ hr⟩
  | succ t1 => cases t1 with
    | zero => exact ⟨hBump _ hd, hKeep _ ht, hKeep _ hi, hKeep _ ho, hKeep _ hr⟩
    | succ t2 => cases t2 with
      | zero => exact ⟨hKeep _ hd, hBump _ ht, hKeep _ hi, hKeep _ ho, hKeep _ hr⟩
      | succ t3 => cases t3 with
        | zero => exact ⟨hKeep _ hd, hKeep _ ht, hBump _ hi, hKeep _ ho, hKeep _ hr⟩
        | succ t4 => cases t4 with
          | zero => exact ⟨hKeep _ hd, hKeep _ ht, hKeep _ hi, hBump _ ho, hKeep _ hr⟩
          | succ t5 => cases t5 with
            | zero => exact ⟨hKeep _ hd, hKeep _ ht, hKeep _ hi, hKeep _ ho, hBump _ hr⟩
            | succ _ => exact ⟨hKeep _ hd, hKeep _ ht, hKeep _ hi, hKeep _ ho, hKeep _ hr⟩

private theorem talliesBoundLtU32 {acc : DeclTallies} {rem : Nat} (h : talliesBound acc rem) :
    acc.defs < u32Mod ∧ acc.thms < u32Mod ∧ acc.inds < u32Mod ∧ acc.offers < u32Mod ∧ acc.readings < u32Mod :=
  ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) h.1,
   Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) h.2.1,
   Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) h.2.2.1,
   Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) h.2.2.2.1,
   Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) h.2.2.2.2⟩

private def bumpTallyInstrs : List WInstr :=
  [.localGet 8, .i32Const 1, .i32Eq,
   .ifElse .empty [.localGet 10, .i32Const 1, .i32Add, .localSet 10]
     [.localGet 8, .i32Const 2, .i32Eq,
      .ifElse .empty [.localGet 11, .i32Const 1, .i32Add, .localSet 11]
        [.localGet 8, .i32Const 3, .i32Eq,
         .ifElse .empty [.localGet 12, .i32Const 1, .i32Add, .localSet 12]
           [.localGet 8, .i32Const 4, .i32Eq,
            .ifElse .empty [.localGet 13, .i32Const 1, .i32Add, .localSet 13]
              [.localGet 8, .i32Const 5, .i32Eq,
               .ifElse .empty [.localGet 14, .i32Const 1, .i32Add, .localSet 14] []]]]]]

private theorem execBumpTally (fuel inPtr len outPtr pos payloadEnd rootId declCount left tag tmp : Nat)
    (acc : DeclTallies) (mem : WMem)
    (hTagLt : tag < u32Mod)
    (hD : acc.defs + 1 < u32Mod) (hT : acc.thms + 1 < u32Mod)
    (hI : acc.inds + 1 < u32Mod) (hO : acc.offers + 1 < u32Mod) (hR : acc.readings + 1 < u32Mod) :
    execInstrs dMod fuel
      { stack := [], locals := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount left tag tmp acc, mem := mem }
      bumpTallyInstrs =
      .normal { stack := [], locals := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount left tag tmp (bumpTally tag acc), mem := mem } := by
  let ls : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount left tag tmp acc
  have hIncLoc : ∀ (loc v : Nat) (ls' : List WVal),
      listGetOpt ls loc = some (.i32 v) → v + 1 < u32Mod → listSet ls loc (.i32 (v + 1)) = some ls' →
      execInstrs dMod fuel { stack := [], locals := ls, mem := mem } [.localGet loc, .i32Const 1, .i32Add, .localSet loc] =
      .normal { stack := [], locals := ls', mem := mem } := by
    intro loc v ls' hG hV hS
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet loc] _ _ (execLocalGet dMod fuel loc _ hG)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel v 1 [] ls mem (Nat.lt_trans (Nat.lt_succ_self v) hV) (natBltTrueIff.mp rfl) hV)) ?_; dsimp only
    exact execLocalSet dMod fuel loc (.i32 (v + 1)) [] ls ls' mem hS
  have hCmp : ∀ (k : Nat), k < u32Mod →
      execInstrs dMod fuel { stack := [], locals := ls, mem := mem } [.localGet 8, .i32Const k, .i32Eq] =
      .normal { stack := [.i32 (cond (natEq tag k) 1 0)], locals := ls, mem := mem } := by
    intro k hk
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8] _ _ (execLocalGet dMod fuel 8 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const k] _ _ (execI32Const dMod fuel k _ hk)) ?_; dsimp only
    exact execI32Eq dMod fuel tag k [] ls mem hTagLt hk
  unfold bumpTallyInstrs
  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8, .i32Const 1, .i32Eq] _ _ (hCmp 1 (natBltTrueIff.mp rfl))) ?_; dsimp only
  cases h1 : natEq tag 1 with
  | true =>
    have hEq := natEqTrueIff.mp h1; subst hEq
    exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ (hIncLoc 10 acc.defs _ rfl hD rfl)
  | false =>
    apply execIfElseEmptyNormal dMod fuel false [] ls mem
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8, .i32Const 2, .i32Eq] _ _ (hCmp 2 (natBltTrueIff.mp rfl))) ?_; dsimp only
    cases h2 : natEq tag 2 with
    | true =>
      have hEq := natEqTrueIff.mp h2; subst hEq
      exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ (hIncLoc 11 acc.thms _ rfl hT rfl)
    | false =>
      apply execIfElseEmptyNormal dMod fuel false [] ls mem
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8, .i32Const 3, .i32Eq] _ _ (hCmp 3 (natBltTrueIff.mp rfl))) ?_; dsimp only
      cases h3 : natEq tag 3 with
      | true =>
        have hEq := natEqTrueIff.mp h3; subst hEq
        exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ (hIncLoc 12 acc.inds _ rfl hI rfl)
      | false =>
        apply execIfElseEmptyNormal dMod fuel false [] ls mem
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8, .i32Const 4, .i32Eq] _ _ (hCmp 4 (natBltTrueIff.mp rfl))) ?_; dsimp only
        cases h4 : natEq tag 4 with
        | true =>
          have hEq := natEqTrueIff.mp h4; subst hEq
          exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ (hIncLoc 13 acc.offers _ rfl hO rfl)
        | false =>
          apply execIfElseEmptyNormal dMod fuel false [] ls mem
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 8, .i32Const 5, .i32Eq] _ _ (hCmp 5 (natBltTrueIff.mp rfl))) ?_; dsimp only
          cases h5 : natEq tag 5 with
          | true =>
            have hEq := natEqTrueIff.mp h5; subst hEq
            exact execIfElseEmptyNormal dMod fuel true [] ls mem _ _ _ (hIncLoc 14 acc.readings _ rfl hR rfl)
          | false =>
            have hOther : bumpTally tag acc = acc := by
              unfold bumpTally
              cases tag with
              | zero => rfl
              | succ a1 => cases a1 with
                | zero => exact False.elim (natEqFalseIff.mp h1 rfl)
                | succ a2 => cases a2 with
                  | zero => exact False.elim (natEqFalseIff.mp h2 rfl)
                  | succ a3 => cases a3 with
                    | zero => exact False.elim (natEqFalseIff.mp h3 rfl)
                    | succ a4 => cases a4 with
                      | zero => exact False.elim (natEqFalseIff.mp h4 rfl)
                      | succ a5 => cases a5 with
                        | zero => exact False.elim (natEqFalseIff.mp h5 rfl)
                        | succ _ => rfl
            rw [hOther]
            exact execIfElseEmptyNormal dMod fuel false [] ls mem _ _ _ (execInstrsNil dMod fuel _)

private def parseDeclsLoopBody : List WInstr :=
  [.localGet 7, .i32Eqz, .brIf 1] ++
  wRetZeroIf [.localGet 3, .localGet 4, .i32GeU] ++
  wLoadByteOff 3 0 ++ [.localSet 8] ++
  wCallAdvance 6 3 4 9 ++
  bumpTallyInstrs ++
  [.localGet 7, .i32Const 1, .i32Sub, .localSet 7, .br 0]

private theorem parseDeclsLoopBodyEq :
    parseDeclsLoopBody =
      [.localGet 7, .i32Eqz, .brIf 1] ++
      (wRetZeroIf [.localGet 3, .localGet 4, .i32GeU] ++
      (wLoadByteOff 3 0 ++
      ([.localSet 8] ++
      (wCallAdvance 6 3 4 9 ++
      (bumpTallyInstrs ++ [.localGet 7, .i32Const 1, .i32Sub, .localSet 7, .br 0]))))) := by
  rfl

private theorem execParseDeclsLoop (mem : WMem) (inPtr len outPtr payloadEnd rootId declCount : Nat)
    (hP : 1 ≤ mem.pages) (hMax : payloadEnd ≤ maxDcertBytes) :
    ∀ (rem fuel left pos tag tmp : Nat) (acc : DeclTallies),
      pos ≤ payloadEnd → payloadEnd - pos ≤ rem → rem + 9 ≤ fuel → left < u32Mod →
      talliesBound acc (payloadEnd - pos) →
      match parseDeclsLoop (memByte mem) payloadEnd rem left pos acc with
      | none =>
        ∃ lsOut, execInstrs dMod fuel
          { stack := [], locals := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount left tag tmp acc, mem := mem }
          [.loop .empty parseDeclsLoopBody] =
          .ret { stack := [.i32 0], locals := lsOut, mem := mem }
      | some (endCur, acc') =>
        ∃ tag' tmp', execInstrs dMod fuel
          { stack := [], locals := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount left tag tmp acc, mem := mem }
          [.loop .empty parseDeclsLoopBody] =
          .branch 0 { stack := [], locals := mkParseLocals inPtr len outPtr endCur payloadEnd rootId declCount 0 tag' tmp' acc', mem := mem } ∧
          talliesBound acc' (payloadEnd - endCur)
  | _, 0, _, _, _, _, _, _, _, hFuel, _, _ => False.elim (Nat.not_lt_zero _ hFuel)
  | rem, fuel + 1, 0, pos, tag, tmp, acc, _, _, _, _, hTB => by
    cases rem <;> (
      unfold parseDeclsLoop
      refine ⟨tag, tmp, ?_, hTB⟩
      rw [execLoopUnroll]
      let ls : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount 0 tag tmp acc
      have hExit : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
          [.localGet 7, .i32Eqz, .brIf 1] = .branch 1 { stack := [], locals := ls, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 7] _ _ (execLocalGet dMod fuel 7 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel 0 [] ls mem u32ModPos)) ?_; dsimp only
        exact execBrIfBool dMod fuel 1 true [] ls mem
      have hB : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } parseDeclsLoopBody =
          .branch 1 { stack := [], locals := ls, mem := mem } := by
        rw [parseDeclsLoopBodyEq]; exact execSeqBr hExit
      rw [hB])
  | 0, fuel + 1, left + 1, pos, tag, tmp, acc, hLe, hRem, _, hLeftLt, _ => by
    have hEq : pos = payloadEnd := by
      cases Nat.eq_or_lt_of_le hLe with
      | inl he => exact he
      | inr hlt => exact False.elim (Nat.not_lt.mpr hRem (natSubLtOfPos hlt))
    subst hEq
    unfold parseDeclsLoop
    let ls : List WVal := mkParseLocals inPtr len outPtr pos pos rootId declCount (left + 1) tag tmp acc
    have hPLt := natLtU32OfLe32768 hMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 7, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 7] _ _ (execLocalGet dMod fuel 7 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (left + 1) [] ls mem hLeftLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hGe := execGeRetZero dMod fuel 3 4 pos pos [] ls mem rfl rfl hPLt hPLt
    rw [natBltFalseIff.mpr (Nat.le_refl pos)] at hGe; dsimp only [cond] at hGe
    refine ⟨ls, ?_⟩
    rw [execLoopUnroll]
    have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } parseDeclsLoopBody =
        .ret { stack := [.i32 0], locals := ls, mem := mem } := by
      rw [parseDeclsLoopBodyEq, execSeq hNotDone, execSeqRet hGe]
    rw [hRet]
  | rem + 1, fuel + 1, left + 1, pos, tag, tmp, acc, hLe, hRem, hFuel, hLeftLt, hTB => by
    unfold parseDeclsLoop
    let ls : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount (left + 1) tag tmp acc
    have hPLt := natLtU32OfLe32768 (Nat.le_trans hLe hMax)
    have hELt := natLtU32OfLe32768 hMax
    have hNotDone : execInstrs dMod fuel { stack := [], locals := ls, mem := mem }
        [.localGet 7, .i32Eqz, .brIf 1] = .normal { stack := [], locals := ls, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 7] _ _ (execLocalGet dMod fuel 7 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Eqz] _ _ (execI32Eqz dMod fuel (left + 1) [] ls mem hLeftLt)) ?_; dsimp only
      rw [natEqFalseIff.mpr Nat.noConfusion]; dsimp only [cond]
      exact execBrIfBool dMod fuel 1 false [] ls mem
    have hGe := execGeRetZero dMod fuel 3 4 pos payloadEnd [] ls mem rfl rfl hPLt hELt
    cases hLtB : Nat.blt pos payloadEnd with
    | false =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      refine ⟨ls, ?_⟩
      rw [execLoopUnroll]
      have hRet : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } parseDeclsLoopBody =
          .ret { stack := [.i32 0], locals := ls, mem := mem } := by
        rw [parseDeclsLoopBodyEq, execSeq hNotDone, execSeqRet hGe]
      rw [hRet]
    | true =>
      rw [hLtB] at hGe; dsimp only [cond] at hGe ⊢
      have hLt : pos < payloadEnd := natBltTrueIff.mp hLtB
      have hFuel' : rem + 9 ≤ fuel := Nat.le_of_succ_le_succ hFuel
      let tg := memByte mem pos
      let ls1 : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount (left + 1) tg tmp acc
      have hLd : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } (wLoadByteOff 3 0) =
          .normal { stack := [.i32 tg], locals := ls, mem := mem } := by
        have h := execWLoadByteOff dMod fuel 3 0 pos [] ls mem hP rfl hPLt (lePageBytesOfMax (Nat.le_trans hLe hMax) (Nat.zero_le 32))
        rw [Nat.add_zero] at h; exact h
      have hSetTg : execInstrs dMod fuel { stack := [.i32 tg], locals := ls, mem := mem } [.localSet 8] =
          .normal { stack := [], locals := ls1, mem := mem } :=
        execLocalSet dMod fuel 8 (.i32 tg) [] ls ls1 mem rfl
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hFuel')
      | succ f =>
        have hCall := execCallSkipDecl mem (f + 1) pos payloadEnd [] ls1 hP hPLt hELt (Nat.le_trans (Nat.add_le_add_right hRem 8) hFuel')
        cases hD : skipDeclOracle (memByte mem) pos payloadEnd with
        | none =>
          rw [hD] at hCall; dsimp only
          let ls2 : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount (left + 1) tg 0 acc
          have hAdv := execWCallAdvance dMod f 6 3 4 9 pos payloadEnd [] ls1 ls2 ls2 mem none rfl rfl hCall rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          refine ⟨ls2, ?_⟩
          rw [execLoopUnroll]
          have hRet : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } parseDeclsLoopBody =
              .ret { stack := [.i32 0], locals := ls2, mem := mem } := by
            rw [parseDeclsLoopBodyEq, execSeq hNotDone, execSeq hGe, execSeq hLd, execSeq hSetTg, execSeqRet hAdv]
          rw [hRet]
        | some p' =>
          rw [hD] at hCall; dsimp only
          have ⟨hLo, hHi⟩ := skipDeclOracleProgress hD
          have hPosLtP' : pos < p' := Nat.lt_of_lt_of_le (Nat.lt_succ_self pos) hLo
          have hP'1Lt : p' + 1 < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hHi hMax) 1) (natBleTrueIff 32769 65536 |>.mp rfl))
          let ls2T : List WVal := mkParseLocals inPtr len outPtr pos payloadEnd rootId declCount (left + 1) tg (p' + 1) acc
          let ls2 : List WVal := mkParseLocals inPtr len outPtr p' payloadEnd rootId declCount (left + 1) tg (p' + 1) acc
          let ls3 : List WVal := mkParseLocals inPtr len outPtr p' payloadEnd rootId declCount (left + 1) tg (p' + 1) (bumpTally tg acc)
          let ls4 : List WVal := mkParseLocals inPtr len outPtr p' payloadEnd rootId declCount left tg (p' + 1) (bumpTally tg acc)
          have hAdv := execWCallAdvance dMod f 6 3 4 9 pos payloadEnd [] ls1 ls2T ls2 mem (some p') rfl rfl hCall rfl rfl (fun q hq => by injection hq with h; subst h; rfl) (fun q hq => by injection hq with h; subst h; exact hP'1Lt)
          have hStepSub : payloadEnd - p' + 1 ≤ payloadEnd - pos := natSubLtSubLeft hPosLtP' hHi
          have hTB' := talliesBoundStep (tag := tg) hTB hStepSub
          have hOneLe : 1 ≤ payloadEnd - pos := natSubLtOfPos hLt
          have hBump := execBumpTally (f + 1) inPtr len outPtr p' payloadEnd rootId declCount (left + 1) tg (p' + 1) acc mem (memByteLtU32 mem pos)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOneLe _) hTB.1)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOneLe _) hTB.2.1)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOneLe _) hTB.2.2.1)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOneLe _) hTB.2.2.2.1)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOneLe _) hTB.2.2.2.2)
          have hBodyBr : execInstrs dMod (f + 1) { stack := [], locals := ls, mem := mem } parseDeclsLoopBody =
              .branch 0 { stack := [], locals := ls4, mem := mem } := by
            rw [parseDeclsLoopBodyEq, execSeq hNotDone, execSeq hGe, execSeq hLd, execSeq hSetTg, execSeq hAdv, execSeq hBump]
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localGet 7] _ _ (execLocalGet dMod (f + 1) 7 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Const 1] _ _ (execI32Const dMod (f + 1) 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.i32Sub] _ _ (execI32Sub dMod (f + 1) (left + 1) 1 [] ls3 mem hLeftLt (Nat.le_add_left 1 left))) ?_; dsimp only
            rw [natAddSubCancelRight]
            refine Eq.trans (execInstrSeq dMod (f + 1) _ [.localSet 7] _ _ (execLocalSet dMod (f + 1) 7 (.i32 left) [] ls3 ls4 mem rfl)) ?_; dsimp only
            exact execBr dMod (f + 1) 0 _
          have hRem' : payloadEnd - p' ≤ rem := Nat.le_of_succ_le_succ (Nat.le_trans hStepSub hRem)
          have ih := execParseDeclsLoop mem inPtr len outPtr payloadEnd rootId declCount hP hMax rem (f + 1) left p' tg (p' + 1) (bumpTally tg acc)
            hHi hRem' hFuel' (Nat.lt_trans (Nat.lt_succ_self left) hLeftLt) hTB'
          cases hRec : parseDeclsLoop (memByte mem) payloadEnd rem left p' (bumpTally tg acc) with
          | none =>
            dsimp only [tg] at ih; rw [hRec] at ih; have ⟨lsOut, hIh⟩ := ih
            refine ⟨lsOut, ?_⟩; rw [execLoopUnroll, hBodyBr]; exact hIh
          | some res =>
            cases res with
            | mk endCur acc' =>
              dsimp only [tg] at ih; rw [hRec] at ih; have ⟨tag', tmp', hIh, hTBO⟩ := ih
              refine ⟨tag', tmp', ?_, hTBO⟩; rw [execLoopUnroll, hBodyBr]; exact hIh

private theorem parseDeclsLoopProgress (rd : Nat → Nat) (payloadEnd : Nat) :
    ∀ (fuel left pos : Nat) (acc : DeclTallies) (endCur : Nat) (acc' : DeclTallies),
      pos ≤ payloadEnd →
      parseDeclsLoop rd payloadEnd fuel left pos acc = some (endCur, acc') →
      pos ≤ endCur ∧ endCur ≤ payloadEnd
  | 0, left, pos, acc, endCur, acc', hLe, hRes => by
    unfold parseDeclsLoop at hRes
    cases left with
    | zero => injection hRes with hP; injection hP with h1 _; subst h1; exact ⟨Nat.le_refl _, hLe⟩
    | succ _ => cases hRes
  | fuel + 1, left, pos, acc, endCur, acc', hLe, hRes => by
    unfold parseDeclsLoop at hRes
    cases left with
    | zero => dsimp only at hRes; injection hRes with hP; injection hP with h1 _; subst h1; exact ⟨Nat.le_refl _, hLe⟩
    | succ l' =>
      dsimp only at hRes
      cases hB : Nat.blt pos payloadEnd with
      | false => rw [hB] at hRes; cases hRes
      | true =>
        rw [hB] at hRes; dsimp only [cond] at hRes
        cases hD : skipDeclOracle rd pos payloadEnd with
        | none => rw [hD] at hRes; cases hRes
        | some p' =>
          rw [hD] at hRes; dsimp only at hRes
          have ⟨hLo, hHi⟩ := skipDeclOracleProgress hD
          have ⟨h1, h2⟩ := parseDeclsLoopProgress rd payloadEnd fuel l' p' (bumpTally (rd pos) acc) endCur acc' hHi hRes
          exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_succ pos) hLo) h1, h2⟩

private theorem storeBytesLEOutLocal : ∀ (k : Nat) (m : WMem) (addr val q : Nat),
    (q < addr ∨ addr + k ≤ q) → (storeBytesLE m addr val k).bytes q = m.bytes q
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, addr, val, q, h => by
    dsimp only [storeBytesLE, storeByte]
    have hNe : natEq q addr = false := natEqFalseIff.mpr (by
      cases h with
      | inl hLt => exact Nat.ne_of_lt hLt
      | inr hGe => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hGe))
    rw [hNe]; dsimp only [cond]
    apply storeBytesLEOutLocal k m (addr + 1) (val / 256) q
    cases h with
    | inl hLt => exact Or.inl (Nat.lt_trans hLt (Nat.lt_succ_self addr))
    | inr hGe => exact Or.inr (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hGe)

private theorem storeU32LEPreservesOut {mem mem' : WMem} {addr val outPtr : Nat}
    (hStore : storeU32LE mem addr val = some mem')
    (hLo : outPtr ≤ addr) (hHi : addr + 4 ≤ outPtr + 40) :
    mem'.pages = mem.pages ∧
    memPreservesRange mem mem' 0 outPtr ∧
    memPreservesRange mem mem' (outPtr + 40) pageBytes := by
  have hPages := storeU32LEPages hStore
  unfold storeU32LE at hStore
  cases hB : Nat.ble (addr + 4) (memByteSize mem) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq; subst hEq
    refine ⟨hPages, ?_, ?_⟩
    · intro q _ hq
      exact storeBytesLEOutLocal 4 mem addr val q (Or.inl (Nat.lt_of_lt_of_le hq hLo))
    · intro q hq _
      exact storeBytesLEOutLocal 4 mem addr val q (Or.inr (Nat.le_trans hHi hq))

private theorem memPreservesRangeTrans {m1 m2 m3 : WMem} {lo hi : Nat}
    (h1 : memPreservesRange m1 m2 lo hi) (h2 : memPreservesRange m2 m3 lo hi) :
    memPreservesRange m1 m3 lo hi := fun q hq1 hq2 => (h2 q hq1 hq2).trans (h1 q hq1 hq2)

private def storeSummary10 : List WInstr :=
  [.localGet 2, .i32Const 1, .i32Store 0,
   .localGet 2, .localGet 5, .i32Store 4,
   .localGet 2, .localGet 6, .i32Store 8,
   .localGet 2, .localGet 1, .i32Const 32, .i32Sub, .i32Store 12,
   .localGet 2, .localGet 4, .i32Store 16,
   .localGet 2, .localGet 10, .i32Store 20,
   .localGet 2, .localGet 11, .i32Store 24,
   .localGet 2, .localGet 12, .i32Store 28,
   .localGet 2, .localGet 13, .i32Store 32,
   .localGet 2, .localGet 14, .i32Store 36,
   .i32Const 1]

private theorem execStoreSummary10 (mem : WMem) (fuel inPtr len outPtr payloadEnd rootId declCount tag tmp : Nat)
    (acc : DeclTallies)
    (hP : 1 ≤ mem.pages)
    (hOutHi : outPtr ≤ outBufMax)
    (hLen32 : 32 ≤ len) (hLenLt : len < u32Mod)
    (hPeEq : payloadEnd = inPtr + (len - 32)) (hPeLt : payloadEnd < u32Mod)
    (hRootLt : rootId < u32Mod) (hDeclLt : declCount < u32Mod)
    (hD : acc.defs < u32Mod) (hT : acc.thms < u32Mod)
    (hI : acc.inds < u32Mod) (hO : acc.offers < u32Mod) (hR : acc.readings < u32Mod) :
    let ls := mkParseLocals inPtr len outPtr payloadEnd payloadEnd rootId declCount 0 tag tmp acc
    ∃ mem',
      execInstrs dMod fuel { stack := [], locals := ls, mem := mem } storeSummary10 =
        .normal { stack := [.i32 1], locals := ls, mem := mem' } ∧
      memHasDcertSummary mem' outPtr inPtr
        { version := 1, rootId := rootId, declCount := declCount,
          payloadBytes := len - 32, trailerOffset := payloadEnd,
          defCount := acc.defs, thmCount := acc.thms, indCount := acc.inds,
          offerCount := acc.offers, readingCount := acc.readings } ∧
      memPreservesRange mem mem' 0 outPtr ∧
      memPreservesRange mem mem' (outPtr + 40) pageBytes := by
  intro ls
  have hOut40 : outPtr + 40 ≤ pageBytes :=
    Nat.le_trans (Nat.add_le_add_right hOutHi 40) (natBleTrueIff (outBufMax + 40) pageBytes |>.mp rfl)
  have hOutLt : outPtr < u32Mod := ltU32OfLe65536 (Nat.le_trans (Nat.le_add_right outPtr 40) hOut40)
  have hBound : ∀ (m : WMem) (off : Nat), 1 ≤ m.pages → off + 4 ≤ 40 → outPtr + off + 4 ≤ memByteSize m := fun m off hm hOff =>
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOff outPtr) (Nat.le_trans hOut40 (pageBytesLeMemSize hm))
  have hStep : ∀ (m : WMem) (off val : Nat), 1 ≤ m.pages → off + 4 ≤ 40 →
      ∃ m', storeU32LE m (outPtr + off) val = some m' ∧ m'.pages = m.pages ∧
        memPreservesRange m m' 0 outPtr ∧ memPreservesRange m m' (outPtr + 40) pageBytes := by
    intro m off val hm hOff
    refine ⟨storeBytesLE m (outPtr + off) val 4, storeU32LEBounds (hBound m off hm hOff), ?_⟩
    exact storeU32LEPreservesOut (storeU32LEBounds (hBound m off hm hOff)) (Nat.le_add_right outPtr off) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOff outPtr)
  have ⟨m0, hS0, hP0, hL0, hR0⟩ := hStep mem 0 1 hP (natBleTrueIff 4 40 |>.mp rfl)
  have hPm0 : 1 ≤ m0.pages := hP0 ▸ hP
  have ⟨m1, hS1, hP1, hL1, hR1⟩ := hStep m0 4 rootId hPm0 (natBleTrueIff 8 40 |>.mp rfl)
  have hPm1 : 1 ≤ m1.pages := hP1 ▸ hPm0
  have ⟨m2, hS2, hP2, hL2, hR2⟩ := hStep m1 8 declCount hPm1 (natBleTrueIff 12 40 |>.mp rfl)
  have hPm2 : 1 ≤ m2.pages := hP2 ▸ hPm1
  have ⟨m3, hS3, hP3, hL3, hR3⟩ := hStep m2 12 (len - 32) hPm2 (natBleTrueIff 16 40 |>.mp rfl)
  have hPm3 : 1 ≤ m3.pages := hP3 ▸ hPm2
  have ⟨m4, hS4, hP4, hL4, hR4⟩ := hStep m3 16 payloadEnd hPm3 (natBleTrueIff 20 40 |>.mp rfl)
  have hPm4 : 1 ≤ m4.pages := hP4 ▸ hPm3
  have ⟨m5, hS5, hP5, hL5, hR5⟩ := hStep m4 20 acc.defs hPm4 (natBleTrueIff 24 40 |>.mp rfl)
  have hPm5 : 1 ≤ m5.pages := hP5 ▸ hPm4
  have ⟨m6, hS6, hP6, hL6, hR6⟩ := hStep m5 24 acc.thms hPm5 (natBleTrueIff 28 40 |>.mp rfl)
  have hPm6 : 1 ≤ m6.pages := hP6 ▸ hPm5
  have ⟨m7, hS7, hP7, hL7, hR7⟩ := hStep m6 28 acc.inds hPm6 (natBleTrueIff 32 40 |>.mp rfl)
  have hPm7 : 1 ≤ m7.pages := hP7 ▸ hPm6
  have ⟨m8, hS8, hP8, hL8, hR8⟩ := hStep m7 32 acc.offers hPm7 (natBleTrueIff 36 40 |>.mp rfl)
  have hPm8 : 1 ≤ m8.pages := hP8 ▸ hPm7
  have ⟨m9, hS9, _, hL9, hR9⟩ := hStep m8 36 acc.readings hPm8 (natBleTrueIff 40 40 |>.mp rfl)
  have hDisj : ∀ (a b : Nat), a + 4 ≤ b → (outPtr + b) + 4 ≤ outPtr + a ∨ (outPtr + a) + 4 ≤ outPtr + b := fun a b hab =>
    Or.inr (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hab outPtr)
  have hDisjL : ∀ (a b : Nat), a + 4 ≤ b → (outPtr + a) + 4 ≤ outPtr + b ∨ (outPtr + b) + 4 ≤ outPtr + a := fun a b hab =>
    Or.inl (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hab outPtr)
  have hPbLt : len - 32 < u32Mod := Nat.lt_of_le_of_lt (natSubLeLeft len 32) hLenLt
  have hExec : execInstrs dMod fuel { stack := [], locals := ls, mem := mem } storeSummary10 =
      .normal { stack := [.i32 1], locals := ls, mem := m9 } := by
    unfold storeSummary10
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 0] _ _ (execI32Store dMod fuel 0 outPtr 1 [] ls mem m0 hOutLt (natBltTrueIff.mp rfl) hS0)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 5] _ _ (execLocalGet dMod fuel 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 4] _ _ (execI32Store dMod fuel 4 outPtr rootId [] ls m0 m1 hOutLt hRootLt hS1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 6] _ _ (execLocalGet dMod fuel 6 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 8] _ _ (execI32Store dMod fuel 8 outPtr declCount [] ls m1 m2 hOutLt hDeclLt hS2)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 32] _ _ (execI32Const dMod fuel 32 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel len 32 _ ls m2 hLenLt hLen32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 12] _ _ (execI32Store dMod fuel 12 outPtr (len - 32) [] ls m2 m3 hOutLt hPbLt hS3)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 16] _ _ (execI32Store dMod fuel 16 outPtr payloadEnd [] ls m3 m4 hOutLt hPeLt hS4)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 10] _ _ (execLocalGet dMod fuel 10 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 20] _ _ (execI32Store dMod fuel 20 outPtr acc.defs [] ls m4 m5 hOutLt hD hS5)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 11] _ _ (execLocalGet dMod fuel 11 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 24] _ _ (execI32Store dMod fuel 24 outPtr acc.thms [] ls m5 m6 hOutLt hT hS6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 12] _ _ (execLocalGet dMod fuel 12 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 28] _ _ (execI32Store dMod fuel 28 outPtr acc.inds [] ls m6 m7 hOutLt hI hS7)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 13] _ _ (execLocalGet dMod fuel 13 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 32] _ _ (execI32Store dMod fuel 32 outPtr acc.offers [] ls m7 m8 hOutLt hO hS8)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 14] _ _ (execLocalGet dMod fuel 14 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Store 36] _ _ (execI32Store dMod fuel 36 outPtr acc.readings [] ls m8 m9 hOutLt hR hS9)) ?_; dsimp only
    exact execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl)
  have hSum : memHasDcertSummary m9 outPtr inPtr
      { version := 1, rootId := rootId, declCount := declCount,
        payloadBytes := len - 32, trailerOffset := payloadEnd,
        defCount := acc.defs, thmCount := acc.thms, indCount := acc.inds,
        offerCount := acc.offers, readingCount := acc.readings } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 0 36 (natBleTrueIff 4 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 0 32 (natBleTrueIff 4 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 0 28 (natBleTrueIff 4 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 0 24 (natBleTrueIff 4 24 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS5 (hDisj 0 20 (natBleTrueIff 4 20 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS4 (hDisj 0 16 (natBleTrueIff 4 16 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS3 (hDisj 0 12 (natBleTrueIff 4 12 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS2 (hDisj 0 8 (natBleTrueIff 4 8 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS1 (hDisj 0 4 (natBleTrueIff 4 4 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS0, i32MaskId (natBltTrueIff.mp rfl)]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 4 36 (natBleTrueIff 8 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 4 32 (natBleTrueIff 8 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 4 28 (natBleTrueIff 8 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 4 24 (natBleTrueIff 8 24 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS5 (hDisj 4 20 (natBleTrueIff 8 20 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS4 (hDisj 4 16 (natBleTrueIff 8 16 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS3 (hDisj 4 12 (natBleTrueIff 8 12 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS2 (hDisj 4 8 (natBleTrueIff 8 8 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS1, i32MaskId hRootLt]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 8 36 (natBleTrueIff 12 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 8 32 (natBleTrueIff 12 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 8 28 (natBleTrueIff 12 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 8 24 (natBleTrueIff 12 24 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS5 (hDisj 8 20 (natBleTrueIff 12 20 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS4 (hDisj 8 16 (natBleTrueIff 12 16 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS3 (hDisj 8 12 (natBleTrueIff 12 12 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS2, i32MaskId hDeclLt]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 12 36 (natBleTrueIff 16 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 12 32 (natBleTrueIff 16 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 12 28 (natBleTrueIff 16 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 12 24 (natBleTrueIff 16 24 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS5 (hDisj 12 20 (natBleTrueIff 16 20 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS4 (hDisj 12 16 (natBleTrueIff 16 16 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS3, i32MaskId hPbLt]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 16 36 (natBleTrueIff 20 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 16 32 (natBleTrueIff 20 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 16 28 (natBleTrueIff 20 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 16 24 (natBleTrueIff 20 24 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS5 (hDisj 16 20 (natBleTrueIff 20 20 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS4, i32MaskId hPeLt, hPeEq]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 20 36 (natBleTrueIff 24 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 20 32 (natBleTrueIff 24 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 20 28 (natBleTrueIff 24 28 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS6 (hDisj 20 24 (natBleTrueIff 24 24 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS5, i32MaskId hD]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 24 36 (natBleTrueIff 28 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 24 32 (natBleTrueIff 28 32 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS7 (hDisj 24 28 (natBleTrueIff 28 28 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS6, i32MaskId hT]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 28 36 (natBleTrueIff 32 36 |>.mp rfl)),
          loadU32LEStoreU32LEDisjoint hS8 (hDisj 28 32 (natBleTrueIff 32 32 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS7, i32MaskId hI]
    · rw [loadU32LEStoreU32LEDisjoint hS9 (hDisj 32 36 (natBleTrueIff 36 36 |>.mp rfl)),
          loadU32LEStoreU32LESelf hS8, i32MaskId hO]
    · rw [loadU32LEStoreU32LESelf hS9, i32MaskId hR]
  have hPresL := memPreservesRangeTrans hL0 (memPreservesRangeTrans hL1 (memPreservesRangeTrans hL2
    (memPreservesRangeTrans hL3 (memPreservesRangeTrans hL4 (memPreservesRangeTrans hL5
    (memPreservesRangeTrans hL6 (memPreservesRangeTrans hL7 (memPreservesRangeTrans hL8 hL9))))))))
  have hPresR := memPreservesRangeTrans hR0 (memPreservesRangeTrans hR1 (memPreservesRangeTrans hR2
    (memPreservesRangeTrans hR3 (memPreservesRangeTrans hR4 (memPreservesRangeTrans hR5
    (memPreservesRangeTrans hR6 (memPreservesRangeTrans hR7 (memPreservesRangeTrans hR8 hR9))))))))
  exact ⟨m9, hExec, hSum, hPresL, hPresR⟩

private theorem fnParseDcertBinBodyEq :
    fnParseDcertBin.body =
      wRetZeroIf [.localGet 0, .i32Const maxDcertBytes, .i32GtU] ++
      (wRetZeroIf [.localGet 1, .i32Const maxDcertBytes, .i32GtU] ++
      (wRetZeroIf [.localGet 0, .localGet 1, .i32Add, .i32Const maxDcertBytes, .i32GtU] ++
      (wRetZeroIf [.localGet 2, .i32Const outBufMin, .i32LtU] ++
      (wRetZeroIf [.localGet 2, .i32Const outBufMax, .i32GtU] ++
      (wRetZeroIf [.localGet 1, .i32Const minDcertBytes, .i32LtU] ++
      (wRetZeroIf (wLoadByteOff 0 0 ++ [.i32Const 68, .i32Ne]) ++
      (wRetZeroIf (wLoadByteOff 0 1 ++ [.i32Const 67, .i32Ne]) ++
      (wRetZeroIf (wLoadByteOff 0 2 ++ [.i32Const 69, .i32Ne]) ++
      (wRetZeroIf (wLoadByteOff 0 3 ++ [.i32Const 82, .i32Ne]) ++
      (wRetZeroIf (wLoadByteOff 0 4 ++ [.i32Const 84, .i32Ne]) ++
      (wRetZeroIf (wLoadByteOff 0 5 ++ [.i32Const 1, .i32Ne]) ++
      (wRetZeroIf [.localGet 0, .i32Load 6, .i32Const 1, .i32Ne] ++
      ([.localGet 0, .i32Load 10, .localSet 5,
        .localGet 0, .i32Load 14, .localTee 6, .localSet 7,
        .localGet 0, .localGet 1, .i32Const 32, .i32Sub, .i32Add, .localSet 4,
        .localGet 0, .i32Const 18, .i32Add, .localSet 3] ++
      ([.block .empty [.loop .empty parseDeclsLoopBody]] ++
      (wRetZeroIf [.localGet 3, .localGet 4, .i32Ne] ++ storeSummary10))))))))))))))) := by
  rfl

private theorem execMagicByteGuard (fuel off expected inPtr : Nat) (locals : List WVal) (mem : WMem)
    (hP : 1 ≤ mem.pages) (hLoc0 : listGetOpt locals 0 = some (.i32 inPtr))
    (hInMax : inPtr ≤ maxDcertBytes) (hOff : off ≤ 32) (hExpLt : expected < u32Mod) :
    execInstrs dMod fuel { stack := [], locals := locals, mem := mem }
        (wRetZeroIf (wLoadByteOff 0 off ++ [.i32Const expected, .i32Ne])) =
      cond (natEq (memByte mem (inPtr + off)) expected)
        (.normal { stack := [], locals := locals, mem := mem })
        (.ret { stack := [.i32 0], locals := locals, mem := mem }) := by
  have hCond : execInstrs dMod fuel { stack := [], locals := locals, mem := mem }
      (wLoadByteOff 0 off ++ [.i32Const expected, .i32Ne]) =
      .normal { stack := [.i32 (cond (!natEq (memByte mem (inPtr + off)) expected) 1 0)], locals := locals, mem := mem } := by
    rw [execSeq (execWLoadByteOff dMod fuel 0 off inPtr [] locals mem hP hLoc0 (natLtU32OfLe32768 hInMax) (lePageBytesOfMax hInMax hOff))]
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const expected] _ _ (execI32Const dMod fuel expected _ hExpLt)) ?_; dsimp only
    exact execI32Ne dMod fuel (memByte mem (inPtr + off)) expected [] locals mem (memByteLtU32 mem _) hExpLt
  cases hEq : natEq (memByte mem (inPtr + off)) expected with
  | true =>
    rw [hEq] at hCond; dsimp only [Bool.not_true, cond] at hCond ⊢
    exact execWRetZeroIfFalse dMod fuel _ [] locals mem hCond
  | false =>
    rw [hEq] at hCond; dsimp only [Bool.not_false, cond] at hCond ⊢
    exact execWRetZeroIfTrue dMod fuel _ [] locals mem hCond

private theorem execParseDcertBinBoundsFail (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hInLt : inPtr < u32Mod) (hLenLt : len < u32Mod) (hOutLt : outPtr < u32Mod)
    (hFail : maxDcertBytes < inPtr ∨ maxDcertBytes < len ∨ maxDcertBytes < inPtr + len ∨
             outPtr < outBufMin ∨ outBufMax < outPtr) :
    execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
      .ok [.i32 0] mem := by
  change (match execInstrs dMod fuel
    { stack := [], locals := mkParseLocals inPtr len outPtr 0 0 0 0 0 0 0 { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 }, mem := mem }
    fnParseDcertBin.body with
    | .normal resSt => _ | .ret resSt => _ | .branch _ _ => _ | .trap => _ | .outOfFuel => _) = _
  let ls0 : List WVal := mkParseLocals inPtr len outPtr 0 0 0 0 0 0 0 { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 }
  have hBodyRet : ∃ lsO, execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } fnParseDcertBin.body =
      .ret { stack := [.i32 0], locals := lsO, mem := mem } := by
    rw [fnParseDcertBinBodyEq]
    have hC1 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
        [.localGet 0, .i32Const maxDcertBytes, .i32GtU] =
        .normal { stack := [.i32 (cond (Nat.blt maxDcertBytes inPtr) 1 0)], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
      exact execI32GtU dMod fuel inPtr maxDcertBytes [] ls0 mem hInLt (natBltTrueIff.mp rfl)
    cases h1 : Nat.blt maxDcertBytes inPtr with
    | true =>
      rw [h1] at hC1; exact ⟨ls0, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC1)⟩
    | false =>
      rw [h1] at hC1; have hG1 := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC1
      have hInMax : inPtr ≤ maxDcertBytes := natBltFalseIff.mp h1
      have hC2 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
          [.localGet 1, .i32Const maxDcertBytes, .i32GtU] =
          .normal { stack := [.i32 (cond (Nat.blt maxDcertBytes len) 1 0)], locals := ls0, mem := mem } := by
        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
        exact execI32GtU dMod fuel len maxDcertBytes [] ls0 mem hLenLt (natBltTrueIff.mp rfl)
      cases h2 : Nat.blt maxDcertBytes len with
      | true =>
        rw [h2] at hC2; exact ⟨ls0, by rw [execSeq hG1, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC2)]⟩
      | false =>
        rw [h2] at hC2; have hG2 := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC2
        have hLenMax : len ≤ maxDcertBytes := natBltFalseIff.mp h2
        have hSumLt : inPtr + len < u32Mod := ltU32OfLe65536 (Nat.add_le_add hInMax hLenMax)
        have hC3 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
            [.localGet 0, .localGet 1, .i32Add, .i32Const maxDcertBytes, .i32GtU] =
            .normal { stack := [.i32 (cond (Nat.blt maxDcertBytes (inPtr + len)) 1 0)], locals := ls0, mem := mem } := by
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel inPtr len [] ls0 mem hInLt hLenLt hSumLt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
          exact execI32GtU dMod fuel (inPtr + len) maxDcertBytes [] ls0 mem hSumLt (natBltTrueIff.mp rfl)
        cases h3 : Nat.blt maxDcertBytes (inPtr + len) with
        | true =>
          rw [h3] at hC3; exact ⟨ls0, by rw [execSeq hG1, execSeq hG2, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC3)]⟩
        | false =>
          rw [h3] at hC3; have hG3 := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC3
          have hSumMax : inPtr + len ≤ maxDcertBytes := natBltFalseIff.mp h3
          have hC4 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
              [.localGet 2, .i32Const outBufMin, .i32LtU] =
              .normal { stack := [.i32 (cond (Nat.blt outPtr outBufMin) 1 0)], locals := ls0, mem := mem } := by
            refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const outBufMin] _ _ (execI32Const dMod fuel outBufMin _ (natBltTrueIff.mp rfl))) ?_; dsimp only
            exact execI32LtU dMod fuel outPtr outBufMin [] ls0 mem hOutLt (natBltTrueIff.mp rfl)
          cases h4 : Nat.blt outPtr outBufMin with
          | true =>
            rw [h4] at hC4; exact ⟨ls0, by rw [execSeq hG1, execSeq hG2, execSeq hG3, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC4)]⟩
          | false =>
            rw [h4] at hC4; have hG4 := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC4
            have hOutMin : outBufMin ≤ outPtr := natBltFalseIff.mp h4
            have hOutGt : outBufMax < outPtr := by
              rcases hFail with h | h | h | h | h
              · exact False.elim (Nat.not_lt.mpr hInMax h)
              · exact False.elim (Nat.not_lt.mpr hLenMax h)
              · exact False.elim (Nat.not_lt.mpr hSumMax h)
              · exact False.elim (Nat.not_lt.mpr hOutMin h)
              · exact h
            have hC5 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
                [.localGet 2, .i32Const outBufMax, .i32GtU] =
                .normal { stack := [.i32 1], locals := ls0, mem := mem } := by
              refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const outBufMax] _ _ (execI32Const dMod fuel outBufMax _ (natBltTrueIff.mp rfl))) ?_; dsimp only
              have h := execI32GtU dMod fuel outPtr outBufMax [] ls0 mem hOutLt (natBltTrueIff.mp rfl)
              rw [natBltTrueIff.mpr hOutGt] at h; exact h
            exact ⟨ls0, by rw [execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC5)]⟩
  have ⟨_, hR⟩ := hBodyRet
  rw [hR]; rfl

private theorem execParseDcertBinOracle (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hP : 1 ≤ mem.pages)
    (hSum : inPtr + len ≤ maxDcertBytes)
    (hOutLo : outBufMin ≤ outPtr) (hOutHi : outPtr ≤ outBufMax)
    (hFuel : len + 16 ≤ fuel) :
    match parseDcertOracle (memByte mem) inPtr len with
    | none =>
      execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
        .ok [.i32 0] mem
    | some s =>
      ∃ mem',
        execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
          .ok [.i32 1] mem' ∧
        memHasDcertSummary mem' outPtr inPtr s ∧
        memPreservesRange mem mem' 0 outPtr ∧
        memPreservesRange mem mem' (outPtr + 40) pageBytes := by
  have hInMax : inPtr ≤ maxDcertBytes := Nat.le_trans (Nat.le_add_right inPtr len) hSum
  have hLenMax : len ≤ maxDcertBytes := Nat.le_trans (Nat.le_add_left len inPtr) hSum
  have hInLt := natLtU32OfLe32768 hInMax
  have hLenLt := natLtU32OfLe32768 hLenMax
  have hSumLt := natLtU32OfLe32768 hSum
  have hOutLt : outPtr < u32Mod := ltU32OfLe65536 (Nat.le_trans hOutHi (natBleTrueIff outBufMax pageBytes |>.mp rfl))
  let ls0 : List WVal := mkParseLocals inPtr len outPtr 0 0 0 0 0 0 0 { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 }
  have hExecRet0 : ∀ (loc : List WVal) (m' : WMem),
      execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } fnParseDcertBin.body =
        .ret { stack := [.i32 0], locals := loc, mem := m' } →
      execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
        .ok [.i32 0] m' := by
    intro loc m' hRes
    change (match execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } fnParseDcertBin.body with
      | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => _ | .outOfFuel => _) = _
    rw [hRes]; rfl
  have hExecNorm1 : ∀ (loc : List WVal) (m' : WMem),
      execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } fnParseDcertBin.body =
        .normal { stack := [.i32 1], locals := loc, mem := m' } →
      execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
        .ok [.i32 1] m' := by
    intro loc m' hRes
    change (match execInstrs dMod fuel { stack := [], locals := ls0, mem := mem } fnParseDcertBin.body with
      | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => _ | .outOfFuel => _) = _
    rw [hRes]; rfl
  -- First 5 bounds checks all pass
  have hG1 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      (wRetZeroIf [.localGet 0, .i32Const maxDcertBytes, .i32GtU]) = .normal { stack := [], locals := ls0, mem := mem } := by
    apply execWRetZeroIfFalse
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32GtU dMod fuel inPtr maxDcertBytes [] ls0 mem hInLt (natBltTrueIff.mp rfl); rw [natBltFalseIff.mpr hInMax] at h; exact h
  have hG2 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      (wRetZeroIf [.localGet 1, .i32Const maxDcertBytes, .i32GtU]) = .normal { stack := [], locals := ls0, mem := mem } := by
    apply execWRetZeroIfFalse
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32GtU dMod fuel len maxDcertBytes [] ls0 mem hLenLt (natBltTrueIff.mp rfl); rw [natBltFalseIff.mpr hLenMax] at h; exact h
  have hG3 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      (wRetZeroIf [.localGet 0, .localGet 1, .i32Add, .i32Const maxDcertBytes, .i32GtU]) = .normal { stack := [], locals := ls0, mem := mem } := by
    apply execWRetZeroIfFalse
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel inPtr len [] ls0 mem hInLt hLenLt hSumLt)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const maxDcertBytes] _ _ (execI32Const dMod fuel maxDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32GtU dMod fuel (inPtr + len) maxDcertBytes [] ls0 mem hSumLt (natBltTrueIff.mp rfl); rw [natBltFalseIff.mpr hSum] at h; exact h
  have hG4 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      (wRetZeroIf [.localGet 2, .i32Const outBufMin, .i32LtU]) = .normal { stack := [], locals := ls0, mem := mem } := by
    apply execWRetZeroIfFalse
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const outBufMin] _ _ (execI32Const dMod fuel outBufMin _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32LtU dMod fuel outPtr outBufMin [] ls0 mem hOutLt (natBltTrueIff.mp rfl); rw [natBltFalseIff.mpr hOutLo] at h; exact h
  have hG5 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      (wRetZeroIf [.localGet 2, .i32Const outBufMax, .i32GtU]) = .normal { stack := [], locals := ls0, mem := mem } := by
    apply execWRetZeroIfFalse
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 2] _ _ (execLocalGet dMod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const outBufMax] _ _ (execI32Const dMod fuel outBufMax _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    have h := execI32GtU dMod fuel outPtr outBufMax [] ls0 mem hOutLt (natBltTrueIff.mp rfl); rw [natBltFalseIff.mpr hOutHi] at h; exact h
  have hC6 : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
      [.localGet 1, .i32Const minDcertBytes, .i32LtU] =
      .normal { stack := [.i32 (cond (Nat.blt len minDcertBytes) 1 0)], locals := ls0, mem := mem } := by
    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const minDcertBytes] _ _ (execI32Const dMod fuel minDcertBytes _ (natBltTrueIff.mp rfl))) ?_; dsimp only
    exact execI32LtU dMod fuel len minDcertBytes [] ls0 mem hLenLt (natBltTrueIff.mp rfl)
  unfold parseDcertOracle
  rw [natBleOfLe hInMax, natBleOfLe hLenMax, natBleOfLe hSum]
  dsimp only [Bool.true_and]
  cases hMin : Nat.ble minDcertBytes len with
  | false =>
    dsimp only [cond]
    rw [natBltTrueIff.mpr (natBleFalseLt hMin)] at hC6
    exact hExecRet0 ls0 mem
      (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hC6)])
  | true =>
    dsimp only [cond]
    have hLen50 : minDcertBytes ≤ len := (natBleTrueIff minDcertBytes len).mp hMin
    have hLen32 : 32 ≤ len := Nat.le_trans (natBleTrueIff 32 50 |>.mp rfl) hLen50
    rw [natBltFalseIff.mpr hLen50] at hC6
    have hG6 := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hC6
    -- Magic check (6 bytes)
    have hM0 := execMagicByteGuard fuel 0 68 inPtr ls0 mem hP rfl hInMax (Nat.zero_le 32) (natBltTrueIff.mp rfl)
    rw [Nat.add_zero] at hM0
    have hM1 := execMagicByteGuard fuel 1 67 inPtr ls0 mem hP rfl hInMax (natBleTrueIff 1 32 |>.mp rfl) (natBltTrueIff.mp rfl)
    have hM2 := execMagicByteGuard fuel 2 69 inPtr ls0 mem hP rfl hInMax (natBleTrueIff 2 32 |>.mp rfl) (natBltTrueIff.mp rfl)
    have hM3 := execMagicByteGuard fuel 3 82 inPtr ls0 mem hP rfl hInMax (natBleTrueIff 3 32 |>.mp rfl) (natBltTrueIff.mp rfl)
    have hM4 := execMagicByteGuard fuel 4 84 inPtr ls0 mem hP rfl hInMax (natBleTrueIff 4 32 |>.mp rfl) (natBltTrueIff.mp rfl)
    have hM5 := execMagicByteGuard fuel 5 1 inPtr ls0 mem hP rfl hInMax (natBleTrueIff 5 32 |>.mp rfl) (natBltTrueIff.mp rfl)
    unfold magicOkOracle
    cases hb0 : natEq (memByte mem inPtr) 68 with
    | false =>
      rw [hb0] at hM0; dsimp only [Bool.false_and, cond] at hM0 ⊢
      exact hExecRet0 ls0 mem
        (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeqRet hM0])
    | true =>
      rw [hb0] at hM0; dsimp only [Bool.true_and, cond] at hM0 ⊢
      cases hb1 : natEq (memByte mem (inPtr + 1)) 67 with
      | false =>
        rw [hb1] at hM1; dsimp only [Bool.false_and, cond] at hM1 ⊢
        exact hExecRet0 ls0 mem
          (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeqRet hM1])
      | true =>
        rw [hb1] at hM1; dsimp only [Bool.true_and, cond] at hM1 ⊢
        cases hb2 : natEq (memByte mem (inPtr + 2)) 69 with
        | false =>
          rw [hb2] at hM2; dsimp only [Bool.false_and, cond] at hM2 ⊢
          exact hExecRet0 ls0 mem
            (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeqRet hM2])
        | true =>
          rw [hb2] at hM2; dsimp only [Bool.true_and, cond] at hM2 ⊢
          cases hb3 : natEq (memByte mem (inPtr + 3)) 82 with
          | false =>
            rw [hb3] at hM3; dsimp only [Bool.false_and, cond] at hM3 ⊢
            exact hExecRet0 ls0 mem
              (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeqRet hM3])
          | true =>
            rw [hb3] at hM3; dsimp only [Bool.true_and, cond] at hM3 ⊢
            cases hb4 : natEq (memByte mem (inPtr + 4)) 84 with
            | false =>
              rw [hb4] at hM4; dsimp only [Bool.false_and, cond] at hM4 ⊢
              exact hExecRet0 ls0 mem
                (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeqRet hM4])
            | true =>
              rw [hb4] at hM4; dsimp only [Bool.true_and, cond] at hM4 ⊢
              cases hb5 : natEq (memByte mem (inPtr + 5)) 1 with
              | false =>
                rw [hb5] at hM5; dsimp only [cond] at hM5 ⊢
                exact hExecRet0 ls0 mem
                  (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeq hM4, execSeqRet hM5])
              | true =>
                rw [hb5] at hM5; dsimp only [cond] at hM5 ⊢
                -- Version check
                let ver := readU32Oracle (memByte mem) (inPtr + 6)
                have hLoadV := loadU32LEOfBound hP (lePageBytesOfMax hInMax (natBleTrueIff 6 32 |>.mp rfl))
                have hCondV : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
                    [.localGet 0, .i32Load 6, .i32Const 1, .i32Ne] =
                    .normal { stack := [.i32 (cond (!natEq ver 1) 1 0)], locals := ls0, mem := mem } := by
                  refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 6] _ _ (execI32Load dMod fuel 6 inPtr _ [] ls0 mem hInLt hLoadV)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 1] _ _ (execI32Const dMod fuel 1 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                  exact execI32Ne dMod fuel ver 1 [] ls0 mem (readU32OracleLt mem (inPtr + 6)) (natBltTrueIff.mp rfl)
                cases hVer : natEq (readU32Oracle (memByte mem) (inPtr + 6)) 1 with
                | false =>
                  dsimp only [ver] at hCondV; rw [hVer] at hCondV; dsimp only [Bool.not_false, cond] at hCondV ⊢
                  exact hExecRet0 ls0 mem
                    (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeq hM4, execSeq hM5, execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls0 mem hCondV)])
                | true =>
                  dsimp only [ver] at hCondV; rw [hVer] at hCondV; dsimp only [Bool.not_true, cond] at hCondV ⊢
                  have hVerEq : readU32Oracle (memByte mem) (inPtr + 6) = 1 := natEqTrueIff.mp hVer
                  have hGV := execWRetZeroIfFalse dMod fuel _ [] ls0 mem hCondV
                  -- Header fields
                  let rootId := readU32Oracle (memByte mem) (inPtr + 10)
                  let declCount := readU32Oracle (memByte mem) (inPtr + 14)
                  let payloadEnd := inPtr + (len - 32)
                  let startPos := inPtr + 18
                  have hPbGe18 : 18 ≤ len - 32 := natLtOfSub (by rw [Nat.add_comm]; exact hLen50)
                  have hStartLe : startPos ≤ payloadEnd := Nat.add_le_add_left hPbGe18 inPtr
                  have hPeMax : payloadEnd ≤ maxDcertBytes := Nat.le_trans (Nat.add_le_add_left (natSubLeLeft len 32) inPtr) hSum
                  have hPeLt := natLtU32OfLe32768 hPeMax
                  have hStartLt := natLtU32OfLe32768 (Nat.le_trans hStartLe hPeMax)
                  have hPbLt : len - 32 < u32Mod := Nat.lt_of_le_of_lt (natSubLeLeft len 32) hLenLt
                  let acc0 : DeclTallies := { defs := 0, thms := 0, inds := 0, offers := 0, readings := 0 }
                  let ls1 : List WVal := mkParseLocals inPtr len outPtr startPos payloadEnd rootId declCount declCount 0 0 acc0
                  have hHdr : execInstrs dMod fuel { stack := [], locals := ls0, mem := mem }
                      [.localGet 0, .i32Load 10, .localSet 5,
                       .localGet 0, .i32Load 14, .localTee 6, .localSet 7,
                       .localGet 0, .localGet 1, .i32Const 32, .i32Sub, .i32Add, .localSet 4,
                       .localGet 0, .i32Const 18, .i32Add, .localSet 3] =
                      .normal { stack := [], locals := ls1, mem := mem } := by
                    have hLd10 := loadU32LEOfBound hP (lePageBytesOfMax hInMax (natBleTrueIff 10 32 |>.mp rfl))
                    have hLd14 := loadU32LEOfBound hP (lePageBytesOfMax hInMax (natBleTrueIff 14 32 |>.mp rfl))
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 10] _ _ (execI32Load dMod fuel 10 inPtr _ [] ls0 mem hInLt hLd10)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 5] _ _ (execLocalSet dMod fuel 5 (.i32 rootId) [] ls0 _ mem rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Load 14] _ _ (execI32Load dMod fuel 14 inPtr _ [] _ mem hInLt hLd14)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localTee 6] _ _ (execLocalTee dMod fuel 6 (.i32 declCount) [] _ _ mem rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 7] _ _ (execLocalSet dMod fuel 7 (.i32 declCount) [] _ _ mem rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 1] _ _ (execLocalGet dMod fuel 1 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 32] _ _ (execI32Const dMod fuel 32 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Sub] _ _ (execI32Sub dMod fuel len 32 _ _ mem hLenLt hLen32)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel inPtr (len - 32) [] _ mem hInLt hPbLt hPeLt)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localSet 4] _ _ (execLocalSet dMod fuel 4 (.i32 payloadEnd) [] _ _ mem rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 0] _ _ (execLocalGet dMod fuel 0 _ rfl)) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Const 18] _ _ (execI32Const dMod fuel 18 _ (natBltTrueIff.mp rfl))) ?_; dsimp only
                    refine Eq.trans (execInstrSeq dMod fuel _ [.i32Add] _ _ (execI32Add dMod fuel inPtr 18 [] _ mem hInLt (natBltTrueIff.mp rfl) hStartLt)) ?_; dsimp only
                    exact execLocalSet dMod fuel 3 (.i32 startPos) [] _ ls1 mem rfl
                  have hRemLeLen : payloadEnd - startPos ≤ len := by
                    have h1 : payloadEnd - startPos ≤ payloadEnd - inPtr := natSubLeSubLeft (Nat.le_add_right inPtr 18)
                    have h2 : payloadEnd - inPtr = len - 32 := natAddSubCancelLeft inPtr (len - 32)
                    exact Nat.le_trans h1 (h2 ▸ natSubLeLeft len 32)
                  have hLoopFuel : payloadEnd - startPos + 9 ≤ fuel :=
                    Nat.le_trans (Nat.add_le_add hRemLeLen (natBleTrueIff 9 16 |>.mp rfl)) hFuel
                  have hTB0 : talliesBound acc0 (payloadEnd - startPos) := by
                    have hLt := Nat.lt_of_le_of_lt hRemLeLen hLenLt
                    rw [← Nat.zero_add (payloadEnd - startPos)] at hLt
                    exact ⟨hLt, hLt, hLt, hLt, hLt⟩
                  have hLoop := execParseDeclsLoop mem inPtr len outPtr payloadEnd rootId declCount hP hPeMax
                    (payloadEnd - startPos) fuel declCount startPos 0 0 acc0 hStartLe (Nat.le_refl _) hLoopFuel (readU32OracleLt mem (inPtr + 14)) hTB0
                  cases hRes : parseDeclsLoop (memByte mem) payloadEnd (payloadEnd - startPos) declCount startPos acc0 with
                  | none =>
                    rw [hRes] at hLoop; dsimp only
                    have ⟨lsOut, hL⟩ := hLoop
                    exact hExecRet0 lsOut mem
                      (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeq hM4, execSeq hM5, execSeq hGV, execSeq hHdr, execSeqRet (execBlockRet dMod fuel _ _ _ hL)])
                  | some pair =>
                    cases pair with
                    | mk endCur acc' =>
                      rw [hRes] at hLoop; dsimp only
                      have ⟨tag', tmp', hL, hTB'⟩ := hLoop
                      have ⟨_, hEndHi⟩ := parseDeclsLoopProgress (memByte mem) payloadEnd _ _ _ _ _ _ hStartLe hRes
                      have hEndCurLt := natLtU32OfLe32768 (Nat.le_trans hEndHi hPeMax)
                      let ls2 : List WVal := mkParseLocals inPtr len outPtr endCur payloadEnd rootId declCount 0 tag' tmp' acc'
                      have hCondEnd : execInstrs dMod fuel { stack := [], locals := ls2, mem := mem }
                          [.localGet 3, .localGet 4, .i32Ne] =
                          .normal { stack := [.i32 (cond (!natEq endCur payloadEnd) 1 0)], locals := ls2, mem := mem } := by
                        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 3] _ _ (execLocalGet dMod fuel 3 _ rfl)) ?_; dsimp only
                        refine Eq.trans (execInstrSeq dMod fuel _ [.localGet 4] _ _ (execLocalGet dMod fuel 4 _ rfl)) ?_; dsimp only
                        exact execI32Ne dMod fuel endCur payloadEnd [] ls2 mem hEndCurLt hPeLt
                      cases hEqEnd : natEq endCur payloadEnd with
                      | false =>
                        rw [hEqEnd] at hCondEnd; dsimp only [Bool.not_false, cond] at hCondEnd ⊢
                        exact hExecRet0 ls2 mem
                          (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeq hM4, execSeq hM5, execSeq hGV, execSeq hHdr, execSeq (execBlockBranch0 dMod fuel _ _ _ hL), execSeqRet (execWRetZeroIfTrue dMod fuel _ [] ls2 mem hCondEnd)])
                      | true =>
                        rw [hEqEnd] at hCondEnd; dsimp only [Bool.not_true, cond] at hCondEnd ⊢
                        have hEndEq : endCur = payloadEnd := natEqTrueIff.mp hEqEnd
                        have hGE := execWRetZeroIfFalse dMod fuel _ [] ls2 mem hCondEnd
                        have ⟨hD, hT, hI, hO, hR⟩ := talliesBoundLtU32 hTB'
                        have ⟨mem', hSt, hSumM, hPresL, hPresR⟩ := execStoreSummary10 mem fuel inPtr len outPtr payloadEnd rootId declCount tag' tmp' acc'
                          hP hOutHi hLen32 hLenLt rfl hPeLt (readU32OracleLt mem (inPtr + 10)) (readU32OracleLt mem (inPtr + 14)) hD hT hI hO hR
                        have hLs2Eq : ls2 = mkParseLocals inPtr len outPtr payloadEnd payloadEnd rootId declCount 0 tag' tmp' acc' := by
                          dsimp only [ls2]; rw [hEndEq]
                        rw [← hLs2Eq] at hSt
                        refine ⟨mem', ?_, ?_, hPresL, hPresR⟩
                        · exact hExecNorm1 ls2 mem'
                            (by rw [fnParseDcertBinBodyEq, execSeq hG1, execSeq hG2, execSeq hG3, execSeq hG4, execSeq hG5, execSeq hG6, execSeq hM0, execSeq hM1, execSeq hM2, execSeq hM3, execSeq hM4, execSeq hM5, execSeq hGV, execSeq hHdr, execSeq (execBlockBranch0 dMod fuel _ _ _ hL), execSeq hGE]; exact hSt)
                        · rw [hVerEq]; exact hSumM

/-! ### 7.7 Main Public Operational Refinement Theorem & Fail-Closed Corollaries -/

/-- **Main A4 Operational Refinement Theorem (`#[]` zero axioms):**
    On any valid 1-page memory and in-bounds input/output buffers (`inPtr + len ≤ 32768`,
    `outBufMin ≤ outPtr ≤ outBufMax`) with linear fuel `len + 16 ≤ fuel`, executing the
    compiled WebAssembly 1.0 module `dcertParserWasmModule` (`parse_dcert_bin`) matches the
    pure byte-list `DCERT\x01` specification `parseDcertSpec (memSlice mem inPtr len)`:
    - If `parseDcertSpec` returns `some s`, WASM returns `1`, writes the exact 10-word
      `DcertSummary` record at `[outPtr, outPtr + 40)`, and preserves all bytes outside
      `[outPtr, outPtr + 40)`.
    - If `parseDcertSpec` returns `none`, WASM returns `0` with **zero memory mutation**. -/
theorem dcertParserWasm_refines_parseDcertSpec (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hP : 1 ≤ mem.pages)
    (hSum : inPtr + len ≤ maxDcertBytes)
    (hOutLo : outBufMin ≤ outPtr) (hOutHi : outPtr ≤ outBufMax)
    (hFuel : len + 16 ≤ fuel) :
    match parseDcertSpec (memSlice mem inPtr len) with
    | none =>
      execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
        .ok [.i32 0] mem
    | some s =>
      ∃ mem',
        execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
          .ok [.i32 1] mem' ∧
        memHasDcertSummary mem' outPtr inPtr s ∧
        memPreservesRange mem mem' 0 outPtr ∧
        memPreservesRange mem mem' (outPtr + 40) pageBytes := by
  have hMain := execParseDcertBinOracle mem fuel inPtr len outPtr hP hSum hOutLo hOutHi hFuel
  have hIn : inPtr ≤ maxDcertBytes := Nat.le_trans (Nat.le_add_right inPtr len) hSum
  have hLen : len ≤ maxDcertBytes := Nat.le_trans (Nat.le_add_left len inPtr) hSum
  have hShift := parseDcertOracleMemSliceEq mem inPtr len hIn hLen hSum
  rw [hShift] at hMain
  cases hS : parseDcertSpec (memSlice mem inPtr len) with
  | none =>
    rw [hS] at hMain; exact hMain
  | some s =>
    rw [hS] at hMain
    exact hMain

/-- Bounds/overflow fail-closed theorem: out-of-range `inPtr`, `len`, `inPtr + len`, or
    `outPtr` returns `0` immediately with zero memory reads or writes (for ANY fuel). -/
theorem dcertParserWasm_bounds_overflow_fails_closed (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hInLt : inPtr < u32Mod) (hLenLt : len < u32Mod) (hOutLt : outPtr < u32Mod)
    (hFail : maxDcertBytes < inPtr ∨ maxDcertBytes < len ∨ maxDcertBytes < inPtr + len ∨
             outPtr < outBufMin ∨ outBufMax < outPtr) :
    execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
      .ok [.i32 0] mem :=
  execParseDcertBinBoundsFail mem fuel inPtr len outPtr hInLt hLenLt hOutLt hFail

/-- Truncated input (`len < 50`) fails closed with return code `0` and zero memory mutation. -/
theorem dcertParserWasm_truncated_fails_closed (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hP : 1 ≤ mem.pages)
    (hSum : inPtr + len ≤ maxDcertBytes)
    (hOutLo : outBufMin ≤ outPtr) (hOutHi : outPtr ≤ outBufMax)
    (hFuel : len + 16 ≤ fuel)
    (hShort : len < minDcertBytes) :
    execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
      .ok [.i32 0] mem := by
  have hMain := execParseDcertBinOracle mem fuel inPtr len outPtr hP hSum hOutLo hOutHi hFuel
  have hNone : parseDcertOracle (memByte mem) inPtr len = none := by
    unfold parseDcertOracle
    rw [natBleFalseOfLt hShort, Bool.and_false]; rfl
  rw [hNone] at hMain; exact hMain

/-- Invalid magic bytes (`≠ "DCERT\x01"`) fail closed with return code `0` and zero memory mutation. -/
theorem dcertParserWasm_bad_magic_fails_closed (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hP : 1 ≤ mem.pages)
    (hSum : inPtr + len ≤ maxDcertBytes)
    (hOutLo : outBufMin ≤ outPtr) (hOutHi : outPtr ≤ outBufMax)
    (hFuel : len + 16 ≤ fuel)
    (hBad : magicOkOracle (memByte mem) inPtr = false) :
    execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
      .ok [.i32 0] mem := by
  have hMain := execParseDcertBinOracle mem fuel inPtr len outPtr hP hSum hOutLo hOutHi hFuel
  have hNone : parseDcertOracle (memByte mem) inPtr len = none := by
    unfold parseDcertOracle
    cases Nat.ble inPtr maxDcertBytes && Nat.ble len maxDcertBytes &&
          Nat.ble (inPtr + len) maxDcertBytes && Nat.ble minDcertBytes len with
    | false => rfl
    | true => dsimp only [cond]; rw [hBad]
  rw [hNone] at hMain; exact hMain

/-- Any spec-rejected input (including trailing bytes, bad UTF-8, unsorted taint sets,
    unknown tags, arity `> 256`, or truncated ASTs) fails closed with `0` and zero writes. -/
theorem dcertParserWasm_reject_fails_closed (mem : WMem) (fuel inPtr len outPtr : Nat)
    (hP : 1 ≤ mem.pages)
    (hSum : inPtr + len ≤ maxDcertBytes)
    (hOutLo : outBufMin ≤ outPtr) (hOutHi : outPtr ≤ outBufMax)
    (hFuel : len + 16 ≤ fuel)
    (hNone : parseDcertSpec (memSlice mem inPtr len) = none) :
    execModule dcertParserWasmModule fuel expBytesParseDcertBin [.i32 inPtr, .i32 len, .i32 outPtr] mem =
      .ok [.i32 0] mem := by
  have hMain := dcertParserWasm_refines_parseDcertSpec mem fuel inPtr len outPtr hP hSum hOutLo hOutHi hFuel
  rw [hNone] at hMain; exact hMain

end Dao.Alignment.Runtime.DcertWasmParser
