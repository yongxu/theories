import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics

set_option autoImplicit false
set_option genInjectivity false

/-!
# WebAssembly 1.0 binary encoder, decoder, and opcode scanner

**Main theorem.** `encodeModuleZeroFloatAndNoImports`: Encoding any well-formed integer-only module omits the import section, decodes back identically, and passes the zero-float byte scanner.

**Proved inside this model:**
Exact WASM 1.0 binary encoder and LEB128/module decoder, roundtrip theorem
`decodeModuleEncodeModule`, and byte-level zero-import / zero-float scanner `scanWasmZeroFloat`.

**External assumptions & scope:**
Covers well-formed integer-only modules emitted by `encodeModule`; arbitrary invalid WASM inputs
are rejected conservatively by returning `none` / `false`.

**Contract:** `Init`-only; zero dependency on `VerdictKernel`.
-/

namespace Dao.Alignment.Runtime.WasmCodec

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics

/-! ## 4. Exact WASM 1.0 Binary Encoder, Decoder & Byte-Level Zero-Import / Zero-Float Proofs -/

def encodeUlebAux : Nat → Nat → List Nat
  | 0, n => [n % 128]
  | fuel + 1, n =>
    cond (Nat.blt n 128) [n] ((n % 128 + 128) :: encodeUlebAux fuel (n / 128))

def encodeUleb (n : Nat) : List Nat := encodeUlebAux 16 n

def encodeSlebNonNegAux : Nat → Nat → List Nat
  | 0, v => [v % 64]
  | fuel + 1, v =>
    let b := v % 128
    let v' := v / 128
    cond (natEq v' 0 && Nat.blt b 64) [b] ((b + 128) :: encodeSlebNonNegAux fuel v')

def encodeSlebNegAux : Nat → Nat → List Nat
  | 0, v => [127 - (v % 64)]
  | fuel + 1, v =>
    let r := v % 128
    let b := 127 - r
    let v' := v / 128
    cond (natEq v' 0 && Nat.blt r 64) [b] ((b + 128) :: encodeSlebNegAux fuel v')

def encodeSleb32 (n : Nat) : List Nat :=
  let u := i32Mask n
  cond (Nat.blt u i32SignThreshold)
    (encodeSlebNonNegAux 12 u)
    (encodeSlebNegAux 12 (u32Mod - u - 1))

def encodeSleb64 (n : Nat) : List Nat :=
  let u := i64Mask n
  cond (Nat.blt u i64SignThreshold)
    (encodeSlebNonNegAux 12 u)
    (encodeSlebNegAux 12 (u64Mod - u - 1))

def encodeValType : WValType → Nat
  | .i32 => 0x7f
  | .i64 => 0x7e

def encodeBlockType : WBlockType → Nat
  | .empty => 0x40
  | .val t => encodeValType t

def instrOpcodeByte : WInstr → Nat
  | .unreachable => 0x00
  | .nop => 0x01
  | .block _ _ => 0x02
  | .loop _ _ => 0x03
  | .ifElse _ _ _ => 0x04
  | .br _ => 0x0c
  | .brIf _ => 0x0d
  | .ret => 0x0f
  | .call _ => 0x10
  | .drop => 0x1a
  | .select => 0x1b
  | .localGet _ => 0x20
  | .localSet _ => 0x21
  | .localTee _ => 0x22
  | .i32Load _ => 0x28
  | .i64Load _ => 0x29
  | .i32Store _ => 0x36
  | .i64Store _ => 0x37
  | .i32Const _ => 0x41
  | .i64Const _ => 0x42
  | .i32Eqz => 0x45
  | .i32Eq => 0x46
  | .i32Ne => 0x47
  | .i32LtU => 0x49
  | .i32GtU => 0x4b
  | .i32LeU => 0x4d
  | .i32GeU => 0x4f
  | .i64Eqz => 0x50
  | .i64Eq => 0x51
  | .i64Ne => 0x52
  | .i64LtU => 0x54
  | .i64GtU => 0x56
  | .i64LeU => 0x58
  | .i64GeU => 0x5a
  | .i32Add => 0x6a
  | .i32Sub => 0x6b
  | .i32Mul => 0x6c
  | .i32And => 0x71
  | .i32Or => 0x72
  | .i32Xor => 0x73
  | .i32Shl => 0x74
  | .i32ShrU => 0x76
  | .i64Add => 0x7c
  | .i64Sub => 0x7d
  | .i64Mul => 0x7e
  | .i64DivU => 0x80
  | .i64RemU => 0x82
  | .i64And => 0x83
  | .i64Or => 0x84
  | .i64Xor => 0x85
  | .i64Shl => 0x86
  | .i64ShrU => 0x88
  | .i32WrapI64 => 0xa7

mutual
  def encodeInstr : WInstr → List Nat
    | .unreachable => [0x00]
    | .nop => [0x01]
    | .block bt body => [0x02, encodeBlockType bt] ++ encodeInstrs body ++ [0x0b]
    | .loop bt body => [0x03, encodeBlockType bt] ++ encodeInstrs body ++ [0x0b]
    | .ifElse bt tb eb =>
      let head := [0x04, encodeBlockType bt] ++ encodeInstrs tb
      cond eb.isEmpty (head ++ [0x0b]) (head ++ [0x05] ++ encodeInstrs eb ++ [0x0b])
    | .br d => [0x0c] ++ encodeUleb d
    | .brIf d => [0x0d] ++ encodeUleb d
    | .ret => [0x0f]
    | .call fIdx => [0x10] ++ encodeUleb fIdx
    | .drop => [0x1a]
    | .select => [0x1b]
    | .localGet idx => [0x20] ++ encodeUleb idx
    | .localSet idx => [0x21] ++ encodeUleb idx
    | .localTee idx => [0x22] ++ encodeUleb idx
    | .i32Load offset => [0x28, 0x00] ++ encodeUleb offset
    | .i64Load offset => [0x29, 0x00] ++ encodeUleb offset
    | .i32Store offset => [0x36, 0x00] ++ encodeUleb offset
    | .i64Store offset => [0x37, 0x00] ++ encodeUleb offset
    | .i32Const v => [0x41] ++ encodeSleb32 v
    | .i64Const v => [0x42] ++ encodeSleb64 v
    | .i32Eqz => [0x45]
    | .i32Eq => [0x46]
    | .i32Ne => [0x47]
    | .i32LtU => [0x49]
    | .i32GtU => [0x4b]
    | .i32LeU => [0x4d]
    | .i32GeU => [0x4f]
    | .i64Eqz => [0x50]
    | .i64Eq => [0x51]
    | .i64Ne => [0x52]
    | .i64LtU => [0x54]
    | .i64GtU => [0x56]
    | .i64LeU => [0x58]
    | .i64GeU => [0x5a]
    | .i32Add => [0x6a]
    | .i32Sub => [0x6b]
    | .i32Mul => [0x6c]
    | .i32And => [0x71]
    | .i32Or => [0x72]
    | .i32Xor => [0x73]
    | .i32Shl => [0x74]
    | .i32ShrU => [0x76]
    | .i64Add => [0x7c]
    | .i64Sub => [0x7d]
    | .i64Mul => [0x7e]
    | .i64DivU => [0x80]
    | .i64RemU => [0x82]
    | .i64And => [0x83]
    | .i64Or => [0x84]
    | .i64Xor => [0x85]
    | .i64Shl => [0x86]
    | .i64ShrU => [0x88]
    | .i32WrapI64 => [0xa7]

  def encodeInstrs : List WInstr → List Nat
    | [] => []
    | i :: rest => encodeInstr i ++ encodeInstrs rest
end

private def encodeListWith {α : Type} (f : α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => f x ++ encodeListWith f xs

def encodeVec {α : Type} (f : α → List Nat) (xs : List α) : List Nat :=
  encodeUleb xs.length ++ encodeListWith f xs

def encodeFuncType (ft : WFuncType) : List Nat :=
  [0x60] ++ encodeVec (fun t => [encodeValType t]) ft.params ++ encodeVec (fun t => [encodeValType t]) ft.results

def encodeLimits (minPages : Nat) : Option Nat → List Nat
  | none => [0x00] ++ encodeUleb minPages
  | some maxPages => [0x01] ++ encodeUleb minPages ++ encodeUleb maxPages

def encodeExportDesc : WExportDesc → List Nat
  | .func idx => [0x00] ++ encodeUleb idx
  | .memory idx => [0x02] ++ encodeUleb idx

def encodeExport (e : WExport) : List Nat :=
  encodeUleb e.name.length ++ e.name ++ encodeExportDesc e.desc

def encodeLocals (ls : List WValType) : List Nat :=
  encodeUleb ls.length ++ encodeListWith (fun t => [1, encodeValType t]) ls

def encodeFuncBody (fn : WFunc) : List Nat :=
  let body := encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]
  encodeUleb body.length ++ body

def encodeSection (id : Nat) (payload : List Nat) : List Nat :=
  id :: encodeUleb payload.length ++ payload

def wasmMagicHeader : List Nat := [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]

def encodeModule (m : WModule) : List Nat :=
  let typeSec := encodeSection 1 (encodeVec encodeFuncType m.types)
  let funcSec := encodeSection 3 (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let memSec := encodeSection 5 (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)
  let exportSec := encodeSection 7 (encodeVec encodeExport m.exports)
  let codeSec := encodeSection 10 (encodeVec encodeFuncBody m.funcs)
  wasmMagicHeader ++ typeSec ++ funcSec ++ memSec ++ exportSec ++ codeSec

/-! ### Float-Opcode & Import-Section Predicates + Structural Scanner/Decoder -/

def isFloatValTypeByte (b : Nat) : Bool :=
  natEq b 0x7d || natEq b 0x7c

def isFloatOpcodeByte (b : Nat) : Bool :=
  natEq b 0x2a || natEq b 0x2b || natEq b 0x38 || natEq b 0x39 ||
  natEq b 0x43 || natEq b 0x44 ||
  (Nat.ble 0x5b b && Nat.ble b 0x66) ||
  (Nat.ble 0x8b b && Nat.ble b 0xa6) ||
  (Nat.ble 0xa8 b && Nat.ble b 0xbf) ||
  (Nat.ble 0xfc b && Nat.ble b 0xfe)

theorem instrOpcodeByteNotFloat (i : WInstr) : isFloatOpcodeByte (instrOpcodeByte i) = false := by
  cases i <;> rfl

theorem valTypeByteNotFloat (t : WValType) : isFloatValTypeByte (encodeValType t) = false := by
  cases t <;> rfl

theorem blockTypeByteNotFloat (bt : WBlockType) : isFloatValTypeByte (encodeBlockType bt) = false := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

/-! ### Byte-Level Decoder (`decodeUleb`, `decodeSleb32`/`64`, `decodeModule`) -/

def decodeUlebAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 128)
      (some (acc + b * mul, rest))
      (cond (Nat.blt b 256)
        (decodeUlebAux fuel rest (acc + (b - 128) * mul) (mul * 128))
        none)

def decodeUleb (bs : List Nat) : Option (Nat × List Nat) :=
  decodeUlebAux 17 bs 0 1

def decodeSlebNonNegAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 64)
      (some (acc + b * mul, rest))
      (cond (Nat.blt b 128)
        (none)
        (cond (Nat.blt b 256)
          (decodeSlebNonNegAux fuel rest (acc + (b - 128) * mul) (mul * 128))
          none))

def decodeSlebNegAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 64)
      none
      (cond (Nat.blt b 128)
        (some (acc + (127 - b) * mul, rest))
        (cond (Nat.blt b 256)
          (decodeSlebNegAux fuel rest (acc + (127 - (b - 128)) * mul) (mul * 128))
          none))

def decodeSlebSignedAux : Nat → List Nat → Option (Bool × Nat × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: rest =>
    cond (Nat.blt b 64)
      (some (false, b, rest))
      (cond (Nat.blt b 128)
        (some (true, 127 - b, rest))
        (cond (Nat.blt b 256)
          (let low := b - 128
           match decodeSlebSignedAux fuel rest with
           | none => none
           | some (false, mag, rem) => some (false, low + 128 * mag, rem)
           | some (true, compMag, rem) =>
             some (true, (127 - low) + 128 * compMag, rem))
          none))

def decodeSleb32 (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeSlebSignedAux 13 bs with
  | some (false, v, rest) => cond (Nat.blt v i32SignThreshold) (some (v, rest)) none
  | some (true, comp, rest) =>
    cond (Nat.blt comp i32SignThreshold) (some (u32Mod - 1 - comp, rest)) none
  | none => none

def decodeSleb64 (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeSlebSignedAux 13 bs with
  | some (false, v, rest) => cond (Nat.blt v i64SignThreshold) (some (v, rest)) none
  | some (true, comp, rest) =>
    cond (Nat.blt comp i64SignThreshold) (some (u64Mod - 1 - comp, rest)) none
  | none => none

private theorem decodeUlebAuxStep (fuel : Nat) (n : Nat) (rest : List Nat) (acc mul : Nat)
    (hSmall : n < pow2 (7 * fuel)) :
    decodeUlebAux (fuel + 1) (encodeUlebAux fuel n ++ rest) acc mul =
      some (acc + n * mul, rest) := by
  induction fuel generalizing n acc mul with
  | zero =>
    rw [Nat.mul_zero] at hSmall
    have hn0 : n = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hSmall) (Nat.zero_le n)
    rw [hn0]
    unfold encodeUlebAux decodeUlebAux
    dsimp only [List.cons_append, List.nil_append]
    rw [Nat.zero_mul, Nat.add_zero]
    rfl
  | succ fuel ih =>
    unfold encodeUlebAux
    cases hLt : Nat.blt n 128 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      unfold decodeUlebAux
      rw [hLt]
      rfl
    | false =>
      dsimp only [cond, List.cons_append]
      have hRemLt : n % 128 < 128 := Nat.mod_lt n (Nat.zero_lt_succ 127)
      have hBLt256 : n % 128 + 128 < 256 := Nat.add_lt_add_right hRemLt 128
      have hBlt128F : Nat.blt (n % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 (n % 128))
      have hBlt256T : Nat.blt (n % 128 + 128) 256 = true :=
        natBltTrueIff.mpr hBLt256
      have hDivLt : n / 128 < pow2 (7 * fuel) := by
        have h128Pos : 0 < 128 := Nat.zero_lt_succ 127
        have hD := divModDecomp h128Pos n
        have hMul : (n / 128) * 128 ≤ n :=
          Nat.le_trans (Nat.le_add_right ((n / 128) * 128) (n % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1)) = pow2 (7 * fuel) * 128 := by
          rw [Nat.mul_add 7 fuel 1, Nat.mul_one, pow2Add (7 * fuel) 7]
          rfl
        have hLtMul : (n / 128) * 128 < pow2 (7 * fuel) * 128 :=
          Nat.lt_of_le_of_lt hMul (hPowEq ▸ hSmall)
        exact ltOfMulLtMulRight hLtMul
      unfold decodeUlebAux
      rw [hBlt128F, hBlt256T]
      dsimp only [cond]
      rw [addSubCancel (n % 128) 128]
      have hRec := ih (n / 128) (acc + (n % 128) * mul) (mul * 128) hDivLt
      rw [hRec]
      have hAlg : acc + (n % 128) * mul + (n / 128) * (mul * 128) = acc + n * mul := by
        have hDecomp := divModDecomp (Nat.zero_lt_succ 127) n
        calc acc + (n % 128) * mul + (n / 128) * (mul * 128)
            = acc + ((n % 128) * mul + (n / 128) * (128 * mul)) := by
              rw [Nat.add_assoc, Nat.mul_comm mul 128]
          _ = acc + ((n % 128) * mul + ((n / 128) * 128) * mul) := by
              rw [mulAssocNat (n / 128) 128 mul]
          _ = acc + (((n / 128) * 128) * mul + (n % 128) * mul) := by
              rw [Nat.add_comm ((n % 128) * mul)]
          _ = acc + (((n / 128) * 128 + n % 128) * mul) := by
              rw [addMulSplit]
          _ = acc + n * mul := by rw [← hDecomp.1]
      rw [hAlg]

theorem decodeUlebEncodeUleb (n : Nat) (rest : List Nat) (hBound : n < pow2 112) :
    decodeUleb (encodeUleb n ++ rest) = some (n, rest) := by
  unfold decodeUleb encodeUleb
  have h := decodeUlebAuxStep 16 n rest 0 1 hBound
  rw [Nat.zero_add, Nat.mul_one] at h
  exact h

private theorem slebNonNegStep (fuel : Nat) (v : Nat) (rest : List Nat)
    (hv : v < pow2 (7 * fuel + 6)) :
    decodeSlebSignedAux (fuel + 1) (encodeSlebNonNegAux fuel v ++ rest) =
      some (false, v, rest) := by
  induction fuel generalizing v with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at hv
    have hv64 : v < 64 := hv
    unfold encodeSlebNonNegAux decodeSlebSignedAux
    rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hv64]
    dsimp only [List.cons_append, List.nil_append]
    rw [natBltTrueIff.mpr hv64]
    rfl
  | succ fuel ih =>
    unfold encodeSlebNonNegAux
    dsimp only
    cases hStop : natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      have hPair := andTrueIff.mp hStop
      have hvDiv0 : v / 128 = 0 := natEqSound hPair.1
      have hvMod64 : v % 128 < 64 := natBltTrueIff.mp hPair.2
      have hvEq : v = v % 128 := by
        have hD := (divModDecomp (Nat.zero_lt_succ 127) v).1
        rw [hvDiv0, Nat.zero_mul, Nat.zero_add] at hD
        exact hD
      unfold decodeSlebSignedAux
      rw [natBltTrueIff.mpr hvMod64]
      dsimp only [cond]
      rw [← hvEq]
    | false =>
      dsimp only [cond, List.cons_append]
      have hvModLt : v % 128 < 128 := Nat.mod_lt v (Nat.zero_lt_succ 127)
      have h64_128 : (64 : Nat) ≤ 128 := Nat.le_add_left 64 64
      have hbGe64 : Nat.blt (v % 128 + 128) 64 = false :=
        natBltFalseIff.mpr (Nat.le_trans h64_128 (Nat.le_add_left 128 (v % 128)))
      have hbGe128 : Nat.blt (v % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 (v % 128))
      have hbLt256 : Nat.blt (v % 128 + 128) 256 = true :=
        natBltTrueIff.mpr (Nat.add_lt_add_right hvModLt 128)
      have hvDivLt : v / 128 < pow2 (7 * fuel + 6) := by
        have hD := divModDecomp (Nat.zero_lt_succ 127) v
        have hMul : (v / 128) * 128 ≤ v :=
          Nat.le_trans (Nat.le_add_right ((v / 128) * 128) (v % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1) + 6) = pow2 (7 * fuel + 6) * 128 := by
          have hIdx : 7 * (fuel + 1) + 6 = (7 * fuel + 6) + 7 := by
            rw [Nat.mul_add 7 fuel 1, Nat.mul_one, Nat.add_assoc, Nat.add_comm 7 6, ← Nat.add_assoc]
          rw [hIdx, pow2Add (7 * fuel + 6) 7]
          rfl
        exact ltOfMulLtMulRight (Nat.lt_of_le_of_lt hMul (hPowEq ▸ hv))
      unfold decodeSlebSignedAux
      rw [hbGe64, hbGe128, hbLt256]
      dsimp only [cond]
      rw [addSubCancel (v % 128) 128, ih (v / 128) hvDivLt]
      dsimp only
      have hDecomp := (divModDecomp (Nat.zero_lt_succ 127) v).1
      have hAlg : v % 128 + 128 * (v / 128) = v := by
        rw [Nat.add_comm, Nat.mul_comm 128 (v / 128)]
        exact hDecomp.symm
      rw [hAlg]

private theorem slebNegStep (fuel : Nat) (v : Nat) (rest : List Nat)
    (hv : v < pow2 (7 * fuel + 6)) :
    decodeSlebSignedAux (fuel + 1) (encodeSlebNegAux fuel v ++ rest) =
      some (true, v, rest) := by
  induction fuel generalizing v with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at hv
    have hv64 : v < 64 := hv
    have hvLe127 : v ≤ 127 := Nat.le_trans (Nat.le_of_lt hv64) (Nat.le_add_right 64 63)
    unfold encodeSlebNegAux decodeSlebSignedAux
    rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hv64]
    dsimp only [List.cons_append, List.nil_append]
    have hGe64 : 64 ≤ 127 - v := by
      have hS := Nat.add_le_add_left hv64 63
      rw [Nat.add_comm 63 (v + 1)] at hS
      have hAdd : v + 64 ≤ 127 := by
        have : v + 1 + 63 = v + 64 := Nat.add_assoc v 1 63
        exact this ▸ hS
      exact leSubOfAddLe (Nat.add_comm 64 v ▸ hAdd)
    have hLt128 : 127 - v < 128 :=
      Nat.lt_of_le_of_lt (Nat.sub_le 127 v) (Nat.lt_succ_self 127)
    rw [natBltFalseIff.mpr hGe64, natBltTrueIff.mpr hLt128]
    dsimp only [cond]
    have hCancel : 127 - (127 - v) = v := by
      have h1 := addSubOfLe (Nat.sub_le 127 v)
      have h2 := addSubOfLe hvLe127
      rw [Nat.add_comm v (127 - v)] at h2
      exact addLeftCancel (h1.trans h2.symm)
    rw [hCancel]
  | succ fuel ih =>
    unfold encodeSlebNegAux
    dsimp only
    cases hStop : natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      have hPair := andTrueIff.mp hStop
      have hvDiv0 : v / 128 = 0 := natEqSound hPair.1
      have hvMod64 : v % 128 < 64 := natBltTrueIff.mp hPair.2
      have hvEq : v = v % 128 := by
        have hD := (divModDecomp (Nat.zero_lt_succ 127) v).1
        rw [hvDiv0, Nat.zero_mul, Nat.zero_add] at hD
        exact hD
      have hv64 : v < 64 := hvEq ▸ hvMod64
      have hvLe127 : v ≤ 127 := Nat.le_trans (Nat.le_of_lt hv64) (Nat.le_add_right 64 63)
      have hGe64 : 64 ≤ 127 - v % 128 := by
        have hS := Nat.add_le_add_left hvMod64 63
        have hAdd : v % 128 + 64 ≤ 127 := by
          have : 63 + (v % 128 + 1) = v % 128 + 64 := by
            rw [Nat.add_comm 63 (v % 128 + 1), Nat.add_assoc, Nat.add_comm 1 63]
          exact this ▸ hS
        exact leSubOfAddLe (Nat.add_comm 64 (v % 128) ▸ hAdd)
      have hLt128 : 127 - v % 128 < 128 :=
        Nat.lt_of_le_of_lt (Nat.sub_le 127 (v % 128)) (Nat.lt_succ_self 127)
      unfold decodeSlebSignedAux
      rw [natBltFalseIff.mpr hGe64, natBltTrueIff.mpr hLt128]
      dsimp only [cond]
      rw [← hvEq]
      have hCancel : 127 - (127 - v) = v := by
        have h1 := addSubOfLe (Nat.sub_le 127 v)
        have h2 := addSubOfLe hvLe127
        rw [Nat.add_comm v (127 - v)] at h2
        exact addLeftCancel (h1.trans h2.symm)
      rw [hCancel]
    | false =>
      dsimp only [cond, List.cons_append]
      have hvModLt : v % 128 < 128 := Nat.mod_lt v (Nat.zero_lt_succ 127)
      have hvModLe127 : v % 128 ≤ 127 := Nat.le_of_lt_succ hvModLt
      have hByteLt128 : 127 - v % 128 < 128 :=
        Nat.lt_of_le_of_lt (Nat.sub_le 127 (v % 128)) (Nat.lt_succ_self 127)
      have h64_128 : (64 : Nat) ≤ 128 := Nat.le_add_left 64 64
      have hbGe64 : Nat.blt (127 - v % 128 + 128) 64 = false :=
        natBltFalseIff.mpr (Nat.le_trans h64_128 (Nat.le_add_left 128 _))
      have hbGe128 : Nat.blt (127 - v % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 _)
      have hbLt256 : Nat.blt (127 - v % 128 + 128) 256 = true :=
        natBltTrueIff.mpr (Nat.add_lt_add_right hByteLt128 128)
      have hvDivLt : v / 128 < pow2 (7 * fuel + 6) := by
        have hD := divModDecomp (Nat.zero_lt_succ 127) v
        have hMul : (v / 128) * 128 ≤ v :=
          Nat.le_trans (Nat.le_add_right ((v / 128) * 128) (v % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1) + 6) = pow2 (7 * fuel + 6) * 128 := by
          have hIdx : 7 * (fuel + 1) + 6 = (7 * fuel + 6) + 7 := by
            rw [Nat.mul_add 7 fuel 1, Nat.mul_one, Nat.add_assoc, Nat.add_comm 7 6, ← Nat.add_assoc]
          rw [hIdx, pow2Add (7 * fuel + 6) 7]
          rfl
        exact ltOfMulLtMulRight (Nat.lt_of_le_of_lt hMul (hPowEq ▸ hv))
      unfold decodeSlebSignedAux
      rw [hbGe64, hbGe128, hbLt256]
      dsimp only [cond]
      rw [addSubCancel (127 - v % 128) 128, ih (v / 128) hvDivLt]
      dsimp only
      have hCancel : 127 - (127 - v % 128) = v % 128 := by
        have h1 := addSubOfLe (Nat.sub_le 127 (v % 128))
        have h2 := addSubOfLe hvModLe127
        rw [Nat.add_comm (v % 128) (127 - v % 128)] at h2
        exact addLeftCancel (h1.trans h2.symm)
      have hDecomp := (divModDecomp (Nat.zero_lt_succ 127) v).1
      have hAlg : 127 - (127 - v % 128) + 128 * (v / 128) = v := by
        rw [hCancel, Nat.add_comm, Nat.mul_comm 128 (v / 128)]
        exact hDecomp.symm
      rw [hAlg]

private theorem pow2Lt31To90 : pow2 31 < pow2 (7 * 12 + 6) :=
  pow2LtOfLt (Nat.lt_succ_of_le (Nat.le_add_right 31 58))

private theorem pow2Lt63To90 : pow2 63 < pow2 (7 * 12 + 6) :=
  pow2LtOfLt (Nat.lt_succ_of_le (Nat.le_add_right 63 26))

private theorem subBackComplement (x M : Nat) (hx : x < M) :
    M - 1 - (M - x - 1) = x := by
  have hPosSub : 1 ≤ M - x := subPosOfLt hx
  have h1LeM : 1 ≤ M := Nat.le_trans hPosSub (Nat.sub_le M x)
  have hLe : M - x - 1 ≤ M - 1 := by
    rw [subSub]
    exact subLeOfLeAdd (Nat.le_trans
      (Nat.le_of_eq ((subAddCancel h1LeM).symm.trans (Nat.add_comm (M - 1) 1)))
      (Nat.add_le_add_right (Nat.le_add_left 1 x) (M - 1)))
  have hEq : M - 1 - (M - x - 1) + (M - x - 1) = M - 1 := subAddCancel hLe
  have hSum : x + (M - x - 1) = M - 1 := by
    have hS := addSubOfLe (Nat.le_of_lt hx)
    have hS2 : x + (M - x - 1) + 1 = M := by
      rw [Nat.add_assoc, subAddCancel hPosSub, hS]
    exact addRightCancel 1 (hS2.trans (subAddCancel h1LeM).symm)
  exact addRightCancel (M - x - 1) (hEq.trans hSum.symm)

theorem decodeSleb32EncodeSleb32 (n : Nat) (rest : List Nat) :
    decodeSleb32 (encodeSleb32 n ++ rest) = some (i32Mask n, rest) := by
  unfold decodeSleb32 encodeSleb32
  dsimp only
  have huLt : i32Mask n < u32Mod := i32MaskLt n
  have hThresh : i32SignThreshold = pow2 31 := rfl
  cases hSign : Nat.blt (i32Mask n) i32SignThreshold with
  | true =>
    dsimp only [cond]
    have hLtSign : i32Mask n < i32SignThreshold := natBltTrueIff.mp hSign
    have hSmall : i32Mask n < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hLtSign (hThresh ▸ pow2Lt31To90)
    rw [slebNonNegStep 12 (i32Mask n) rest hSmall]
    dsimp only
    rw [hSign]
  | false =>
    dsimp only [cond]
    have hGeSign : i32SignThreshold ≤ i32Mask n := natBltFalseIff.mp hSign
    have hPosSub : 1 ≤ u32Mod - i32Mask n := subPosOfLt huLt
    have hCompLt : u32Mod - i32Mask n - 1 < i32SignThreshold := by
      have hEq2 : u32Mod = i32SignThreshold + i32SignThreshold := rfl
      have hLe1 : u32Mod - i32Mask n ≤ i32SignThreshold := by
        have hSub := subAntitone u32Mod hGeSign
        exact Nat.le_trans hSub (Nat.le_of_eq (by rw [hEq2, addSubCancelLeft]))
      exact Nat.lt_of_lt_of_le (subLtSubOfLt (Nat.zero_lt_succ 0) hPosSub) (by
        rw [Nat.sub_zero] at *; exact hLe1)
    have hSmall : u32Mod - i32Mask n - 1 < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hCompLt (hThresh ▸ pow2Lt31To90)
    rw [slebNegStep 12 (u32Mod - i32Mask n - 1) rest hSmall]
    dsimp only
    rw [natBltTrueIff.mpr hCompLt]
    dsimp only [cond]
    rw [subBackComplement (i32Mask n) u32Mod huLt]

theorem decodeSleb64EncodeSleb64 (n : Nat) (rest : List Nat) :
    decodeSleb64 (encodeSleb64 n ++ rest) = some (i64Mask n, rest) := by
  unfold decodeSleb64 encodeSleb64
  dsimp only
  have huLt : i64Mask n < u64Mod := i64MaskLt n
  have hThresh : i64SignThreshold = pow2 63 := rfl
  cases hSign : Nat.blt (i64Mask n) i64SignThreshold with
  | true =>
    dsimp only [cond]
    have hLtSign : i64Mask n < i64SignThreshold := natBltTrueIff.mp hSign
    have hSmall : i64Mask n < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hLtSign (hThresh ▸ pow2Lt63To90)
    rw [slebNonNegStep 12 (i64Mask n) rest hSmall]
    dsimp only
    rw [hSign]
  | false =>
    dsimp only [cond]
    have hGeSign : i64SignThreshold ≤ i64Mask n := natBltFalseIff.mp hSign
    have hPosSub : 1 ≤ u64Mod - i64Mask n := subPosOfLt huLt
    have hCompLt : u64Mod - i64Mask n - 1 < i64SignThreshold := by
      have hEq2 : u64Mod = i64SignThreshold + i64SignThreshold := rfl
      have hLe1 : u64Mod - i64Mask n ≤ i64SignThreshold := by
        have hSub := subAntitone u64Mod hGeSign
        exact Nat.le_trans hSub (Nat.le_of_eq (by rw [hEq2, addSubCancelLeft]))
      exact Nat.lt_of_lt_of_le (subLtSubOfLt (Nat.zero_lt_succ 0) hPosSub) (by
        rw [Nat.sub_zero] at *; exact hLe1)
    have hSmall : u64Mod - i64Mask n - 1 < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hCompLt (hThresh ▸ pow2Lt63To90)
    rw [slebNegStep 12 (u64Mod - i64Mask n - 1) rest hSmall]
    dsimp only
    rw [natBltTrueIff.mpr hCompLt]
    dsimp only [cond]
    rw [subBackComplement (i64Mask n) u64Mod huLt]

def decodeValType (b : Nat) : Option WValType :=
  cond (natEq b 0x7f) (some .i32) (cond (natEq b 0x7e) (some .i64) none)

def decodeBlockType (b : Nat) : Option WBlockType :=
  cond (natEq b 0x40) (some .empty)
    (cond (natEq b 0x7f) (some (.val .i32))
      (cond (natEq b 0x7e) (some (.val .i64)) none))

private def decodeSimpleInstr (b : Nat) : Option WInstr :=
  cond (natEq b 0x00) (some .unreachable)
  (cond (natEq b 0x01) (some .nop)
  (cond (natEq b 0x0f) (some .ret)
  (cond (natEq b 0x1a) (some .drop)
  (cond (natEq b 0x1b) (some .select)
  (cond (natEq b 0x45) (some .i32Eqz)
  (cond (natEq b 0x46) (some .i32Eq)
  (cond (natEq b 0x47) (some .i32Ne)
  (cond (natEq b 0x49) (some .i32LtU)
  (cond (natEq b 0x4b) (some .i32GtU)
  (cond (natEq b 0x4d) (some .i32LeU)
  (cond (natEq b 0x4f) (some .i32GeU)
  (cond (natEq b 0x50) (some .i64Eqz)
  (cond (natEq b 0x51) (some .i64Eq)
  (cond (natEq b 0x52) (some .i64Ne)
  (cond (natEq b 0x54) (some .i64LtU)
  (cond (natEq b 0x56) (some .i64GtU)
  (cond (natEq b 0x58) (some .i64LeU)
  (cond (natEq b 0x5a) (some .i64GeU)
  (cond (natEq b 0x6a) (some .i32Add)
  (cond (natEq b 0x6b) (some .i32Sub)
  (cond (natEq b 0x6c) (some .i32Mul)
  (cond (natEq b 0x71) (some .i32And)
  (cond (natEq b 0x72) (some .i32Or)
  (cond (natEq b 0x73) (some .i32Xor)
  (cond (natEq b 0x74) (some .i32Shl)
  (cond (natEq b 0x76) (some .i32ShrU)
  (cond (natEq b 0x7c) (some .i64Add)
  (cond (natEq b 0x7d) (some .i64Sub)
  (cond (natEq b 0x7e) (some .i64Mul)
  (cond (natEq b 0x80) (some .i64DivU)
  (cond (natEq b 0x82) (some .i64RemU)
  (cond (natEq b 0x83) (some .i64And)
  (cond (natEq b 0x84) (some .i64Or)
  (cond (natEq b 0x85) (some .i64Xor)
  (cond (natEq b 0x86) (some .i64Shl)
  (cond (natEq b 0x88) (some .i64ShrU)
  (cond (natEq b 0xa7) (some .i32WrapI64)
  none)))))))))))))))))))))))))))))))))))))

private def decodeZeroAlignUleb (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeUleb bs with
  | none => none
  | some (align, rem1) => cond (natEq align 0) (decodeUleb rem1) none

def decodeInstrsAux : Nat → List Nat → Option (List WInstr × Nat × List Nat)
  | 0 => fun _ => none
  | fuel + 1 => fun bs =>
    match bs with
    | [] => none
    | b :: rest =>
      cond (natEq b 0x0b || natEq b 0x05)
        (some ([], b, rest))
        (let tailRes := fun (i : WInstr) (rem : List Nat) =>
          match decodeInstrsAux fuel rem with
          | some (is, term, out) => some (i :: is, term, out)
          | none => none
         cond (natEq b 0x02)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (body, term, afterBody) =>
                  cond (natEq term 0x0b) (tailRes (.block bt body) afterBody) none)
         (cond (natEq b 0x03)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (body, term, afterBody) =>
                  cond (natEq term 0x0b) (tailRes (.loop bt body) afterBody) none)
         (cond (natEq b 0x04)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (tb, term, afterTb) =>
                  cond (natEq term 0x0b) (tailRes (.ifElse bt tb []) afterTb)
                  (cond (natEq term 0x05)
                    (match decodeInstrsAux fuel afterTb with
                     | none => none
                     | some (eb, term2, afterElse) =>
                       cond (natEq term2 0x0b) (tailRes (.ifElse bt tb eb) afterElse) none)
                    none))
         (cond (natEq b 0x0c)
           (match decodeUleb rest with | some (d, rem) => tailRes (.br d) rem | none => none)
         (cond (natEq b 0x0d)
           (match decodeUleb rest with | some (d, rem) => tailRes (.brIf d) rem | none => none)
         (cond (natEq b 0x10)
           (match decodeUleb rest with | some (fIdx, rem) => tailRes (.call fIdx) rem | none => none)
         (cond (natEq b 0x20)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localGet idx) rem | none => none)
         (cond (natEq b 0x21)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localSet idx) rem | none => none)
         (cond (natEq b 0x22)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localTee idx) rem | none => none)
         (cond (natEq b 0x28)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i32Load off) rem2 | none => none)
         (cond (natEq b 0x29)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i64Load off) rem2 | none => none)
         (cond (natEq b 0x36)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i32Store off) rem2 | none => none)
         (cond (natEq b 0x37)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i64Store off) rem2 | none => none)
         (cond (natEq b 0x41)
           (match decodeSleb32 rest with | some (v, rem) => tailRes (.i32Const v) rem | none => none)
         (cond (natEq b 0x42)
           (match decodeSleb64 rest with | some (v, rem) => tailRes (.i64Const v) rem | none => none)
         (match decodeSimpleInstr b with
          | some i => tailRes i rest
          | none => none))))))))))))))))

def decodeListN {α : Type} (f : List Nat → Option (α × List Nat)) :
    Nat → List Nat → Option (List α × List Nat)
  | 0 => fun bs => some ([], bs)
  | n + 1 => fun bs =>
    match f bs with
    | some (x, rem1) =>
      match decodeListN f n rem1 with
      | some (xs, rem2) => some (x :: xs, rem2)
      | none => none
    | none => none

def decodeVec {α : Type} (f : List Nat → Option (α × List Nat)) (bs : List Nat) :
    Option (List α × List Nat) :=
  match decodeUleb bs with
  | some (n, rem) => decodeListN f n rem
  | none => none

private def decodeOneValType : List Nat → Option (WValType × List Nat)
  | [] => none
  | b :: rest =>
    match decodeValType b with
    | some t => some (t, rest)
    | none => none

def decodeFuncType : List Nat → Option (WFuncType × List Nat)
  | [] => none
  | tag :: rem0 =>
    cond (natEq tag 0x60)
      (match decodeVec decodeOneValType rem0 with
       | some (ps, rem1) =>
         match decodeVec decodeOneValType rem1 with
         | some (rs, rem2) => some ({ params := ps, results := rs }, rem2)
         | none => none
       | none => none)
      none

def decodeLimits : List Nat → Option ((Nat × Option Nat) × List Nat)
  | [] => none
  | tag :: rem0 =>
    cond (natEq tag 0x00)
      (match decodeUleb rem0 with
       | some (minP, rem1) => some ((minP, none), rem1)
       | none => none)
      (cond (natEq tag 0x01)
        (match decodeUleb rem0 with
         | some (minP, rem1) =>
           match decodeUleb rem1 with
           | some (maxP, rem2) => some ((minP, some maxP), rem2)
           | none => none
         | none => none)
        none)

private def decodeByteLt256 : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest => cond (Nat.blt b 256) (some (b, rest)) none

def decodeExport (bs : List Nat) : Option (WExport × List Nat) :=
  match decodeVec decodeByteLt256 bs with
  | none => none
  | some (nm, rem1) =>
    match rem1 with
    | [] => none
    | tag :: rem2 =>
      cond (natEq tag 0x00)
        (match decodeUleb rem2 with
         | some (idx, rem3) => some ({ name := nm, desc := .func idx }, rem3)
         | none => none)
        (cond (natEq tag 0x02)
          (match decodeUleb rem2 with
           | some (idx, rem3) => some ({ name := nm, desc := .memory idx }, rem3)
           | none => none)
          none)

private def decodeOneLocal : List Nat → Option (WValType × List Nat)
  | [] => none
  | cnt :: rest =>
    cond (natEq cnt 1)
      (match rest with
       | [] => none
       | b :: rem =>
         match decodeValType b with
         | some t => some (t, rem)
         | none => none)
      none

private def splitExact : Nat → List Nat → Option (List Nat × List Nat)
  | 0 => fun bs => some ([], bs)
  | n + 1 => fun bs =>
    match bs with
    | [] => none
    | b :: bs' =>
      match splitExact n bs' with
      | some (xs, rem) => some (b :: xs, rem)
      | none => none

def decodeFuncBody (bs : List Nat) : Option ((List WValType × List WInstr) × List Nat) :=
  match decodeUleb bs with
  | none => none
  | some (bodyLen, rem0) =>
    match splitExact bodyLen rem0 with
    | none => none
    | some (bodyBytes, remAfter) =>
      match decodeVec decodeOneLocal bodyBytes with
      | none => none
      | some (ls, codeBytes) =>
        match decodeInstrsAux (codeBytes.length + 1) codeBytes with
        | none => none
        | some (instrs, term, tail) =>
          match tail with
          | [] => cond (natEq term 0x0b) (some ((ls, instrs), remAfter)) none
          | _ :: _ => none

private def pairFuncBodies : List Nat → List (List WValType × List WInstr) → Option (List WFunc)
  | [] => fun bs =>
    match bs with
    | [] => some []
    | _ :: _ => none
  | tIdx :: tRest => fun bs =>
    match bs with
    | [] => none
    | p :: bRest =>
      match pairFuncBodies tRest bRest with
      | some fs => some ({ typeIdx := tIdx, locals := p.1, body := p.2 } :: fs)
      | none => none

def decodeSectionIdsAux : Nat → List Nat → Option (List Nat)
  | 0 => fun _ => none
  | fuel + 1 => fun bs =>
    match bs with
    | [] => some []
    | secId :: rem0 =>
      match decodeUleb rem0 with
      | none => none
      | some (len, rem1) =>
        match splitExact len rem1 with
        | none => none
        | some (_, rem2) =>
          match decodeSectionIdsAux fuel rem2 with
          | some ids => some (secId :: ids)
          | none => none

def decodeSectionIds (bs : List Nat) : Option (List Nat) :=
  decodeSectionIdsAux (bs.length + 1) bs

def decodeModuleSections (bs : List Nat) : Option (List Nat) :=
  match splitExact 8 bs with
  | some (hdr, rest) =>
    cond (listNatEq hdr wasmMagicHeader) (decodeSectionIds rest) none
  | none => none

private def decodeExpectSection (expectedId : Nat) (bs : List Nat) : Option (List Nat × List Nat) :=
  match bs with
  | [] => none
  | secId :: rem =>
    cond (natEq secId expectedId)
      (match decodeUleb rem with
       | none => none
       | some (len, remB) => splitExact len remB)
      none

def decodeModule (bs : List Nat) : Option WModule :=
  match splitExact 8 bs with
  | none => none
  | some (hdr, rem0) =>
    cond (!listNatEq hdr wasmMagicHeader) none
      (match decodeExpectSection 1 rem0 with
       | none => none
       | some (tPayload, rem2) =>
         match decodeVec decodeFuncType tPayload with
         | none => none
         | some (types, tLeft) =>
           match tLeft with
           | _ :: _ => none
           | [] =>
             match decodeExpectSection 3 rem2 with
             | none => none
             | some (fPayload, rem4) =>
               match decodeVec decodeUleb fPayload with
               | none => none
               | some (typeIdxs, fLeft) =>
                 match fLeft with
                 | _ :: _ => none
                 | [] =>
                   match decodeExpectSection 5 rem4 with
                   | none => none
                   | some (mPayload, rem6) =>
                     match decodeUleb mPayload with
                     | none => none
                     | some (memCount, mRem) =>
                       cond (natEq memCount 1)
                         (match decodeLimits mRem with
                          | none => none
                          | some (lims, mLeft) =>
                            match mLeft with
                            | _ :: _ => none
                            | [] =>
                              match decodeExpectSection 7 rem6 with
                              | none => none
                              | some (ePayload, rem8) =>
                                match decodeVec decodeExport ePayload with
                                | none => none
                                | some (exports, eLeft) =>
                                  match eLeft with
                                  | _ :: _ => none
                                  | [] =>
                                    match decodeExpectSection 10 rem8 with
                                    | none => none
                                    | some (cPayload, rem10) =>
                                      match rem10 with
                                      | _ :: _ => none
                                      | [] =>
                                        match decodeVec decodeFuncBody cPayload with
                                        | none => none
                                        | some (bodies, cLeft) =>
                                          match cLeft with
                                          | _ :: _ => none
                                          | [] =>
                                            match pairFuncBodies typeIdxs bodies with
                                            | none => none
                                            | some funcs =>
                                              some {
                                                types := types
                                                funcs := funcs
                                                memMinPages := lims.1
                                                memMaxPages := lims.2
                                                exports := exports
                                              })
                         none)

/-! ### Well-Formedness, Zero-Import & Zero-Float Structural Proofs -/

mutual
  def instrWf : WInstr → Prop
    | .block _ body => instrListWf body
    | .loop _ body => instrListWf body
    | .ifElse _ tb eb => instrListWf tb ∧ instrListWf eb
    | .br d => d < pow2 112
    | .brIf d => d < pow2 112
    | .call fIdx => fIdx < pow2 112
    | .localGet idx => idx < pow2 112
    | .localSet idx => idx < pow2 112
    | .localTee idx => idx < pow2 112
    | .i32Load off => off < pow2 112
    | .i64Load off => off < pow2 112
    | .i32Store off => off < pow2 112
    | .i64Store off => off < pow2 112
    | .i32Const v => v < u32Mod
    | .i64Const v => v < u64Mod
    | .unreachable => True
    | .nop => True
    | .ret => True
    | .drop => True
    | .select => True
    | .i32Eqz => True
    | .i32Eq => True
    | .i32Ne => True
    | .i32LtU => True
    | .i32GtU => True
    | .i32LeU => True
    | .i32GeU => True
    | .i32Add => True
    | .i32Sub => True
    | .i32Mul => True
    | .i32And => True
    | .i32Or => True
    | .i32Xor => True
    | .i32Shl => True
    | .i32ShrU => True
    | .i64Eqz => True
    | .i64Eq => True
    | .i64Ne => True
    | .i64LtU => True
    | .i64GtU => True
    | .i64LeU => True
    | .i64GeU => True
    | .i64Add => True
    | .i64Sub => True
    | .i64Mul => True
    | .i64DivU => True
    | .i64RemU => True
    | .i64And => True
    | .i64Or => True
    | .i64Xor => True
    | .i64Shl => True
    | .i64ShrU => True
    | .i32WrapI64 => True

  def instrListWf : List WInstr → Prop
    | [] => True
    | i :: rest => instrWf i ∧ instrListWf rest
end

mutual
  def instrNoFloatOpcodes : WInstr → Bool
    | .unreachable => !isFloatOpcodeByte (instrOpcodeByte .unreachable)
    | .nop => !isFloatOpcodeByte (instrOpcodeByte .nop)
    | .block bt body => !isFloatValTypeByte (encodeBlockType bt) && instrsNoFloatOpcodes body
    | .loop bt body => !isFloatValTypeByte (encodeBlockType bt) && instrsNoFloatOpcodes body
    | .ifElse bt tb eb =>
      !isFloatValTypeByte (encodeBlockType bt) &&
      instrsNoFloatOpcodes tb && instrsNoFloatOpcodes eb
    | .br d => !isFloatOpcodeByte (instrOpcodeByte (.br d))
    | .brIf d => !isFloatOpcodeByte (instrOpcodeByte (.brIf d))
    | .ret => !isFloatOpcodeByte (instrOpcodeByte .ret)
    | .call fIdx => !isFloatOpcodeByte (instrOpcodeByte (.call fIdx))
    | .drop => !isFloatOpcodeByte (instrOpcodeByte .drop)
    | .select => !isFloatOpcodeByte (instrOpcodeByte .select)
    | .localGet idx => !isFloatOpcodeByte (instrOpcodeByte (.localGet idx))
    | .localSet idx => !isFloatOpcodeByte (instrOpcodeByte (.localSet idx))
    | .localTee idx => !isFloatOpcodeByte (instrOpcodeByte (.localTee idx))
    | .i32Load off => !isFloatOpcodeByte (instrOpcodeByte (.i32Load off))
    | .i64Load off => !isFloatOpcodeByte (instrOpcodeByte (.i64Load off))
    | .i32Store off => !isFloatOpcodeByte (instrOpcodeByte (.i32Store off))
    | .i64Store off => !isFloatOpcodeByte (instrOpcodeByte (.i64Store off))
    | .i32Const v => !isFloatOpcodeByte (instrOpcodeByte (.i32Const v))
    | .i64Const v => !isFloatOpcodeByte (instrOpcodeByte (.i64Const v))
    | .i32Eqz => !isFloatOpcodeByte (instrOpcodeByte .i32Eqz)
    | .i32Eq => !isFloatOpcodeByte (instrOpcodeByte .i32Eq)
    | .i32Ne => !isFloatOpcodeByte (instrOpcodeByte .i32Ne)
    | .i32LtU => !isFloatOpcodeByte (instrOpcodeByte .i32LtU)
    | .i32GtU => !isFloatOpcodeByte (instrOpcodeByte .i32GtU)
    | .i32LeU => !isFloatOpcodeByte (instrOpcodeByte .i32LeU)
    | .i32GeU => !isFloatOpcodeByte (instrOpcodeByte .i32GeU)
    | .i32Add => !isFloatOpcodeByte (instrOpcodeByte .i32Add)
    | .i32Sub => !isFloatOpcodeByte (instrOpcodeByte .i32Sub)
    | .i32Mul => !isFloatOpcodeByte (instrOpcodeByte .i32Mul)
    | .i32And => !isFloatOpcodeByte (instrOpcodeByte .i32And)
    | .i32Or => !isFloatOpcodeByte (instrOpcodeByte .i32Or)
    | .i32Xor => !isFloatOpcodeByte (instrOpcodeByte .i32Xor)
    | .i32Shl => !isFloatOpcodeByte (instrOpcodeByte .i32Shl)
    | .i32ShrU => !isFloatOpcodeByte (instrOpcodeByte .i32ShrU)
    | .i64Eqz => !isFloatOpcodeByte (instrOpcodeByte .i64Eqz)
    | .i64Eq => !isFloatOpcodeByte (instrOpcodeByte .i64Eq)
    | .i64Ne => !isFloatOpcodeByte (instrOpcodeByte .i64Ne)
    | .i64LtU => !isFloatOpcodeByte (instrOpcodeByte .i64LtU)
    | .i64GtU => !isFloatOpcodeByte (instrOpcodeByte .i64GtU)
    | .i64LeU => !isFloatOpcodeByte (instrOpcodeByte .i64LeU)
    | .i64GeU => !isFloatOpcodeByte (instrOpcodeByte .i64GeU)
    | .i64Add => !isFloatOpcodeByte (instrOpcodeByte .i64Add)
    | .i64Sub => !isFloatOpcodeByte (instrOpcodeByte .i64Sub)
    | .i64Mul => !isFloatOpcodeByte (instrOpcodeByte .i64Mul)
    | .i64DivU => !isFloatOpcodeByte (instrOpcodeByte .i64DivU)
    | .i64RemU => !isFloatOpcodeByte (instrOpcodeByte .i64RemU)
    | .i64And => !isFloatOpcodeByte (instrOpcodeByte .i64And)
    | .i64Or => !isFloatOpcodeByte (instrOpcodeByte .i64Or)
    | .i64Xor => !isFloatOpcodeByte (instrOpcodeByte .i64Xor)
    | .i64Shl => !isFloatOpcodeByte (instrOpcodeByte .i64Shl)
    | .i64ShrU => !isFloatOpcodeByte (instrOpcodeByte .i64ShrU)
    | .i32WrapI64 => !isFloatOpcodeByte (instrOpcodeByte .i32WrapI64)

  def instrsNoFloatOpcodes : List WInstr → Bool
    | [] => true
    | i :: rest => instrNoFloatOpcodes i && instrsNoFloatOpcodes rest
end

mutual
  theorem allWInstrZeroFloat : ∀ i : WInstr, instrNoFloatOpcodes i = true
    | .unreachable => rfl
    | .nop => rfl
    | .block bt body => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat body]
      rfl
    | .loop bt body => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat body]
      rfl
    | .ifElse bt tb eb => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat tb, allWInstrsZeroFloat eb]
      rfl
    | .br _ => rfl
    | .brIf _ => rfl
    | .ret => rfl
    | .call _ => rfl
    | .drop => rfl
    | .select => rfl
    | .localGet _ => rfl
    | .localSet _ => rfl
    | .localTee _ => rfl
    | .i32Load _ => rfl
    | .i64Load _ => rfl
    | .i32Store _ => rfl
    | .i64Store _ => rfl
    | .i32Const _ => rfl
    | .i64Const _ => rfl
    | .i32Eqz => rfl
    | .i32Eq => rfl
    | .i32Ne => rfl
    | .i32LtU => rfl
    | .i32GtU => rfl
    | .i32LeU => rfl
    | .i32GeU => rfl
    | .i32Add => rfl
    | .i32Sub => rfl
    | .i32Mul => rfl
    | .i32And => rfl
    | .i32Or => rfl
    | .i32Xor => rfl
    | .i32Shl => rfl
    | .i32ShrU => rfl
    | .i64Eqz => rfl
    | .i64Eq => rfl
    | .i64Ne => rfl
    | .i64LtU => rfl
    | .i64GtU => rfl
    | .i64LeU => rfl
    | .i64GeU => rfl
    | .i64Add => rfl
    | .i64Sub => rfl
    | .i64Mul => rfl
    | .i64DivU => rfl
    | .i64RemU => rfl
    | .i64And => rfl
    | .i64Or => rfl
    | .i64Xor => rfl
    | .i64Shl => rfl
    | .i64ShrU => rfl
    | .i32WrapI64 => rfl

  theorem allWInstrsZeroFloat : ∀ xs : List WInstr, instrsNoFloatOpcodes xs = true
    | [] => rfl
    | i :: rest => by
      unfold instrsNoFloatOpcodes
      rw [allWInstrZeroFloat i, allWInstrsZeroFloat rest]
      rfl
end

def funcTypeWf (ft : WFuncType) : Prop :=
  ft.params.length < pow2 112 ∧ ft.results.length < pow2 112

def funcWf (fn : WFunc) : Prop :=
  fn.typeIdx < pow2 112 ∧
  fn.locals.length < pow2 112 ∧
  (encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]).length < pow2 112 ∧
  instrListWf fn.body

def exportWf (e : WExport) : Prop :=
  e.name.length < pow2 112 ∧
  (∀ b, b ∈ e.name → b < 256) ∧
  match e.desc with
  | .func idx => idx < pow2 112
  | .memory idx => idx < pow2 112

def moduleWf (m : WModule) : Prop :=
  m.types.length < pow2 112 ∧
  m.funcs.length < pow2 112 ∧
  m.memMinPages < pow2 112 ∧
  (match m.memMaxPages with | none => True | some mx => mx < pow2 112) ∧
  m.exports.length < pow2 112 ∧
  (encodeVec encodeFuncType m.types).length < pow2 112 ∧
  (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length < pow2 112 ∧
  (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length < pow2 112 ∧
  (encodeVec encodeExport m.exports).length < pow2 112 ∧
  (encodeVec encodeFuncBody m.funcs).length < pow2 112 ∧
  (∀ ft, ft ∈ m.types → funcTypeWf ft) ∧
  (∀ fn, fn ∈ m.funcs → funcWf fn) ∧
  (∀ e, e ∈ m.exports → exportWf e)

private theorem splitExactAppend (xs ys : List Nat) :
    splitExact xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold List.length splitExact
    dsimp only [List.cons_append]
    rw [ih]

private theorem listNatEqRefl : ∀ xs : List Nat, listNatEq xs xs = true
  | [] => rfl
  | x :: xs => by
    unfold listNatEq
    dsimp only
    rw [natEqRefl x, listNatEqRefl xs]
    rfl

private theorem decodeSectionIdsAuxAppend (fuel : Nat) (id : Nat) (payload rest : List Nat)
    (hLen : payload.length < pow2 112) :
    decodeSectionIdsAux (fuel + 1) (encodeSection id payload ++ rest) =
      match decodeSectionIdsAux fuel rest with
      | some ids => some (id :: ids)
      | none => none := by
  unfold encodeSection
  dsimp only [List.cons_append]
  rw [appendAssoc (encodeUleb payload.length) payload rest]
  change (match decodeUleb (encodeUleb payload.length ++ (payload ++ rest)) with
    | none => none
    | some (len, afterLen) =>
      match splitExact len afterLen with
      | none => none
      | some (_, tail) =>
        match decodeSectionIdsAux fuel tail with
        | some ids => some (id :: ids)
        | none => none) = _
  rw [decodeUlebEncodeUleb payload.length (payload ++ rest) hLen]
  dsimp only
  rw [splitExactAppend payload rest]

theorem encodeModuleSectionIds (m : WModule)
    (hT : (encodeVec encodeFuncType m.types).length < pow2 112)
    (hF : (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length < pow2 112)
    (hM : (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length < pow2 112)
    (hE : (encodeVec encodeExport m.exports).length < pow2 112)
    (hC : (encodeVec encodeFuncBody m.funcs).length < pow2 112) :
    decodeModuleSections (encodeModule m) = some [1, 3, 5, 7, 10] := by
  unfold encodeModule decodeModuleSections decodeSectionIds
  dsimp only
  rw [appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader,
      appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader]
  have hHdrLen : wasmMagicHeader.length = 8 := rfl
  rw [← hHdrLen, splitExactAppend wasmMagicHeader]
  dsimp only
  rw [listNatEqRefl wasmMagicHeader]
  dsimp only [cond]
  let sec1 := encodeSection 1 (encodeVec encodeFuncType m.types)
  let sec3 := encodeSection 3 (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let sec5 := encodeSection 5 (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)
  let sec7 := encodeSection 7 (encodeVec encodeExport m.exports)
  let sec10 := encodeSection 10 (encodeVec encodeFuncBody m.funcs)
  rw [appendAssoc sec1, appendAssoc sec1, appendAssoc sec1,
      appendAssoc sec3, appendAssoc sec3, appendAssoc sec5]
  let allSecs := sec1 ++ (sec3 ++ (sec5 ++ (sec7 ++ sec10)))
  have hLen1 : 5 ≤ allSecs.length := by
    have hs1 : 1 ≤ sec1.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs3 : 1 ≤ sec3.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs5 : 1 ≤ sec5.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs7 : 1 ≤ sec7.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs10 : 1 ≤ sec10.length := Nat.succ_le_succ (Nat.zero_le _)
    change 5 ≤ (sec1 ++ (sec3 ++ (sec5 ++ (sec7 ++ sec10)))).length
    rw [lengthAppend, lengthAppend, lengthAppend, lengthAppend]
    exact Nat.add_le_add hs1 (Nat.add_le_add hs3 (Nat.add_le_add hs5 (Nat.add_le_add hs7 hs10)))
  obtain ⟨k, hk⟩ := leDest hLen1
  have hFuelEq : allSecs.length + 1 = k + 6 := by
    rw [hk, Nat.add_comm 5 k]
  change decodeSectionIdsAux (allSecs.length + 1) allSecs = some [1, 3, 5, 7, 10]
  rw [hFuelEq]
  dsimp only [allSecs]
  rw [decodeSectionIdsAuxAppend (k + 5) 1 _ _ hT]
  rw [decodeSectionIdsAuxAppend (k + 4) 3 _ _ hF]
  rw [decodeSectionIdsAuxAppend (k + 3) 5 _ _ hM]
  rw [decodeSectionIdsAuxAppend (k + 2) 7 _ _ hE]
  have hNil : sec10 = sec10 ++ [] := (appendNil _).symm
  rw [hNil]
  dsimp only [sec10]
  rw [decodeSectionIdsAuxAppend (k + 1) 10 _ [] hC]
  rfl

private theorem natNeAbsurd (a b : Nat) (hEq : a = b) (hNe : natEq a b = false) : False := by
  have hT : natEq a b = true := hEq ▸ natEqRefl a
  rw [hNe] at hT
  cases hT

theorem encodeModuleNoImportSection (m : WModule) (hw : moduleWf m) :
    ∃ ids, decodeModuleSections (encodeModule m) = some ids ∧ ¬ (2 ∈ ids) := by
  have hIds := encodeModuleSectionIds m hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1
  refine ⟨[1, 3, 5, 7, 10], hIds, ?_⟩
  intro hMem
  rcases memConsCases hMem with h1 | hRest
  · exact natNeAbsurd 2 1 h1 rfl
  · rcases memConsCases hRest with h3 | hRest
    · exact natNeAbsurd 2 3 h3 rfl
    · rcases memConsCases hRest with h5 | hRest
      · exact natNeAbsurd 2 5 h5 rfl
      · rcases memConsCases hRest with h7 | hRest
        · exact natNeAbsurd 2 7 h7 rfl
        · rcases memConsCases hRest with h10 | hNil
          · exact natNeAbsurd 2 10 h10 rfl
          · exact notMemNil hNil

mutual
  private def instrCost : WInstr → Nat
    | .block _ body => 1 + instrListCost body
    | .loop _ body => 1 + instrListCost body
    | .ifElse _ tb eb => 1 + instrListCost tb + instrListCost eb
    | .unreachable => 1
    | .nop => 1
    | .br _ => 1
    | .brIf _ => 1
    | .ret => 1
    | .call _ => 1
    | .drop => 1
    | .select => 1
    | .localGet _ => 1
    | .localSet _ => 1
    | .localTee _ => 1
    | .i32Load _ => 1
    | .i64Load _ => 1
    | .i32Store _ => 1
    | .i64Store _ => 1
    | .i32Const _ => 1
    | .i64Const _ => 1
    | .i32Eqz => 1
    | .i32Eq => 1
    | .i32Ne => 1
    | .i32LtU => 1
    | .i32GtU => 1
    | .i32LeU => 1
    | .i32GeU => 1
    | .i32Add => 1
    | .i32Sub => 1
    | .i32Mul => 1
    | .i32And => 1
    | .i32Or => 1
    | .i32Xor => 1
    | .i32Shl => 1
    | .i32ShrU => 1
    | .i64Eqz => 1
    | .i64Eq => 1
    | .i64Ne => 1
    | .i64LtU => 1
    | .i64GtU => 1
    | .i64LeU => 1
    | .i64GeU => 1
    | .i64Add => 1
    | .i64Sub => 1
    | .i64Mul => 1
    | .i64DivU => 1
    | .i64RemU => 1
    | .i64And => 1
    | .i64Or => 1
    | .i64Xor => 1
    | .i64Shl => 1
    | .i64ShrU => 1
    | .i32WrapI64 => 1

  private def instrListCost : List WInstr → Nat
    | [] => 1
    | i :: rest => instrCost i + instrListCost rest
end

private theorem instrCostPos (i : WInstr) : 0 < instrCost i := by
  cases i <;> try exact Nat.zero_lt_succ 0
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)
  · unfold instrCost
    rw [Nat.add_assoc 1]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)

private theorem instrListCostPos (xs : List WInstr) : 0 < instrListCost xs := by
  cases xs with
  | nil => exact Nat.zero_lt_succ 0
  | cons x rest =>
    unfold instrListCost
    exact Nat.lt_of_lt_of_le (instrCostPos x) (Nat.le_add_right _ _)

private theorem decodeInstrsAuxStep (fuel : Nat) (instrs : List WInstr) (endByte : Nat) (rest : List Nat)
    (hEnd : endByte = 0x0b ∨ endByte = 0x05)
    (hWf : instrListWf instrs)
    (hFuel : instrListCost instrs ≤ fuel) :
    decodeInstrsAux fuel (encodeInstrs instrs ++ endByte :: rest) = some (instrs, endByte, rest) := by
  induction fuel generalizing instrs endByte rest with
  | zero =>
    exact absurd (Nat.lt_of_lt_of_le (instrListCostPos instrs) hFuel) (Nat.lt_irrefl 0)
  | succ fuel ih =>
    cases instrs with
    | nil =>
      unfold encodeInstrs decodeInstrsAux
      dsimp only [List.nil_append]
      rcases hEnd with h0b | h05
      · rw [h0b]; rfl
      · rw [h05]; rfl
    | cons i xs =>
      unfold encodeInstrs
      rw [appendAssoc (encodeInstr i) (encodeInstrs xs) (endByte :: rest)]
      unfold instrListWf at hWf
      have hiWf : instrWf i := hWf.1
      have hXsWf : instrListWf xs := hWf.2
      unfold instrListCost at hFuel
      have hXsCost : instrListCost xs ≤ fuel := by
        have hPos := instrCostPos i
        have hSum : 1 + instrListCost xs ≤ instrCost i + instrListCost xs :=
          Nat.add_le_add_right hPos (instrListCost xs)
        rw [Nat.add_comm 1 (instrListCost xs)] at hSum
        exact Nat.le_of_succ_le_succ (Nat.le_trans hSum hFuel)
      have hTail := ih xs endByte rest hEnd hXsWf hXsCost
      cases i with
      | unreachable =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.unreachable :: is, term, out)
          | none => none) = _
        rw [hTail]
      | nop =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.nop :: is, term, out)
          | none => none) = _
        rw [hTail]
      | block bt body =>
        unfold encodeInstr
        rw [appendAssoc ([0x02, encodeBlockType bt] ++ encodeInstrs body) [0x0b],
            appendAssoc [0x02, encodeBlockType bt] (encodeInstrs body)]
        unfold decodeInstrsAux
        dsimp only [List.cons_append, List.nil_append, cond]
        have hBodyCost : instrListCost body ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost body ≤ 1 + instrListCost body + instrListCost xs :=
            Nat.le_add_right _ _
          have h2 : instrListCost body + 1 ≤ 1 + instrListCost body := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        unfold instrWf at hiWf
        have hBody := ih body 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWf hBodyCost
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        rw [hBt]
        dsimp only
        rw [hBody]
        dsimp only [cond]
        rw [hTail]; rfl
      | loop bt body =>
        unfold encodeInstr
        rw [appendAssoc ([0x03, encodeBlockType bt] ++ encodeInstrs body) [0x0b],
            appendAssoc [0x03, encodeBlockType bt] (encodeInstrs body)]
        unfold decodeInstrsAux
        dsimp only [List.cons_append, List.nil_append, cond]
        have hBodyCost : instrListCost body ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost body ≤ 1 + instrListCost body + instrListCost xs :=
            Nat.le_add_right _ _
          have h2 : instrListCost body + 1 ≤ 1 + instrListCost body := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        unfold instrWf at hiWf
        have hBody := ih body 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWf hBodyCost
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        rw [hBt]
        dsimp only
        rw [hBody]
        dsimp only [cond]
        rw [hTail]; rfl
      | ifElse bt tb eb =>
        unfold encodeInstr
        dsimp only
        unfold instrWf at hiWf
        have hiWfPair : instrListWf tb ∧ instrListWf eb := hiWf
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        have hTbCost : instrListCost tb ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost tb ≤ 1 + instrListCost tb + instrListCost eb + instrListCost xs :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have h2 : instrListCost tb + 1 ≤ 1 + instrListCost tb := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        have hEbCost : instrListCost eb ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost eb ≤ 1 + instrListCost tb + instrListCost eb := by
            rw [Nat.add_assoc, Nat.add_comm (instrListCost tb) (instrListCost eb), ← Nat.add_assoc]
            exact Nat.le_add_right _ _
          have h2 : instrListCost eb + 1 ≤ 1 + instrListCost eb := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1
            (Nat.le_trans (Nat.le_add_right _ _) hFuel)))
        cases eb with
        | nil =>
          dsimp only [List.isEmpty, cond]
          rw [appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb) [0x0b],
              appendAssoc [0x04, encodeBlockType bt] (encodeInstrs tb)]
          unfold decodeInstrsAux
          dsimp only [List.cons_append, List.nil_append, cond]
          rw [hBt]
          dsimp only
          have hTb := ih tb 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWfPair.1 hTbCost
          rw [hTb]
          dsimp only [cond]
          rw [hTail]; rfl
        | cons e es =>
          dsimp only [List.isEmpty, cond]
          rw [appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05] ++ encodeInstrs (e :: es)) [0x0b],
              appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05]) (encodeInstrs (e :: es)),
              appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb) [0x05],
              appendAssoc [0x04, encodeBlockType bt] (encodeInstrs tb)]
          unfold decodeInstrsAux
          dsimp only [List.cons_append, List.nil_append, cond]
          rw [hBt]
          dsimp only
          have hTb := ih tb 0x05 (encodeInstrs (e :: es) ++ 0x0b :: (encodeInstrs xs ++ endByte :: rest))
            (Or.inr rfl) hiWfPair.1 hTbCost
          rw [hTb]
          dsimp only [cond]
          have hEb := ih (e :: es) 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWfPair.2 hEbCost
          rw [hEb]
          dsimp only [cond]
          rw [hTail]; rfl
      | br d =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x0c] (encodeUleb d), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb d _ hiWf]
        dsimp only; rw [hTail]; rfl
      | brIf d =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x0d] (encodeUleb d), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb d _ hiWf]
        dsimp only; rw [hTail]; rfl
      | ret =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.ret :: is, term, out)
          | none => none) = _
        rw [hTail]
      | call fIdx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x10] (encodeUleb fIdx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb fIdx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | drop =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.drop :: is, term, out)
          | none => none) = _
        rw [hTail]
      | select =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.select :: is, term, out)
          | none => none) = _
        rw [hTail]
      | localGet idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x20] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | localSet idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x21] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | localTee idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x22] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Load off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x28, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i64Load off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x29, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Store off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x36, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i64Store off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x37, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Const v =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x41] (encodeSleb32 v), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeSleb32EncodeSleb32 v _]
        dsimp only
        rw [i32MaskId hiWf, hTail]; rfl
      | i64Const v =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x42] (encodeSleb64 v), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeSleb64EncodeSleb64 v _]
        dsimp only
        rw [i64MaskId hiWf, hTail]; rfl
      | i32Eqz => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Eqz :: is, term, out) | none => none) = _; rw [hTail]
      | i32Eq => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Eq :: is, term, out) | none => none) = _; rw [hTail]
      | i32Ne => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Ne :: is, term, out) | none => none) = _; rw [hTail]
      | i32LtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32LtU :: is, term, out) | none => none) = _; rw [hTail]
      | i32GtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32GtU :: is, term, out) | none => none) = _; rw [hTail]
      | i32LeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32LeU :: is, term, out) | none => none) = _; rw [hTail]
      | i32GeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32GeU :: is, term, out) | none => none) = _; rw [hTail]
      | i32Add => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Add :: is, term, out) | none => none) = _; rw [hTail]
      | i32Sub => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Sub :: is, term, out) | none => none) = _; rw [hTail]
      | i32Mul => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Mul :: is, term, out) | none => none) = _; rw [hTail]
      | i32And => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32And :: is, term, out) | none => none) = _; rw [hTail]
      | i32Or => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Or :: is, term, out) | none => none) = _; rw [hTail]
      | i32Xor => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Xor :: is, term, out) | none => none) = _; rw [hTail]
      | i32Shl => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Shl :: is, term, out) | none => none) = _; rw [hTail]
      | i32ShrU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32ShrU :: is, term, out) | none => none) = _; rw [hTail]
      | i64Eqz => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Eqz :: is, term, out) | none => none) = _; rw [hTail]
      | i64Eq => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Eq :: is, term, out) | none => none) = _; rw [hTail]
      | i64Ne => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Ne :: is, term, out) | none => none) = _; rw [hTail]
      | i64LtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64LtU :: is, term, out) | none => none) = _; rw [hTail]
      | i64GtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64GtU :: is, term, out) | none => none) = _; rw [hTail]
      | i64LeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64LeU :: is, term, out) | none => none) = _; rw [hTail]
      | i64GeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64GeU :: is, term, out) | none => none) = _; rw [hTail]
      | i64Add => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Add :: is, term, out) | none => none) = _; rw [hTail]
      | i64Sub => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Sub :: is, term, out) | none => none) = _; rw [hTail]
      | i64Mul => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Mul :: is, term, out) | none => none) = _; rw [hTail]
      | i64DivU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64DivU :: is, term, out) | none => none) = _; rw [hTail]
      | i64RemU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64RemU :: is, term, out) | none => none) = _; rw [hTail]
      | i64And => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64And :: is, term, out) | none => none) = _; rw [hTail]
      | i64Or => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Or :: is, term, out) | none => none) = _; rw [hTail]
      | i64Xor => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Xor :: is, term, out) | none => none) = _; rw [hTail]
      | i64Shl => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Shl :: is, term, out) | none => none) = _; rw [hTail]
      | i64ShrU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64ShrU :: is, term, out) | none => none) = _; rw [hTail]
      | i32WrapI64 => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32WrapI64 :: is, term, out) | none => none) = _; rw [hTail]

mutual
  private theorem instrCostLeEncodeLen : ∀ i : WInstr,
      instrCost i ≤ (encodeInstr i).length
    | .block bt body => by
      unfold instrCost encodeInstr
      have hIH := instrListCostLeEncodeLen body
      rw [appendAssoc [0x02, encodeBlockType bt] (encodeInstrs body) [0x0b],
          lengthAppend [0x02, encodeBlockType bt], lengthAppend (encodeInstrs body) [0x0b]]
      have hL : (encodeInstrs body ++ [0x0b]).length = (encodeInstrs body).length + 1 :=
        lengthAppend (encodeInstrs body) [0x0b]
      rw [hL] at hIH
      have hSum : 1 + instrListCost body ≤ 1 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_left hIH 1
      have hInc : 1 + ((encodeInstrs body).length + 1) ≤ 2 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_right (Nat.le_succ 1) ((encodeInstrs body).length + 1)
      exact Nat.le_trans hSum hInc
    | .loop bt body => by
      unfold instrCost encodeInstr
      have hIH := instrListCostLeEncodeLen body
      rw [appendAssoc [0x03, encodeBlockType bt] (encodeInstrs body) [0x0b],
          lengthAppend [0x03, encodeBlockType bt], lengthAppend (encodeInstrs body) [0x0b]]
      have hL : (encodeInstrs body ++ [0x0b]).length = (encodeInstrs body).length + 1 :=
        lengthAppend (encodeInstrs body) [0x0b]
      rw [hL] at hIH
      have hSum : 1 + instrListCost body ≤ 1 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_left hIH 1
      have hInc : 1 + ((encodeInstrs body).length + 1) ≤ 2 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_right (Nat.le_succ 1) ((encodeInstrs body).length + 1)
      exact Nat.le_trans hSum hInc
    | .ifElse bt tb eb => by
      unfold instrCost encodeInstr
      dsimp only
      have hTb := instrListCostLeEncodeLen tb
      have hEb := instrListCostLeEncodeLen eb
      cases eb with
      | nil =>
        dsimp only [List.isEmpty, cond]
        have hTbLen : instrListCost tb ≤ (encodeInstrs tb).length + 1 :=
          (lengthAppend (encodeInstrs tb) [0x0b]) ▸ hTb
        have hFull : ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x0b]).length =
            2 + (encodeInstrs tb).length + 1 := by
          rw [lengthAppend, lengthAppend]
          rfl
        rw [hFull]
        change 1 + instrListCost tb + 1 ≤ 2 + (encodeInstrs tb).length + 1
        have h1 : 1 + instrListCost tb ≤ 2 + (encodeInstrs tb).length := by
          have hS := Nat.add_le_add_left hTbLen 1
          rw [Nat.add_comm (encodeInstrs tb).length 1, ← Nat.add_assoc 1 1 (encodeInstrs tb).length] at hS
          exact hS
        exact Nat.add_le_add_right h1 1
      | cons e es =>
        dsimp only [List.isEmpty, cond]
        have hTbLen : instrListCost tb ≤ (encodeInstrs tb).length + 1 :=
          (lengthAppend (encodeInstrs tb) [0x0b]) ▸ hTb
        have hEbLen : instrListCost (e :: es) ≤ (encodeInstrs (e :: es)).length + 1 :=
          (lengthAppend (encodeInstrs (e :: es)) [0x0b]) ▸ hEb
        have hFull : ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05] ++ encodeInstrs (e :: es) ++ [0x0b]).length =
            2 + (encodeInstrs tb).length + 1 + (encodeInstrs (e :: es)).length + 1 := by
          rw [lengthAppend, lengthAppend, lengthAppend, lengthAppend]
          rfl
        rw [hFull]
        have hSum : 1 + instrListCost tb + instrListCost (e :: es) ≤
            1 + ((encodeInstrs tb).length + 1) + ((encodeInstrs (e :: es)).length + 1) :=
          Nat.add_le_add (Nat.add_le_add_left hTbLen 1) hEbLen
        exact Nat.le_trans hSum (by
          rw [Nat.add_comm (encodeInstrs tb).length 1, ← Nat.add_assoc 1 1 (encodeInstrs tb).length,
              ← Nat.add_assoc (2 + (encodeInstrs tb).length) (encodeInstrs (e :: es)).length 1]
          exact Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.le_add_right (2 + (encodeInstrs tb).length) 1) _) 1)
    | .unreachable => Nat.le_refl 1
    | .nop => Nat.le_refl 1
    | .br _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .brIf _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .ret => Nat.le_refl 1
    | .call _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .drop => Nat.le_refl 1
    | .select => Nat.le_refl 1
    | .localGet _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .localSet _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .localTee _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i32Load _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i64Load _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i32Store _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i64Store _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i32Const _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i64Const _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i32Eqz => Nat.le_refl 1
    | .i32Eq => Nat.le_refl 1
    | .i32Ne => Nat.le_refl 1
    | .i32LtU => Nat.le_refl 1
    | .i32GtU => Nat.le_refl 1
    | .i32LeU => Nat.le_refl 1
    | .i32GeU => Nat.le_refl 1
    | .i32Add => Nat.le_refl 1
    | .i32Sub => Nat.le_refl 1
    | .i32Mul => Nat.le_refl 1
    | .i32And => Nat.le_refl 1
    | .i32Or => Nat.le_refl 1
    | .i32Xor => Nat.le_refl 1
    | .i32Shl => Nat.le_refl 1
    | .i32ShrU => Nat.le_refl 1
    | .i64Eqz => Nat.le_refl 1
    | .i64Eq => Nat.le_refl 1
    | .i64Ne => Nat.le_refl 1
    | .i64LtU => Nat.le_refl 1
    | .i64GtU => Nat.le_refl 1
    | .i64LeU => Nat.le_refl 1
    | .i64GeU => Nat.le_refl 1
    | .i64Add => Nat.le_refl 1
    | .i64Sub => Nat.le_refl 1
    | .i64Mul => Nat.le_refl 1
    | .i64DivU => Nat.le_refl 1
    | .i64RemU => Nat.le_refl 1
    | .i64And => Nat.le_refl 1
    | .i64Or => Nat.le_refl 1
    | .i64Xor => Nat.le_refl 1
    | .i64Shl => Nat.le_refl 1
    | .i64ShrU => Nat.le_refl 1
    | .i32WrapI64 => Nat.le_refl 1

  private theorem instrListCostLeEncodeLen : ∀ instrs : List WInstr,
      instrListCost instrs ≤ (encodeInstrs instrs ++ [0x0b]).length
    | [] => Nat.le_refl 1
    | i :: rest => by
      unfold instrListCost encodeInstrs
      rw [appendAssoc (encodeInstr i) (encodeInstrs rest) [0x0b], lengthAppend (encodeInstr i)]
      exact Nat.add_le_add (instrCostLeEncodeLen i) (instrListCostLeEncodeLen rest)
end

private theorem encodeListWithMap {α β : Type} (g : α → β) (f : β → List Nat) :
    ∀ xs : List α, encodeListWith (fun x => f (g x)) xs = encodeListWith f (xs.map g)
  | [] => rfl
  | _ :: xs => congrArg (_ ++ ·) (encodeListWithMap g f xs)

private theorem encodeVecMap {α β : Type} (g : α → β) (f : β → List Nat) (xs : List α) :
    encodeVec (fun x => f (g x)) xs = encodeVec f (xs.map g) := by
  unfold encodeVec
  rw [lengthMap g xs, encodeListWithMap g f xs]

private theorem decodeVecEncodeVec {α : Type} (enc : α → List Nat)
    (dec : List Nat → Option (α × List Nat)) (P : α → Prop)
    (hItem : ∀ x rem, P x → dec (enc x ++ rem) = some (x, rem))
    (xs : List α) (rest : List Nat) (hLen : xs.length < pow2 112)
    (hAll : ∀ x, x ∈ xs → P x) :
    decodeVec dec (encodeVec enc xs ++ rest) = some (xs, rest) := by
  have aux : ∀ (ys : List α) (r : List Nat), (∀ y, y ∈ ys → P y) →
      decodeListN dec ys.length (encodeListWith enc ys ++ r) = some (ys, r) := by
    intro ys
    induction ys with
    | nil => intro r _; rfl
    | cons y ys ih =>
      intro r hy
      unfold List.length encodeListWith decodeListN
      rw [appendAssoc (enc y) (encodeListWith enc ys) r]
      rw [hItem y (encodeListWith enc ys ++ r) (hy y (.head ys))]
      dsimp only
      rw [ih r (fun z hz => hy z (.tail y hz))]
  unfold decodeVec encodeVec
  rw [appendAssoc (encodeUleb xs.length) (encodeListWith enc xs) rest]
  rw [decodeUlebEncodeUleb xs.length _ hLen]
  dsimp only
  exact aux xs rest hAll

private theorem pairFuncBodiesSelf : ∀ fs : List WFunc,
    pairFuncBodies (fs.map WFunc.typeIdx) (fs.map (fun fn => (fn.locals, fn.body))) = some fs
  | [] => rfl
  | fn :: fs => by
    unfold List.map pairFuncBodies
    dsimp only
    rw [pairFuncBodiesSelf fs]

theorem decodeModuleEncodeModule (m : WModule) (hw : moduleWf m) :
    decodeModule (encodeModule m) = some m := by
  have hTypes : decodeVec decodeFuncType (encodeVec encodeFuncType m.types) = some (m.types, []) := by
    have h0 := decodeVecEncodeVec encodeFuncType decodeFuncType funcTypeWf (fun ft rem hft => by
      unfold encodeFuncType decodeFuncType
      dsimp only [List.cons_append]
      rw [List.nil_append, appendAssoc (encodeVec (fun t => [encodeValType t]) ft.params)
            (encodeVec (fun t => [encodeValType t]) ft.results) rem]
      have hPs := decodeVecEncodeVec (fun t => [encodeValType t]) decodeOneValType (fun _ => True)
        (fun t r _ => by cases t <;> rfl) ft.params
        (encodeVec (fun t => [encodeValType t]) ft.results ++ rem) hft.1 (fun _ _ => trivial)
      rw [hPs]
      dsimp only
      have hRs := decodeVecEncodeVec (fun t => [encodeValType t]) decodeOneValType (fun _ => True)
        (fun t r _ => by cases t <;> rfl) ft.results rem hft.2 (fun _ _ => trivial)
      rw [hRs]
      rw [natEqRefl 0x60]
      rfl) m.types [] hw.1 hw.2.2.2.2.2.2.2.2.2.2.1
    rw [appendNil] at h0
    exact h0
  have hTypeIdxs : decodeVec decodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs) =
      some (m.funcs.map WFunc.typeIdx, []) := by
    rw [encodeVecMap WFunc.typeIdx encodeUleb m.funcs]
    have h0 := decodeVecEncodeVec encodeUleb decodeUleb (fun i => i < pow2 112)
      (fun i rem hi => decodeUlebEncodeUleb i rem hi)
      (m.funcs.map WFunc.typeIdx) [] (by rw [lengthMap]; exact hw.2.1)
      (fun i hi => by
        obtain ⟨fn, hFnMem, hEq⟩ := memMapIff.mp hi
        rw [← hEq]
        exact (hw.2.2.2.2.2.2.2.2.2.2.2.1 fn hFnMem).1)
    rw [appendNil] at h0
    exact h0
  have hExports : decodeVec decodeExport (encodeVec encodeExport m.exports) = some (m.exports, []) := by
    have h0 := decodeVecEncodeVec encodeExport decodeExport exportWf (fun e rem he => by
      unfold encodeExport decodeExport
      rw [appendAssoc (encodeUleb e.name.length ++ e.name) (encodeExportDesc e.desc) rem]
      have hName : decodeVec decodeByteLt256 ((encodeUleb e.name.length ++ e.name) ++ (encodeExportDesc e.desc ++ rem)) =
          some (e.name, encodeExportDesc e.desc ++ rem) := by
        have hEncEq : encodeVec (fun b => [b]) e.name = encodeUleb e.name.length ++ e.name := by
          unfold encodeVec
          have hId : encodeListWith (fun b => [b]) e.name = e.name := by
            induction e.name with
            | nil => rfl
            | cons b bs ih => unfold encodeListWith; dsimp only [List.singleton_append]; rw [ih]
          rw [hId]
        rw [← hEncEq]
        exact decodeVecEncodeVec (fun b => [b]) decodeByteLt256 (fun b => b < 256)
          (fun b r hb => by
            unfold decodeByteLt256
            dsimp only [List.cons_append, List.nil_append]
            rw [natBltTrueIff.mpr hb]; rfl)
          e.name (encodeExportDesc e.desc ++ rem) he.1 he.2.1
      rw [hName]
      dsimp only
      cases hDesc : e.desc with
      | func idx =>
        have hIdx : idx < pow2 112 := by
          have hD := he.2.2; rw [hDesc] at hD; exact hD
        have hE : ({ name := e.name, desc := WExportDesc.func idx } : WExport) = e := by
          cases e with
          | mk nm ds =>
            dsimp only at hDesc
            rw [hDesc]
        unfold encodeExportDesc
        dsimp only [List.cons_append, List.nil_append]
        rw [decodeUlebEncodeUleb idx rem hIdx]
        dsimp only
        rw [natEqRefl 0, hE]
        rfl
      | memory idx =>
        have hIdx : idx < pow2 112 := by
          have hD := he.2.2; rw [hDesc] at hD; exact hD
        have hE : ({ name := e.name, desc := WExportDesc.memory idx } : WExport) = e := by
          cases e with
          | mk nm ds =>
            dsimp only at hDesc
            rw [hDesc]
        unfold encodeExportDesc
        dsimp only [List.cons_append, List.nil_append]
        rw [decodeUlebEncodeUleb idx rem hIdx]
        dsimp only
        rw [show natEq 2 0 = false from rfl, natEqRefl 2, hE]
        rfl)
      m.exports [] hw.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2
    rw [appendNil] at h0
    exact h0
  have hBodies : decodeVec decodeFuncBody (encodeVec encodeFuncBody m.funcs) =
      some (m.funcs.map (fun fn => (fn.locals, fn.body)), []) := by
    have hVecEq : encodeVec encodeFuncBody m.funcs =
        encodeVec (fun p : List WValType × List WInstr =>
          let b := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
          encodeUleb b.length ++ b) (m.funcs.map (fun fn => (fn.locals, fn.body))) := by
      rw [← encodeVecMap (fun fn => (fn.locals, fn.body)) _ m.funcs]
      rfl
    rw [hVecEq]
    have h0 := decodeVecEncodeVec
      (fun p : List WValType × List WInstr =>
        let b := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
        encodeUleb b.length ++ b)
      decodeFuncBody
      (fun p => p.1.length < pow2 112 ∧
        (encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]).length < pow2 112 ∧
        instrListWf p.2)
      (fun p rem hp => by
        dsimp only
        let bodyBytes := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
        rw [appendAssoc (encodeUleb bodyBytes.length) bodyBytes rem]
        unfold decodeFuncBody
        rw [decodeUlebEncodeUleb bodyBytes.length (bodyBytes ++ rem) hp.2.1]
        dsimp only
        rw [splitExactAppend bodyBytes rem]
        dsimp only
        have hLoc : decodeVec decodeOneLocal bodyBytes =
            some (p.1, encodeInstrs p.2 ++ [0x0b]) := by
          dsimp only [bodyBytes]
          rw [appendAssoc (encodeLocals p.1) (encodeInstrs p.2) [0x0b]]
          unfold encodeLocals
          change decodeVec decodeOneLocal (encodeVec (fun t => [1, encodeValType t]) p.1 ++ (encodeInstrs p.2 ++ [0x0b])) = _
          exact decodeVecEncodeVec (fun t => [1, encodeValType t]) decodeOneLocal (fun _ => True)
            (fun t r _ => by cases t <;> rfl) p.1 (encodeInstrs p.2 ++ [0x0b]) hp.1 (fun _ _ => trivial)
        rw [hLoc]
        dsimp only
        have hCode := decodeInstrsAuxStep ((encodeInstrs p.2 ++ [0x0b]).length + 1) p.2 0x0b []
          (Or.inl rfl) hp.2.2 (Nat.le_trans (instrListCostLeEncodeLen p.2) (Nat.le_succ _))
        rw [hCode]
        rfl)
      (m.funcs.map (fun fn => (fn.locals, fn.body))) []
      (by rw [lengthMap]; exact hw.2.1)
      (fun p hp => by
        obtain ⟨fn, hFnMem, hEq⟩ := memMapIff.mp hp
        have hFnWf := hw.2.2.2.2.2.2.2.2.2.2.2.1 fn hFnMem
        rw [← hEq]
        exact ⟨hFnWf.2.1, hFnWf.2.2.1, hFnWf.2.2.2⟩)
    rw [appendNil] at h0
    exact h0
  unfold encodeModule decodeModule decodeExpectSection
  dsimp only
  rw [appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader,
      appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader]
  have hHdrLen : wasmMagicHeader.length = 8 := rfl
  rw [← hHdrLen, splitExactAppend wasmMagicHeader]
  dsimp only
  rw [listNatEqRefl wasmMagicHeader]
  rw [show (!true) = false from rfl]
  dsimp only [cond]
  unfold encodeSection
  dsimp only [List.cons_append]
  rw [natEqRefl 1]
  dsimp only [cond]
  let sec3 := 3 :: (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
    encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let sec5 := 5 :: (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length ++
    (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages))
  let sec7 := 7 :: (encodeUleb (encodeVec encodeExport m.exports).length ++ encodeVec encodeExport m.exports)
  let sec10 := 10 :: (encodeUleb (encodeVec encodeFuncBody m.funcs).length ++ encodeVec encodeFuncBody m.funcs)
  rw [appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types),
      appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types),
      appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types)]
  rw [appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length) (encodeVec encodeFuncType m.types)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec encodeFuncType m.types)]
  dsimp only
  rw [hTypes]
  dsimp only [List.cons_append]
  rw [natEqRefl 3]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
        encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs),
      appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
        encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  rw [appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length)
        (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  dsimp only
  rw [hTypeIdxs]
  dsimp only [List.cons_append]
  rw [natEqRefl 5]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length ++
        (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages))]
  rw [appendAssoc (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length)
        (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)]
  dsimp only
  have hMem1 : decodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages) =
      some (1, encodeLimits m.memMinPages m.memMaxPages) := by rfl
  rw [hMem1]
  dsimp only
  rw [natEqRefl 1]
  dsimp only [cond]
  have hLim : decodeLimits (encodeLimits m.memMinPages m.memMaxPages) =
      some ((m.memMinPages, m.memMaxPages), []) := by
    cases hMax : m.memMaxPages with
    | none =>
      unfold encodeLimits decodeLimits
      dsimp only [List.cons_append]
      rw [List.nil_append, natEqRefl 0]
      dsimp only [cond]
      rw [← appendNil (encodeUleb m.memMinPages)]
      rw [decodeUlebEncodeUleb m.memMinPages [] hw.2.2.1]
    | some mx =>
      have hMx : mx < pow2 112 := by
        have hW := hw.2.2.2.1; rw [hMax] at hW; exact hW
      unfold encodeLimits decodeLimits
      dsimp only [List.cons_append]
      rw [List.nil_append, show natEq 1 0 = false from rfl, natEqRefl 1]
      dsimp only [cond]
      rw [decodeUlebEncodeUleb m.memMinPages (encodeUleb mx) hw.2.2.1]
      dsimp only
      rw [← appendNil (encodeUleb mx)]
      rw [decodeUlebEncodeUleb mx [] hMx]
  rw [hLim]
  dsimp only [List.cons_append]
  rw [natEqRefl 7]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeVec encodeExport m.exports).length) (encodeVec encodeExport m.exports)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec encodeExport m.exports)]
  dsimp only
  rw [hExports]
  dsimp only [List.cons_append]
  rw [natEqRefl 10]
  dsimp only [cond]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.2.2.1]
  dsimp only
  have hCodeSplit : splitExact (encodeVec encodeFuncBody m.funcs).length (encodeVec encodeFuncBody m.funcs) =
      some (encodeVec encodeFuncBody m.funcs, []) := by
    have h0 := splitExactAppend (encodeVec encodeFuncBody m.funcs) []
    rw [appendNil] at h0
    exact h0
  rw [hCodeSplit]
  dsimp only
  rw [hBodies]
  dsimp only
  rw [pairFuncBodiesSelf m.funcs]

private def allBoolList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBoolList p xs

private def hasNat (target : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => natEq x target || hasNat target xs

private theorem allBoolListTrue {α : Type} (p : α → Bool) (h : ∀ x, p x = true) :
    ∀ xs : List α, allBoolList p xs = true
  | [] => rfl
  | x :: xs => by
    unfold allBoolList
    rw [h x]
    exact allBoolListTrue p h xs

/-- Byte-level WASM float-opcode & import-section scanner: returns `true` iff `bs` is a valid
magic-header WASM module whose section IDs exclude `2` (Import), whose type/local declarations
exclude `f32`/`f64`, and whose code bodies contain zero float opcodes (`isFloatOpcodeByte`). -/
def scanWasmZeroFloat (bs : List Nat) : Bool :=
  match decodeModuleSections bs with
  | none => false
  | some ids =>
    match decodeModule bs with
    | none => false
    | some m =>
      !(hasNat 2 ids) &&
      allBoolList (fun ft =>
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.params &&
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.results) m.types &&
      allBoolList (fun fn =>
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) fn.locals &&
        instrsNoFloatOpcodes fn.body) m.funcs

theorem scanWasmZeroFloatEncodeModule (m : WModule) (hw : moduleWf m) :
    scanWasmZeroFloat (encodeModule m) = true := by
  unfold scanWasmZeroFloat
  obtain ⟨ids, hIds, hNo2⟩ := encodeModuleNoImportSection m hw
  have hIdsEq : ids = [1, 3, 5, 7, 10] := by
    have hE := encodeModuleSectionIds m hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1
    rw [hIds] at hE
    injection hE
  rw [hIds, hIdsEq, decodeModuleEncodeModule m hw]
  dsimp only
  have hTypes : allBoolList (fun ft : WFuncType =>
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.params &&
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.results) m.types = true := by
    apply allBoolListTrue
    intro ft
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) ft.params]
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) ft.results]
    rfl
  have hFuncs : allBoolList (fun fn : WFunc =>
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) fn.locals &&
      instrsNoFloatOpcodes fn.body) m.funcs = true := by
    apply allBoolListTrue
    intro fn
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) fn.locals]
    rw [allWInstrsZeroFloat fn.body]
    rfl
  rw [hTypes, hFuncs]
  rfl

theorem encodeModuleZeroFloatAndNoImports (m : WModule) (hw : moduleWf m) :
    (∃ ids, decodeModuleSections (encodeModule m) = some ids ∧ ¬ (2 ∈ ids)) ∧
    (decodeModule (encodeModule m) = some m) ∧
    (scanWasmZeroFloat (encodeModule m) = true) :=
  ⟨encodeModuleNoImportSection m hw, decodeModuleEncodeModule m hw, scanWasmZeroFloatEncodeModule m hw⟩


end Dao.Alignment.Runtime.WasmCodec
