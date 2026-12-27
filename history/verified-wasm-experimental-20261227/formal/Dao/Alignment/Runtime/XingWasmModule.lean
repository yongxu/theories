import Dao.Alignment.Runtime.WasmCodec
import Dao.Alignment.Runtime.XingTypeWasm

/-!
# Verified `Xing` Core Checking Kernel WASM Module

**Main theorem.** `verifiedXingWasm_bytecode_endToEnd_sound`: Decoding `verifiedXingWasmBytes`
recovers a zero-import, zero-float WebAssembly 1.0 module whose `xing_check_prop_type` and
`xing_check_sort_eq` accepted verdicts (`2`) directly imply `XingDescTyping.DHasType`.

Assembles the complete 32-function (`fnIdx 0..31`), 1-page (`65536` B), zero-import, zero-float
WebAssembly 1.0 module `verifiedXingWasmModule` (`verifiedXingWasmBytes`) exporting `"memory"`
plus 20 verified `Xing` checking entrypoints:
1. Structural & bytecode codec invariants (proved via `encodeModuleZeroFloatAndNoImports`):
   - `verifiedXingWasm_wf : moduleWf verifiedXingWasmModule`
   - `verifiedXingWasm_zero_imports`
   - `verifiedXingWasm_roundtrip`
   - `verifiedXingWasm_zero_floats`
2. Exact operational `execModule` refinements across all 4 layers:
   - Epistemic 4-bit wall lattice (`wall_valid`, `wall_join`, `wall_le`, `wall_is_pure_li`,
     `wall_contains`, `wall_allows_fix`, `wall_item_admit_ok`)
   - Semantic universe-level DAG algebra (`validate_level_dag`, `level_eval`, `level_can_be_zero`,
     `level_leq_dec`, `level_eq_dec`, `level_is_always_zero`) + semantic soundness corollaries
     into `levelLeq`, `LevelEq`, `levelIsAlwaysZero`, and `evalLevel`
   - `DTm` wall taint, De Bruijn closedness, and item prescan gates (`validate_tm_dag`,
     `tm_wall_of`, `tm_wall_ok`, `tm_is_closed`, `tm_prescan_item`)
   - `Sort`/`Pi`/`Var`-of-`Sort` declarative typing + semantic universe conversion
     (`xing_check_prop_type`, `xing_check_sort_eq`)
3. End-to-end Bytecode → Declarative `DHasType` Soundness:
   - `verifiedXingWasm_xingCheckPropType_sound`: when `xing_check_prop_type` returns `2` on
     valid linear-memory DAGs, `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero)`
     holds for every `env`, `sig`, `w`.
   - `verifiedXingWasm_xingCheckSortEq_sound`: when `xing_check_sort_eq` returns `2` on valid
     linear-memory DAGs, `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl))`
     holds for every `env`, `sig`, `w`.
4. Fail-Closed Bounds & Malformed-Input Theorems (zero memory mutation on rejection):
   - `verifiedXingWasm_validateLevelDag_bounds_fails_closed`
   - `verifiedXingWasm_validateTmDag_bounds_fails_closed`
   - `verifiedXingWasm_xingCheckPropType_bounds_fails_closed`
   - `verifiedXingWasm_xingCheckPropType_malformed_fails_closed`
   - `verifiedXingWasm_xingCheckSortEq_bounds_fails_closed`
   - `verifiedXingWasm_xingCheckSortEq_malformed_fails_closed`

**Scope & Honest Boundaries.**
- Covers the 4-bit epistemic wall lattice & item-admit law, bounded universe-level DAG algebra
  (`≤ 128` nodes, `≤ 16` params, `≤ 12` `imax`-RHS split params), `DTm` wall taint / closedness /
  prescan (`≤ 128` nodes, `≤ 128` signature items), and the `Sort`/`Pi`/`Var`-of-`Sort` typing
  fragment with semantic universe conversion (including impredicative `Prop` and universe-polymorphic
  types).
- Full β/ζ/δ/ι WHNF normalization, function-η conversion, inductive positivity/recursor synthesis,
  and arbitrary term bidirectional typing (`DInfer`/`DCheck`) remain outside this P3-A module and
  are scoped for P3-B.
- Host WASM runtime (Node/V8), OS, CPU, and separate Rust/Python binaries lie outside Lean's TCB.
-/

namespace Dao.Alignment.Runtime.XingWasmModule

set_option autoImplicit false
set_option genInjectivity false

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel levelLeq LevelEq levelIsAlwaysZero
  WallMask wallJoin wallLe wallLeBool wallMaskToBits
)
open Dao.Core.WenSemantics.XingDesc (DTm DescIndEnv DSig isClosedAt wallOfTm)
open Dao.Core.WenSemantics.XingDescTyping (DHasType)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.WasmCodec
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingLevelWasm
open Dao.Alignment.Runtime.XingLevelDecWasm
open Dao.Alignment.Runtime.XingLevelApiWasm
open Dao.Alignment.Runtime.XingTmWasm
open Dao.Alignment.Runtime.XingTmGateWasm
open Dao.Alignment.Runtime.XingTypeWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

/-! ## 1. Export Name Byte Lists & Module Assembly -/

def expBytesMemory : List Nat := [109, 101, 109, 111, 114, 121] -- "memory"
def expBytesWallValid : List Nat := [119, 97, 108, 108, 95, 118, 97, 108, 105, 100] -- "wall_valid"
def expBytesWallJoin : List Nat := [119, 97, 108, 108, 95, 106, 111, 105, 110] -- "wall_join"
def expBytesWallLe : List Nat := [119, 97, 108, 108, 95, 108, 101] -- "wall_le"
def expBytesWallIsPureLi : List Nat := [119, 97, 108, 108, 95, 105, 115, 95, 112, 117, 114, 101, 95, 108, 105] -- "wall_is_pure_li"
def expBytesWallContains : List Nat := [119, 97, 108, 108, 95, 99, 111, 110, 116, 97, 105, 110, 115] -- "wall_contains"
def expBytesWallAllowsFix : List Nat := [119, 97, 108, 108, 95, 97, 108, 108, 111, 119, 115, 95, 102, 105, 120] -- "wall_allows_fix"
def expBytesWallItemAdmitOk : List Nat := [119, 97, 108, 108, 95, 105, 116, 101, 109, 95, 97, 100, 109, 105, 116, 95, 111, 107] -- "wall_item_admit_ok"
def expBytesValidateLevelDag : List Nat := [118, 97, 108, 105, 100, 97, 116, 101, 95, 108, 101, 118, 101, 108, 95, 100, 97, 103] -- "validate_level_dag"
def expBytesLevelEval : List Nat := [108, 101, 118, 101, 108, 95, 101, 118, 97, 108] -- "level_eval"
def expBytesLevelCanBeZero : List Nat := [108, 101, 118, 101, 108, 95, 99, 97, 110, 95, 98, 101, 95, 122, 101, 114, 111] -- "level_can_be_zero"
def expBytesLevelLeqDec : List Nat := [108, 101, 118, 101, 108, 95, 108, 101, 113, 95, 100, 101, 99] -- "level_leq_dec"
def expBytesLevelEqDec : List Nat := [108, 101, 118, 101, 108, 95, 101, 113, 95, 100, 101, 99] -- "level_eq_dec"
def expBytesLevelIsAlwaysZero : List Nat := [108, 101, 118, 101, 108, 95, 105, 115, 95, 97, 108, 119, 97, 121, 115, 95, 122, 101, 114, 111] -- "level_is_always_zero"
def expBytesValidateTmDag : List Nat := [118, 97, 108, 105, 100, 97, 116, 101, 95, 116, 109, 95, 100, 97, 103] -- "validate_tm_dag"
def expBytesTmWallOf : List Nat := [116, 109, 95, 119, 97, 108, 108, 95, 111, 102] -- "tm_wall_of"
def expBytesTmWallOk : List Nat := [116, 109, 95, 119, 97, 108, 108, 95, 111, 107] -- "tm_wall_ok"
def expBytesTmIsClosed : List Nat := [116, 109, 95, 105, 115, 95, 99, 108, 111, 115, 101, 100] -- "tm_is_closed"
def expBytesTmPrescanItem : List Nat := [116, 109, 95, 112, 114, 101, 115, 99, 97, 110, 95, 105, 116, 101, 109] -- "tm_prescan_item"
def expBytesXingCheckPropType : List Nat := [120, 105, 110, 103, 95, 99, 104, 101, 99, 107, 95, 112, 114, 111, 112, 95, 116, 121, 112, 101] -- "xing_check_prop_type"
def expBytesXingCheckSortEq : List Nat := [120, 105, 110, 103, 95, 99, 104, 101, 99, 107, 95, 115, 111, 114, 116, 95, 101, 113] -- "xing_check_sort_eq"

/-- Complete 32-function verified `Xing` WASM 1.0 module (0 imports, 0 floats, 1 memory page = 65536 B). -/
def verifiedXingWasmModule : WModule :=
  { types := xingWasmTypes
    funcs :=
      [ fnWallValid,              -- 0
        fnWallJoin,               -- 1
        fnWallLe,                 -- 2
        fnWallIsPureLi,           -- 3
        fnWallContains,           -- 4
        fnWallAllowsFix,          -- 5
        fnWallItemAdmitOk,        -- 6
        fnValidateLevelDag,       -- 7
        fnLevelEval,              -- 8
        fnLevelCanBeZero,         -- 9
        fnNormZero,               -- 10
        fnNormNone,               -- 11
        fnNormSucc,               -- 12
        fnNormMax,                -- 13
        fnNormLeq,                -- 14
        fnEvalBranchDag,          -- 15
        fnComputeImaxRhs,         -- 16
        fnExtractSplitBits,       -- 17
        fnBuildPosMask,           -- 18
        fnLevelLeqCore,           -- 19
        fnLevelLeqDec,            -- 20
        fnLevelEqDec,             -- 21
        fnLevelIsAlwaysZeroCore,  -- 22
        fnLevelIsAlwaysZero,      -- 23
        fnValidateTmDag,          -- 24
        fnTmWallOf,               -- 25
        fnTmWallOk,               -- 26
        fnTmIsClosed,             -- 27
        fnTmPrescanItem,          -- 28
        fnSortOfCore,             -- 29
        fnXingCheckPropType,      -- 30
        fnXingCheckSortEq         -- 31
      ]
    memMinPages := 1
    memMaxPages := some 1
    exports :=
      [ { name := expBytesMemory, desc := .memory 0 },
        { name := expBytesWallValid, desc := .func 0 },
        { name := expBytesWallJoin, desc := .func 1 },
        { name := expBytesWallLe, desc := .func 2 },
        { name := expBytesWallIsPureLi, desc := .func 3 },
        { name := expBytesWallContains, desc := .func 4 },
        { name := expBytesWallAllowsFix, desc := .func 5 },
        { name := expBytesWallItemAdmitOk, desc := .func 6 },
        { name := expBytesValidateLevelDag, desc := .func 7 },
        { name := expBytesLevelEval, desc := .func 8 },
        { name := expBytesLevelCanBeZero, desc := .func 9 },
        { name := expBytesLevelLeqDec, desc := .func 20 },
        { name := expBytesLevelEqDec, desc := .func 21 },
        { name := expBytesLevelIsAlwaysZero, desc := .func 23 },
        { name := expBytesValidateTmDag, desc := .func 24 },
        { name := expBytesTmWallOf, desc := .func 25 },
        { name := expBytesTmWallOk, desc := .func 26 },
        { name := expBytesTmIsClosed, desc := .func 27 },
        { name := expBytesTmPrescanItem, desc := .func 28 },
        { name := expBytesXingCheckPropType, desc := .func 30 },
        { name := expBytesXingCheckSortEq, desc := .func 31 }
      ] }

/-- Deterministic WASM 1.0 binary bytes emitted from `verifiedXingWasmModule`. -/
def verifiedXingWasmBytes : List Nat :=
  encodeModule verifiedXingWasmModule

/-! ## 2. Fast Well-Formedness, Zero-Import, Zero-Float & Codec Roundtrip Theorems -/

private def smallBound : Nat := 1048576

private theorem ltPow2_112OfBlt {n : Nat} (h : Nat.blt n smallBound = true) : n < pow2 112 :=
  Nat.lt_of_lt_of_le (natBltTrueIff.mp h) (pow2Mono (natBleTrueIff 20 112 |>.mp rfl))

private theorem lengthAppend {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => (congrArg Nat.succ (lengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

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
      | true => rw [hT, Bool.true_and] at h; exact ⟨instrListWfOfBool tb hT, instrListWfOfBool eb h⟩
    | .br _, h => ltPow2_112OfBlt h | .brIf _, h => ltPow2_112OfBlt h
    | .call _, h => ltPow2_112OfBlt h
    | .localGet _, h => ltPow2_112OfBlt h | .localSet _, h => ltPow2_112OfBlt h | .localTee _, h => ltPow2_112OfBlt h
    | .i32Load _, h => ltPow2_112OfBlt h | .i64Load _, h => ltPow2_112OfBlt h
    | .i32Store _, h => ltPow2_112OfBlt h | .i64Store _, h => ltPow2_112OfBlt h
    | .i32Const _, h => natBltTrueIff.mp h | .i64Const _, h => natBltTrueIff.mp h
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
      | true => rw [hI, Bool.true_and] at h; exact ⟨instrWfOfBool i hI, instrListWfOfBool rest h⟩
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
  | true => rw [hP, Bool.true_and] at h; exact ⟨ltPow2_112OfBlt hP, ltPow2_112OfBlt h⟩

private theorem encodeUlebAuxLen : ∀ (fuel n : Nat), (encodeUlebAux fuel n).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, n => by
    unfold encodeUlebAux
    cases Nat.blt n 128 with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false => dsimp only [cond, List.length]; exact Nat.succ_le_succ (encodeUlebAuxLen fuel (n / 128))

private theorem encodeUlebLen (n : Nat) : (encodeUleb n).length ≤ 17 := encodeUlebAuxLen 16 n

private theorem encodeSlebNonNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNonNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNonNegAux; dsimp only
    cases (natEq (v / 128) 0 && Nat.blt (v % 128) 64) with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false => dsimp only [cond, List.length]; exact Nat.succ_le_succ (encodeSlebNonNegAuxLen fuel (v / 128))

private theorem encodeSlebNegAuxLen : ∀ (fuel v : Nat), (encodeSlebNegAux fuel v).length ≤ fuel + 1
  | 0, _ => Nat.le_refl 1
  | fuel + 1, v => by
    unfold encodeSlebNegAux; dsimp only
    cases (natEq (v / 128) 0 && Nat.blt (v % 128) 64) with
    | true => exact Nat.succ_le_succ (Nat.zero_le (fuel + 1))
    | false => dsimp only [cond, List.length]; exact Nat.succ_le_succ (encodeSlebNegAuxLen fuel (v / 128))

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
    | .drop => natBleTrueIff 1 20 |>.mp rfl | .select => natBleTrueIff 1 20 |>.mp rfl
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
    | i :: rest => by unfold encodeInstrs instrsMaxBytes; rw [lengthAppend]; exact Nat.add_le_add (encodeInstrLen i) (encodeInstrsLen rest)
end

private theorem encodeLocalsLen (ls : List WValType) : (encodeLocals ls).length ≤ 17 + ls.length * 2 := by
  have hEq : encodeLocals ls = encodeUleb ls.length ++ ls.flatMap (fun t => [1, encodeValType t]) := by
    unfold encodeLocals; apply congrArg (encodeUleb ls.length ++ ·)
    induction ls with | nil => rfl | cons x xs ih => exact congrArg ([1, encodeValType x] ++ ·) ih
  rw [hEq, lengthAppend]
  have hAux : ∀ xs : List WValType, (xs.flatMap (fun t => [1, encodeValType t])).length ≤ xs.length * 2 := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons _ ys ih =>
      rw [show (_ :: _).flatMap _ = _ ++ _ from rfl, lengthAppend]
      change 2 + (ys.flatMap _).length ≤ (ys.length + 1) * 2
      rw [addMulSplit, Nat.one_mul, Nat.add_comm (ys.length * 2) 2]; exact Nat.add_le_add_left ih 2
  exact Nat.add_le_add (encodeUlebLen ls.length) (hAux ls)

private def funcBodyMaxBytes (fn : WFunc) : Nat :=
  17 + (17 + fn.locals.length * 2) + instrsMaxBytes fn.body + 1

private theorem encodeFuncBodyLen (fn : WFunc) : (encodeFuncBody fn).length ≤ funcBodyMaxBytes fn := by
  unfold encodeFuncBody funcBodyMaxBytes
  rw [lengthAppend, lengthAppend, lengthAppend, List.length_singleton]
  have hRes := Nat.add_le_add
    (encodeUlebLen ((encodeLocals fn.locals).length + (encodeInstrs fn.body).length + 1))
    (Nat.add_le_add_right (Nat.add_le_add (encodeLocalsLen fn.locals) (encodeInstrsLen fn.body)) 1)
  have hRe : 17 + (17 + fn.locals.length * 2 + instrsMaxBytes fn.body + 1) =
      17 + (17 + fn.locals.length * 2) + instrsMaxBytes fn.body + 1 := by
    rw [← Nat.add_assoc 17 (17 + fn.locals.length * 2 + instrsMaxBytes fn.body) 1,
        ← Nat.add_assoc 17 (17 + fn.locals.length * 2) (instrsMaxBytes fn.body)]
  rw [hRe] at hRes; exact hRes

private def funcBodiesMaxBytes : List WFunc → Nat
  | [] => 17
  | fn :: fns => funcBodyMaxBytes fn + funcBodiesMaxBytes fns

private theorem encodeVecFuncBodyLen (fns : List WFunc) :
    (encodeVec encodeFuncBody fns).length ≤ funcBodiesMaxBytes fns := by
  have hEq : encodeVec encodeFuncBody fns = encodeUleb fns.length ++ fns.flatMap encodeFuncBody := by
    unfold encodeVec; apply congrArg (encodeUleb fns.length ++ ·)
    induction fns with | nil => rfl | cons x xs ih => exact congrArg (encodeFuncBody x ++ ·) ih
  rw [hEq, lengthAppend]
  have hList : ∀ xs : List WFunc, (xs.flatMap encodeFuncBody).length + 17 ≤ funcBodiesMaxBytes xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 17
    | cons f fs ih => rw [show (_ :: _).flatMap _ = _ ++ _ from rfl, lengthAppend, Nat.add_assoc]; exact Nat.add_le_add (encodeFuncBodyLen f) ih
  exact Nat.le_trans (Nat.add_le_add_right (encodeUlebLen _) _) (Nat.add_comm 17 _ ▸ hList fns)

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
          unfold funcBodyMaxBytes; rw [lengthAppend, lengthAppend, List.length_singleton]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (encodeLocalsLen fn.locals) (encodeInstrsLen fn.body)) 1)
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ 17) _) 1)
        exact ⟨ltPow2_112OfBlt h1, ltPow2_112OfBlt h2, Nat.lt_of_le_of_lt hBody (ltPow2_112OfBlt h3), instrListWfOfBool fn.body h⟩

private def exportWfBool (e : WExport) : Bool :=
  Nat.blt e.name.length smallBound &&
  listAllBool (fun b => Nat.blt b 256) e.name &&
  match e.desc with | .func idx => Nat.blt idx smallBound | .memory idx => Nat.blt idx smallBound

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
      cases hD : e.desc with | func _ => rw [hD] at h; exact ltPow2_112OfBlt h | memory _ => rw [hD] at h; exact ltPow2_112OfBlt h

set_option maxRecDepth 8192 in
theorem verifiedXingWasm_wf : moduleWf verifiedXingWasmModule :=
  ⟨ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl,
   ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl, ltPow2_112OfBlt rfl,
   Nat.lt_of_le_of_lt (encodeVecFuncBodyLen verifiedXingWasmModule.funcs) (ltPow2_112OfBlt rfl),
   listAllOfBool funcTypeWfOfBool verifiedXingWasmModule.types rfl,
   listAllOfBool funcWfOfBool verifiedXingWasmModule.funcs rfl,
   listAllOfBool exportWfOfBool verifiedXingWasmModule.exports rfl⟩

theorem verifiedXingWasm_zero_imports :
    ∃ ids, decodeModuleSections verifiedXingWasmBytes = some ids ∧ ¬ (2 ∈ ids) :=
  (encodeModuleZeroFloatAndNoImports verifiedXingWasmModule verifiedXingWasm_wf).1

theorem verifiedXingWasm_roundtrip :
    decodeModule verifiedXingWasmBytes = some verifiedXingWasmModule :=
  (encodeModuleZeroFloatAndNoImports verifiedXingWasmModule verifiedXingWasm_wf).2.1

theorem verifiedXingWasm_zero_floats :
    scanWasmZeroFloat verifiedXingWasmBytes = true :=
  (encodeModuleZeroFloatAndNoImports verifiedXingWasmModule verifiedXingWasm_wf).2.2

/-! ## 3. Readiness Witnesses & Generic `execModule` Combinator -/

private theorem verifiedXingNormReady : LevelNormCallsReady verifiedXingWasmModule :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem verifiedXingCoreReady : LevelCoreCallsReady verifiedXingWasmModule :=
  ⟨verifiedXingNormReady, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem verifiedXingLevelApiReady : LevelApiCallsReady verifiedXingWasmModule :=
  ⟨verifiedXingCoreReady, rfl, rfl, rfl, rfl, rfl⟩

private theorem verifiedXingTmGateReady : TmGateCallsReady verifiedXingWasmModule :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem verifiedXingTypeReady : TypeCallsReady verifiedXingWasmModule :=
  ⟨verifiedXingCoreReady, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execModule_i64_1 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i64_2 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i64_4 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i64 a0, .i64 a1, .i64 a2, .i64 a3] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_2 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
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

private theorem execModule_i32_3 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_4 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2, .i32 a3] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_5 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_6 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_3_i64 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2, .i64 a3] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem execModule_i32_5_i64 {mod : WModule} {fuel fIdx : Nat} {name : List Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} {mem memOut : WMem} {fn : WFunc} {ft : WFuncType} {res : Nat} {lsOut : List WVal}
    (hExp : findExportFuncIdx mod.exports name = some fIdx)
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32, .i32, .i64]) (hRes : ft.results = [.i64])
    (hEx : execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execModule mod fuel name [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] mem = .ok [.i64 res] memOut := by
  unfold execModule execFunc
  rw [hExp]; dsimp only; rw [hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WExecResult.trap | .outOfFuel => WExecResult.outOfFuel) = _
  cases hEx with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

private theorem extractOkI64 {v1 v2 : Nat} {m1 m2 : WMem}
    (h : WExecResult.ok [.i64 v1] m1 = WExecResult.ok [.i64 v2] m2) : v1 = v2 := by
  injection h with hVs _; injection hVs with hV _; injection hV

/-! ## 4. Top-Level `execModule` Refinements & End-to-End Semantic Soundness -/

-- 4A. Epistemic 4-bit Wall Lattice (`fnIdx 0..6`)

theorem verifiedXingWasm_refines_wallValid (fuel raw : Nat) (hRaw : raw < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallValid [.i64 raw] mem =
      .ok [.i64 (cond (Nat.ble raw 15) 1 0)] mem :=
  execModule_i64_1 rfl rfl rfl rfl rfl (Or.inl (execWallValidBody verifiedXingWasmModule fuel raw hRaw mem))

theorem verifiedXingWasm_refines_wallJoin (fuel a b : Nat) (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallJoin [.i64 a, .i64 b] mem =
      .ok [.i64 (wallMaskToBits (wallJoin (wallMaskFromBits a) (wallMaskFromBits b)))] mem :=
  execModule_i64_2 rfl rfl rfl rfl rfl (Or.inl (execWallJoinBody verifiedXingWasmModule fuel a b ha hb mem))

theorem verifiedXingWasm_refines_wallLe (fuel a b : Nat) (ha : a < u64Mod) (hb : b < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallLe [.i64 a, .i64 b] mem =
      .ok [.i64 (cond (wallLeBool (wallMaskFromBits a) (wallMaskFromBits b)) 1 0)] mem :=
  execModule_i64_2 rfl rfl rfl rfl rfl (Or.inl (execWallLeBody verifiedXingWasmModule fuel a b ha hb mem))

theorem verifiedXingWasm_refines_wallIsPureLi (fuel a : Nat) (ha : a < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallIsPureLi [.i64 a] mem =
      .ok [.i64 (cond (natEq (wallMaskToBits (wallMaskFromBits a)) 0) 1 0)] mem :=
  execModule_i64_1 rfl rfl rfl rfl rfl (Or.inl (execWallIsPureLiBody verifiedXingWasmModule fuel a ha mem))

theorem verifiedXingWasm_refines_wallContains (fuel a bit : Nat) (ha : a < u64Mod) (hb : bit < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallContains [.i64 a, .i64 bit] mem =
      .ok [.i64 (cond (wallLeBool (wallMaskFromBits bit) (wallMaskFromBits a)) 1 0)] mem :=
  execModule_i64_2 rfl rfl rfl rfl rfl (Or.inl (execWallContainsBody verifiedXingWasmModule fuel a bit ha hb mem))

theorem verifiedXingWasm_refines_wallAllowsFix (fuel w : Nat) (hw : w < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallAllowsFix [.i64 w] mem =
      .ok [.i64 (cond (wallMaskFromBits w).yun 1 0)] mem :=
  execModule_i64_1 rfl rfl rfl rfl rfl (Or.inl (execWallAllowsFixBody verifiedXingWasmModule fuel w hw mem))

theorem verifiedXingWasm_refines_wallItemAdmitOk (fuel wall role bk hf : Nat)
    (hw : wall < u64Mod) (hr : role < u64Mod) (hb : bk < u64Mod) (hfLt : hf < u64Mod) (mem : WMem) :
    execModule verifiedXingWasmModule fuel expBytesWallItemAdmitOk [.i64 wall, .i64 role, .i64 bk, .i64 hf] mem =
      .ok [.i64 (cond (wallItemAdmitSpec wall role bk hf) 1 0)] mem :=
  execModule_i64_4 rfl rfl rfl rfl rfl (Or.inl (execWallItemAdmitOkBody verifiedXingWasmModule fuel wall role bk hf hw hr hb hfLt mem))

-- 4B. Universe-Level DAG Algebra (`fnIdx 7, 8, 9, 20, 21, 23`)

theorem verifiedXingWasm_refines_validateLevelDag (fuel ptr : Nat) (nodes : List LevelNode) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : ptr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hFuel : nodes.length + 1 ≤ fuel)
    (hDag : memHasLevelDag mem ptr nodes) :
    execModule verifiedXingWasmModule fuel expBytesValidateLevelDag [.i32 ptr, .i32 nodes.length] mem =
      .ok [.i64 (cond (levelDagWf nodes) 1 0)] mem := by
  obtain ⟨_, hT, hF⟩ := execValidateLevelDagBodyOk verifiedXingWasmModule fuel ptr nodes hLen hEnd hFuel mem hDag
  cases hWf : levelDagWf nodes with
  | true => exact execModule_i32_2 rfl rfl rfl rfl rfl (Or.inl (hT hWf))
  | false =>
    obtain ⟨_, hR⟩ := hF hWf
    exact execModule_i32_2 rfl rfl rfl rfl rfl (Or.inr hR)

theorem verifiedXingWasm_refines_levelEval (fuel nodesPtr root envPtr outPtr : Nat)
    (nodes : List LevelNode) (env : Nat → Nat) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod) (hEnvPtr : envPtr ≤ 32640) (hOutPtr : outPtr ≤ 32760)
    (hPages : 1 ≤ mem.pages) (hFuel : nodes.length + 2 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) (hEnv : memHasValArray mem envPtr env) :
    ∃ memOut,
      memOut.pages = mem.pages ∧
      if levelDagWf nodes && Nat.blt root nodes.length then
        match evalLevelDag env nodes with
        | some _ =>
          execModule verifiedXingWasmModule fuel expBytesLevelEval [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] mem =
            .ok [.i64 1] memOut ∧
          loadU64LE memOut outPtr = some (evalLevel env (decodeLevel nodes root))
        | none =>
          execModule verifiedXingWasmModule fuel expBytesLevelEval [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] mem =
            .ok [.i64 0] memOut
      else
        execModule verifiedXingWasmModule fuel expBytesLevelEval [.i32 nodesPtr, .i32 nodes.length, .i32 root, .i32 envPtr, .i32 outPtr] mem =
          .ok [.i64 0] memOut := by
  obtain ⟨_, memOut, hPg, hRes⟩ := execLevelEvalBody verifiedXingWasmModule fuel nodesPtr root envPtr outPtr nodes env mem
    verifiedXingLevelApiReady hLen hEnd hR32 hEnvPtr hOutPtr hPages hFuel hDag hEnv
  refine ⟨memOut, hPg, ?_⟩
  cases hCond : levelDagWf nodes && Nat.blt root nodes.length with
  | false =>
    rw [hCond, if_neg Bool.noConfusion] at hRes; rw [if_neg Bool.noConfusion]
    exact execModule_i32_5 rfl rfl rfl rfl rfl (Or.inr hRes)
  | true =>
    rw [hCond, if_pos rfl] at hRes; rw [if_pos rfl]
    cases hEv : evalLevelDag env nodes with
    | none => rw [hEv] at hRes; exact execModule_i32_5 rfl rfl rfl rfl rfl (Or.inr hRes)
    | some _ => rw [hEv] at hRes; exact ⟨execModule_i32_5 rfl rfl rfl rfl rfl (Or.inl hRes.1), hRes.2⟩

theorem verifiedXingWasm_refines_levelCanBeZero (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod) (hPages : 1 ≤ mem.pages) (hFuel : nodes.length + 2 ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    let expected : Nat :=
      if levelDagWf nodes && Nat.blt root nodes.length then
        cond (natEq (evalLevel (fun _ => 0) (decodeLevel nodes root)) 0) 2 1
      else 0
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesLevelCanBeZero [.i32 nodesPtr, .i32 nodes.length, .i32 root] mem =
        .ok [.i64 expected] memOut := by
  obtain ⟨_, memOut, hPg, _, _, hEx⟩ := execLevelCanBeZeroBody verifiedXingWasmModule fuel nodesPtr root nodes mem
    verifiedXingLevelApiReady hLen hEnd hR32 hPages hFuel hDag
  exact ⟨memOut, hPg, execModule_i32_3 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_refines_levelLeqDec (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesLevelLeqDec [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] mem =
        .ok [.i64 (levelLeqDag nodes rootA rootB)] memOut := by
  obtain ⟨_, memOut, hPg, _, _, hEx⟩ := execLevelLeqDecBody verifiedXingWasmModule fuel nodesPtr rootA rootB nodes mem
    verifiedXingLevelApiReady hLen hEnd hA32 hB32 hPages hFuel hDag
  exact ⟨memOut, hPg, execModule_i32_4 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_levelLeqDec_sound (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem memOut : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes)
    (hOk : execModule verifiedXingWasmModule fuel expBytesLevelLeqDec [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] mem =
      .ok [.i64 2] memOut) :
    levelLeq (decodeLevel nodes rootA) (decodeLevel nodes rootB) := by
  obtain ⟨_, _, hRef⟩ := verifiedXingWasm_refines_levelLeqDec fuel nodesPtr rootA rootB nodes mem hLen hEnd hA32 hB32 hPages hFuel hDag
  exact levelLeqDagSound (extractOkI64 (hRef.symm.trans hOk))

theorem verifiedXingWasm_refines_levelEqDec (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesLevelEqDec [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] mem =
        .ok [.i64 (levelEqDag nodes rootA rootB)] memOut := by
  obtain ⟨_, memOut, hPg, _, _, hEx⟩ := execLevelEqDecBody verifiedXingWasmModule fuel nodesPtr rootA rootB nodes mem
    verifiedXingLevelApiReady hLen hEnd hA32 hB32 hPages hFuel hDag
  exact ⟨memOut, hPg, execModule_i32_4 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_levelEqDec_sound (fuel nodesPtr rootA rootB : Nat)
    (nodes : List LevelNode) (mem memOut : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hA32 : rootA < u32Mod) (hB32 : rootB < u32Mod)
    (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes)
    (hOk : execModule verifiedXingWasmModule fuel expBytesLevelEqDec [.i32 nodesPtr, .i32 nodes.length, .i32 rootA, .i32 rootB] mem =
      .ok [.i64 2] memOut) :
    LevelEq (decodeLevel nodes rootA) (decodeLevel nodes rootB) := by
  obtain ⟨_, _, hRef⟩ := verifiedXingWasm_refines_levelEqDec fuel nodesPtr rootA rootB nodes mem hLen hEnd hA32 hB32 hPages hFuel hDag
  exact levelEqDagSound (extractOkI64 (hRef.symm.trans hOk))

theorem verifiedXingWasm_refines_levelIsAlwaysZero (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod) (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes) :
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesLevelIsAlwaysZero [.i32 nodesPtr, .i32 nodes.length, .i32 root] mem =
        .ok [.i64 (levelIsAlwaysZeroDag nodes root)] memOut := by
  obtain ⟨_, memOut, hPg, _, _, hEx⟩ := execLevelIsAlwaysZeroBody verifiedXingWasmModule fuel nodesPtr root nodes mem
    verifiedXingLevelApiReady hLen hEnd hR32 hPages hFuel hDag
  exact ⟨memOut, hPg, execModule_i32_3 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_levelIsAlwaysZero_sound (fuel nodesPtr root : Nat)
    (nodes : List LevelNode) (mem memOut : WMem)
    (hLen : nodes.length ≤ maxLevelNodes)
    (hEnd : nodesPtr + nodes.length * levelNodeSize ≤ xingCallerEnd)
    (hR32 : root < u32Mod) (hPages : 1 ≤ mem.pages) (hFuel : 4096 + 2 + (nodes.length + 21) ≤ fuel)
    (hDag : memHasLevelDag mem nodesPtr nodes)
    (hOk : execModule verifiedXingWasmModule fuel expBytesLevelIsAlwaysZero [.i32 nodesPtr, .i32 nodes.length, .i32 root] mem =
      .ok [.i64 2] memOut) :
    levelIsAlwaysZero (decodeLevel nodes root) := by
  obtain ⟨_, _, hRef⟩ := verifiedXingWasm_refines_levelIsAlwaysZero fuel nodesPtr root nodes mem hLen hEnd hR32 hPages hFuel hDag
  exact levelIsAlwaysZeroDagSound (extractOkI64 (hRef.symm.trans hOk))

-- 4C. `DTm` Validation, Wall Taint, Closedness & Prescan Gates (`fnIdx 24..28`)

theorem verifiedXingWasm_refines_validateTmDag (fuel ptr numLvl : Nat) (tms : List TmNode) (mem : WMem)
    (hLen : tms.length ≤ maxTmNodes) (hLvl : numLvl ≤ maxLevelNodes)
    (hEnd : ptr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hFuel : tms.length + 1 ≤ fuel) (hDag : memHasTmDag mem ptr tms) :
    execModule verifiedXingWasmModule fuel expBytesValidateTmDag [.i32 ptr, .i32 tms.length, .i32 numLvl] mem =
      .ok [.i64 (cond (tmDagWf numLvl tms) 1 0)] mem := by
  obtain ⟨_, hT, hF⟩ := execValidateTmDagBodyOk verifiedXingWasmModule fuel ptr numLvl tms hLen hLvl hEnd hFuel mem hDag
  cases hWf : tmDagWf numLvl tms with
  | true => exact execModule_i32_3 rfl rfl rfl rfl rfl (Or.inl (hT hWf))
  | false =>
    obtain ⟨_, hR⟩ := hF hWf
    exact execModule_i32_3 rfl rfl rfl rfl rfl (Or.inr hR)

theorem verifiedXingWasm_refines_tmWallOf (fuel tmPtr rootIdx sigPtr numSig outPtr : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hWf : tmDagWf maxLevelNodes tms = true) (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems) (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hOutPtr : outPtr ≤ 65528) (hPages : 1 ≤ mem.pages) (hFuel : tms.length + 2 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms) (hSig : memHasSigWalls mem sigPtr sig numSig) :
    ∃ memOut, memOut.pages = mem.pages ∧
      match tmWallOfPrefix sig numSig tms tms.length with
      | some _ =>
        execModule verifiedXingWasmModule fuel expBytesTmWallOf [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i32 outPtr] mem =
          .ok [.i64 1] memOut ∧
        loadU64LE memOut outPtr = some (wallMaskToBits (wallOfTm sig (decodeTm lvls tms rootIdx))) ∧
        tmConstsLt numSig (decodeTm lvls tms rootIdx) = true
      | none =>
        execModule verifiedXingWasmModule fuel expBytesTmWallOf [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i32 outPtr] mem =
          .ok [.i64 0] memOut := by
  obtain ⟨_, memOut, hPg, _, hRes⟩ := execTmWallOfBody verifiedXingWasmModule fuel tmPtr rootIdx sigPtr numSig outPtr lvls tms sig mem
    verifiedXingTmGateReady hWf hRoot hTmEnd hSigLen hSigEnd hOutPtr hPages hFuel hDag hSig
  refine ⟨memOut, hPg, ?_⟩
  cases hP : tmWallOfPrefix sig numSig tms tms.length with
  | none => rw [hP] at hRes; exact execModule_i32_6 rfl rfl rfl rfl rfl (Or.inr hRes)
  | some _ => rw [hP] at hRes; exact ⟨execModule_i32_6 rfl rfl rfl rfl rfl (Or.inl hRes.1), hRes.2.1, hRes.2.2⟩

theorem verifiedXingWasm_refines_tmWallOk (fuel tmPtr rootIdx sigPtr numSig itemWallBits : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hWf : tmDagWf maxLevelNodes tms = true) (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems) (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hItemW : itemWallBits < 16) (hPages : 1 ≤ mem.pages) (hFuel : tms.length + 3 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms) (hSig : memHasSigWalls mem sigPtr sig numSig) :
    ∃ memOut, memOut.pages = mem.pages ∧
      match tmWallOfPrefix sig numSig tms tms.length with
      | some _ =>
        let ok := wallLeBool (wallOfTm sig (decodeTm lvls tms rootIdx)) (wallMaskFromBits itemWallBits)
        execModule verifiedXingWasmModule fuel expBytesTmWallOk [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 itemWallBits] mem =
          .ok [.i64 (cond ok 2 1)] memOut ∧
        tmConstsLt numSig (decodeTm lvls tms rootIdx) = true
      | none =>
        execModule verifiedXingWasmModule fuel expBytesTmWallOk [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 itemWallBits] mem =
          .ok [.i64 0] memOut := by
  obtain ⟨_, memOut, hPg, _, hRes⟩ := execTmWallOkBody verifiedXingWasmModule fuel tmPtr rootIdx sigPtr numSig itemWallBits lvls tms sig mem
    verifiedXingTmGateReady hWf hRoot hTmEnd hSigLen hSigEnd hItemW hPages hFuel hDag hSig
  refine ⟨memOut, hPg, ?_⟩
  cases hP : tmWallOfPrefix sig numSig tms tms.length with
  | none => rw [hP] at hRes; exact execModule_i32_5_i64 rfl rfl rfl rfl rfl (Or.inr hRes)
  | some _ => rw [hP] at hRes; exact ⟨execModule_i32_5_i64 rfl rfl rfl rfl rfl (Or.inl hRes.1), hRes.2⟩

theorem verifiedXingWasm_refines_tmIsClosed (fuel tmPtr rootIdx bound : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hWf : tmDagWf maxLevelNodes tms = true) (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hBound : bound < u64Mod) (hPages : 1 ≤ mem.pages) (hFuel : tms.length + 2 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms) :
    ∃ memOut, memOut.pages = mem.pages ∧
      match tmMinBoundPrefix tms tms.length with
      | some _ =>
        execModule verifiedXingWasmModule fuel expBytesTmIsClosed [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i64 bound] mem =
          .ok [.i64 (cond (isClosedAt bound (decodeTm lvls tms rootIdx)) 2 1)] memOut
      | none =>
        execModule verifiedXingWasmModule fuel expBytesTmIsClosed [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i64 bound] mem =
          .ok [.i64 0] memOut := by
  obtain ⟨_, memOut, hPg, _, hRes⟩ := execTmIsClosedBody verifiedXingWasmModule fuel tmPtr rootIdx bound lvls tms mem
    verifiedXingTmGateReady hWf hRoot hTmEnd hBound hPages hFuel hDag
  refine ⟨memOut, hPg, ?_⟩
  cases hP : tmMinBoundPrefix tms tms.length with
  | none => rw [hP] at hRes; exact execModule_i32_3_i64 rfl rfl rfl rfl rfl (Or.inr hRes)
  | some _ => rw [hP] at hRes; exact execModule_i32_3_i64 rfl rfl rfl rfl rfl (Or.inl hRes)

theorem verifiedXingWasm_refines_tmPrescanItem (fuel tmPtr rootIdx sigPtr numSig flags : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hWf : tmDagWf maxLevelNodes tms = true) (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems) (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hFlags : flags ≤ 127) (hBk : flags / 32 ≤ 2)
    (hPages : 1 ≤ mem.pages) (hFuel : tms.length + 4 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms) (hSig : memHasSigWalls mem sigPtr sig numSig)
    (hWallAcc : ∃ acc, tmWallOfPrefix sig numSig tms tms.length = some acc)
    (hMinAcc : ∃ acc, tmMinBoundPrefix tms tms.length = some acc) :
    let itemW := bitAnd64 flags 15
    let role := bitAnd64 (flags / 16) 1
    let bk := flags / 32
    let t := decodeTm lvls tms rootIdx
    let wallOk := wallLeBool (wallOfTm sig t) (wallMaskFromBits itemW)
    let closedOk := isClosedAt 0 t
    let admitOk := wallItemAdmitSpec itemW role bk (cond (tmHasFix t) 1 0)
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesTmPrescanItem [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 flags] mem =
        .ok [.i64 (cond (wallOk && closedOk && admitOk) 2 1)] memOut ∧
      tmConstsLt numSig t = true := by
  obtain ⟨_, memOut, hPg, hEx, hConsts⟩ := execTmPrescanItemBody verifiedXingWasmModule fuel tmPtr rootIdx sigPtr numSig flags lvls tms sig mem
    verifiedXingTmGateReady hWf hRoot hTmEnd hSigLen hSigEnd hFlags hBk hPages hFuel hDag hSig hWallAcc hMinAcc
  exact ⟨memOut, hPg, execModule_i32_5_i64 rfl rfl rfl rfl rfl hEx, hConsts⟩

-- 4D. Declarative `DHasType` Fragment (`fnIdx 30..31`) & End-to-End Bytecode Soundness

theorem verifiedXingWasm_refines_xingCheckPropType (fuel lvlPtr tmPtr rootIdx : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages) (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms) :
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesXingCheckPropType [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] mem =
        .ok [.i64 (xingCheckPropSpec lvls tms rootIdx)] memOut := by
  obtain ⟨_, memOut, hPg, hEx⟩ := execXingCheckPropTypeBody verifiedXingWasmModule fuel lvlPtr tmPtr rootIdx lvls tms mem
    verifiedXingTypeReady hLvlWf hTmWf hRoot hLvlEnd hTmEnd hPages hFuel hLvlDag hTmDag
  exact ⟨memOut, hPg, execModule_i32_5 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_xingCheckPropType_sound (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (fuel lvlPtr tmPtr rootIdx : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem memOut : WMem)
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages) (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms)
    (hOk : execModule verifiedXingWasmModule fuel expBytesXingCheckPropType [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] mem =
      .ok [.i64 2] memOut) :
    DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero) := by
  obtain ⟨_, _, hRef⟩ := verifiedXingWasm_refines_xingCheckPropType fuel lvlPtr tmPtr rootIdx lvls tms mem hLvlWf hTmWf hRoot hLvlEnd hTmEnd hPages hFuel hLvlDag hTmDag
  exact xingCheckPropSpecSound env sig w hLvlWf hTmWf hRoot (extractOkI64 (hRef.symm.trans hOk))

theorem verifiedXingWasm_refines_xingCheckSortEq (fuel lvlPtr tmPtr rootIdx expectedLvl : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length) (hExp : expectedLvl < lvls.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages) (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms) :
    ∃ memOut, memOut.pages = mem.pages ∧
      execModule verifiedXingWasmModule fuel expBytesXingCheckSortEq [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] mem =
        .ok [.i64 (xingCheckSortEqSpec lvls tms rootIdx expectedLvl)] memOut := by
  obtain ⟨_, memOut, hPg, hEx⟩ := execXingCheckSortEqBody verifiedXingWasmModule fuel lvlPtr tmPtr rootIdx expectedLvl lvls tms mem
    verifiedXingTypeReady hLvlWf hTmWf hRoot hExp hLvlEnd hTmEnd hPages hFuel hLvlDag hTmDag
  exact ⟨memOut, hPg, execModule_i32_6 rfl rfl rfl rfl rfl hEx⟩

theorem verifiedXingWasm_xingCheckSortEq_sound (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (fuel lvlPtr tmPtr rootIdx expectedLvl : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem memOut : WMem)
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length) (hExp : expectedLvl < lvls.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages) (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms)
    (hOk : execModule verifiedXingWasmModule fuel expBytesXingCheckSortEq [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] mem =
      .ok [.i64 2] memOut) :
    DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl)) := by
  obtain ⟨_, _, hRef⟩ := verifiedXingWasm_refines_xingCheckSortEq fuel lvlPtr tmPtr rootIdx expectedLvl lvls tms mem hLvlWf hTmWf hRoot hExp hLvlEnd hTmEnd hPages hFuel hLvlDag hTmDag
  exact xingCheckSortEqSpecSound env sig w hLvlWf hTmWf hRoot hExp (extractOkI64 (hRef.symm.trans hOk))

/-- End-to-End Bytecode → `DHasType` Soundness: decoding `verifiedXingWasmBytes` recovers a
    zero-import, zero-float WASM 1.0 module whose `xing_check_prop_type` and `xing_check_sort_eq`
    verdicts (`2`) are semantically sound in `XingDescTyping.DHasType`. -/
theorem verifiedXingWasm_bytecode_endToEnd_sound :
    ∃ mod,
      decodeModule verifiedXingWasmBytes = some mod ∧
      scanWasmZeroFloat verifiedXingWasmBytes = true ∧
      (∃ ids, decodeModuleSections verifiedXingWasmBytes = some ids ∧ ¬ (2 ∈ ids)) ∧
      (∀ (env : DescIndEnv) (sig : DSig) (w : WallMask)
         (fuel lvlPtr tmPtr rootIdx : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem memOut : WMem),
         levelDagWf lvls = true → tmDagWf lvls.length tms = true → rootIdx < tms.length →
         lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd →
         tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd →
         1 ≤ mem.pages → xingTypeFuelBound ≤ fuel →
         memHasLevelDag mem lvlPtr lvls → memHasTmDag mem tmPtr tms →
         execModule mod fuel expBytesXingCheckPropType [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] mem = .ok [.i64 2] memOut →
         DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero)) ∧
      (∀ (env : DescIndEnv) (sig : DSig) (w : WallMask)
         (fuel lvlPtr tmPtr rootIdx expectedLvl : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem memOut : WMem),
         levelDagWf lvls = true → tmDagWf lvls.length tms = true → rootIdx < tms.length → expectedLvl < lvls.length →
         lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd →
         tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd →
         1 ≤ mem.pages → xingTypeFuelBound ≤ fuel →
         memHasLevelDag mem lvlPtr lvls → memHasTmDag mem tmPtr tms →
         execModule mod fuel expBytesXingCheckSortEq [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] mem = .ok [.i64 2] memOut →
         DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl))) :=
  ⟨verifiedXingWasmModule, verifiedXingWasm_roundtrip, verifiedXingWasm_zero_floats, verifiedXingWasm_zero_imports,
   verifiedXingWasm_xingCheckPropType_sound, verifiedXingWasm_xingCheckSortEq_sound⟩

/-! ## 5. Fail-Closed Bounds & Malformed-Input Theorems -/

private theorem execI32AddMod (mod : WModule) (fuel a b : Nat) (rest locals : List WVal) (mem : WMem)
    (ha : a < u32Mod) (hb : b < u32Mod) :
    execInstrs mod fuel { stack := .i32 b :: .i32 a :: rest, locals := locals, mem := mem } [.i32Add] =
      .normal { stack := .i32 ((a + b) % u32Mod) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;>
    (change WStepResult.normal
      { stack := .i32 (i32Mask (i32Mask a + i32Mask b)) :: rest, locals := locals, mem := mem } = _
     rw [i32MaskId ha, i32MaskId hb]; rfl)

private theorem execValidateLevelDagBoundsFail (mod : WModule) (fuel lvlPtr numLvl : Nat) (mem : WMem)
    (hPtr32 : lvlPtr < u32Mod) (hNum32 : numLvl < u32Mod)
    (hFail : maxLevelNodes < numLvl ∨ xingCallerEnd < lvlPtr ∨
             xingCallerEnd < lvlPtr + numLvl * levelNodeSize) :
    ∃ lsR,
      execInstrs mod fuel
          { stack := [], locals := [.i32 lvlPtr, .i32 numLvl] ++ fnValidateLevelDag.locals.map wValDefault, mem := mem }
          wasmValidateLevelDagBody =
        .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
  let ls0 : List WVal := [.i32 lvlPtr, .i32 numLvl] ++ fnValidateLevelDag.locals.map wValDefault
  have h128_32 : 128 < u32Mod := ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)
  have h32768_32 : 32768 < u32Mod := ltU32OfLeCaller (Nat.le_refl 32768)
  have h24_32 : 24 < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  have hGuards : ∃ lsR,
      execInstrs mod fuel { stack := [], locals := ls0, mem := mem } wasmValidateLevelDagGuards =
        .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
    refine ⟨ls0, ?_⟩
    unfold wasmValidateLevelDagGuards
    cases hN : Nat.blt 128 numLvl with
    | true =>
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([ .localGet 1, .i32Const 128, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) = _
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 128] _ _ (execI32Const mod fuel 128 _ h128_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel numLvl 128 [] ls0 mem hNum32 h128_32)) ?_; dsimp only
      rw [hN]; exact execGuardRetZero mod fuel true [] ls0 mem
    | false =>
      have hNumLe : numLvl ≤ maxLevelNodes := by
        cases Nat.lt_or_ge maxLevelNodes numLvl with
        | inl hGt => have hT : Nat.blt 128 numLvl = true := natBltTrueOfLt hGt; rw [hT] at hN; exact Bool.noConfusion hN
        | inr hLe => exact hLe
      have hG1 : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          [ .localGet 1, .i32Const 128, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] =
          .normal { stack := [], locals := ls0, mem := mem } := by
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 128] _ _ (execI32Const mod fuel 128 _ h128_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel numLvl 128 [] ls0 mem hNum32 h128_32)) ?_; dsimp only
        rw [hN]; exact execGuardRetZero mod fuel false [] ls0 mem
      cases hP : Nat.blt 32768 lvlPtr with
      | true =>
        change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 1, .i32Const 128, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
           ([ .localGet 0, .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _)) = _
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1) ?_; dsimp only
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 32768] _ _ (execI32Const mod fuel 32768 _ h32768_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel lvlPtr 32768 [] ls0 mem hPtr32 h32768_32)) ?_; dsimp only
        rw [hP]; exact execGuardRetZero mod fuel true [] ls0 mem
      | false =>
        have hPtrLe : lvlPtr ≤ xingCallerEnd := by
          cases Nat.lt_or_ge xingCallerEnd lvlPtr with
          | inl hGt => have hT : Nat.blt 32768 lvlPtr = true := natBltTrueOfLt hGt; rw [hT] at hP; exact Bool.noConfusion hP
          | inr hLe => exact hLe
        have hEndGt : xingCallerEnd < lvlPtr + numLvl * levelNodeSize := by
          cases hFail with
          | inl h1 => exact absurd h1 (Nat.not_lt_of_ge hNumLe)
          | inr hRest =>
            cases hRest with
            | inl h2 => exact absurd h2 (Nat.not_lt_of_ge hPtrLe)
            | inr h3 => exact h3
        have hMulLe : numLvl * levelNodeSize ≤ 3072 :=
          Nat.le_trans (Nat.mul_le_mul_right levelNodeSize hNumLe) (natBleTrueIff 3072 3072 |>.mp rfl)
        have hMul32 : numLvl * levelNodeSize < u32Mod :=
          ltU32OfLePage (Nat.le_trans hMulLe (natBleTrueIff 3072 65536 |>.mp rfl))
        have hEnd32 : lvlPtr + numLvl * levelNodeSize < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add hPtrLe hMulLe) (natBleTrueIff 35840 65536 |>.mp rfl))
        change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 1, .i32Const 128, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
           ([ .localGet 0, .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++
            ([ .localGet 0, .localGet 1, .i32Const 24, .i32Mul, .i32Add,
               .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _))) = _
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1) ?_; dsimp only
        have hG2 : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
            [ .localGet 0, .i32Const 32768, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] =
            .normal { stack := [], locals := ls0, mem := mem } := by
          refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 32768] _ _ (execI32Const mod fuel 32768 _ h32768_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel lvlPtr 32768 [] ls0 mem hPtr32 h32768_32)) ?_; dsimp only
          rw [hP]; exact execGuardRetZero mod fuel false [] ls0 mem
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG2) ?_; dsimp only
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 24] _ _ (execI32Const mod fuel 24 _ h24_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel numLvl 24 _ ls0 mem hNum32 h24_32 hMul32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel lvlPtr (numLvl * 24) [] ls0 mem hPtr32 hMul32 hEnd32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32Const 32768] _ _ (execI32Const mod fuel 32768 _ h32768_32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (lvlPtr + numLvl * 24) 32768 [] ls0 mem hEnd32 h32768_32)) ?_; dsimp only
        rw [show Nat.blt 32768 (lvlPtr + numLvl * 24) = true from natBltTrueOfLt hEndGt]
        exact execGuardRetZero mod fuel true [] ls0 mem
  obtain ⟨lsR, hGR⟩ := hGuards
  refine ⟨lsR, ?_⟩
  unfold wasmValidateLevelDagBody
  rw [listAppendAssoc]
  exact execInstrsAppendRet mod fuel wasmValidateLevelDagGuards _ _ _ hGR

/-- Fail-closed bounds check for `validate_level_dag`: any out-of-range node count, base
    pointer, or slice end returns `0` immediately with zero memory reads or writes (for any fuel). -/
theorem verifiedXingWasm_validateLevelDag_bounds_fails_closed
    (fuel lvlPtr numLvl : Nat) (mem : WMem)
    (hPtr32 : lvlPtr < u32Mod) (hNum32 : numLvl < u32Mod)
    (hFail : maxLevelNodes < numLvl ∨ xingCallerEnd < lvlPtr ∨
             xingCallerEnd < lvlPtr + numLvl * levelNodeSize) :
    execModule verifiedXingWasmModule fuel expBytesValidateLevelDag
      [.i32 lvlPtr, .i32 numLvl] mem = .ok [.i64 0] mem := by
  obtain ⟨_, hR⟩ := execValidateLevelDagBoundsFail verifiedXingWasmModule fuel lvlPtr numLvl mem hPtr32 hNum32 hFail
  exact execModule_i32_2 rfl rfl rfl rfl rfl (Or.inr hR)

private theorem execValidateTmDagBoundsFail (mod : WModule) (fuel tmPtr numTm numLvl : Nat) (mem : WMem)
    (hPtr32 : tmPtr < u32Mod) (hTm32 : numTm < u32Mod) (hLvl32 : numLvl < u32Mod)
    (hFail : maxTmNodes < numTm ∨ maxLevelNodes < numLvl ∨ xingCallerEnd < tmPtr ∨
             xingCallerEnd < tmPtr + numTm * tmNodeSize) :
    ∃ lsR,
      execInstrs mod fuel
          { stack := [], locals := [.i32 tmPtr, .i32 numTm, .i32 numLvl] ++ fnValidateTmDag.locals.map wValDefault, mem := mem }
          wasmValidateTmBody =
        .ret { stack := [.i64 0], locals := lsR, mem := mem } := by
  let ls0 : List WVal := [.i32 tmPtr, .i32 numTm, .i32 numLvl] ++ fnValidateTmDag.locals.map wValDefault
  have h128_32 : 128 < u32Mod := ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)
  have h32_32 : 32 < u32Mod := ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)
  have h32768_32 : 32768 < u32Mod := ltU32OfLeCaller (Nat.le_refl 32768)
  have hG1Step : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .localGet 1, .i32Const maxTmNodes, .i32GtU,
        .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or ] =
      .normal { stack := [.i32 (cond (Nat.blt maxTmNodes numTm || Nat.blt maxLevelNodes numLvl) 1 0)],
                locals := ls0, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxTmNodes] _ _ (execI32Const mod fuel maxTmNodes _ h128_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel numTm maxTmNodes [] ls0 mem hTm32 h128_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxLevelNodes] _ _ (execI32Const mod fuel maxLevelNodes _ h128_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel numLvl maxLevelNodes _ ls0 mem hLvl32 h128_32)) ?_; dsimp only
    exact execI32OrBool mod fuel (Nat.blt maxTmNodes numTm) (Nat.blt maxLevelNodes numLvl) [] ls0 mem
  refine ⟨ls0, ?_⟩
  unfold wasmValidateTmBody
  cases hOr : (Nat.blt maxTmNodes numTm || Nat.blt maxLevelNodes numLvl) with
  | true =>
    change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      (([ .localGet 1, .i32Const maxTmNodes, .i32GtU,
          .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or ] ++
        [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1Step) ?_; dsimp only
    rw [hOr]; exact execGuardRetZero mod fuel true [] ls0 mem
  | false =>
    have hTmB : Nat.blt maxTmNodes numTm = false := by
      cases h1 : Nat.blt maxTmNodes numTm with | false => rfl | true => rw [h1] at hOr; cases hOr
    have hLvB : Nat.blt maxLevelNodes numLvl = false := by
      cases h2 : Nat.blt maxLevelNodes numLvl with | false => rfl | true => rw [h2, Bool.or_true] at hOr; cases hOr
    have hTmLe : numTm ≤ maxTmNodes := by
      cases Nat.lt_or_ge maxTmNodes numTm with
      | inl hGt => rw [natBltTrueOfLt hGt] at hTmB; exact Bool.noConfusion hTmB
      | inr hLe => exact hLe
    have hLvLe : numLvl ≤ maxLevelNodes := by
      cases Nat.lt_or_ge maxLevelNodes numLvl with
      | inl hGt => rw [natBltTrueOfLt hGt] at hLvB; exact Bool.noConfusion hLvB
      | inr hLe => exact hLe
    have hMulLe : numTm * tmNodeSize ≤ 4096 :=
      Nat.le_trans (Nat.mul_le_mul_right tmNodeSize hTmLe) (natBleTrueIff 4096 4096 |>.mp rfl)
    have hMul32 : numTm * tmNodeSize < u32Mod :=
      ltU32OfLePage (Nat.le_trans hMulLe (natBleTrueIff 4096 65536 |>.mp rfl))
    have hWrap32 : (tmPtr + numTm * tmNodeSize) % u32Mod < u32Mod := Nat.mod_lt _ u32ModPos
    have hG1Ok : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        [ .localGet 1, .i32Const maxTmNodes, .i32GtU,
          .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or,
          .ifElse .empty [.i64Const 0, .ret] [] ] =
        .normal { stack := [], locals := ls0, mem := mem } := by
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([ .localGet 1, .i32Const maxTmNodes, .i32GtU,
           .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or ] ++
         [.ifElse .empty [.i64Const 0, .ret] []]) = _
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1Step) ?_; dsimp only
      rw [hOr]; exact execGuardRetZero mod fuel false [] ls0 mem
    have hG2Step : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
          .i32Const xingCallerEnd, .i32GtU ] =
        .normal { stack := [.i32 (cond (Nat.blt xingCallerEnd ((tmPtr + numTm * tmNodeSize) % u32Mod)) 1 0)],
                  locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const tmNodeSize] _ _ (execI32Const mod fuel tmNodeSize _ h32_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel numTm tmNodeSize _ ls0 mem hTm32 h32_32 hMul32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32AddMod mod fuel tmPtr (numTm * tmNodeSize) [] ls0 mem hPtr32 hMul32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const xingCallerEnd] _ _ (execI32Const mod fuel xingCallerEnd _ h32768_32)) ?_; dsimp only
      exact execI32GtU mod fuel ((tmPtr + numTm * tmNodeSize) % u32Mod) xingCallerEnd [] ls0 mem hWrap32 h32768_32
    cases hW : Nat.blt xingCallerEnd ((tmPtr + numTm * tmNodeSize) % u32Mod) with
    | true =>
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([ .localGet 1, .i32Const maxTmNodes, .i32GtU,
           .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
         (([ .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
             .i32Const xingCallerEnd, .i32GtU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _)) = _
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1Ok) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG2Step) ?_; dsimp only
      rw [hW]; exact execGuardRetZero mod fuel true [] ls0 mem
    | false =>
      have hWrapLe : (tmPtr + numTm * tmNodeSize) % u32Mod ≤ xingCallerEnd := by
        cases Nat.lt_or_ge xingCallerEnd ((tmPtr + numTm * tmNodeSize) % u32Mod) with
        | inl hGt => rw [natBltTrueOfLt hGt] at hW; exact Bool.noConfusion hW
        | inr hLe => exact hLe
      have hPtrGt : xingCallerEnd < tmPtr := by
        cases Nat.lt_or_ge xingCallerEnd tmPtr with
        | inl hGt => exact hGt
        | inr hPtrLe =>
          have hSum32 : tmPtr + numTm * tmNodeSize < u32Mod :=
            ltU32OfLePage (Nat.le_trans (Nat.add_le_add hPtrLe hMulLe) (natBleTrueIff 36864 65536 |>.mp rfl))
          rw [natModEqOfLt hSum32] at hWrapLe
          cases hFail with
          | inl h1 => exact absurd h1 (Nat.not_lt_of_ge hTmLe)
          | inr hR1 =>
            cases hR1 with
            | inl h2 => exact absurd h2 (Nat.not_lt_of_ge hLvLe)
            | inr hR2 =>
              cases hR2 with
              | inl h3 => exact h3
              | inr h4 => exact absurd h4 (Nat.not_lt_of_ge hWrapLe)
      change execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
        ([ .localGet 1, .i32Const maxTmNodes, .i32GtU,
           .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or,
           .ifElse .empty [.i64Const 0, .ret] [] ] ++
         (([ .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
             .i32Const xingCallerEnd, .i32GtU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++
          ([ .localGet 0, .i32Const xingCallerEnd, .i32GtU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _))) = _
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG1Ok) ?_; dsimp only
      have hG2Ok : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
          ([ .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
             .i32Const xingCallerEnd, .i32GtU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) =
          .normal { stack := [], locals := ls0, mem := mem } := by
        refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG2Step) ?_; dsimp only
        rw [hW]; exact execGuardRetZero mod fuel false [] ls0 mem
      refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hG2Ok) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32Const xingCallerEnd] _ _ (execI32Const mod fuel xingCallerEnd _ h32768_32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel tmPtr xingCallerEnd [] ls0 mem hPtr32 h32768_32)) ?_; dsimp only
      rw [show Nat.blt xingCallerEnd tmPtr = true from natBltTrueOfLt hPtrGt]
      exact execGuardRetZero mod fuel true [] ls0 mem

/-- Fail-closed bounds check for `validate_tm_dag`: any out-of-range node/level count, base
    pointer, or slice end (including `u32` wraparound in `tmPtr + numTm * 32`) returns `0`
    immediately with zero memory reads or writes (for any fuel). -/
theorem verifiedXingWasm_validateTmDag_bounds_fails_closed
    (fuel tmPtr numTm numLvl : Nat) (mem : WMem)
    (hPtr32 : tmPtr < u32Mod) (hTm32 : numTm < u32Mod) (hLvl32 : numLvl < u32Mod)
    (hFail : maxTmNodes < numTm ∨ maxLevelNodes < numLvl ∨ xingCallerEnd < tmPtr ∨
             xingCallerEnd < tmPtr + numTm * tmNodeSize) :
    execModule verifiedXingWasmModule fuel expBytesValidateTmDag
      [.i32 tmPtr, .i32 numTm, .i32 numLvl] mem = .ok [.i64 0] mem := by
  obtain ⟨_, hR⟩ := execValidateTmDagBoundsFail verifiedXingWasmModule fuel tmPtr numTm numLvl mem hPtr32 hTm32 hLvl32 hFail
  exact execModule_i32_3 rfl rfl rfl rfl rfl (Or.inr hR)

/-- Fail-closed level-bounds check for `xing_check_prop_type`: any out-of-range level count,
    base pointer, or slice end returns `0` immediately with zero memory reads or writes. -/
theorem verifiedXingWasm_xingCheckPropType_bounds_fails_closed
    (fuel lvlPtr numLvl tmPtr numTm rootIdx : Nat) (mem : WMem)
    (hFuel : 1 ≤ fuel)
    (hLvlPtr32 : lvlPtr < u32Mod) (hNumLvl32 : numLvl < u32Mod)
    (hFail : maxLevelNodes < numLvl ∨ xingCallerEnd < lvlPtr ∨
             xingCallerEnd < lvlPtr + numLvl * levelNodeSize) :
    execModule verifiedXingWasmModule fuel expBytesXingCheckPropType
      [.i32 lvlPtr, .i32 numLvl, .i32 tmPtr, .i32 numTm, .i32 rootIdx] mem = .ok [.i64 0] mem := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel hFuel).symm⟩
  let ls0 : List WVal := [.i32 lvlPtr, .i32 numLvl, .i32 tmPtr, .i32 numTm, .i32 rootIdx] ++ fnXingCheckPropType.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBoundsFail verifiedXingWasmModule fuel1 lvlPtr numLvl mem hLvlPtr32 hNumLvl32 hFail
  apply execModule_i32_5 rfl rfl rfl rfl rfl
  refine Or.inr ?_
  change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
    ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) =
    .ret { stack := [.i64 0], locals := ls0, mem := mem }
  apply execInstrsAppendRet
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
    (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr numLvl [] ls0 mem mem 0 ⟨lsVL, Or.inr hVL⟩)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
  exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem

/-- Fail-closed malformed-DAG / OOB-root check for `xing_check_prop_type`: whenever the level DAG
    is malformed, the term DAG is malformed, or `tms.length ≤ rootIdx`, `xing_check_prop_type`
    returns `0` with zero memory writes. -/
theorem verifiedXingWasm_xingCheckPropType_malformed_fails_closed
    (fuel lvlPtr tmPtr rootIdx : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hLvlLen : lvls.length ≤ maxLevelNodes)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmLen : tms.length ≤ maxTmNodes)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hRoot32 : rootIdx < u32Mod)
    (hFuelLvl : lvls.length + 2 ≤ fuel) (hFuelTm : tms.length + 2 ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms)
    (hFail : levelDagWf lvls = false ∨ tmDagWf lvls.length tms = false ∨ tms.length ≤ rootIdx) :
    execModule verifiedXingWasmModule fuel expBytesXingCheckPropType
      [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] mem = .ok [.i64 0] mem := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 _) hFuelLvl))).symm⟩
  have hFL1 : lvls.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuelLvl
  have hFT1 : tms.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuelTm
  let ls0 : List WVal := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] ++ fnXingCheckPropType.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBodyOk verifiedXingWasmModule fuel1 lvlPtr lvls hLvlLen hLvlEnd hFL1 mem hLvlDag
  apply execModule_i32_5 rfl rfl rfl rfl rfl
  refine Or.inr ?_
  cases hLwf : levelDagWf lvls with
  | false =>
    obtain ⟨lsR, hVR⟩ := hVL.2 hLwf
    change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) =
      .ret { stack := [.i64 0], locals := ls0, mem := mem }
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 0 ⟨lsR, Or.inr hVR⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem
  | true =>
    have hStep1 : execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] =
        .normal { stack := [], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 1 ⟨lsVL, Or.inl (hVL.1 hLwf)⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      exact execGuardRetZero _ (fuel1 + 1) false [] ls0 mem
    obtain ⟨lsVT, hVT⟩ := execValidateTmDagBodyOk verifiedXingWasmModule fuel1 tmPtr lvls.length tms hTmLen hLvlLen hTmEnd hFT1 mem hTmDag
    cases hTwf : tmDagWf lvls.length tms with
    | false =>
      obtain ⟨lsR, hTR⟩ := hVT.2 hTwf
      change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
         ([ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _)) =
        .ret { stack := [.i64 0], locals := ls0, mem := mem }
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep1) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet _ (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
        (modOkCallI64_3i32 verifiedXingTypeReady.2.2.2.2.2.2.1 verifiedXingTypeReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 0 ⟨lsR, Or.inr hTR⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
      exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem
    | true =>
      have hRootGe : tms.length ≤ rootIdx := by
        cases hFail with
        | inl h1 => rw [hLwf] at h1; exact Bool.noConfusion h1
        | inr hR =>
          cases hR with
          | inl h2 => rw [hTwf] at h2; exact Bool.noConfusion h2
          | inr h3 => exact h3
      have hTmLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hTmLen (natBleTrueIff 128 65536 |>.mp rfl))
      have hStep2 : execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] =
          .normal { stack := [], locals := ls0, mem := mem } := by
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet _ (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
          (modOkCallI64_3i32 verifiedXingTypeReady.2.2.2.2.2.2.1 verifiedXingTypeReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 1 ⟨lsVT, Or.inl (hVT.1 hTwf)⟩)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
        exact execGuardRetZero _ (fuel1 + 1) false [] ls0 mem
      change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
         ([ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
          ([ .localGet 4, .localGet 3, .i32GeU, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _))) =
        .ret { stack := [.i64 0], locals := ls0, mem := mem }
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep1) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep2) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet _ (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU _ (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hTmLen32)) ?_; dsimp only
      rw [show Nat.ble tms.length rootIdx = true from natBleTrueOfLe hRootGe]
      exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem

/-- Fail-closed level-bounds check for `xing_check_sort_eq`: any out-of-range level count,
    base pointer, or slice end returns `0` immediately with zero memory reads or writes. -/
theorem verifiedXingWasm_xingCheckSortEq_bounds_fails_closed
    (fuel lvlPtr numLvl tmPtr numTm rootIdx expectedLvl : Nat) (mem : WMem)
    (hFuel : 1 ≤ fuel)
    (hLvlPtr32 : lvlPtr < u32Mod) (hNumLvl32 : numLvl < u32Mod)
    (hFail : maxLevelNodes < numLvl ∨ xingCallerEnd < lvlPtr ∨
             xingCallerEnd < lvlPtr + numLvl * levelNodeSize) :
    execModule verifiedXingWasmModule fuel expBytesXingCheckSortEq
      [.i32 lvlPtr, .i32 numLvl, .i32 tmPtr, .i32 numTm, .i32 rootIdx, .i32 expectedLvl] mem = .ok [.i64 0] mem := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel hFuel).symm⟩
  let ls0 : List WVal := [.i32 lvlPtr, .i32 numLvl, .i32 tmPtr, .i32 numTm, .i32 rootIdx, .i32 expectedLvl] ++ fnXingCheckSortEq.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBoundsFail verifiedXingWasmModule fuel1 lvlPtr numLvl mem hLvlPtr32 hNumLvl32 hFail
  apply execModule_i32_6 rfl rfl rfl rfl rfl
  refine Or.inr ?_
  change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
    ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) =
    .ret { stack := [.i64 0], locals := ls0, mem := mem }
  apply execInstrsAppendRet
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
    (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr numLvl [] ls0 mem mem 0 ⟨lsVL, Or.inr hVL⟩)) ?_; dsimp only
  refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
  exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem

/-- Fail-closed malformed-DAG / OOB-index check for `xing_check_sort_eq`: whenever the level DAG
    is malformed, the term DAG is malformed, `tms.length ≤ rootIdx`, or `lvls.length ≤ expectedLvl`,
    `xing_check_sort_eq` returns `0` with zero memory writes. -/
theorem verifiedXingWasm_xingCheckSortEq_malformed_fails_closed
    (fuel lvlPtr tmPtr rootIdx expectedLvl : Nat) (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hLvlLen : lvls.length ≤ maxLevelNodes)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmLen : tms.length ≤ maxTmNodes)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hRoot32 : rootIdx < u32Mod) (hExp32 : expectedLvl < u32Mod)
    (hFuelLvl : lvls.length + 2 ≤ fuel) (hFuelTm : tms.length + 2 ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls) (hTmDag : memHasTmDag mem tmPtr tms)
    (hFail : levelDagWf lvls = false ∨ tmDagWf lvls.length tms = false ∨
             tms.length ≤ rootIdx ∨ lvls.length ≤ expectedLvl) :
    execModule verifiedXingWasmModule fuel expBytesXingCheckSortEq
      [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] mem = .ok [.i64 0] mem := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 _) hFuelLvl))).symm⟩
  have hFL1 : lvls.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuelLvl
  have hFT1 : tms.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuelTm
  let ls0 : List WVal := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] ++ fnXingCheckSortEq.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBodyOk verifiedXingWasmModule fuel1 lvlPtr lvls hLvlLen hLvlEnd hFL1 mem hLvlDag
  apply execModule_i32_6 rfl rfl rfl rfl rfl
  refine Or.inr ?_
  cases hLwf : levelDagWf lvls with
  | false =>
    obtain ⟨lsR, hVR⟩ := hVL.2 hLwf
    change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _) =
      .ret { stack := [.i64 0], locals := ls0, mem := mem }
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 0 ⟨lsR, Or.inr hVR⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
    exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem
  | true =>
    have hStep1 : execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] =
        .normal { stack := [], locals := ls0, mem := mem } := by
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet _ (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
        (modOkCallI64_2i32 verifiedXingTypeReady.2.2.2.2.2.1 verifiedXingTypeReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 1 ⟨lsVL, Or.inl (hVL.1 hLwf)⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
      exact execGuardRetZero _ (fuel1 + 1) false [] ls0 mem
    obtain ⟨lsVT, hVT⟩ := execValidateTmDagBodyOk verifiedXingWasmModule fuel1 tmPtr lvls.length tms hTmLen hLvlLen hTmEnd hFT1 mem hTmDag
    cases hTwf : tmDagWf lvls.length tms with
    | false =>
      obtain ⟨lsR, hTR⟩ := hVT.2 hTwf
      change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
         ([ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++ _)) =
        .ret { stack := [.i64 0], locals := ls0, mem := mem }
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep1) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet _ (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
        (modOkCallI64_3i32 verifiedXingTypeReady.2.2.2.2.2.2.1 verifiedXingTypeReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 0 ⟨lsR, Or.inr hTR⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 0 [] ls0 mem u64ModPos)) ?_; dsimp only
      exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem
    | true =>
      have hOrTrue : (Nat.ble tms.length rootIdx || Nat.ble lvls.length expectedLvl) = true := by
        cases hFail with
        | inl h1 => rw [hLwf] at h1; exact Bool.noConfusion h1
        | inr hR1 =>
          cases hR1 with
          | inl h2 => rw [hTwf] at h2; exact Bool.noConfusion h2
          | inr hR2 =>
            cases hR2 with
            | inl h3 => rw [natBleTrueOfLe h3]; rfl
            | inr h4 => rw [natBleTrueOfLe h4, Bool.or_true]
      have hTmLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hTmLen (natBleTrueIff 128 65536 |>.mp rfl))
      have hLvlLen32 : lvls.length < u32Mod := ltU32OfLePage (Nat.le_trans hLvlLen (natBleTrueIff 128 65536 |>.mp rfl))
      have hStep2 : execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] =
          .normal { stack := [], locals := ls0, mem := mem } := by
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet _ (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
          (modOkCallI64_3i32 verifiedXingTypeReady.2.2.2.2.2.2.1 verifiedXingTypeReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 1 ⟨lsVT, Or.inl (hVT.1 hTwf)⟩)) ?_; dsimp only
        refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz _ (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
        exact execGuardRetZero _ (fuel1 + 1) false [] ls0 mem
      change execInstrs verifiedXingWasmModule (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
         ([ .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] [] ] ++
          ([ .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
             .ifElse .empty [.i64Const 0, .ret] [] ] ++ _))) =
        .ret { stack := [.i64 0], locals := ls0, mem := mem }
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep1) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ _ _ _ hStep2) ?_; dsimp only
      apply execInstrsAppendRet
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet _ (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet _ (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU _ (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hTmLen32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet _ (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet _ (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU _ (fuel1 + 1) expectedLvl lvls.length _ ls0 mem hExp32 hLvlLen32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq _ (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool _ (fuel1 + 1) (Nat.ble tms.length rootIdx) (Nat.ble lvls.length expectedLvl) [] ls0 mem)) ?_; dsimp only
      rw [hOrTrue]
      exact execGuardRetZero _ (fuel1 + 1) true [] ls0 mem

end Dao.Alignment.Runtime.XingWasmModule
