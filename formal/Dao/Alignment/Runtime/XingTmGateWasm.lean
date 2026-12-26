import Dao.Alignment.Runtime.XingTmWasm

/-!
# Verified `Xing` Term Epistemic Wall, Closedness & Admission Prescan Gates in WASM

**Main theorem.** `execTmPrescanItemBody`: Running `fnTmPrescanItem` on any valid encoded
`TmNode` DAG and signature wall table refines the combined `wall_le ∧ isClosedAt 0 ∧ wallItemAdmitSpec`
admission gate bit-for-bit and certifies `tmConstsLt`.

Compiles and proves universal refinement + semantic soundness for `fnIdx 25..28`:
- `tm_wall_of` (`fnIdx 25`): exact 4-bit `XingDesc.wallOfTm` over DAG + signature wall table
- `tm_wall_ok` (`fnIdx 26`): `wallLe (wallOfTm sig t) itemWall` with forward-ref fail-closed check
- `tm_is_closed` (`fnIdx 27`): exact O(N) `tmMinBound` decider proved iff `XingDesc.isClosedAt`
- `tm_prescan_item` (`fnIdx 28`): combined `law.rs` admission gate (`wall_le`, `fix` in `yun`,
  no `fix` in hidden `Lv`, no posited under pure `li`, no forward refs, top-level closedness)
-/

namespace Dao.Alignment.Runtime.XingTmGateWasm

set_option autoImplicit false
set_option genInjectivity false

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (XingLevel WallMask wallMaskToBits wallJoin wallLe)
open Dao.Core.WenSemantics.XingDesc (DTm DSig isClosedAt wallOfTm)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingLevelWasm
open Dao.Alignment.Runtime.XingLevelDecWasm
open Dao.Alignment.Runtime.XingLevelApiWasm
open Dao.Alignment.Runtime.XingTmWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

/-! ## 1. `tm_wall_of` (`fnIdx 25`) and `tm_wall_ok` (`fnIdx 26`) -/

/-- Pure bottom-up wall-mask computation matching `wasmTmWallOfBody`. -/
def tmWallOfStep (sig : DSig) (numSig : Nat) (n : TmNode) (acc : List Nat) : Option Nat :=
  cond (natEq n.tag 0 || natEq n.tag 1 || natEq n.tag 3 || natEq n.tag 9 || natEq n.tag 10) (some 0)
  (cond (natEq n.tag 2)
    (if Nat.blt n.a numSig then some (wallMaskToBits (sig.wallOf n.a)) else none)
  (cond (natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 6)
    (match listGetOpt acc n.a with
     | none => none
     | some wa =>
       match listGetOpt acc n.b with
       | none => none
       | some wb => some (bitOr64 wa wb))
  (cond (natEq n.tag 7)
    (match listGetOpt acc n.a with
     | none => none
     | some wa =>
       match listGetOpt acc n.b with
       | none => none
       | some wb =>
         match listGetOpt acc n.c with
         | none => none
         | some wc => some (bitOr64 (bitOr64 wa wb) wc))
  (cond (natEq n.tag 8)
    (match listGetOpt acc n.a with
     | none => none
     | some wa =>
       match listGetOpt acc n.b with
       | none => none
       | some wb => some (bitOr64 8 (bitOr64 wa wb)))
    none))))

def tmWallOfPrefix (sig : DSig) (numSig : Nat) (tms : List TmNode) : Nat → Option (List Nat)
  | 0 => some []
  | i + 1 =>
    match tmWallOfPrefix sig numSig tms i with
    | none => none
    | some acc =>
      match listGetOpt tms i with
      | none => some acc
      | some n =>
        match tmWallOfStep sig numSig n acc with
        | none => none
        | some w => some (acc ++ [w])

theorem tmWallOfPrefixLen (sig : DSig) (numSig : Nat) (tms : List TmNode) :
    ∀ i acc, i ≤ tms.length → tmWallOfPrefix sig numSig tms i = some acc → acc.length = i
  | 0, acc, _, h => by injection h with hA; rw [← hA]; rfl
  | i + 1, acc, hi, h => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
    unfold tmWallOfPrefix at h
    cases hP : tmWallOfPrefix sig numSig tms i with
    | none => rw [hP] at h; cases h
    | some prev =>
      rw [hP, hGn] at h; dsimp only at h
      cases hS : tmWallOfStep sig numSig n prev with
      | none => rw [hS] at h; cases h
      | some w =>
        rw [hS] at h; injection h with hA; rw [← hA, listLengthAppend]
        exact congrArg (· + 1) (tmWallOfPrefixLen sig numSig tms i prev (Nat.le_of_lt hi) hP)

theorem tmWallOfPrefixNoneMono (sig : DSig) (numSig : Nat) (tms : List TmNode) :
    ∀ i j, i ≤ j → tmWallOfPrefix sig numSig tms i = none → tmWallOfPrefix sig numSig tms j = none
  | i, 0, hij, hN => by have h0 := Nat.le_antisymm hij (Nat.zero_le i); subst h0; exact hN
  | i, j + 1, hij, hN => by
    cases Nat.eq_or_lt_of_le hij with
    | inl hEq => subst hEq; exact hN
    | inr hLt =>
      have hP := tmWallOfPrefixNoneMono sig numSig tms i j (Nat.le_of_lt_succ hLt) hN
      unfold tmWallOfPrefix; rw [hP]

theorem tmWallOfPrefixSound (lvls : List LevelNode) (sig : DSig) (numSig numLvl : Nat)
    (tms : List TmNode) (hWf : tmDagWf numLvl tms = true) :
    ∀ i acc, i ≤ tms.length → tmWallOfPrefix sig numSig tms i = some acc →
      ∀ j w, j < i → listGetOpt acc j = some w →
        w = wallMaskToBits (wallOfTm sig (decodeTm lvls tms j)) ∧
        tmConstsLt numSig (decodeTm lvls tms j) = true
  | 0, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | i + 1, acc, hi, hPfx, j, w, hj, hGj => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
    unfold tmWallOfPrefix at hPfx
    cases hP : tmWallOfPrefix sig numSig tms i with
    | none => rw [hP] at hPfx; cases hPfx
    | some prev =>
      rw [hP, hGn] at hPfx; dsimp only at hPfx
      cases hS : tmWallOfStep sig numSig n prev with
      | none => rw [hS] at hPfx; cases hPfx
      | some wi =>
        rw [hS] at hPfx; injection hPfx with hAcc; rw [← hAcc] at hGj
        have hPrevLen := tmWallOfPrefixLen sig numSig tms i prev (Nat.le_of_lt hi) hP
        have ih := tmWallOfPrefixSound lvls sig numSig numLvl tms hWf i prev (Nat.le_of_lt hi) hP
        cases Nat.lt_or_ge j i with
        | inl hLt =>
          rw [listGetOptAppendLeft prev [wi] j (hPrevLen.symm ▸ hLt)] at hGj
          exact ih j w hLt hGj
        | inr hGe =>
          have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEq; rw [← hPrevLen, listGetOptAppendSelf] at hGj
          have hW : wi = w := Option.some.inj hGj; rw [← hW]
          rw [decodeTmUnfold hWf hGn]
          have hNWf := tmDagWfNode hWf hGn
          unfold tmWallOfStep at hS
          match hT : n.tag with
          | 0 | 1 | 3 | 9 | 10 =>
            rw [hT] at hS; injection hS with hW0; rw [← hW0]; exact ⟨rfl, rfl⟩
          | 2 =>
            rw [hT] at hS
            cases hLt : Nat.blt n.a numSig with
            | false => rw [hLt, if_neg Bool.noConfusion] at hS; cases hS
            | true =>
              rw [hLt, if_pos rfl] at hS; injection hS with hW2; rw [← hW2]
              exact ⟨rfl, hLt⟩
          | 4 | 5 | 6 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hNWf
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some wa =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some wb =>
                rw [hGb] at hS; injection hS with hW4; rw [← hW4]
                have ⟨hEa, hCa⟩ := ih n.a wa (natBltTrueIff.mp ha) hGa
                have ⟨hEb, hCb⟩ := ih n.b wb (natBltTrueIff.mp hb) hGb
                rw [hEa, hEb, wallJoinBitsEq]
                exact ⟨rfl, andTrueIff.mpr ⟨hCa, hCb⟩⟩
          | 7 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨hab, hc⟩ := andTrueIff.mp hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hab
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some wa =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some wb =>
                rw [hGb] at hS
                cases hGc : listGetOpt prev n.c with
                | none => rw [hGc] at hS; cases hS
                | some wc =>
                  rw [hGc] at hS; injection hS with hW7; rw [← hW7]
                  have ⟨hEa, hCa⟩ := ih n.a wa (natBltTrueIff.mp ha) hGa
                  have ⟨hEb, hCb⟩ := ih n.b wb (natBltTrueIff.mp hb) hGb
                  have ⟨hEc, hCc⟩ := ih n.c wc (natBltTrueIff.mp hc) hGc
                  rw [hEa, hEb, hEc, wallJoinBitsEq, wallJoinBitsEq]
                  have hAssoc := Dao.Core.WenSemantics.XingUnifiedMeta.wallJoinAssoc
                    (wallOfTm sig (decodeTm lvls tms n.a))
                    (wallOfTm sig (decodeTm lvls tms n.b))
                    (wallOfTm sig (decodeTm lvls tms n.c))
                  exact ⟨congrArg wallMaskToBits hAssoc, andTrueIff.mpr ⟨andTrueIff.mpr ⟨hCa, hCb⟩, hCc⟩⟩
          | 8 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hNWf
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some wa =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some wb =>
                rw [hGb] at hS; injection hS with hW8; rw [← hW8]
                have ⟨hEa, hCa⟩ := ih n.a wa (natBltTrueIff.mp ha) hGa
                have ⟨hEb, hCb⟩ := ih n.b wb (natBltTrueIff.mp hb) hGb
                have hYun : (8 : Nat) = wallMaskToBits WallMask.yunBit := rfl
                rw [hEa, hEb, wallJoinBitsEq, hYun, wallJoinBitsEq]
                exact ⟨rfl, andTrueIff.mpr ⟨hCa, hCb⟩⟩
          | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf

-- `tm_wall_of(tmPtr, numTm, rootIdx, sigWallPtr, numSig, outPtr) -> i64`
-- Params: 0=tmPtr, 1=numTm, 2=rootIdx, 3=sigWallPtr, 4=numSig, 5=outPtr (all i32).
-- Locals: 6=i(i32), 7=addr(i32), 8=tag(i64), 9=a64(i64), 10=a(i32), 11=b(i32), 12=c(i32), 13=w(i64)
def wasmTmWallOfStep : List WInstr :=
  wasmIdxAddr 0 6 tmNodeSize ++
  [ .localTee 7, .i64Load 0, .localSet 8,
    .localGet 7, .i64Load 8, .localTee 9, .i32WrapI64, .localSet 10,
    .localGet 7, .i64Load 16, .i32WrapI64, .localSet 11,
    .localGet 7, .i64Load 24, .i32WrapI64, .localSet 12,
    .i64Const 0, .localSet 13,
    .localGet 8, .i64Const 2, .i64Eq,
    .ifElse .empty
      ([ .localGet 9, .i64Const maxSigItems, .i64GeU,
         .localGet 10, .localGet 4, .i32GeU, .i32Or,
         .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
       wasmIdxAddr 3 10 8 ++
       [ .i64Load 0, .localTee 13, .i64Const 15, .i64GtU,
         .ifElse .empty [ .i64Const 0, .ret ] [] ])
      [],
    .localGet 8, .i64Const 4, .i64Eq,
    .localGet 8, .i64Const 5, .i64Eq, .i32Or,
    .localGet 8, .i64Const 6, .i64Eq, .i32Or,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ])
      [],
    .localGet 8, .i64Const 7, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or ] ++
       wasmConstIdxAddr scratchTmAux 12 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ])
      [],
    .localGet 8, .i64Const 8, .i64Eq,
    .ifElse .empty
      ([ .i64Const 8 ] ++
       wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .i64Or, .localSet 13 ])
      [] ] ++
  wasmConstIdxAddr scratchTmAux 6 8 ++ [ .localGet 13, .i64Store 0 ]

def wasmTmWallOfBody : List WInstr :=
  [ .localGet 0, .localGet 1, .i32Const maxLevelNodes, .call fnIdxValidateTmDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .localGet 4, .i32Const maxSigItems, .i32GtU, .i32Or,
    .localGet 3, .i32Const xingCallerEnd, .i32GtU, .i32Or,
    .localGet 3, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i32Const xingCallerEnd, .i32GtU, .i32Or,
    .localGet 5, .i32Const 65528, .i32GtU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmForLoop 6 1 wasmTmWallOfStep ++
  [ .localGet 5 ] ++ wasmConstIdxAddr scratchTmAux 2 8 ++
  [ .i64Load 0, .i64Store 0, .i64Const 1 ]

def fnTmWallOf : WFunc :=
  { typeIdx := 12, locals := [.i32, .i32, .i64, .i64, .i32, .i32, .i32, .i64], body := wasmTmWallOfBody }

-- `tm_wall_ok(tmPtr, numTm, rootIdx, sigWallPtr, numSig, itemWall) -> i64`
-- Calls `tm_wall_of(..., scratchNextLvl)` and compares `wall_le(w, itemWall)`.
-- Returns `0` (invalid DAG / OOB / forward ref / invalid wall > 15), `1` (wall leak), `2` (ok: `wallLe`).
def wasmTmWallOkBodyClean : List WInstr :=
  [ .localGet 5, .i64Const 15, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
    .i32Const scratchNextLvl, .call fnIdxTmWallOf, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i32Const scratchNextLvl, .i64Load 0, .localGet 5, .call 2, .i64Const 0, .i64Ne,
    .ifElse (.val .i64) [ .i64Const 2 ] [ .i64Const 1 ] ]

def fnTmWallOk : WFunc :=
  { typeIdx := 13, locals := [], body := wasmTmWallOkBodyClean }

/-! ## 2. `tm_is_closed` (`fnIdx 27`) -/

def tmMinBoundStep (n : TmNode) (acc : List Nat) : Option Nat :=
  cond (natEq n.tag 0)
    (if Nat.blt n.a u64MaxVal then some (n.a + 1) else none)
  (cond (natEq n.tag 1 || natEq n.tag 2 || natEq n.tag 3 || natEq n.tag 9 || natEq n.tag 10) (some 0)
  (cond (natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 8)
    (match listGetOpt acc n.a with
     | none => none
     | some da =>
       match listGetOpt acc n.b with
       | none => none
       | some db => some (xMax da (natPred db)))
  (cond (natEq n.tag 6)
    (match listGetOpt acc n.a with
     | none => none
     | some da =>
       match listGetOpt acc n.b with
       | none => none
       | some db => some (xMax da db))
  (cond (natEq n.tag 7)
    (match listGetOpt acc n.a with
     | none => none
     | some da =>
       match listGetOpt acc n.b with
       | none => none
       | some db =>
         match listGetOpt acc n.c with
         | none => none
         | some dc => some (xMax (xMax da db) (natPred dc)))
    none))))

def tmMinBoundPrefix (tms : List TmNode) : Nat → Option (List Nat)
  | 0 => some []
  | i + 1 =>
    match tmMinBoundPrefix tms i with
    | none => none
    | some acc =>
      match listGetOpt tms i with
      | none => some acc
      | some n =>
        match tmMinBoundStep n acc with
        | none => none
        | some d => some (acc ++ [d])

theorem tmMinBoundPrefixLen (tms : List TmNode) :
    ∀ i acc, i ≤ tms.length → tmMinBoundPrefix tms i = some acc → acc.length = i
  | 0, acc, _, h => by injection h with hA; rw [← hA]; rfl
  | i + 1, acc, hi, h => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
    unfold tmMinBoundPrefix at h
    cases hP : tmMinBoundPrefix tms i with
    | none => rw [hP] at h; cases h
    | some prev =>
      rw [hP, hGn] at h; dsimp only at h
      cases hS : tmMinBoundStep n prev with
      | none => rw [hS] at h; cases h
      | some d =>
        rw [hS] at h; injection h with hA; rw [← hA, listLengthAppend]
        exact congrArg (· + 1) (tmMinBoundPrefixLen tms i prev (Nat.le_of_lt hi) hP)

theorem tmMinBoundPrefixNoneMono (tms : List TmNode) :
    ∀ i j, i ≤ j → tmMinBoundPrefix tms i = none → tmMinBoundPrefix tms j = none
  | i, 0, hij, hN => by have h0 := Nat.le_antisymm hij (Nat.zero_le i); subst h0; exact hN
  | i, j + 1, hij, hN => by
    cases Nat.eq_or_lt_of_le hij with
    | inl hEq => subst hEq; exact hN
    | inr hLt =>
      have hP := tmMinBoundPrefixNoneMono tms i j (Nat.le_of_lt_succ hLt) hN
      unfold tmMinBoundPrefix; rw [hP]

theorem tmMinBoundPrefixSound (lvls : List LevelNode) (numLvl : Nat)
    (tms : List TmNode) (hWf : tmDagWf numLvl tms = true) :
    ∀ i acc, i ≤ tms.length → tmMinBoundPrefix tms i = some acc →
      ∀ j d, j < i → listGetOpt acc j = some d →
        d < u64Mod ∧ d = tmMinBound (decodeTm lvls tms j)
  | 0, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | i + 1, acc, hi, hPfx, j, d, hj, hGj => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
    unfold tmMinBoundPrefix at hPfx
    cases hP : tmMinBoundPrefix tms i with
    | none => rw [hP] at hPfx; cases hPfx
    | some prev =>
      rw [hP, hGn] at hPfx; dsimp only at hPfx
      cases hS : tmMinBoundStep n prev with
      | none => rw [hS] at hPfx; cases hPfx
      | some di =>
        rw [hS] at hPfx; injection hPfx with hAcc; rw [← hAcc] at hGj
        have hPrevLen := tmMinBoundPrefixLen tms i prev (Nat.le_of_lt hi) hP
        have ih := tmMinBoundPrefixSound lvls numLvl tms hWf i prev (Nat.le_of_lt hi) hP
        cases Nat.lt_or_ge j i with
        | inl hLt =>
          rw [listGetOptAppendLeft prev [di] j (hPrevLen.symm ▸ hLt)] at hGj
          exact ih j d hLt hGj
        | inr hGe =>
          have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEq; rw [← hPrevLen, listGetOptAppendSelf] at hGj
          have hD : di = d := Option.some.inj hGj; rw [← hD]
          rw [decodeTmUnfold hWf hGn]
          have hNWf := tmDagWfNode hWf hGn
          unfold tmMinBoundStep at hS
          have hPredLt : ∀ x, x < u64Mod → natPred x < u64Mod := fun x hx => by
            cases x with
            | zero => exact u64ModPos
            | succ k => exact Nat.lt_trans (Nat.lt_succ_self k) hx
          match hT : n.tag with
          | 0 =>
            rw [hT] at hS
            cases hOv : Nat.blt n.a u64MaxVal with
            | false => rw [hOv, if_neg Bool.noConfusion] at hS; cases hS
            | true =>
              rw [hOv, if_pos rfl] at hS; injection hS with hD0; rw [← hD0]
              exact ⟨Nat.succ_lt_succ (natBltTrueIff.mp hOv), rfl⟩
          | 1 | 2 | 3 | 9 | 10 =>
            rw [hT] at hS; injection hS with hD0; rw [← hD0]; exact ⟨u64ModPos, rfl⟩
          | 4 | 5 | 8 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hNWf
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some da =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some db =>
                rw [hGb] at hS; injection hS with hD4; rw [← hD4]
                have ⟨hLa, hEa⟩ := ih n.a da (natBltTrueIff.mp ha) hGa
                have ⟨hLb, hEb⟩ := ih n.b db (natBltTrueIff.mp hb) hGb
                rw [hEa, hEb]; exact ⟨xMaxLt (hEa ▸ hLa) (hPredLt _ (hEb ▸ hLb)), rfl⟩
          | 6 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hNWf
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some da =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some db =>
                rw [hGb] at hS; injection hS with hD6; rw [← hD6]
                have ⟨hLa, hEa⟩ := ih n.a da (natBltTrueIff.mp ha) hGa
                have ⟨hLb, hEb⟩ := ih n.b db (natBltTrueIff.mp hb) hGb
                rw [hEa, hEb]; exact ⟨xMaxLt (hEa ▸ hLa) (hEb ▸ hLb), rfl⟩
          | 7 =>
            rw [hT] at hS; unfold tmNodeWf at hNWf; rw [hT] at hNWf
            have ⟨hab, hc⟩ := andTrueIff.mp hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hab
            cases hGa : listGetOpt prev n.a with
            | none => rw [hGa] at hS; cases hS
            | some da =>
              rw [hGa] at hS
              cases hGb : listGetOpt prev n.b with
              | none => rw [hGb] at hS; cases hS
              | some db =>
                rw [hGb] at hS
                cases hGc : listGetOpt prev n.c with
                | none => rw [hGc] at hS; cases hS
                | some dc =>
                  rw [hGc] at hS; injection hS with hD7; rw [← hD7]
                  have ⟨hLa, hEa⟩ := ih n.a da (natBltTrueIff.mp ha) hGa
                  have ⟨hLb, hEb⟩ := ih n.b db (natBltTrueIff.mp hb) hGb
                  have ⟨hLc, hEc⟩ := ih n.c dc (natBltTrueIff.mp hc) hGc
                  rw [hEa, hEb, hEc]
                  exact ⟨xMaxLt (xMaxLt (hEa ▸ hLa) (hEb ▸ hLb)) (hPredLt _ (hEc ▸ hLc)), rfl⟩
          | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf

/-- Helper WASM snippet: `natPred` on `i64` local `l`: if `l == 0` push `0` else push `l - 1`. -/
def wasmPredU64 (l : Nat) : List WInstr :=
  [ .localGet l, .i64Eqz, .ifElse (.val .i64) [ .i64Const 0 ] [ .localGet l, .i64Const 1, .i64Sub ] ]

theorem execPredU64 (mod : WModule) (fuel l v : Nat) (rest locals : List WVal) (mem : WMem)
    (hGet : listGetOpt locals l = some (.i64 v)) (hv : v < u64Mod) :
    execInstrs mod fuel { stack := rest, locals := locals, mem := mem } (wasmPredU64 l) =
      .normal { stack := .i64 (natPred v) :: rest, locals := locals, mem := mem } := by
  unfold wasmPredU64
  refine Eq.trans (execInstrSeq mod fuel _ [.localGet l] _ _ (execLocalGet mod fuel l _ hGet)) ?_; dsimp only
  refine Eq.trans (execInstrSeq mod fuel _ [.i64Eqz] _ _ (execI64Eqz mod fuel v rest locals mem hv)) ?_; dsimp only
  cases v with
  | zero =>
    change execInstrs mod fuel { stack := .i32 1 :: rest, locals := locals, mem := mem } _ = _
    rw [execIfElseTrue mod fuel 1 rest locals mem (.val .i64) _ _ (by decide), execI64Const mod fuel 0 _ u64ModPos]; rfl
  | succ k =>
    rw [natEqFalseIff.mpr (natSuccNeZero k)]; dsimp only [cond]
    rw [execIfElseFalse mod fuel 0 rest locals mem (.val .i64) _ _ rfl]
    have hSub : execInstrs mod fuel { stack := rest, locals := locals, mem := mem } [.localGet l, .i64Const 1, .i64Sub] =
        .normal { stack := .i64 k :: rest, locals := locals, mem := mem } := by
      refine Eq.trans (execInstrSeq mod fuel _ [.localGet l] _ _ (execLocalGet mod fuel l _ hGet)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 1] _ _ (execI64Const mod fuel 1 _ (ltU64 1 rfl))) ?_; dsimp only
      exact execI64Sub mod fuel (k + 1) 1 rest locals mem hv (ltU64 1 rfl) (Nat.succ_le_succ (Nat.zero_le k))
    rw [hSub]; rfl

-- `tm_is_closed(tmPtr : i32, numTm : i32, rootIdx : i32, bound : i64) -> i64`
-- Params: 0=tmPtr, 1=numTm, 2=rootIdx (i32), 3=bound (i64).
-- Locals: 4=i(i32), 5=addr(i32), 6=tag(i64), 7=a64(i64), 8=a(i32), 9=b(i32), 10=c(i32), 11=da(i64), 12=db(i64), 13=res(i64)
def wasmTmIsClosedStep : List WInstr :=
  wasmIdxAddr 0 4 tmNodeSize ++
  [ .localTee 5, .i64Load 0, .localSet 6,
    .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
    .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9,
    .localGet 5, .i64Load 24, .i32WrapI64, .localSet 10,
    .i64Const 0, .localSet 13,
    .localGet 6, .i64Eqz,
    .ifElse .empty
      [ .localGet 7, .i64Const u64MaxVal, .i64Eq,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 7, .i64Const 1, .i64Add, .localSet 13 ]
      [],
    .localGet 6, .i64Const 4, .i64Eq,
    .localGet 6, .i64Const 5, .i64Eq, .i32Or,
    .localGet 6, .i64Const 8, .i64Eq, .i32Or,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
       wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
       wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ])
      [],
    .localGet 6, .i64Const 6, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
       wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
       wasmMaxU64 11 12 ++ [ .localSet 13 ])
      [],
    .localGet 6, .i64Const 7, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
       wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
       wasmMaxU64 11 12 ++ [ .localSet 11 ] ++
       wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0, .localSet 12 ] ++
       wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ])
      [] ] ++
  wasmConstIdxAddr scratchTmAux 4 8 ++ [ .localGet 13, .i64Store 0 ]

def wasmTmIsClosedBody : List WInstr :=
  [ .localGet 0, .localGet 1, .i32Const maxLevelNodes, .call fnIdxValidateTmDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 1, .i32GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmForLoop 4 1 wasmTmIsClosedStep ++
  wasmConstIdxAddr scratchTmAux 2 8 ++
  [ .i64Load 0, .localGet 3, .i64LeU,
    .ifElse (.val .i64) [ .i64Const 2 ] [ .i64Const 1 ] ]

def fnTmIsClosed : WFunc :=
  { typeIdx := 14, locals := [.i32, .i32, .i64, .i64, .i32, .i32, .i32, .i64, .i64, .i64], body := wasmTmIsClosedBody }

/-! ## 3. `tm_prescan_item` (`fnIdx 28`) -/

-- `tm_prescan_item(tmPtr, numTm, rootIdx, sigWallPtr, numSig, flags) -> i64`
-- `flags`: bits 0..3 = itemWall (0..15), bit 4 = role (0=Wen, 1=Lv), bits 5..6 = bodyKind (0=Trans, 1=Hidden, 2=Posited).
-- Returns `0` (malformed DAG/OOB/forward ref/invalid flags), `1` (rejected by wall/fix/posited/closed gate), `2` (admitted).
-- Params: 0=tmPtr, 1=numTm, 2=rootIdx, 3=sigWallPtr, 4=numSig (i32), 5=flags (i64).
-- Locals: 6=itemWall(i64), 7=role(i64), 8=bk(i64), 9=r(i64), 10=i(i32), 11=addr(i32), 12=tag(i64), 13=a(i32), 14=b(i32), 15=c(i32), 16=hf(i64)
def wasmTmHasFixStep : List WInstr :=
  wasmIdxAddr 0 10 tmNodeSize ++
  [ .localTee 11, .i64Load 0, .localSet 12,
    .localGet 11, .i64Load 8, .i32WrapI64, .localSet 13,
    .localGet 11, .i64Load 16, .i32WrapI64, .localSet 14,
    .localGet 11, .i64Load 24, .i32WrapI64, .localSet 15,
    .i64Const 0, .localSet 16,
    .localGet 12, .i64Const 4, .i64Eq,
    .localGet 12, .i64Const 5, .i64Eq, .i32Or,
    .localGet 12, .i64Const 6, .i64Eq, .i32Or,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ])
      [],
    .localGet 12, .i64Const 7, .i64Eq,
    .ifElse .empty
      (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++
       wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or ] ++
       wasmConstIdxAddr scratchTmAux2 15 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ])
      [],
    .localGet 12, .i64Const 8, .i64Eq,
    .ifElse .empty [ .i64Const 1, .localSet 16 ] [] ] ++
  wasmConstIdxAddr scratchTmAux2 10 8 ++ [ .localGet 16, .i64Store 0 ]

def wasmTmPrescanBody : List WInstr :=
  [ .localGet 5, .i64Const 127, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 5, .i64Const 15, .i64And, .localSet 6,
    .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
    .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
    .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne,
    .ifElse .empty [ .localGet 9, .ret ] [],
    .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
    .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne,
    .ifElse .empty [ .localGet 9, .ret ] [] ] ++
  wasmForLoop 10 1 wasmTmHasFixStep ++
  [ .localGet 6, .localGet 7, .localGet 8 ] ++
  wasmConstIdxAddr scratchTmAux2 2 8 ++
  [ .i64Load 0, .call 6, .i64Const 0, .i64Ne,
    .ifElse (.val .i64) [ .i64Const 2 ] [ .i64Const 1 ] ]

def fnTmPrescanItem : WFunc :=
  { typeIdx := 13, locals := [.i64, .i64, .i64, .i64, .i32, .i32, .i64, .i32, .i32, .i32, .i64], body := wasmTmPrescanBody }

/-! ## 4. Refinement & Semantic Soundness Proofs for `fnIdx 25..28` -/

def TmGateCallsReady (mod : WModule) : Prop :=
  listGetOpt mod.types 1 = some { params := [.i64, .i64], results := [.i64] } ∧
  listGetOpt mod.types 2 = some { params := [.i64, .i64, .i64, .i64], results := [.i64] } ∧
  listGetOpt mod.types 5 = some { params := [.i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 12 = some { params := [.i32, .i32, .i32, .i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 13 = some { params := [.i32, .i32, .i32, .i32, .i32, .i64], results := [.i64] } ∧
  listGetOpt mod.types 14 = some { params := [.i32, .i32, .i32, .i64], results := [.i64] } ∧
  listGetOpt mod.funcs 2 = some fnWallLe ∧
  listGetOpt mod.funcs 6 = some fnWallItemAdmitOk ∧
  listGetOpt mod.funcs fnIdxValidateTmDag = some fnValidateTmDag ∧
  listGetOpt mod.funcs fnIdxTmWallOf = some fnTmWallOf ∧
  listGetOpt mod.funcs fnIdxTmWallOk = some fnTmWallOk ∧
  listGetOpt mod.funcs fnIdxTmIsClosed = some fnTmIsClosed

/-- Helper call combinators for 6-arg & 4-arg signatures. -/
theorem modOkCallI64_6i32 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32, .i32, .i32]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 a4 a5 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i32 a5 :: .i32 a4 :: .i32 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hD⟩ := hBody; cases hD with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

theorem modOkCallI64_5i32_1i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i32, .i32, .i64]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 a4 a5 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a5 :: .i32 a4 :: .i32 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i64 a5] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hD⟩ := hBody; cases hD with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

theorem modOkCallI64_3i32_1i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i32, .i32, .i32, .i64]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hD⟩ := hBody; cases hD with | inl h => rw [h]; rfl | inr h => rw [h]; rfl

theorem modOkCallI64_2i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64]) (hRes : ft.results = [.i64])
    (fuel a0 a1 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0, .i64 a1] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hN⟩ := hBody; rw [hN]; rfl

theorem modOkCallI64_4i64 {mod : WModule} {fIdx : Nat} {fn : WFunc} {ft : WFuncType}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some ft)
    (hParams : ft.params = [.i64, .i64, .i64, .i64]) (hRes : ft.results = [.i64])
    (fuel a0 a1 a2 a3 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1) { stack := .i64 a3 :: .i64 a2 :: .i64 a1 :: .i64 a0 :: rest, locals := locals, mem := mem } [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only; rw [hTy]; dsimp only; rw [hParams, hRes]
  change (match execInstrs mod fuel
      { stack := [], locals := [.i64 a0, .i64 a1, .i64 a2, .i64 a3] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hN⟩ := hBody; rw [hN]; rfl

/-- Universal refinement of `tm_wall_of` (`fnIdx 25`) against `XingDesc.wallOfTm`. -/
theorem execTmWallOfBody (mod : WModule) (fuel tmPtr rootIdx sigPtr numSig outPtr : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hReady : TmGateCallsReady mod)
    (hWf : tmDagWf maxLevelNodes tms = true)
    (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems)
    (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hOutBnd : outPtr ≤ 65528)
    (hPages : 1 ≤ mem.pages)
    (hFuel : tms.length + 2 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms)
    (hSig : memHasSigWalls mem sigPtr sig numSig) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      (∀ (lo hi : Nat), hi ≤ scratchTmAux → outPtr + 8 ≤ lo ∨ hi ≤ outPtr →
        memPreservesRange mem memOut lo hi) ∧
      match tmWallOfPrefix sig numSig tms tms.length with
      | some _ =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i32 outPtr] ++ fnTmWallOf.locals.map wValDefault, mem := mem }
            wasmTmWallOfBody =
          .normal { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
        loadU64LE memOut outPtr = some (wallMaskToBits (wallOfTm sig (decodeTm lvls tms rootIdx))) ∧
        tmConstsLt numSig (decodeTm lvls tms rootIdx) = true
      | none =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i32 outPtr] ++ fnTmWallOf.locals.map wValDefault, mem := mem }
            wasmTmWallOfBody =
          .ret { stack := [.i64 0], locals := lsOut, mem := memOut } := by
  have ⟨hLenLe, _⟩ := tmDagWfLen hWf
  have hLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hRoot32 : rootIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hRoot hLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hTmPtr32 : tmPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right tmPtr _) hTmEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  have hSigLe : sigPtr ≤ xingCallerEnd := Nat.le_trans (Nat.le_add_right sigPtr _) hSigEnd
  have hSigPtr32 : sigPtr < u32Mod := ltU32OfLePage (Nat.le_trans hSigLe (natBleTrueIff 32768 65536 |>.mp rfl))
  have hSigLen32 : numSig < u32Mod := ltU32OfLePage (Nat.le_trans hSigLen (natBleTrueIff 128 65536 |>.mp rfl))
  have hSigProd32 : numSig * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ sigPtr) (Nat.le_trans hSigEnd (natBleTrueIff 32768 65536 |>.mp rfl)))
  have hSigEnd32 : sigPtr + numSig * 8 < u32Mod := ltU32OfLePage (Nat.le_trans hSigEnd (natBleTrueIff 32768 65536 |>.mp rfl))
  have hOut32 : outPtr < u32Mod := ltU32OfLePage (Nat.le_trans hOutBnd (natBleTrueIff 65528 65536 |>.mp rfl))
  have hSA32 : scratchTmAux < u32Mod := ltU32OfLePage (natBleTrueIff 54400 65536 |>.mp rfl)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 tms.length) hFuel))).symm⟩
  have hF1Val : tms.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  let ls0 : List WVal := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i32 outPtr] ++ fnTmWallOf.locals.map wValDefault
  obtain ⟨_, hValT, _⟩ := execValidateTmDagBodyOk mod fuel1 tmPtr maxLevelNodes tms hLenLe (Nat.le_refl _) hTmEnd hF1Val mem hDag
  have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .localGet 1, .i32Const maxLevelNodes, .call fnIdxValidateTmDag, .i64Eqz,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 2, .localGet 1, .i32GeU,
        .localGet 4, .i32Const maxSigItems, .i32GtU, .i32Or,
        .localGet 3, .i32Const xingCallerEnd, .i32GtU, .i32Or,
        .localGet 3, .localGet 4, .i32Const 8, .i32Mul, .i32Add, .i32Const xingCallerEnd, .i32GtU, .i32Or,
        .localGet 5, .i32Const 65528, .i32GtU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [] ] = .normal { stack := [], locals := ls0, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxLevelNodes] _ _ (execI32Const mod (fuel1 + 1) maxLevelNodes _ (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
      (modOkCallI64_3i32 hReady.2.2.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl fuel1 tmPtr tms.length maxLevelNodes [] ls0 mem mem 1 ⟨_, Or.inl (hValT hWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hLen32)) ?_; dsimp only
    rw [natBleFalseOfGt hRoot]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxSigItems] _ _ (execI32Const mod (fuel1 + 1) maxSigItems _ (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) numSig maxSigItems _ ls0 mem hSigLen32 (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt maxSigItems numSig = false from natBltFalseOfLe hSigLen]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) false false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const xingCallerEnd] _ _ (execI32Const mod (fuel1 + 1) xingCallerEnd _ (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) sigPtr xingCallerEnd _ ls0 mem hSigPtr32 (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt xingCallerEnd sigPtr = false from natBltFalseOfLe hSigLe]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) false false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 8] _ _ (execI32Const mod (fuel1 + 1) 8 _ h8_32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Mul] _ _ (execI32Mul mod (fuel1 + 1) numSig 8 _ ls0 mem hSigLen32 h8_32 hSigProd32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Add] _ _ (execI32Add mod (fuel1 + 1) sigPtr (numSig * 8) _ ls0 mem hSigPtr32 hSigProd32 hSigEnd32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const xingCallerEnd] _ _ (execI32Const mod (fuel1 + 1) xingCallerEnd _ (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) (sigPtr + numSig * 8) xingCallerEnd _ ls0 mem hSigEnd32 (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt xingCallerEnd (sigPtr + numSig * 8) = false from natBltFalseOfLe hSigEnd]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) false false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 65528] _ _ (execI32Const mod (fuel1 + 1) 65528 _ (ltU32OfLePage (natBleTrueIff 65528 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GtU] _ _ (execI32GtU mod (fuel1 + 1) outPtr 65528 _ ls0 mem hOut32 (ltU32OfLePage (natBleTrueIff 65528 65536 |>.mp rfl)))) ?_; dsimp only
    rw [natBltFalseOfLe hOutBnd]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) false false [] ls0 mem)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) false [] ls0 mem
  obtain ⟨lsInit, hSet6, _⟩ := listSetSomeOfLt ls0 6 (.i32 0) (natBltTrueIff.mp rfl : 6 < 14)
  have hLInit : lsInit.length = 14 := (listSetLength _ _ _ _ hSet6).trans rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchTmAux ∧
    (∃ acc, tmWallOfPrefix sig numSig tms i = some acc ∧ memHasU64List m scratchTmAux acc) ∧
    ls.length = 14 ∧
    listGetOpt ls 0 = some (.i32 tmPtr) ∧
    listGetOpt ls 1 = some (.i32 tms.length) ∧
    listGetOpt ls 2 = some (.i32 rootIdx) ∧
    listGetOpt ls 3 = some (.i32 sigPtr) ∧
    listGetOpt ls 4 = some (.i32 numSig) ∧
    listGetOpt ls 5 = some (.i32 outPtr)
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut mOut, mOut.pages = mem.pages ∧ memPreservesRange mem mOut 0 scratchTmAux ∧
      match tmWallOfPrefix sig numSig tms tms.length with
      | some acc =>
        r = .normal { stack := [], locals := lsOut, mem := mOut } ∧
        listGetOpt lsOut 2 = some (.i32 rootIdx) ∧
        listGetOpt lsOut 5 = some (.i32 outPtr) ∧
        memHasU64List mOut scratchTmAux acc
      | none =>
        r = .ret { stack := [.i64 0], locals := lsOut, mem := mOut }
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, memPreservesRangeRefl mem 0 scratchTmAux, ⟨[], rfl, (fun _ _ h => by cases h)⟩, hLInit,
     (listGetOptSetNe _ _ 6 0 _ hSet6 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 6 1 _ hSet6 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 6 2 _ hSet6 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 6 3 _ hSet6 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans rfl⟩
  have hLoop : Done (execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } (wasmForLoop 6 1 wasmTmWallOfStep)) := by
    apply execWasmForLoopDone mod 6 1 tms.length (fuel1 + 1) wasmTmWallOfStep Inv Done 0 hLen32
      (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.le_succ _) hFuel) ls0 lsInit mem hSet6 hInv0.2.2.2.2.2.1 hInv0
    · intro ls m hI
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
      refine ⟨ls, m, hI.1, hI.2.1, ?_⟩
      rw [hPfx]; exact ⟨rfl, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2, hMemAcc⟩
    · intro f i ls m hi _ hI hGetI hGetLim
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
      have hAccLen := tmWallOfPrefixLen sig numSig tms i acc (Nat.le_of_lt hi) hPfx
      obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
      have hNWf := tmDagWfNode hWf hGn
      have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
      have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
      have hI32Le : i * 32 + 32 ≤ tms.length * 32 := by
        have h1 : (i + 1) * 32 ≤ tms.length * 32 := Nat.mul_le_mul_right 32 hi; rw [Nat.succ_mul] at h1; exact h1
      have hI32_32 : i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hI32Le)
          (Nat.le_trans (Nat.le_add_left _ tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have hAddr32 : tmPtr + i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 32) tmPtr)
          (Nat.le_trans (Nat.add_assoc tmPtr (i * 32) 32 ▸ Nat.add_le_add_left hI32Le tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have hDagM := memHasTmDagPreserved hI.2.1 (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 54400 |>.mp rfl)) hDag
      have ⟨hLdT, hLdA, hLdB, hLdC⟩ := hDagM i n hGn
      have hTLt : n.tag < u64Mod := loadU64LELt hLdT
      have hALt : n.a < u64Mod := loadU64LELt hLdA
      have hL := hI.2.2.2.1
      have hG0 := hI.2.2.2.2.1
      have hG1 := hI.2.2.2.2.2.1
      have hG2 := hI.2.2.2.2.2.2.1
      have hG3 := hI.2.2.2.2.2.2.2.1
      have hG4 := hI.2.2.2.2.2.2.2.2.1
      have hG5 := hI.2.2.2.2.2.2.2.2.2
      obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls 7 (.i32 (tmPtr + i * 32)) (hL ▸ (natBltTrueIff.mp rfl : 7 < 14))
      have hL7 := (listSetLength _ _ _ _ hSet7).trans hL
      obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i64 n.tag) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 14))
      have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
      obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i64 n.a) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 14))
      have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls9 10 (.i32 (n.a % u32Mod)) (hL9 ▸ (natBltTrueIff.mp rfl : 10 < 14))
      have hL10 := (listSetLength _ _ _ _ hSet10).trans hL9
      obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i32 (n.b % u32Mod)) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 14))
      have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
      obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i32 (n.c % u32Mod)) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 14))
      have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
      obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i64 0) (hL12 ▸ (natBltTrueIff.mp rfl : 13 < 14))
      have hL13 := (listSetLength _ _ _ _ hSet13).trans hL12
      have hPre13 : ∀ k, k < 7 → listGetOpt ls13 k = listGetOpt ls k := fun k hk =>
        (listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        (listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt hk)))))))
      have hG8_13 : listGetOpt ls13 8 = some (.i64 n.tag) :=
        (listGetOptSetNe _ _ 13 8 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 8 _ hSet12 (by decide)).trans
        ((listGetOptSetNe _ _ 11 8 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 8 _ hSet10 (by decide)).trans
        ((listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)))))
      have hG9_13 : listGetOpt ls13 9 = some (.i64 n.a) :=
        (listGetOptSetNe _ _ 13 9 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 9 _ hSet12 (by decide)).trans
        ((listGetOptSetNe _ _ 11 9 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9))))
      have hG10_13 : listGetOpt ls13 10 = some (.i32 (n.a % u32Mod)) :=
        (listGetOptSetNe _ _ 13 10 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans
        ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10)))
      have hG11_13 : listGetOpt ls13 11 = some (.i32 (n.b % u32Mod)) :=
        (listGetOptSetNe _ _ 13 11 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11))
      have hG12_13 : listGetOpt ls13 12 = some (.i32 (n.c % u32Mod)) :=
        (listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet12)
      have hG13_13 : listGetOpt ls13 13 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet13
      have hHeadStep : execInstrs mod f { stack := [], locals := ls, mem := m }
          (wasmIdxAddr 0 6 tmNodeSize ++
           [ .localTee 7, .i64Load 0, .localSet 8,
             .localGet 7, .i64Load 8, .localTee 9, .i32WrapI64, .localSet 10,
             .localGet 7, .i64Load 16, .i32WrapI64, .localSet 11,
             .localGet 7, .i64Load 24, .i32WrapI64, .localSet 12,
             .i64Const 0, .localSet 13 ]) = .normal { stack := [], locals := ls13, mem := m } := by
        refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 6 tmNodeSize) _ _
          (execIdxAddr mod f 0 6 tmNodeSize tmPtr i [] ls m hG0 hGetI hTmPtr32 hI32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)) hI32_32 hAddr32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 7] _ _ (execLocalTee mod f 7 _ [] ls ls7 m hSet7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (tmPtr + i * 32) n.tag [] ls7 m hAddr32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls7 ls8 m hSet8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (tmPtr + i * 32) n.a [] ls8 m hAddr32 hLdA)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 9] _ _ (execLocalTee mod f 9 _ [] ls8 ls9 m hSet9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls9 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 10] _ _ (execLocalSet mod f 10 _ [] ls9 ls10 m hSet10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (tmPtr + i * 32) n.b [] ls10 m hAddr32 hLdB)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls10 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls10 ls11 m hSet11)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ ((listGetOptSetNe _ _ 11 7 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7))))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 24] _ _ (execI64Load mod f 24 (tmPtr + i * 32) n.c [] ls11 m hAddr32 hLdC)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.c [] ls11 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
        exact execLocalSet mod f 13 _ [] ls12 ls13 m hSet13
      have hSkip1 : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 8 = some (.i64 n.tag) → natEq n.tag kTag = false →
          execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 8, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG8 hNe => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
        rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
      have hTake1 : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 8 = some (.i64 n.tag) → natEq n.tag kTag = true →
          execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
          execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 8, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG8 hEq hTb => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
        rw [hEq]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
      let is456 : Bool := natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 6
      have hEval456 : ∀ (lsC : List WVal), listGetOpt lsC 8 = some (.i64 n.tag) →
          execInstrs mod f { stack := [], locals := lsC, mem := m }
            [.localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or] =
          .normal { stack := [.i32 (cond is456 1 0)], locals := lsC, mem := m } := fun lsC hG8 => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 4] _ _ (execI64Const mod f 4 _ (ltU64 4 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 4 [] lsC m hTLt (ltU64 4 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 5] _ _ (execI64Const mod f 5 _ (ltU64 5 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 5 _ lsC m hTLt (ltU64 5 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (natEq n.tag 4) (natEq n.tag 5) [] lsC m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 6] _ _ (execI64Const mod f 6 _ (ltU64 6 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 6 _ lsC m hTLt (ltU64 6 rfl))) ?_; dsimp only
        exact execI32OrBool mod f (natEq n.tag 4 || natEq n.tag 5) (natEq n.tag 6) [] lsC m
      have hLoadAux : ∀ (idx : Nat) (hIdx : idx < i),
          ∃ w, listGetOpt acc idx = some w ∧ w < u64Mod ∧ idx < u32Mod ∧ idx * 8 < u32Mod ∧
            scratchTmAux + idx * 8 < u32Mod ∧ loadU64LE m (scratchTmAux + idx * 8) = some w := fun idx hIdx => by
        obtain ⟨w, hGw⟩ := listGetOptSomeOfLt acc idx (hAccLen.symm ▸ hIdx)
        have hLd := hMemAcc idx w hGw
        have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
        have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
          have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128; rw [Nat.succ_mul] at h1; exact h1
        exact ⟨w, hGw, loadU64LELt hLd,
          ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
          ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl)),
          hLd⟩
      have hFinishW : ∀ (wVal : Nat) (lsMid : List WVal),
          tmWallOfStep sig numSig n acc = some wVal → wVal < u64Mod →
          lsMid.length = 14 → (∀ k, k < 7 → listGetOpt lsMid k = listGetOpt ls k) →
          listGetOpt lsMid 13 = some (.i64 wVal) →
          execInstrs mod f { stack := [], locals := ls13, mem := m }
            [ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty ([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ wasmIdxAddr 3 10 8 ++ [ .i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [] ]) [],
              .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or,
              .ifElse .empty (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ]) [],
              .localGet 8, .i64Const 7, .i64Eq,
              .ifElse .empty (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or ] ++ wasmConstIdxAddr scratchTmAux 12 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ]) [],
              .localGet 8, .i64Const 8, .i64Eq,
              .ifElse .empty ([ .i64Const 8 ] ++ wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .i64Or, .localSet 13 ]) [] ] =
            .normal { stack := [], locals := lsMid, mem := m } →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmWallOfStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 6 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 6 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := by
        intro wVal lsMid hStepEq hWLt hLMid hPreMid hG13M hDispEx
        have hI8Le : i * 8 + 8 ≤ 1024 := by
          have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128; rw [Nat.succ_mul] at h1; exact h1
        have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
        have hAddrI32 : scratchTmAux + i * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl))
        have hStoreBnd : scratchTmAux + i * 8 + 8 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_assoc scratchTmAux (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl)
        obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
        obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 6 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 6 < 14))
        refine ⟨lsMid, m', ?_, (hPreMid 6 (natBltTrueIff.mp rfl)).trans hGetI,
          (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
        · unfold wasmTmWallOfStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 6 tmNodeSize ++
              [ .localTee 7, .i64Load 0, .localSet 8,
                .localGet 7, .i64Load 8, .localTee 9, .i32WrapI64, .localSet 10,
                .localGet 7, .i64Load 16, .i32WrapI64, .localSet 11,
                .localGet 7, .i64Load 24, .i32WrapI64, .localSet 12,
                .i64Const 0, .localSet 13 ]) ++
             ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [],
                .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or, .ifElse .empty _ [],
                .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [],
                .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ] ++
              (wasmConstIdxAddr scratchTmAux 6 8 ++ [.localGet 13, .i64Store 0]))) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 6 8) _ _
            (execConstIdxAddr mod f scratchTmAux 6 8 i [] lsMid m ((hPreMid 6 (natBltTrueIff.mp rfl)).trans hGetI) hSA32 hI32 h8_32 hI8_32 hAddrI32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 13] _ _ (execLocalGet mod f 13 _ hG13M)) ?_; dsimp only
          exact execI64Store mod f 0 (scratchTmAux + i * 8) wVal [] lsMid m m' hAddrI32 hWLt hS'
        · have hPfxNext : tmWallOfPrefix sig numSig tms (i + 1) = some (acc ++ [wVal]) := by
            change (match tmWallOfPrefix sig numSig tms i with
              | none => none
              | some a =>
                (match listGetOpt tms i with
                 | none => some a
                 | some m => match tmWallOfStep sig numSig m a with | none => none | some w => some (a ++ [w]))) = _
            rw [hPfx, hGn]; dsimp only; rw [hStepEq]
          refine ⟨hPg'.trans hI.1,
            memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchTmAux _))),
            ⟨acc ++ [wVal], hPfxNext, ?_⟩, (listSetLength _ _ _ _ hSetNext).trans hLMid,
            (listGetOptSetNe _ _ 6 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hG0),
            (listGetOptSetNe _ _ 6 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hG1),
            (listGetOptSetNe _ _ 6 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hG2),
            (listGetOptSetNe _ _ 6 3 _ hSetNext (by decide)).trans ((hPreMid 3 (natBltTrueIff.mp rfl)).trans hG3),
            (listGetOptSetNe _ _ 6 4 _ hSetNext (by decide)).trans ((hPreMid 4 (natBltTrueIff.mp rfl)).trans hG4),
            (listGetOptSetNe _ _ 6 5 _ hSetNext (by decide)).trans ((hPreMid 5 (natBltTrueIff.mp rfl)).trans hG5)⟩
          intro j w hGj
          have hJLt := listGetOptLtLen _ j w hGj; rw [listLengthAppend, hAccLen] at hJLt
          cases Nat.lt_or_ge j i with
          | inl hLt =>
            rw [listGetOptAppendLeft acc [wVal] j (hAccLen.symm ▸ hLt)] at hGj
            have hDisjJ : scratchTmAux + j * 8 + 8 ≤ scratchTmAux + i * 8 := by
              have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
              rw [Nat.succ_mul] at h1; rw [Nat.add_assoc scratchTmAux (j * 8) 8]; exact Nat.add_le_add_left h1 scratchTmAux
            rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]; exact hMemAcc j w hGj
          | inr hGe =>
            have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
            subst hEq; rw [← hAccLen, listGetOptAppendSelf acc wVal] at hGj
            have hW := Option.some.inj hGj; rw [← hW, loadU64LEStoreU64LESelf hS', i64MaskId hWLt]
      have hSkipAll4 : natEq n.tag 2 = false → is456 = false → natEq n.tag 7 = false → natEq n.tag 8 = false →
          tmWallOfStep sig numSig n acc = some 0 →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmWallOfStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 6 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 6 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := fun h2 h456 h7 h8 hS0 => by
        refine hFinishW 0 ls13 hS0 u64ModPos hL13 hPre13 hG13_13 ?_
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++
           (([ .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 2 ls13 _ (ltU64 2 rfl) hG8_13 h2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval456 ls13 hG8_13))
            (by rw [h456]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 7 ls13 _ (ltU64 7 rfl) hG8_13 h7)) ?_; dsimp only
        exact hSkip1 8 ls13 _ (ltU64 8 rfl) hG8_13 h8
      have hBin456 : natEq n.tag 2 = false → is456 = true → natEq n.tag 7 = false → natEq n.tag 8 = false →
          n.a < i → n.b < i →
          (∀ wa wb, listGetOpt acc n.a = some wa → listGetOpt acc n.b = some wb → tmWallOfStep sig numSig n acc = some (bitOr64 wa wb)) →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmWallOfStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 6 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 6 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := fun h2 h456 h7 h8 hAi hBi hStepEq => by
        obtain ⟨wa, hGwa, hWaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a hAi
        obtain ⟨wb, hGwb, hWbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b hBi
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls13 13 (.i64 (bitOr64 wa wb)) (hL13 ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL13
        have hG8' : listGetOpt ls13' 8 = some (.i64 n.tag) := (listGetOptSetNe _ _ 13 8 _ hSet13' (by decide)).trans hG8_13
        have hArm : execInstrs mod f { stack := [], locals := ls13, mem := m }
            (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 10 8) _ _
            (execConstIdxAddr mod f scratchTmAux 10 8 n.a [] ls13 m (hModA ▸ hG10_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) wa [] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 11 8) _ _
            (execConstIdxAddr mod f scratchTmAux 11 8 n.b [.i64 wa] ls13 m (hModB ▸ hG11_13) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) wb [.i64 wa] ls13 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f wa wb [] ls13 m hWaLt hWbLt)) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls13 ls13' m hSet13'
        refine hFinishW (bitOr64 wa wb) ls13' (hStepEq wa wb hGwa hGwb) (bitOr64Lt hWaLt hWbLt) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++
           (([ .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 2 ls13 _ (ltU64 2 rfl) hG8_13 h2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval456 ls13 hG8_13))
            (by rw [h456]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] ls13 m .empty _ [] (by decide), hArm]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 7 ls13' _ (ltU64 7 rfl) hG8' h7)) ?_; dsimp only
        exact hSkip1 8 ls13' _ (ltU64 8 rfl) hG8' h8
      match hT : n.tag with
      | 0 => exact Or.inl (hSkipAll4 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmWallOfStep; rw [hT]; rfl))
      | 1 => exact Or.inl (hSkipAll4 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmWallOfStep; rw [hT]; rfl))
      | 3 => exact Or.inl (hSkipAll4 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmWallOfStep; rw [hT]; rfl))
      | 9 => exact Or.inl (hSkipAll4 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmWallOfStep; rw [hT]; rfl))
      | 10 => exact Or.inl (hSkipAll4 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmWallOfStep; rw [hT]; rfl))
      | 4 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin456 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun wa wb hGa hGb => by unfold tmWallOfStep; rw [hT, hGa, hGb]; rfl))
      | 5 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin456 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun wa wb hGa hGb => by unfold tmWallOfStep; rw [hT, hGa, hGb]; rfl))
      | 6 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin456 (by rw [hT]; rfl) (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun wa wb hGa hGb => by unfold tmWallOfStep; rw [hT, hGa, hGb]; rfl))
      | 2 =>
        have hPre2 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            [.localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or] =
            .normal { stack := [.i32 (cond (Nat.ble maxSigItems n.a || Nat.ble numSig (n.a % u32Mod)) 1 0)], locals := ls13, mem := m } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const maxSigItems] _ _ (execI64Const mod f maxSigItems _ (ltU64 128 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.a maxSigItems [] ls13 m hALt (ltU64 128 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 10] _ _ (execLocalGet mod f 10 _ hG10_13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((hPre13 4 (natBltTrueIff.mp rfl)).trans hG4))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i32GeU] _ _ (execI32GeU mod f (n.a % u32Mod) numSig _ ls13 m (Nat.mod_lt _ u32ModPos) hSigLen32)) ?_; dsimp only
          exact execI32OrBool mod f (Nat.ble maxSigItems n.a) (Nat.ble numSig (n.a % u32Mod)) [] ls13 m
        cases hInSig : Nat.blt n.a numSig with
        | false =>
          have hGeSig : numSig ≤ n.a := by
            cases Nat.lt_or_ge n.a numSig with
            | inl h => exact absurd (natBltTrueOfLt h) (by rw [hInSig]; exact Bool.noConfusion)
            | inr h => exact h
          have hOrT : (Nat.ble maxSigItems n.a || Nat.ble numSig (n.a % u32Mod)) = true := by
            cases Nat.lt_or_ge n.a maxSigItems with
            | inr hGe => rw [natBleTrueOfLe hGe]; rfl
            | inl hLt =>
              rw [natModEqOfLt (ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hLt) (natBleTrueIff 128 65536 |>.mp rfl))),
                  natBleTrueOfLe hGeSig, Bool.or_true]
          have hNoneAll : tmWallOfPrefix sig numSig tms tms.length = none := by
            apply tmWallOfPrefixNoneMono sig numSig tms (i + 1) tms.length hi
            change (match tmWallOfPrefix sig numSig tms i with
              | none => none
              | some a =>
                (match listGetOpt tms i with
                 | none => some a
                 | some m => match tmWallOfStep sig numSig m a with | none => none | some w => some (a ++ [w]))) = none
            rw [hPfx, hGn]; dsimp only
            have hSN : tmWallOfStep sig numSig n acc = none := by unfold tmWallOfStep; rw [hT, hInSig]; rfl
            rw [hSN]
          refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls13, mem := m }, ?_, ⟨ls13, m, hI.1, hI.2.1, by rw [hNoneAll]⟩⟩)
          unfold wasmTmWallOfStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 6 tmNodeSize ++
              [ .localTee 7, .i64Load 0, .localSet 8,
                .localGet 7, .i64Load 8, .localTee 9, .i32WrapI64, .localSet 10,
                .localGet 7, .i64Load 16, .i32WrapI64, .localSet 11,
                .localGet 7, .i64Load 24, .i32WrapI64, .localSet 12,
                .i64Const 0, .localSet 13 ]) ++
             ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++ _)) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8_13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 2] _ _ (execI64Const mod f 2 _ (ltU64 2 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 2 [] ls13 m hTLt (ltU64 2 rfl))) ?_; dsimp only
          rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls13, mem := m } _ = _
          rw [execIfElseTrue mod f 1 [] ls13 m .empty _ [] (by decide)]
          have hArmRet : execInstrs mod f { stack := [], locals := ls13, mem := m }
              (([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or ] ++
                [.ifElse .empty [.i64Const 0, .ret] []]) ++ (wasmIdxAddr 3 10 8 ++ [.i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []])) =
              .ret { stack := [.i64 0], locals := ls13, mem := m } := by
            apply execInstrsAppendRet
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre2) ?_; dsimp only
            rw [hOrT]; exact execGuardRetZero mod f true [] ls13 m
          have hEqList :
              ([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or, .ifElse .empty [.i64Const 0, .ret] [] ] ++
               (wasmIdxAddr 3 10 8 ++ [.i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []])) =
              (([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or ] ++
                [.ifElse .empty [.i64Const 0, .ret] []]) ++ (wasmIdxAddr 3 10 8 ++ [.i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []])) := rfl
          rw [listAppendAssoc, hEqList, hArmRet]; rfl
        | true =>
          have hALtSig : n.a < numSig := natBltTrueIff.mp hInSig
          have hALt128 : n.a < maxSigItems := Nat.lt_of_lt_of_le hALtSig hSigLen
          have hA32 : n.a < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hALt128) (natBleTrueIff 128 65536 |>.mp rfl))
          have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
          have hOrF : (Nat.ble maxSigItems n.a || Nat.ble numSig (n.a % u32Mod)) = false := by
            rw [hModA, natBleFalseOfGt hALt128, natBleFalseOfGt hALtSig]; rfl
          have hA8Le : n.a * 8 + 8 ≤ numSig * 8 := by
            have h1 : (n.a + 1) * 8 ≤ numSig * 8 := Nat.mul_le_mul_right 8 hALtSig; rw [Nat.succ_mul] at h1; exact h1
          have hA8_32 : n.a * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hA8Le) (Nat.le_trans (Nat.le_add_left _ sigPtr) (Nat.le_trans hSigEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
          have hSigAEnd : sigPtr + n.a * 8 + 8 ≤ scratchTmAux :=
            Nat.le_trans (Nat.add_assoc sigPtr (n.a * 8) 8 ▸ Nat.add_le_add_left hA8Le sigPtr) (Nat.le_trans hSigEnd (natBleTrueIff 32768 54400 |>.mp rfl))
          have hSigA32 : sigPtr + n.a * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_trans hSigAEnd (natBleTrueIff 54400 65536 |>.mp rfl)))
          let wb := wallMaskToBits (sig.wallOf n.a)
          have hWb16 : wb < 16 := wallMaskToBits_lt_16 (sig.wallOf n.a)
          have hWb64 : wb < u64Mod := ltU64 wb (natBltTrueOfLt (Nat.lt_trans hWb16 (natBltTrueIff.mp rfl : 16 < 1024)))
          have hLdW : loadU64LE m (sigPtr + n.a * 8) = some wb := by
            rw [hI.2.1 _ (Nat.zero_le _) hSigAEnd]; exact hSig n.a hALtSig
          obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls13 13 (.i64 wb) (hL13 ▸ (natBltTrueIff.mp rfl : 13 < 14))
          have hL13' := (listSetLength _ _ _ _ hSet13').trans hL13
          have hG8' : listGetOpt ls13' 8 = some (.i64 n.tag) := (listGetOptSetNe _ _ 13 8 _ hSet13' (by decide)).trans hG8_13
          have hArm2 : execInstrs mod f { stack := [], locals := ls13, mem := m }
              ([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
               wasmIdxAddr 3 10 8 ++ [ .i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [] ]) =
              .normal { stack := [], locals := ls13', mem := m } := by
            change execInstrs mod f { stack := [], locals := ls13, mem := m }
              (([ .localGet 9, .i64Const maxSigItems, .i64GeU, .localGet 10, .localGet 4, .i32GeU, .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++
               (wasmIdxAddr 3 10 8 ++ [.i64Load 0, .localTee 13, .i64Const 15, .i64GtU, .ifElse .empty [.i64Const 0, .ret] []])) = _
            rw [listAppendAssoc]
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre2) ?_; dsimp only
            rw [hOrF]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod f false [] ls13 m)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 3 10 8) _ _
              (execIdxAddr mod f 3 10 8 sigPtr n.a [] ls13 m ((hPre13 3 (natBltTrueIff.mp rfl)).trans hG3) (hModA ▸ hG10_13) hSigPtr32 hA32 h8_32 hA8_32 hSigA32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (sigPtr + n.a * 8) wb [] ls13 m hSigA32 (by rw [Nat.add_zero]; exact hLdW))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localTee 13] _ _ (execLocalTee mod f 13 _ [] ls13 ls13' m hSet13')) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 15] _ _ (execI64Const mod f 15 _ (ltU64 15 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GtU] _ _ (execI64GtU mod f wb 15 [] ls13' m hWb64 (ltU64 15 rfl))) ?_; dsimp only
            rw [natBltFalseOfLe (Nat.le_of_lt_succ hWb16)]
            exact execGuardRetZero mod f false [] ls13' m
          refine Or.inl (hFinishW wb ls13' (by unfold tmWallOfStep; rw [hT, hInSig]; rfl) hWb64 hL13'
            (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))
            (listGetOptSetSelf _ _ _ _ hSet13') ?_)
          change execInstrs mod f { stack := [], locals := ls13, mem := m }
            ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++
             (([ .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
              ([ .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
               [ .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ]))) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ (hTake1 2 ls13 ls13' _ (ltU64 2 rfl) hG8_13 (by rw [hT]; rfl) hArm2)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _
            (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval456 ls13' hG8'))
              (by rw [show is456 = false by dsimp only [is456]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13' m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 7 ls13' _ (ltU64 7 rfl) hG8' (by rw [hT]; rfl))) ?_; dsimp only
          exact hSkip1 8 ls13' _ (ltU64 8 rfl) hG8' (by rw [hT]; rfl)
      | 7 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨hab, hc⟩ := andTrueIff.mp hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hab
        obtain ⟨wa, hGwa, hWaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a (natBltTrueIff.mp ha)
        obtain ⟨wb, hGwb, hWbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b (natBltTrueIff.mp hb)
        obtain ⟨wc, hGwc, hWcLt, hC32, hC8, hAddrC, hLdC⟩ := hLoadAux n.c (natBltTrueIff.mp hc)
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        have hModC : n.c % u32Mod = n.c := natModEqOfLt hC32
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls13 13 (.i64 (bitOr64 (bitOr64 wa wb) wc)) (hL13 ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL13
        have hG8' : listGetOpt ls13' 8 = some (.i64 n.tag) := (listGetOptSetNe _ _ 13 8 _ hSet13' (by decide)).trans hG8_13
        have hArm7 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            (wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++
             wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or ] ++
             wasmConstIdxAddr scratchTmAux 12 8 ++ [ .i64Load 0, .i64Or, .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 10 8) _ _
            (execConstIdxAddr mod f scratchTmAux 10 8 n.a [] ls13 m (hModA ▸ hG10_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) wa [] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 11 8) _ _
            (execConstIdxAddr mod f scratchTmAux 11 8 n.b [.i64 wa] ls13 m (hModB ▸ hG11_13) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) wb [.i64 wa] ls13 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f wa wb [] ls13 m hWaLt hWbLt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 12 8) _ _
            (execConstIdxAddr mod f scratchTmAux 12 8 n.c [.i64 (bitOr64 wa wb)] ls13 m (hModC ▸ hG12_13) hSA32 hC32 h8_32 hC8 hAddrC)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.c * 8) wc [.i64 (bitOr64 wa wb)] ls13 m hAddrC (by rw [Nat.add_zero]; exact hLdC))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f (bitOr64 wa wb) wc [] ls13 m (bitOr64Lt hWaLt hWbLt) hWcLt)) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls13 ls13' m hSet13'
        refine Or.inl (hFinishW (bitOr64 (bitOr64 wa wb) wc) ls13' (by unfold tmWallOfStep; rw [hT, hGwa, hGwb, hGwc]; rfl)
          (bitOr64Lt (bitOr64Lt hWaLt hWbLt) hWcLt) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_)
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++
           (([ .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 2 ls13 _ (ltU64 2 rfl) hG8_13 (by rw [hT]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval456 ls13 hG8_13))
            (by rw [show is456 = false by dsimp only [is456]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hTake1 7 ls13 ls13' _ (ltU64 7 rfl) hG8_13 (by rw [hT]; rfl) hArm7)) ?_; dsimp only
        exact hSkip1 8 ls13' _ (ltU64 8 rfl) hG8' (by rw [hT]; rfl)
      | 8 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        obtain ⟨wa, hGwa, hWaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a (natBltTrueIff.mp ha)
        obtain ⟨wb, hGwb, hWbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b (natBltTrueIff.mp hb)
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls13 13 (.i64 (bitOr64 8 (bitOr64 wa wb))) (hL13 ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL13
        have hArm8 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            ([ .i64Const 8 ] ++ wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0 ] ++
             wasmConstIdxAddr scratchTmAux 11 8 ++ [ .i64Load 0, .i64Or, .i64Or, .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 8] _ _ (execI64Const mod f 8 _ (ltU64 8 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 10 8) _ _
            (execConstIdxAddr mod f scratchTmAux 10 8 n.a [.i64 8] ls13 m (hModA ▸ hG10_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) wa [.i64 8] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 11 8) _ _
            (execConstIdxAddr mod f scratchTmAux 11 8 n.b [.i64 wa, .i64 8] ls13 m (hModB ▸ hG11_13) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) wb [.i64 wa, .i64 8] ls13 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f wa wb [.i64 8] ls13 m hWaLt hWbLt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f 8 (bitOr64 wa wb) [] ls13 m (ltU64 8 rfl) (bitOr64Lt hWaLt hWbLt))) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls13 ls13' m hSet13'
        refine Or.inl (hFinishW (bitOr64 8 (bitOr64 wa wb)) ls13' (by unfold tmWallOfStep; rw [hT, hGwa, hGwb]; rfl)
          (bitOr64Lt (ltU64 8 rfl) (bitOr64Lt hWaLt hWbLt)) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_)
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 8, .i64Const 2, .i64Eq, .ifElse .empty _ [] ] ++
           (([ .localGet 8, .i64Const 4, .i64Eq, .localGet 8, .i64Const 5, .i64Eq, .i32Or, .localGet 8, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 8, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 8, .i64Const 8, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 2 ls13 _ (ltU64 2 rfl) hG8_13 (by rw [hT]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval456 ls13 hG8_13))
            (by rw [show is456 = false by dsimp only [is456]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip1 7 ls13 _ (ltU64 7 rfl) hG8_13 (by rw [hT]; rfl))) ?_; dsimp only
        exact hTake1 8 ls13 ls13' _ (ltU64 8 rfl) hG8_13 (by rw [hT]; rfl) hArm8
      | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf
  obtain ⟨lsOut, mMid, hPgMid, hPMidLo, hDone⟩ := hLoop
  cases hRes : tmWallOfPrefix sig numSig tms tms.length with
  | none =>
    rw [hRes] at hDone
    refine ⟨lsOut, mMid, hPgMid, (fun lo hi hHi _ => memPreservesRangeSub hPMidLo (Nat.zero_le lo) hHi), ?_⟩
    unfold wasmTmWallOfBody
    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
    exact execInstrsAppendRet mod (fuel1 + 1) _ _ _ _ hDone
  | some acc =>
    rw [hRes] at hDone
    obtain ⟨hNorm, hG2Out, hG5Out, hMemAcc⟩ := hDone
    have hAccLen := tmWallOfPrefixLen sig numSig tms tms.length acc (Nat.le_refl _) hRes
    obtain ⟨wr, hGwr⟩ := listGetOptSomeOfLt acc rootIdx (hAccLen.symm ▸ hRoot)
    have ⟨hWrEq, hConstsOk⟩ := tmWallOfPrefixSound lvls sig numSig maxLevelNodes tms hWf tms.length acc (Nat.le_refl _) hRes rootIdx wr hRoot hGwr
    have hWrLt : wr < u64Mod := loadU64LELt (hMemAcc rootIdx wr hGwr)
    have hRLt128 : rootIdx < 128 := Nat.lt_of_lt_of_le hRoot hLenLe
    have hR8Le : rootIdx * 8 + 8 ≤ 1024 := by
      have h1 : (rootIdx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
    have hR8_32 : rootIdx * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
    have hAddrR32 : scratchTmAux + rootIdx * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl))
    obtain ⟨mOut, hSOut, hPgOut⟩ := storeU64LEPageOk (hPgMid.symm ▸ hPages) (Nat.add_le_add_right hOutBnd 8)
    refine ⟨lsOut, mOut, hPgOut.trans hPgMid,
      (fun lo hi hHi hDisjOut =>
        memPreservesRangeTrans (memPreservesRangeSub hPMidLo (Nat.zero_le lo) hHi) (memPreservesRangeStoreDisj hSOut hDisjOut)),
      ?_, by rw [loadU64LEStoreU64LESelf hSOut, i64MaskId hWrLt, hWrEq], hConstsOk⟩
    unfold wasmTmWallOfBody
    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 6 1 wasmTmWallOfStep) _ _ hNorm) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ hG5Out)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchTmAux 2 8) _ _
      (execConstIdxAddr mod (fuel1 + 1) scratchTmAux 2 8 rootIdx [.i32 outPtr] lsOut mMid hG2Out hSA32 hRoot32 h8_32 hR8_32 hAddrR32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchTmAux + rootIdx * 8) wr [.i32 outPtr] lsOut mMid hAddrR32 (by rw [Nat.add_zero]; exact hMemAcc rootIdx wr hGwr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 outPtr wr [] lsOut mMid mOut hOut32 hWrLt hSOut)) ?_; dsimp only
    exact execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl)

/-- Universal refinement of `tm_wall_ok` (`fnIdx 26`) directly to `wallLe (wallOfTm sig t) itemWall`. -/
theorem execTmWallOkBody (mod : WModule) (fuel tmPtr rootIdx sigPtr numSig itemWallBits : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hReady : TmGateCallsReady mod)
    (hWf : tmDagWf maxLevelNodes tms = true)
    (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems)
    (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hItemW : itemWallBits < 16)
    (hPages : 1 ≤ mem.pages)
    (hFuel : tms.length + 3 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms)
    (hSig : memHasSigWalls mem sigPtr sig numSig) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchTmAux ∧
      match tmWallOfPrefix sig numSig tms tms.length with
      | some _ =>
        let ok := Dao.Core.WenSemantics.XingUnifiedMeta.wallLeBool (wallOfTm sig (decodeTm lvls tms rootIdx)) (wallMaskFromBits itemWallBits)
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 itemWallBits], mem := mem }
            wasmTmWallOkBodyClean =
          .normal { stack := [.i64 (cond ok 2 1)], locals := lsOut, mem := memOut } ∧
        tmConstsLt numSig (decodeTm lvls tms rootIdx) = true
      | none =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 itemWallBits], mem := mem }
            wasmTmWallOkBodyClean =
          .ret { stack := [.i64 0], locals := lsOut, mem := memOut } := by
  have hIW64 : itemWallBits < u64Mod := ltU64 itemWallBits (natBltTrueOfLt (Nat.lt_trans hItemW (natBltTrueIff.mp rfl : 16 < 1024)))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 3 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 3 tms.length) hFuel))).symm⟩
  have hF1 : tms.length + 2 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  let ls0 : List WVal := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 itemWallBits]
  obtain ⟨_, m1, hPg1, hPres1, hWallRes⟩ :=
    execTmWallOfBody mod fuel1 tmPtr rootIdx sigPtr numSig scratchNextLvl lvls tms sig mem
      hReady hWf hRoot hTmEnd hSigLen hSigEnd (natBleTrueIff 59776 65528 |>.mp rfl) hPages hF1 hDag hSig
  have hP1Lo : memPreservesRange mem m1 0 scratchTmAux :=
    hPres1 0 scratchTmAux (Nat.le_refl _) (Or.inr (natBleTrueIff 54400 59776 |>.mp rfl))
  have hPreCall : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 5, .i64Const 15, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .i32Const scratchNextLvl ] =
      .normal { stack := [.i32 scratchNextLvl, .i32 numSig, .i32 sigPtr, .i32 rootIdx, .i32 tms.length, .i32 tmPtr], locals := ls0, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 15] _ _ (execI64Const mod (fuel1 + 1) 15 _ (ltU64 15 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64GtU] _ _ (execI64GtU mod (fuel1 + 1) itemWallBits 15 [] ls0 mem hIW64 (ltU64 15 rfl))) ?_; dsimp only
    rw [natBltFalseOfLe (Nat.le_of_lt_succ hItemW)]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
    exact execI32Const mod (fuel1 + 1) scratchNextLvl _ (ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl))
  cases hRes : tmWallOfPrefix sig numSig tms tms.length with
  | none =>
    rw [hRes] at hWallRes
    refine ⟨ls0, m1, hPg1, hP1Lo, ?_⟩
    unfold wasmTmWallOkBodyClean
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (([ .localGet 5, .i64Const 15, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .i32Const scratchNextLvl ] ++
        [.call fnIdxTmWallOf, .i64Eqz, .ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreCall) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxTmWallOf] _ _
      (modOkCallI64_6i32 hReady.2.2.2.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length rootIdx sigPtr numSig scratchNextLvl [] ls0 mem m1 0 ⟨_, Or.inr hWallRes⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls0 m1 u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] ls0 m1
  | some acc =>
    rw [hRes] at hWallRes
    obtain ⟨hWEx, hLdW, hConstsOk⟩ := hWallRes
    let wTm := wallOfTm sig (decodeTm lvls tms rootIdx)
    let wBits := wallMaskToBits wTm
    have hWBits16 : wBits < 16 := wallMaskToBits_lt_16 wTm
    have hWBits64 : wBits < u64Mod := ltU64 wBits (natBltTrueOfLt (Nat.lt_trans hWBits16 (natBltTrueIff.mp rfl : 16 < 1024)))
    let ok := Dao.Core.WenSemantics.XingUnifiedMeta.wallLeBool wTm (wallMaskFromBits itemWallBits)
    have hWallLeCall := execWallLeBody mod fuel1 wBits itemWallBits hWBits64 hIW64 m1
    rw [wallMaskFromBits_toBits wTm] at hWallLeCall
    refine ⟨ls0, m1, hPg1, hP1Lo, ?_, hConstsOk⟩
    unfold wasmTmWallOkBodyClean
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 5, .i64Const 15, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
         .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .i32Const scratchNextLvl ] ++
       [ .call fnIdxTmWallOf, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
         .i32Const scratchNextLvl, .i64Load 0, .localGet 5, .call 2, .i64Const 0, .i64Ne,
         .ifElse (.val .i64) [ .i64Const 2 ] [ .i64Const 1 ] ]) = _
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreCall) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxTmWallOf] _ _
      (modOkCallI64_6i32 hReady.2.2.2.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length rootIdx sigPtr numSig scratchNextLvl [] ls0 mem m1 1 ⟨_, Or.inl hWEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 m1 (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 m1)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ (ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchNextLvl wBits [] ls0 m1 (ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl)) (by rw [Nat.add_zero]; exact hLdW))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call 2] _ _
      (modOkCallI64_2i64 hReady.2.2.2.2.2.2.1 hReady.1 rfl rfl fuel1 wBits itemWallBits [] ls0 m1 m1 (cond ok 1 0) ⟨_, hWallLeCall⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Ne] _ _ (execI64Ne mod (fuel1 + 1) (cond ok 1 0) 0 [] ls0 m1 (by cases ok <;> exact ltU64 _ rfl) u64ModPos)) ?_; dsimp only
    have hNe : (!(natEq (cond ok 1 0) 0)) = ok := by cases ok <;> rfl
    rw [hNe]
    exact execIfElseBoolNormalValI64 mod (fuel1 + 1) ok [] ls0 m1 [.i64Const 2] [.i64Const 1] 2 1
      (fun _ => execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))
      (fun _ => execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))

/-- Universal refinement of `tm_is_closed` (`fnIdx 27`) directly to `XingDesc.isClosedAt`. -/
theorem execTmIsClosedBody (mod : WModule) (fuel tmPtr rootIdx bound : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hReady : TmGateCallsReady mod)
    (hWf : tmDagWf maxLevelNodes tms = true)
    (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hBound : bound < u64Mod)
    (hPages : 1 ≤ mem.pages)
    (hFuel : tms.length + 2 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchTmAux ∧
      match tmMinBoundPrefix tms tms.length with
      | some _ =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i64 bound] ++ fnTmIsClosed.locals.map wValDefault, mem := mem }
            wasmTmIsClosedBody =
          .normal { stack := [.i64 (cond (isClosedAt bound (decodeTm lvls tms rootIdx)) 2 1)], locals := lsOut, mem := memOut }
      | none =>
        execInstrs mod fuel
            { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i64 bound] ++ fnTmIsClosed.locals.map wValDefault, mem := mem }
            wasmTmIsClosedBody =
          .ret { stack := [.i64 0], locals := lsOut, mem := memOut } := by
  have ⟨hLenLe, _⟩ := tmDagWfLen hWf
  have hLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hRoot32 : rootIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hRoot hLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hTmPtr32 : tmPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right tmPtr _) hTmEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  have hSA32 : scratchTmAux < u32Mod := ltU32OfLePage (natBleTrueIff 54400 65536 |>.mp rfl)
  have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 2 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 2 tms.length) hFuel))).symm⟩
  have hF1Val : tms.length + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  let ls0 : List WVal := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i64 bound] ++ fnTmIsClosed.locals.map wValDefault
  obtain ⟨_, hValT, _⟩ := execValidateTmDagBodyOk mod fuel1 tmPtr maxLevelNodes tms hLenLe (Nat.le_refl _) hTmEnd hF1Val mem hDag
  have hHeadOk : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .localGet 1, .i32Const maxLevelNodes, .call fnIdxValidateTmDag, .i64Eqz,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 2, .localGet 1, .i32GeU,
        .ifElse .empty [ .i64Const 0, .ret ] [] ] = .normal { stack := [], locals := ls0, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxLevelNodes] _ _ (execI32Const mod (fuel1 + 1) maxLevelNodes _ (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
      (modOkCallI64_3i32 hReady.2.2.2.2.2.2.2.2.1 hReady.2.2.1 rfl rfl fuel1 tmPtr tms.length maxLevelNodes [] ls0 mem mem 1 ⟨_, Or.inl (hValT hWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hLen32)) ?_; dsimp only
    rw [natBleFalseOfGt hRoot]
    exact execGuardRetZero mod (fuel1 + 1) false [] ls0 mem
  obtain ⟨lsInit, hSet4, _⟩ := listSetSomeOfLt ls0 4 (.i32 0) (natBltTrueIff.mp rfl : 4 < 14)
  have hLInit : lsInit.length = 14 := (listSetLength _ _ _ _ hSet4).trans rfl
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchTmAux ∧
    (∃ acc, tmMinBoundPrefix tms i = some acc ∧ memHasU64List m scratchTmAux acc) ∧
    ls.length = 14 ∧
    listGetOpt ls 0 = some (.i32 tmPtr) ∧
    listGetOpt ls 1 = some (.i32 tms.length) ∧
    listGetOpt ls 2 = some (.i32 rootIdx) ∧
    listGetOpt ls 3 = some (.i64 bound)
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut mOut, mOut.pages = mem.pages ∧ memPreservesRange mem mOut 0 scratchTmAux ∧
      match tmMinBoundPrefix tms tms.length with
      | some acc =>
        r = .normal { stack := [], locals := lsOut, mem := mOut } ∧
        listGetOpt lsOut 2 = some (.i32 rootIdx) ∧
        listGetOpt lsOut 3 = some (.i64 bound) ∧
        memHasU64List mOut scratchTmAux acc
      | none =>
        r = .ret { stack := [.i64 0], locals := lsOut, mem := mOut }
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, memPreservesRangeRefl mem 0 scratchTmAux, ⟨[], rfl, (fun _ _ h => by cases h)⟩, hLInit,
     (listGetOptSetNe _ _ 4 0 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 1 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 2 _ hSet4 (by decide)).trans rfl,
     (listGetOptSetNe _ _ 4 3 _ hSet4 (by decide)).trans rfl⟩
  have hLoop : Done (execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } (wasmForLoop 4 1 wasmTmIsClosedStep)) := by
    apply execWasmForLoopDone mod 4 1 tms.length (fuel1 + 1) wasmTmIsClosedStep Inv Done 0 hLen32
      (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.le_succ _) hFuel) ls0 lsInit mem hSet4 hInv0.2.2.2.2.2.1 hInv0
    · intro ls m hI
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
      refine ⟨ls, m, hI.1, hI.2.1, ?_⟩
      rw [hPfx]; exact ⟨rfl, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2, hMemAcc⟩
    · intro f i ls m hi _ hI hGetI hGetLim
      obtain ⟨acc, hPfx, hMemAcc⟩ := hI.2.2.1
      have hAccLen := tmMinBoundPrefixLen tms i acc (Nat.le_of_lt hi) hPfx
      obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
      have hNWf := tmDagWfNode hWf hGn
      have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
      have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
      have hI32Le : i * 32 + 32 ≤ tms.length * 32 := by
        have h1 : (i + 1) * 32 ≤ tms.length * 32 := Nat.mul_le_mul_right 32 hi; rw [Nat.succ_mul] at h1; exact h1
      have hI32_32 : i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hI32Le)
          (Nat.le_trans (Nat.le_add_left _ tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have hAddr32 : tmPtr + i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 32) tmPtr)
          (Nat.le_trans (Nat.add_assoc tmPtr (i * 32) 32 ▸ Nat.add_le_add_left hI32Le tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have hDagM := memHasTmDagPreserved hI.2.1 (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 54400 |>.mp rfl)) hDag
      have ⟨hLdT, hLdA, hLdB, hLdC⟩ := hDagM i n hGn
      have hTLt : n.tag < u64Mod := loadU64LELt hLdT
      have hALt : n.a < u64Mod := loadU64LELt hLdA
      have hL := hI.2.2.2.1
      have hG0 := hI.2.2.2.2.1
      have hG1 := hI.2.2.2.2.2.1
      have hG2 := hI.2.2.2.2.2.2.1
      have hG3 := hI.2.2.2.2.2.2.2
      obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls 5 (.i32 (tmPtr + i * 32)) (hL ▸ (natBltTrueIff.mp rfl : 5 < 14))
      have hL5 := (listSetLength _ _ _ _ hSet5).trans hL
      obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 n.tag) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 14))
      have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
      obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 n.a) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 14))
      have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
      obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i32 (n.a % u32Mod)) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 14))
      have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
      obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 (n.b % u32Mod)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 14))
      have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls9 10 (.i32 (n.c % u32Mod)) (hL9 ▸ (natBltTrueIff.mp rfl : 10 < 14))
      have hL10 := (listSetLength _ _ _ _ hSet10).trans hL9
      obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls10 13 (.i64 0) (hL10 ▸ (natBltTrueIff.mp rfl : 13 < 14))
      have hL13 := (listSetLength _ _ _ _ hSet13).trans hL10
      have hPre13 : ∀ k, k < 5 → listGetOpt ls13 k = listGetOpt ls k := fun k hk =>
        (listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 10 k _ hSet10 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        ((listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
        (listGetOptSetNe _ _ 5 k _ hSet5 (Nat.ne_of_lt hk)))))))
      have hG6_13 : listGetOpt ls13 6 = some (.i64 n.tag) :=
        (listGetOptSetNe _ _ 13 6 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 10 6 _ hSet10 (by decide)).trans
        ((listGetOptSetNe _ _ 9 6 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans
        ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)))))
      have hG7_13 : listGetOpt ls13 7 = some (.i64 n.a) :=
        (listGetOptSetNe _ _ 13 7 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans
        ((listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7))))
      have hG8_13 : listGetOpt ls13 8 = some (.i32 (n.a % u32Mod)) :=
        (listGetOptSetNe _ _ 13 8 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 10 8 _ hSet10 (by decide)).trans
        ((listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)))
      have hG9_13 : listGetOpt ls13 9 = some (.i32 (n.b % u32Mod)) :=
        (listGetOptSetNe _ _ 13 9 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9))
      have hG10_13 : listGetOpt ls13 10 = some (.i32 (n.c % u32Mod)) :=
        (listGetOptSetNe _ _ 13 10 _ hSet13 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10)
      have hG13_13 : listGetOpt ls13 13 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet13
      have hHeadStep : execInstrs mod f { stack := [], locals := ls, mem := m }
          (wasmIdxAddr 0 4 tmNodeSize ++
           [ .localTee 5, .i64Load 0, .localSet 6,
             .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
             .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9,
             .localGet 5, .i64Load 24, .i32WrapI64, .localSet 10,
             .i64Const 0, .localSet 13 ]) = .normal { stack := [], locals := ls13, mem := m } := by
        refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 4 tmNodeSize) _ _
          (execIdxAddr mod f 0 4 tmNodeSize tmPtr i [] ls m hG0 hGetI hTmPtr32 hI32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)) hI32_32 hAddr32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 5] _ _ (execLocalTee mod f 5 _ [] ls ls5 m hSet5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (tmPtr + i * 32) n.tag [] ls5 m hAddr32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 6] _ _ (execLocalSet mod f 6 _ [] ls5 ls6 m hSet6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (tmPtr + i * 32) n.a [] ls6 m hAddr32 hLdA)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 7] _ _ (execLocalTee mod f 7 _ [] ls6 ls7 m hSet7)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls7 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 8] _ _ (execLocalSet mod f 8 _ [] ls7 ls8 m hSet8)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (tmPtr + i * 32) n.b [] ls8 m hAddr32 hLdB)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls8 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 9] _ _ (execLocalSet mod f 9 _ [] ls8 ls9 m hSet9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ ((listGetOptSetNe _ _ 9 5 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5))))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 24] _ _ (execI64Load mod f 24 (tmPtr + i * 32) n.c [] ls9 m hAddr32 hLdC)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.c [] ls9 m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet 10] _ _ (execLocalSet mod f 10 _ [] ls9 ls10 m hSet10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
        exact execLocalSet mod f 13 _ [] ls10 ls13 m hSet13
      have hSkip0 : ∀ (lsC : List WVal) (tb : List WInstr),
          listGetOpt lsC 6 = some (.i64 n.tag) → natEq n.tag 0 = false →
          execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 6, .i64Eqz, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsC, mem := m } := fun lsC tb hG6 hNe => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eqz] _ _ (execI64Eqz mod f n.tag [] lsC m hTLt)) ?_; dsimp only
        rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
      have hSkipK : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 6 = some (.i64 n.tag) → natEq n.tag kTag = false →
          execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 6, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG6 hNe => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
        rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
      have hTakeK : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
          kTag < u64Mod → listGetOpt lsC 6 = some (.i64 n.tag) → natEq n.tag kTag = true →
          execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
          execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 6, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
          .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG6 hEq hTb => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
        rw [hEq]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
      let is458 : Bool := natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 8
      have hEval458 : ∀ (lsC : List WVal), listGetOpt lsC 6 = some (.i64 n.tag) →
          execInstrs mod f { stack := [], locals := lsC, mem := m }
            [.localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or] =
          .normal { stack := [.i32 (cond is458 1 0)], locals := lsC, mem := m } := fun lsC hG6 => by
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 4] _ _ (execI64Const mod f 4 _ (ltU64 4 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 4 [] lsC m hTLt (ltU64 4 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 5] _ _ (execI64Const mod f 5 _ (ltU64 5 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 5 _ lsC m hTLt (ltU64 5 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (natEq n.tag 4) (natEq n.tag 5) [] lsC m)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 8] _ _ (execI64Const mod f 8 _ (ltU64 8 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 8 _ lsC m hTLt (ltU64 8 rfl))) ?_; dsimp only
        exact execI32OrBool mod f (natEq n.tag 4 || natEq n.tag 5) (natEq n.tag 8) [] lsC m
      have hLoadAux : ∀ (idx : Nat) (hIdx : idx < i),
          ∃ d, listGetOpt acc idx = some d ∧ d < u64Mod ∧ idx < u32Mod ∧ idx * 8 < u32Mod ∧
            scratchTmAux + idx * 8 < u32Mod ∧ loadU64LE m (scratchTmAux + idx * 8) = some d := fun idx hIdx => by
        obtain ⟨d, hGd⟩ := listGetOptSomeOfLt acc idx (hAccLen.symm ▸ hIdx)
        have hLd := hMemAcc idx d hGd
        have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
        have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
          have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128; rw [Nat.succ_mul] at h1; exact h1
        exact ⟨d, hGd, loadU64LELt hLd,
          ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
          ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl)),
          hLd⟩
      have hPredLt : ∀ x, x < u64Mod → natPred x < u64Mod := fun x hx => by
        cases x with | zero => exact u64ModPos | succ k => exact Nat.lt_trans (Nat.lt_succ_self k) hx
      have hFinishD : ∀ (dVal : Nat) (lsMid : List WVal),
          tmMinBoundStep n acc = some dVal → dVal < u64Mod →
          lsMid.length = 14 → (∀ k, k < 5 → listGetOpt lsMid k = listGetOpt ls k) →
          listGetOpt lsMid 13 = some (.i64 dVal) →
          execInstrs mod f { stack := [], locals := ls13, mem := m }
            [ .localGet 6, .i64Eqz, .ifElse .empty [ .localGet 7, .i64Const u64MaxVal, .i64Eq, .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 7, .i64Const 1, .i64Add, .localSet 13 ] [],
              .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or,
              .ifElse .empty (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++ wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++ wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ]) [],
              .localGet 6, .i64Const 6, .i64Eq,
              .ifElse .empty (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++ wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ]) [],
              .localGet 6, .i64Const 7, .i64Eq,
              .ifElse .empty (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++ wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 11 ] ++ wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0, .localSet 12 ] ++ wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ]) [] ] =
            .normal { stack := [], locals := lsMid, mem := m } →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmIsClosedStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 4 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 4 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := by
        intro dVal lsMid hStepEq hDLt hLMid hPreMid hG13M hDispEx
        have hI8Le : i * 8 + 8 ≤ 1024 := by
          have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128; rw [Nat.succ_mul] at h1; exact h1
        have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
        have hAddrI32 : scratchTmAux + i * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl))
        have hStoreBnd : scratchTmAux + i * 8 + 8 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_assoc scratchTmAux (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl)
        obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hStoreBnd
        obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 4 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 4 < 14))
        refine ⟨lsMid, m', ?_, (hPreMid 4 (natBltTrueIff.mp rfl)).trans hGetI,
          (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
        · unfold wasmTmIsClosedStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 4 tmNodeSize ++
              [ .localTee 5, .i64Load 0, .localSet 6,
                .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
                .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9,
                .localGet 5, .i64Load 24, .i32WrapI64, .localSet 10,
                .i64Const 0, .localSet 13 ]) ++
             ([ .localGet 6, .i64Eqz, .ifElse .empty _ [],
                .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or, .ifElse .empty _ [],
                .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [],
                .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
              (wasmConstIdxAddr scratchTmAux 4 8 ++ [.localGet 13, .i64Store 0]))) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 4 8) _ _
            (execConstIdxAddr mod f scratchTmAux 4 8 i [] lsMid m ((hPreMid 4 (natBltTrueIff.mp rfl)).trans hGetI) hSA32 hI32 h8_32 hI8_32 hAddrI32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 13] _ _ (execLocalGet mod f 13 _ hG13M)) ?_; dsimp only
          exact execI64Store mod f 0 (scratchTmAux + i * 8) dVal [] lsMid m m' hAddrI32 hDLt hS'
        · have hPfxNext : tmMinBoundPrefix tms (i + 1) = some (acc ++ [dVal]) := by
            change (match tmMinBoundPrefix tms i with
              | none => none
              | some a =>
                (match listGetOpt tms i with
                 | none => some a
                 | some m => match tmMinBoundStep m a with | none => none | some d => some (a ++ [d]))) = _
            rw [hPfx, hGn]; dsimp only; rw [hStepEq]
          refine ⟨hPg'.trans hI.1,
            memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchTmAux _))),
            ⟨acc ++ [dVal], hPfxNext, ?_⟩, (listSetLength _ _ _ _ hSetNext).trans hLMid,
            (listGetOptSetNe _ _ 4 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hG0),
            (listGetOptSetNe _ _ 4 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hG1),
            (listGetOptSetNe _ _ 4 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hG2),
            (listGetOptSetNe _ _ 4 3 _ hSetNext (by decide)).trans ((hPreMid 3 (natBltTrueIff.mp rfl)).trans hG3)⟩
          intro j w hGj
          have hJLt := listGetOptLtLen _ j w hGj; rw [listLengthAppend, hAccLen] at hJLt
          cases Nat.lt_or_ge j i with
          | inl hLt =>
            rw [listGetOptAppendLeft acc [dVal] j (hAccLen.symm ▸ hLt)] at hGj
            have hDisjJ : scratchTmAux + j * 8 + 8 ≤ scratchTmAux + i * 8 := by
              have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
              rw [Nat.succ_mul] at h1; rw [Nat.add_assoc scratchTmAux (j * 8) 8]; exact Nat.add_le_add_left h1 scratchTmAux
            rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]; exact hMemAcc j w hGj
          | inr hGe =>
            have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hJLt) hGe
            subst hEq; rw [← hAccLen, listGetOptAppendSelf acc dVal] at hGj
            have hW := Option.some.inj hGj; rw [← hW, loadU64LEStoreU64LESelf hS', i64MaskId hDLt]
      have hSkipAllD : natEq n.tag 0 = false → is458 = false → natEq n.tag 6 = false → natEq n.tag 7 = false →
          tmMinBoundStep n acc = some 0 →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmIsClosedStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 4 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 4 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := fun h0 h458 h6 h7 hS0 => by
        refine hFinishD 0 ls13 hS0 u64ModPos hL13 hPre13 hG13_13 ?_
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++
           (([ .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip0 ls13 _ hG6_13 h0)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval458 ls13 hG6_13))
            (by rw [h458]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkipK 6 ls13 _ (ltU64 6 rfl) hG6_13 h6)) ?_; dsimp only
        exact hSkipK 7 ls13 _ (ltU64 7 rfl) hG6_13 h7
      have hBin458 : natEq n.tag 0 = false → is458 = true → natEq n.tag 6 = false → natEq n.tag 7 = false →
          n.a < i → n.b < i →
          (∀ da db, listGetOpt acc n.a = some da → listGetOpt acc n.b = some db → tmMinBoundStep n acc = some (xMax da (natPred db))) →
          ∃ ls' m', execInstrs mod f { stack := [], locals := ls, mem := m } wasmTmIsClosedStep =
              .normal { stack := [], locals := ls', mem := m' } ∧
            listGetOpt ls' 4 = some (.i32 i) ∧ listGetOpt ls' 1 = some (.i32 tms.length) ∧
            ∃ lsNext, listSet ls' 4 (.i32 (i + 1)) = some lsNext ∧ Inv (i + 1) lsNext m' := fun h0 h458 h6 h7 hAi hBi hStepEq => by
        obtain ⟨da, hGda, hDaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a hAi
        obtain ⟨db, hGdb, hDbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b hBi
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls13 11 (.i64 da) (hL13 ▸ (natBltTrueIff.mp rfl : 11 < 14))
        have hL11 := (listSetLength _ _ _ _ hSet11).trans hL13
        obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 db) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
        obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls12 12 (.i64 (natPred db)) (hL12 ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12' := (listSetLength _ _ _ _ hSet12').trans hL12
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls12' 13 (.i64 (xMax da (natPred db))) (hL12' ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL12'
        have hG6' : listGetOpt ls13' 6 = some (.i64 n.tag) :=
          (listGetOptSetNe _ _ 13 6 _ hSet13' (by decide)).trans ((listGetOptSetNe _ _ 12 6 _ hSet12' (by decide)).trans
          ((listGetOptSetNe _ _ 12 6 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 6 _ hSet11 (by decide)).trans hG6_13)))
        have hArm : execInstrs mod f { stack := [], locals := ls13, mem := m }
            (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
             wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
             wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 8 8) _ _
            (execConstIdxAddr mod f scratchTmAux 8 8 n.a [] ls13 m (hModA ▸ hG8_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) da [] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls13 ls11 m hSet11)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 9 8) _ _
            (execConstIdxAddr mod f scratchTmAux 9 8 n.b [] ls11 m ((listGetOptSetNe _ _ 11 9 _ hSet11 (by decide)).trans (hModB ▸ hG9_13)) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) db [] ls11 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmPredU64 12) _ _ (execPredU64 mod f 12 db [] ls12 m (listGetOptSetSelf _ _ _ _ hSet12) hDbLt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls12 ls12' m hSet12')) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 11 12) _ _
            (execMaxU64 mod f 11 12 da (natPred db) [] ls12' m hDaLt (hPredLt db hDbLt)
              ((listGetOptSetNe _ _ 12 11 _ hSet12' (by decide)).trans ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)))
              (listGetOptSetSelf _ _ _ _ hSet12'))) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls12' ls13' m hSet13'
        refine hFinishD (xMax da (natPred db)) ls13' (hStepEq da db hGda hGdb) (xMaxLt hDaLt (hPredLt db hDbLt)) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
             ((listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk)))))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++
           (([ .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip0 ls13 _ hG6_13 h0)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval458 ls13 hG6_13))
            (by rw [h458]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] ls13 m .empty _ [] (by decide), hArm]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkipK 6 ls13' _ (ltU64 6 rfl) hG6' h6)) ?_; dsimp only
        exact hSkipK 7 ls13' _ (ltU64 7 rfl) hG6' h7
      match hT : n.tag with
      | 1 => exact Or.inl (hSkipAllD (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmMinBoundStep; rw [hT]; rfl))
      | 2 => exact Or.inl (hSkipAllD (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmMinBoundStep; rw [hT]; rfl))
      | 3 => exact Or.inl (hSkipAllD (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmMinBoundStep; rw [hT]; rfl))
      | 9 => exact Or.inl (hSkipAllD (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmMinBoundStep; rw [hT]; rfl))
      | 10 => exact Or.inl (hSkipAllD (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmMinBoundStep; rw [hT]; rfl))
      | 4 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin458 (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun da db hGa hGb => by unfold tmMinBoundStep; rw [hT, hGa, hGb]; rfl))
      | 5 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin458 (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun da db hGa hGb => by unfold tmMinBoundStep; rw [hT, hGa, hGb]; rfl))
      | 8 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        exact Or.inl (hBin458 (by rw [hT]; rfl) (by dsimp only [is458]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl)
          (natBltTrueIff.mp ha) (natBltTrueIff.mp hb) (fun da db hGa hGb => by unfold tmMinBoundStep; rw [hT, hGa, hGb]; rfl))
      | 0 =>
        have hPre0 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            [.localGet 7, .i64Const u64MaxVal, .i64Eq] =
            .normal { stack := [.i32 (cond (natEq n.a u64MaxVal) 1 0)], locals := ls13, mem := m } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const u64MaxVal] _ _ (execI64Const mod f u64MaxVal _ u64MaxValLt)) ?_; dsimp only
          exact execI64Eq mod f n.a u64MaxVal [] ls13 m hALt u64MaxValLt
        cases hOv : natEq n.a u64MaxVal with
        | true =>
          have hAEq : n.a = u64MaxVal := natEqSound hOv
          have hNoneAll : tmMinBoundPrefix tms tms.length = none := by
            apply tmMinBoundPrefixNoneMono tms (i + 1) tms.length hi
            change (match tmMinBoundPrefix tms i with
              | none => none
              | some a =>
                (match listGetOpt tms i with
                 | none => some a
                 | some m => match tmMinBoundStep m a with | none => none | some d => some (a ++ [d]))) = none
            rw [hPfx, hGn]; dsimp only
            have hSN : tmMinBoundStep n acc = none := by
              unfold tmMinBoundStep; rw [hT, hAEq, natBltFalseOfLe (Nat.le_refl u64MaxVal)]; rfl
            rw [hSN]
          refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls13, mem := m }, ?_, ⟨ls13, m, hI.1, hI.2.1, by rw [hNoneAll]⟩⟩)
          unfold wasmTmIsClosedStep
          change execInstrs mod f { stack := [], locals := ls, mem := m }
            ((wasmIdxAddr 0 4 tmNodeSize ++
              [ .localTee 5, .i64Load 0, .localSet 6,
                .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
                .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9,
                .localGet 5, .i64Load 24, .i32WrapI64, .localSet 10,
                .i64Const 0, .localSet 13 ]) ++
             ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++ _)) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadStep) ?_; dsimp only
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eqz] _ _ (execI64Eqz mod f n.tag [] ls13 m hTLt)) ?_; dsimp only
          rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls13, mem := m } _ = _
          rw [execIfElseTrue mod f 1 [] ls13 m .empty _ [] (by decide)]
          have hArmRet : execInstrs mod f { stack := [], locals := ls13, mem := m }
              [ .localGet 7, .i64Const u64MaxVal, .i64Eq, .ifElse .empty [ .i64Const 0, .ret ] [],
                .localGet 7, .i64Const 1, .i64Add, .localSet 13 ] =
              .ret { stack := [.i64 0], locals := ls13, mem := m } := by
            change execInstrs mod f { stack := [], locals := ls13, mem := m }
              (([ .localGet 7, .i64Const u64MaxVal, .i64Eq ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
            apply execInstrsAppendRet
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre0) ?_; dsimp only
            rw [hOv]; exact execGuardRetZero mod f true [] ls13 m
          rw [hArmRet]; rfl
        | false =>
          have hALtMax : n.a < u64MaxVal := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hALt) (natEqFalseIff.mp hOv)
          have hA1Lt : n.a + 1 < u64Mod := Nat.succ_lt_succ hALtMax
          obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls13 13 (.i64 (n.a + 1)) (hL13 ▸ (natBltTrueIff.mp rfl : 13 < 14))
          have hL13' := (listSetLength _ _ _ _ hSet13').trans hL13
          have hG6' : listGetOpt ls13' 6 = some (.i64 n.tag) := (listGetOptSetNe _ _ 13 6 _ hSet13' (by decide)).trans hG6_13
          have hArm0 : execInstrs mod f { stack := [], locals := ls13, mem := m }
              [ .localGet 7, .i64Const u64MaxVal, .i64Eq, .ifElse .empty [ .i64Const 0, .ret ] [],
                .localGet 7, .i64Const 1, .i64Add, .localSet 13 ] =
              .normal { stack := [], locals := ls13', mem := m } := by
            change execInstrs mod f { stack := [], locals := ls13, mem := m }
              ([ .localGet 7, .i64Const u64MaxVal, .i64Eq ] ++
               [ .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 7, .i64Const 1, .i64Add, .localSet 13 ]) = _
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hPre0) ?_; dsimp only
            rw [hOv]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod f false [] ls13 m)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_13)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f n.a 1 [] ls13 m hALt (ltU64 1 rfl) hA1Lt)) ?_; dsimp only
            exact execLocalSet mod f 13 _ [] ls13 ls13' m hSet13'
          refine Or.inl (hFinishD (n.a + 1) ls13' (by unfold tmMinBoundStep; rw [hT, natBltTrueOfLt hALtMax]; rfl) hA1Lt hL13'
            (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))
            (listGetOptSetSelf _ _ _ _ hSet13') ?_)
          change execInstrs mod f { stack := [], locals := ls13, mem := m }
            ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++
             (([ .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
              ([ .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [] ] ++
               [ .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ]))) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _
            (by refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_13)) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ [.i64Eqz] _ _ (execI64Eqz mod f n.tag [] ls13 m hTLt)) ?_; dsimp only
                rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls13, mem := m } _ = _
                rw [execIfElseTrue mod f 1 [] ls13 m .empty _ [] (by decide), hArm0]; rfl)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _
            (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval458 ls13' hG6'))
              (by rw [show is458 = false by dsimp only [is458]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13' m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkipK 6 ls13' _ (ltU64 6 rfl) hG6' (by rw [hT]; rfl))) ?_; dsimp only
          exact hSkipK 7 ls13' _ (ltU64 7 rfl) hG6' (by rw [hT]; rfl)
      | 6 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
        obtain ⟨da, hGda, hDaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a (natBltTrueIff.mp ha)
        obtain ⟨db, hGdb, hDbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b (natBltTrueIff.mp hb)
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls13 11 (.i64 da) (hL13 ▸ (natBltTrueIff.mp rfl : 11 < 14))
        have hL11 := (listSetLength _ _ _ _ hSet11).trans hL13
        obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 db) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls12 13 (.i64 (xMax da db)) (hL12 ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL12
        have hG6' : listGetOpt ls13' 6 = some (.i64 n.tag) :=
          (listGetOptSetNe _ _ 13 6 _ hSet13' (by decide)).trans ((listGetOptSetNe _ _ 12 6 _ hSet12 (by decide)).trans
          ((listGetOptSetNe _ _ 11 6 _ hSet11 (by decide)).trans hG6_13))
        have hArm6 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
             wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
             wasmMaxU64 11 12 ++ [ .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 8 8) _ _
            (execConstIdxAddr mod f scratchTmAux 8 8 n.a [] ls13 m (hModA ▸ hG8_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) da [] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls13 ls11 m hSet11)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 9 8) _ _
            (execConstIdxAddr mod f scratchTmAux 9 8 n.b [] ls11 m ((listGetOptSetNe _ _ 11 9 _ hSet11 (by decide)).trans (hModB ▸ hG9_13)) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) db [] ls11 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 11 12) _ _
            (execMaxU64 mod f 11 12 da db [] ls12 m hDaLt hDbLt
              ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11))
              (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls12 ls13' m hSet13'
        refine Or.inl (hFinishD (xMax da db) ls13' (by unfold tmMinBoundStep; rw [hT, hGda, hGdb]; rfl) (xMaxLt hDaLt hDbLt) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
             ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk))))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_)
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++
           (([ .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip0 ls13 _ hG6_13 (by rw [hT]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval458 ls13 hG6_13))
            (by rw [show is458 = false by dsimp only [is458]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hTakeK 6 ls13 ls13' _ (ltU64 6 rfl) hG6_13 (by rw [hT]; rfl) hArm6)) ?_; dsimp only
        exact hSkipK 7 ls13' _ (ltU64 7 rfl) hG6' (by rw [hT]; rfl)
      | 7 =>
        unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨hab, hc⟩ := andTrueIff.mp hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hab
        obtain ⟨da, hGda, hDaLt, hA32, hA8, hAddrA, hLdA⟩ := hLoadAux n.a (natBltTrueIff.mp ha)
        obtain ⟨db, hGdb, hDbLt, hB32, hB8, hAddrB, hLdB⟩ := hLoadAux n.b (natBltTrueIff.mp hb)
        obtain ⟨dc, hGdc, hDcLt, hC32, hC8, hAddrC, hLdC⟩ := hLoadAux n.c (natBltTrueIff.mp hc)
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
        have hModC : n.c % u32Mod = n.c := natModEqOfLt hC32
        obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls13 11 (.i64 da) (hL13 ▸ (natBltTrueIff.mp rfl : 11 < 14))
        have hL11 := (listSetLength _ _ _ _ hSet11).trans hL13
        obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 db) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
        obtain ⟨ls11', hSet11', _⟩ := listSetSomeOfLt ls12 11 (.i64 (xMax da db)) (hL12 ▸ (natBltTrueIff.mp rfl : 11 < 14))
        have hL11' := (listSetLength _ _ _ _ hSet11').trans hL12
        obtain ⟨ls12', hSet12', _⟩ := listSetSomeOfLt ls11' 12 (.i64 dc) (hL11' ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12' := (listSetLength _ _ _ _ hSet12').trans hL11'
        obtain ⟨ls12'', hSet12'', _⟩ := listSetSomeOfLt ls12' 12 (.i64 (natPred dc)) (hL12' ▸ (natBltTrueIff.mp rfl : 12 < 14))
        have hL12'' := (listSetLength _ _ _ _ hSet12'').trans hL12'
        obtain ⟨ls13', hSet13', _⟩ := listSetSomeOfLt ls12'' 13 (.i64 (xMax (xMax da db) (natPred dc))) (hL12'' ▸ (natBltTrueIff.mp rfl : 13 < 14))
        have hL13' := (listSetLength _ _ _ _ hSet13').trans hL12''
        have hArm7 : execInstrs mod f { stack := [], locals := ls13, mem := m }
            (wasmConstIdxAddr scratchTmAux 8 8 ++ [ .i64Load 0, .localSet 11 ] ++
             wasmConstIdxAddr scratchTmAux 9 8 ++ [ .i64Load 0, .localSet 12 ] ++
             wasmMaxU64 11 12 ++ [ .localSet 11 ] ++
             wasmConstIdxAddr scratchTmAux 10 8 ++ [ .i64Load 0, .localSet 12 ] ++
             wasmPredU64 12 ++ [ .localSet 12 ] ++ wasmMaxU64 11 12 ++ [ .localSet 13 ]) =
            .normal { stack := [], locals := ls13', mem := m } := by
          rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc,
              listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc,
              listAppendAssoc, listAppendAssoc]
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 8 8) _ _
            (execConstIdxAddr mod f scratchTmAux 8 8 n.a [] ls13 m (hModA ▸ hG8_13) hSA32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.a * 8) da [] ls13 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls13 ls11 m hSet11)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 9 8) _ _
            (execConstIdxAddr mod f scratchTmAux 9 8 n.b [] ls11 m ((listGetOptSetNe _ _ 11 9 _ hSet11 (by decide)).trans (hModB ▸ hG9_13)) hSA32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.b * 8) db [] ls11 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 11 12) _ _
            (execMaxU64 mod f 11 12 da db [] ls12 m hDaLt hDbLt
              ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11))
              (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 11] _ _ (execLocalSet mod f 11 _ [] ls12 ls11' m hSet11')) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux 10 8) _ _
            (execConstIdxAddr mod f scratchTmAux 10 8 n.c [] ls11' m
              ((listGetOptSetNe _ _ 11 10 _ hSet11' (by decide)).trans ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (hModC ▸ hG10_13))))
              hSA32 hC32 h8_32 hC8 hAddrC)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux + n.c * 8) dc [] ls11' m hAddrC (by rw [Nat.add_zero]; exact hLdC))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11' ls12' m hSet12')) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmPredU64 12) _ _ (execPredU64 mod f 12 dc [] ls12' m (listGetOptSetSelf _ _ _ _ hSet12') hDcLt)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls12' ls12'' m hSet12'')) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ (wasmMaxU64 11 12) _ _
            (execMaxU64 mod f 11 12 (xMax da db) (natPred dc) [] ls12'' m (xMaxLt hDaLt hDbLt) (hPredLt dc hDcLt)
              ((listGetOptSetNe _ _ 12 11 _ hSet12'' (by decide)).trans ((listGetOptSetNe _ _ 12 11 _ hSet12' (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11')))
              (listGetOptSetSelf _ _ _ _ hSet12''))) ?_; dsimp only
          exact execLocalSet mod f 13 _ [] ls12'' ls13' m hSet13'
        refine Or.inl (hFinishD (xMax (xMax da db) (natPred dc)) ls13' (by unfold tmMinBoundStep; rw [hT, hGda, hGdb, hGdc]; rfl)
          (xMaxLt (xMaxLt hDaLt hDbLt) (hPredLt dc hDcLt)) hL13'
          (fun k hk => (listGetOptSetNe _ _ 13 k _ hSet13' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
            ((listGetOptSetNe _ _ 12 k _ hSet12'' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
             ((listGetOptSetNe _ _ 12 k _ hSet12' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 11 k _ hSet11' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
               ((listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
                ((listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre13 k hk)))))))
          (listGetOptSetSelf _ _ _ _ hSet13') ?_)
        change execInstrs mod f { stack := [], locals := ls13, mem := m }
          ([ .localGet 6, .i64Eqz, .ifElse .empty _ [] ] ++
           (([ .localGet 6, .i64Const 4, .i64Eq, .localGet 6, .i64Const 5, .i64Eq, .i32Or, .localGet 6, .i64Const 8, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
            ([ .localGet 6, .i64Const 6, .i64Eq, .ifElse .empty _ [] ] ++
             [ .localGet 6, .i64Const 7, .i64Eq, .ifElse .empty _ [] ]))) = _
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip0 ls13 _ hG6_13 (by rw [hT]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _
          (Eq.trans (execInstrSeq mod f _ _ _ _ (hEval458 ls13 hG6_13))
            (by rw [show is458 = false by dsimp only [is458]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls13 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkipK 6 ls13 _ (ltU64 6 rfl) hG6_13 (by rw [hT]; rfl))) ?_; dsimp only
        exact hTakeK 7 ls13 ls13' _ (ltU64 7 rfl) hG6_13 (by rw [hT]; rfl) hArm7
      | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf
  obtain ⟨lsOut, mOut, hPgOut, hPOutLo, hDone⟩ := hLoop
  cases hRes : tmMinBoundPrefix tms tms.length with
  | none =>
    rw [hRes] at hDone
    refine ⟨lsOut, mOut, hPgOut, hPOutLo, ?_⟩
    unfold wasmTmIsClosedBody
    rw [listAppendAssoc, listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
    exact execInstrsAppendRet mod (fuel1 + 1) _ _ _ _ hDone
  | some acc =>
    rw [hRes] at hDone
    obtain ⟨hNorm, hG2Out, hG3Out, hMemAcc⟩ := hDone
    have hAccLen := tmMinBoundPrefixLen tms tms.length acc (Nat.le_refl _) hRes
    obtain ⟨dr, hGdr⟩ := listGetOptSomeOfLt acc rootIdx (hAccLen.symm ▸ hRoot)
    have ⟨hDrLt, hDrEq⟩ := tmMinBoundPrefixSound lvls maxLevelNodes tms hWf tms.length acc (Nat.le_refl _) hRes rootIdx dr hRoot hGdr
    have hRLt128 : rootIdx < 128 := Nat.lt_of_lt_of_le hRoot hLenLe
    have hR8Le : rootIdx * 8 + 8 ≤ 1024 := by
      have h1 : (rootIdx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
    have hR8_32 : rootIdx * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
    have hAddrR32 : scratchTmAux + rootIdx * 8 < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchTmAux) (natBleTrueIff 55424 65536 |>.mp rfl))
    have hClosedEq : Nat.ble dr bound = isClosedAt bound (decodeTm lvls tms rootIdx) := by
      cases hC : isClosedAt bound (decodeTm lvls tms rootIdx) with
      | true => exact natBleTrueOfLe (hDrEq.symm ▸ (isClosedAtIffMinBound _ _).mp hC)
      | false =>
        cases hB : Nat.ble dr bound with
        | false => rfl
        | true =>
          have hT := (isClosedAtIffMinBound (decodeTm lvls tms rootIdx) bound).mpr (hDrEq ▸ (natBleTrueIff dr bound).mp hB)
          rw [hC] at hT; exact Bool.noConfusion hT
    refine ⟨lsOut, mOut, hPgOut, hPOutLo, ?_⟩
    unfold wasmTmIsClosedBody
    rw [listAppendAssoc, listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadOk) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 4 1 wasmTmIsClosedStep) _ _ hNorm) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchTmAux 2 8) _ _
      (execConstIdxAddr mod (fuel1 + 1) scratchTmAux 2 8 rootIdx [] lsOut mOut hG2Out hSA32 hRoot32 h8_32 hR8_32 hAddrR32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchTmAux + rootIdx * 8) dr [] lsOut mOut hAddrR32 (by rw [Nat.add_zero]; exact hMemAcc rootIdx dr hGdr))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ hG3Out)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64LeU] _ _ (execI64LeU mod (fuel1 + 1) dr bound [] lsOut mOut hDrLt hBound)) ?_; dsimp only
    rw [hClosedEq]
    exact execIfElseBoolNormalValI64 mod (fuel1 + 1) (isClosedAt bound (decodeTm lvls tms rootIdx)) [] lsOut mOut [.i64Const 2] [.i64Const 1] 2 1
      (fun _ => execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))
      (fun _ => execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))

/-- Soundness of `tm_prescan_item` (`fnIdx 28`): whenever `tm_prescan_item` returns `2` on a valid DAG,
    the term satisfies `wallLe`, `isClosedAt 0`, `tmConstsLt numSig`, AND `wallItemAdmitSpec` (with exact `tmHasFix`). -/
theorem execTmPrescanItemBody (mod : WModule) (fuel tmPtr rootIdx sigPtr numSig flags : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (sig : DSig) (mem : WMem)
    (hReady : TmGateCallsReady mod)
    (hWf : tmDagWf maxLevelNodes tms = true)
    (hRoot : rootIdx < tms.length)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hSigLen : numSig ≤ maxSigItems)
    (hSigEnd : sigPtr + numSig * 8 ≤ xingCallerEnd)
    (hFlags : flags ≤ 127)
    (hBk : flags / 32 ≤ 2)
    (hPages : 1 ≤ mem.pages)
    (hFuel : tms.length + 4 ≤ fuel)
    (hDag : memHasTmDag mem tmPtr tms)
    (hSig : memHasSigWalls mem sigPtr sig numSig)
    (hWallAcc : ∃ acc, tmWallOfPrefix sig numSig tms tms.length = some acc)
    (hMinAcc : ∃ acc, tmMinBoundPrefix tms tms.length = some acc) :
    let itemW := bitAnd64 flags 15
    let role := bitAnd64 (flags / 16) 1
    let bk := flags / 32
    let t := decodeTm lvls tms rootIdx
    let wallOk := Dao.Core.WenSemantics.XingUnifiedMeta.wallLeBool (wallOfTm sig t) (wallMaskFromBits itemW)
    let closedOk := isClosedAt 0 t
    let admitOk := wallItemAdmitSpec itemW role bk (cond (tmHasFix t) 1 0)
    let expected := cond (wallOk && closedOk && admitOk) 2 1
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 flags] ++ fnTmPrescanItem.locals.map wValDefault, mem := mem }
          wasmTmPrescanBody =
        .normal { stack := [.i64 expected], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 flags] ++ fnTmPrescanItem.locals.map wValDefault, mem := mem }
          wasmTmPrescanBody =
        .ret { stack := [.i64 expected], locals := lsOut, mem := memOut }) ∧
      tmConstsLt numSig t = true := by
  have ⟨hLenLe, _⟩ := tmDagWfLen hWf
  have hLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hRoot32 : rootIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hRoot hLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hTmPtr32 : tmPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right tmPtr _) hTmEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  have hFlags64 : flags < u64Mod := ltU64 flags (natBltTrueOfLt (Nat.lt_of_le_of_lt hFlags (natBltTrueIff.mp rfl : 127 < 1024)))
  let itemW := bitAnd64 flags 15
  let role := bitAnd64 (flags / 16) 1
  let bk := flags / 32
  have hIW16 : itemW < 16 := bitAnd64_15_lt_16 flags
  have hIW64 : itemW < u64Mod := ltU64 itemW (natBltTrueOfLt (Nat.lt_trans hIW16 (natBltTrueIff.mp rfl : 16 < 1024)))
  have hRole64 : role < u64Mod := bitAnd64Lt (flags / 16) 1
  have hBk64 : bk < u64Mod := ltU64 bk (natBltTrueOfLt (Nat.lt_of_le_of_lt hBk (natBltTrueIff.mp rfl : 2 < 1024)))
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4 |>.mp rfl) (Nat.le_trans (Nat.le_add_left 4 tms.length) hFuel))).symm⟩
  have hF1 : tms.length + 3 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  have hF1Closed : tms.length + 2 ≤ fuel1 := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 2 3 |>.mp rfl) tms.length) hF1
  let ls0 : List WVal := [.i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 sigPtr, .i32 numSig, .i64 flags] ++ fnTmPrescanItem.locals.map wValDefault
  obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls0 6 (.i64 itemW) (natBltTrueIff.mp rfl : 6 < 17)
  have hL6 : ls6.length = 17 := (listSetLength _ _ _ _ hSet6).trans rfl
  obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 role) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 17))
  have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
  obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i64 bk) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 17))
  have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
  have hUnpack : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 5, .i64Const 15, .i64And, .localSet 6,
        .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
        .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU,
        .ifElse .empty [ .i64Const 0, .ret ] [] ] = .normal { stack := [], locals := ls8, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 127] _ _ (execI64Const mod (fuel1 + 1) 127 _ (ltU64 127 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64GtU] _ _ (execI64GtU mod (fuel1 + 1) flags 127 [] ls0 mem hFlags64 (ltU64 127 rfl))) ?_; dsimp only
    rw [natBltFalseOfLe hFlags]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 15] _ _ (execI64Const mod (fuel1 + 1) 15 _ (ltU64 15 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64And] _ _ (execI64And mod (fuel1 + 1) flags 15 [] ls0 mem hFlags64 (ltU64 15 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 6] _ _ (execLocalSet mod (fuel1 + 1) 6 _ [] ls0 ls6 mem hSet6)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 4] _ _ (execI64Const mod (fuel1 + 1) 4 _ (ltU64 4 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64ShrU] _ _ (execI64ShrU mod (fuel1 + 1) flags 4 [] ls6 mem hFlags64 (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64And] _ _ (execI64And mod (fuel1 + 1) (flags / 16) 1 [] ls6 mem (Nat.lt_of_le_of_lt (natDivLeSelf flags 16 (Nat.zero_lt_succ 15)) hFlags64) (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 7] _ _ (execLocalSet mod (fuel1 + 1) 7 _ [] ls6 ls7 mem hSet7)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 5] _ _ (execI64Const mod (fuel1 + 1) 5 _ (ltU64 5 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64ShrU] _ _ (execI64ShrU mod (fuel1 + 1) flags 5 [] ls7 mem hFlags64 (natBltTrueIff.mp rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 8] _ _ (execLocalTee mod (fuel1 + 1) 8 _ [] ls7 ls8 mem hSet8)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 2] _ _ (execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64GtU] _ _ (execI64GtU mod (fuel1 + 1) bk 2 [] ls8 mem hBk64 (ltU64 2 rfl))) ?_; dsimp only
    rw [natBltFalseOfLe hBk]
    exact execGuardRetZero mod (fuel1 + 1) false [] ls8 mem
  obtain ⟨wAcc, hWAcc⟩ := hWallAcc
  obtain ⟨dAcc, hDAcc⟩ := hMinAcc
  obtain ⟨_, m1, hPg1, hP1Lo, hWallRes⟩ :=
    execTmWallOkBody mod fuel1 tmPtr rootIdx sigPtr numSig itemW lvls tms sig mem
      hReady hWf hRoot hTmEnd hSigLen hSigEnd hIW16 hPages hF1 hDag hSig
  rw [hWAcc] at hWallRes
  obtain ⟨hWallEx, hConstsOk⟩ := hWallRes
  let t := decodeTm lvls tms rootIdx
  let wallOk := Dao.Core.WenSemantics.XingUnifiedMeta.wallLeBool (wallOfTm sig t) (wallMaskFromBits itemW)
  obtain ⟨ls9a, hSet9a, _⟩ := listSetSomeOfLt ls8 9 (.i64 (cond wallOk 2 1)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 17))
  have hL9a := (listSetLength _ _ _ _ hSet9a).trans hL8
  have hPre8 : ∀ k, k < 6 → listGetOpt ls8 k = listGetOpt ls0 k := fun k hk =>
    (listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
    ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
    (listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt hk)))
  have hAfterWall : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 5, .i64Const 15, .i64And, .localSet 6,
        .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
        .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
        .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne ] =
      .normal { stack := [.i32 (cond (!(natEq (cond wallOk 2 1) 2)) 1 0)], locals := ls9a, mem := m1 } := by
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      ([ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
         .localGet 5, .i64Const 15, .i64And, .localSet 6,
         .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
         .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
       [ .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
         .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne ]) = _
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hUnpack) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ (hPre8 0 (natBltTrueIff.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ (hPre8 1 (natBltTrueIff.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre8 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ (hPre8 3 (natBltTrueIff.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ (hPre8 4 (natBltTrueIff.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxTmWallOk] _ _
      (modOkCallI64_5i32_1i64 hReady.2.2.2.2.2.2.2.2.2.2.1 hReady.2.2.2.2.1 rfl rfl fuel1 tmPtr tms.length rootIdx sigPtr numSig itemW [] ls8 mem m1 (cond wallOk 2 1) ⟨_, Or.inl hWallEx⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 9] _ _ (execLocalTee mod (fuel1 + 1) 9 _ [] ls8 ls9a m1 hSet9a)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 2] _ _ (execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
    exact execI64Ne mod (fuel1 + 1) (cond wallOk 2 1) 2 [] ls9a m1 (by cases wallOk <;> exact ltU64 _ rfl) (ltU64 2 rfl)
  cases hWO : wallOk with
  | false =>
    refine ⟨ls9a, m1, hPg1, Or.inr ?_, hConstsOk⟩
    dsimp only; change execInstrs mod (fuel1 + 1) _ _ = .ret { stack := [.i64 (cond (wallOk && _ && _) 2 1)], locals := ls9a, mem := m1 }
    rw [hWO]; dsimp only [Bool.false_and, cond]
    unfold wasmTmPrescanBody
    rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
    apply execInstrsAppendRet
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (([ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 5, .i64Const 15, .i64And, .localSet 6,
          .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
          .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
          .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne ] ++ [.ifElse .empty [.localGet 9, .ret] []]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hAfterWall) ?_; dsimp only
    rw [hWO]; dsimp only [cond]
    change execInstrs mod (fuel1 + 1) { stack := [.i32 1], locals := ls9a, mem := m1 } _ = _
    rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls9a m1 .empty [.localGet 9, .ret] [] (by decide)]
    have hR9 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9a, mem := m1 } [.localGet 9, .ret] =
        .ret { stack := [.i64 1], locals := ls9a, mem := m1 } := by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 9] [.ret] _ (execLocalGet mod (fuel1 + 1) 9 _ (by rw [hWO] at hSet9a; exact listGetOptSetSelf _ _ _ _ hSet9a))) ?_; dsimp only
      rw [execInstrsSingleton]; cases fuel1 <;> rfl
    rw [hR9]; rfl
  | true =>
    have hDag1 := memHasTmDagPreserved hP1Lo (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 54400 |>.mp rfl)) hDag
    obtain ⟨_, m2, hPg2, hP2Lo, hClosedEx⟩ :=
      execTmIsClosedBody mod fuel1 tmPtr rootIdx 0 lvls tms m1 hReady hWf hRoot hTmEnd u64ModPos (hPg1.symm ▸ hPages) hF1Closed hDag1
    rw [hDAcc] at hClosedEx
    let closedOk := isClosedAt 0 t
    obtain ⟨ls9b, hSet9b, _⟩ := listSetSomeOfLt ls9a 9 (.i64 (cond closedOk 2 1)) (hL9a ▸ (natBltTrueIff.mp rfl : 9 < 17))
    have hL9b := (listSetLength _ _ _ _ hSet9b).trans hL9a
    have hAfterClosed : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        [ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 5, .i64Const 15, .i64And, .localSet 6,
          .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
          .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
          .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne,
          .ifElse .empty [ .localGet 9, .ret ] [],
          .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
          .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne ] =
        .normal { stack := [.i32 (cond (!(natEq (cond closedOk 2 1) 2)) 1 0)], locals := ls9b, mem := m2 } := by
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 5, .i64Const 15, .i64And, .localSet 6,
           .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
           .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
           .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne ] ++
         [ .ifElse .empty [ .localGet 9, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
           .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hAfterWall) ?_; dsimp only
      rw [hWO]; dsimp only [cond]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.localGet 9, .ret] []] _ _
        (by change execInstrs mod (fuel1 + 1) { stack := [.i32 0], locals := ls9a, mem := m1 } _ = _; rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls9a m1 .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ ((listGetOptSetNe _ _ 9 0 _ hSet9a (by decide)).trans (hPre8 0 (natBltTrueIff.mp rfl))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ ((listGetOptSetNe _ _ 9 1 _ hSet9a (by decide)).trans (hPre8 1 (natBltTrueIff.mp rfl))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ ((listGetOptSetNe _ _ 9 2 _ hSet9a (by decide)).trans (hPre8 2 (natBltTrueIff.mp rfl))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxTmIsClosed] _ _
        (modOkCallI64_3i32_1i64 hReady.2.2.2.2.2.2.2.2.2.2.2 hReady.2.2.2.2.2.1 rfl rfl fuel1 tmPtr tms.length rootIdx 0 [] ls9a m1 m2 (cond closedOk 2 1) ⟨_, Or.inl hClosedEx⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 9] _ _ (execLocalTee mod (fuel1 + 1) 9 _ [] ls9a ls9b m2 hSet9b)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 2] _ _ (execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
      exact execI64Ne mod (fuel1 + 1) (cond closedOk 2 1) 2 [] ls9b m2 (by cases closedOk <;> exact ltU64 _ rfl) (ltU64 2 rfl)
    cases hCO : closedOk with
    | false =>
      refine ⟨ls9b, m2, hPg2.trans hPg1, Or.inr ?_, hConstsOk⟩
      dsimp only; change execInstrs mod (fuel1 + 1) _ _ = .ret { stack := [.i64 (cond (wallOk && closedOk && _) 2 1)], locals := ls9b, mem := m2 }
      rw [hWO, hCO]; dsimp only [Bool.true_and, Bool.false_and, cond]
      unfold wasmTmPrescanBody
      rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
      apply execInstrsAppendRet
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ([ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 5, .i64Const 15, .i64And, .localSet 6,
           .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
           .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
           .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne,
           .ifElse .empty [ .localGet 9, .ret ] [],
           .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
           .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne ] ++ [.ifElse .empty [.localGet 9, .ret] []]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hAfterClosed) ?_; dsimp only
      rw [hCO]; dsimp only [cond]
      change execInstrs mod (fuel1 + 1) { stack := [.i32 1], locals := ls9b, mem := m2 } _ = _
      rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls9b m2 .empty [.localGet 9, .ret] [] (by decide)]
      have hR9 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9b, mem := m2 } [.localGet 9, .ret] =
          .ret { stack := [.i64 1], locals := ls9b, mem := m2 } := by
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 9] [.ret] _ (execLocalGet mod (fuel1 + 1) 9 _ (by rw [hCO] at hSet9b; exact listGetOptSetSelf _ _ _ _ hSet9b))) ?_; dsimp only
        rw [execInstrsSingleton]; cases fuel1 <;> rfl
      rw [hR9]; rfl
    | true =>
      have hHeadAll : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          [ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 5, .i64Const 15, .i64And, .localSet 6,
            .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
            .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
            .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne,
            .ifElse .empty [ .localGet 9, .ret ] [],
            .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
            .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne,
            .ifElse .empty [ .localGet 9, .ret ] [] ] = .normal { stack := [], locals := ls9b, mem := m2 } := by
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ([ .localGet 5, .i64Const 127, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 5, .i64Const 15, .i64And, .localSet 6,
             .localGet 5, .i64Const 4, .i64ShrU, .i64Const 1, .i64And, .localSet 7,
             .localGet 5, .i64Const 5, .i64ShrU, .localTee 8, .i64Const 2, .i64GtU, .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 6,
             .call fnIdxTmWallOk, .localTee 9, .i64Const 2, .i64Ne,
             .ifElse .empty [ .localGet 9, .ret ] [],
             .localGet 0, .localGet 1, .localGet 2, .i64Const 0,
             .call fnIdxTmIsClosed, .localTee 9, .i64Const 2, .i64Ne ] ++ [.ifElse .empty [.localGet 9, .ret] []]) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hAfterClosed) ?_; dsimp only
        rw [hCO]; dsimp only [cond]
        change execInstrs mod (fuel1 + 1) { stack := [.i32 0], locals := ls9b, mem := m2 } _ = _
        rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls9b m2 .empty _ [] rfl, execInstrsNil]; rfl
      -- HasFix loop into scratchTmAux2 (55424)
      have hSA2_32 : scratchTmAux2 < u32Mod := ltU32OfLePage (natBleTrueIff 55424 65536 |>.mp rfl)
      have h8_32 : 8 < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
      have hDag2 := memHasTmDagPreserved (memPreservesRangeTrans hP1Lo hP2Lo) (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 54400 |>.mp rfl)) hDag
      obtain ⟨lsInit, hSet10, _⟩ := listSetSomeOfLt ls9b 10 (.i32 0) (hL9b ▸ (natBltTrueIff.mp rfl : 10 < 17))
      have hLInit := (listSetLength _ _ _ _ hSet10).trans hL9b
      let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
        m.pages = m2.pages ∧
        memPreservesRange m2 m 0 scratchTmAux2 ∧
        (∀ j, j < i → loadU64LE m (scratchTmAux2 + j * 8) = some (cond (tmHasFix (decodeTm lvls tms j)) 1 0)) ∧
        ls.length = 17 ∧
        listGetOpt ls 0 = some (.i32 tmPtr) ∧
        listGetOpt ls 1 = some (.i32 tms.length) ∧
        listGetOpt ls 2 = some (.i32 rootIdx) ∧
        listGetOpt ls 6 = some (.i64 itemW) ∧
        listGetOpt ls 7 = some (.i64 role) ∧
        listGetOpt ls 8 = some (.i64 bk)
      have hInv0 : Inv 0 lsInit m2 :=
        ⟨rfl, memPreservesRangeRefl m2 0 scratchTmAux2, (fun _ h => absurd h (Nat.not_lt_zero _)), hLInit,
         (listGetOptSetNe _ _ 10 0 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9a (by decide)).trans (hPre8 0 (natBltTrueIff.mp rfl)))),
         (listGetOptSetNe _ _ 10 1 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9a (by decide)).trans (hPre8 1 (natBltTrueIff.mp rfl)))),
         (listGetOptSetNe _ _ 10 2 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9a (by decide)).trans (hPre8 2 (natBltTrueIff.mp rfl)))),
         (listGetOptSetNe _ _ 10 6 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 6 _ hSet9a (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))))),
         (listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 7 _ hSet9a (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)))),
         (listGetOptSetNe _ _ 10 8 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 9 8 _ hSet9b (by decide)).trans ((listGetOptSetNe _ _ 9 8 _ hSet9a (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)))⟩
      obtain ⟨lsOut, mOut, hLoop, hInvEnd⟩ :=
        execWasmForLoop mod 10 1 tms.length (fuel1 + 1) wasmTmHasFixStep Inv 0 hLen32
          (by rw [Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 1 4 |>.mp rfl) tms.length) hFuel)
          ls9b lsInit m2 hSet10 hInv0.2.2.2.2.2.1 hInv0 (fun f i ls m hi _ hI hGetI hGetLim => by
            obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
            have hNWf := tmDagWfNode hWf hGn
            have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
            have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
            have hI32Le : i * 32 + 32 ≤ tms.length * 32 := by
              have h1 : (i + 1) * 32 ≤ tms.length * 32 := Nat.mul_le_mul_right 32 hi; rw [Nat.succ_mul] at h1; exact h1
            have hI32_32 : i * 32 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hI32Le) (Nat.le_trans (Nat.le_add_left _ tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
            have hAddr32 : tmPtr + i * 32 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 32) tmPtr) (Nat.le_trans (Nat.add_assoc tmPtr (i * 32) 32 ▸ Nat.add_le_add_left hI32Le tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
            have hDagM := memHasTmDagPreserved hI.2.1 (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 55424 |>.mp rfl)) hDag2
            have ⟨hLdT, hLdA, hLdB, hLdC⟩ := hDagM i n hGn
            have hTLt : n.tag < u64Mod := loadU64LELt hLdT
            have hL := hI.2.2.2.1
            have hG0 := hI.2.2.2.2.1
            have hG1 := hI.2.2.2.2.2.1
            have hG2 := hI.2.2.2.2.2.2.1
            have hG6 := hI.2.2.2.2.2.2.2.1
            have hG7 := hI.2.2.2.2.2.2.2.2.1
            have hG8 := hI.2.2.2.2.2.2.2.2.2
            obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls 11 (.i32 (tmPtr + i * 32)) (hL ▸ (natBltTrueIff.mp rfl : 11 < 17))
            have hL11 := (listSetLength _ _ _ _ hSet11).trans hL
            obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 n.tag) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 17))
            have hL12 := (listSetLength _ _ _ _ hSet12).trans hL11
            obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls12 13 (.i32 (n.a % u32Mod)) (hL12 ▸ (natBltTrueIff.mp rfl : 13 < 17))
            have hL13 := (listSetLength _ _ _ _ hSet13).trans hL12
            obtain ⟨ls14, hSet14, _⟩ := listSetSomeOfLt ls13 14 (.i32 (n.b % u32Mod)) (hL13 ▸ (natBltTrueIff.mp rfl : 14 < 17))
            have hL14 := (listSetLength _ _ _ _ hSet14).trans hL13
            obtain ⟨ls15, hSet15, _⟩ := listSetSomeOfLt ls14 15 (.i32 (n.c % u32Mod)) (hL14 ▸ (natBltTrueIff.mp rfl : 15 < 17))
            have hL15 := (listSetLength _ _ _ _ hSet15).trans hL14
            obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls15 16 (.i64 0) (hL15 ▸ (natBltTrueIff.mp rfl : 16 < 17))
            have hL16 := (listSetLength _ _ _ _ hSet16).trans hL15
            have hPre16 : ∀ k, k < 11 → listGetOpt ls16 k = listGetOpt ls k := fun k hk =>
              (listGetOptSetNe _ _ 16 k _ hSet16 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 15 k _ hSet15 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 14 k _ hSet14 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 12 k _ hSet12 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              (listGetOptSetNe _ _ 11 k _ hSet11 (Nat.ne_of_lt hk))))))
            have hG12_16 : listGetOpt ls16 12 = some (.i64 n.tag) :=
              (listGetOptSetNe _ _ 16 12 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 15 12 _ hSet15 (by decide)).trans
              ((listGetOptSetNe _ _ 14 12 _ hSet14 (by decide)).trans ((listGetOptSetNe _ _ 13 12 _ hSet13 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet12))))
            have hG13_16 : listGetOpt ls16 13 = some (.i32 (n.a % u32Mod)) :=
              (listGetOptSetNe _ _ 16 13 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 15 13 _ hSet15 (by decide)).trans ((listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet13)))
            have hG14_16 : listGetOpt ls16 14 = some (.i32 (n.b % u32Mod)) :=
              (listGetOptSetNe _ _ 16 14 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 15 14 _ hSet15 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet14))
            have hG15_16 : listGetOpt ls16 15 = some (.i32 (n.c % u32Mod)) :=
              (listGetOptSetNe _ _ 16 15 _ hSet16 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet15)
            have hG16_16 : listGetOpt ls16 16 = some (.i64 0) := listGetOptSetSelf _ _ _ _ hSet16
            have hHeadHF : execInstrs mod f { stack := [], locals := ls, mem := m }
                (wasmIdxAddr 0 10 tmNodeSize ++
                 [ .localTee 11, .i64Load 0, .localSet 12,
                   .localGet 11, .i64Load 8, .i32WrapI64, .localSet 13,
                   .localGet 11, .i64Load 16, .i32WrapI64, .localSet 14,
                   .localGet 11, .i64Load 24, .i32WrapI64, .localSet 15,
                   .i64Const 0, .localSet 16 ]) = .normal { stack := [], locals := ls16, mem := m } := by
              refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 10 tmNodeSize) _ _
                (execIdxAddr mod f 0 10 tmNodeSize tmPtr i [] ls m hG0 hGetI hTmPtr32 hI32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)) hI32_32 hAddr32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localTee 11] _ _ (execLocalTee mod f 11 _ [] ls ls11 m hSet11)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (tmPtr + i * 32) n.tag [] ls11 m hAddr32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 12] _ _ (execLocalSet mod f 12 _ [] ls11 ls12 m hSet12)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _ (execLocalGet mod f 11 _ ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (tmPtr + i * 32) n.a [] ls12 m hAddr32 hLdA)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a [] ls12 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 13] _ _ (execLocalSet mod f 13 _ [] ls12 ls13 m hSet13)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _ (execLocalGet mod f 11 _ ((listGetOptSetNe _ _ 13 11 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (tmPtr + i * 32) n.b [] ls13 m hAddr32 hLdB)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.b [] ls13 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 14] _ _ (execLocalSet mod f 14 _ [] ls13 ls14 m hSet14)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 11] _ _ (execLocalGet mod f 11 _ ((listGetOptSetNe _ _ 14 11 _ hSet14 (by decide)).trans ((listGetOptSetNe _ _ 13 11 _ hSet13 (by decide)).trans ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Load 24] _ _ (execI64Load mod f 24 (tmPtr + i * 32) n.c [] ls14 m hAddr32 hLdC)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.c [] ls14 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localSet 15] _ _ (execLocalSet mod f 15 _ [] ls14 ls15 m hSet15)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 0] _ _ (execI64Const mod f 0 _ u64ModPos)) ?_; dsimp only
              exact execLocalSet mod f 16 _ [] ls15 ls16 m hSet16
            have hCond10 : ∀ b : Bool, cond b 1 0 < u64Mod := fun b => by cases b <;> exact ltU64 _ rfl
            let hfI : Nat := cond (tmHasFix (decodeTm lvls tms i)) 1 0
            have hHfILt : hfI < u64Mod := hCond10 _
            have hBitOrBool : ∀ (a b : Bool), bitOr64 (cond a 1 0) (cond b 1 0) = cond (a || b) 1 0 := by
              intro a b
              apply bitAtExtensionality 64 _ _ (bitOr64Lt (hCond10 a) (hCond10 b)) (hCond10 (a || b))
              intro k hk; unfold bitOr64; rw [bitAtBitOrN 64 _ _ k hk]
              cases k with
              | zero => cases a <;> cases b <;> rfl
              | succ k' =>
                have hZ : ∀ x : Bool, bitAt (cond x 1 0) (k' + 1) = false := fun x => by
                  cases x with
                  | false => exact bitAtZeroFalse (k' + 1)
                  | true => exact bitAtFalseOfLtPow2 (k := 1) (natBltTrueIff.mp rfl) (Nat.succ_le_succ (Nat.zero_le k'))
                rw [hZ a, hZ b, hZ (a || b)]; rfl
            have hLoadHF : ∀ (idx : Nat) (hIdx : idx < i),
                idx < u32Mod ∧ idx * 8 < u32Mod ∧ scratchTmAux2 + idx * 8 < u32Mod ∧
                loadU64LE m (scratchTmAux2 + idx * 8) = some (cond (tmHasFix (decodeTm lvls tms idx)) 1 0) := fun idx hIdx => by
              have hIdx128 : idx < 128 := Nat.lt_trans hIdx hILt128
              have hIdx8Le : idx * 8 + 8 ≤ 1024 := by
                have h1 : (idx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hIdx128; rw [Nat.succ_mul] at h1; exact h1
              exact ⟨ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdx128) (natBleTrueIff 128 65536 |>.mp rfl)),
                ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) (natBleTrueIff 1024 65536 |>.mp rfl)),
                ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hIdx8Le) scratchTmAux2) (natBleTrueIff 56448 65536 |>.mp rfl)),
                hI.2.2.1 idx hIdx⟩
            let is456 : Bool := natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 6
            have hEv456 : execInstrs mod f { stack := [], locals := ls16, mem := m }
                [.localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or] =
                .normal { stack := [.i32 (cond is456 1 0)], locals := ls16, mem := m } := by
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12_16)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 4] _ _ (execI64Const mod f 4 _ (ltU64 4 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 4 [] ls16 m hTLt (ltU64 4 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12_16)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 5] _ _ (execI64Const mod f 5 _ (ltU64 5 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 5 _ ls16 m hTLt (ltU64 5 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (natEq n.tag 4) (natEq n.tag 5) [] ls16 m)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12_16)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const 6] _ _ (execI64Const mod f 6 _ (ltU64 6 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 6 _ ls16 m hTLt (ltU64 6 rfl))) ?_; dsimp only
              exact execI32OrBool mod f (natEq n.tag 4 || natEq n.tag 5) (natEq n.tag 6) [] ls16 m
            have hSkip12 : ∀ (kTag : Nat) (lsC : List WVal) (tb : List WInstr),
                kTag < u64Mod → listGetOpt lsC 12 = some (.i64 n.tag) → natEq n.tag kTag = false →
                execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 12, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
                .normal { stack := [], locals := lsC, mem := m } := fun kTag lsC tb hk hG12 hNe => by
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
              rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] lsC m .empty tb [] rfl, execInstrsNil]; rfl
            have hTake12 : ∀ (kTag : Nat) (lsC lsD : List WVal) (tb : List WInstr),
                kTag < u64Mod → listGetOpt lsC 12 = some (.i64 n.tag) → natEq n.tag kTag = true →
                execInstrs mod f { stack := [], locals := lsC, mem := m } tb = .normal { stack := [], locals := lsD, mem := m } →
                execInstrs mod f { stack := [], locals := lsC, mem := m } [.localGet 12, .i64Const kTag, .i64Eq, .ifElse .empty tb []] =
                .normal { stack := [], locals := lsD, mem := m } := fun kTag lsC lsD tb hk hG12 hEq hTb => by
              refine Eq.trans (execInstrSeq mod f _ [.localGet 12] _ _ (execLocalGet mod f 12 _ hG12)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Const kTag] _ _ (execI64Const mod f kTag _ hk)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag kTag [] lsC m hTLt hk)) ?_; dsimp only
              rw [hEq]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] lsC m .empty tb [] (by decide), hTb]; rfl
            let DispGoal : Prop := ∃ lsMid,
                execInstrs mod f { stack := [], locals := ls16, mem := m }
                  [ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or,
                    .ifElse .empty (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ]) [],
                    .localGet 12, .i64Const 7, .i64Eq,
                    .ifElse .empty (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or ] ++ wasmConstIdxAddr scratchTmAux2 15 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ]) [],
                    .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty [ .i64Const 1, .localSet 16 ] [] ] =
                .normal { stack := [], locals := lsMid, mem := m } ∧
                lsMid.length = 17 ∧ (∀ k, k < 11 → listGetOpt lsMid k = listGetOpt ls k) ∧
                listGetOpt lsMid 16 = some (.i64 hfI)
            have hDispHF : DispGoal := by
              have hDecI := decodeTmUnfold (lvls := lvls) hWf hGn
              have hSkipCase : is456 = false → natEq n.tag 7 = false → natEq n.tag 8 = false → hfI = 0 → DispGoal := fun h456 h7 h8 hZero => by
                refine ⟨ls16, ?_, hL16, hPre16, hZero ▸ hG16_16⟩
                change execInstrs mod f { stack := [], locals := ls16, mem := m }
                  (([ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
                   ([ .localGet 12, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++ [ .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty _ [] ])) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _
                  (Eq.trans (execInstrSeq mod f _ _ _ _ hEv456)
                    (by rw [h456]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls16 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip12 7 ls16 _ (ltU64 7 rfl) hG12_16 h7)) ?_; dsimp only
                exact hSkip12 8 ls16 _ (ltU64 8 rfl) hG12_16 h8
              have hBinCase : is456 = true → natEq n.tag 7 = false → natEq n.tag 8 = false → n.a < i → n.b < i →
                  hfI = bitOr64 (cond (tmHasFix (decodeTm lvls tms n.a)) 1 0) (cond (tmHasFix (decodeTm lvls tms n.b)) 1 0) → DispGoal := fun h456 h7 h8 hAi hBi hEqHf => by
                have ⟨hA32, hA8, hAddrA, hLdA⟩ := hLoadHF n.a hAi
                have ⟨hB32, hB8, hAddrB, hLdB⟩ := hLoadHF n.b hBi
                have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                let ha := cond (tmHasFix (decodeTm lvls tms n.a)) 1 0
                let hb := cond (tmHasFix (decodeTm lvls tms n.b)) 1 0
                obtain ⟨ls16', hSet16', _⟩ := listSetSomeOfLt ls16 16 (.i64 (bitOr64 ha hb)) (hL16 ▸ (natBltTrueIff.mp rfl : 16 < 17))
                have hL16' := (listSetLength _ _ _ _ hSet16').trans hL16
                have hG12' : listGetOpt ls16' 12 = some (.i64 n.tag) := (listGetOptSetNe _ _ 16 12 _ hSet16' (by decide)).trans hG12_16
                have hArm : execInstrs mod f { stack := [], locals := ls16, mem := m }
                    (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++ wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ]) =
                    .normal { stack := [], locals := ls16', mem := m } := by
                  rw [listAppendAssoc, listAppendAssoc]
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 13 8) _ _
                    (execConstIdxAddr mod f scratchTmAux2 13 8 n.a [] ls16 m (hModA ▸ hG13_16) hSA2_32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux2 + n.a * 8) ha [] ls16 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 14 8) _ _
                    (execConstIdxAddr mod f scratchTmAux2 14 8 n.b [.i64 ha] ls16 m (hModB ▸ hG14_16) hSA2_32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux2 + n.b * 8) hb [.i64 ha] ls16 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f ha hb [] ls16 m (hCond10 _) (hCond10 _))) ?_; dsimp only
                  exact execLocalSet mod f 16 _ [] ls16 ls16' m hSet16'
                refine ⟨ls16', ?_, hL16', (fun k hk => (listGetOptSetNe _ _ 16 k _ hSet16' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre16 k hk)), hEqHf ▸ listGetOptSetSelf _ _ _ _ hSet16'⟩
                change execInstrs mod f { stack := [], locals := ls16, mem := m }
                  (([ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
                   ([ .localGet 12, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++ [ .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty _ [] ])) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _
                  (Eq.trans (execInstrSeq mod f _ _ _ _ hEv456)
                    (by rw [h456]; dsimp only [cond]; rw [execIfElseTrue mod f 1 [] ls16 m .empty _ [] (by decide), hArm]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip12 7 ls16' _ (ltU64 7 rfl) hG12' h7)) ?_; dsimp only
                exact hSkip12 8 ls16' _ (ltU64 8 rfl) hG12' h8
              match hT : n.tag with
              | 0 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 1 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 2 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 3 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 9 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 10 => exact hSkipCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by dsimp only [hfI]; rw [hDecI, hT]; rfl)
              | 4 =>
                unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                exact hBinCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (natBltTrueIff.mp ha) (natBltTrueIff.mp hb)
                  (by dsimp only [hfI]; rw [hDecI, hT]; exact (hBitOrBool _ _).symm)
              | 5 =>
                unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                exact hBinCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (natBltTrueIff.mp ha) (natBltTrueIff.mp hb)
                  (by dsimp only [hfI]; rw [hDecI, hT]; exact (hBitOrBool _ _).symm)
              | 6 =>
                unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                exact hBinCase (by dsimp only [is456]; rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (natBltTrueIff.mp ha) (natBltTrueIff.mp hb)
                  (by dsimp only [hfI]; rw [hDecI, hT]; exact (hBitOrBool _ _).symm)
              | 7 =>
                unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨hab, hc⟩ := andTrueIff.mp hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hab
                have ⟨hA32, hA8, hAddrA, hLdA⟩ := hLoadHF n.a (natBltTrueIff.mp ha)
                have ⟨hB32, hB8, hAddrB, hLdB⟩ := hLoadHF n.b (natBltTrueIff.mp hb)
                have ⟨hC32, hC8, hAddrC, hLdC⟩ := hLoadHF n.c (natBltTrueIff.mp hc)
                have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
                have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
                have hModC : n.c % u32Mod = n.c := natModEqOfLt hC32
                let haV := cond (tmHasFix (decodeTm lvls tms n.a)) 1 0
                let hbV := cond (tmHasFix (decodeTm lvls tms n.b)) 1 0
                let hcV := cond (tmHasFix (decodeTm lvls tms n.c)) 1 0
                have hEq7 : hfI = bitOr64 (bitOr64 haV hbV) hcV := by
                  dsimp only [hfI]; rw [hDecI, hT]
                  change cond (tmHasFix (decodeTm lvls tms n.a) || tmHasFix (decodeTm lvls tms n.b) || tmHasFix (decodeTm lvls tms n.c)) 1 0 = _
                  rw [hBitOrBool, hBitOrBool]
                obtain ⟨ls16', hSet16', _⟩ := listSetSomeOfLt ls16 16 (.i64 (bitOr64 (bitOr64 haV hbV) hcV)) (hL16 ▸ (natBltTrueIff.mp rfl : 16 < 17))
                have hL16' := (listSetLength _ _ _ _ hSet16').trans hL16
                have hG12' : listGetOpt ls16' 12 = some (.i64 n.tag) := (listGetOptSetNe _ _ 16 12 _ hSet16' (by decide)).trans hG12_16
                have hArm7 : execInstrs mod f { stack := [], locals := ls16, mem := m }
                    (wasmConstIdxAddr scratchTmAux2 13 8 ++ [ .i64Load 0 ] ++
                     wasmConstIdxAddr scratchTmAux2 14 8 ++ [ .i64Load 0, .i64Or ] ++
                     wasmConstIdxAddr scratchTmAux2 15 8 ++ [ .i64Load 0, .i64Or, .localSet 16 ]) =
                    .normal { stack := [], locals := ls16', mem := m } := by
                  rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 13 8) _ _
                    (execConstIdxAddr mod f scratchTmAux2 13 8 n.a [] ls16 m (hModA ▸ hG13_16) hSA2_32 hA32 h8_32 hA8 hAddrA)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux2 + n.a * 8) haV [] ls16 m hAddrA (by rw [Nat.add_zero]; exact hLdA))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 14 8) _ _
                    (execConstIdxAddr mod f scratchTmAux2 14 8 n.b [.i64 haV] ls16 m (hModB ▸ hG14_16) hSA2_32 hB32 h8_32 hB8 hAddrB)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux2 + n.b * 8) hbV [.i64 haV] ls16 m hAddrB (by rw [Nat.add_zero]; exact hLdB))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f haV hbV [] ls16 m (hCond10 _) (hCond10 _))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 15 8) _ _
                    (execConstIdxAddr mod f scratchTmAux2 15 8 n.c [.i64 (bitOr64 haV hbV)] ls16 m (hModC ▸ hG15_16) hSA2_32 hC32 h8_32 hC8 hAddrC)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (scratchTmAux2 + n.c * 8) hcV [.i64 (bitOr64 haV hbV)] ls16 m hAddrC (by rw [Nat.add_zero]; exact hLdC))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod f _ [.i64Or] _ _ (execI64Or mod f (bitOr64 haV hbV) hcV [] ls16 m (bitOr64Lt (hCond10 _) (hCond10 _)) (hCond10 _))) ?_; dsimp only
                  exact execLocalSet mod f 16 _ [] ls16 ls16' m hSet16'
                refine ⟨ls16', ?_, hL16', (fun k hk => (listGetOptSetNe _ _ 16 k _ hSet16' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre16 k hk)), hEq7 ▸ listGetOptSetSelf _ _ _ _ hSet16'⟩
                change execInstrs mod f { stack := [], locals := ls16, mem := m }
                  (([ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
                   ([ .localGet 12, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++ [ .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty _ [] ])) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _
                  (Eq.trans (execInstrSeq mod f _ _ _ _ hEv456)
                    (by rw [show is456 = false by dsimp only [is456]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls16 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ _ _ _ (hTake12 7 ls16 ls16' _ (ltU64 7 rfl) hG12_16 (by rw [hT]; rfl) hArm7)) ?_; dsimp only
                exact hSkip12 8 ls16' _ (ltU64 8 rfl) hG12' (by rw [hT]; rfl)
              | 8 =>
                have hEq8 : hfI = 1 := by dsimp only [hfI]; rw [hDecI, hT]; rfl
                obtain ⟨ls16', hSet16', _⟩ := listSetSomeOfLt ls16 16 (.i64 1) (hL16 ▸ (natBltTrueIff.mp rfl : 16 < 17))
                have hL16' := (listSetLength _ _ _ _ hSet16').trans hL16
                have hArm8 : execInstrs mod f { stack := [], locals := ls16, mem := m } [.i64Const 1, .localSet 16] =
                    .normal { stack := [], locals := ls16', mem := m } := by
                  refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  exact execLocalSet mod f 16 _ [] ls16 ls16' m hSet16'
                refine ⟨ls16', ?_, hL16', (fun k hk => (listGetOptSetNe _ _ 16 k _ hSet16' (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre16 k hk)), hEq8 ▸ listGetOptSetSelf _ _ _ _ hSet16'⟩
                change execInstrs mod f { stack := [], locals := ls16, mem := m }
                  (([ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or ] ++ [.ifElse .empty _ []]) ++
                   ([ .localGet 12, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++ [ .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty _ [] ])) = _
                refine Eq.trans (execInstrSeq mod f _ _ _ _
                  (Eq.trans (execInstrSeq mod f _ _ _ _ hEv456)
                    (by rw [show is456 = false by dsimp only [is456]; rw [hT]; rfl]; dsimp only [cond]; rw [execIfElseFalse mod f 0 [] ls16 m .empty _ [] rfl, execInstrsNil]; rfl))) ?_; dsimp only
                refine Eq.trans (execInstrSeq mod f _ _ _ _ (hSkip12 7 ls16 _ (ltU64 7 rfl) hG12_16 (by rw [hT]; rfl))) ?_; dsimp only
                exact hTake12 8 ls16 ls16' _ (ltU64 8 rfl) hG12_16 (by rw [hT]; rfl) hArm8
              | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf
            obtain ⟨lsMid, hDispEx, hLMid, hPreMid, hG16M⟩ := hDispHF
            have hI8Le : i * 8 + 8 ≤ 1024 := by
              have h1 : (i + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hILt128; rw [Nat.succ_mul] at h1; exact h1
            have hI8_32 : i * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
            have hAddrI32 : scratchTmAux2 + i * 8 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hI8Le) scratchTmAux2) (natBleTrueIff 56448 65536 |>.mp rfl))
            have hStoreBnd : scratchTmAux2 + i * 8 + 8 ≤ xingPageBytes :=
              Nat.le_trans (Nat.add_assoc scratchTmAux2 (i * 8) 8 ▸ Nat.add_le_add_left hI8Le scratchTmAux2) (natBleTrueIff 56448 65536 |>.mp rfl)
            obtain ⟨m', hS', hPg'⟩ := storeU64LEPageOk ((hI.1.trans (hPg2.trans hPg1)).symm ▸ hPages) hStoreBnd
            obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsMid 10 (.i32 (i + 1)) (hLMid ▸ (natBltTrueIff.mp rfl : 10 < 17))
            refine ⟨lsMid, m', ?_, (hPreMid 10 (natBltTrueIff.mp rfl)).trans hGetI,
              (hPreMid 1 (natBltTrueIff.mp rfl)).trans hGetLim, lsNext, hSetNext, ?_⟩
            · unfold wasmTmHasFixStep
              change execInstrs mod f { stack := [], locals := ls, mem := m }
                ((wasmIdxAddr 0 10 tmNodeSize ++
                  [ .localTee 11, .i64Load 0, .localSet 12,
                    .localGet 11, .i64Load 8, .i32WrapI64, .localSet 13,
                    .localGet 11, .i64Load 16, .i32WrapI64, .localSet 14,
                    .localGet 11, .i64Load 24, .i32WrapI64, .localSet 15,
                    .i64Const 0, .localSet 16 ]) ++
                 ([ .localGet 12, .i64Const 4, .i64Eq, .localGet 12, .i64Const 5, .i64Eq, .i32Or, .localGet 12, .i64Const 6, .i64Eq, .i32Or, .ifElse .empty _ [],
                    .localGet 12, .i64Const 7, .i64Eq, .ifElse .empty _ [],
                    .localGet 12, .i64Const 8, .i64Eq, .ifElse .empty _ [] ] ++
                  (wasmConstIdxAddr scratchTmAux2 10 8 ++ [.localGet 16, .i64Store 0]))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hHeadHF) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hDispEx) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchTmAux2 10 8) _ _
                (execConstIdxAddr mod f scratchTmAux2 10 8 i [] lsMid m ((hPreMid 10 (natBltTrueIff.mp rfl)).trans hGetI) hSA2_32 hI32 h8_32 hI8_32 hAddrI32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ [.localGet 16] _ _ (execLocalGet mod f 16 _ hG16M)) ?_; dsimp only
              exact execI64Store mod f 0 (scratchTmAux2 + i * 8) hfI [] lsMid m m' hAddrI32 hHfILt hS'
            · refine ⟨hPg'.trans hI.1,
                memPreservesRangeTrans hI.2.1 (memPreservesRangeStoreDisj hS' (Or.inr (Nat.le_add_right scratchTmAux2 _))),
                ?_, (listSetLength _ _ _ _ hSetNext).trans hLMid,
                (listGetOptSetNe _ _ 10 0 _ hSetNext (by decide)).trans ((hPreMid 0 (natBltTrueIff.mp rfl)).trans hG0),
                (listGetOptSetNe _ _ 10 1 _ hSetNext (by decide)).trans ((hPreMid 1 (natBltTrueIff.mp rfl)).trans hG1),
                (listGetOptSetNe _ _ 10 2 _ hSetNext (by decide)).trans ((hPreMid 2 (natBltTrueIff.mp rfl)).trans hG2),
                (listGetOptSetNe _ _ 10 6 _ hSetNext (by decide)).trans ((hPreMid 6 (natBltTrueIff.mp rfl)).trans hG6),
                (listGetOptSetNe _ _ 10 7 _ hSetNext (by decide)).trans ((hPreMid 7 (natBltTrueIff.mp rfl)).trans hG7),
                (listGetOptSetNe _ _ 10 8 _ hSetNext (by decide)).trans ((hPreMid 8 (natBltTrueIff.mp rfl)).trans hG8)⟩
              intro j hj
              cases Nat.lt_or_ge j i with
              | inl hLt =>
                have hDisjJ : scratchTmAux2 + j * 8 + 8 ≤ scratchTmAux2 + i * 8 := by
                  have h1 : (j + 1) * 8 ≤ i * 8 := Nat.mul_le_mul_right 8 hLt
                  rw [Nat.succ_mul] at h1; rw [Nat.add_assoc scratchTmAux2 (j * 8) 8]; exact Nat.add_le_add_left h1 scratchTmAux2
                rw [loadU64LEStoreU64LEDisjoint hS' (Or.inr hDisjJ)]; exact hI.2.2.1 j hLt
              | inr hGe =>
                have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
                subst hEq; rw [loadU64LEStoreU64LESelf hS', i64MaskId hHfILt])
      have hRLt128 : rootIdx < 128 := Nat.lt_of_lt_of_le hRoot hLenLe
      have hR8Le : rootIdx * 8 + 8 ≤ 1024 := by
        have h1 : (rootIdx + 1) * 8 ≤ 128 * 8 := Nat.mul_le_mul_right 8 hRLt128; rw [Nat.succ_mul] at h1; exact h1
      have hR8_32 : rootIdx * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) (natBleTrueIff 1024 65536 |>.mp rfl))
      have hAddrR32 : scratchTmAux2 + rootIdx * 8 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hR8Le) scratchTmAux2) (natBleTrueIff 56448 65536 |>.mp rfl))
      let hfRoot : Nat := cond (tmHasFix t) 1 0
      have hHfRLt : hfRoot < u64Mod := by
        dsimp only [hfRoot]; cases tmHasFix t <;> exact ltU64 _ rfl
      let admitOk := wallItemAdmitSpec itemW role bk hfRoot
      have hAdmitCall := execWallItemAdmitOkBody mod fuel1 itemW role bk hfRoot hIW64 hRole64 hBk64 hHfRLt mOut
      refine ⟨lsOut, mOut, hInvEnd.1.trans (hPg2.trans hPg1), Or.inl ?_, hConstsOk⟩
      dsimp only; change execInstrs mod (fuel1 + 1) _ _ = .normal { stack := [.i64 (cond (wallOk && closedOk && admitOk) 2 1)], locals := lsOut, mem := mOut }
      rw [hWO, hCO, Bool.true_and, Bool.true_and]
      unfold wasmTmPrescanBody
      rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHeadAll) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 10 1 wasmTmHasFixStep) _ _ hLoop) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hInvEnd.2.2.2.2.2.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 7] _ _ (execLocalGet mod (fuel1 + 1) 7 _ hInvEnd.2.2.2.2.2.2.2.2.1)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 8] _ _ (execLocalGet mod (fuel1 + 1) 8 _ hInvEnd.2.2.2.2.2.2.2.2.2)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchTmAux2 2 8) _ _
        (execConstIdxAddr mod (fuel1 + 1) scratchTmAux2 2 8 rootIdx [.i64 bk, .i64 role, .i64 itemW] lsOut mOut hInvEnd.2.2.2.2.2.2.1 hSA2_32 hRoot32 h8_32 hR8_32 hAddrR32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchTmAux2 + rootIdx * 8) hfRoot [.i64 bk, .i64 role, .i64 itemW] lsOut mOut hAddrR32 (by rw [Nat.add_zero]; exact hInvEnd.2.2.1 rootIdx hRoot))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call 6] _ _
        (modOkCallI64_4i64 hReady.2.2.2.2.2.2.2.1 hReady.2.1 rfl rfl fuel1 itemW role bk hfRoot [] lsOut mOut mOut (cond admitOk 1 0) ⟨_, hAdmitCall⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Ne] _ _ (execI64Ne mod (fuel1 + 1) (cond admitOk 1 0) 0 [] lsOut mOut (by cases admitOk <;> exact ltU64 _ rfl) u64ModPos)) ?_; dsimp only
      have hNe : (!(natEq (cond admitOk 1 0) 0)) = admitOk := by cases admitOk <;> rfl
      rw [hNe]
      exact execIfElseBoolNormalValI64 mod (fuel1 + 1) admitOk [] lsOut mOut [.i64Const 2] [.i64Const 1] 2 1
        (fun _ => execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))
        (fun _ => execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))

end Dao.Alignment.Runtime.XingTmGateWasm
