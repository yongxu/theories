import Dao.Alignment.Runtime.XingTmGateWasm
import Dao.Core.WenSemantics.XingDescTyping

/-!
# Verified `Xing` Type-Checking Fragment (`Sort`/`Pi`/`Var`-of-`Sort` + Universe Conversion)

**Main theorem.** `xingCheckSortEqSpecSound`: Whenever `xingCheckSortEqSpec` (refined bit-for-bit
by `fnXingCheckSortEq` via `execXingCheckSortEqBody`) returns `2`, `XingDescTyping.DHasType`
holds for the decoded term at `.sort (decodeLevel lvls expectedLvl)` under arbitrary `env`, `sig`, `w`.

Compiles and verifies the final 3 WASM functions of `verifiedXingWasmModule`:
- `sort_of_core` (`fnIdx 29`, internal): recursive fueled sort inference for `Sort l`,
  `Var k` (for `Sort`-typed binders), and `Pi A B` (allocating `succ`/`imax` `LevelNode`s in
  `scratchLevelTmp`).
- `xing_check_prop_type` (`fnIdx 30`, exported): validates level & term DAGs, runs `sort_of_core`,
  and invokes `level_is_always_zero_core` (`fnIdx 22`). Whenever it returns `2`, proves
  `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero)`.
- `xing_check_sort_eq` (`fnIdx 31`, exported): validates level & term DAGs, runs `sort_of_core`,
  and invokes `level_leq_core` (`fnIdx 19`) in both directions. Whenever it returns `2`, proves
  `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl))`.
-/

namespace Dao.Alignment.Runtime.XingTypeWasm

set_option autoImplicit false
set_option genInjectivity false

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel evalLevel levelLeq LevelEq levelIsAlwaysZero levelEqSymm
  WallMask
)
open Dao.Core.WenSemantics.XingDesc (DTm DCtxEntry DescIndEnv DSig lookupTy shift)
open Dao.Core.WenSemantics.XingDescTyping (DHasType DEqTm)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingLevelWasm
open Dao.Alignment.Runtime.XingLevelDecWasm
open Dao.Alignment.Runtime.XingLevelApiWasm
open Dao.Alignment.Runtime.XingTmWasm
open Dao.Alignment.Runtime.XingTmGateWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

def maxCtxDepth : Nat := 32
def scratchSortOut : Nat := 59784

/-! ## 1. Pure Level-Append & Declarative `DHasType` Soundness Lemmas -/

private theorem listGetOptSomeLt {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), listGetOpt xs i = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, i + 1, x, h => Nat.succ_lt_succ (listGetOptSomeLt xs i x h)

private theorem listAppendNil {α : Type} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listAppendNil xs)

private theorem natEqTrueEq : ∀ {a b : Nat}, natEq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqTrueEq h)

private theorem natBltFalseLe {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hLt => rw [natBltTrueOfLt hLt] at h; exact Bool.noConfusion h
  | inr hGe => exact hGe

private theorem noneMaskSentinelLtU64 : noneMaskSentinel < u64Mod :=
  Nat.lt_of_lt_of_le (natBltTrueIff.mp (rfl : Nat.blt noneMaskSentinel (pow2 17) = true))
    (pow2Mono (natBleTrueIff 17 64 |>.mp rfl))

private theorem execI32Eqz (mod : WModule) (fuel v : Nat) (rest locals : List WVal) (mem : WMem)
    (hv : v < u32Mod) :
    execInstrs mod fuel { stack := .i32 v :: rest, locals := locals, mem := mem } [.i32Eqz] =
      .normal { stack := .i32 (cond (natEq v 0) 1 0) :: rest, locals := locals, mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel <;> change WStepResult.normal { stack := .i32 (cond (natEq (i32Mask v) 0) 1 0) :: rest, locals := locals, mem := mem } = _ <;> rw [i32MaskId hv]

theorem decodeLevelAuxAppendLeft (lvls extra : List LevelNode) :
    ∀ (fuel idx : Nat), idx < lvls.length → levelDagWf lvls = true →
      decodeLevelAux (lvls ++ extra) fuel idx = decodeLevelAux lvls fuel idx
  | 0, _, _, _ => rfl
  | fuel + 1, idx, hIdx, hWf => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt lvls idx hIdx
    have hGn' : listGetOpt (lvls ++ extra) idx = some n :=
      (listGetOptAppendLeft lvls extra idx hIdx).trans hGn
    unfold decodeLevelAux
    rw [hGn, hGn']; dsimp only
    have hNWf := levelDagWfNode hWf hGn
    match hT : n.tag with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      have hALt : n.a < lvls.length := Nat.lt_trans (levelNodeWfSucc hT hNWf) hIdx
      exact congrArg XingLevel.succ (decodeLevelAuxAppendLeft lvls extra fuel n.a hALt hWf)
    | 3 =>
      have ⟨ha, hb⟩ := levelNodeWfBin (Or.inl hT) hNWf
      have hALt : n.a < lvls.length := Nat.lt_trans ha hIdx
      have hBLt : n.b < lvls.length := Nat.lt_trans hb hIdx
      rw [decodeLevelAuxAppendLeft lvls extra fuel n.a hALt hWf,
          decodeLevelAuxAppendLeft lvls extra fuel n.b hBLt hWf]
    | 4 =>
      have ⟨ha, hb⟩ := levelNodeWfBin (Or.inr hT) hNWf
      have hALt : n.a < lvls.length := Nat.lt_trans ha hIdx
      have hBLt : n.b < lvls.length := Nat.lt_trans hb hIdx
      rw [decodeLevelAuxAppendLeft lvls extra fuel n.a hALt hWf,
          decodeLevelAuxAppendLeft lvls extra fuel n.b hBLt hWf]
    | k + 5 => rfl

theorem decodeLevelAppendLeft {lvls extra : List LevelNode} {idx : Nat}
    (hWf : levelDagWf lvls = true) (hIdx : idx < lvls.length) :
    decodeLevel (lvls ++ extra) idx = decodeLevel lvls idx :=
  decodeLevelAuxAppendLeft lvls extra (idx + 1) idx hIdx hWf

theorem levelDagWfAppendNode {lvls : List LevelNode} {n : LevelNode}
    (hWf : levelDagWf lvls = true)
    (hLen : lvls.length < maxLevelNodes)
    (hN : levelNodeWf lvls.length n = true) :
    levelDagWf (lvls ++ [n]) = true := by
  unfold levelDagWf at hWf ⊢
  have ⟨_, hAll⟩ := andTrueIff.mp hWf
  have hLen' : (lvls ++ [n]).length ≤ maxLevelNodes := by
    rw [listLengthAppend]; exact hLen
  apply andTrueIff.mpr
  refine ⟨natBleTrueOfLe hLen', ?_⟩
  have hAux : ∀ (xs : List LevelNode) (base : Nat),
      levelDagWfFrom base xs = true → levelNodeWf (base + xs.length) n = true →
      levelDagWfFrom base (xs ++ [n]) = true := by
    intro xs; induction xs with
    | nil =>
      intro base _ hN0
      change (levelNodeWf base n && true) = true
      change levelNodeWf (base + 0) n = true at hN0
      rw [Nat.add_zero] at hN0; rw [hN0]; rfl
    | cons x rest ih =>
      intro base hAx hN0
      unfold levelDagWfFrom at hAx
      have ⟨hx, hr⟩ := andTrueIff.mp hAx
      change (levelNodeWf base x && levelDagWfFrom (base + 1) (rest ++ [n])) = true
      rw [hx, Bool.true_and]
      have hEq : base + 1 + rest.length = base + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      exact ih (base + 1) hr (hEq.symm ▸ hN0)
  exact hAux lvls 0 hAll (by rw [Nat.zero_add]; exact hN)

private theorem levelNodeWfSuccIntro {i a : Nat} (ha : a < i) :
    levelNodeWf i { tag := 2, a := a, b := 0 } = true := by
  unfold levelNodeWf; dsimp only; rw [natBltTrueOfLt ha]; rfl

private theorem levelNodeWfImaxIntro {i a b : Nat} (ha : a < i) (hb : b < i) :
    levelNodeWf i { tag := 4, a := a, b := b } = true := by
  unfold levelNodeWf; dsimp only; rw [natBltTrueOfLt ha, natBltTrueOfLt hb]; rfl

theorem decodeLevelAppendSucc {lvls : List LevelNode} {a : Nat}
    (hWf : levelDagWf lvls = true) (hLen : lvls.length < maxLevelNodes) (ha : a < lvls.length) :
    decodeLevel (lvls ++ [{ tag := 2, a := a, b := 0 }]) lvls.length =
      .succ (decodeLevel lvls a) := by
  have hWf' := levelDagWfAppendNode hWf hLen (levelNodeWfSuccIntro ha)
  have hG : listGetOpt (lvls ++ [{ tag := 2, a := a, b := 0 }]) lvls.length = some { tag := 2, a := a, b := 0 } :=
    listGetOptAppendSelf lvls _
  rw [decodeLevelUnfold hWf' hG]
  dsimp only
  rw [decodeLevelAppendLeft hWf ha]

theorem decodeLevelAppendImax {lvls : List LevelNode} {a b : Nat}
    (hWf : levelDagWf lvls = true) (hLen : lvls.length < maxLevelNodes)
    (ha : a < lvls.length) (hb : b < lvls.length) :
    decodeLevel (lvls ++ [{ tag := 4, a := a, b := b }]) lvls.length =
      .imax (decodeLevel lvls a) (decodeLevel lvls b) := by
  have hWf' := levelDagWfAppendNode hWf hLen (levelNodeWfImaxIntro ha hb)
  have hG : listGetOpt (lvls ++ [{ tag := 4, a := a, b := b }]) lvls.length = some { tag := 4, a := a, b := b } :=
    listGetOptAppendSelf lvls _
  rw [decodeLevelUnfold hWf' hG]
  dsimp only
  rw [decodeLevelAppendLeft hWf ha, decodeLevelAppendLeft hWf hb]

/-- One-line universe conversion for `DHasType` with zero extra environment/context hypotheses. -/
theorem dHasTypeSortConv {env : DescIndEnv} {sig : DSig} {w : WallMask} {Γ : List DCtxEntry}
    {t : DTm} {l₁ l₂ : XingLevel}
    (hT : DHasType env sig w Γ t (.sort l₁)) (hEq : LevelEq l₁ l₂) :
    DHasType env sig w Γ t (.sort l₂) :=
  .conv hT (.sort l₂) (.symm (.sortLvl (levelEqSymm hEq)))

/-- Pure specification of `sort_of_core`: infers a `LevelNode` index for `Sort`/`Pi`/`Var`-of-`Sort`
    terms, extending `lvls` monotonically with fresh `succ`/`imax` nodes (capped at `maxLevelNodes`). -/
def sortOfDag (tms : List TmNode) (fuel : Nat) (lvls : List LevelNode)
    (ctx : List (Option Nat)) (tmIdx : Nat) : Option (List LevelNode × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match listGetOpt tms tmIdx with
    | none => none
    | some n =>
      match n.tag with
      | 0 =>
        if Nat.blt n.a ctx.length then
          match listGetOpt ctx (ctx.length - 1 - n.a) with
          | none => none
          | some optL =>
            match optL with
            | none => none
            | some lIdx =>
              if Nat.blt lIdx maxLevelNodes then some (lvls, lIdx) else none
        else none
      | t1 + 1 =>
        match t1 with
        | 0 =>
          if Nat.blt lvls.length maxLevelNodes then
            some (lvls ++ [{ tag := 2, a := n.a, b := 0 }], lvls.length)
          else none
        | t2 + 1 =>
          match t2 with
          | 0 => none
          | t3 + 1 =>
            match t3 with
            | 0 => none
            | t4 + 1 =>
              match t4 with
              | 0 =>
                if Nat.blt ctx.length maxCtxDepth then
                  match sortOfDag tms fuel lvls ctx n.a with
                  | none => none
                  | some (lvls1, l1) =>
                    let domSort : Option Nat :=
                      match listGetOpt tms n.a with
                      | some na => if natEq na.tag 1 then some na.a else none
                      | none => none
                    match sortOfDag tms fuel lvls1 (ctx ++ [domSort]) n.b with
                    | none => none
                    | some (lvls2, l2) =>
                      if Nat.blt lvls2.length maxLevelNodes then
                        some (lvls2 ++ [{ tag := 4, a := l1, b := l2 }], lvls2.length)
                      else none
                else none
              | _ + 1 => none

theorem sortOfDagZero (tms : List TmNode) (lvls : List LevelNode) (ctx : List (Option Nat)) (tmIdx : Nat) :
    sortOfDag tms 0 lvls ctx tmIdx = none := rfl

theorem sortOfDagSucc (tms : List TmNode) (fuel : Nat) (lvls : List LevelNode) (ctx : List (Option Nat)) (tmIdx : Nat) :
    sortOfDag tms (fuel + 1) lvls ctx tmIdx =
      match listGetOpt tms tmIdx with
      | none => none
      | some n =>
        match n.tag with
        | 0 =>
          if Nat.blt n.a ctx.length then
            match listGetOpt ctx (ctx.length - 1 - n.a) with
            | none => none
            | some optL =>
              match optL with
              | none => none
              | some lIdx =>
                if Nat.blt lIdx maxLevelNodes then some (lvls, lIdx) else none
          else none
        | t1 + 1 =>
          match t1 with
          | 0 =>
            if Nat.blt lvls.length maxLevelNodes then
              some (lvls ++ [{ tag := 2, a := n.a, b := 0 }], lvls.length)
            else none
          | t2 + 1 =>
            match t2 with
            | 0 => none
            | t3 + 1 =>
              match t3 with
              | 0 => none
              | t4 + 1 =>
                match t4 with
                | 0 =>
                  if Nat.blt ctx.length maxCtxDepth then
                    match sortOfDag tms fuel lvls ctx n.a with
                    | none => none
                    | some (lvls1, l1) =>
                      let domSort : Option Nat :=
                        match listGetOpt tms n.a with
                        | some na => if natEq na.tag 1 then some na.a else none
                        | none => none
                      match sortOfDag tms fuel lvls1 (ctx ++ [domSort]) n.b with
                      | none => none
                      | some (lvls2, l2) =>
                        if Nat.blt lvls2.length maxLevelNodes then
                          some (lvls2 ++ [{ tag := 4, a := l1, b := l2 }], lvls2.length)
                        else none
                  else none
                | _ + 1 => none := rfl

/-- Invariant tying our flat `ctx : List (Option Nat)` (oldest-first, matching `scratchCtx[0..d-1]`)
    to a declarative context `Γ : List DCtxEntry` (newest-first, as in `DHasType`). -/
def CtxSortAlign (lvls0 : List LevelNode) (ctx : List (Option Nat)) (Γ : List DCtxEntry) : Prop :=
  ctx.length = Γ.length ∧
  ∀ (k lIdx : Nat), k < ctx.length →
    listGetOpt ctx (ctx.length - 1 - k) = some (some lIdx) →
    lIdx < lvls0.length ∧ lookupTy Γ k = some (.sort (decodeLevel lvls0 lIdx))

theorem ctxSortAlignNil (lvls0 : List LevelNode) : CtxSortAlign lvls0 [] [] :=
  ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem natSubSuccSubZero (d : Nat) : d + 1 - 1 - 0 = d := by
  rw [addSubCancel, Nat.sub_zero]

theorem natSubSuccSubSucc (d k : Nat) : d + 1 - 1 - (k + 1) = d - 1 - k := by
  rw [addSubCancel, subSub, Nat.add_comm 1 k]

theorem ctxSortAlignPush {lvls0 : List LevelNode} {tms : List TmNode}
    {ctx : List (Option Nat)} {Γ : List DCtxEntry} {aIdx : Nat}
    (hTmWf : tmDagWf lvls0.length tms = true)
    (hA : aIdx < tms.length)
    (hAlign : CtxSortAlign lvls0 ctx Γ) :
    let domSort : Option Nat :=
      match listGetOpt tms aIdx with
      | some na => if natEq na.tag 1 then some na.a else none
      | none => none
    CtxSortAlign lvls0 (ctx ++ [domSort]) (.bind (decodeTm lvls0 tms aIdx) :: Γ) := by
  obtain ⟨na, hGna⟩ := listGetOptSomeOfLt tms aIdx hA
  dsimp only; rw [hGna]
  refine ⟨by rw [listLengthAppend]; exact congrArg (· + 1) hAlign.1, ?_⟩
  intro k lIdx hk hG
  rw [listLengthAppend] at hk hG
  change k < ctx.length + 1 at hk
  change listGetOpt (ctx ++ [if natEq na.tag 1 then some na.a else none]) (ctx.length + 1 - 1 - k) = some (some lIdx) at hG
  cases k with
  | zero =>
    rw [natSubSuccSubZero, listGetOptAppendSelf] at hG
    cases hT1 : natEq na.tag 1 with
    | false => rw [hT1, if_neg Bool.noConfusion] at hG; cases hG
    | true =>
      rw [hT1, if_pos rfl] at hG; injection hG with hOpt; injection hOpt with hL; rw [← hL]
      have hTag1 : na.tag = 1 := natEqTrueEq hT1
      have hNWf := tmDagWfNode hTmWf hGna
      unfold tmNodeWf at hNWf; rw [hTag1] at hNWf
      have hALt : na.a < lvls0.length := natBltTrueIff.mp hNWf
      have hDecA : decodeTm lvls0 tms aIdx = .sort (decodeLevel lvls0 na.a) := by
        rw [decodeTmUnfold hTmWf hGna, hTag1]
      rw [hDecA]
      exact ⟨hALt, rfl⟩
  | succ k' =>
    have hk' : k' < ctx.length := Nat.lt_of_succ_lt_succ hk
    have hSubLt : ctx.length - 1 - k' < ctx.length := by
      cases hC : ctx.length with
      | zero => rw [hC] at hk'; exact absurd hk' (Nat.not_lt_zero _)
      | succ d =>
        rw [Nat.succ_sub_one]; exact Nat.lt_of_le_of_lt (Nat.sub_le d k') (Nat.lt_succ_self d)
    rw [natSubSuccSubSucc, listGetOptAppendLeft ctx _ _ hSubLt] at hG
    have ⟨hLt, hLk⟩ := hAlign.2 k' lIdx hk' hG
    refine ⟨hLt, ?_⟩
    change (lookupTy Γ k').map (shift 1 0) = some (.sort (decodeLevel lvls0 lIdx))
    rw [hLk]; rfl

/-- Pure semantic soundness of `sortOfDag`: whenever `sortOfDag` returns `some (lvls', outLvl)`,
    `lvls'` is a well-formed monotonic extension of `lvls`, `outLvl < lvls'.length`, AND
    `DHasType env sig w Γ (decodeTm lvls0 tms tmIdx) (.sort (decodeLevel lvls' outLvl))` holds
    for EVERY `env`, `sig`, `w`! -/
theorem sortOfDagSound (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (lvls0 : List LevelNode) (tms : List TmNode)
    (hLvl0Wf : levelDagWf lvls0 = true)
    (hTmWf : tmDagWf lvls0.length tms = true) :
    ∀ (fuel : Nat) (lvls : List LevelNode) (extra0 : List LevelNode)
      (ctx : List (Option Nat)) (Γ : List DCtxEntry) (tmIdx : Nat)
      (lvls' : List LevelNode) (outLvl : Nat),
      lvls = lvls0 ++ extra0 →
      levelDagWf lvls = true →
      CtxSortAlign lvls0 ctx Γ →
      tmIdx < tms.length →
      sortOfDag tms fuel lvls ctx tmIdx = some (lvls', outLvl) →
      (∃ extra, lvls' = lvls ++ extra) ∧
      levelDagWf lvls' = true ∧
      outLvl < lvls'.length ∧
      DHasType env sig w Γ (decodeTm lvls0 tms tmIdx) (.sort (decodeLevel lvls' outLvl)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; rw [sortOfDagZero] at h; cases h
  | succ fuel ih =>
    intro lvls extra0 ctx Γ tmIdx lvls' outLvl hExt0 hLvlWf hAlign hTmIdx hRun
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms tmIdx hTmIdx
    have hNWf := tmDagWfNode hTmWf hGn
    rw [sortOfDagSucc] at hRun
    rw [hGn] at hRun; dsimp only at hRun
    have hLvl0Le : lvls0.length ≤ lvls.length := by
      rw [hExt0, listLengthAppend]; exact Nat.le_add_right _ _
    cases hT0 : natEq n.tag 0 with
    | true =>
      have hT : n.tag = 0 := natEqSound hT0
      rw [hT] at hRun; dsimp only at hRun
      cases hInCtx : Nat.blt n.a ctx.length with
      | false => rw [hInCtx, if_neg Bool.noConfusion] at hRun; cases hRun
      | true =>
        rw [hInCtx, if_pos rfl] at hRun
        cases hGCtx : listGetOpt ctx (ctx.length - 1 - n.a) with
        | none => rw [hGCtx] at hRun; cases hRun
        | some optL =>
          rw [hGCtx] at hRun
          cases optL with
          | none => cases hRun
          | some lIdx =>
            dsimp only at hRun
            cases hLt128 : Nat.blt lIdx maxLevelNodes with
            | false => rw [hLt128, if_neg Bool.noConfusion] at hRun; cases hRun
            | true =>
              rw [hLt128, if_pos rfl] at hRun
              injection hRun with hPair; injection hPair with hL' hO'
              rw [← hL', ← hO']
              have ⟨hLIdx0, hLk⟩ := hAlign.2 n.a lIdx (natBltTrueIff.mp hInCtx) hGCtx
              have hDecVar : decodeTm lvls0 tms tmIdx = .var n.a := by
                rw [decodeTmUnfold hTmWf hGn, hT]
              have hDecLvl : decodeLevel lvls lIdx = decodeLevel lvls0 lIdx := by
                rw [hExt0]; exact decodeLevelAppendLeft hLvl0Wf hLIdx0
              refine ⟨⟨[], (listAppendNil lvls).symm⟩, hLvlWf, Nat.lt_of_lt_of_le hLIdx0 hLvl0Le, ?_⟩
              rw [hDecVar, hDecLvl]
              exact DHasType.var hLk
    | false =>
      cases hT1 : natEq n.tag 1 with
      | true =>
        have hT : n.tag = 1 := natEqSound hT1
        rw [hT] at hRun; dsimp only at hRun
        cases hCap : Nat.blt lvls.length maxLevelNodes with
        | false => rw [hCap, if_neg Bool.noConfusion] at hRun; cases hRun
        | true =>
          rw [hCap, if_pos rfl] at hRun
          injection hRun with hPair; injection hPair with hL' hO'
          rw [← hL', ← hO']
          unfold tmNodeWf at hNWf; rw [hT] at hNWf
          have hALt0 : n.a < lvls0.length := natBltTrueIff.mp hNWf
          have hALt : n.a < lvls.length := Nat.lt_of_lt_of_le hALt0 hLvl0Le
          have hWf' := levelDagWfAppendNode hLvlWf (natBltTrueIff.mp hCap) (levelNodeWfSuccIntro hALt)
          have hDecSort : decodeTm lvls0 tms tmIdx = .sort (decodeLevel lvls0 n.a) := by
            rw [decodeTmUnfold hTmWf hGn, hT]
          have hDecNew : decodeLevel (lvls ++ [{ tag := 2, a := n.a, b := 0 }]) lvls.length =
              .succ (decodeLevel lvls0 n.a) := by
            rw [decodeLevelAppendSucc hLvlWf (natBltTrueIff.mp hCap) hALt, hExt0, decodeLevelAppendLeft hLvl0Wf hALt0]
          refine ⟨⟨[{ tag := 2, a := n.a, b := 0 }], rfl⟩, hWf', by rw [listLengthAppend]; exact Nat.lt_succ_self _, ?_⟩
          rw [hDecSort, hDecNew]
          exact DHasType.sort (decodeLevel lvls0 n.a)
      | false =>
        cases hT4 : natEq n.tag 4 with
        | false =>
          cases hTag : n.tag with
          | zero => rw [hTag] at hT0; exact Bool.noConfusion hT0
          | succ t1 =>
            cases t1 with
            | zero => rw [hTag] at hT1; exact Bool.noConfusion hT1
            | succ t2 =>
              cases t2 with
              | zero => rw [hTag] at hRun; cases hRun
              | succ t3 =>
                cases t3 with
                | zero => rw [hTag] at hRun; cases hRun
                | succ t4 =>
                  cases t4 with
                  | zero => rw [hTag] at hT4; exact Bool.noConfusion hT4
                  | succ _ => rw [hTag] at hRun; cases hRun
        | true =>
          have hT : n.tag = 4 := natEqSound hT4
          rw [hT] at hRun; dsimp only at hRun
          unfold tmNodeWf at hNWf; rw [hT] at hNWf
          have ⟨ha, hb⟩ := andTrueIff.mp hNWf
          have hALtTm : n.a < tms.length := Nat.lt_trans (natBltTrueIff.mp ha) hTmIdx
          have hBLtTm : n.b < tms.length := Nat.lt_trans (natBltTrueIff.mp hb) hTmIdx
          cases hD : Nat.blt ctx.length maxCtxDepth with
          | false => rw [hD, if_neg Bool.noConfusion] at hRun; cases hRun
          | true =>
            rw [hD, if_pos rfl] at hRun
            cases hA : sortOfDag tms fuel lvls ctx n.a with
            | none => rw [hA] at hRun; cases hRun
            | some p1 =>
              rw [hA] at hRun
              cases p1 with
              | mk lvls1 l1 =>
                dsimp only at hRun
                have ⟨⟨ex1, hEx1⟩, hWf1, hL1Lt, hTyA⟩ :=
                  ih lvls extra0 ctx Γ n.a lvls1 l1 hExt0 hLvlWf hAlign hALtTm hA
                have hExt1 : lvls1 = lvls0 ++ (extra0 ++ ex1) := by rw [hEx1, hExt0, listAppendAssoc]
                have hAlignB := ctxSortAlignPush hTmWf hALtTm hAlign
                cases hB : sortOfDag tms fuel lvls1 (ctx ++ [match listGetOpt tms n.a with | some na => if natEq na.tag 1 then some na.a else none | none => none]) n.b with
                | none => rw [hB] at hRun; cases hRun
                | some p2 =>
                  rw [hB] at hRun
                  cases p2 with
                  | mk lvls2 l2 =>
                    dsimp only at hRun
                    have ⟨⟨ex2, hEx2⟩, hWf2, hL2Lt, hTyB⟩ :=
                      ih lvls1 (extra0 ++ ex1) _ (.bind (decodeTm lvls0 tms n.a) :: Γ) n.b lvls2 l2 hExt1 hWf1 hAlignB hBLtTm hB
                    cases hCap2 : Nat.blt lvls2.length maxLevelNodes with
                    | false => rw [hCap2, if_neg Bool.noConfusion] at hRun; cases hRun
                    | true =>
                      rw [hCap2, if_pos rfl] at hRun
                      injection hRun with hPair; injection hPair with hL' hO'
                      rw [← hL', ← hO']
                      have hL1Lt2 : l1 < lvls2.length := by
                        rw [hEx2, listLengthAppend]; exact Nat.lt_of_lt_of_le hL1Lt (Nat.le_add_right _ _)
                      have hWf' := levelDagWfAppendNode hWf2 (natBltTrueIff.mp hCap2) (levelNodeWfImaxIntro hL1Lt2 hL2Lt)
                      have hDecPi : decodeTm lvls0 tms tmIdx = .pi (decodeTm lvls0 tms n.a) (decodeTm lvls0 tms n.b) := by
                        rw [decodeTmUnfold hTmWf hGn, hT]
                      have hDecL1 : decodeLevel lvls2 l1 = decodeLevel lvls1 l1 := by
                        rw [hEx2]; exact decodeLevelAppendLeft hWf1 hL1Lt
                      have hDecNew : decodeLevel (lvls2 ++ [{ tag := 4, a := l1, b := l2 }]) lvls2.length =
                          .imax (decodeLevel lvls1 l1) (decodeLevel lvls2 l2) := by
                        rw [decodeLevelAppendImax hWf2 (natBltTrueIff.mp hCap2) hL1Lt2 hL2Lt, hDecL1]
                      refine ⟨⟨ex1 ++ ex2 ++ [{ tag := 4, a := l1, b := l2 }], ?_⟩, hWf',
                        by rw [listLengthAppend]; exact Nat.lt_succ_self _, ?_⟩
                      · rw [hEx2, hEx1, listAppendAssoc lvls ex1 ex2, listAppendAssoc lvls (ex1 ++ ex2) _]
                      · rw [hDecPi, hDecNew]
                        exact DHasType.pi hTyA hTyB

/-! ## 2. Compiled WASM Functions: `sort_of_core`, `xing_check_prop_type`, `xing_check_sort_eq` -/

/-- Linear memory holds `ctx : List (Option Nat)` at `scratchCtx` (`0..ctx.length-1`),
    encoding `some l` as `l` (`< maxLevelNodes`) and `none` as `noneMaskSentinel` (`65536`). -/
def memHasCtxSort (mem : WMem) (ctx : List (Option Nat)) : Prop :=
  ∀ i opt, listGetOpt ctx i = some opt →
    match opt with
    | some l => l < maxLevelNodes ∧ loadU64LE mem (scratchCtx + i * 8) = some l
    | none => loadU64LE mem (scratchCtx + i * 8) = some noneMaskSentinel

theorem memHasCtxSortPreserved {m1 m2 : WMem} {ctx : List (Option Nat)}
    (_hLen : ctx.length ≤ maxCtxDepth)
    (hPres : memPreservesRange m1 m2 scratchCtx (scratchCtx + ctx.length * 8))
    (hCtx : memHasCtxSort m1 ctx) :
    memHasCtxSort m2 ctx := by
  intro i opt hGi
  have hi : i < ctx.length := listGetOptSomeLt ctx i opt hGi
  have hEnd : scratchCtx + i * 8 + 8 ≤ scratchCtx + ctx.length * 8 := by
    have h1 : (i + 1) * 8 ≤ ctx.length * 8 := Nat.mul_le_mul_right 8 hi
    rw [Nat.succ_mul] at h1; rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 scratchCtx
  have hEq := hPres (scratchCtx + i * 8) (Nat.le_add_right scratchCtx _) hEnd
  have h1 := hCtx i opt hGi
  cases opt with
  | none => rw [hEq]; exact h1
  | some l => rw [hEq]; exact h1

-- `sort_of_core(tmPtr, tmIdx, ctxDepth, depthFuel, outLvlPtr) -> i64` (`fnIdx 29`, `typeIdx 4`)
-- Params: 0=tmPtr, 1=tmIdx, 2=ctxDepth, 3=depthFuel, 4=outLvlPtr (all i32).
-- Locals: 5=addr(i32), 6=tag(i64), 7=a64(i64), 8=a32(i32), 9=b32(i32), 10=next64(i64),
--         11=next32(i32), 12=lvlAddr(i32), 13=slot1(i32), 14=l1(i64), 15=l2(i64), 16=ctxVal(i64).
def wasmSortOfVarBranch : List WInstr :=
  [ .localGet 7, .i64Const maxCtxDepth, .i64GeU,
    .localGet 8, .localGet 2, .i32GeU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i32Const scratchCtx,
    .localGet 2, .i32Const 1, .i32Sub, .localGet 8, .i32Sub,
    .i32Const 8, .i32Mul, .i32Add,
    .i64Load 0, .localTee 16,
    .i64Const maxLevelNodes, .i64GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 4, .localGet 16, .i64Store 0,
    .i64Const 1, .ret ]

def wasmSortOfSortBranch : List WInstr :=
  [ .i32Const scratchNextLvl, .i64Load 0, .localTee 10,
    .i64Const maxLevelNodes, .i64GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 10, .i32WrapI64, .localSet 11 ] ++
  wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize ++
  [ .localTee 12, .i64Const 2, .i64Store 0,
    .localGet 12, .localGet 7, .i64Store 8,
    .localGet 12, .i64Const 0, .i64Store 16,
    .i32Const scratchNextLvl, .localGet 10, .i64Const 1, .i64Add, .i64Store 0,
    .localGet 4, .localGet 10, .i64Store 0,
    .i64Const 1, .ret ]

def wasmSortOfPiBranch : List WInstr :=
  [ .localGet 2, .i32Const maxCtxDepth, .i32GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
    .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
    .call fnIdxSortOfCore, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 13, .i64Load 0, .localSet 14 ] ++
  wasmIdxAddr 0 8 tmNodeSize ++
  [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
    .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
    .localSet 16 ] ++
  wasmConstIdxAddr scratchCtx 2 8 ++
  [ .localGet 16, .i64Store 0,
    .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
    .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add,
    .call fnIdxSortOfCore, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 13, .i64Load 8, .localSet 15,
    .i32Const scratchNextLvl, .i64Load 0, .localTee 10,
    .i64Const maxLevelNodes, .i64GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 10, .i32WrapI64, .localSet 11 ] ++
  wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize ++
  [ .localTee 12, .i64Const 4, .i64Store 0,
    .localGet 12, .localGet 14, .i64Store 8,
    .localGet 12, .localGet 15, .i64Store 16,
    .i32Const scratchNextLvl, .localGet 10, .i64Const 1, .i64Add, .i64Store 0,
    .localGet 4, .localGet 10, .i64Store 0,
    .i64Const 1, .ret ]

def wasmSortOfCoreBody : List WInstr :=
  [ .localGet 3, .i32Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++
  wasmIdxAddr 0 1 tmNodeSize ++
  [ .localTee 5, .i64Load 0, .localSet 6,
    .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
    .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9,
    .localGet 6, .i64Eqz, .ifElse .empty wasmSortOfVarBranch [],
    .localGet 6, .i64Const 1, .i64Eq, .ifElse .empty wasmSortOfSortBranch [],
    .localGet 6, .i64Const 4, .i64Eq, .ifElse .empty wasmSortOfPiBranch [],
    .i64Const 0 ]

def fnSortOfCore : WFunc :=
  { typeIdx := 4, locals := [.i32, .i64, .i64, .i32, .i32, .i64, .i32, .i32, .i32, .i64, .i64, .i64],
    body := wasmSortOfCoreBody }

-- Helper: copy `numLvl` level nodes from `lvlPtr` (local 0) to `scratchLevelTmp`, counting `next64` in `nextLocal`.
def wasmCopyLvlsStep (iLoc srcLoc dstLoc nextLoc : Nat) : List WInstr :=
  wasmIdxAddr 0 iLoc levelNodeSize ++ [ .localSet srcLoc ] ++
  wasmConstIdxAddr scratchLevelTmp iLoc levelNodeSize ++
  [ .localTee dstLoc, .localGet srcLoc, .i64Load 0, .i64Store 0,
    .localGet dstLoc, .localGet srcLoc, .i64Load 8, .i64Store 8,
    .localGet dstLoc, .localGet srcLoc, .i64Load 16, .i64Store 16,
    .localGet nextLoc, .i64Const 1, .i64Add, .localSet nextLoc ]

-- `xing_check_prop_type(lvlPtr, numLvl, tmPtr, numTm, rootIdx) -> i64` (`fnIdx 30`, `typeIdx 4`)
-- Params: 0=lvlPtr, 1=numLvl, 2=tmPtr, 3=numTm, 4=rootIdx.
-- Locals: 5=i(i32), 6=src(i32), 7=dst(i32), 8=next64(i64), 9=next32(i32), 10=outLvl(i32).
def wasmXingCheckPropBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 4, .localGet 3, .i32GeU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i64Const 0, .localSet 8 ] ++
  wasmForLoop 5 1 (wasmCopyLvlsStep 5 6 7 8) ++
  [ .i32Const scratchNextLvl, .localGet 8, .i64Store 0,
    .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut,
    .call fnIdxSortOfCore, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 9,
    .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 10,
    .i32Const scratchLevelTmp, .localGet 9, .localGet 10,
    .call fnIdxLevelIsAlwaysZeroCore ]

def fnXingCheckPropType : WFunc :=
  { typeIdx := 4, locals := [.i32, .i32, .i32, .i64, .i32, .i32], body := wasmXingCheckPropBody }

-- `xing_check_sort_eq(lvlPtr, numLvl, tmPtr, numTm, rootIdx, expectedLvl) -> i64` (`fnIdx 31`, `typeIdx 12`)
-- Params: 0=lvlPtr, 1=numLvl, 2=tmPtr, 3=numTm, 4=rootIdx, 5=expectedLvl.
-- Locals: 6=i(i32), 7=src(i32), 8=dst(i32), 9=next64(i64), 10=next32(i32), 11=outLvl(i32), 12=r1(i64).
def wasmXingCheckSortEqBody : List WInstr :=
  [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 4, .localGet 3, .i32GeU,
    .localGet 5, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i64Const 0, .localSet 9 ] ++
  wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9) ++
  [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
    .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut,
    .call fnIdxSortOfCore, .i64Eqz,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 10,
    .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 11,
    .i32Const scratchLevelTmp, .localGet 10, .localGet 11, .localGet 5,
    .call fnIdxLevelLeqCore, .localTee 12,
    .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 12, .i64Const 1, .i64Eq, .ifElse .empty [ .i64Const 1, .ret ] [],
    .i32Const scratchLevelTmp, .localGet 10, .localGet 5, .localGet 11,
    .call fnIdxLevelLeqCore ]

def fnXingCheckSortEq : WFunc :=
  { typeIdx := 12, locals := [.i32, .i32, .i32, .i64, .i32, .i32, .i64], body := wasmXingCheckSortEqBody }

/-! ## 3. Exact Refinement Proofs -/

def TypeCallsReady (mod : WModule) : Prop :=
  LevelCoreCallsReady mod ∧
  listGetOpt mod.types 3 = some { params := [.i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 4 = some { params := [.i32, .i32, .i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 5 = some { params := [.i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.types 11 = some { params := [.i32, .i32, .i32, .i32], results := [.i64] } ∧
  listGetOpt mod.funcs fnIdxValidateLevelDag = some fnValidateLevelDag ∧
  listGetOpt mod.funcs fnIdxValidateTmDag = some fnValidateTmDag ∧
  listGetOpt mod.funcs fnIdxLevelLeqCore = some fnLevelLeqCore ∧
  listGetOpt mod.funcs fnIdxLevelIsAlwaysZeroCore = some fnLevelIsAlwaysZeroCore ∧
  listGetOpt mod.funcs fnIdxSortOfCore = some fnSortOfCore

private theorem execCallI64_5i32 {mod : WModule} {fIdx : Nat} {fn : WFunc}
    (hFn : listGetOpt mod.funcs fIdx = some fn)
    (hTy : listGetOpt mod.types fn.typeIdx = some { params := [.i32, .i32, .i32, .i32, .i32], results := [.i64] })
    (fuel a0 a1 a2 a3 a4 : Nat) (rest locals : List WVal) (mem memOut : WMem) (res : Nat)
    (hBody : ∃ lsOut,
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
      execInstrs mod fuel { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) :
    execInstrs mod (fuel + 1)
      { stack := .i32 a4 :: .i32 a3 :: .i32 a2 :: .i32 a1 :: .i32 a0 :: rest, locals := locals, mem := mem }
      [.call fIdx] =
      .normal { stack := .i64 res :: rest, locals := locals, mem := memOut } := by
  rw [execCall, hFn]; dsimp only
  rw [hTy]; dsimp only
  change (match execInstrs mod fuel
      { stack := [], locals := [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4] ++ fn.locals.map wValDefault, mem := mem } fn.body with
    | .normal _ => _ | .ret _ => _ | .branch _ _ => _ | .trap => WStepResult.trap | .outOfFuel => WStepResult.outOfFuel) = _
  obtain ⟨_, hDisj⟩ := hBody
  cases hDisj with
  | inl hN => rw [hN]; rfl
  | inr hR => rw [hR]; rfl

/-- Helper: storing a single `LevelNode` at `scratchLevelTmp + lvls.length * 24` extends `memHasLevelDag`
    while preserving `[0, xingCallerEnd)` and `[scratchCtx, scratchCtx + 256)`. -/
private theorem storeLevelNodeExtend {m : WMem} {lvls : List LevelNode} {n : LevelNode}
    (hPages : 1 ≤ m.pages) (hLen : lvls.length < maxLevelNodes)
    (hTag : n.tag < u64Mod) (hA : n.a < u64Mod) (hB : n.b < u64Mod)
    (hDag : memHasLevelDag m scratchLevelTmp lvls) :
    let base := scratchLevelTmp + lvls.length * levelNodeSize
    ∃ m1 m2 m3,
      storeU64LE m base n.tag = some m1 ∧
      storeU64LE m1 (base + 8) n.a = some m2 ∧
      storeU64LE m2 (base + 16) n.b = some m3 ∧
      m3.pages = m.pages ∧
      memPreservesRange m m3 0 scratchLevelTmp ∧
      memPreservesRange m m3 scratchNextLvl xingPageBytes ∧
      memHasLevelDag m3 scratchLevelTmp (lvls ++ [n]) := by
  dsimp only
  have hBnd24 : lvls.length * levelNodeSize + levelNodeSize ≤ maxLevelNodes * levelNodeSize := by
    have h1 : (lvls.length + 1) * levelNodeSize ≤ maxLevelNodes * levelNodeSize := Nat.mul_le_mul_right levelNodeSize hLen
    rw [Nat.succ_mul] at h1; exact h1
  have hEndAll : scratchLevelTmp + lvls.length * levelNodeSize + levelNodeSize ≤ scratchNextLvl :=
    Nat.le_trans (Nat.add_assoc scratchLevelTmp (lvls.length * levelNodeSize) levelNodeSize ▸ Nat.add_le_add_left hBnd24 scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)
  have hB0 : scratchLevelTmp + lvls.length * levelNodeSize + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) (Nat.le_trans hEndAll (natBleTrueIff 59776 65536 |>.mp rfl))
  have hB1 : scratchLevelTmp + lvls.length * levelNodeSize + 8 + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc (scratchLevelTmp + lvls.length * levelNodeSize) 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) (Nat.le_trans hEndAll (natBleTrueIff 59776 65536 |>.mp rfl))
  have hB2 : scratchLevelTmp + lvls.length * levelNodeSize + 16 + 8 ≤ xingPageBytes :=
    Nat.le_trans (Nat.add_assoc (scratchLevelTmp + lvls.length * levelNodeSize) 16 8 ▸ hEndAll) (natBleTrueIff 59776 65536 |>.mp rfl)
  obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk hPages hB0
  obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk (hPg1.symm ▸ hPages) hB1
  obtain ⟨m3, hS3, hPg3⟩ := storeU64LEPageOk ((hPg2.trans hPg1).symm ▸ hPages) hB2
  have hLo1 : memPreservesRange m m1 0 scratchLevelTmp := memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right scratchLevelTmp _))
  have hLo2 : memPreservesRange m1 m2 0 scratchLevelTmp := memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_trans (Nat.le_add_right scratchLevelTmp _) (Nat.le_add_right _ 8)))
  have hLo3 : memPreservesRange m2 m3 0 scratchLevelTmp := memPreservesRangeStoreDisj hS3 (Or.inr (Nat.le_trans (Nat.le_add_right scratchLevelTmp _) (Nat.le_add_right _ 16)))
  have hHi1 : memPreservesRange m m1 scratchNextLvl xingPageBytes := memPreservesRangeStoreDisj hS1 (Or.inl (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) hEndAll))
  have hHi2 : memPreservesRange m1 m2 scratchNextLvl xingPageBytes := memPreservesRangeStoreDisj hS2 (Or.inl (Nat.le_trans (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) hEndAll))
  have hHi3 : memPreservesRange m2 m3 scratchNextLvl xingPageBytes := memPreservesRangeStoreDisj hS3 (Or.inl (Nat.add_assoc _ 16 8 ▸ hEndAll))
  refine ⟨m1, m2, m3, hS1, hS2, hS3, hPg3.trans (hPg2.trans hPg1),
    memPreservesRangeTrans hLo1 (memPreservesRangeTrans hLo2 hLo3),
    memPreservesRangeTrans hHi1 (memPreservesRangeTrans hHi2 hHi3), ?_⟩
  intro j nj hGj
  have hjLt : j < (lvls ++ [n]).length := listGetOptSomeLt _ j nj hGj
  rw [listLengthAppend] at hjLt
  cases Nat.lt_or_ge j lvls.length with
  | inl hLt =>
    rw [listGetOptAppendLeft lvls [n] j hLt] at hGj
    have hPrev := hDag j nj hGj
    have hDisjJ : scratchLevelTmp + j * levelNodeSize + levelNodeSize ≤ scratchLevelTmp + lvls.length * levelNodeSize := by
      have h1 : (j + 1) * levelNodeSize ≤ lvls.length * levelNodeSize := Nat.mul_le_mul_right levelNodeSize hLt
      rw [Nat.succ_mul] at h1; rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 scratchLevelTmp
    have hPresJ : memPreservesRange m m3 (scratchLevelTmp + j * levelNodeSize) (scratchLevelTmp + j * levelNodeSize + levelNodeSize) :=
      memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr hDisjJ))
        (memPreservesRangeTrans (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_trans hDisjJ (Nat.le_add_right _ 8))))
          (memPreservesRangeStoreDisj hS3 (Or.inr (Nat.le_trans hDisjJ (Nat.le_add_right _ 16)))))
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_zero, hPresJ _ (Nat.le_refl _) (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _)]
      have h0 := hPrev.1; rw [Nat.add_zero] at h0; exact h0
    · rw [hPresJ _ (Nat.le_add_right _ 8) (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _)]; exact hPrev.2.1
    · rw [hPresJ _ (Nat.le_add_right _ 16) (Nat.add_assoc _ 16 8 ▸ Nat.le_refl _)]; exact hPrev.2.2
  | inr hGe =>
    have hEqJ : j = lvls.length := Nat.le_antisymm (Nat.le_of_lt_succ hjLt) hGe
    subst hEqJ; rw [listGetOptAppendSelf] at hGj; injection hGj with hNj; rw [← hNj]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_zero, loadU64LEStoreU64LEDisjoint hS3 (Or.inr (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _)),
          loadU64LEStoreU64LEDisjoint hS2 (Or.inr (Nat.le_refl _)),
          loadU64LEStoreU64LESelf hS1, i64MaskId hTag]
    · rw [loadU64LEStoreU64LEDisjoint hS3 (Or.inr (Nat.add_assoc _ 8 8 ▸ Nat.le_refl _)),
          loadU64LEStoreU64LESelf hS2, i64MaskId hA]
    · rw [loadU64LEStoreU64LESelf hS3, i64MaskId hB]

/-- Pure well-formedness & monotonicity of `sortOfDag` (independent of `DHasType`). -/
theorem sortOfDagWfMono (numLvl0 : Nat) (tms : List TmNode) (hTmWf : tmDagWf numLvl0 tms = true) :
    ∀ (fuel : Nat) (lvls : List LevelNode) (ctx : List (Option Nat)) (tmIdx : Nat)
      (lvls' : List LevelNode) (outLvl : Nat),
      numLvl0 ≤ lvls.length →
      levelDagWf lvls = true →
      (∀ i l, listGetOpt ctx i = some (some l) → l < numLvl0) →
      tmIdx < tms.length →
      sortOfDag tms fuel lvls ctx tmIdx = some (lvls', outLvl) →
      lvls.length ≤ lvls'.length ∧ levelDagWf lvls' = true ∧ outLvl < lvls'.length
  | 0, _, _, _, _, _, _, _, _, _, h => by rw [sortOfDagZero] at h; cases h
  | fuel + 1, lvls, ctx, tmIdx, lvls', outLvl, hN0, hWf, hCtxBnd, hTmIdx, hRun => by
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms tmIdx hTmIdx
    have hNWf := tmDagWfNode hTmWf hGn
    rw [sortOfDagSucc] at hRun; rw [hGn] at hRun; dsimp only at hRun
    match hT : n.tag with
    | 0 =>
      rw [hT] at hRun; dsimp only at hRun
      cases hIn : Nat.blt n.a ctx.length with
      | false => rw [hIn, if_neg Bool.noConfusion] at hRun; cases hRun
      | true =>
        rw [hIn, if_pos rfl] at hRun
        cases hG : listGetOpt ctx (ctx.length - 1 - n.a) with
        | none => rw [hG] at hRun; cases hRun
        | some opt =>
          rw [hG] at hRun
          cases opt with
          | none => cases hRun
          | some l =>
            dsimp only at hRun
            cases hLt : Nat.blt l maxLevelNodes with
            | false => rw [hLt, if_neg Bool.noConfusion] at hRun; cases hRun
            | true =>
              rw [hLt, if_pos rfl] at hRun
              injection hRun with hP; injection hP with hL hO; rw [← hL, ← hO]
              exact ⟨Nat.le_refl _, hWf, Nat.lt_of_lt_of_le (hCtxBnd _ l hG) hN0⟩
    | 1 =>
      rw [hT] at hRun; dsimp only at hRun
      cases hCap : Nat.blt lvls.length maxLevelNodes with
      | false => rw [hCap, if_neg Bool.noConfusion] at hRun; cases hRun
      | true =>
        rw [hCap, if_pos rfl] at hRun
        injection hRun with hP; injection hP with hL hO; rw [← hL, ← hO]
        unfold tmNodeWf at hNWf; rw [hT] at hNWf
        have hALt : n.a < lvls.length := Nat.lt_of_lt_of_le (natBltTrueIff.mp hNWf) hN0
        exact ⟨by rw [listLengthAppend]; exact Nat.le_succ _,
          levelDagWfAppendNode hWf (natBltTrueIff.mp hCap) (levelNodeWfSuccIntro hALt),
          by rw [listLengthAppend]; exact Nat.lt_succ_self _⟩
    | 4 =>
      rw [hT] at hRun; dsimp only at hRun
      unfold tmNodeWf at hNWf; rw [hT] at hNWf
      have ⟨ha, hb⟩ := andTrueIff.mp hNWf
      have hALt : n.a < tms.length := Nat.lt_trans (natBltTrueIff.mp ha) hTmIdx
      have hBLt : n.b < tms.length := Nat.lt_trans (natBltTrueIff.mp hb) hTmIdx
      cases hD : Nat.blt ctx.length maxCtxDepth with
      | false => rw [hD, if_neg Bool.noConfusion] at hRun; cases hRun
      | true =>
        rw [hD, if_pos rfl] at hRun
        cases hA : sortOfDag tms fuel lvls ctx n.a with
        | none => rw [hA] at hRun; cases hRun
        | some p1 =>
          rw [hA] at hRun; cases p1 with
          | mk lvls1 l1 =>
            dsimp only at hRun
            have ⟨hLen1, hWf1, hL1Lt⟩ := sortOfDagWfMono numLvl0 tms hTmWf fuel lvls ctx n.a lvls1 l1 hN0 hWf hCtxBnd hALt hA
            have hCtxBnd' : ∀ i l,
                listGetOpt (ctx ++ [match listGetOpt tms n.a with | some na => if natEq na.tag 1 then some na.a else none | none => none]) i = some (some l) →
                l < numLvl0 := by
              intro i l hGi
              have hiLt := listGetOptSomeLt _ i _ hGi; rw [listLengthAppend] at hiLt
              cases Nat.lt_or_ge i ctx.length with
              | inl hLt => rw [listGetOptAppendLeft ctx _ i hLt] at hGi; exact hCtxBnd i l hGi
              | inr hGe =>
                have hEq : i = ctx.length := Nat.le_antisymm (Nat.le_of_lt_succ hiLt) hGe
                subst hEq; rw [listGetOptAppendSelf] at hGi; injection hGi with hOpt
                obtain ⟨na, hGna⟩ := listGetOptSomeOfLt tms n.a hALt
                rw [hGna] at hOpt; dsimp only at hOpt
                cases hT1 : natEq na.tag 1 with
                | false => rw [hT1, if_neg Bool.noConfusion] at hOpt; cases hOpt
                | true =>
                  rw [hT1, if_pos rfl] at hOpt; injection hOpt with hL; rw [← hL]
                  have hNaWf := tmDagWfNode hTmWf hGna; unfold tmNodeWf at hNaWf
                  rw [natEqTrueEq hT1] at hNaWf; exact natBltTrueIff.mp hNaWf
            cases hB : sortOfDag tms fuel lvls1 _ n.b with
            | none => rw [hB] at hRun; cases hRun
            | some p2 =>
              rw [hB] at hRun; cases p2 with
              | mk lvls2 l2 =>
                dsimp only at hRun
                have ⟨hLen2, hWf2, hL2Lt⟩ := sortOfDagWfMono numLvl0 tms hTmWf fuel lvls1 _ n.b lvls2 l2 (Nat.le_trans hN0 hLen1) hWf1 hCtxBnd' hBLt hB
                cases hCap2 : Nat.blt lvls2.length maxLevelNodes with
                | false => rw [hCap2, if_neg Bool.noConfusion] at hRun; cases hRun
                | true =>
                  rw [hCap2, if_pos rfl] at hRun
                  injection hRun with hP; injection hP with hL hO; rw [← hL, ← hO]
                  have hL1Lt2 : l1 < lvls2.length := Nat.lt_of_lt_of_le hL1Lt hLen2
                  exact ⟨by rw [listLengthAppend]; exact Nat.le_trans (Nat.le_trans hLen1 hLen2) (Nat.le_succ _),
                    levelDagWfAppendNode hWf2 (natBltTrueIff.mp hCap2) (levelNodeWfImaxIntro hL1Lt2 hL2Lt),
                    by rw [listLengthAppend]; exact Nat.lt_succ_self _⟩
    | 2 => rw [hT] at hRun; cases hRun
    | 3 => rw [hT] at hRun; cases hRun
    | 5 => rw [hT] at hRun; cases hRun
    | 6 => rw [hT] at hRun; cases hRun
    | 7 => rw [hT] at hRun; cases hRun
    | 8 => rw [hT] at hRun; cases hRun
    | 9 => rw [hT] at hRun; cases hRun
    | 10 => rw [hT] at hRun; cases hRun
    | k + 11 => rw [hT] at hRun; cases hRun

/-- Exact operational refinement of `fnSortOfCore` (`fnIdx 29`) to `sortOfDag`. -/
theorem execSortOfCoreBody (mod : WModule) (tmPtr : Nat) (tms : List TmNode) (numLvl0 : Nat)
    (hReady : TypeCallsReady mod)
    (hTmWf : tmDagWf numLvl0 tms = true)
    (hNumLvl0Le : numLvl0 ≤ maxLevelNodes)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd) :
    ∀ (depthFuel fuel tmIdx outLvlPtr : Nat) (lvls : List LevelNode) (ctx : List (Option Nat)) (mem : WMem),
      depthFuel ≤ maxCtxDepth →
      depthFuel + 1 ≤ fuel →
      tmIdx < tms.length →
      numLvl0 ≤ lvls.length →
      levelDagWf lvls = true →
      ctx.length ≤ maxCtxDepth →
      (∀ i l, listGetOpt ctx i = some (some l) → l < numLvl0) →
      scratchSortOut ≤ outLvlPtr →
      outLvlPtr + 8 ≤ xingPageBytes →
      1 ≤ mem.pages →
      memHasTmDag mem tmPtr tms →
      memHasLevelDag mem scratchLevelTmp lvls →
      loadU64LE mem scratchNextLvl = some lvls.length →
      memHasCtxSort mem ctx →
      ∃ lsOut memOut,
        memOut.pages = mem.pages ∧
        memPreservesRange mem memOut 0 xingCallerEnd ∧
        memPreservesRange mem memOut scratchCtx (scratchCtx + ctx.length * 8) ∧
        match sortOfDag tms depthFuel lvls ctx tmIdx with
        | none =>
          (execInstrs mod fuel
              { stack := [], locals := [.i32 tmPtr, .i32 tmIdx, .i32 ctx.length, .i32 depthFuel, .i32 outLvlPtr] ++ fnSortOfCore.locals.map wValDefault, mem := mem }
              wasmSortOfCoreBody =
            .normal { stack := [.i64 0], locals := lsOut, mem := memOut } ∨
           execInstrs mod fuel
              { stack := [], locals := [.i32 tmPtr, .i32 tmIdx, .i32 ctx.length, .i32 depthFuel, .i32 outLvlPtr] ++ fnSortOfCore.locals.map wValDefault, mem := mem }
              wasmSortOfCoreBody =
            .ret { stack := [.i64 0], locals := lsOut, mem := memOut })
        | some (lvls', outLvl) =>
          execInstrs mod fuel
              { stack := [], locals := [.i32 tmPtr, .i32 tmIdx, .i32 ctx.length, .i32 depthFuel, .i32 outLvlPtr] ++ fnSortOfCore.locals.map wValDefault, mem := mem }
              wasmSortOfCoreBody =
            .ret { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
          memHasLevelDag memOut scratchLevelTmp lvls' ∧
          loadU64LE memOut scratchNextLvl = some lvls'.length ∧
          loadU64LE memOut outLvlPtr = some outLvl := by
  intro depthFuel
  induction depthFuel with
  | zero =>
    intro fuel tmIdx outLvlPtr lvls ctx mem _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [sortOfDagZero]; dsimp only
    refine ⟨[.i32 tmPtr, .i32 tmIdx, .i32 ctx.length, .i32 0, .i32 outLvlPtr] ++ fnSortOfCore.locals.map wValDefault, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inr ?_⟩
    unfold wasmSortOfCoreBody
    rw [listAppendAssoc]
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 3] _ _ (execLocalGet mod fuel 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Eqz] _ _ (execI32Eqz mod fuel 0 [] _ mem u32ModPos)) ?_; dsimp only
    exact execGuardRetZero mod fuel true [] _ mem
  | succ depthFuel ih =>
    intro fuel tmIdx outLvlPtr lvls ctx mem hDFLe hFuel hTmIdx hNumLvl0 hLvlWf hCtxLe hCtxBnd hOutLo hOutHi hPages hTmDag hLvlDag hNextLvl hCtx
    obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)).symm⟩
    have hF1 : depthFuel + 1 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
    have ⟨hTmLenLe, _⟩ := tmDagWfLen hTmWf
    have hLvlLenLe : lvls.length ≤ maxLevelNodes := levelDagWfLen hLvlWf
    have hTmPtr32 : tmPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right tmPtr _) hTmEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
    have hIdxLt128 : tmIdx < 128 := Nat.lt_of_lt_of_le hTmIdx hTmLenLe
    have hIdx32 : tmIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hIdxLt128) (natBleTrueIff 128 65536 |>.mp rfl))
    have hCtx32 : ctx.length < u32Mod := ltU32OfLePage (Nat.le_trans hCtxLe (natBleTrueIff 32 65536 |>.mp rfl))
    have hDF32 : depthFuel + 1 < u32Mod := ltU32OfLePage (Nat.le_trans hDFLe (natBleTrueIff 32 65536 |>.mp rfl))
    have hOut32 : outLvlPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 8) hOutHi)
    have hSL32 : scratchLevelTmp < u32Mod := ltU32OfLePage (natBleTrueIff 56704 65536 |>.mp rfl)
    have hSN32 : scratchNextLvl < u32Mod := ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl)
    have hSC32 : scratchCtx < u32Mod := ltU32OfLePage (natBleTrueIff 56448 65536 |>.mp rfl)
    have hSO32 : scratchSortOut < u32Mod := ltU32OfLePage (natBleTrueIff 59784 65536 |>.mp rfl)
    have h32_32 : tmNodeSize < u32Mod := ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)
    have h24_32 : levelNodeSize < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
    have h8_32 : (8 : Nat) < u32Mod := ltU32OfLePage (natBleTrueIff 8 65536 |>.mp rfl)
    have h16_32 : (16 : Nat) < u32Mod := ltU32OfLePage (natBleTrueIff 16 65536 |>.mp rfl)
    have hLvlLen64 : lvls.length < u64Mod := ltU64 lvls.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hLvlLenLe (natBltTrueIff.mp rfl : 128 < 1024)))
    obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms tmIdx hTmIdx
    have hNWf := tmDagWfNode hTmWf hGn
    have ⟨hLdT, hLdA, hLdB, _⟩ := hTmDag tmIdx n hGn
    have hTLt : n.tag < u64Mod := loadU64LELt hLdT
    have hALt : n.a < u64Mod := loadU64LELt hLdA
    have hIdx32Le : tmIdx * tmNodeSize + tmNodeSize ≤ tms.length * tmNodeSize := by
      have h1 : (tmIdx + 1) * tmNodeSize ≤ tms.length * tmNodeSize := Nat.mul_le_mul_right tmNodeSize hTmIdx
      rw [Nat.succ_mul] at h1; exact h1
    have hIdxMul32 : tmIdx * tmNodeSize < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hIdx32Le) (Nat.le_trans (Nat.le_add_left _ tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
    have hAddr32 : tmPtr + tmIdx * tmNodeSize < u32Mod :=
      ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 32) hIdx32Le) tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl)))
    let ls0 : List WVal := [.i32 tmPtr, .i32 tmIdx, .i32 ctx.length, .i32 (depthFuel + 1), .i32 outLvlPtr] ++ fnSortOfCore.locals.map wValDefault
    obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls0 5 (.i32 (tmPtr + tmIdx * tmNodeSize)) (natBltTrueIff.mp rfl : 5 < 17)
    have hL5 : ls5.length = 17 := (listSetLength _ _ _ _ hSet5).trans rfl
    obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 n.tag) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 17))
    have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
    obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 n.a) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 17))
    have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
    obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i32 (n.a % u32Mod)) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 17))
    have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
    obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls8 9 (.i32 (n.b % u32Mod)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 17))
    have hL9 := (listSetLength _ _ _ _ hSet9).trans hL8
    have hPre9 : ∀ k, k < 5 → listGetOpt ls9 k = listGetOpt ls0 k := fun k hk =>
      (listGetOptSetNe _ _ 9 k _ hSet9 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
      ((listGetOptSetNe _ _ 8 k _ hSet8 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
      ((listGetOptSetNe _ _ 7 k _ hSet7 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
      ((listGetOptSetNe _ _ 6 k _ hSet6 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
      (listGetOptSetNe _ _ 5 k _ hSet5 (Nat.ne_of_lt hk)))))
    have hG6_9 : listGetOpt ls9 6 = some (.i64 n.tag) :=
      (listGetOptSetNe _ _ 9 6 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans
      ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6)))
    have hG7_9 : listGetOpt ls9 7 = some (.i64 n.a) :=
      (listGetOptSetNe _ _ 9 7 _ hSet9 (by decide)).trans ((listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans
      (listGetOptSetSelf _ _ _ _ hSet7))
    have hG8_9 : listGetOpt ls9 8 = some (.i32 (n.a % u32Mod)) :=
      (listGetOptSetNe _ _ 9 8 _ hSet9 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet8)
    have hG9_9 : listGetOpt ls9 9 = some (.i32 (n.b % u32Mod)) := listGetOptSetSelf _ _ _ _ hSet9
    have hHead : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        (([ .localGet 3, .i32Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ wasmIdxAddr 0 1 tmNodeSize) ++
         [ .localTee 5, .i64Load 0, .localSet 6,
           .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
           .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ]) =
        .normal { stack := [], locals := ls9, mem := mem } := by
      rw [listAppendAssoc]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Eqz] _ _ (execI32Eqz mod (fuel1 + 1) (depthFuel + 1) [] ls0 mem hDF32)) ?_; dsimp only
      rw [natEqFalseIff.mpr (natSuccNeZero depthFuel)]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmIdxAddr 0 1 tmNodeSize) _ _
        (execIdxAddr mod (fuel1 + 1) 0 1 tmNodeSize tmPtr tmIdx [] ls0 mem rfl rfl hTmPtr32 hIdx32 h32_32 hIdxMul32 hAddr32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 5] _ _ (execLocalTee mod (fuel1 + 1) 5 _ [] ls0 ls5 mem hSet5)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (tmPtr + tmIdx * tmNodeSize) n.tag [] ls5 mem hAddr32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 6] _ _ (execLocalSet mod (fuel1 + 1) 6 _ [] ls5 ls6 mem hSet6)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 8] _ _ (execI64Load mod (fuel1 + 1) 8 (tmPtr + tmIdx * tmNodeSize) n.a [] ls6 mem hAddr32 hLdA)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 7] _ _ (execLocalTee mod (fuel1 + 1) 7 _ [] ls6 ls7 mem hSet7)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (execI32WrapI64Any mod (fuel1 + 1) n.a [] ls7 mem)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 8] _ _ (execLocalSet mod (fuel1 + 1) 8 _ [] ls7 ls8 mem hSet8)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ ((listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 16] _ _ (execI64Load mod (fuel1 + 1) 16 (tmPtr + tmIdx * tmNodeSize) n.b [] ls8 mem hAddr32 hLdB)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (execI32WrapI64Any mod (fuel1 + 1) n.b [] ls8 mem)) ?_; dsimp only
      exact execLocalSet mod (fuel1 + 1) 9 _ [] ls8 ls9 mem hSet9
    have hBodySplit : wasmSortOfCoreBody =
        (([ .localGet 3, .i32Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ] ++ wasmIdxAddr 0 1 tmNodeSize) ++
         [ .localTee 5, .i64Load 0, .localSet 6,
           .localGet 5, .i64Load 8, .localTee 7, .i32WrapI64, .localSet 8,
           .localGet 5, .i64Load 16, .i32WrapI64, .localSet 9 ]) ++
        ([ .localGet 6, .i64Eqz, .ifElse .empty wasmSortOfVarBranch [] ] ++
         ([ .localGet 6, .i64Const 1, .i64Eq, .ifElse .empty wasmSortOfSortBranch [] ] ++
          ([ .localGet 6, .i64Const 4, .i64Eq, .ifElse .empty wasmSortOfPiBranch [] ] ++
           [ .i64Const 0 ]))) := rfl
    have hSkip0 : natEq n.tag 0 = false →
        execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          [.localGet 6, .i64Eqz, .ifElse .empty wasmSortOfVarBranch []] =
        .normal { stack := [], locals := ls9, mem := mem } := fun hNe => by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hG6_9)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) n.tag [] ls9 mem hTLt)) ?_; dsimp only
      rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls9 mem .empty _ [] rfl, execInstrsNil]; rfl
    have hSkipK : ∀ k, k < u64Mod → natEq n.tag k = false → ∀ tb,
        execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          [.localGet 6, .i64Const k, .i64Eq, .ifElse .empty tb []] =
        .normal { stack := [], locals := ls9, mem := mem } := fun k hk hNe tb => by
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hG6_9)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const k] _ _ (execI64Const mod (fuel1 + 1) k _ hk)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) n.tag k [] ls9 mem hTLt hk)) ?_; dsimp only
      rw [hNe]; dsimp only [cond]; rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls9 mem .empty tb [] rfl, execInstrsNil]; rfl
    have hFallthrough : natEq n.tag 0 = false → natEq n.tag 1 = false → natEq n.tag 4 = false →
        sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none →
        ∃ lsOut memOut, memOut.pages = mem.pages ∧ memPreservesRange mem memOut 0 xingCallerEnd ∧
          memPreservesRange mem memOut scratchCtx (scratchCtx + ctx.length * 8) ∧
          match sortOfDag tms (depthFuel + 1) lvls ctx tmIdx with
          | none => execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody = .normal { stack := [.i64 0], locals := lsOut, mem := memOut } ∨
                    execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody = .ret { stack := [.i64 0], locals := lsOut, mem := memOut }
          | some (lvls', outLvl) =>
            execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody =
              .ret { stack := [.i64 1], locals := lsOut, mem := memOut } ∧
            memHasLevelDag memOut scratchLevelTmp lvls' ∧
            loadU64LE memOut scratchNextLvl = some lvls'.length ∧
            loadU64LE memOut outLvlPtr = some outLvl := fun h0 h1 h4 hN => by
      rw [hN]
      refine ⟨ls9, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inl ?_⟩
      rw [hBodySplit]
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHead) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkip0 h0)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkipK 1 (ltU64 1 rfl) h1 _)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkipK 4 (ltU64 4 rfl) h4 _)) ?_; dsimp only
      exact execI64Const mod (fuel1 + 1) 0 _ u64ModPos
    -- Unfold `sortOfDag` to dispatch by `n.tag`
    match hT : n.tag with
    | 0 =>
      have hPre0 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          [.localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or] =
          .normal { stack := [.i32 (cond (Nat.ble maxCtxDepth n.a || Nat.ble ctx.length (n.a % u32Mod)) 1 0)], locals := ls9, mem := mem } := by
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 7] _ _ (execLocalGet mod (fuel1 + 1) 7 _ hG7_9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxCtxDepth] _ _ (execI64Const mod (fuel1 + 1) maxCtxDepth _ (ltU64 maxCtxDepth rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64GeU] _ _ (execI64GeU mod (fuel1 + 1) n.a maxCtxDepth [] ls9 mem hALt (ltU64 maxCtxDepth rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 8] _ _ (execLocalGet mod (fuel1 + 1) 8 _ hG8_9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre9 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) (n.a % u32Mod) ctx.length _ ls9 mem (Nat.mod_lt _ u32ModPos) hCtx32)) ?_; dsimp only
        exact execI32OrBool mod (fuel1 + 1) (Nat.ble maxCtxDepth n.a) (Nat.ble ctx.length (n.a % u32Mod)) [] ls9 mem
      have hTake0Ret : ∀ {lsR mR v},
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem } wasmSortOfVarBranch =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } →
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } := fun hBr => by
        rw [hBodySplit]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHead) ?_; dsimp only
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hG6_9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) n.tag [] ls9 mem hTLt)) ?_; dsimp only
        rw [hT]; change execInstrs mod (fuel1 + 1) { stack := [.i32 1], locals := ls9, mem := mem } _ = _
        rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls9 mem .empty _ [] (by decide), hBr]; rfl
      cases hInCtx : Nat.blt n.a ctx.length with
      | false =>
        have hGe : ctx.length ≤ n.a := natBltFalseLe hInCtx
        have hOrT : (Nat.ble maxCtxDepth n.a || Nat.ble ctx.length (n.a % u32Mod)) = true := by
          cases Nat.lt_or_ge n.a maxCtxDepth with
          | inr hGe32 => rw [natBleTrueOfLe hGe32]; rfl
          | inl hLt32 =>
            rw [natModEqOfLt (ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hLt32) (natBleTrueIff 32 65536 |>.mp rfl))), natBleTrueOfLe hGe]
            cases Nat.ble maxCtxDepth n.a <;> rfl
        have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
          rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hInCtx, if_neg Bool.noConfusion]
        rw [hSortN]
        refine ⟨ls9, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inr (hTake0Ret ?_)⟩
        unfold wasmSortOfVarBranch
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          (([ .localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPre0) ?_; dsimp only
        rw [hOrT]; exact execGuardRetZero mod (fuel1 + 1) true [] ls9 mem
      | true =>
        have hACtx : n.a < ctx.length := natBltTrueIff.mp hInCtx
        have hA32Lt : n.a < maxCtxDepth := Nat.lt_of_lt_of_le hACtx hCtxLe
        have hA32 : n.a < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hA32Lt) (natBleTrueIff 32 65536 |>.mp rfl))
        have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
        have hOrF : (Nat.ble maxCtxDepth n.a || Nat.ble ctx.length (n.a % u32Mod)) = false := by
          rw [hModA, natBleFalseOfGt hA32Lt, natBleFalseOfGt hACtx]; rfl
        have hCtxPos : 1 ≤ ctx.length := Nat.lt_of_le_of_lt (Nat.zero_le n.a) hACtx
        have hALeSub : n.a ≤ ctx.length - 1 := leSubOfAddLe (Nat.add_comm n.a 1 ▸ (hACtx : n.a + 1 ≤ ctx.length))
        let eIdx := ctx.length - 1 - n.a
        have hEIdxLt : eIdx < ctx.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hCtxPos (natBltTrueIff.mp rfl))
        have hEIdx32 : eIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hEIdxLt hCtxLe)) (natBleTrueIff 32 65536 |>.mp rfl))
        have hE8Le : eIdx * 8 + 8 ≤ 256 := by
          have h1 : (eIdx + 1) * 8 ≤ 32 * 8 := Nat.mul_le_mul_right 8 (Nat.lt_of_lt_of_le hEIdxLt hCtxLe)
          rw [Nat.succ_mul] at h1; exact h1
        have hE8_32 : eIdx * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hE8Le) (natBleTrueIff 256 65536 |>.mp rfl))
        have hAddrE32 : scratchCtx + eIdx * 8 < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hE8Le) scratchCtx) (natBleTrueIff 56704 65536 |>.mp rfl))
        obtain ⟨opt, hGOpt⟩ := listGetOptSomeOfLt ctx eIdx hEIdxLt
        have hMemOpt := hCtx eIdx opt hGOpt
        let cVal := match opt with | some l => l | none => noneMaskSentinel
        have hLdCVal : loadU64LE mem (scratchCtx + eIdx * 8) = some cVal := by
          cases opt with | none => exact hMemOpt | some l => exact hMemOpt.2
        have hCVal64 : cVal < u64Mod := loadU64LELt hLdCVal
        obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls9 16 (.i64 cVal) (hL9 ▸ (natBltTrueIff.mp rfl : 16 < 17))
        have hPreLoad : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            [ .localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or,
              .ifElse .empty [ .i64Const 0, .ret ] [],
              .i32Const scratchCtx,
              .localGet 2, .i32Const 1, .i32Sub, .localGet 8, .i32Sub,
              .i32Const 8, .i32Mul, .i32Add,
              .i64Load 0, .localTee 16, .i64Const maxLevelNodes, .i64GeU ] =
            .normal { stack := [.i32 (cond (Nat.ble maxLevelNodes cVal) 1 0)], locals := ls16, mem := mem } := by
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            (([ .localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
          rw [listAppendAssoc]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPre0) ?_; dsimp only
          rw [hOrF]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls9 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchCtx] _ _ (execI32Const mod (fuel1 + 1) scratchCtx _ hSC32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre9 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Sub] _ _ (execI32Sub mod (fuel1 + 1) ctx.length 1 [.i32 scratchCtx] ls9 mem hCtx32 (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)) hCtxPos)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 8] _ _ (execLocalGet mod (fuel1 + 1) 8 _ (hModA ▸ hG8_9))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Sub] _ _ (execI32Sub mod (fuel1 + 1) (ctx.length - 1) n.a [.i32 scratchCtx] ls9 mem (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCtx32) hA32 hALeSub)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 8] _ _ (execI32Const mod (fuel1 + 1) 8 _ h8_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Mul] _ _ (execI32Mul mod (fuel1 + 1) eIdx 8 [.i32 scratchCtx] ls9 mem hEIdx32 h8_32 hE8_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Add] _ _ (execI32Add mod (fuel1 + 1) scratchCtx (eIdx * 8) [] ls9 mem hSC32 hE8_32 hAddrE32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (scratchCtx + eIdx * 8) cVal [] ls9 mem hAddrE32 (by rw [Nat.add_zero]; exact hLdCVal))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 16] _ _ (execLocalTee mod (fuel1 + 1) 16 _ [] ls9 ls16 mem hSet16)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxLevelNodes] _ _ (execI64Const mod (fuel1 + 1) maxLevelNodes _ (ltU64 maxLevelNodes rfl))) ?_; dsimp only
          exact execI64GeU mod (fuel1 + 1) cVal maxLevelNodes [] ls16 mem hCVal64 (ltU64 maxLevelNodes rfl)
        cases opt with
        | none =>
          have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
            rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hInCtx, if_pos rfl, hGOpt]
          rw [hSortN]
          refine ⟨ls16, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inr (hTake0Ret ?_)⟩
          unfold wasmSortOfVarBranch
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            (([ .localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or,
                .ifElse .empty [ .i64Const 0, .ret ] [],
                .i32Const scratchCtx,
                .localGet 2, .i32Const 1, .i32Sub, .localGet 8, .i32Sub,
                .i32Const 8, .i32Mul, .i32Add,
                .i64Load 0, .localTee 16, .i64Const maxLevelNodes, .i64GeU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreLoad) ?_; dsimp only
          exact execGuardRetZero mod (fuel1 + 1) true [] ls16 mem
        | some lIdx =>
          have hLLt : lIdx < maxLevelNodes := hMemOpt.1
          have hSortS : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = some (lvls, lIdx) := by
            rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hInCtx, if_pos rfl, hGOpt]; dsimp only
            rw [natBltTrueOfLt hLLt, if_pos rfl]
          rw [hSortS]
          obtain ⟨mOut, hSOut, hPgOut⟩ := storeU64LEPageOk hPages hOutHi
          refine ⟨ls16, mOut, hPgOut,
            memPreservesRangeStoreDisj hSOut (Or.inr (Nat.le_trans (natBleTrueIff 32768 59784 |>.mp rfl) hOutLo)),
            memPreservesRangeStoreDisj hSOut (Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hCtxLe) scratchCtx) (Nat.le_trans (natBleTrueIff 56704 59784 |>.mp rfl) hOutLo))),
            hTake0Ret ?_,
            memHasLevelDagPreserved (memPreservesRangeStoreDisj hSOut (Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLvlLenLe) scratchLevelTmp) (Nat.le_trans (natBleTrueIff 59776 59784 |>.mp rfl) hOutLo)))) (Nat.le_refl _) (Nat.le_refl _) hLvlDag,
            (loadU64LEStoreU64LEDisjoint hSOut (Or.inr hOutLo)).trans hNextLvl,
            (loadU64LEStoreU64LESelf hSOut).trans (congrArg some (i64MaskId hCVal64))⟩
          unfold wasmSortOfVarBranch
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            ([ .localGet 7, .i64Const maxCtxDepth, .i64GeU, .localGet 8, .localGet 2, .i32GeU, .i32Or,
               .ifElse .empty [ .i64Const 0, .ret ] [],
               .i32Const scratchCtx,
               .localGet 2, .i32Const 1, .i32Sub, .localGet 8, .i32Sub,
               .i32Const 8, .i32Mul, .i32Add,
               .i64Load 0, .localTee 16, .i64Const maxLevelNodes, .i64GeU ] ++
             [ .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 4, .localGet 16, .i64Store 0, .i64Const 1, .ret ]) = _
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreLoad) ?_; dsimp only
          have hBleF : Nat.ble maxLevelNodes cVal = false := natBleFalseOfGt hLLt
          rw [hBleF]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls16 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ ((listGetOptSetNe _ _ 16 4 _ hSet16 (by decide)).trans (hPre9 4 (natBltTrueIff.mp rfl))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 16] _ _ (execLocalGet mod (fuel1 + 1) 16 _ (listGetOptSetSelf _ _ _ _ hSet16))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 outLvlPtr cVal [] ls16 mem mOut hOut32 hCVal64 (by rw [Nat.add_zero]; exact hSOut))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
          exact execRet mod (fuel1 + 1) { stack := [.i64 1], locals := ls16, mem := mOut }
    | 1 =>
      have hTake1Ret : ∀ {lsR mR v},
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem } wasmSortOfSortBranch =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } →
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } := fun hBr => by
        rw [hBodySplit]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHead) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkip0 (by rw [hT]; rfl))) ?_; dsimp only
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hG6_9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) n.tag 1 [] ls9 mem hTLt (ltU64 1 rfl))) ?_; dsimp only
        rw [hT]; change execInstrs mod (fuel1 + 1) { stack := [.i32 1], locals := ls9, mem := mem } _ = _
        rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls9 mem .empty _ [] (by decide), hBr]; rfl
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls9 10 (.i64 lvls.length) (hL9 ▸ (natBltTrueIff.mp rfl : 10 < 17))
      have hL10 := (listSetLength _ _ _ _ hSet10).trans hL9
      have hPreNext : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          [ .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ] =
          .normal { stack := [.i32 (cond (Nat.ble maxLevelNodes lvls.length) 1 0)], locals := ls10, mem := mem } := by
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchNextLvl lvls.length [] ls9 mem hSN32 (by rw [Nat.add_zero]; exact hNextLvl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 10] _ _ (execLocalTee mod (fuel1 + 1) 10 _ [] ls9 ls10 mem hSet10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxLevelNodes] _ _ (execI64Const mod (fuel1 + 1) maxLevelNodes _ (ltU64 maxLevelNodes rfl))) ?_; dsimp only
        exact execI64GeU mod (fuel1 + 1) lvls.length maxLevelNodes [] ls10 mem hLvlLen64 (ltU64 maxLevelNodes rfl)
      cases hCap : Nat.blt lvls.length maxLevelNodes with
      | false =>
        have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
          rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hCap, if_neg Bool.noConfusion]
        rw [hSortN]
        refine ⟨ls10, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inr (hTake1Ret ?_)⟩
        unfold wasmSortOfSortBranch
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          (([ .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ] ++ [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreNext) ?_; dsimp only
        rw [natBleTrueOfLe (natBltFalseLe hCap)]
        exact execGuardRetZero mod (fuel1 + 1) true [] ls10 mem
      | true =>
        have hLenLt : lvls.length < maxLevelNodes := natBltTrueIff.mp hCap
        have hSortS : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx =
            some (lvls ++ [{ tag := 2, a := n.a, b := 0 }], lvls.length) := by
          rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hCap, if_pos rfl]
        rw [hSortS]
        have hLen32 : lvls.length < u32Mod := ltU32OfLePage (Nat.le_trans hLvlLenLe (natBleTrueIff 128 65536 |>.mp rfl))
        have hLen24Le : lvls.length * levelNodeSize + levelNodeSize ≤ 3072 := by
          have h1 : (lvls.length + 1) * 24 ≤ 128 * 24 := Nat.mul_le_mul_right 24 hLenLt
          rw [Nat.succ_mul] at h1; exact h1
        have hLen24_32 : lvls.length * levelNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_trans hLen24Le (natBleTrueIff 3072 65536 |>.mp rfl)))
        have hLAddr32 : scratchLevelTmp + lvls.length * levelNodeSize < u32Mod :=
          ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 24) hLen24Le) scratchLevelTmp) (natBleTrueIff 59776 65536 |>.mp rfl))
        have hLen1_64 : lvls.length + 1 < u64Mod := ltU64 (lvls.length + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hLenLt (natBltTrueIff.mp rfl : 128 < 1024)))
        obtain ⟨m1, m2, m3, hS1, hS2, hS3, hPg3, hPLo3, _, hDag3⟩ :=
          storeLevelNodeExtend (n := { tag := 2, a := n.a, b := 0 }) hPages hLenLt (ltU64 2 rfl) hALt u64ModPos hLvlDag
        obtain ⟨m4, hS4, hPg4⟩ := storeU64LEPageOk (hPg3.symm ▸ hPages) (natBleTrueIff 59784 65536 |>.mp rfl)
        obtain ⟨m5, hS5, hPg5⟩ := storeU64LEPageOk ((hPg4.trans hPg3).symm ▸ hPages) hOutHi
        obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i32 lvls.length) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 17))
        have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
        obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i32 (scratchLevelTmp + lvls.length * levelNodeSize)) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 17))
        have hP45Lo : memPreservesRange m3 m5 0 scratchNextLvl :=
          memPreservesRangeTrans (memPreservesRangeStoreDisj hS4 (Or.inr (Nat.le_refl _)))
            (memPreservesRangeStoreDisj hS5 (Or.inr (Nat.le_trans (natBleTrueIff 59776 59784 |>.mp rfl) hOutLo)))
        have hPAllLo : memPreservesRange mem m5 0 scratchLevelTmp :=
          memPreservesRangeTrans hPLo3 (memPreservesRangeSub hP45Lo (Nat.zero_le _) (natBleTrueIff 56704 59776 |>.mp rfl))
        have hDag5 : memHasLevelDag m5 scratchLevelTmp (lvls ++ [{ tag := 2, a := n.a, b := 0 }]) := by
          have hEnd5 : scratchLevelTmp + (lvls ++ [{ tag := 2, a := n.a, b := 0 }]).length * levelNodeSize ≤ scratchNextLvl := by
            rw [listLengthAppend]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLenLt) scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)
          exact memHasLevelDagPreserved hP45Lo (Nat.zero_le _) hEnd5 hDag3
        refine ⟨ls12, m5, hPg5.trans (hPg4.trans hPg3),
          memPreservesRangeSub hPAllLo (Nat.zero_le _) (natBleTrueIff 32768 56704 |>.mp rfl),
          memPreservesRangeSub hPAllLo (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hCtxLe) scratchCtx) (natBleTrueIff 56704 56704 |>.mp rfl)),
          hTake1Ret ?_, hDag5,
          by rw [listLengthAppend]; change loadU64LE m5 59776 = some (lvls.length + 1); rw [loadU64LEStoreU64LEDisjoint hS5 (Or.inr hOutLo), loadU64LEStoreU64LESelf hS4, i64MaskId hLen1_64],
          (loadU64LEStoreU64LESelf hS5).trans (congrArg some (i64MaskId hLvlLen64))⟩
        unfold wasmSortOfSortBranch
        rw [listAppendAssoc]
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
          ([ .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ] ++
           ([ .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 10, .i32WrapI64, .localSet 11 ] ++
            (wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize ++
             [ .localTee 12, .i64Const 2, .i64Store 0,
               .localGet 12, .localGet 7, .i64Store 8,
               .localGet 12, .i64Const 0, .i64Store 16,
               .i32Const scratchNextLvl, .localGet 10, .i64Const 1, .i64Add, .i64Store 0,
               .localGet 4, .localGet 10, .i64Store 0,
               .i64Const 1, .ret ]))) = _
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreNext) ?_; dsimp only
        rw [natBleFalseOfGt hLenLt]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls10 mem)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ (listGetOptSetSelf _ _ _ _ hSet10))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) lvls.length [] ls10 mem; rw [natModEqOfLt hLen32] at h; exact h)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 11] _ _ (execLocalSet mod (fuel1 + 1) 11 _ [] ls10 ls11 mem hSet11)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize) _ _
          (execConstIdxAddr mod (fuel1 + 1) scratchLevelTmp 11 levelNodeSize lvls.length [] ls11 mem (listGetOptSetSelf _ _ _ _ hSet11) hSL32 hLen32 h24_32 hLen24_32 hLAddr32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 12] _ _ (execLocalTee mod (fuel1 + 1) 12 _ [] ls11 ls12 mem hSet12)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 2] _ _ (execI64Const mod (fuel1 + 1) 2 _ (ltU64 2 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 _ 2 [] ls12 mem m1 hLAddr32 (ltU64 2 rfl) (by rw [Nat.add_zero]; exact hS1))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 7] _ _ (execLocalGet mod (fuel1 + 1) 7 _ ((listGetOptSetNe _ _ 12 7 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 7 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 7 _ hSet10 (by decide)).trans hG7_9))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 8] _ _ (execI64Store mod (fuel1 + 1) 8 _ n.a [] ls12 m1 m2 hLAddr32 hALt hS2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 16] _ _ (execI64Store mod (fuel1 + 1) 16 _ 0 [] ls12 m2 m3 hLAddr32 u64ModPos hS3)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Add] _ _ (execI64Add mod (fuel1 + 1) lvls.length 1 [.i32 scratchNextLvl] ls12 m3 hLvlLen64 (ltU64 1 rfl) hLen1_64)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 scratchNextLvl (lvls.length + 1) [] ls12 m3 m4 hSN32 hLen1_64 (by rw [Nat.add_zero]; exact hS4))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ ((listGetOptSetNe _ _ 12 4 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 4 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 4 _ hSet10 (by decide)).trans (hPre9 4 (natBltTrueIff.mp rfl))))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 outLvlPtr lvls.length [] ls12 m4 m5 hOut32 hLvlLen64 (by rw [Nat.add_zero]; exact hS5))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
        exact execRet mod (fuel1 + 1) { stack := [.i64 1], locals := ls12, mem := m5 }
    | 4 =>
      unfold tmNodeWf at hNWf; rw [hT] at hNWf; have ⟨ha, hb⟩ := andTrueIff.mp hNWf
      have hALtTm : n.a < tms.length := Nat.lt_trans (natBltTrueIff.mp ha) hTmIdx
      have hBLtTm : n.b < tms.length := Nat.lt_trans (natBltTrueIff.mp hb) hTmIdx
      have hA32 : n.a < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hALtTm hTmLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
      have hB32 : n.b < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hBLtTm hTmLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
      have hModA : n.a % u32Mod = n.a := natModEqOfLt hA32
      have hModB : n.b % u32Mod = n.b := natModEqOfLt hB32
      have hTake4Ret : ∀ {lsR mR v},
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem } wasmSortOfPiBranch =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } →
          execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem } wasmSortOfCoreBody =
            .ret { stack := [.i64 v], locals := lsR, mem := mR } := fun hBr => by
        rw [hBodySplit]
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hHead) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkip0 (by rw [hT]; rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ (hSkipK 1 (ltU64 1 rfl) (by rw [hT]; rfl) _)) ?_; dsimp only
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 6] _ _ (execLocalGet mod (fuel1 + 1) 6 _ hG6_9)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 4] _ _ (execI64Const mod (fuel1 + 1) 4 _ (ltU64 4 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) n.tag 4 [] ls9 mem hTLt (ltU64 4 rfl))) ?_; dsimp only
        rw [hT]; change execInstrs mod (fuel1 + 1) { stack := [.i32 1], locals := ls9, mem := mem } _ = _
        rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls9 mem .empty _ [] (by decide), hBr]; rfl
      cases hD : Nat.blt ctx.length maxCtxDepth with
      | false =>
        have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
          rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hD, if_neg Bool.noConfusion]
        rw [hSortN]
        refine ⟨ls9, mem, rfl, memPreservesRangeRefl _ _ _, memPreservesRangeRefl _ _ _, Or.inr (hTake4Ret ?_)⟩
        unfold wasmSortOfPiBranch; rw [listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc, listAppendAssoc]
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre9 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxCtxDepth] _ _ (execI32Const mod (fuel1 + 1) maxCtxDepth _ (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) ctx.length maxCtxDepth [] ls9 mem hCtx32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
        rw [natBleTrueOfLe (natBltFalseLe hD)]
        exact execGuardRetZero mod (fuel1 + 1) true [] ls9 mem
      | true =>
        have hCtxLt : ctx.length < maxCtxDepth := natBltTrueIff.mp hD
        let slot1 := scratchSortOut + (depthFuel + 1) * 16
        have hDF16Le : (depthFuel + 1) * 16 ≤ 512 := Nat.mul_le_mul_right 16 hDFLe
        have hDF16_32 : (depthFuel + 1) * 16 < u32Mod := ltU32OfLePage (Nat.le_trans hDF16Le (natBleTrueIff 512 65536 |>.mp rfl))
        have hSlot1Hi : slot1 + 16 ≤ xingPageBytes :=
          Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hDF16Le scratchSortOut) 16) (natBleTrueIff 60312 65536 |>.mp rfl)
        have hSlot1_32 : slot1 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 16) hSlot1Hi)
        have hSlot2_32 : slot1 + 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) slot1) hSlot1Hi)
        have hSlot1End : slot1 + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) slot1) hSlot1Hi
        have hSlot2End : slot1 + 8 + 8 ≤ xingPageBytes := Nat.add_assoc slot1 8 8 ▸ hSlot1Hi
        obtain ⟨ls13, hSet13, _⟩ := listSetSomeOfLt ls9 13 (.i32 slot1) (hL9 ▸ (natBltTrueIff.mp rfl : 13 < 17))
        have hL13 := (listSetLength _ _ _ _ hSet13).trans hL9
        have hPreA : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            [ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
              .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
              .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13 ] =
            .normal { stack := [.i32 slot1, .i32 depthFuel, .i32 ctx.length, .i32 n.a, .i32 tmPtr], locals := ls13, mem := mem } := by
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre9 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxCtxDepth] _ _ (execI32Const mod (fuel1 + 1) maxCtxDepth _ (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) ctx.length maxCtxDepth [] ls9 mem hCtx32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
          rw [natBleFalseOfGt hCtxLt]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls9 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchSortOut] _ _ (execI32Const mod (fuel1 + 1) scratchSortOut _ hSO32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ (hPre9 3 (natBltTrueIff.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 16] _ _ (execI32Const mod (fuel1 + 1) 16 _ h16_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Mul] _ _ (execI32Mul mod (fuel1 + 1) (depthFuel + 1) 16 [.i32 scratchSortOut] ls9 mem hDF32 h16_32 hDF16_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Add] _ _ (execI32Add mod (fuel1 + 1) scratchSortOut ((depthFuel + 1) * 16) [] ls9 mem hSO32 hDF16_32 hSlot1_32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 13] _ _ (execLocalSet mod (fuel1 + 1) 13 _ [] ls9 ls13 mem hSet13)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ ((listGetOptSetNe _ _ 13 0 _ hSet13 (by decide)).trans (hPre9 0 (natBltTrueIff.mp rfl))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 8] _ _ (execLocalGet mod (fuel1 + 1) 8 _ ((listGetOptSetNe _ _ 13 8 _ hSet13 (by decide)).trans (hModA ▸ hG8_9)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ ((listGetOptSetNe _ _ 13 2 _ hSet13 (by decide)).trans (hPre9 2 (natBltTrueIff.mp rfl))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ ((listGetOptSetNe _ _ 13 3 _ hSet13 (by decide)).trans (hPre9 3 (natBltTrueIff.mp rfl))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Sub] _ _ (execI32Sub mod (fuel1 + 1) (depthFuel + 1) 1 _ ls13 mem hDF32 (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)) (Nat.succ_le_succ (Nat.zero_le _)))) ?_; dsimp only
          exact execLocalGet mod (fuel1 + 1) 13 _ (listGetOptSetSelf _ _ _ _ hSet13)
        have ihA := ih fuel1 n.a slot1 lvls ctx mem
          (Nat.le_trans (Nat.le_succ depthFuel) hDFLe) hF1 hALtTm hNumLvl0 hLvlWf hCtxLe hCtxBnd (Nat.le_add_right scratchSortOut _) hSlot1End hPages hTmDag hLvlDag hNextLvl hCtx
        obtain ⟨lsA, memA, hPgA, hPA0, hPACtx, hResA⟩ := ihA
        cases hSA : sortOfDag tms depthFuel lvls ctx n.a with
        | none =>
          rw [hSA] at hResA
          have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
            rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hD, if_pos rfl, hSA]
          rw [hSortN]
          refine ⟨ls13, memA, hPgA, hPA0, hPACtx, Or.inr (hTake4Ret ?_)⟩
          unfold wasmSortOfPiBranch
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
            (([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13 ] ++
              [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreA) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
            (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr n.a ctx.length depthFuel slot1 [] ls13 mem memA 0 ⟨lsA, hResA⟩)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls13 memA u64ModPos)) ?_; dsimp only
          exact execGuardRetZero mod (fuel1 + 1) true [] ls13 memA
        | some p1 =>
          cases p1 with
          | mk lvls1 l1 =>
            rw [hSA] at hResA
            obtain ⟨hExA, hLvlDagA, hNextA, hLdL1⟩ := hResA
            have hL1_64 : l1 < u64Mod := loadU64LELt hLdL1
            have hTmDagA : memHasTmDag memA tmPtr tms := memHasTmDagPreserved hPA0 (Nat.zero_le _) hTmEnd hTmDag
            have hCtxA : memHasCtxSort memA ctx := memHasCtxSortPreserved hCtxLe hPACtx hCtx
            obtain ⟨na, hGna⟩ := listGetOptSomeOfLt tms n.a hALtTm
            have ⟨hLdTa, hLdAa, _, _⟩ := hTmDagA n.a na hGna
            have hTa64 : na.tag < u64Mod := loadU64LELt hLdTa
            have hAa64 : na.a < u64Mod := loadU64LELt hLdAa
            have hA32Le : n.a * tmNodeSize + tmNodeSize ≤ tms.length * tmNodeSize := by
              have h1 : (n.a + 1) * tmNodeSize ≤ tms.length * tmNodeSize := Nat.mul_le_mul_right tmNodeSize hALtTm
              rw [Nat.succ_mul] at h1; exact h1
            have hAMul32 : n.a * tmNodeSize < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hA32Le) (Nat.le_trans (Nat.le_add_left _ tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
            have hAddrA32 : tmPtr + n.a * tmNodeSize < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 32) hA32Le) tmPtr) (Nat.le_trans hTmEnd (natBleTrueIff 32768 65536 |>.mp rfl)))
            let domSort : Option Nat := if natEq na.tag 1 then some na.a else none
            let ctxVal : Nat := if natEq na.tag 1 then na.a else noneMaskSentinel
            have hCtxVal64 : ctxVal < u64Mod := by
              dsimp only [ctxVal]; cases natEq na.tag 1
              · exact noneMaskSentinelLtU64
              · exact hAa64
            have hCtx8Le : ctx.length * 8 + 8 ≤ 256 := by
              have h1 : (ctx.length + 1) * 8 ≤ 32 * 8 := Nat.mul_le_mul_right 8 hCtxLt
              rw [Nat.succ_mul] at h1; exact h1
            have hCtx8_32 : ctx.length * 8 < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 8) hCtx8Le) (natBleTrueIff 256 65536 |>.mp rfl))
            have hCtxAddr32 : scratchCtx + ctx.length * 8 < u32Mod :=
              ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hCtx8Le) scratchCtx) (natBleTrueIff 56704 65536 |>.mp rfl))
            have hCtxStoreBnd : scratchCtx + ctx.length * 8 + 8 ≤ scratchLevelTmp :=
              Nat.le_trans (Nat.add_assoc scratchCtx (ctx.length * 8) 8 ▸ Nat.add_le_add_left hCtx8Le scratchCtx) (natBleTrueIff 56704 56704 |>.mp rfl)
            obtain ⟨memC, hSCtx, hPgC⟩ := storeU64LEPageOk (hPgA.symm ▸ hPages) (Nat.le_trans hCtxStoreBnd (natBleTrueIff 56704 65536 |>.mp rfl))
            have hPC0 : memPreservesRange memA memC 0 xingCallerEnd :=
              memPreservesRangeStoreDisj hSCtx (Or.inr (Nat.le_trans (natBleTrueIff 32768 56448 |>.mp rfl) (Nat.le_add_right scratchCtx _)))
            have hPCCtx : memPreservesRange memA memC scratchCtx (scratchCtx + ctx.length * 8) :=
              memPreservesRangeStoreDisj hSCtx (Or.inr (Nat.le_refl _))
            have hPCHi : memPreservesRange memA memC scratchLevelTmp xingPageBytes :=
              memPreservesRangeStoreDisj hSCtx (Or.inl hCtxStoreBnd)
            have hTmDagC : memHasTmDag memC tmPtr tms := memHasTmDagPreserved hPC0 (Nat.zero_le _) hTmEnd hTmDagA
            have ⟨hLen1, hWf1, _⟩ := sortOfDagWfMono numLvl0 tms hTmWf depthFuel lvls ctx n.a lvls1 l1 hNumLvl0 hLvlWf hCtxBnd hALtTm hSA
            have hLvl1Le : lvls1.length ≤ maxLevelNodes := levelDagWfLen hWf1
            have hLvlDagC : memHasLevelDag memC scratchLevelTmp lvls1 :=
              memHasLevelDagPreserved hPCHi (Nat.le_refl _) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLvl1Le) scratchLevelTmp) (natBleTrueIff 59776 65536 |>.mp rfl)) hLvlDagA
            have hNextC : loadU64LE memC scratchNextLvl = some lvls1.length :=
              (hPCHi scratchNextLvl (natBleTrueIff 56704 59776 |>.mp rfl) (natBleTrueIff 59784 65536 |>.mp rfl)).trans hNextA
            have hCtxBnd' : ∀ i l, listGetOpt (ctx ++ [domSort]) i = some (some l) → l < numLvl0 := by
              intro i l hGi
              have hiLt := listGetOptSomeLt _ i _ hGi; rw [listLengthAppend] at hiLt
              cases Nat.lt_or_ge i ctx.length with
              | inl hLt => rw [listGetOptAppendLeft ctx _ i hLt] at hGi; exact hCtxBnd i l hGi
              | inr hGe =>
                have hEq : i = ctx.length := Nat.le_antisymm (Nat.le_of_lt_succ hiLt) hGe
                subst hEq; rw [listGetOptAppendSelf] at hGi; injection hGi with hOpt
                dsimp only [domSort] at hOpt
                cases hT1 : natEq na.tag 1 with
                | false => rw [hT1, if_neg Bool.noConfusion] at hOpt; cases hOpt
                | true =>
                  rw [hT1, if_pos rfl] at hOpt; injection hOpt with hL; rw [← hL]
                  have hNaWf := tmDagWfNode hTmWf hGna; unfold tmNodeWf at hNaWf
                  rw [natEqTrueEq hT1] at hNaWf; exact natBltTrueIff.mp hNaWf
            have hCtxC : memHasCtxSort memC (ctx ++ [domSort]) := by
              intro i opt hGi
              have hiLt := listGetOptSomeLt _ i _ hGi; rw [listLengthAppend] at hiLt
              cases Nat.lt_or_ge i ctx.length with
              | inl hLt =>
                rw [listGetOptAppendLeft ctx _ i hLt] at hGi
                exact memHasCtxSortPreserved hCtxLe hPCCtx hCtxA i opt hGi
              | inr hGe =>
                have hEq : i = ctx.length := Nat.le_antisymm (Nat.le_of_lt_succ hiLt) hGe
                subst hEq; rw [listGetOptAppendSelf] at hGi; injection hGi with hOpt; rw [← hOpt]
                have hLdSelf : loadU64LE memC (scratchCtx + ctx.length * 8) = some ctxVal :=
                  (loadU64LEStoreU64LESelf hSCtx).trans (congrArg some (i64MaskId hCtxVal64))
                dsimp only [domSort, ctxVal] at hLdSelf ⊢
                cases hT1 : natEq na.tag 1 with
                | false =>
                  have hF : ¬ (false = true) := fun h => Bool.noConfusion h
                  rw [hT1, if_neg hF] at hLdSelf; rw [if_neg hF]; exact hLdSelf
                | true =>
                  rw [hT1, if_pos rfl] at hLdSelf; rw [if_pos rfl]
                  have hNaWf := tmDagWfNode hTmWf hGna; unfold tmNodeWf at hNaWf
                  rw [natEqTrueEq hT1] at hNaWf
                  exact ⟨Nat.lt_of_lt_of_le (natBltTrueIff.mp hNaWf) hNumLvl0Le, hLdSelf⟩
            obtain ⟨ls14, hSet14, _⟩ := listSetSomeOfLt ls13 14 (.i64 l1) (hL13 ▸ (natBltTrueIff.mp rfl : 14 < 17))
            have hL14 := (listSetLength _ _ _ _ hSet14).trans hL13
            obtain ⟨ls5a, hSet5a, _⟩ := listSetSomeOfLt ls14 5 (.i32 (tmPtr + n.a * tmNodeSize)) (hL14 ▸ (natBltTrueIff.mp rfl : 5 < 17))
            have hL5a := (listSetLength _ _ _ _ hSet5a).trans hL14
            obtain ⟨ls16, hSet16, _⟩ := listSetSomeOfLt ls5a 16 (.i64 ctxVal) (hL5a ▸ (natBltTrueIff.mp rfl : 16 < 17))
            have hL16 := (listSetLength _ _ _ _ hSet16).trans hL5a
            have hPre16 : ∀ k, k < 5 → listGetOpt ls16 k = listGetOpt ls0 k := fun k hk =>
              (listGetOptSetNe _ _ 16 k _ hSet16 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 5 k _ hSet5a (Nat.ne_of_lt hk)).trans
              ((listGetOptSetNe _ _ 14 k _ hSet14 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans
              ((listGetOptSetNe _ _ 13 k _ hSet13 (Nat.ne_of_lt (Nat.lt_trans hk (natBltTrueIff.mp rfl)))).trans (hPre9 k hk))))
            have hMidToB : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                ([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                   .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                   .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
                   .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                   .localGet 13, .i64Load 0, .localSet 14 ] ++
                 wasmIdxAddr 0 8 tmNodeSize ++
                 [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
                   .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
                   .localSet 16 ] ++
                 wasmConstIdxAddr scratchCtx 2 8 ++
                 [ .localGet 16, .i64Store 0,
                   .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
                   .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add ]) =
                .normal { stack := [.i32 (slot1 + 8), .i32 depthFuel, .i32 (ctx.length + 1), .i32 n.b, .i32 tmPtr], locals := ls16, mem := memC } := by
              rw [listAppendAssoc, listAppendAssoc, listAppendAssoc]
              change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                (([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                    .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                    .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13 ] ++
                  [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 13, .i64Load 0, .localSet 14 ]) ++ _) = _
              rw [listAppendAssoc]
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreA) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
                (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr n.a ctx.length depthFuel slot1 [] ls13 mem memA 1 ⟨lsA, Or.inr hExA⟩)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls13 memA (ltU64 1 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls13 memA)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 13] _ _ (execLocalGet mod (fuel1 + 1) 13 _ (listGetOptSetSelf _ _ _ _ hSet13))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 slot1 l1 [] ls13 memA hSlot1_32 (by rw [Nat.add_zero]; exact hLdL1))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 14] _ _ (execLocalSet mod (fuel1 + 1) 14 _ [] ls13 ls14 memA hSet14)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmIdxAddr 0 8 tmNodeSize) _ _
                (execIdxAddr mod (fuel1 + 1) 0 8 tmNodeSize tmPtr n.a [] ls14 memA
                  ((listGetOptSetNe _ _ 14 0 _ hSet14 (by decide)).trans ((listGetOptSetNe _ _ 13 0 _ hSet13 (by decide)).trans (hPre9 0 (natBltTrueIff.mp rfl))))
                  ((listGetOptSetNe _ _ 14 8 _ hSet14 (by decide)).trans ((listGetOptSetNe _ _ 13 8 _ hSet13 (by decide)).trans (hModA ▸ hG8_9)))
                  hTmPtr32 hA32 h32_32 hAMul32 hAddrA32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 5] _ _ (execLocalTee mod (fuel1 + 1) 5 _ [] ls14 ls5a memA hSet5a)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 (tmPtr + n.a * tmNodeSize) na.tag [] ls5a memA hAddrA32 (by rw [Nat.add_zero]; exact hLdTa))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) na.tag 1 [] ls5a memA hTa64 (ltU64 1 rfl))) ?_; dsimp only
              have hBranchVal : execInstrs mod (fuel1 + 1) { stack := [.i32 (cond (natEq na.tag 1) 1 0)], locals := ls5a, mem := memA }
                  [.ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ]] =
                  .normal { stack := [.i64 ctxVal], locals := ls5a, mem := memA } := by
                dsimp only [ctxVal]
                cases hT1 : natEq na.tag 1 with
                | false =>
                  rw [if_neg Bool.noConfusion]; dsimp only [cond]
                  rw [execIfElseFalse mod (fuel1 + 1) 0 [] ls5a memA (.val .i64) _ _ rfl,
                      execI64Const mod (fuel1 + 1) noneMaskSentinel _ noneMaskSentinelLtU64]; rfl
                | true =>
                  rw [if_pos rfl]; dsimp only [cond]
                  rw [execIfElseTrue mod (fuel1 + 1) 1 [] ls5a memA (.val .i64) _ _ (by decide)]
                  have hLd : execInstrs mod (fuel1 + 1) { stack := [], locals := ls5a, mem := memA } [.localGet 5, .i64Load 8] =
                      .normal { stack := [.i64 na.a], locals := ls5a, mem := memA } := by
                    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ (listGetOptSetSelf _ _ _ _ hSet5a))) ?_; dsimp only
                    exact execI64Load mod (fuel1 + 1) 8 (tmPtr + n.a * tmNodeSize) na.a [] ls5a memA hAddrA32 hLdAa
                  rw [hLd]; rfl
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse (.val .i64) _ _] _ _ hBranchVal) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 16] _ _ (execLocalSet mod (fuel1 + 1) 16 _ [] ls5a ls16 memA hSet16)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchCtx 2 8) _ _
                (execConstIdxAddr mod (fuel1 + 1) scratchCtx 2 8 ctx.length [] ls16 memA (hPre16 2 (natBltTrueIff.mp rfl)) hSC32 hCtx32 h8_32 hCtx8_32 hCtxAddr32)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 16] _ _ (execLocalGet mod (fuel1 + 1) 16 _ (listGetOptSetSelf _ _ _ _ hSet16))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 (scratchCtx + ctx.length * 8) ctxVal [] ls16 memA memC hCtxAddr32 hCtxVal64 (by rw [Nat.add_zero]; exact hSCtx))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ (hPre16 0 (natBltTrueIff.mp rfl)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 9] _ _ (execLocalGet mod (fuel1 + 1) 9 _ ((listGetOptSetNe _ _ 16 9 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 5 9 _ hSet5a (by decide)).trans ((listGetOptSetNe _ _ 14 9 _ hSet14 (by decide)).trans ((listGetOptSetNe _ _ 13 9 _ hSet13 (by decide)).trans (hModB ▸ hG9_9))))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ (hPre16 2 (natBltTrueIff.mp rfl)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Add] _ _ (execI32Add mod (fuel1 + 1) ctx.length 1 _ ls16 memC hCtx32 (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)) (ltU32OfLePage (Nat.le_trans hCtxLt (natBleTrueIff 32 65536 |>.mp rfl))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ (hPre16 3 (natBltTrueIff.mp rfl)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 1] _ _ (execI32Const mod (fuel1 + 1) 1 _ (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Sub] _ _ (execI32Sub mod (fuel1 + 1) (depthFuel + 1) 1 _ ls16 memC hDF32 (ltU32OfLePage (natBleTrueIff 1 65536 |>.mp rfl)) (Nat.succ_le_succ (Nat.zero_le _)))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 13] _ _ (execLocalGet mod (fuel1 + 1) 13 _ ((listGetOptSetNe _ _ 16 13 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 5 13 _ hSet5a (by decide)).trans ((listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet13)))))) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 8] _ _ (execI32Const mod (fuel1 + 1) 8 _ h8_32)) ?_; dsimp only
              exact execI32Add mod (fuel1 + 1) slot1 8 _ ls16 memC hSlot1_32 h8_32 hSlot2_32
            have hCtx'Len : (ctx ++ [domSort]).length = ctx.length + 1 := listLengthAppend ctx [domSort]
            have ihB := ih fuel1 n.b (slot1 + 8) lvls1 (ctx ++ [domSort]) memC
              (Nat.le_trans (Nat.le_succ depthFuel) hDFLe) hF1 hBLtTm (Nat.le_trans hNumLvl0 hLen1) hWf1 (hCtx'Len.symm ▸ hCtxLt) hCtxBnd'
              (Nat.le_trans (Nat.le_add_right scratchSortOut _) (Nat.le_add_right slot1 8)) hSlot2End (hPgC.symm ▸ hPgA.symm ▸ hPages) hTmDagC hLvlDagC hNextC hCtxC
            obtain ⟨lsB, memB, hPgB, hPB0, hPBCtx', hResB⟩ := ihB
            have hPBCtx : memPreservesRange memC memB scratchCtx (scratchCtx + ctx.length * 8) :=
              memPreservesRangeSub hPBCtx' (Nat.le_refl _) (by rw [hCtx'Len, Nat.succ_mul]; exact Nat.add_le_add_left (Nat.le_add_right _ 8) scratchCtx)
            have hPBAll0 : memPreservesRange mem memB 0 xingCallerEnd := memPreservesRangeTrans hPA0 (memPreservesRangeTrans hPC0 hPB0)
            have hPBAllCtx : memPreservesRange mem memB scratchCtx (scratchCtx + ctx.length * 8) := memPreservesRangeTrans hPACtx (memPreservesRangeTrans hPCCtx hPBCtx)
            cases hSB : sortOfDag tms depthFuel lvls1 (ctx ++ [domSort]) n.b with
            | none =>
              rw [hSB] at hResB
              have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
                rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hD, if_pos rfl, hSA]; dsimp only; rw [hGna]; dsimp only; rw [hSB]
              rw [hSortN]
              refine ⟨ls16, memB, hPgB.trans (hPgC.trans hPgA), hPBAll0, hPBAllCtx, Or.inr (hTake4Ret ?_)⟩
              unfold wasmSortOfPiBranch
              change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                ((([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                     .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                     .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
                     .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                     .localGet 13, .i64Load 0, .localSet 14 ] ++
                   wasmIdxAddr 0 8 tmNodeSize ++
                   [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
                     .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
                     .localSet 16 ] ++
                   wasmConstIdxAddr scratchCtx 2 8 ++
                   [ .localGet 16, .i64Store 0,
                     .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
                     .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add ]) ++
                  [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ]) ++ _) = _
              apply execInstrsAppendRet
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hMidToB) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
                (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr n.b (ctx.length + 1) depthFuel (slot1 + 8) [] ls16 memC memB 0 ⟨lsB, hCtx'Len ▸ hResB⟩)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] ls16 memB u64ModPos)) ?_; dsimp only
              exact execGuardRetZero mod (fuel1 + 1) true [] ls16 memB
            | some p2 =>
              cases p2 with
              | mk lvls2 l2 =>
                rw [hSB] at hResB
                obtain ⟨hExB, hLvlDagB, hNextB, hLdL2⟩ := hResB
                have hL2_64 : l2 < u64Mod := loadU64LELt hLdL2
                have ⟨_, hWf2, _⟩ := sortOfDagWfMono numLvl0 tms hTmWf depthFuel lvls1 (ctx ++ [domSort]) n.b lvls2 l2 (Nat.le_trans hNumLvl0 hLen1) hWf1 hCtxBnd' hBLtTm hSB
                have hLvl2Le : lvls2.length ≤ maxLevelNodes := levelDagWfLen hWf2
                have hLvl2_64 : lvls2.length < u64Mod := ltU64 lvls2.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hLvl2Le (natBltTrueIff.mp rfl : 128 < 1024)))
                obtain ⟨ls15, hSet15, _⟩ := listSetSomeOfLt ls16 15 (.i64 l2) (hL16 ▸ (natBltTrueIff.mp rfl : 15 < 17))
                have hL15 := (listSetLength _ _ _ _ hSet15).trans hL16
                obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls15 10 (.i64 lvls2.length) (hL15 ▸ (natBltTrueIff.mp rfl : 10 < 17))
                have hL10 := (listSetLength _ _ _ _ hSet10).trans hL15
                have hToNext2 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                    (([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                        .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                        .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
                        .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                        .localGet 13, .i64Load 0, .localSet 14 ] ++
                      wasmIdxAddr 0 8 tmNodeSize ++
                      [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
                        .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
                        .localSet 16 ] ++
                      wasmConstIdxAddr scratchCtx 2 8 ++
                      [ .localGet 16, .i64Store 0,
                        .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
                        .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add ]) ++
                     [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                       .localGet 13, .i64Load 8, .localSet 15,
                       .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ]) =
                    .normal { stack := [.i32 (cond (Nat.ble maxLevelNodes lvls2.length) 1 0)], locals := ls10, mem := memB } := by
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hMidToB) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
                    (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr n.b (ctx.length + 1) depthFuel (slot1 + 8) [] ls16 memC memB 1 ⟨lsB, Or.inr (hCtx'Len ▸ hExB)⟩)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls16 memB (ltU64 1 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls16 memB)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 13] _ _ (execLocalGet mod (fuel1 + 1) 13 _ ((listGetOptSetNe _ _ 16 13 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 5 13 _ hSet5a (by decide)).trans ((listGetOptSetNe _ _ 14 13 _ hSet14 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet13)))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 8] _ _ (execI64Load mod (fuel1 + 1) 8 slot1 l2 [] ls16 memB hSlot1_32 hLdL2)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 15] _ _ (execLocalSet mod (fuel1 + 1) 15 _ [] ls16 ls15 memB hSet15)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchNextLvl lvls2.length [] ls15 memB hSN32 (by rw [Nat.add_zero]; exact hNextB))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 10] _ _ (execLocalTee mod (fuel1 + 1) 10 _ [] ls15 ls10 memB hSet10)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const maxLevelNodes] _ _ (execI64Const mod (fuel1 + 1) maxLevelNodes _ (ltU64 maxLevelNodes rfl))) ?_; dsimp only
                  exact execI64GeU mod (fuel1 + 1) lvls2.length maxLevelNodes [] ls10 memB hLvl2_64 (ltU64 maxLevelNodes rfl)
                cases hCap2 : Nat.blt lvls2.length maxLevelNodes with
                | false =>
                  have hSortN : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx = none := by
                    rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hD, if_pos rfl, hSA]; dsimp only; rw [hGna]; dsimp only; rw [hSB]; dsimp only; rw [hCap2, if_neg Bool.noConfusion]
                  rw [hSortN]
                  refine ⟨ls10, memB, hPgB.trans (hPgC.trans hPgA), hPBAll0, hPBAllCtx, Or.inr (hTake4Ret ?_)⟩
                  unfold wasmSortOfPiBranch
                  change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                    (((([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                          .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                          .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
                          .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                          .localGet 13, .i64Load 0, .localSet 14 ] ++
                        wasmIdxAddr 0 8 tmNodeSize ++
                        [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
                          .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
                          .localSet 16 ] ++
                        wasmConstIdxAddr scratchCtx 2 8 ++
                        [ .localGet 16, .i64Store 0,
                          .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
                          .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add ]) ++
                       [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                         .localGet 13, .i64Load 8, .localSet 15,
                         .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ]) ++
                      [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
                  apply execInstrsAppendRet
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToNext2) ?_; dsimp only
                  rw [natBleTrueOfLe (natBltFalseLe hCap2)]
                  exact execGuardRetZero mod (fuel1 + 1) true [] ls10 memB
                | true =>
                  have hLen2Lt : lvls2.length < maxLevelNodes := natBltTrueIff.mp hCap2
                  have hSortS : sortOfDag tms (depthFuel + 1) lvls ctx tmIdx =
                      some (lvls2 ++ [{ tag := 4, a := l1, b := l2 }], lvls2.length) := by
                    rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT]; dsimp only; rw [hD, if_pos rfl, hSA]; dsimp only; rw [hGna]; dsimp only; rw [hSB]; dsimp only; rw [hCap2, if_pos rfl]
                  rw [hSortS]
                  have hLen2_32 : lvls2.length < u32Mod := ltU32OfLePage (Nat.le_trans hLvl2Le (natBleTrueIff 128 65536 |>.mp rfl))
                  have hLen2_24Le : lvls2.length * levelNodeSize + levelNodeSize ≤ 3072 := by
                    have h1 : (lvls2.length + 1) * 24 ≤ 128 * 24 := Nat.mul_le_mul_right 24 hLen2Lt
                    rw [Nat.succ_mul] at h1; exact h1
                  have hLen2_24_32 : lvls2.length * levelNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_trans hLen2_24Le (natBleTrueIff 3072 65536 |>.mp rfl)))
                  have hLAddr2_32 : scratchLevelTmp + lvls2.length * levelNodeSize < u32Mod :=
                    ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 24) hLen2_24Le) scratchLevelTmp) (natBleTrueIff 59776 65536 |>.mp rfl))
                  have hLen2_1_64 : lvls2.length + 1 < u64Mod := ltU64 (lvls2.length + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hLen2Lt (natBltTrueIff.mp rfl : 128 < 1024)))
                  have hPgBAll : 1 ≤ memB.pages := (hPgB.trans (hPgC.trans hPgA)).symm ▸ hPages
                  obtain ⟨m1, m2, m3, hS1, hS2, hS3, hPg3, hPLo3, _, hDag3⟩ :=
                    storeLevelNodeExtend (n := { tag := 4, a := l1, b := l2 }) hPgBAll hLen2Lt (ltU64 4 rfl) hL1_64 hL2_64 hLvlDagB
                  obtain ⟨m4, hS4, hPg4⟩ := storeU64LEPageOk (hPg3.symm ▸ hPgBAll) (natBleTrueIff 59784 65536 |>.mp rfl)
                  obtain ⟨m5, hS5, hPg5⟩ := storeU64LEPageOk ((hPg4.trans hPg3).symm ▸ hPgBAll) hOutHi
                  obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i32 lvls2.length) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 17))
                  have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
                  obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i32 (scratchLevelTmp + lvls2.length * levelNodeSize)) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 17))
                  have hP45Lo : memPreservesRange m3 m5 0 scratchNextLvl :=
                    memPreservesRangeTrans (memPreservesRangeStoreDisj hS4 (Or.inr (Nat.le_refl _)))
                      (memPreservesRangeStoreDisj hS5 (Or.inr (Nat.le_trans (natBleTrueIff 59776 59784 |>.mp rfl) hOutLo)))
                  have hP5Lo : memPreservesRange memB m5 0 scratchLevelTmp :=
                    memPreservesRangeTrans hPLo3 (memPreservesRangeSub hP45Lo (Nat.zero_le _) (natBleTrueIff 56704 59776 |>.mp rfl))
                  have hDag5 : memHasLevelDag m5 scratchLevelTmp (lvls2 ++ [{ tag := 4, a := l1, b := l2 }]) := by
                    have hEnd5 : scratchLevelTmp + (lvls2 ++ [{ tag := 4, a := l1, b := l2 }]).length * levelNodeSize ≤ scratchNextLvl := by
                      rw [listLengthAppend]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLen2Lt) scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)
                    exact memHasLevelDagPreserved hP45Lo (Nat.zero_le _) hEnd5 hDag3
                  refine ⟨ls12, m5, (hPg5.trans (hPg4.trans hPg3)).trans (hPgB.trans (hPgC.trans hPgA)),
                    memPreservesRangeTrans hPBAll0 (memPreservesRangeSub hP5Lo (Nat.zero_le _) (natBleTrueIff 32768 56704 |>.mp rfl)),
                    memPreservesRangeTrans hPBAllCtx (memPreservesRangeSub hP5Lo (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hCtxLe) scratchCtx) (natBleTrueIff 56704 56704 |>.mp rfl))),
                    hTake4Ret ?_, hDag5,
                    by rw [listLengthAppend]; change loadU64LE m5 59776 = some (lvls2.length + 1); rw [loadU64LEStoreU64LEDisjoint hS5 (Or.inr hOutLo), loadU64LEStoreU64LESelf hS4, i64MaskId hLen2_1_64],
                    (loadU64LEStoreU64LESelf hS5).trans (congrArg some (i64MaskId hLvl2_64))⟩
                  unfold wasmSortOfPiBranch
                  change execInstrs mod (fuel1 + 1) { stack := [], locals := ls9, mem := mem }
                    ((([ .localGet 2, .i32Const maxCtxDepth, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
                         .i32Const scratchSortOut, .localGet 3, .i32Const 16, .i32Mul, .i32Add, .localSet 13,
                         .localGet 0, .localGet 8, .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 13,
                         .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                         .localGet 13, .i64Load 0, .localSet 14 ] ++
                       wasmIdxAddr 0 8 tmNodeSize ++
                       [ .localTee 5, .i64Load 0, .i64Const 1, .i64Eq,
                         .ifElse (.val .i64) [ .localGet 5, .i64Load 8 ] [ .i64Const noneMaskSentinel ],
                         .localSet 16 ] ++
                       wasmConstIdxAddr scratchCtx 2 8 ++
                       [ .localGet 16, .i64Store 0,
                         .localGet 0, .localGet 9, .localGet 2, .i32Const 1, .i32Add,
                         .localGet 3, .i32Const 1, .i32Sub, .localGet 13, .i32Const 8, .i32Add ]) ++
                      [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                        .localGet 13, .i64Load 8, .localSet 15,
                        .i32Const scratchNextLvl, .i64Load 0, .localTee 10, .i64Const maxLevelNodes, .i64GeU ]) ++
                     ([ .ifElse .empty [ .i64Const 0, .ret ] [], .localGet 10, .i32WrapI64, .localSet 11 ] ++
                      (wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize ++
                       [ .localTee 12, .i64Const 4, .i64Store 0,
                         .localGet 12, .localGet 14, .i64Store 8,
                         .localGet 12, .localGet 15, .i64Store 16,
                         .i32Const scratchNextLvl, .localGet 10, .i64Const 1, .i64Add, .i64Store 0,
                         .localGet 4, .localGet 10, .i64Store 0,
                         .i64Const 1, .ret ]))) = _
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToNext2) ?_; dsimp only
                  rw [natBleFalseOfGt hLen2Lt]
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls10 memB)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ (listGetOptSetSelf _ _ _ _ hSet10))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) lvls2.length [] ls10 memB; rw [natModEqOfLt hLen2_32] at h; exact h)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 11] _ _ (execLocalSet mod (fuel1 + 1) 11 _ [] ls10 ls11 memB hSet11)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmConstIdxAddr scratchLevelTmp 11 levelNodeSize) _ _
                    (execConstIdxAddr mod (fuel1 + 1) scratchLevelTmp 11 levelNodeSize lvls2.length [] ls11 memB (listGetOptSetSelf _ _ _ _ hSet11) hSL32 hLen2_32 h24_32 hLen2_24_32 hLAddr2_32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 12] _ _ (execLocalTee mod (fuel1 + 1) 12 _ [] ls11 ls12 memB hSet12)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 4] _ _ (execI64Const mod (fuel1 + 1) 4 _ (ltU64 4 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 _ 4 [] ls12 memB m1 hLAddr2_32 (ltU64 4 rfl) (by rw [Nat.add_zero]; exact hS1))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 14] _ _ (execLocalGet mod (fuel1 + 1) 14 _
                    ((listGetOptSetNe _ _ 12 14 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 14 _ hSet11 (by decide)).trans
                    ((listGetOptSetNe _ _ 10 14 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 15 14 _ hSet15 (by decide)).trans
                    ((listGetOptSetNe _ _ 16 14 _ hSet16 (by decide)).trans ((listGetOptSetNe _ _ 5 14 _ hSet5a (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet14))))))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 8] _ _ (execI64Store mod (fuel1 + 1) 8 _ l1 [] ls12 m1 m2 hLAddr2_32 hL1_64 hS2)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 15] _ _ (execLocalGet mod (fuel1 + 1) 15 _
                    ((listGetOptSetNe _ _ 12 15 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 15 _ hSet11 (by decide)).trans
                    ((listGetOptSetNe _ _ 10 15 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet15)))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 16] _ _ (execI64Store mod (fuel1 + 1) 16 _ l2 [] ls12 m2 m3 hLAddr2_32 hL2_64 hS3)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Add] _ _ (execI64Add mod (fuel1 + 1) lvls2.length 1 [.i32 scratchNextLvl] ls12 m3 hLvl2_64 (ltU64 1 rfl) hLen2_1_64)) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 scratchNextLvl (lvls2.length + 1) [] ls12 m3 m4 hSN32 hLen2_1_64 (by rw [Nat.add_zero]; exact hS4))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _
                    ((listGetOptSetNe _ _ 12 4 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 4 _ hSet11 (by decide)).trans
                    ((listGetOptSetNe _ _ 10 4 _ hSet10 (by decide)).trans ((listGetOptSetNe _ _ 15 4 _ hSet15 (by decide)).trans (hPre16 4 (natBltTrueIff.mp rfl)))))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 outLvlPtr lvls2.length [] ls12 m4 m5 hOut32 hLvl2_64 (by rw [Nat.add_zero]; exact hS5))) ?_; dsimp only
                  refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
                  exact execRet mod (fuel1 + 1) { stack := [.i64 1], locals := ls12, mem := m5 }
    | 2 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 3 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 5 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 6 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 7 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 8 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 9 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | 10 => exact hFallthrough (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [hT]; rfl) (by rw [sortOfDagSucc]; rw [hGn]; dsimp only; rw [hT])
    | k + 11 => unfold tmNodeWf at hNWf; rw [hT] at hNWf; exact Bool.noConfusion hNWf

/-- Shared copy-loop helper: copies `lvls` from `lvlPtr` (local 0) to `scratchLevelTmp`
    and increments `nextLoc` from `0` to `lvls.length`. -/
private theorem execCopyLvlsLoop (mod : WModule) (fuel iLoc srcLoc dstLoc nextLoc lvlPtr : Nat)
    (lvls : List LevelNode) (lsInit : List WVal) (mem : WMem)
    (hILoc : 2 ≤ iLoc) (hSrcGt : iLoc < srcLoc) (hDstGt : srcLoc < dstLoc) (hNextGt : dstLoc < nextLoc)
    (hNextLt : nextLoc < lsInit.length)
    (hG0 : listGetOpt lsInit 0 = some (.i32 lvlPtr))
    (hG1 : listGetOpt lsInit 1 = some (.i32 lvls.length))
    (hGNext : listGetOpt lsInit nextLoc = some (.i64 0))
    (hLenLe : lvls.length ≤ maxLevelNodes)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages)
    (hFuel : lvls.length + 1 ≤ fuel)
    (hDag : memHasLevelDag mem lvlPtr lvls) :
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      memPreservesRange mem memOut 0 scratchLevelTmp ∧
      memHasLevelDag memOut scratchLevelTmp lvls ∧
      lsOut.length = lsInit.length ∧
      (∀ k, k < iLoc → listGetOpt lsOut k = listGetOpt lsInit k) ∧
      listGetOpt lsOut nextLoc = some (.i64 lvls.length) ∧
      execInstrs mod fuel { stack := [], locals := lsInit, mem := mem }
        (wasmForLoop iLoc 1 (wasmCopyLvlsStep iLoc srcLoc dstLoc nextLoc)) =
      .normal { stack := [], locals := lsOut, mem := memOut } := by
  have hLvlPtr32 : lvlPtr < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right lvlPtr _) hLvlEnd) (natBleTrueIff 32768 65536 |>.mp rfl))
  have hLen32 : lvls.length < u32Mod := ltU32OfLePage (Nat.le_trans hLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hSL32 : scratchLevelTmp < u32Mod := ltU32OfLePage (natBleTrueIff 56704 65536 |>.mp rfl)
  have h24_32 : levelNodeSize < u32Mod := ltU32OfLePage (natBleTrueIff 24 65536 |>.mp rfl)
  have hILt : iLoc < lsInit.length := Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hSrcGt hDstGt) hNextGt) hNextLt
  have hSrcLt : srcLoc < lsInit.length := Nat.lt_trans (Nat.lt_trans hDstGt hNextGt) hNextLt
  have hDstLt : dstLoc < lsInit.length := Nat.lt_trans hNextGt hNextLt
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m.pages = mem.pages ∧
    memPreservesRange mem m 0 scratchLevelTmp ∧
    (∀ j nj, j < i → listGetOpt lvls j = some nj →
      loadU64LE m (scratchLevelTmp + j * levelNodeSize) = some nj.tag ∧
      loadU64LE m (scratchLevelTmp + j * levelNodeSize + 8) = some nj.a ∧
      loadU64LE m (scratchLevelTmp + j * levelNodeSize + 16) = some nj.b) ∧
    ls.length = lsInit.length ∧
    (∀ k, k < iLoc → listGetOpt ls k = listGetOpt lsInit k) ∧
    listGetOpt ls nextLoc = some (.i64 i)
  obtain ⟨lsStart, hSetStart, _⟩ := listSetSomeOfLt lsInit iLoc (.i32 0) hILt
  have hInv0 : Inv 0 lsStart mem :=
    ⟨rfl, memPreservesRangeRefl _ _ _, fun _ _ h => absurd h (Nat.not_lt_zero _),
     (listSetLength _ _ _ _ hSetStart).trans rfl,
     fun k hk => listGetOptSetNe _ _ iLoc k _ hSetStart (Nat.ne_of_lt hk),
     (listGetOptSetNe _ _ iLoc nextLoc _ hSetStart (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans hSrcGt hDstGt) hNextGt))).trans hGNext⟩
  have hLoop := execWasmForLoop mod iLoc 1 lvls.length fuel (wasmCopyLvlsStep iLoc srcLoc dstLoc nextLoc)
    Inv 0 hLen32 (Nat.add_zero (lvls.length + 1) ▸ hFuel) lsInit lsStart mem hSetStart
    ((listGetOptSetNe _ _ iLoc 1 _ hSetStart (Nat.ne_of_lt (Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl) hILoc))).trans hG1) hInv0
    (fun f i ls m hi _ hI hGetI hGetLim => by
      have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLenLe
      have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
      have hI64 : i < u64Mod := ltU64 i (natBltTrueOfLt (Nat.lt_trans hILt128 (natBltTrueIff.mp rfl : 128 < 1024)))
      have hI1_64 : i + 1 < u64Mod := ltU64 (i + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hILt128 (natBltTrueIff.mp rfl : 128 < 1024)))
      obtain ⟨ni, hGni⟩ := listGetOptSomeOfLt lvls i hi
      have hI24Le : i * levelNodeSize + levelNodeSize ≤ lvls.length * levelNodeSize := by
        have h1 : (i + 1) * 24 ≤ lvls.length * 24 := Nat.mul_le_mul_right 24 hi; rw [Nat.succ_mul] at h1; exact h1
      have hI24Max : i * levelNodeSize + levelNodeSize ≤ 3072 := by
        have h1 : (i + 1) * 24 ≤ 128 * 24 := Nat.mul_le_mul_right 24 hILt128; rw [Nat.succ_mul] at h1; exact h1
      have hI24_32 : i * levelNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_trans hI24Max (natBleTrueIff 3072 65536 |>.mp rfl)))
      have hSrcEnd : lvlPtr + i * levelNodeSize + levelNodeSize ≤ scratchLevelTmp :=
        Nat.le_trans (Nat.add_assoc lvlPtr (i * levelNodeSize) levelNodeSize ▸ Nat.add_le_add_left hI24Le lvlPtr) (Nat.le_trans hLvlEnd (natBleTrueIff 32768 56704 |>.mp rfl))
      have hSrc32 : lvlPtr + i * levelNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_trans hSrcEnd (natBleTrueIff 56704 65536 |>.mp rfl)))
      have hDstEnd : scratchLevelTmp + i * levelNodeSize + levelNodeSize ≤ scratchNextLvl :=
        Nat.le_trans (Nat.add_assoc scratchLevelTmp (i * levelNodeSize) levelNodeSize ▸ Nat.add_le_add_left hI24Max scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)
      have hDst32 : scratchLevelTmp + i * levelNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_trans hDstEnd (natBleTrueIff 59776 65536 |>.mp rfl)))
      have ⟨hLdT0, hLdA0, hLdB0⟩ := hDag i ni hGni
      have hLdT : loadU64LE m (lvlPtr + i * levelNodeSize) = some ni.tag :=
        (hI.2.1 _ (Nat.zero_le _) (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) hSrcEnd)).trans hLdT0
      have hLdA : loadU64LE m (lvlPtr + i * levelNodeSize + 8) = some ni.a :=
        (hI.2.1 _ (Nat.zero_le _) (Nat.le_trans (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) hSrcEnd)).trans hLdA0
      have hLdB : loadU64LE m (lvlPtr + i * levelNodeSize + 16) = some ni.b :=
        (hI.2.1 _ (Nat.zero_le _) (Nat.add_assoc _ 16 8 ▸ hSrcEnd)).trans hLdB0
      have hTLt : ni.tag < u64Mod := loadU64LELt hLdT
      have hALt : ni.a < u64Mod := loadU64LELt hLdA
      have hBLt : ni.b < u64Mod := loadU64LELt hLdB
      have hB0 : scratchLevelTmp + i * levelNodeSize + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _) (Nat.le_trans hDstEnd (natBleTrueIff 59776 65536 |>.mp rfl))
      have hB1 : scratchLevelTmp + i * levelNodeSize + 8 + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) (Nat.le_trans hDstEnd (natBleTrueIff 59776 65536 |>.mp rfl))
      have hB2 : scratchLevelTmp + i * levelNodeSize + 16 + 8 ≤ xingPageBytes := Nat.le_trans (Nat.add_assoc _ 16 8 ▸ hDstEnd) (natBleTrueIff 59776 65536 |>.mp rfl)
      obtain ⟨m1, hS1, hPg1⟩ := storeU64LEPageOk (hI.1.symm ▸ hPages) hB0
      obtain ⟨m2, hS2, hPg2⟩ := storeU64LEPageOk ((hPg1.trans hI.1).symm ▸ hPages) hB1
      obtain ⟨m3, hS3, hPg3⟩ := storeU64LEPageOk ((hPg2.trans (hPg1.trans hI.1)).symm ▸ hPages) hB2
      have hP123 : memPreservesRange m m3 0 scratchLevelTmp :=
        memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right scratchLevelTmp _)))
          (memPreservesRangeTrans (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_trans (Nat.le_add_right scratchLevelTmp _) (Nat.le_add_right _ 8))))
            (memPreservesRangeStoreDisj hS3 (Or.inr (Nat.le_trans (Nat.le_add_right scratchLevelTmp _) (Nat.le_add_right _ 16)))))
      have hP1 : memPreservesRange m m1 0 scratchLevelTmp := memPreservesRangeStoreDisj hS1 (Or.inr (Nat.le_add_right scratchLevelTmp _))
      have hP2 : memPreservesRange m m2 0 scratchLevelTmp := memPreservesRangeTrans hP1 (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_trans (Nat.le_add_right scratchLevelTmp _) (Nat.le_add_right _ 8))))
      obtain ⟨lsS, hSetS, _⟩ := listSetSomeOfLt ls srcLoc (.i32 (lvlPtr + i * levelNodeSize)) (hI.2.2.2.1.symm ▸ hSrcLt)
      have hLS := (listSetLength _ _ _ _ hSetS).trans hI.2.2.2.1
      obtain ⟨lsD, hSetD, _⟩ := listSetSomeOfLt lsS dstLoc (.i32 (scratchLevelTmp + i * levelNodeSize)) (hLS.symm ▸ hDstLt)
      have hLD := (listSetLength _ _ _ _ hSetD).trans hLS
      obtain ⟨lsN, hSetN, _⟩ := listSetSomeOfLt lsD nextLoc (.i64 (i + 1)) (hLD.symm ▸ hNextLt)
      have hLN := (listSetLength _ _ _ _ hSetN).trans hLD
      obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt lsN iLoc (.i32 (i + 1)) (hLN.symm ▸ hILt)
      have hPreN : ∀ k, k < iLoc → listGetOpt lsN k = listGetOpt lsInit k := fun k hk =>
        (listGetOptSetNe _ _ nextLoc k _ hSetN (Nat.ne_of_lt (Nat.lt_trans hk (Nat.lt_trans (Nat.lt_trans hSrcGt hDstGt) hNextGt)))).trans
        ((listGetOptSetNe _ _ dstLoc k _ hSetD (Nat.ne_of_lt (Nat.lt_trans hk (Nat.lt_trans hSrcGt hDstGt)))).trans
        ((listGetOptSetNe _ _ srcLoc k _ hSetS (Nat.ne_of_lt (Nat.lt_trans hk hSrcGt))).trans (hI.2.2.2.2.1 k hk)))
      refine ⟨lsN, m3, ?_,
        (listGetOptSetNe _ _ nextLoc iLoc _ hSetN (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans hSrcGt hDstGt) hNextGt))).trans
          ((listGetOptSetNe _ _ dstLoc iLoc _ hSetD (Nat.ne_of_lt (Nat.lt_trans hSrcGt hDstGt))).trans
          ((listGetOptSetNe _ _ srcLoc iLoc _ hSetS (Nat.ne_of_lt hSrcGt)).trans hGetI)),
        (hPreN 1 (Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl) hILoc)).trans hG1,
        lsNext, hSetNext, ?_⟩
      · unfold wasmCopyLvlsStep
        rw [listAppendAssoc, listAppendAssoc]
        refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 iLoc levelNodeSize) _ _
          (execIdxAddr mod f 0 iLoc levelNodeSize lvlPtr i [] ls m
            ((hI.2.2.2.2.1 0 (Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl) hILoc)).trans hG0) hGetI hLvlPtr32 hI32 h24_32 hI24_32 hSrc32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localSet srcLoc] _ _ (execLocalSet mod f srcLoc _ [] ls lsS m hSetS)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ (wasmConstIdxAddr scratchLevelTmp iLoc levelNodeSize) _ _
          (execConstIdxAddr mod f scratchLevelTmp iLoc levelNodeSize i [] lsS m
            ((listGetOptSetNe _ _ srcLoc iLoc _ hSetS (Nat.ne_of_lt hSrcGt)).trans hGetI) hSL32 hI32 h24_32 hI24_32 hDst32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee dstLoc] _ _ (execLocalTee mod f dstLoc _ [] lsS lsD m hSetD)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet srcLoc] _ _ (execLocalGet mod f srcLoc _ ((listGetOptSetNe _ _ dstLoc srcLoc _ hSetD (Nat.ne_of_lt hDstGt)).trans (listGetOptSetSelf _ _ _ _ hSetS)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (lvlPtr + i * levelNodeSize) ni.tag [.i32 (scratchLevelTmp + i * levelNodeSize)] lsD m hSrc32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Store 0] _ _ (execI64Store mod f 0 (scratchLevelTmp + i * levelNodeSize) ni.tag [] lsD m m1 hDst32 hTLt (by rw [Nat.add_zero]; exact hS1))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet dstLoc] _ _ (execLocalGet mod f dstLoc _ (listGetOptSetSelf _ _ _ _ hSetD))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet srcLoc] _ _ (execLocalGet mod f srcLoc _ ((listGetOptSetNe _ _ dstLoc srcLoc _ hSetD (Nat.ne_of_lt hDstGt)).trans (listGetOptSetSelf _ _ _ _ hSetS)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (lvlPtr + i * levelNodeSize) ni.a [.i32 (scratchLevelTmp + i * levelNodeSize)] lsD m1 hSrc32 ((hP1 _ (Nat.zero_le _) (Nat.le_trans (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _) hSrcEnd)).trans hLdA))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Store 8] _ _ (execI64Store mod f 8 (scratchLevelTmp + i * levelNodeSize) ni.a [] lsD m1 m2 hDst32 hALt hS2)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet dstLoc] _ _ (execLocalGet mod f dstLoc _ (listGetOptSetSelf _ _ _ _ hSetD))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet srcLoc] _ _ (execLocalGet mod f srcLoc _ ((listGetOptSetNe _ _ dstLoc srcLoc _ hSetD (Nat.ne_of_lt hDstGt)).trans (listGetOptSetSelf _ _ _ _ hSetS)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (lvlPtr + i * levelNodeSize) ni.b [.i32 (scratchLevelTmp + i * levelNodeSize)] lsD m2 hSrc32 ((hP2 _ (Nat.zero_le _) (Nat.add_assoc _ 16 8 ▸ hSrcEnd)).trans hLdB))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Store 16] _ _ (execI64Store mod f 16 (scratchLevelTmp + i * levelNodeSize) ni.b [] lsD m2 m3 hDst32 hBLt hS3)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localGet nextLoc] _ _ (execLocalGet mod f nextLoc _ ((listGetOptSetNe _ _ dstLoc nextLoc _ hSetD (Nat.ne_of_gt hNextGt)).trans ((listGetOptSetNe _ _ srcLoc nextLoc _ hSetS (Nat.ne_of_gt (Nat.lt_trans hDstGt hNextGt))).trans hI.2.2.2.2.2)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f i 1 [] lsD m3 hI64 (ltU64 1 rfl) hI1_64)) ?_; dsimp only
        exact execLocalSet mod f nextLoc _ [] lsD lsN m3 hSetN
      · refine ⟨hPg3.trans (hPg2.trans (hPg1.trans hI.1)), memPreservesRangeTrans hI.2.1 hP123, ?_,
          (listSetLength _ _ _ _ hSetNext).trans hLN,
          fun k hk => (listGetOptSetNe _ _ iLoc k _ hSetNext (Nat.ne_of_lt hk)).trans (hPreN k hk),
          (listGetOptSetNe _ _ iLoc nextLoc _ hSetNext (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans hSrcGt hDstGt) hNextGt))).trans (listGetOptSetSelf _ _ _ _ hSetN)⟩
        intro j nj hj hGj
        cases Nat.lt_or_ge j i with
        | inl hLt =>
          have hPrev := hI.2.2.1 j nj hLt hGj
          have hDisjJ : scratchLevelTmp + j * levelNodeSize + levelNodeSize ≤ scratchLevelTmp + i * levelNodeSize := by
            have h1 : (j + 1) * 24 ≤ i * 24 := Nat.mul_le_mul_right 24 hLt; rw [Nat.succ_mul] at h1
            rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 scratchLevelTmp
          have hPJ : memPreservesRange m m3 (scratchLevelTmp + j * levelNodeSize) (scratchLevelTmp + j * levelNodeSize + levelNodeSize) :=
            memPreservesRangeTrans (memPreservesRangeStoreDisj hS1 (Or.inr hDisjJ))
              (memPreservesRangeTrans (memPreservesRangeStoreDisj hS2 (Or.inr (Nat.le_trans hDisjJ (Nat.le_add_right _ 8))))
                (memPreservesRangeStoreDisj hS3 (Or.inr (Nat.le_trans hDisjJ (Nat.le_add_right _ 16)))))
          exact ⟨(hPJ _ (Nat.le_refl _) (Nat.add_le_add_left (natBleTrueIff 8 24 |>.mp rfl) _)).trans hPrev.1,
            (hPJ _ (Nat.le_add_right _ 8) (Nat.add_assoc _ 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 24 |>.mp rfl) _)).trans hPrev.2.1,
            (hPJ _ (Nat.le_add_right _ 16) (Nat.add_assoc _ 16 8 ▸ Nat.le_refl _)).trans hPrev.2.2⟩
        | inr hGe =>
          have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          subst hEq; rw [hGni] at hGj; injection hGj with hEqN; rw [← hEqN]
          exact ⟨by rw [loadU64LEStoreU64LEDisjoint hS3 (Or.inr (Nat.add_le_add_left (natBleTrueIff 8 16 |>.mp rfl) _)),
                        loadU64LEStoreU64LEDisjoint hS2 (Or.inr (Nat.le_refl _)), loadU64LEStoreU64LESelf hS1, i64MaskId hTLt],
            by rw [loadU64LEStoreU64LEDisjoint hS3 (Or.inr (Nat.add_assoc _ 8 8 ▸ Nat.le_refl _)),
                   loadU64LEStoreU64LESelf hS2, i64MaskId hALt],
            by rw [loadU64LEStoreU64LESelf hS3, i64MaskId hBLt]⟩)
  obtain ⟨lsOut, memOut, hEx, hInvEnd⟩ := hLoop
  exact ⟨lsOut, memOut, hInvEnd.1, hInvEnd.2.1, fun j nj hGj => hInvEnd.2.2.1 j nj (listGetOptSomeLt _ j nj hGj) hGj,
    hInvEnd.2.2.2.1, hInvEnd.2.2.2.2.1, hInvEnd.2.2.2.2.2, hEx⟩

/-- Pure specification of `xing_check_prop_type`. -/
def xingCheckPropSpec (lvls : List LevelNode) (tms : List TmNode) (rootIdx : Nat) : Nat :=
  match sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none => 0
  | some (lvls', outLvl) => levelIsAlwaysZeroDagCore lvls' outLvl

/-- Pure specification of `xing_check_sort_eq`. -/
def xingCheckSortEqSpec (lvls : List LevelNode) (tms : List TmNode) (rootIdx expectedLvl : Nat) : Nat :=
  match sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none => 0
  | some (lvls', outLvl) =>
    match levelLeqDagCore lvls' outLvl expectedLvl with
    | 0 => 0
    | 1 => 1
    | _ => levelLeqDagCore lvls' expectedLvl outLvl

/-- End-to-end pure semantic soundness of `xingCheckPropSpec` into `DHasType ... (.sort .zero)`. -/
theorem xingCheckPropSpecSound (env : DescIndEnv) (sig : DSig) (w : WallMask)
    {lvls : List LevelNode} {tms : List TmNode} {rootIdx : Nat}
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length)
    (hOk : xingCheckPropSpec lvls tms rootIdx = 2) :
    DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero) := by
  unfold xingCheckPropSpec at hOk
  cases hS : sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none => rw [hS] at hOk; cases hOk
  | some p =>
    cases p with
    | mk lvls' outLvl =>
      rw [hS] at hOk; dsimp only at hOk
      have ⟨_, hWf', hOutLt, hTy⟩ :=
        sortOfDagSound env sig w lvls tms hLvlWf hTmWf maxCtxDepth lvls [] [] [] rootIdx lvls' outLvl
          (listAppendNil lvls).symm hLvlWf (ctxSortAlignNil lvls) hRoot hS
      have hZero : levelIsAlwaysZero (decodeLevel lvls' outLvl) :=
        levelIsAlwaysZeroDagCoreSound hWf' hOutLt hOk
      exact dHasTypeSortConv hTy (fun val => hZero val)

private theorem checkBranchesLeqAuxRange (nodes : List LevelNode) (sm : Nat) (sl : List Nat) (a b : Nat) :
    ∀ rem br, checkBranchesLeqAux nodes sm sl a b rem br ≤ 2
  | 0, _ => Nat.le_refl 2
  | rem + 1, br => by
    unfold checkBranchesLeqAux; dsimp only
    cases evalBranchDag sm (buildPosMask sl br) nodes with
    | none => exact Nat.zero_le 2
    | some ns =>
      dsimp only
      cases listGetOpt ns a with
      | none => exact natBleTrueIff 1 2 |>.mp rfl
      | some oa =>
        cases oa with
        | none => exact natBleTrueIff 1 2 |>.mp rfl
        | some na =>
          cases listGetOpt ns b with
          | none => exact natBleTrueIff 1 2 |>.mp rfl
          | some ob =>
            cases ob with
            | none => exact natBleTrueIff 1 2 |>.mp rfl
            | some nb =>
              dsimp only
              cases flatNormLeq na nb with
              | false => exact natBleTrueIff 1 2 |>.mp rfl
              | true => exact checkBranchesLeqAuxRange nodes sm sl a b rem (br + 1)

private theorem levelLeqDagCoreRange (nodes : List LevelNode) (a b : Nat) :
    levelLeqDagCore nodes a b ≤ 2 := by
  unfold levelLeqDagCore; dsimp only
  generalize (extractSplitList _).length.ble maxLevelSplitParams = c
  cases c with
  | true => exact checkBranchesLeqAuxRange nodes _ _ a b _ 0
  | false => exact Nat.zero_le 2

/-- End-to-end pure semantic soundness of `xingCheckSortEqSpec` into `DHasType ... (.sort (decodeLevel lvls expectedLvl))`. -/
theorem xingCheckSortEqSpecSound (env : DescIndEnv) (sig : DSig) (w : WallMask)
    {lvls : List LevelNode} {tms : List TmNode} {rootIdx expectedLvl : Nat}
    (hLvlWf : levelDagWf lvls = true) (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length) (hExp : expectedLvl < lvls.length)
    (hOk : xingCheckSortEqSpec lvls tms rootIdx expectedLvl = 2) :
    DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl)) := by
  unfold xingCheckSortEqSpec at hOk
  cases hS : sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none => rw [hS] at hOk; cases hOk
  | some p =>
    cases p with
    | mk lvls' outLvl =>
      rw [hS] at hOk; dsimp only at hOk
      have ⟨⟨extra, hExt⟩, hWf', hOutLt, hTy⟩ :=
        sortOfDagSound env sig w lvls tms hLvlWf hTmWf maxCtxDepth lvls [] [] [] rootIdx lvls' outLvl
          (listAppendNil lvls).symm hLvlWf (ctxSortAlignNil lvls) hRoot hS
      have hExpLt' : expectedLvl < lvls'.length := by
        rw [hExt, listLengthAppend]; exact Nat.lt_of_lt_of_le hExp (Nat.le_add_right _ _)
      cases hR1 : levelLeqDagCore lvls' outLvl expectedLvl with
      | zero => rw [hR1] at hOk; exact Nat.noConfusion hOk
      | succ r1' =>
        cases r1' with
        | zero => rw [hR1] at hOk; exact Nat.noConfusion (Nat.succ.inj hOk)
        | succ r1'' =>
          rw [hR1] at hOk
          have hR1Eq2 : levelLeqDagCore lvls' outLvl expectedLvl = 2 := by
            have hBnd := levelLeqDagCoreRange lvls' outLvl expectedLvl
            rw [hR1] at hBnd
            cases r1'' with
            | zero => exact hR1
            | succ k => exact absurd hBnd (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos k))))
          have hLe1 : levelLeq (decodeLevel lvls' outLvl) (decodeLevel lvls' expectedLvl) :=
            levelLeqDagCoreSound hWf' hOutLt hExpLt' hR1Eq2
          have hLe2 : levelLeq (decodeLevel lvls' expectedLvl) (decodeLevel lvls' outLvl) :=
            levelLeqDagCoreSound hWf' hExpLt' hOutLt hOk
          have hEq : LevelEq (decodeLevel lvls' outLvl) (decodeLevel lvls expectedLvl) := fun val => by
            rw [← decodeLevelAppendLeft hLvlWf hExp, ← hExt]
            exact Nat.le_antisymm (hLe1 val) (hLe2 val)
          exact dHasTypeSortConv hTy hEq

def xingTypeFuelBound : Nat := 4300

/-- Exact operational refinement of `fnXingCheckPropType` (`fnIdx 30`) to `xingCheckPropSpec`. -/
theorem execXingCheckPropTypeBody (mod : WModule) (fuel lvlPtr tmPtr rootIdx : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hReady : TypeCallsReady mod)
    (hLvlWf : levelDagWf lvls = true)
    (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages)
    (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls)
    (hTmDag : memHasTmDag mem tmPtr tms) :
    let res := xingCheckPropSpec lvls tms rootIdx
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] ++ fnXingCheckPropType.locals.map wValDefault, mem := mem }
          wasmXingCheckPropBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] ++ fnXingCheckPropType.locals.map wValDefault, mem := mem }
          wasmXingCheckPropBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4300 |>.mp rfl) hFuel)).symm⟩
  have hF1 : 4299 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  have hLvlLenLe : lvls.length ≤ maxLevelNodes := levelDagWfLen hLvlWf
  have ⟨hTmLenLe, _⟩ := tmDagWfLen hTmWf
  have hLvlLen32 : lvls.length < u32Mod := ltU32OfLePage (Nat.le_trans hLvlLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hTmLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hTmLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hRoot32 : rootIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hRoot hTmLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hLvlLen64 : lvls.length < u64Mod := ltU64 lvls.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hLvlLenLe (natBltTrueIff.mp rfl : 128 < 1024)))
  have hSL32 : scratchLevelTmp < u32Mod := ltU32OfLePage (natBleTrueIff 56704 65536 |>.mp rfl)
  have hSN32 : scratchNextLvl < u32Mod := ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl)
  have hSO32 : scratchSortOut < u32Mod := ltU32OfLePage (natBleTrueIff 59784 65536 |>.mp rfl)
  let ls0 : List WVal := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx] ++ fnXingCheckPropType.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBodyOk mod fuel1 lvlPtr lvls hLvlLenLe hLvlEnd
    (Nat.le_trans (Nat.add_le_add_right hLvlLenLe 1) (Nat.le_trans (natBleTrueIff 129 4299 |>.mp rfl) hF1)) mem hLvlDag
  obtain ⟨lsVT, hVT⟩ := execValidateTmDagBodyOk mod fuel1 tmPtr lvls.length tms hTmLenLe hLvlLenLe hTmEnd
    (Nat.le_trans (Nat.add_le_add_right hTmLenLe 1) (Nat.le_trans (natBleTrueIff 129 4299 |>.mp rfl) hF1)) mem hTmDag
  obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls0 8 (.i64 0) (natBltTrueIff.mp rfl : 8 < 11)
  have hL8 : ls8.length = 11 := (listSetLength _ _ _ _ hSet8).trans rfl
  have hPreCopy : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 4, .localGet 3, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
        .i64Const 0, .localSet 8 ] = .normal { stack := [], locals := ls8, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 1 ⟨lsVL, Or.inl (hVL.1 hLvlWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
      (modOkCallI64_3i32 hReady.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 1 ⟨lsVT, Or.inl (hVT.1 hTmWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hTmLen32)) ?_; dsimp only
    rw [natBleFalseOfGt hRoot]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod (fuel1 + 1) 8 _ [] ls0 ls8 mem hSet8
  obtain ⟨lsC, memC, hPgC, hPCLo, hLvlDagC, hLC, hPreC, hG8C, hCopyEx⟩ :=
    execCopyLvlsLoop mod (fuel1 + 1) 5 6 7 8 lvlPtr lvls ls8 mem (natBleTrueIff 2 5 |>.mp rfl) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
      (hL8 ▸ (natBltTrueIff.mp rfl : 8 < 11))
      ((listGetOptSetNe _ _ 8 0 _ hSet8 (by decide)).trans rfl) ((listGetOptSetNe _ _ 8 1 _ hSet8 (by decide)).trans rfl) (listGetOptSetSelf _ _ _ _ hSet8)
      hLvlLenLe hLvlEnd hPages (Nat.le_trans (Nat.add_le_add_right hLvlLenLe 1) (Nat.le_trans (natBleTrueIff 129 4300 |>.mp rfl) hFuel)) hLvlDag
  obtain ⟨memN, hSN, hPgN⟩ := storeU64LEPageOk (hPgC.symm ▸ hPages) (natBleTrueIff 59784 65536 |>.mp rfl)
  have hLvlDagN : memHasLevelDag memN scratchLevelTmp lvls :=
    memHasLevelDagPreserved (memPreservesRangeStoreDisj hSN (Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLvlLenLe) scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)))) (Nat.le_refl _) (Nat.le_refl _) hLvlDagC
  have hTmDagN : memHasTmDag memN tmPtr tms :=
    memHasTmDagPreserved (memPreservesRangeTrans (memPreservesRangeSub hPCLo (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 56704 |>.mp rfl)))
      (memPreservesRangeStoreDisj hSN (Or.inr (Nat.le_trans hTmEnd (natBleTrueIff 32768 59776 |>.mp rfl))))) (Nat.le_refl _) (Nat.le_refl _) hTmDag
  have hNextN : loadU64LE memN scratchNextLvl = some lvls.length := (loadU64LEStoreU64LESelf hSN).trans (congrArg some (i64MaskId hLvlLen64))
  have hPreSort : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 4, .localGet 3, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
          .i64Const 0, .localSet 8 ] ++
        wasmForLoop 5 1 (wasmCopyLvlsStep 5 6 7 8)) ++
       [ .i32Const scratchNextLvl, .localGet 8, .i64Store 0,
         .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) =
      .normal { stack := [.i32 scratchSortOut, .i32 maxCtxDepth, .i32 0, .i32 rootIdx, .i32 tmPtr], locals := lsC, mem := memN } := by
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreCopy) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 5 1 _) _ _ hCopyEx) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 8] _ _ (execLocalGet mod (fuel1 + 1) 8 _ hG8C)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 scratchNextLvl lvls.length [] lsC memC memN hSN32 hLvlLen64 (by rw [Nat.add_zero]; exact hSN))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ ((hPreC 2 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 8 2 _ hSet8 (by decide)).trans rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ ((hPreC 4 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 8 4 _ hSet8 (by decide)).trans rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 0] _ _ (execI32Const mod (fuel1 + 1) 0 _ u32ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxCtxDepth] _ _ (execI32Const mod (fuel1 + 1) maxCtxDepth _ (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
    exact execI32Const mod (fuel1 + 1) scratchSortOut _ hSO32
  have hSort := execSortOfCoreBody mod tmPtr tms lvls.length hReady hTmWf hLvlLenLe hTmEnd maxCtxDepth fuel1 rootIdx scratchSortOut lvls [] memN
    (Nat.le_refl _) (Nat.le_trans (natBleTrueIff 33 4299 |>.mp rfl) hF1) hRoot (Nat.le_refl _) hLvlWf (Nat.zero_le _)
    (fun _ _ h => by cases h) (Nat.le_refl _) (natBleTrueIff 59792 65536 |>.mp rfl) ((hPgN.trans hPgC).symm ▸ hPages) hTmDagN hLvlDagN hNextN (fun _ _ h => by cases h)
  obtain ⟨lsS, memS, hPgS, _, _, hResS⟩ := hSort
  cases hSO : sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none =>
    rw [hSO] at hResS
    refine ⟨lsC, memS, hPgS.trans (hPgN.trans hPgC), Or.inr ?_⟩
    dsimp only; unfold xingCheckPropSpec; rw [hSO]
    unfold wasmXingCheckPropBody
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 4, .localGet 3, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
            .i64Const 0, .localSet 8 ] ++
          wasmForLoop 5 1 (wasmCopyLvlsStep 5 6 7 8)) ++
         [ .i32Const scratchNextLvl, .localGet 8, .i64Store 0,
           .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
        [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreSort) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
      (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr rootIdx 0 maxCtxDepth scratchSortOut [] lsC memN memS 0 ⟨lsS, hResS⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] lsC memS u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] lsC memS
  | some p =>
    cases p with
    | mk lvls' outLvl =>
      rw [hSO] at hResS
      obtain ⟨hExS, hLvlDagS, hNextS, hLdOut⟩ := hResS
      have ⟨_, hWf', hOutLt⟩ := sortOfDagWfMono lvls.length tms hTmWf maxCtxDepth lvls [] rootIdx lvls' outLvl (Nat.le_refl _) hLvlWf (fun _ _ h => by cases h) hRoot hSO
      have hLen'Le : lvls'.length ≤ maxLevelNodes := levelDagWfLen hWf'
      have hLen'32 : lvls'.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen'Le (natBleTrueIff 128 65536 |>.mp rfl))
      have hOut32 : outLvl < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hOutLt hLen'Le)) (natBleTrueIff 128 65536 |>.mp rfl))
      have hPtrBnd' : scratchLevelTmp + lvls'.length * levelNodeSize ≤ xingPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLen'Le) scratchLevelTmp) (natBleTrueIff 59776 65536 |>.mp rfl)
      have hAZ := execLevelIsAlwaysZeroCoreBody mod fuel1 scratchLevelTmp outLvl lvls' memS
        hReady.1 hWf' hOutLt hPtrBnd' (Or.inr (natBleTrueIff 54400 56704 |>.mp rfl)) ((hPgS.trans (hPgN.trans hPgC)).symm ▸ hPages)
        (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hLen'Le 21) (4096 + 1)) (Nat.le_trans (natBleTrueIff 4246 4299 |>.mp rfl) hF1)) hLvlDagS
      obtain ⟨lsAZ, memOut, hPgOut, _, _, hResAZ⟩ := hAZ
      obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt lsC 9 (.i32 lvls'.length) (hLC ▸ hL8 ▸ (natBltTrueIff.mp rfl : 9 < 11))
      have hL9 := (listSetLength _ _ _ _ hSet9).trans (hLC.trans hL8)
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt ls9 10 (.i32 outLvl) (hL9 ▸ (natBltTrueIff.mp rfl : 10 < 11))
      refine ⟨ls10, memOut, hPgOut.trans (hPgS.trans (hPgN.trans hPgC)), Or.inl ?_⟩
      dsimp only; unfold xingCheckPropSpec; rw [hSO]
      unfold wasmXingCheckPropBody
      change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
        ((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
             .localGet 4, .localGet 3, .i32GeU, .ifElse .empty [ .i64Const 0, .ret ] [],
             .i64Const 0, .localSet 8 ] ++
           wasmForLoop 5 1 (wasmCopyLvlsStep 5 6 7 8)) ++
          [ .i32Const scratchNextLvl, .localGet 8, .i64Store 0,
            .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
         [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
           .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 9,
           .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 10,
           .i32Const scratchLevelTmp, .localGet 9, .localGet 10, .call fnIdxLevelIsAlwaysZeroCore ]) = _
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreSort) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
        (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr rootIdx 0 maxCtxDepth scratchSortOut [] lsC memN memS 1 ⟨lsS, Or.inr hExS⟩)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] lsC memS (ltU64 1 rfl))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] lsC memS)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchNextLvl lvls'.length [] lsC memS hSN32 (by rw [Nat.add_zero]; exact hNextS))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) lvls'.length [] lsC memS; rw [natModEqOfLt hLen'32] at h; exact h)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 9] _ _ (execLocalSet mod (fuel1 + 1) 9 _ [] lsC ls9 memS hSet9)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchSortOut] _ _ (execI32Const mod (fuel1 + 1) scratchSortOut _ hSO32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchSortOut outLvl [] ls9 memS hSO32 (by rw [Nat.add_zero]; exact hLdOut))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) outLvl [] ls9 memS; rw [natModEqOfLt hOut32] at h; exact h)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 10] _ _ (execLocalSet mod (fuel1 + 1) 10 _ [] ls9 ls10 memS hSet10)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchLevelTmp] _ _ (execI32Const mod (fuel1 + 1) scratchLevelTmp _ hSL32)) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 9] _ _ (execLocalGet mod (fuel1 + 1) 9 _ ((listGetOptSetNe _ _ 10 9 _ hSet10 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9)))) ?_; dsimp only
      refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ (listGetOptSetSelf _ _ _ _ hSet10))) ?_; dsimp only
      exact modOkCallI64_3i32 hReady.2.2.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 scratchLevelTmp lvls'.length outLvl [] ls10 memS memOut _ ⟨lsAZ, hResAZ⟩

/-- Exact operational refinement of `fnXingCheckSortEq` (`fnIdx 31`) to `xingCheckSortEqSpec`. -/
theorem execXingCheckSortEqBody (mod : WModule) (fuel lvlPtr tmPtr rootIdx expectedLvl : Nat)
    (lvls : List LevelNode) (tms : List TmNode) (mem : WMem)
    (hReady : TypeCallsReady mod)
    (hLvlWf : levelDagWf lvls = true)
    (hTmWf : tmDagWf lvls.length tms = true)
    (hRoot : rootIdx < tms.length)
    (hExp : expectedLvl < lvls.length)
    (hLvlEnd : lvlPtr + lvls.length * levelNodeSize ≤ xingCallerEnd)
    (hTmEnd : tmPtr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hPages : 1 ≤ mem.pages)
    (hFuel : xingTypeFuelBound ≤ fuel)
    (hLvlDag : memHasLevelDag mem lvlPtr lvls)
    (hTmDag : memHasTmDag mem tmPtr tms) :
    let res := xingCheckSortEqSpec lvls tms rootIdx expectedLvl
    ∃ lsOut memOut,
      memOut.pages = mem.pages ∧
      (execInstrs mod fuel
          { stack := [], locals := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] ++ fnXingCheckSortEq.locals.map wValDefault, mem := mem }
          wasmXingCheckSortEqBody =
        .normal { stack := [.i64 res], locals := lsOut, mem := memOut } ∨
       execInstrs mod fuel
          { stack := [], locals := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] ++ fnXingCheckSortEq.locals.map wValDefault, mem := mem }
          wasmXingCheckSortEqBody =
        .ret { stack := [.i64 res], locals := lsOut, mem := memOut }) := by
  obtain ⟨fuel1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, (natSubAddCancel (Nat.le_trans (natBleTrueIff 1 4300 |>.mp rfl) hFuel)).symm⟩
  have hF1 : 4299 ≤ fuel1 := Nat.le_of_succ_le_succ hFuel
  have hLvlLenLe : lvls.length ≤ maxLevelNodes := levelDagWfLen hLvlWf
  have ⟨hTmLenLe, _⟩ := tmDagWfLen hTmWf
  have hLvlLen32 : lvls.length < u32Mod := ltU32OfLePage (Nat.le_trans hLvlLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hTmLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hTmLenLe (natBleTrueIff 128 65536 |>.mp rfl))
  have hRoot32 : rootIdx < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hRoot hTmLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hExp32 : expectedLvl < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hExp hLvlLenLe)) (natBleTrueIff 128 65536 |>.mp rfl))
  have hLvlLen64 : lvls.length < u64Mod := ltU64 lvls.length (natBltTrueOfLt (Nat.lt_of_le_of_lt hLvlLenLe (natBltTrueIff.mp rfl : 128 < 1024)))
  have hSL32 : scratchLevelTmp < u32Mod := ltU32OfLePage (natBleTrueIff 56704 65536 |>.mp rfl)
  have hSN32 : scratchNextLvl < u32Mod := ltU32OfLePage (natBleTrueIff 59776 65536 |>.mp rfl)
  have hSO32 : scratchSortOut < u32Mod := ltU32OfLePage (natBleTrueIff 59784 65536 |>.mp rfl)
  let ls0 : List WVal := [.i32 lvlPtr, .i32 lvls.length, .i32 tmPtr, .i32 tms.length, .i32 rootIdx, .i32 expectedLvl] ++ fnXingCheckSortEq.locals.map wValDefault
  obtain ⟨lsVL, hVL⟩ := execValidateLevelDagBodyOk mod fuel1 lvlPtr lvls hLvlLenLe hLvlEnd
    (Nat.le_trans (Nat.add_le_add_right hLvlLenLe 1) (Nat.le_trans (natBleTrueIff 129 4299 |>.mp rfl) hF1)) mem hLvlDag
  obtain ⟨lsVT, hVT⟩ := execValidateTmDagBodyOk mod fuel1 tmPtr lvls.length tms hTmLenLe hLvlLenLe hTmEnd
    (Nat.le_trans (Nat.add_le_add_right hTmLenLe 1) (Nat.le_trans (natBleTrueIff 129 4299 |>.mp rfl) hF1)) mem hTmDag
  obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls0 9 (.i64 0) (natBltTrueIff.mp rfl : 9 < 13)
  have hL9 : ls9.length = 13 := (listSetLength _ _ _ _ hSet9).trans rfl
  have hPreCopy : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      [ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .i64Const 0, .localSet 9 ] = .normal { stack := [], locals := ls9, mem := mem } := by
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 0] _ _ (execLocalGet mod (fuel1 + 1) 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateLevelDag] _ _
      (modOkCallI64_2i32 hReady.2.2.2.2.2.1 hReady.2.1 rfl rfl fuel1 lvlPtr lvls.length [] ls0 mem mem 1 ⟨lsVL, Or.inl (hVL.1 hLvlWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxValidateTmDag] _ _
      (modOkCallI64_3i32 hReady.2.2.2.2.2.2.1 hReady.2.2.2.1 rfl rfl fuel1 tmPtr tms.length lvls.length [] ls0 mem mem 1 ⟨lsVT, Or.inl (hVT.1 hTmWf)⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] ls0 mem (ltU64 1 rfl))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 3] _ _ (execLocalGet mod (fuel1 + 1) 3 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) rootIdx tms.length [] ls0 mem hRoot32 hTmLen32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 1] _ _ (execLocalGet mod (fuel1 + 1) 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32GeU] _ _ (execI32GeU mod (fuel1 + 1) expectedLvl lvls.length _ ls0 mem hExp32 hLvlLen32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Or] _ _ (execI32OrBool mod (fuel1 + 1) (Nat.ble tms.length rootIdx) (Nat.ble lvls.length expectedLvl) [] ls0 mem)) ?_; dsimp only
    rw [natBleFalseOfGt hRoot, natBleFalseOfGt hExp, Bool.false_or]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 0] _ _ (execI64Const mod (fuel1 + 1) 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod (fuel1 + 1) 9 _ [] ls0 ls9 mem hSet9
  obtain ⟨lsC, memC, hPgC, hPCLo, hLvlDagC, hLC, hPreC, hG9C, hCopyEx⟩ :=
    execCopyLvlsLoop mod (fuel1 + 1) 6 7 8 9 lvlPtr lvls ls9 mem (natBleTrueIff 2 6 |>.mp rfl) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl) (natBltTrueIff.mp rfl)
      (hL9 ▸ (natBltTrueIff.mp rfl : 9 < 13))
      ((listGetOptSetNe _ _ 9 0 _ hSet9 (by decide)).trans rfl) ((listGetOptSetNe _ _ 9 1 _ hSet9 (by decide)).trans rfl) (listGetOptSetSelf _ _ _ _ hSet9)
      hLvlLenLe hLvlEnd hPages (Nat.le_trans (Nat.add_le_add_right hLvlLenLe 1) (Nat.le_trans (natBleTrueIff 129 4300 |>.mp rfl) hFuel)) hLvlDag
  obtain ⟨memN, hSN, hPgN⟩ := storeU64LEPageOk (hPgC.symm ▸ hPages) (natBleTrueIff 59784 65536 |>.mp rfl)
  have hLvlDagN : memHasLevelDag memN scratchLevelTmp lvls :=
    memHasLevelDagPreserved (memPreservesRangeStoreDisj hSN (Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLvlLenLe) scratchLevelTmp) (natBleTrueIff 59776 59776 |>.mp rfl)))) (Nat.le_refl _) (Nat.le_refl _) hLvlDagC
  have hTmDagN : memHasTmDag memN tmPtr tms :=
    memHasTmDagPreserved (memPreservesRangeTrans (memPreservesRangeSub hPCLo (Nat.zero_le _) (Nat.le_trans hTmEnd (natBleTrueIff 32768 56704 |>.mp rfl)))
      (memPreservesRangeStoreDisj hSN (Or.inr (Nat.le_trans hTmEnd (natBleTrueIff 32768 59776 |>.mp rfl))))) (Nat.le_refl _) (Nat.le_refl _) hTmDag
  have hNextN : loadU64LE memN scratchNextLvl = some lvls.length := (loadU64LEStoreU64LESelf hSN).trans (congrArg some (i64MaskId hLvlLen64))
  have hPreSort : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
          .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
          .ifElse .empty [ .i64Const 0, .ret ] [],
          .i64Const 0, .localSet 9 ] ++
        wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
       [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
         .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) =
      .normal { stack := [.i32 scratchSortOut, .i32 maxCtxDepth, .i32 0, .i32 rootIdx, .i32 tmPtr], locals := lsC, mem := memN } := by
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreCopy) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ (wasmForLoop 6 1 _) _ _ hCopyEx) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 9] _ _ (execLocalGet mod (fuel1 + 1) 9 _ hG9C)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Store 0] _ _ (execI64Store mod (fuel1 + 1) 0 scratchNextLvl lvls.length [] lsC memC memN hSN32 hLvlLen64 (by rw [Nat.add_zero]; exact hSN))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 2] _ _ (execLocalGet mod (fuel1 + 1) 2 _ ((hPreC 2 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9 (by decide)).trans rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 4] _ _ (execLocalGet mod (fuel1 + 1) 4 _ ((hPreC 4 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 9 4 _ hSet9 (by decide)).trans rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const 0] _ _ (execI32Const mod (fuel1 + 1) 0 _ u32ModPos)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const maxCtxDepth] _ _ (execI32Const mod (fuel1 + 1) maxCtxDepth _ (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
    exact execI32Const mod (fuel1 + 1) scratchSortOut _ hSO32
  have hSort := execSortOfCoreBody mod tmPtr tms lvls.length hReady hTmWf hLvlLenLe hTmEnd maxCtxDepth fuel1 rootIdx scratchSortOut lvls [] memN
    (Nat.le_refl _) (Nat.le_trans (natBleTrueIff 33 4299 |>.mp rfl) hF1) hRoot (Nat.le_refl _) hLvlWf (Nat.zero_le _)
    (fun _ _ h => by cases h) (Nat.le_refl _) (natBleTrueIff 59792 65536 |>.mp rfl) ((hPgN.trans hPgC).symm ▸ hPages) hTmDagN hLvlDagN hNextN (fun _ _ h => by cases h)
  obtain ⟨lsS, memS, hPgS, _, _, hResS⟩ := hSort
  cases hSO : sortOfDag tms maxCtxDepth lvls [] rootIdx with
  | none =>
    rw [hSO] at hResS
    refine ⟨lsC, memS, hPgS.trans (hPgN.trans hPgC), Or.inr ?_⟩
    dsimp only; unfold xingCheckSortEqSpec; rw [hSO]
    unfold wasmXingCheckSortEqBody
    change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
      (((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
            .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [ .i64Const 0, .ret ] [],
            .i64Const 0, .localSet 9 ] ++
          wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
         [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
           .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
        [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [] ]) ++ _) = _
    apply execInstrsAppendRet
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreSort) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
      (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr rootIdx 0 maxCtxDepth scratchSortOut [] lsC memN memS 0 ⟨lsS, hResS⟩)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 0 [] lsC memS u64ModPos)) ?_; dsimp only
    exact execGuardRetZero mod (fuel1 + 1) true [] lsC memS
  | some p =>
    cases p with
    | mk lvls' outLvl =>
      rw [hSO] at hResS
      obtain ⟨hExS, hLvlDagS, hNextS, hLdOut⟩ := hResS
      have ⟨hLenMono, hWf', hOutLt⟩ := sortOfDagWfMono lvls.length tms hTmWf maxCtxDepth lvls [] rootIdx lvls' outLvl (Nat.le_refl _) hLvlWf (fun _ _ h => by cases h) hRoot hSO
      have hExpLt' : expectedLvl < lvls'.length := Nat.lt_of_lt_of_le hExp hLenMono
      have hLen'Le : lvls'.length ≤ maxLevelNodes := levelDagWfLen hWf'
      have hLen'32 : lvls'.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen'Le (natBleTrueIff 128 65536 |>.mp rfl))
      have hOut32 : outLvl < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hOutLt hLen'Le)) (natBleTrueIff 128 65536 |>.mp rfl))
      have hPtrBnd' : scratchLevelTmp + lvls'.length * levelNodeSize ≤ xingPageBytes :=
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hLen'Le) scratchLevelTmp) (natBleTrueIff 59776 65536 |>.mp rfl)
      have hFLeq : 4096 + 1 + (lvls'.length + 21) ≤ fuel1 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hLen'Le 21) (4096 + 1)) (Nat.le_trans (natBleTrueIff 4246 4299 |>.mp rfl) hF1)
      let r1 := levelLeqDagCore lvls' outLvl expectedLvl
      have hR1Le2 : r1 ≤ 2 := levelLeqDagCoreRange lvls' outLvl expectedLvl
      have hR1_64 : r1 < u64Mod := ltU64 r1 (natBltTrueOfLt (Nat.lt_of_le_of_lt hR1Le2 (natBltTrueIff.mp rfl : 2 < 1024)))
      have hLeq1 := execLevelLeqCoreBody mod fuel1 scratchLevelTmp outLvl expectedLvl lvls' memS
        hReady.1 hWf' hOutLt hExpLt' hPtrBnd' (Or.inr (natBleTrueIff 54400 56704 |>.mp rfl))
        ((hPgS.trans (hPgN.trans hPgC)).symm ▸ hPages) hFLeq hLvlDagS
      obtain ⟨lsL1, mem1, hPg1, _, hPHi1, hResL1⟩ := hLeq1
      obtain ⟨ls10, hSet10, _⟩ := listSetSomeOfLt lsC 10 (.i32 lvls'.length) (hLC ▸ hL9 ▸ (natBltTrueIff.mp rfl : 10 < 13))
      have hL10 := (listSetLength _ _ _ _ hSet10).trans (hLC.trans hL9)
      obtain ⟨ls11, hSet11, _⟩ := listSetSomeOfLt ls10 11 (.i32 outLvl) (hL10 ▸ (natBltTrueIff.mp rfl : 11 < 13))
      have hL11 := (listSetLength _ _ _ _ hSet11).trans hL10
      obtain ⟨ls12, hSet12, _⟩ := listSetSomeOfLt ls11 12 (.i64 r1) (hL11 ▸ (natBltTrueIff.mp rfl : 12 < 13))
      have hG5_12 : listGetOpt ls12 5 = some (.i32 expectedLvl) :=
        (listGetOptSetNe _ _ 12 5 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 5 _ hSet11 (by decide)).trans
        ((listGetOptSetNe _ _ 10 5 _ hSet10 (by decide)).trans ((hPreC 5 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9 (by decide)).trans rfl))))
      have hToR1 : execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
               .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
               .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
               .ifElse .empty [ .i64Const 0, .ret ] [],
               .i64Const 0, .localSet 9 ] ++
             wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
            [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
              .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
           [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
             .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 10,
             .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 11,
             .i32Const scratchLevelTmp, .localGet 10, .localGet 11, .localGet 5,
             .call fnIdxLevelLeqCore, .localTee 12, .i64Eqz ]) =
          .normal { stack := [.i32 (cond (natEq r1 0) 1 0)], locals := ls12, mem := mem1 } := by
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hPreSort) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxSortOfCore] _ _
          (execCallI64_5i32 hReady.2.2.2.2.2.2.2.2.2 hReady.2.2.1 fuel1 tmPtr rootIdx 0 maxCtxDepth scratchSortOut [] lsC memN memS 1 ⟨lsS, Or.inr hExS⟩)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eqz] _ _ (execI64Eqz mod (fuel1 + 1) 1 [] lsC memS (ltU64 1 rfl))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] lsC memS)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchNextLvl] _ _ (execI32Const mod (fuel1 + 1) scratchNextLvl _ hSN32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchNextLvl lvls'.length [] lsC memS hSN32 (by rw [Nat.add_zero]; exact hNextS))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) lvls'.length [] lsC memS; rw [natModEqOfLt hLen'32] at h; exact h)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 10] _ _ (execLocalSet mod (fuel1 + 1) 10 _ [] lsC ls10 memS hSet10)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchSortOut] _ _ (execI32Const mod (fuel1 + 1) scratchSortOut _ hSO32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Load 0] _ _ (execI64Load mod (fuel1 + 1) 0 scratchSortOut outLvl [] ls10 memS hSO32 (by rw [Nat.add_zero]; exact hLdOut))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32WrapI64] _ _ (by have h := execI32WrapI64Any mod (fuel1 + 1) outLvl [] ls10 memS; rw [natModEqOfLt hOut32] at h; exact h)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localSet 11] _ _ (execLocalSet mod (fuel1 + 1) 11 _ [] ls10 ls11 memS hSet11)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchLevelTmp] _ _ (execI32Const mod (fuel1 + 1) scratchLevelTmp _ hSL32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10)))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 11] _ _ (execLocalGet mod (fuel1 + 1) 11 _ (listGetOptSetSelf _ _ _ _ hSet11))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ ((listGetOptSetNe _ _ 11 5 _ hSet11 (by decide)).trans ((listGetOptSetNe _ _ 10 5 _ hSet10 (by decide)).trans ((hPreC 5 (natBltTrueIff.mp rfl)).trans ((listGetOptSetNe _ _ 9 5 _ hSet9 (by decide)).trans rfl)))))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.call fnIdxLevelLeqCore] _ _
          (modOkCallI64_4i32 hReady.2.2.2.2.2.2.2.1 hReady.2.2.2.2.1 rfl rfl fuel1 scratchLevelTmp lvls'.length outLvl expectedLvl [] ls11 memS mem1 r1 ⟨lsL1, hResL1⟩)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localTee 12] _ _ (execLocalTee mod (fuel1 + 1) 12 _ [] ls11 ls12 mem1 hSet12)) ?_; dsimp only
        exact execI64Eqz mod (fuel1 + 1) r1 [] ls12 mem1 hR1_64
      cases hR1Eq : r1 with
      | zero =>
        refine ⟨ls12, mem1, hPg1.trans (hPgS.trans (hPgN.trans hPgC)), Or.inr ?_⟩
        dsimp only; unfold xingCheckSortEqSpec; rw [hSO]; dsimp only
        have hR1Val : levelLeqDagCore lvls' outLvl expectedLvl = 0 := hR1Eq
        rw [hR1Val]
        unfold wasmXingCheckSortEqBody
        change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
          ((((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                 .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                 .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
                 .ifElse .empty [ .i64Const 0, .ret ] [],
                 .i64Const 0, .localSet 9 ] ++
               wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
              [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
                .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
             [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
               .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 10,
               .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 11,
               .i32Const scratchLevelTmp, .localGet 10, .localGet 11, .localGet 5,
               .call fnIdxLevelLeqCore, .localTee 12, .i64Eqz ]) ++
            [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToR1) ?_; dsimp only
        rw [hR1Eq]; exact execGuardRetZero mod (fuel1 + 1) true [] ls12 mem1
      | succ r1' =>
        cases r1' with
        | zero =>
          refine ⟨ls12, mem1, hPg1.trans (hPgS.trans (hPgN.trans hPgC)), Or.inr ?_⟩
          dsimp only; unfold xingCheckSortEqSpec; rw [hSO]; dsimp only
          have hR1Val : levelLeqDagCore lvls' outLvl expectedLvl = 1 := hR1Eq
          rw [hR1Val]
          unfold wasmXingCheckSortEqBody
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
            ((((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                   .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                   .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
                   .ifElse .empty [ .i64Const 0, .ret ] [],
                   .i64Const 0, .localSet 9 ] ++
                 wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
                [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
                  .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
               [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                 .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 10,
                 .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 11,
                 .i32Const scratchLevelTmp, .localGet 10, .localGet 11, .localGet 5,
                 .call fnIdxLevelLeqCore, .localTee 12, .i64Eqz ]) ++
              [.ifElse .empty [.i64Const 0, .ret] [], .localGet 12, .i64Const 1, .i64Eq, .ifElse .empty [.i64Const 1, .ret] []]) ++ _) = _
          apply execInstrsAppendRet
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToR1) ?_; dsimp only
          rw [hR1Eq]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls12 mem1)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (hR1Eq ▸ listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) 1 1 [] ls12 mem1 (ltU64 1 rfl) (ltU64 1 rfl))) ?_; dsimp only
          exact execGuardRetConst mod (fuel1 + 1) true 1 (ltU64 1 rfl) [] ls12 mem1
        | succ r1'' =>
          have hLvlDag1 : memHasLevelDag mem1 scratchLevelTmp lvls' :=
            memHasLevelDagPreserved hPHi1 (natBleTrueIff 54400 56704 |>.mp rfl) hPtrBnd' hLvlDagS
          have hLeq2 := execLevelLeqCoreBody mod fuel1 scratchLevelTmp expectedLvl outLvl lvls' mem1
            hReady.1 hWf' hExpLt' hOutLt hPtrBnd' (Or.inr (natBleTrueIff 54400 56704 |>.mp rfl))
            ((hPg1.trans (hPgS.trans (hPgN.trans hPgC))).symm ▸ hPages) hFLeq hLvlDag1
          obtain ⟨lsL2, memOut, hPgOut, _, _, hResL2⟩ := hLeq2
          refine ⟨ls12, memOut, hPgOut.trans (hPg1.trans (hPgS.trans (hPgN.trans hPgC))), Or.inl ?_⟩
          dsimp only; unfold xingCheckSortEqSpec; rw [hSO]; dsimp only
          have hR1Val : levelLeqDagCore lvls' outLvl expectedLvl = r1'' + 2 := hR1Eq
          rw [hR1Val]
          unfold wasmXingCheckSortEqBody
          change execInstrs mod (fuel1 + 1) { stack := [], locals := ls0, mem := mem }
            (((([ .localGet 0, .localGet 1, .call fnIdxValidateLevelDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                  .localGet 2, .localGet 3, .localGet 1, .call fnIdxValidateTmDag, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                  .localGet 4, .localGet 3, .i32GeU, .localGet 5, .localGet 1, .i32GeU, .i32Or,
                  .ifElse .empty [ .i64Const 0, .ret ] [],
                  .i64Const 0, .localSet 9 ] ++
                wasmForLoop 6 1 (wasmCopyLvlsStep 6 7 8 9)) ++
               [ .i32Const scratchNextLvl, .localGet 9, .i64Store 0,
                 .localGet 2, .localGet 4, .i32Const 0, .i32Const maxCtxDepth, .i32Const scratchSortOut ]) ++
              [ .call fnIdxSortOfCore, .i64Eqz, .ifElse .empty [ .i64Const 0, .ret ] [],
                .i32Const scratchNextLvl, .i64Load 0, .i32WrapI64, .localSet 10,
                .i32Const scratchSortOut, .i64Load 0, .i32WrapI64, .localSet 11,
                .i32Const scratchLevelTmp, .localGet 10, .localGet 11, .localGet 5,
                .call fnIdxLevelLeqCore, .localTee 12, .i64Eqz ]) ++
             [ .ifElse .empty [ .i64Const 0, .ret ] [],
               .localGet 12, .i64Const 1, .i64Eq, .ifElse .empty [ .i64Const 1, .ret ] [],
               .i32Const scratchLevelTmp, .localGet 10, .localGet 5, .localGet 11,
               .call fnIdxLevelLeqCore ]) = _
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ _ _ _ hToR1) ?_; dsimp only
          rw [hR1Eq]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod (fuel1 + 1) false [] ls12 mem1)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 12] _ _ (execLocalGet mod (fuel1 + 1) 12 _ (hR1Eq ▸ listGetOptSetSelf _ _ _ _ hSet12))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Const 1] _ _ (execI64Const mod (fuel1 + 1) 1 _ (ltU64 1 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i64Eq] _ _ (execI64Eq mod (fuel1 + 1) (r1'' + 2) 1 [] ls12 mem1 (hR1Eq ▸ hR1_64) (ltU64 1 rfl))) ?_; dsimp only
          have hNe1 : natEq (r1'' + 2) 1 = false := natEqFalseIff.mpr (fun h => Nat.noConfusion (Nat.succ.inj h))
          rw [hNe1]
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.ifElse .empty [.i64Const 1, .ret] []] _ _ (execGuardRetConst mod (fuel1 + 1) false 1 (ltU64 1 rfl) [] ls12 mem1)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.i32Const scratchLevelTmp] _ _ (execI32Const mod (fuel1 + 1) scratchLevelTmp _ hSL32)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 10] _ _ (execLocalGet mod (fuel1 + 1) 10 _ ((listGetOptSetNe _ _ 12 10 _ hSet12 (by decide)).trans ((listGetOptSetNe _ _ 11 10 _ hSet11 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet10))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 5] _ _ (execLocalGet mod (fuel1 + 1) 5 _ hG5_12)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod (fuel1 + 1) _ [.localGet 11] _ _ (execLocalGet mod (fuel1 + 1) 11 _ ((listGetOptSetNe _ _ 12 11 _ hSet12 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet11)))) ?_; dsimp only
          exact modOkCallI64_4i32 hReady.2.2.2.2.2.2.2.1 hReady.2.2.2.2.1 rfl rfl fuel1 scratchLevelTmp lvls'.length expectedLvl outLvl [] ls12 mem1 memOut _ ⟨lsL2, hResL2⟩

end Dao.Alignment.Runtime.XingTypeWasm
