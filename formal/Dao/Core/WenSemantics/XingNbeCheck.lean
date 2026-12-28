import Dao.Core.WenSemantics.XingDescCheck

/-!
# De Bruijn Level NbE Evaluator, Readback, and Bidirectional Type Checker

Executable fuel-bounded normalization-by-evaluation (NbE) in de Bruijn level form mirroring
`daoli-wen-li/src/nbe.rs` and `daoli-wen-li/src/check.rs`, together with syntactic denotation
(`denoteVal`), level-to-index readback (`quoteValFuel`), weak-head reduction (`nbeWhnfDeltaFuel`
and `nbeWhnfFuel`), conversion checking with semantic universe equality and function η
(`nbeConvFuel`), bidirectional type checking over value contexts (`nbeInferFuel` and
`nbeCheckFuel`), and soundness proofs targeting `ErConv`, `DEqTm`, and `DHasType`.

**Main theorems.** `denoteValShift`, `nbeEvalFuelSoundErased`, `nbeApplyFuelSoundErased`,
`quoteValFuelSoundErased`, `nbeEvalQuoteSoundErased`, `nbeWhnfFuelSoundErased`,
`nbeConvFuelSoundErased`, `nbeWhnfDeltaFuelSound`, `nbeEvalFuelSound`, `nbeApplyFuelSound`,
`nbeEvalQuoteSound`, `nbeWhnfFuelSound`, `nbeConvFuelSound`, `nbeInferFuelSound`,
`nbeCheckFuelSound`: pure de Bruijn level evaluation pushes onto environments without syntactic
shifting, readback converts de Bruijn level `lvl` at depth `d` to de Bruijn index `d - 1 - lvl`,
and `nbeWhnfFuel` unfolds `Shown` constants while keeping `Hidden`/`Posited` constants and `fix`
opaque and firing ι on `recTm` applied to `ctor`.

## Exact Scope and Soundness Hypotheses

- **Value representation:** `NHead` includes `recTm` alongside `var`, `const`, `ind`, `ctor`,
  and `fix` (matching `daoli-wen-li/src/nbe.rs`'s `Head::Rec`), so partially applied curried
  recursors and indexed families (such as `Eq.rec`) keep their full argument spines without
  dropping index arguments.
- **Unconditional erased soundness (`ErConv`):** `nbeEvalFuelSoundErased`,
  `nbeApplyFuelSoundErased`, `quoteValFuelSoundErased`, `nbeEvalQuoteSoundErased`,
  `nbeWhnfFuelSoundErased`, and `nbeConvFuelSoundErased` require no typing-metatheory hypotheses
  beyond `DescEnvWf` (for ι) and `DescSigUnfoldClosed` (for δ).
- **Unconditional typed δ soundness (`DEqTm` / `DHasType`):** `nbeWhnfDeltaFuelSound` proves
  that pure δ weak-head normalization preserves `DEqTm` and `DHasType` with no extra hypotheses.
- **Typed NbE soundness (`DHasType` / `DEqTm`):** `nbeEvalFuelSound`, `nbeApplyFuelSound`,
  `nbeEvalQuoteSound`, `nbeWhnfFuelSound`, `nbeConvFuelSound`, `nbeConvFuelSortUniq`,
  `nbeInferFuelSound`, and `nbeCheckFuelSound` are parameterized by `NbeTypingMeta` (only two
  remaining fields: typed Π injectivity `piInj` upgrading `dEqTmPiInjErased`, and ι subject
  reduction `iotaSR` matching the `hR` premise of `dSubjectReductionTypedIota`). The former
  `typeUniq` field is now derived from `piInj` via `XingDescTyping.dTypeUniqOfPiInj` (using
  unconditional `dEqTmValid`, `dTypeChainSymm`, and `DTypeChain` closure lemmas), and the former
  `sortUniq` field is eliminated directly by `nbeConvFuelSortUniq` and
  `XingDescTyping.dSortUniqSameOfPiInj`. In addition,
  `nbeConvFuelSound` requires both operands to be well-typed at a common type `T`, making
  explicit the Π-type precondition relied on by the η branch in `daoli-wen-li/src/nbe.rs`
  (lines 499–508).
- **Concrete witnesses:** Executable checks exercise β, ζ, Π-η, ι (`Nat`, `Bool`, `Eq`),
  `Hidden` constant opacity, `fix` rejection under `WallMask.li` and acceptance/opacity under
  the `yun` mask (`⟨false, false, false, true⟩`), and rejection of ill-typed or non-equal inputs.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingNbeCheck

open Dao.Core.WenSemantics.XingUnifiedMeta (
  XingLevel LevelEq LevelListEq levelAt instLevel
  levelEqRefl levelEqSymm levelEqTrans levelEqSucc levelEqMax levelEqImax
  levelListEqRefl levelListEqLen levelListEqAt
  WallMask wallLe wallLeBool wallLeBoolSound wallLeLi
  natBle natBlt natEqBool natCmp NatCmp
)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescTyping
open Dao.Core.WenSemantics.XingDescCheck (
  levelEqDec levelEqDecSound levelListEqDec levelListEqDecSound
  dTmEqBool dTmEqBoolSound listDropDTm
  dCheckFuel dCheckFuelSoundClosed dConvFuel dConvFuelSound
)

/-! ## 1. Parallel Substitution and Small Helpers -/

private theorem congr2 {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

private theorem congr3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ :=
  match ha, hb, hc with
  | rfl, rfl, rfl => rfl

private theorem listGetOptMap {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), listGetOpt (xs.map f) k = (listGetOpt xs k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGetOptMap f xs k

private theorem listGetOptAppendLeft {α : Type} :
    ∀ (xs ys : List α) (k : Nat), k < xs.length →
      listGetOpt (xs ++ ys) k = listGetOpt xs k
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, h =>
    listGetOptAppendLeft xs ys k (Nat.lt_of_succ_lt_succ h)

private theorem listGetOptSomeLt {α : Type} :
    ∀ {xs : List α} {k : Nat} {x : α}, listGetOpt xs k = some x → k < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, k + 1, _, h => Nat.succ_lt_succ (listGetOptSomeLt (xs := xs) (k := k) h)

private theorem lookupTySomeLt :
    ∀ {Γ : List DCtxEntry} {k : Nat} {A : DTm}, lookupTy Γ k = some A → k < Γ.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | .bind _ :: Γ, k + 1, _, h => by
    change Option.map (shift 1 0) (lookupTy Γ k) = some _ at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some _ => exact Nat.succ_lt_succ (lookupTySomeLt (Γ := Γ) (k := k) hl)
  | .defn _ _ :: Γ, k + 1, _, h => by
    change Option.map (shift 1 0) (lookupTy Γ k) = some _ at h
    cases hl : lookupTy Γ k with
    | none => rw [hl] at h; cases h
    | some _ => exact Nat.succ_lt_succ (lookupTySomeLt (Γ := Γ) (k := k) hl)

private theorem natAddSubCancelLocal (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => change (a + b + 1) - (b + 1) = a; rw [Nat.succ_sub_succ]; exact ih

private theorem natSuccSubLocal {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ a =>
      change (a + 1 + 1) - (b + 1) = ((a + 1) - (b + 1)) + 1
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem natAddLeftCancelLocal {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem listAppendAssocLocal {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (List.cons x) (listAppendAssocLocal xs ys zs)

private theorem listAppendNilLocal {α : Type} :
    ∀ (xs : List α), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listAppendNilLocal xs)

private theorem natSubSuccCancel (a b : Nat) (h : b < a) :
    (a + 1) - 1 - b = (a - 1 - b) + 1 := by
  rw [natAddSubCancelLocal]
  cases a with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ a' =>
    change a' + 1 - b = a' - b + 1
    exact natSuccSubLocal (Nat.le_of_lt_succ h)

/-- Lift a parallel substitution under one binder. -/
def pLift (σ : Nat → DTm) : Nat → DTm
  | 0 => .var 0
  | k + 1 => shift 1 0 (σ k)

/-- Simultaneous substitution on `DTm`. -/
def pSubst (σ : Nat → DTm) : DTm → DTm
  | .var k => σ k
  | .sort l => .sort l
  | .const id ls => .const id ls
  | .ind tag lvls => .ind tag lvls
  | .pi A B => .pi (pSubst σ A) (pSubst (pLift σ) B)
  | .lam A b => .lam (pSubst σ A) (pSubst (pLift σ) b)
  | .app f a => .app (pSubst σ f) (pSubst σ a)
  | .letBind ty v b => .letBind (pSubst σ ty) (pSubst σ v) (pSubst (pLift σ) b)
  | .fix ty b => .fix (pSubst σ ty) (pSubst (pLift σ) b)
  | .ctor t c ls => .ctor t c ls
  | .recTm t ls => .recTm t ls

/-- Turn a list of denoted environment terms into a parallel substitution.
    Out-of-range indices map to `.sort .zero` so shifting distributes unconditionally. -/
def envSub : List DTm → Nat → DTm
  | [], _ => .sort .zero
  | s :: _, 0 => s
  | _ :: ss, k + 1 => envSub ss k

/-- Fresh de Bruijn index terms `[var 0, var 1, ..., var (d - 1)]`. -/
def freshVarsAux : Nat → Nat → List DTm
  | _, 0 => []
  | i, n + 1 => .var i :: freshVarsAux (i + 1) n

def freshVars (d : Nat) : List DTm := freshVarsAux 0 d

private theorem freshVarsAuxShift :
    ∀ (i n : Nat), (freshVarsAux i n).map (shift 1 0) = freshVarsAux (i + 1) n
  | _, 0 => rfl
  | i, n + 1 => congr2 List.cons rfl (freshVarsAuxShift (i + 1) n)

private theorem freshVarsSucc (d : Nat) :
    freshVars (d + 1) = .var 0 :: (freshVars d).map (shift 1 0) :=
  congrArg (List.cons (DTm.var 0)) (freshVarsAuxShift 0 d).symm

private theorem envSubFreshAux :
    ∀ (i n k : Nat), k < n → envSub (freshVarsAux i n) k = .var (i + k)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | i, _ + 1, 0, _ => by
    change DTm.var i = DTm.var (i + 0)
    rw [Nat.add_zero]
  | i, n + 1, k + 1, h => by
    change envSub (freshVarsAux (i + 1) n) k = DTm.var (i + (k + 1))
    rw [envSubFreshAux (i + 1) n k (Nat.lt_of_succ_lt_succ h)]
    exact congrArg DTm.var (by rw [Nat.add_assoc, Nat.add_comm 1 k])

theorem envSubFresh {d k : Nat} (h : k < d) : envSub (freshVars d) k = .var k := by
  have := envSubFreshAux 0 d k h
  rw [Nat.zero_add] at this
  exact this

theorem envSubShift :
    ∀ (ss : List DTm) (k : Nat), envSub (ss.map (shift 1 0)) k = shift 1 0 (envSub ss k)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ss, k + 1 => envSubShift ss k

theorem envSubLiftFresh (ss : List DTm) :
    ∀ k : Nat, envSub (.var 0 :: ss.map (shift 1 0)) k = pLift (envSub ss) k
  | 0 => rfl
  | k + 1 => envSubShift ss k

theorem pSubstCong {σ₁ σ₂ : Nat → DTm} (h : ∀ k, σ₁ k = σ₂ k) :
    ∀ t : DTm, pSubst σ₁ t = pSubst σ₂ t
  | .var k => h k
  | .sort _ => rfl
  | .const _ _ => rfl
  | .ind _ _ => rfl
  | .pi A B =>
    congr2 DTm.pi (pSubstCong h A)
      (pSubstCong (σ₁ := pLift σ₁) (σ₂ := pLift σ₂) (fun | 0 => rfl | k + 1 => congrArg (shift 1 0) (h k)) B)
  | .lam A b =>
    congr2 DTm.lam (pSubstCong h A)
      (pSubstCong (σ₁ := pLift σ₁) (σ₂ := pLift σ₂) (fun | 0 => rfl | k + 1 => congrArg (shift 1 0) (h k)) b)
  | .app f a => congr2 DTm.app (pSubstCong h f) (pSubstCong h a)
  | .letBind ty v b =>
    congr3 DTm.letBind (pSubstCong h ty) (pSubstCong h v)
      (pSubstCong (σ₁ := pLift σ₁) (σ₂ := pLift σ₂) (fun | 0 => rfl | k + 1 => congrArg (shift 1 0) (h k)) b)
  | .fix ty b =>
    congr2 DTm.fix (pSubstCong h ty)
      (pSubstCong (σ₁ := pLift σ₁) (σ₂ := pLift σ₂) (fun | 0 => rfl | k + 1 => congrArg (shift 1 0) (h k)) b)
  | .ctor _ _ _ => rfl
  | .recTm _ _ => rfl

private theorem pLiftShiftEq (σ : Nat → DTm) (c : Nat) :
    ∀ k : Nat,
      pLift (fun j => shift 1 c (σ j)) k = shift 1 (c + 1) (pLift σ k)
  | 0 => rfl
  | k + 1 => by
    change shift 1 0 (shift 1 c (σ k)) = shift 1 (c + 1) (shift 1 0 (σ k))
    exact (shiftShift 1 1 0 c (Nat.zero_le c) (σ k)).symm

theorem pSubstShift (σ : Nat → DTm) :
    ∀ (c : Nat) (t : DTm),
      pSubst (fun k => shift 1 c (σ k)) t = shift 1 c (pSubst σ t)
  | _, .var _ => rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .ind _ _ => rfl
  | c, .pi A B => by
    change DTm.pi (pSubst (fun k => shift 1 c (σ k)) A)
      (pSubst (pLift (fun k => shift 1 c (σ k))) B) =
      DTm.pi (shift 1 c (pSubst σ A)) (shift 1 (c + 1) (pSubst (pLift σ) B))
    exact congr2 DTm.pi (pSubstShift σ c A)
      ((pSubstCong (pLiftShiftEq σ c) B).trans (pSubstShift (pLift σ) (c + 1) B))
  | c, .lam A b => by
    change DTm.lam (pSubst (fun k => shift 1 c (σ k)) A)
      (pSubst (pLift (fun k => shift 1 c (σ k))) b) =
      DTm.lam (shift 1 c (pSubst σ A)) (shift 1 (c + 1) (pSubst (pLift σ) b))
    exact congr2 DTm.lam (pSubstShift σ c A)
      ((pSubstCong (pLiftShiftEq σ c) b).trans (pSubstShift (pLift σ) (c + 1) b))
  | c, .app f a => congr2 DTm.app (pSubstShift σ c f) (pSubstShift σ c a)
  | c, .letBind ty v b => by
    change DTm.letBind (pSubst (fun k => shift 1 c (σ k)) ty)
      (pSubst (fun k => shift 1 c (σ k)) v)
      (pSubst (pLift (fun k => shift 1 c (σ k))) b) =
      DTm.letBind (shift 1 c (pSubst σ ty)) (shift 1 c (pSubst σ v))
        (shift 1 (c + 1) (pSubst (pLift σ) b))
    exact congr3 DTm.letBind (pSubstShift σ c ty) (pSubstShift σ c v)
      ((pSubstCong (pLiftShiftEq σ c) b).trans (pSubstShift (pLift σ) (c + 1) b))
  | c, .fix ty b => by
    change DTm.fix (pSubst (fun k => shift 1 c (σ k)) ty)
      (pSubst (pLift (fun k => shift 1 c (σ k))) b) =
      DTm.fix (shift 1 c (pSubst σ ty)) (shift 1 (c + 1) (pSubst (pLift σ) b))
    exact congr2 DTm.fix (pSubstShift σ c ty)
      ((pSubstCong (pLiftShiftEq σ c) b).trans (pSubstShift (pLift σ) (c + 1) b))
  | _, .ctor _ _ _ => rfl
  | _, .recTm _ _ => rfl

private theorem pLiftSubstEq (σ : Nat → DTm) (j : Nat) (s : DTm) :
    ∀ k : Nat,
      pLift (fun i => substAt j s (σ i)) k = substAt (j + 1) (shift 1 0 s) (pLift σ k)
  | 0 => rfl
  | k + 1 => by
    change shift 1 0 (substAt j s (σ k)) = substAt (j + 1) (shift 1 0 s) (shift 1 0 (σ k))
    exact shiftSubstLe 1 0 j (Nat.zero_le j) s (σ k)

private theorem pSubstSubstAt (σ : Nat → DTm) :
    ∀ (j : Nat) (s : DTm) (t : DTm),
      substAt j s (pSubst σ t) = pSubst (fun k => substAt j s (σ k)) t
  | _, _, .var _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | _, _, .ind _ _ => rfl
  | j, s, .pi A B => by
    change DTm.pi (substAt j s (pSubst σ A))
      (substAt (j + 1) (shift 1 0 s) (pSubst (pLift σ) B)) =
      DTm.pi (pSubst (fun k => substAt j s (σ k)) A)
        (pSubst (pLift (fun k => substAt j s (σ k))) B)
    exact congr2 DTm.pi (pSubstSubstAt σ j s A)
      ((pSubstSubstAt (pLift σ) (j + 1) (shift 1 0 s) B).trans
        (pSubstCong (fun k => (pLiftSubstEq σ j s k).symm) B))
  | j, s, .lam A b => by
    change DTm.lam (substAt j s (pSubst σ A))
      (substAt (j + 1) (shift 1 0 s) (pSubst (pLift σ) b)) =
      DTm.lam (pSubst (fun k => substAt j s (σ k)) A)
        (pSubst (pLift (fun k => substAt j s (σ k))) b)
    exact congr2 DTm.lam (pSubstSubstAt σ j s A)
      ((pSubstSubstAt (pLift σ) (j + 1) (shift 1 0 s) b).trans
        (pSubstCong (fun k => (pLiftSubstEq σ j s k).symm) b))
  | j, s, .app f a => congr2 DTm.app (pSubstSubstAt σ j s f) (pSubstSubstAt σ j s a)
  | j, s, .letBind ty v b => by
    change DTm.letBind (substAt j s (pSubst σ ty)) (substAt j s (pSubst σ v))
      (substAt (j + 1) (shift 1 0 s) (pSubst (pLift σ) b)) =
      DTm.letBind (pSubst (fun k => substAt j s (σ k)) ty)
        (pSubst (fun k => substAt j s (σ k)) v)
        (pSubst (pLift (fun k => substAt j s (σ k))) b)
    exact congr3 DTm.letBind (pSubstSubstAt σ j s ty) (pSubstSubstAt σ j s v)
      ((pSubstSubstAt (pLift σ) (j + 1) (shift 1 0 s) b).trans
        (pSubstCong (fun k => (pLiftSubstEq σ j s k).symm) b))
  | j, s, .fix ty b => by
    change DTm.fix (substAt j s (pSubst σ ty))
      (substAt (j + 1) (shift 1 0 s) (pSubst (pLift σ) b)) =
      DTm.fix (pSubst (fun k => substAt j s (σ k)) ty)
        (pSubst (pLift (fun k => substAt j s (σ k))) b)
    exact congr2 DTm.fix (pSubstSubstAt σ j s ty)
      ((pSubstSubstAt (pLift σ) (j + 1) (shift 1 0 s) b).trans
        (pSubstCong (fun k => (pLiftSubstEq σ j s k).symm) b))
  | _, _, .ctor _ _ _ => rfl
  | _, _, .recTm _ _ => rfl

/-- Fundamental closure-instantiation identity:
    `substTop a (pSubst (pLift (envSub ss)) body) = pSubst (envSub (a :: ss)) body`. -/
theorem substTopPSubstLift (a : DTm) (ss : List DTm) (body : DTm) :
    substTop a (pSubst (pLift (envSub ss)) body) = pSubst (envSub (a :: ss)) body := by
  unfold substTop
  rw [pSubstSubstAt]
  apply pSubstCong
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    change substAt 0 a (shift 1 0 (envSub ss k)) = envSub ss k
    exact substShift 0 a (envSub ss k)

/-- If `σ` agrees with `DTm.var` on all variables `< bound`, then `pSubst σ t = t`. -/
theorem pSubstIdOn {σ : Nat → DTm} :
    ∀ {bound : Nat} {t : DTm},
      isClosedAt bound t = true → (∀ k, k < bound → σ k = .var k) → pSubst σ t = t
  | bound, .var k, hc, hσ => hσ k (by exact natBltTrueLt hc)
  | _, .sort _, _, _ => rfl
  | _, .const _ _, _, _ => rfl
  | _, .ind _ _, _, _ => rfl
  | bound, .pi A B, hc, hσ => by
    have ⟨hA, hB⟩ := boolAndTrue hc
    refine congr2 DTm.pi (pSubstIdOn hA hσ) (pSubstIdOn hB ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change shift 1 0 (σ k) = .var (k + 1)
      rw [hσ k (Nat.lt_of_succ_lt_succ hk)]
      rfl
  | bound, .lam A b, hc, hσ => by
    have ⟨hA, hb⟩ := boolAndTrue hc
    refine congr2 DTm.lam (pSubstIdOn hA hσ) (pSubstIdOn hb ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change shift 1 0 (σ k) = .var (k + 1)
      rw [hσ k (Nat.lt_of_succ_lt_succ hk)]
      rfl
  | bound, .app f a, hc, hσ => by
    have ⟨hf, ha⟩ := boolAndTrue hc
    exact congr2 DTm.app (pSubstIdOn hf hσ) (pSubstIdOn ha hσ)
  | bound, .letBind ty v b, hc, hσ => by
    have ⟨h12, hb⟩ := boolAndTrue hc
    have ⟨hty, hv⟩ := boolAndTrue h12
    refine congr3 DTm.letBind (pSubstIdOn hty hσ) (pSubstIdOn hv hσ) (pSubstIdOn hb ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change shift 1 0 (σ k) = .var (k + 1)
      rw [hσ k (Nat.lt_of_succ_lt_succ hk)]
      rfl
  | bound, .fix ty b, hc, hσ => by
    have ⟨hty, hb⟩ := boolAndTrue hc
    refine congr2 DTm.fix (pSubstIdOn hty hσ) (pSubstIdOn hb ?_)
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change shift 1 0 (σ k) = .var (k + 1)
      rw [hσ k (Nat.lt_of_succ_lt_succ hk)]
      rfl
  | _, .ctor _ _ _, _, _ => rfl
  | _, .recTm _ _, _, _ => rfl

/-! ## 2. De Bruijn Level Value Domain and Syntactic Denotation -/

mutual
  /-- Semantic NbE value in de Bruijn level form (matching `daoli-wen-li/src/nbe.rs::Val`). -/
  inductive NVal where
    | sort (l : XingLevel)
    | pi (dom : NVal) (cod : NClo)
    | lam (dom : NVal) (body : NClo)
    | neu (h : NHead) (sp : List NVal)

  /-- Delayed closure pairing a de Bruijn level environment with a syntactic body.
      Evaluation under binders pushes onto `env` without shifting or substitution. -/
  structure NClo where
    env : List NVal
    body : DTm

  /-- Neutral head matching `daoli-wen-li/src/nbe.rs::Head`, plus `ind` for `DTm.ind`.
      Keeping `recTm` as a neutral head mirrors `Head::Rec` and preserves full spines
      (including index arguments) for partially applied and indexed recursors. -/
  inductive NHead where
    | var (lvl : Nat)
    | const (id : Nat) (lvls : List XingLevel)
    | ind (tag : Nat) (lvls : List XingLevel)
    | ctor (tag cIdx : Nat) (lvls : List XingLevel)
    | recTm (tag : Nat) (lvls : List XingLevel)
    | fix (ty : NVal) (body : NClo)
end

/-- Persistent de Bruijn level environment (index 0 = innermost binder). -/
abbrev NEnv := List NVal

/-- Fresh neutral variable at de Bruijn level `lvl`. -/
def nFresh (lvl : Nat) : NVal := .neu (.var lvl) []

/-- Identity fresh environment at depth `d`: `[nFresh (d-1), ..., nFresh 0]`. -/
def nFreshEnv : Nat → NEnv
  | 0 => []
  | d + 1 => nFresh d :: nFreshEnv d

/-- Apply a list of arguments to a neutral spine. -/
def pushSpine (sp args : List NVal) : List NVal := sp ++ args

/-- Extract value at index `i` from a list, defaulting to `.sort .zero`. -/
def getValOrSort0 (vs : List NVal) (i : Nat) : NVal :=
  match listGetOpt vs i with
  | some v => v
  | none => .sort .zero

/-- Structural drop on `List NVal`. -/
def listDropVal : Nat → List NVal → List NVal
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => listDropVal n xs

/-- Structural take on `List NVal`. -/
def listTakeVal : Nat → List NVal → List NVal
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: listTakeVal n xs

mutual
  /-- Total syntactic denotation of an NbE value at binder depth `d` (no evaluation needed):
      converts de Bruijn level `lvl` to index `d - 1 - lvl` and expands closure environments
      via `pSubst`. -/
  def denoteVal (d : Nat) : NVal → Option DTm
    | .sort l => some (.sort l)
    | .pi dom cod =>
      match denoteVal d dom, denoteClo d cod with
      | some A, some B => some (.pi A B)
      | _, _ => none
    | .lam dom body =>
      match denoteVal d dom, denoteClo d body with
      | some A, some b => some (.lam A b)
      | _, _ => none
    | .neu h sp =>
      match denoteHead d h, denoteSpine d sp with
      | some h', some sp' => some (appList h' sp')
      | _, _ => none

  def denoteClo (d : Nat) (c : NClo) : Option DTm :=
    match c with
    | ⟨env, body⟩ =>
      match denoteSpine d env with
      | some ss => some (pSubst (pLift (envSub ss)) body)
      | none => none

  def denoteHead (d : Nat) : NHead → Option DTm
    | .var lvl =>
      match natBlt lvl d with
      | true => some (.var (d - 1 - lvl))
      | false => none
    | .const id ls => some (.const id ls)
    | .ind tag lvls => some (.ind tag lvls)
    | .ctor tag ci lvls => some (.ctor tag ci lvls)
    | .recTm tag lvls => some (.recTm tag lvls)
    | .fix ty body =>
      match denoteVal d ty, denoteClo d body with
      | some A, some b => some (.fix A b)
      | _, _ => none

  def denoteSpine (d : Nat) : List NVal → Option (List DTm)
    | [] => some []
    | v :: vs =>
      match denoteVal d v, denoteSpine d vs with
      | some t, some ts => some (t :: ts)
      | _, _ => none
end

/-- Environment denotation is identical to `denoteSpine`. -/
abbrev denoteEnv (d : Nat) (ρ : NEnv) : Option (List DTm) := denoteSpine d ρ

private theorem shiftAppList10 (h : DTm) :
    ∀ sp : List DTm, shift 1 0 (appList h sp) = appList (shift 1 0 h) (sp.map (shift 1 0))
  | [] => rfl
  | x :: xs => shiftAppList10 (.app h x) xs

mutual
  /-- De Bruijn level weakening theorem: incrementing binder depth from `d` to `d + 1`
      shifts the syntactic denotation of every value by `shift 1 0` without touching the value. -/
  theorem denoteValShift (d : Nat) :
      ∀ {v : NVal} {t : DTm}, denoteVal d v = some t → denoteVal (d + 1) v = some (shift 1 0 t)
    | .sort _, _, h => by cases Option.some.inj h; rfl
    | .pi dom cod, _, h => by
      unfold denoteVal at h ⊢
      cases hd : denoteVal d dom with
      | none => rw [hd] at h; cases h
      | some A =>
        cases hc : denoteClo d cod with
        | none => rw [hd, hc] at h; cases h
        | some B =>
          rw [hd, hc] at h; cases Option.some.inj h
          rw [denoteValShift d hd, denoteCloShift d hc]
          rfl
    | .lam dom body, _, h => by
      unfold denoteVal at h ⊢
      cases hd : denoteVal d dom with
      | none => rw [hd] at h; cases h
      | some A =>
        cases hc : denoteClo d body with
        | none => rw [hd, hc] at h; cases h
        | some b =>
          rw [hd, hc] at h; cases Option.some.inj h
          rw [denoteValShift d hd, denoteCloShift d hc]
          rfl
    | .neu hd sp, _, h => by
      unfold denoteVal at h ⊢
      cases hh : denoteHead d hd with
      | none => rw [hh] at h; cases h
      | some h' =>
        cases hs : denoteSpine d sp with
        | none => rw [hh, hs] at h; cases h
        | some sp' =>
          rw [hh, hs] at h; cases Option.some.inj h
          rw [denoteHeadShift d hh, denoteSpineShift d hs, shiftAppList10]

  theorem denoteCloShift (d : Nat) :
      ∀ {c : NClo} {b : DTm}, denoteClo d c = some b → denoteClo (d + 1) c = some (shift 1 1 b)
    | ⟨env, body⟩, _, h => by
      unfold denoteClo at h ⊢
      cases he : denoteSpine d env with
      | none => rw [he] at h; cases h
      | some ss =>
        rw [he] at h; cases Option.some.inj h
        rw [denoteSpineShift d he]
        dsimp only
        refine congrArg some ?_
        calc pSubst (pLift (envSub (ss.map (shift 1 0)))) body
            = pSubst (pLift (fun k => shift 1 0 (envSub ss k))) body :=
                pSubstCong (σ₁ := pLift (envSub (ss.map (shift 1 0))))
                  (σ₂ := pLift (fun k => shift 1 0 (envSub ss k)))
                  (fun | 0 => rfl | k + 1 => congrArg (shift 1 0) (envSubShift ss k)) body
          _ = pSubst (fun k => shift 1 1 (pLift (envSub ss) k)) body :=
                pSubstCong (pLiftShiftEq (envSub ss) 0) body
          _ = shift 1 1 (pSubst (pLift (envSub ss)) body) :=
                pSubstShift (pLift (envSub ss)) 1 body

  theorem denoteHeadShift (d : Nat) :
      ∀ {h : NHead} {t : DTm}, denoteHead d h = some t → denoteHead (d + 1) h = some (shift 1 0 t)
    | .var lvl, _, h => by
      unfold denoteHead at h ⊢
      cases hb : natBlt lvl d with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h; cases Option.some.inj h
        have hlt : lvl < d := natBltTrueLt hb
        have hlt' : lvl < d + 1 := Nat.lt_trans hlt (Nat.lt_succ_self d)
        rw [natBltOfLt hlt']
        change some (DTm.var ((d + 1) - 1 - lvl)) = some (DTm.var ((d - 1 - lvl) + 1))
        exact congrArg (fun k => some (DTm.var k)) (natSubSuccCancel d lvl hlt)
    | .const _ _, _, h => by cases Option.some.inj h; rfl
    | .ind _ _, _, h => by cases Option.some.inj h; rfl
    | .ctor _ _ _, _, h => by cases Option.some.inj h; rfl
    | .recTm _ _, _, h => by cases Option.some.inj h; rfl
    | .fix ty body, _, h => by
      unfold denoteHead at h ⊢
      cases ht : denoteVal d ty with
      | none => rw [ht] at h; cases h
      | some A =>
        cases hb : denoteClo d body with
        | none => rw [ht, hb] at h; cases h
        | some b =>
          rw [ht, hb] at h; cases Option.some.inj h
          rw [denoteValShift d ht, denoteCloShift d hb]
          rfl

  theorem denoteSpineShift (d : Nat) :
      ∀ {sp : List NVal} {ts : List DTm},
        denoteSpine d sp = some ts → denoteSpine (d + 1) sp = some (ts.map (shift 1 0))
    | [], _, h => by cases Option.some.inj h; rfl
    | _ :: _, _, h => by
      unfold denoteSpine at h ⊢
      cases hv : denoteVal d _ with
      | none => rw [hv] at h; cases h
      | some t =>
        cases hs : denoteSpine d _ with
        | none => rw [hv, hs] at h; cases h
        | some ts =>
          rw [hv, hs] at h; cases Option.some.inj h
          rw [denoteValShift d hv, denoteSpineShift d hs]
          rfl
end

theorem denoteEnvShift (d : Nat) {ρ : List NVal} {ts : List DTm}
    (h : denoteEnv d ρ = some ts) : denoteEnv (d + 1) ρ = some (ts.map (shift 1 0)) :=
  denoteSpineShift d h

theorem denoteValFresh (d : Nat) : denoteVal (d + 1) (nFresh d) = some (.var 0) := by
  unfold nFresh denoteVal denoteHead
  have hlt : d < d + 1 := Nat.lt_succ_self d
  rw [natBltOfLt hlt]
  have : (d + 1) - 1 - d = 0 := by rw [natAddSubCancelLocal, Nat.sub_self]
  rw [this]; rfl

theorem denoteEnvFresh : ∀ d : Nat, denoteEnv d (nFreshEnv d) = some (freshVars d)
  | 0 => rfl
  | d + 1 => by
    unfold nFreshEnv denoteEnv
    rw [denoteSpine]
    rw [denoteValFresh d, denoteSpineShift d (denoteEnvFresh d), freshVarsSucc d]

theorem denoteSpineAppend (d : Nat) :
    ∀ {xs ys : List NVal} {tx ty : List DTm},
      denoteSpine d xs = some tx → denoteSpine d ys = some ty →
      denoteSpine d (xs ++ ys) = some (tx ++ ty)
  | [], _, _, _, hx, hy => by cases Option.some.inj hx; exact hy
  | v :: vs, ys, _, _, hx, hy => by
    rw [denoteSpine] at hx
    cases hv : denoteVal d v with
    | none => rw [hv] at hx; cases hx
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at hx; cases hx
      | some ts =>
        rw [hv, hs] at hx; cases Option.some.inj hx
        change (match denoteVal d v, denoteSpine d (vs ++ ys) with
          | some t, some ts => some (t :: ts) | _, _ => none) = some (t :: (ts ++ _))
        rw [hv, denoteSpineAppend d hs hy]

private theorem denoteSpineSplit (d : Nat) :
    ∀ {xs ys : List NVal} {ts : List DTm},
      denoteSpine d (xs ++ ys) = some ts →
      ∃ tx ty, denoteSpine d xs = some tx ∧ denoteSpine d ys = some ty ∧ ts = tx ++ ty
  | [], _, ts, h => ⟨[], ts, rfl, h, rfl⟩
  | v :: vs, ys, _, h => by
    change (match denoteVal d v, denoteSpine d (vs ++ ys) with
      | some t, some ts => some (t :: ts) | _, _ => none) = some _ at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d (vs ++ ys) with
      | none => rw [hv, hs] at h; cases h
      | some ts' =>
        rw [hv, hs] at h; cases Option.some.inj h
        have ⟨tx, ty, htx, hty, hEq⟩ := denoteSpineSplit d hs
        refine ⟨t :: tx, ty, ?_, hty, by rw [hEq]; rfl⟩
        rw [denoteSpine, hv, htx]

theorem denoteEnvGetOpt (d : Nat) :
    ∀ {ρ : List NVal} {ss : List DTm} {k : Nat} {v : NVal},
      denoteEnv d ρ = some ss → listGetOpt ρ k = some v →
      ∃ dv, denoteVal d v = some dv ∧ listGetOpt ss k = some dv
  | [], _, _, _, _, hk => nomatch hk
  | w :: ws, _, 0, _, hρ, hk => by
    cases Option.some.inj hk
    rw [denoteEnv, denoteSpine] at hρ
    cases hv : denoteVal d w with
    | none => rw [hv] at hρ; cases hρ
    | some t =>
      cases hs : denoteSpine d ws with
      | none => rw [hv, hs] at hρ; cases hρ
      | some ts =>
        rw [hv, hs] at hρ; cases Option.some.inj hρ
        exact ⟨t, rfl, rfl⟩
  | w :: ws, _, k + 1, _, hρ, hk => by
    rw [denoteEnv, denoteSpine] at hρ
    cases hv : denoteVal d w with
    | none => rw [hv] at hρ; cases hρ
    | some t =>
      cases hs : denoteSpine d ws with
      | none => rw [hv, hs] at hρ; cases hρ
      | some ts =>
        rw [hv, hs] at hρ; cases Option.some.inj hρ
        exact denoteEnvGetOpt d hs (k := k) hk

private theorem envSubOfGetOpt :
    ∀ {ss : List DTm} {k : Nat} {t : DTm}, listGetOpt ss k = some t → envSub ss k = t
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h
  | _ :: ss, _ + 1, _, h => envSubOfGetOpt (ss := ss) h

private theorem denoteSpineLen (d : Nat) :
    ∀ {sp : List NVal} {ts : List DTm}, denoteSpine d sp = some ts → ts.length = sp.length
  | [], _, h => by cases Option.some.inj h; rfl
  | v :: vs, _, h => by
    rw [denoteSpine] at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at h; cases h
      | some ts =>
        rw [hv, hs] at h; cases Option.some.inj h
        exact congrArg Nat.succ (denoteSpineLen d hs)

private theorem denoteEnvLen (d : Nat) :
    ∀ {sp : List NVal} {ts : List DTm}, denoteEnv d sp = some ts → ts.length = sp.length :=
  fun h => denoteSpineLen d h

private theorem denoteSpineTake (d : Nat) :
    ∀ (n : Nat) {sp : List NVal} {ts : List DTm},
      denoteSpine d sp = some ts → denoteSpine d (listTakeVal n sp) = some (listTake n ts)
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by cases Option.some.inj h; rfl
  | n + 1, v :: vs, _, h => by
    rw [denoteSpine] at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at h; cases h
      | some ts =>
        rw [hv, hs] at h; cases Option.some.inj h
        change (match denoteVal d v, denoteSpine d (listTakeVal n vs) with
          | some t, some ts => some (t :: ts) | _, _ => none) = some (t :: listTake n ts)
        rw [hv, denoteSpineTake d n hs]

private theorem denoteSpineDrop (d : Nat) :
    ∀ (n : Nat) {sp : List NVal} {ts : List DTm},
      denoteSpine d sp = some ts → denoteSpine d (listDropVal n sp) = some (listDropDTm n ts)
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases Option.some.inj h; rfl
  | n + 1, v :: vs, _, h => by
    rw [denoteSpine] at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at h; cases h
      | some ts =>
        rw [hv, hs] at h; cases Option.some.inj h
        exact denoteSpineDrop d n hs

private theorem denoteSpineGet (d : Nat) :
    ∀ {sp : List NVal} {ts : List DTm} (k : Nat),
      denoteSpine d sp = some ts → denoteVal d (getValOrSort0 sp k) = some (getTmOrSort0 ts k)
  | [], _, _, h => by cases Option.some.inj h; rfl
  | v :: vs, _, 0, h => by
    rw [denoteSpine] at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at h; cases h
      | some ts => rw [hv, hs] at h; cases Option.some.inj h; exact hv
  | v :: vs, _, k + 1, h => by
    rw [denoteSpine] at h
    cases hv : denoteVal d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hs : denoteSpine d vs with
      | none => rw [hv, hs] at h; cases h
      | some ts => rw [hv, hs] at h; cases Option.some.inj h; exact denoteSpineGet d k hs

private theorem denoteSpineToEnv (d : Nat) {sp : List NVal} {ts : List DTm}
    (h : denoteSpine d sp = some ts) : denoteEnv d sp = some ts := h

private theorem denoteEnvToSpine (d : Nat) {sp : List NVal} {ts : List DTm}
    (h : denoteEnv d sp = some ts) : denoteSpine d sp = some ts := h

/-! ## 3. Pure Fuel-Bounded NbE Evaluation, Readback, WHNF, and Conversion -/

mutual
  /-- Fuel-bounded de Bruijn level evaluation mirroring `daoli-wen-li/src/nbe.rs::eval_`.
      Under binders (`pi`, `lam`, `letBind`, `fix`), `nbeEvalFuel` only captures or extends
      `ρ : NEnv` with zero syntactic shifting. Constants, inductives, constructors, recursors,
      and `fix` stay lazy/opaque; δ and ι execute in `nbeWhnfFuel`. -/
  def nbeEvalFuel : Nat → NEnv → DTm → Option NVal
    | 0, _, _ => none
    | _ + 1, ρ, .var k => listGetOpt ρ k
    | _ + 1, _, .sort l => some (.sort l)
    | _ + 1, _, .const id ls => some (.neu (.const id ls) [])
    | _ + 1, _, .ind tag lvls => some (.neu (.ind tag lvls) [])
    | _ + 1, _, .ctor tag ci lvls => some (.neu (.ctor tag ci lvls) [])
    | _ + 1, _, .recTm tag lvls => some (.neu (.recTm tag lvls) [])
    | fuel + 1, ρ, .pi A B =>
      match nbeEvalFuel fuel ρ A with
      | some d => some (.pi d ⟨ρ, B⟩)
      | none => none
    | fuel + 1, ρ, .lam A body =>
      match nbeEvalFuel fuel ρ A with
      | some d => some (.lam d ⟨ρ, body⟩)
      | none => none
    | fuel + 1, ρ, .app fn arg =>
      match nbeEvalFuel fuel ρ fn, nbeEvalFuel fuel ρ arg with
      | some f, some a => nbeApplyFuel fuel f a
      | _, _ => none
    | fuel + 1, ρ, .letBind _ val body =>
      match nbeEvalFuel fuel ρ val with
      | some v => nbeEvalFuel fuel (v :: ρ) body
      | none => none
    | fuel + 1, ρ, .fix ty body =>
      match nbeEvalFuel fuel ρ ty with
      | some t => some (.neu (.fix t ⟨ρ, body⟩) [])
      | none => none

  /-- β-application on NbE values: reduces `lam` by pushing onto the closure environment,
      and appends arguments to neutral spines. -/
  def nbeApplyFuel : Nat → NVal → NVal → Option NVal
    | 0, _, _ => none
    | fuel + 1, .lam _ clo, a => nbeEvalFuel fuel (a :: clo.env) clo.body
    | _ + 1, .neu h sp, a => some (.neu h (sp ++ [a]))
    | _ + 1, _, _ => none

  /-- Apply a list of argument values sequentially via `nbeApplyFuel`. -/
  def nbeApplyAllFuel : Nat → NVal → List NVal → Option NVal
    | _, f, [] => some f
    | 0, _, _ :: _ => none
    | fuel + 1, f, a :: as =>
      match nbeApplyFuel fuel f a with
      | some f' => nbeApplyAllFuel fuel f' as
      | none => none

  /-- Instantiate a closure with a value by pushing onto its captured environment. -/
  def nbeInstFuel (fuel : Nat) (c : NClo) (x : NVal) : Option NVal :=
    nbeEvalFuel fuel (x :: c.env) c.body

  /-- Readback from de Bruijn level values at depth `d` back into `DTm` indices
      (`lvl ↦ d - 1 - lvl`), mirroring `daoli-wen-li/src/nbe.rs::quote_`. -/
  def quoteValFuel : Nat → Nat → NVal → Option DTm
    | 0, _, _ => none
    | _ + 1, _, .sort l => some (.sort l)
    | fuel + 1, d, .pi dom cod =>
      match quoteValFuel fuel d dom, nbeInstFuel fuel cod (nFresh d) with
      | some A, some b =>
        match quoteValFuel fuel (d + 1) b with
        | some B => some (.pi A B)
        | none => none
      | _, _ => none
    | fuel + 1, d, .lam dom body =>
      match quoteValFuel fuel d dom, nbeInstFuel fuel body (nFresh d) with
      | some A, some b =>
        match quoteValFuel fuel (d + 1) b with
        | some B => some (.lam A B)
        | none => none
      | _, _ => none
    | fuel + 1, d, .neu h sp =>
      match quoteHeadFuel fuel d h with
      | some h' => quoteSpineFuel fuel d h' sp
      | none => none

  def quoteHeadFuel : Nat → Nat → NHead → Option DTm
    | 0, _, _ => none
    | _ + 1, d, .var lvl =>
      match natBlt lvl d with
      | true => some (.var (d - 1 - lvl))
      | false => none
    | _ + 1, _, .const id ls => some (.const id ls)
    | _ + 1, _, .ind tag lvls => some (.ind tag lvls)
    | _ + 1, _, .ctor tag ci lvls => some (.ctor tag ci lvls)
    | _ + 1, _, .recTm tag lvls => some (.recTm tag lvls)
    | fuel + 1, d, .fix ty clo =>
      match quoteValFuel fuel d ty, nbeInstFuel fuel clo (nFresh d) with
      | some A, some b =>
        match quoteValFuel fuel (d + 1) b with
        | some B => some (.fix A B)
        | none => none
      | _, _ => none

  def quoteSpineFuel : Nat → Nat → DTm → List NVal → Option DTm
    | _, _, f, [] => some f
    | 0, _, _, _ :: _ => none
    | fuel + 1, d, f, a :: as =>
      match quoteValFuel fuel d a with
      | some a' => quoteSpineFuel fuel d (.app f a') as
      | none => none
end

/-- Quote a list of NbE values at depth `d`. -/
def quoteListFuel (fuel d : Nat) : List NVal → Option (List DTm)
  | [] => some []
  | v :: vs =>
    match quoteValFuel fuel d v, quoteListFuel fuel d vs with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- Pure δ-only weak-head reduction on NbE values: unfolds `Shown` constants (via
    `sig.unfoldOf`), leaving `Hidden`/`Posited` constants, `recTm`, and `fix` untouched. -/
def nbeWhnfDeltaFuel (sig : DSig) : Nat → NVal → Option NVal
  | 0, v => some v
  | fuel + 1, .neu (.const id ls) sp =>
    match sig.unfoldOf id with
    | some body =>
      match natEqBool ls.length (sig.arity id) with
      | true =>
        match nbeEvalFuel fuel [] (instUnivTm (levelAt ls) body) with
        | some f =>
          match nbeApplyAllFuel fuel f sp with
          | some v' => nbeWhnfDeltaFuel sig fuel v'
          | none => none
        | none => none
      | false => some (.neu (.const id ls) sp)
    | none => some (.neu (.const id ls) sp)
  | _ + 1, v => some v

/-- Weak-head normal form on NbE values mirroring `daoli-wen-li/src/nbe.rs::whnf_`:
    unfolds `Shown` constants (keeping `Hidden`/`Posited` constants and `fix` opaque) and
    fires ι when a fully applied `recTm` encounters a `ctor` major premise. -/
def nbeWhnfFuel (env : DescIndEnv) (sig : DSig) : Nat → Nat → NVal → Option NVal
  | 0, _, v => some v
  | fuel + 1, d, .neu (.const id ls) sp =>
    match sig.unfoldOf id with
    | some body =>
      match natEqBool ls.length (sig.arity id) with
      | true =>
        match nbeEvalFuel fuel [] (instUnivTm (levelAt ls) body) with
        | some f =>
          match nbeApplyAllFuel fuel f sp with
          | some v' => nbeWhnfFuel env sig fuel d v'
          | none => none
        | none => none
      | false => some (.neu (.const id ls) sp)
    | none => some (.neu (.const id ls) sp)
  | fuel + 1, d, .neu (.recTm tag recLvls) sp =>
    match env tag with
    | none => some (.neu (.recTm tag recLvls) sp)
    | some indD =>
      let P := indD.params.length
      let C := indD.ctors.length
      let M := indD.indices.length
      match natEqBool recLvls.length (recLevelArity indD) &&
          natEqBool sp.length (P + 1 + C + M + 1) with
      | false => some (.neu (.recTm tag recLvls) sp)
      | true =>
        let major := getValOrSort0 sp (P + 1 + C + M)
        match nbeWhnfFuel env sig fuel d major with
        | none => none
        | some (.neu (.ctor tag' ci _) cargs) =>
          match natEqBool tag tag' with
          | false => some (.neu (.recTm tag recLvls) sp)
          | true =>
            match getCtorDesc indD.ctors ci with
            | none => some (.neu (.recTm tag recLvls) sp)
            | some c =>
              match natEqBool cargs.length (P + c.fields.length) with
              | false => some (.neu (.recTm tag recLvls) sp)
              | true =>
                let params := listTakeVal P sp
                let motive := getValOrSort0 sp P
                let minors := listTakeVal C (listDropVal (P + 1) sp)
                let fields := listDropVal P cargs
                match quoteListFuel fuel d params, quoteValFuel fuel d motive,
                    quoteListFuel fuel d minors, quoteListFuel fuel d fields with
                | some qp, some qm, some qmin, some qf =>
                  let rhsTm := iotaRhs tag ci indD c recLvls qp qm qmin qf
                  match nbeEvalFuel fuel (nFreshEnv d) rhsTm with
                  | some rhsV => nbeWhnfFuel env sig fuel d rhsV
                  | none => none
                | _, _, _, _ => some (.neu (.recTm tag recLvls) sp)
        | some _ => some (.neu (.recTm tag recLvls) sp)
  | _ + 1, _, v => some v

/-- Reduce an NbE value representing a type to a `Π` `(dom, cod)` using `nbeWhnfFuel`. -/
def nbeWhnfToPi (env : DescIndEnv) (sig : DSig) (fuel d : Nat) (ty : NVal) :
    Option (NVal × NClo) :=
  match nbeWhnfFuel env sig fuel d ty with
  | some (.pi dom cod) => some (dom, cod)
  | _ => none

mutual
  /-- Fuel-bounded NbE conversion at binder depth `d` mirroring `daoli-wen-li/src/nbe.rs::conv_`:
      lazy δ on matching unfoldable constant heads, weak-head normalization, semantic universe
      level equality (`levelEqDec`), Π-η between `lam` and neutral values (soundness requires
      both sides to share a Π type at depth `d`, matching `nbe.rs` lines 499–508), and
      structural head/spine comparison. -/
  def nbeConvFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → Nat → NVal → NVal → Bool
    | 0, _, _, _ => false
    | fuel + 1, d, a, b =>
      let lazyDelta : Bool :=
        match a, b with
        | .neu (.const id₁ ls₁) s₁, .neu (.const id₂ ls₂) s₂ =>
          match natEqBool id₁ id₂ && natEqBool s₁.length s₂.length &&
              wallLeBool (sig.wallOf id₁) w &&
              natEqBool ls₁.length (sig.arity id₁) &&
              levelListEqDec ls₁ ls₂ with
          | true =>
            match sig.unfoldOf id₁ with
            | some _ => nbeSpinesConvFuel env sig w fuel d s₁ s₂
            | none => false
          | false => false
        | _, _ => false
      match lazyDelta with
      | true => true
      | false =>
        match nbeWhnfFuel env sig fuel d a, nbeWhnfFuel env sig fuel d b with
        | some aW, some bW =>
          match aW, bW with
          | .sort x, .sort y => levelEqDec x y
          | .pi d₁ c₁, .pi d₂ c₂ =>
            match nbeConvFuel env sig w fuel d d₁ d₂ with
            | false => false
            | true =>
              match nbeInstFuel fuel c₁ (nFresh d), nbeInstFuel fuel c₂ (nFresh d) with
              | some p, some q => nbeConvFuel env sig w fuel (d + 1) p q
              | _, _ => false
          | .lam d₁ c₁, .lam d₂ c₂ =>
            match nbeConvFuel env sig w fuel d d₁ d₂ with
            | false => false
            | true =>
              match nbeInstFuel fuel c₁ (nFresh d), nbeInstFuel fuel c₂ (nFresh d) with
              | some p, some q => nbeConvFuel env sig w fuel (d + 1) p q
              | _, _ => false
          | .lam _ c, .neu h sp =>
            match nbeInstFuel fuel c (nFresh d), nbeApplyFuel fuel (.neu h sp) (nFresh d) with
            | some p, some q => nbeConvFuel env sig w fuel (d + 1) p q
            | _, _ => false
          | .neu h sp, .lam _ c =>
            match nbeApplyFuel fuel (.neu h sp) (nFresh d), nbeInstFuel fuel c (nFresh d) with
            | some p, some q => nbeConvFuel env sig w fuel (d + 1) p q
            | _, _ => false
          | .neu h₁ s₁, .neu h₂ s₂ =>
            natEqBool s₁.length s₂.length &&
              nbeHeadConvFuel env sig w fuel d h₁ h₂ &&
              nbeSpinesConvFuel env sig w fuel d s₁ s₂
          | _, _ => false
        | _, _ => false

  def nbeHeadConvFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → Nat → NHead → NHead → Bool
    | 0, _, _, _ => false
    | _ + 1, _, .var l₁, .var l₂ => natEqBool l₁ l₂
    | _ + 1, _, .const id₁ ls₁, .const id₂ ls₂ =>
      natEqBool id₁ id₂ && wallLeBool (sig.wallOf id₁) w &&
        natEqBool ls₁.length (sig.arity id₁) && levelListEqDec ls₁ ls₂
    | _ + 1, _, .ind t₁ ls₁, .ind t₂ ls₂ =>
      natEqBool t₁ t₂ && levelListEqDec ls₁ ls₂
    | _ + 1, _, .ctor t₁ c₁ ls₁, .ctor t₂ c₂ ls₂ =>
      natEqBool t₁ t₂ && natEqBool c₁ c₂ && levelListEqDec ls₁ ls₂
    | _ + 1, _, .recTm t₁ ls₁, .recTm t₂ ls₂ =>
      natEqBool t₁ t₂ && levelListEqDec ls₁ ls₂
    | fuel + 1, d, .fix ty₁ b₁, .fix ty₂ b₂ =>
      match w.yun with
      | false => false
      | true =>
        match nbeConvFuel env sig w fuel d ty₁ ty₂ with
        | false => false
        | true =>
          match nbeInstFuel fuel b₁ (nFresh d), nbeInstFuel fuel b₂ (nFresh d) with
          | some p, some q => nbeConvFuel env sig w fuel (d + 1) p q
          | _, _ => false
    | _ + 1, _, _, _ => false

  def nbeSpinesConvFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → Nat → List NVal → List NVal → Bool
    | _, _, [], [] => true
    | 0, _, _, _ => false
    | fuel + 1, d, x :: xs, y :: ys =>
      nbeConvFuel env sig w fuel d x y && nbeSpinesConvFuel env sig w fuel d xs ys
    | _ + 1, _, _, _ => false
end

/-! ## 4. Bidirectional Type Checking Over NbE Value Contexts (`check.rs`) -/

/-- Value context mirroring `daoli-wen-li/src/check.rs::Ctx`:
    both values (`env`) and types (`tys`) live in the de Bruijn level domain, so a type read
    from `tys` is valid at any deeper binder without shifting. -/
structure NCtx where
  env : NEnv
  tys : NEnv
  depth : Nat

def NCtx.empty : NCtx := ⟨[], [], 0⟩

def NCtx.bind (cx : NCtx) (ty : NVal) : NCtx :=
  ⟨nFresh cx.depth :: cx.env, ty :: cx.tys, cx.depth + 1⟩

def NCtx.define (cx : NCtx) (ty v : NVal) : NCtx :=
  ⟨v :: cx.env, ty :: cx.tys, cx.depth + 1⟩

mutual
  /-- Fuel-bounded bidirectional type inference over NbE values mirroring
      `daoli-wen-li/src/check.rs::infer_`. -/
  def nbeInferFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → NCtx → DTm → Option NVal
    | 0, _, _ => none
    | _ + 1, cx, .var k => listGetOpt cx.tys k
    | _ + 1, _, .sort l => some (.sort (.succ l))
    | fuel + 1, _, .const id ls =>
      match sig.tyOf id with
      | none => none
      | some ty =>
        match natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w with
        | true => nbeEvalFuel fuel [] (instUnivTm (levelAt ls) ty)
        | false => none
    | fuel + 1, _, .ind tag lvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool lvls.length d.univParams with
        | true => nbeEvalFuel fuel [] (indArity d lvls)
        | false => none
    | fuel + 1, cx, .pi A B =>
      match nbeSortOfFuel env sig w fuel cx A with
      | none => none
      | some l₁ =>
        match nbeEvalFuel fuel cx.env A with
        | none => none
        | some dv =>
          match nbeSortOfFuel env sig w fuel (cx.bind dv) B with
          | none => none
          | some l₂ => some (.sort (.imax l₁ l₂))
    | fuel + 1, cx, .lam A body =>
      match nbeSortOfFuel env sig w fuel cx A with
      | none => none
      | some _ =>
        match nbeEvalFuel fuel cx.env A with
        | none => none
        | some dv =>
          let inner := cx.bind dv
          match nbeInferFuel env sig w fuel inner body with
          | none => none
          | some bt =>
            match quoteValFuel fuel inner.depth bt with
            | none => none
            | some qbt => some (.pi dv ⟨nFreshEnv cx.depth, qbt⟩)
    | fuel + 1, cx, .app fn arg =>
      match nbeInferFuel env sig w fuel cx fn with
      | none => none
      | some ft =>
        match nbeWhnfToPi env sig fuel cx.depth ft with
        | none => none
        | some (d, c) =>
          match nbeCheckFuel env sig w fuel cx arg d with
          | false => none
          | true =>
            match nbeEvalFuel fuel cx.env arg with
            | none => none
            | some av => nbeInstFuel fuel c av
    | fuel + 1, cx, .letBind ty val body =>
      match nbeSortOfFuel env sig w fuel cx ty with
      | none => none
      | some _ =>
        match nbeEvalFuel fuel cx.env ty with
        | none => none
        | some tv =>
          match nbeCheckFuel env sig w fuel cx val tv with
          | false => none
          | true =>
            match nbeEvalFuel fuel cx.env val with
            | none => none
            | some vv =>
              match nbeInferFuel env sig w fuel (cx.define tv vv) body with
              | none => none
              | some bt =>
                match quoteValFuel fuel (cx.depth + 1) bt with
                | none => none
                | some qbt => nbeEvalFuel fuel (vv :: cx.env) qbt
    | fuel + 1, cx, .fix ty body =>
      match w.yun with
      | false => none
      | true =>
        match nbeSortOfFuel env sig w fuel cx ty with
        | none => none
        | some _ =>
          match nbeEvalFuel fuel cx.env ty with
          | none => none
          | some tv =>
            match nbeCheckFuel env sig w fuel (cx.bind tv) body tv with
            | true => some tv
            | false => none
    | fuel + 1, _, .ctor tag ci lvls =>
      match env tag with
      | none => none
      | some d =>
        match getCtorDesc d.ctors ci with
        | none => none
        | some c =>
          match natEqBool lvls.length d.univParams with
          | true => nbeEvalFuel fuel [] (ctorType tag d c lvls)
          | false => none
    | fuel + 1, _, .recTm tag recLvls =>
      match env tag with
      | none => none
      | some d =>
        match natEqBool recLvls.length (recLevelArity d) with
        | true => nbeEvalFuel fuel [] (recType tag d recLvls)
        | false => none

  /-- Fuel-bounded sort inference mirroring `daoli-wen-li/src/check.rs::sort_of`. -/
  def nbeSortOfFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → NCtx → DTm → Option XingLevel
    | 0, _, _ => none
    | fuel + 1, cx, t =>
      match nbeInferFuel env sig w fuel cx t with
      | none => none
      | some ty =>
        match nbeWhnfFuel env sig fuel cx.depth ty with
        | some (.sort l) => some l
        | _ => none

  /-- Fuel-bounded bidirectional type checking over NbE values mirroring
      `daoli-wen-li/src/check.rs::check_`. -/
  def nbeCheckFuel (env : DescIndEnv) (sig : DSig) (w : WallMask) :
      Nat → NCtx → DTm → NVal → Bool
    | 0, _, _, _ => false
    | fuel + 1, cx, .lam A body, ty =>
      match nbeSortOfFuel env sig w fuel cx A with
      | none => false
      | some _ =>
        match nbeEvalFuel fuel cx.env A with
        | none => false
        | some dv =>
          match nbeWhnfToPi env sig fuel cx.depth ty with
          | none => false
          | some (d, c) =>
            match nbeConvFuel env sig w fuel cx.depth dv d with
            | false => false
            | true =>
              match nbeInstFuel fuel c (nFresh cx.depth) with
              | none => false
              | some cod => nbeCheckFuel env sig w fuel (cx.bind dv) body cod
    | fuel + 1, cx, .letBind ty val body, expected =>
      match nbeSortOfFuel env sig w fuel cx ty with
      | none => false
      | some _ =>
        match nbeEvalFuel fuel cx.env ty with
        | none => false
        | some tv =>
          match nbeCheckFuel env sig w fuel cx val tv with
          | false => false
          | true =>
            match nbeEvalFuel fuel cx.env val with
            | none => false
            | some vv => nbeCheckFuel env sig w fuel (cx.define tv vv) body expected
    | fuel + 1, cx, t, expected =>
      match nbeInferFuel env sig w fuel cx t with
      | none => false
      | some it => nbeConvFuel env sig w fuel cx.depth it expected
end

/-! ## 5. Unconditional Erased Conversion Soundness (`ErConv`) -/

private theorem erLevelEqRefl : ∀ t : ErTm, ErLevelEq t t
  | .var k => .var k
  | .sort l => .sort (levelEqRefl l)
  | .const id ls => .const id (levelListEqRefl ls)
  | .ind tag ls => .ind tag (levelListEqRefl ls)
  | .ctor tag ci ls => .ctor tag ci (levelListEqRefl ls)
  | .recTm tag ls => .recTm tag (levelListEqRefl ls)
  | .pi a b => .pi (erLevelEqRefl a) (erLevelEqRefl b)
  | .lam b => .lam (erLevelEqRefl b)
  | .app f a => .app (erLevelEqRefl f) (erLevelEqRefl a)
  | .letBind t v b => .letBind (erLevelEqRefl t) (erLevelEqRefl v) (erLevelEqRefl b)
  | .fix t b => .fix (erLevelEqRefl t) (erLevelEqRefl b)

private theorem erConvPi {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {a₁ a₂ b₁ b₂ : ErTm}
    (ha : ErConv env sig Γ a₁ a₂) (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.pi a₁ b₁) (.pi a₂ b₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ b, ErConv env sig Γ (.pi x b) (.pi y b) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro b; exact .refl _
    | step hs => intro b; exact .step (.pi hs (erParStepRefl _ b))
    | level hl => intro b; exact .level (.pi hl (erLevelEqRefl b))
    | symm _ ih => intro b; exact .symm (ih b)
    | trans _ _ ih1 ih2 => intro b; exact .trans (ih1 b) (ih2 b)
  have h2 : ∀ {x y : ErTm}, ErConv env sig (.bind :: Γ) x y → ∀ a, ErConv env sig Γ (.pi a x) (.pi a y) := by
    intro x y hxy
    induction hxy with
    | refl _ => intro a; exact .refl _
    | step hs => intro a; exact .step (.pi (erParStepRefl Γ a) hs)
    | level hl => intro a; exact .level (.pi (erLevelEqRefl a) hl)
    | symm _ ih => intro a; exact .symm (ih a)
    | trans _ _ ih1 ih2 => intro a; exact .trans (ih1 a) (ih2 a)
  exact .trans (h1 ha b₁) (h2 hb a₂)

private theorem erConvLam {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {b₁ b₂ : ErTm} (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.lam b₁) (.lam b₂) := by
  induction hb with
  | refl _ => exact .refl _
  | step hs => exact .step (.lam hs)
  | level hl => exact .level (.lam hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem erConvApp {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {f₁ f₂ a₁ a₂ : ErTm}
    (hf : ErConv env sig Γ f₁ f₂) (ha : ErConv env sig Γ a₁ a₂) :
    ErConv env sig Γ (.app f₁ a₁) (.app f₂ a₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ a, ErConv env sig Γ (.app x a) (.app y a) := by
    intro x y hxy; induction hxy with
    | refl _ => intro a; exact .refl _
    | step hs => intro a; exact .step (.app hs (erParStepRefl Γ a))
    | level hl => intro a; exact .level (.app hl (erLevelEqRefl a))
    | symm _ ih => intro a; exact .symm (ih a)
    | trans _ _ ih1 ih2 => intro a; exact .trans (ih1 a) (ih2 a)
  have h2 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ f, ErConv env sig Γ (.app f x) (.app f y) := by
    intro x y hxy; induction hxy with
    | refl _ => intro f; exact .refl _
    | step hs => intro f; exact .step (.app (erParStepRefl Γ f) hs)
    | level hl => intro f; exact .level (.app (erLevelEqRefl f) hl)
    | symm _ ih => intro f; exact .symm (ih f)
    | trans _ _ ih1 ih2 => intro f; exact .trans (ih1 f) (ih2 f)
  exact .trans (h1 hf a₁) (h2 ha f₂)

private theorem erConvFix {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {t₁ t₂ b₁ b₂ : ErTm}
    (ht : ErConv env sig Γ t₁ t₂) (hb : ErConv env sig (.bind :: Γ) b₁ b₂) :
    ErConv env sig Γ (.fix t₁ b₁) (.fix t₂ b₂) := by
  have h1 : ∀ {x y : ErTm}, ErConv env sig Γ x y → ∀ b, ErConv env sig Γ (.fix x b) (.fix y b) := by
    intro x y hxy; induction hxy with
    | refl _ => intro b; exact .refl _
    | step hs => intro b; exact .step (.fix hs (erParStepRefl _ b))
    | level hl => intro b; exact .level (.fix hl (erLevelEqRefl b))
    | symm _ ih => intro b; exact .symm (ih b)
    | trans _ _ ih1 ih2 => intro b; exact .trans (ih1 b) (ih2 b)
  have h2 : ∀ {x y : ErTm}, ErConv env sig (.bind :: Γ) x y → ∀ t, ErConv env sig Γ (.fix t x) (.fix t y) := by
    intro x y hxy; induction hxy with
    | refl _ => intro t; exact .refl _
    | step hs => intro t; exact .step (.fix (erParStepRefl Γ t) hs)
    | level hl => intro t; exact .level (.fix (erLevelEqRefl t) hl)
    | symm _ ih => intro t; exact .symm (ih t)
    | trans _ _ ih1 ih2 => intro t; exact .trans (ih1 t) (ih2 t)
  exact .trans (h1 ht b₁) (h2 hb t₂)

private theorem erConvFunEta {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {f g : ErTm}
    (h : ErConv env sig (.bind :: Γ) (.app (erShift 1 0 f) (.var 0)) (.app (erShift 1 0 g) (.var 0))) :
    ErConv env sig Γ f g :=
  .trans (.symm (.step (.eta (erParStepRefl Γ f))))
    (.trans (erConvLam h) (.step (.eta (erParStepRefl Γ g))))

private theorem erConvAppList {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {f₁ f₂ : ErTm} {sp₁ sp₂ : List ErTm},
      ErConv env sig Γ f₁ f₂ → ErConvList env sig Γ sp₁ sp₂ →
      ErConv env sig Γ (erAppList f₁ sp₁) (erAppList f₂ sp₂)
  | _, _, _, _, hf, .nil => hf
  | f₁, f₂, _, _, hf, .cons (x := x) (y := y) ha hs =>
    erConvAppList (f₁ := .app f₁ x) (f₂ := .app f₂ y) (erConvApp hf ha) hs

private theorem erConvListRefl {env : DescIndEnv} {sig : DSig} (Γ : List ErCtxEntry) :
    ∀ xs : List ErTm, ErConvList env sig Γ xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (erConvListRefl Γ xs)

private theorem erParStepListRefl {env : DescIndEnv} {sig : DSig} (Γ : List ErCtxEntry) :
    ∀ xs : List ErTm, ErParStepList env sig Γ xs xs
  | [] => .nil Γ
  | x :: xs => .cons (erParStepRefl Γ x) (erParStepListRefl Γ xs)

private theorem erConvAppListStep {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry}
    {f : ErTm} {sp : List ErTm} {g : ErTm}
    (h : ErConv env sig Γ f g) :
    ErConv env sig Γ (erAppList f sp) (erAppList g sp) :=
  erConvAppList h (erConvListRefl Γ sp)

private theorem erConvAppListAppend (fn : ErTm) :
    ∀ xs ys : List ErTm, erAppList fn (xs ++ ys) = erAppList (erAppList fn xs) ys
  | [], _ => rfl
  | x :: xs, ys => erConvAppListAppend (.app fn x) xs ys

private theorem eraseInstUnivTm (ls : List XingLevel) (t : DTm) :
    erase (instUnivTm (levelAt ls) t) = erInstUniv (levelAt ls) (erase t) :=
  eraseInstUniv (levelAt ls) t

private theorem erLevelEqShift (d : Nat) :
    ∀ (c : Nat) {a b : ErTm}, ErLevelEq a b → ErLevelEq (erShift d c a) (erShift d c b)
  | c, _, _, .var k => by
    show ErLevelEq (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
      (match natBle c k with | true => ErTm.var (k + d) | false => ErTm.var k)
    cases natBle c k <;> exact .var _
  | _, _, _, .sort hl => .sort hl
  | _, _, _, .const id hls => .const id hls
  | _, _, _, .ind tag hls => .ind tag hls
  | _, _, _, .ctor tag ci hls => .ctor tag ci hls
  | _, _, _, .recTm tag hls => .recTm tag hls
  | c, _, _, .pi ha hb => .pi (erLevelEqShift d c ha) (erLevelEqShift d (c + 1) hb)
  | c, _, _, .lam hb => .lam (erLevelEqShift d (c + 1) hb)
  | c, _, _, .app hf ha => .app (erLevelEqShift d c hf) (erLevelEqShift d c ha)
  | c, _, _, .letBind ht hv hb =>
    .letBind (erLevelEqShift d c ht) (erLevelEqShift d c hv) (erLevelEqShift d (c + 1) hb)
  | c, _, _, .fix ht hb => .fix (erLevelEqShift d c ht) (erLevelEqShift d (c + 1) hb)

private theorem erLevelEqSubst :
    ∀ (j : Nat) {s₁ s₂ a b : ErTm},
      ErLevelEq s₁ s₂ → ErLevelEq a b → ErLevelEq (erSubstAt j s₁ a) (erSubstAt j s₂ b)
  | j, s₁, s₂, _, _, hs, .var k => by
    show ErLevelEq
      (match natCmp k j with | .lt => .var k | .eq => s₁ | .gt => .var (k - 1))
      (match natCmp k j with | .lt => .var k | .eq => s₂ | .gt => .var (k - 1))
    cases natCmp k j with
    | lt => exact .var k
    | eq => exact hs
    | gt => exact .var (k - 1)
  | _, _, _, _, _, _, .sort hl => .sort hl
  | _, _, _, _, _, _, .const id hls => .const id hls
  | _, _, _, _, _, _, .ind tag hls => .ind tag hls
  | _, _, _, _, _, _, .ctor tag ci hls => .ctor tag ci hls
  | _, _, _, _, _, _, .recTm tag hls => .recTm tag hls
  | j, _, _, _, _, hs, .pi ha hb =>
    .pi (erLevelEqSubst j hs ha) (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .lam hb =>
    .lam (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .app hf ha =>
    .app (erLevelEqSubst j hs hf) (erLevelEqSubst j hs ha)
  | j, _, _, _, _, hs, .letBind ht hv hb =>
    .letBind (erLevelEqSubst j hs ht) (erLevelEqSubst j hs hv)
      (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)
  | j, _, _, _, _, hs, .fix ht hb =>
    .fix (erLevelEqSubst j hs ht) (erLevelEqSubst (j + 1) (erLevelEqShift 1 0 hs) hb)

private theorem erConvSubstTopArg {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List ErCtxEntry} {v₁ v₂ : ErTm} (hv : ErConv env sig Γ v₁ v₂) (b : ErTm) :
    ErConv env sig Γ (erSubstTop v₁ b) (erSubstTop v₂ b) := by
  induction hv with
  | refl _ => exact .refl _
  | step hs => exact .step (erParStepSubstTopBind hc he (erParStepRefl (.bind :: Γ) b) hs)
  | level hl => exact .level (erLevelEqSubst 0 hl (erLevelEqRefl b))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem denoteEnvCons {d : Nat} {v : NVal} {ρ : NEnv} {dv : DTm} {ss : List DTm}
    (hv : denoteVal d v = some dv) (hρ : denoteEnv d ρ = some ss) :
    denoteEnv d (v :: ρ) = some (dv :: ss) := by
  have hsp : denoteSpine d ρ = some ss := hρ
  rw [denoteEnv, denoteSpine, hv, hsp]

private theorem erConvDenoteEnvLift (d : Nat) (ρ : NEnv) (ss : List DTm) (body : DTm)
    (hρ : denoteEnv d ρ = some ss) :
    denoteEnv (d + 1) (nFresh d :: ρ) = some (.var 0 :: ss.map (shift 1 0)) ∧
    pSubst (envSub (.var 0 :: ss.map (shift 1 0))) body = pSubst (pLift (envSub ss)) body :=
  ⟨denoteEnvCons (denoteValFresh d) (denoteEnvShift d hρ),
   pSubstCong (envSubLiftFresh ss) body⟩

/-- Unconditional erased soundness for `nbeEvalFuel`, `nbeApplyFuel`, `nbeApplyAllFuel`, and
    `quoteValFuel`: every successful pure NbE step is sound into `XingDescTyping.ErConv` with no
    extra hypotheses (zero `TypedPiInj`, zero `IotaSubjectReduction`). -/
private structure ErSoundAt (env : DescIndEnv) (sig : DSig)
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) (fuel : Nat) : Prop where
  evalSound : ∀ Γ ρ ss t v,
    denoteEnv Γ.length ρ = some ss →
    nbeEvalFuel fuel ρ t = some v →
    ∃ dv, denoteVal Γ.length v = some dv ∧
      ErConv env sig (eraseCtx Γ) (erase (pSubst (envSub ss) t)) (erase dv)
  applySound : ∀ Γ f a df da r,
    denoteVal Γ.length f = some df →
    denoteVal Γ.length a = some da →
    nbeApplyFuel fuel f a = some r →
    ∃ dr, denoteVal Γ.length r = some dr ∧
      ErConv env sig (eraseCtx Γ) (erase (.app df da)) (erase dr)
  applyAllSound : ∀ Γ f sp df dsp r,
    denoteVal Γ.length f = some df →
    denoteSpine Γ.length sp = some dsp →
    nbeApplyAllFuel fuel f sp = some r →
    ∃ dr, denoteVal Γ.length r = some dr ∧
      ErConv env sig (eraseCtx Γ) (erase (appList df dsp)) (erase dr)
  quoteSound : ∀ Γ v dv q,
    denoteVal Γ.length v = some dv →
    quoteValFuel fuel Γ.length v = some q →
    ErConv env sig (eraseCtx Γ) (erase dv) (erase q)
  quoteHeadSound : ∀ Γ h dh q,
    denoteHead Γ.length h = some dh →
    quoteHeadFuel fuel Γ.length h = some q →
    ErConv env sig (eraseCtx Γ) (erase dh) (erase q)
  quoteSpineSound : ∀ Γ f sp df dsp q,
    denoteSpine Γ.length sp = some dsp →
    ErConv env sig (eraseCtx Γ) df (erase f) →
    quoteSpineFuel fuel Γ.length f sp = some q →
    ErConv env sig (eraseCtx Γ) (erAppList df (eraseList dsp)) (erase q)

private theorem erSoundAtZero (env : DescIndEnv) (sig : DSig)
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) : ErSoundAt env sig hc he 0 where
  evalSound := fun _ _ _ _ _ _ h => nomatch h
  applySound := fun _ _ _ _ _ _ _ _ h => nomatch h
  applyAllSound := fun _ f sp df dsp r hf hsp h => by
    cases sp with
    | nil =>
      cases Option.some.inj h; cases Option.some.inj hsp
      exact ⟨df, hf, .refl _⟩
    | cons _ _ => nomatch h
  quoteSound := fun _ _ _ _ _ h => nomatch h
  quoteHeadSound := fun _ _ _ _ _ h => nomatch h
  quoteSpineSound := fun _ f sp df dsp q hsp hf h => by
    cases sp with
    | nil =>
      cases Option.some.inj h; cases Option.some.inj hsp
      exact hf
    | cons _ _ => nomatch h

private theorem erSoundAtStep (env : DescIndEnv) (sig : DSig)
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) {fuel : Nat}
    (ih : ErSoundAt env sig hc he fuel) : ErSoundAt env sig hc he (fuel + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- evalSound
  · intro Γ ρ ss t v hρ heval
    cases t with
    | var k =>
      have ⟨dv, hdv, hss⟩ := denoteEnvGetOpt Γ.length hρ heval
      refine ⟨dv, hdv, ?_⟩
      change ErConv env sig (eraseCtx Γ) (erase (envSub ss k)) (erase dv)
      rw [envSubOfGetOpt hss]; exact .refl _
    | sort l => cases Option.some.inj heval; exact ⟨.sort l, rfl, .refl _⟩
    | const id ls => cases Option.some.inj heval; exact ⟨.const id ls, rfl, .refl _⟩
    | ind tag ls => cases Option.some.inj heval; exact ⟨.ind tag ls, rfl, .refl _⟩
    | ctor tag ci ls => cases Option.some.inj heval; exact ⟨.ctor tag ci ls, rfl, .refl _⟩
    | recTm tag ls => cases Option.some.inj heval; exact ⟨.recTm tag ls, rfl, .refl _⟩
    | pi A B =>
      unfold nbeEvalFuel at heval
      cases hA : nbeEvalFuel fuel ρ A with
      | none => rw [hA] at heval; cases heval
      | some vA =>
        rw [hA] at heval; cases Option.some.inj heval
        have ⟨dA, hdA, hEqA⟩ := ih.evalSound Γ ρ ss A vA hρ hA
        refine ⟨.pi dA (pSubst (pLift (envSub ss)) B), ?_, erConvPi hEqA (.refl _)⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        unfold denoteVal denoteClo; rw [hdA, hsp]
    | lam A body =>
      unfold nbeEvalFuel at heval
      cases hA : nbeEvalFuel fuel ρ A with
      | none => rw [hA] at heval; cases heval
      | some vA =>
        rw [hA] at heval; cases Option.some.inj heval
        have ⟨dA, hdA, _⟩ := ih.evalSound Γ ρ ss A vA hρ hA
        refine ⟨.lam dA (pSubst (pLift (envSub ss)) body), ?_, .refl _⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        unfold denoteVal denoteClo; rw [hdA, hsp]
    | app fn arg =>
      unfold nbeEvalFuel at heval
      cases hf : nbeEvalFuel fuel ρ fn with
      | none => rw [hf] at heval; cases heval
      | some vf =>
        cases ha : nbeEvalFuel fuel ρ arg with
        | none => rw [hf, ha] at heval; cases heval
        | some va =>
          rw [hf, ha] at heval; dsimp only at heval
          have ⟨df, hdf, hEqF⟩ := ih.evalSound Γ ρ ss fn vf hρ hf
          have ⟨da, hda, hEqA⟩ := ih.evalSound Γ ρ ss arg va hρ ha
          have ⟨dr, hdr, hEqR⟩ := ih.applySound Γ vf va df da v hdf hda heval
          refine ⟨dr, hdr, .trans (erConvApp hEqF hEqA) hEqR⟩
    | letBind ty val body =>
      unfold nbeEvalFuel at heval
      cases hv : nbeEvalFuel fuel ρ val with
      | none => rw [hv] at heval; cases heval
      | some vv =>
        rw [hv] at heval; dsimp only at heval
        have ⟨dv, hdv, hEqV⟩ := ih.evalSound Γ ρ ss val vv hρ hv
        have hρ' : denoteEnv Γ.length (vv :: ρ) = some (dv :: ss) := by
          exact denoteEnvCons hdv hρ
        have ⟨dr, hdr, hEqB⟩ := ih.evalSound Γ (vv :: ρ) (dv :: ss) body v hρ' heval
        have hSub : erSubstTop (erase dv) (erase (pSubst (pLift (envSub ss)) body)) =
            erase (pSubst (envSub (dv :: ss)) body) := by
          rw [← substTopPSubstLift dv ss body]
          exact (eraseSubstAt dv 0 (pSubst (pLift (envSub ss)) body)).symm
        have hZeta1 : ErConv env sig (eraseCtx Γ)
            (erase (.letBind (pSubst (envSub ss) ty) (pSubst (envSub ss) val)
              (pSubst (pLift (envSub ss)) body)))
            (erSubstTop (erase (pSubst (envSub ss) val))
              (erase (pSubst (pLift (envSub ss)) body))) :=
          .step (.zeta (erParStepRefl _ _) (erParStepRefl _ _))
        have hZeta2 := erConvSubstTopArg hc he hEqV (erase (pSubst (pLift (envSub ss)) body))
        rw [hSub] at hZeta2
        exact ⟨dr, hdr, .trans hZeta1 (.trans hZeta2 hEqB)⟩
    | fix ty body =>
      unfold nbeEvalFuel at heval
      cases ht : nbeEvalFuel fuel ρ ty with
      | none => rw [ht] at heval; cases heval
      | some vt =>
        rw [ht] at heval; cases Option.some.inj heval
        have ⟨dt, hdt, hEqT⟩ := ih.evalSound Γ ρ ss ty vt hρ ht
        refine ⟨.fix dt (pSubst (pLift (envSub ss)) body), ?_, erConvFix hEqT (.refl _)⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        change (match (match denoteVal Γ.length vt, (match denoteSpine Γ.length ρ with | some s => some (pSubst (pLift (envSub s)) body) | none => none) with | some A, some b => some (DTm.fix A b) | _, _ => none), some [] with | some h', some sp' => some (appList h' sp') | _, _ => none) = some _
        rw [hdt, hsp]; rfl
  -- applySound
  · intro Γ f a df da r hf ha happ
    cases f with
    | lam dom clo =>
      unfold nbeApplyFuel at happ
      unfold denoteVal at hf
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hf; cases hf
      | some dA =>
        cases hc : denoteClo Γ.length clo with
        | none => rw [hd, hc] at hf; cases hf
        | some db =>
          rw [hd, hc] at hf; cases Option.some.inj hf
          cases clo with
          | mk envC bodyC =>
            unfold denoteClo at hc
            cases hρ : denoteSpine Γ.length envC with
            | none => rw [hρ] at hc; cases hc
            | some ss =>
              rw [hρ] at hc; cases Option.some.inj hc
              have hρ' : denoteEnv Γ.length (a :: envC) = some (da :: ss) := by
                exact denoteEnvCons ha hρ
              have ⟨dr, hdr, hEqB⟩ := ih.evalSound Γ (a :: envC) (da :: ss) bodyC r hρ' happ
              have hBeta : ErConv env sig (eraseCtx Γ)
                  (erase (.app (.lam dA (pSubst (pLift (envSub ss)) bodyC)) da))
                  (erase (pSubst (envSub (da :: ss)) bodyC)) := by
                rw [← substTopPSubstLift da ss bodyC]
                change ErConv env sig (eraseCtx Γ)
                  (.app (.lam (erase (pSubst (pLift (envSub ss)) bodyC))) (erase da))
                  (erase (substAt 0 da (pSubst (pLift (envSub ss)) bodyC)))
                rw [eraseSubstAt da 0]
                exact .step (.beta (erParStepRefl _ _) (erParStepRefl _ _))
              exact ⟨dr, hdr, .trans hBeta hEqB⟩
    | neu h sp =>
      unfold nbeApplyFuel at happ; cases Option.some.inj happ
      unfold denoteVal at hf
      cases hh : denoteHead Γ.length h with
      | none => rw [hh] at hf; cases hf
      | some h' =>
        cases hs : denoteSpine Γ.length sp with
        | none => rw [hh, hs] at hf; cases hf
        | some sp' =>
          rw [hh, hs] at hf; cases Option.some.inj hf
          have hsp' : denoteSpine Γ.length (sp ++ [a]) = some (sp' ++ [da]) :=
            denoteSpineAppend Γ.length hs (denoteEnvCons ha rfl)
          refine ⟨.app (appList h' sp') da, ?_, .refl _⟩
          unfold denoteVal; rw [hh, hsp']; dsimp only; rw [appListAppend]; rfl
    | sort _ => nomatch happ
    | pi _ _ => nomatch happ
  -- applyAllSound
  · intro Γ f sp df dsp r hf hsp happ
    cases sp with
    | nil =>
      cases Option.some.inj happ; cases Option.some.inj hsp
      exact ⟨df, hf, .refl _⟩
    | cons a as =>
      unfold nbeApplyAllFuel at happ
      unfold denoteSpine at hsp
      cases ha : denoteVal Γ.length a with
      | none => rw [ha] at hsp; cases hsp
      | some da =>
        cases has : denoteSpine Γ.length as with
        | none => rw [ha, has] at hsp; cases hsp
        | some das =>
          rw [ha, has] at hsp; cases Option.some.inj hsp
          cases hf' : nbeApplyFuel fuel f a with
          | none => rw [hf'] at happ; cases happ
          | some f' =>
            rw [hf'] at happ; dsimp only at happ
            have ⟨df', hdf', hEq1⟩ := ih.applySound Γ f a df da f' hf ha hf'
            have ⟨dr, hdr, hEq2⟩ := ih.applyAllSound Γ f' as df' das r hdf' has happ
            refine ⟨dr, hdr, .trans ?_ hEq2⟩
            change ErConv env sig (eraseCtx Γ)
              (erase (appList (.app df da) das)) (erase (appList df' das))
            rw [eraseAppList, eraseAppList]
            exact erConvAppListStep hEq1
  -- quoteSound
  · intro Γ v dv q hv hq
    cases v with
    | sort l =>
      cases Option.some.inj hv; cases Option.some.inj hq; exact .refl _
    | pi dom cod =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hv; cases hv
      | some dA =>
        cases hc : denoteClo Γ.length cod with
        | none => rw [hd, hc] at hv; cases hv
        | some dB =>
          rw [hd, hc] at hv; cases Option.some.inj hv
          cases hqA : quoteValFuel fuel Γ.length dom with
          | none => rw [hqA] at hq; cases hq
          | some qA =>
            cases hb : nbeInstFuel fuel cod (nFresh Γ.length) with
            | none => rw [hqA, hb] at hq; cases hq
            | some b =>
              rw [hqA, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                have hEqA := ih.quoteSound Γ dom dA qA hd hqA
                cases cod with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have ⟨db, hdb, hEq1⟩ :=
                      ih.evalSound (.bind dA :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC b hρ' hb
                    rw [hSub] at hEq1
                    have hEq2 := ih.quoteSound (.bind dA :: Γ) b db qB hdb hqB
                    exact erConvPi hEqA (.trans hEq1 hEq2)
    | lam dom body =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hv; cases hv
      | some dA =>
        cases hc : denoteClo Γ.length body with
        | none => rw [hd, hc] at hv; cases hv
        | some dB =>
          rw [hd, hc] at hv; cases Option.some.inj hv
          cases hqA : quoteValFuel fuel Γ.length dom with
          | none => rw [hqA] at hq; cases hq
          | some qA =>
            cases hb : nbeInstFuel fuel body (nFresh Γ.length) with
            | none => rw [hqA, hb] at hq; cases hq
            | some b =>
              rw [hqA, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                cases body with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have ⟨db, hdb, hEq1⟩ :=
                      ih.evalSound (.bind dA :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC b hρ' hb
                    rw [hSub] at hEq1
                    have hEq2 := ih.quoteSound (.bind dA :: Γ) b db qB hdb hqB
                    exact erConvLam (.trans hEq1 hEq2)
    | neu h sp =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hh : denoteHead Γ.length h with
      | none => rw [hh] at hv; cases hv
      | some dh =>
        cases hs : denoteSpine Γ.length sp with
        | none => rw [hh, hs] at hv; cases hv
        | some dsp =>
          rw [hh, hs] at hv; cases Option.some.inj hv
          cases hqh : quoteHeadFuel fuel Γ.length h with
          | none => rw [hqh] at hq; cases hq
          | some qh =>
            rw [hqh] at hq; dsimp only at hq
            have hEqH := ih.quoteHeadSound Γ h dh qh hh hqh
            rw [eraseAppList]
            exact ih.quoteSpineSound Γ qh sp (erase dh) dsp q hs hEqH hq
  -- quoteHeadSound
  · intro Γ h dh q hh hq
    cases h with
    | var lvl =>
      unfold denoteHead at hh; unfold quoteHeadFuel at hq
      cases hb : natBlt lvl Γ.length with
      | false => rw [hb] at hh; cases hh
      | true => rw [hb] at hh hq; cases Option.some.inj hh; cases Option.some.inj hq; exact .refl _
    | const _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact .refl _
    | ind _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact .refl _
    | ctor _ _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact .refl _
    | recTm _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact .refl _
    | fix ty body =>
      unfold denoteHead at hh; unfold quoteHeadFuel at hq
      cases ht : denoteVal Γ.length ty with
      | none => rw [ht] at hh; cases hh
      | some dT =>
        cases hc : denoteClo Γ.length body with
        | none => rw [ht, hc] at hh; cases hh
        | some dB =>
          rw [ht, hc] at hh; cases Option.some.inj hh
          cases hqT : quoteValFuel fuel Γ.length ty with
          | none => rw [hqT] at hq; cases hq
          | some qT =>
            cases hb : nbeInstFuel fuel body (nFresh Γ.length) with
            | none => rw [hqT, hb] at hq; cases hq
            | some b =>
              rw [hqT, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                have hEqT := ih.quoteSound Γ ty dT qT ht hqT
                cases body with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have ⟨db, hdb, hEq1⟩ :=
                      ih.evalSound (.bind dT :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC b hρ' hb
                    rw [hSub] at hEq1
                    have hEq2 := ih.quoteSound (.bind dT :: Γ) b db qB hdb hqB
                    exact erConvFix hEqT (.trans hEq1 hEq2)
  -- quoteSpineSound
  · intro Γ f sp df dsp q hsp hf hq
    cases sp with
    | nil =>
      cases Option.some.inj hsp; cases Option.some.inj hq; exact hf
    | cons a as =>
      unfold denoteSpine at hsp; unfold quoteSpineFuel at hq
      cases ha : denoteVal Γ.length a with
      | none => rw [ha] at hsp; cases hsp
      | some da =>
        cases has : denoteSpine Γ.length as with
        | none => rw [ha, has] at hsp; cases hsp
        | some das =>
          rw [ha, has] at hsp; cases Option.some.inj hsp
          cases hqa : quoteValFuel fuel Γ.length a with
          | none => rw [hqa] at hq; cases hq
          | some qa =>
            rw [hqa] at hq; dsimp only at hq
            have hEqA := ih.quoteSound Γ a da qa ha hqa
            exact ih.quoteSpineSound Γ (.app f qa) as (.app df (erase da)) das q has
              (erConvApp hf hEqA) hq

private theorem erSoundAtAll (env : DescIndEnv) (sig : DSig)
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ fuel : Nat, ErSoundAt env sig hc he fuel
  | 0 => erSoundAtZero env sig hc he
  | fuel + 1 => erSoundAtStep env sig hc he (erSoundAtAll env sig hc he fuel)

/-- Unconditional erased soundness of `nbeEvalFuel` into `ErConv`. -/
theorem nbeEvalFuelSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {fuel : Nat} {ρ : NEnv} {ss : List DTm} {t : DTm} {v : NVal}
    (hρ : denoteEnv Γ.length ρ = some ss)
    (heval : nbeEvalFuel fuel ρ t = some v) :
    ∃ dv, denoteVal Γ.length v = some dv ∧
      ErConv env sig (eraseCtx Γ) (erase (pSubst (envSub ss) t)) (erase dv) :=
  (erSoundAtAll env sig hc he fuel).evalSound Γ ρ ss t v hρ heval

/-- Unconditional erased soundness of `nbeApplyFuel` into `ErConv`. -/
theorem nbeApplyFuelSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {fuel : Nat} {f a r : NVal} {df da : DTm}
    (hf : denoteVal Γ.length f = some df) (ha : denoteVal Γ.length a = some da)
    (happ : nbeApplyFuel fuel f a = some r) :
    ∃ dr, denoteVal Γ.length r = some dr ∧
      ErConv env sig (eraseCtx Γ) (erase (.app df da)) (erase dr) :=
  (erSoundAtAll env sig hc he fuel).applySound Γ f a df da r hf ha happ

/-- Unconditional erased soundness of `quoteValFuel` into `ErConv`. -/
theorem quoteValFuelSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {fuel : Nat} {v : NVal} {dv q : DTm}
    (hv : denoteVal Γ.length v = some dv)
    (hq : quoteValFuel fuel Γ.length v = some q) :
    ErConv env sig (eraseCtx Γ) (erase dv) (erase q) :=
  (erSoundAtAll env sig hc he fuel).quoteSound Γ v dv q hv hq

/-- Unconditional erased soundness of full NbE evaluation followed by readback into `ErConv`. -/
theorem nbeEvalQuoteSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {f₁ f₂ : Nat} {ρ : NEnv} {ss : List DTm} {t q : DTm} {v : NVal}
    (hρ : denoteEnv Γ.length ρ = some ss)
    (heval : nbeEvalFuel f₁ ρ t = some v)
    (hq : quoteValFuel f₂ Γ.length v = some q) :
    ErConv env sig (eraseCtx Γ) (erase (pSubst (envSub ss) t)) (erase q) :=
  let ⟨_, hdv, h1⟩ := nbeEvalFuelSoundErased hc he hρ heval
  .trans h1 (quoteValFuelSoundErased hc he hdv hq)

private theorem quoteListFuelSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {fuel : Nat} :
    ∀ {vs : List NVal} {dvs qvs : List DTm},
      denoteSpine Γ.length vs = some dvs →
      quoteListFuel fuel Γ.length vs = some qvs →
      ErConvList env sig (eraseCtx Γ) (eraseList dvs) (eraseList qvs)
  | [], _, _, hdv, hq => by
    cases Option.some.inj hdv; cases Option.some.inj hq; exact .nil
  | _ :: _, _, _, hdv, hq => by
    unfold denoteSpine at hdv; unfold quoteListFuel at hq
    cases hv : denoteVal Γ.length _ with
    | none => rw [hv] at hdv; cases hdv
    | some dv =>
      cases hvs : denoteSpine Γ.length _ with
      | none => rw [hv, hvs] at hdv; cases hdv
      | some dvs =>
        rw [hv, hvs] at hdv; cases Option.some.inj hdv
        cases hqt : quoteValFuel fuel Γ.length _ with
        | none => rw [hqt] at hq; cases hq
        | some qt =>
          cases hqts : quoteListFuel fuel Γ.length _ with
          | none => rw [hqt, hqts] at hq; cases hq
          | some qts =>
            rw [hqt, hqts] at hq; cases Option.some.inj hq
            exact .cons (quoteValFuelSoundErased hc he hv hqt)
              (quoteListFuelSoundErased hc he hvs hqts)

private theorem erConvListAppend {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List ErTm},
      ErConvList env sig Γ xs₁ xs₂ → ErConvList env sig Γ ys₁ ys₂ →
      ErConvList env sig Γ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons h hx, hy => .cons h (erConvListAppend hx hy)

private theorem erConvListTake {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ (n : Nat) {xs ys : List ErTm},
      ErConvList env sig Γ xs ys →
      ErConvList env sig Γ (listTake n xs) (listTake n ys)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h hx => .cons h (erConvListTake n hx)

private theorem erConvListDrop {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ (n : Nat) {xs ys : List ErTm},
      ErConvList env sig Γ xs ys →
      ErConvList env sig Γ (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hx => erConvListDrop n hx

private theorem erConvListGet {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm} (k : Nat),
      ErConvList env sig Γ xs ys →
      ErConv env sig Γ (erGetTmOrSort0 xs k) (erGetTmOrSort0 ys k)
  | _, _, _, .nil => .refl _
  | _, _, 0, .cons h _ => h
  | _, _, k + 1, .cons _ hx => erConvListGet k hx

private theorem erConvListLen {env : DescIndEnv} {sig : DSig} {Γ : List ErCtxEntry} :
    ∀ {xs ys : List ErTm}, ErConvList env sig Γ xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ hx => congrArg Nat.succ (erConvListLen hx)

/-- One-step ι-reduction in `ErConv` using reflexive `ErParStep` premises. -/
private theorem erParStepIotaRefl {env : DescIndEnv} {sig : DSig}
    {Γ : List ErCtxEntry} {tag ci : Nat} {d : IndDesc} {c : CtorDesc}
    {recLvls clvls : List XingLevel}
    {params minors indices cparams fields : List ErTm}
    {motive : ErTm}
    (hd : env tag = some d) (hgc : getCtorDesc d.ctors ci = some c)
    (hpLen : params.length = d.params.length)
    (hmLen : minors.length = d.ctors.length)
    (hiLen : indices.length = d.indices.length)
    (hcpLen : cparams.length = d.params.length)
    (hfLen : fields.length = c.fields.length) :
    ErConv env sig Γ
      (erAppList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++ indices ++
          [erAppList (.ctor tag ci clvls) (cparams ++ fields)]))
      (erIotaRhs tag ci d c recLvls params motive minors fields) :=
  .step (.iota tag ci d c recLvls clvls hd hgc hpLen hmLen hiLen hcpLen hfLen
    (erParStepListRefl Γ params) (erParStepRefl Γ motive)
    (erParStepListRefl Γ minors) (erParStepListRefl Γ fields))

private theorem listTakeAppendExact {α : Type} :
    ∀ (xs ys : List α), listTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (listTakeAppendExact xs ys)

private theorem listDropAppendExact :
    ∀ (xs ys : List DTm), listDropDTm xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => listDropAppendExact xs ys

private def splitListAt {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs =>
    let (a, b) := splitListAt n xs
    (x :: a, b)

private theorem splitListAtSpec {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length →
      xs = (splitListAt n xs).1 ++ (splitListAt n xs).2 ∧ (splitListAt n xs).1.length = n
  | 0, _, _ => ⟨rfl, rfl⟩
  | _ + 1, [], hn => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, x :: xs, hn =>
    let ⟨hEq, hLa⟩ := splitListAtSpec n xs (Nat.le_of_succ_le_succ hn)
    ⟨congrArg (List.cons x) hEq, congrArg Nat.succ hLa⟩

private theorem erConvSpineDecomp {α : Type} :
    ∀ (sp : List α) (P C M : Nat),
      sp.length = P + 1 + C + M + 1 →
      ∃ params motive minors idxs major,
        sp = params ++ [motive] ++ minors ++ idxs ++ [major] ∧
        params.length = P ∧ minors.length = C ∧ idxs.length = M := by
  intro sp P C M hlen
  have listLenAppLocal : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length := by
    intro xs ys
    induction xs with
    | nil => change ys.length = 0 + ys.length; rw [Nat.zero_add]
    | cons _ _ ih =>
      change (_ ++ ys).length + 1 = (_ + 1) + ys.length
      rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, Nat.add_assoc]
  have hP : P ≤ sp.length := by
    rw [hlen]
    exact Nat.le_trans (Nat.le_add_right P 1)
      (Nat.le_trans (Nat.le_add_right _ C)
        (Nat.le_trans (Nat.le_add_right _ M) (Nat.le_add_right _ 1)))
  have ⟨h1, hLP⟩ := splitListAtSpec P sp hP
  have hR1 : (splitListAt P sp).2.length = (C + M + 1).succ := by
    have hsum : ((splitListAt P sp).1 ++ (splitListAt P sp).2).length = P + (C + M + 1).succ := by
      have h0 : ((splitListAt P sp).1 ++ (splitListAt P sp).2).length = P + 1 + C + M + 1 := h1 ▸ hlen
      rw [show P + 1 + C + M + 1 = P + (C + M + 1).succ by
        change P + 1 + C + M + 1 = P + (C + M + 1 + 1)
        rw [Nat.add_assoc P 1 C, Nat.add_comm 1 C, ← Nat.add_assoc P C 1,
            Nat.add_right_comm (P + C) 1 M, Nat.add_assoc P C M,
            Nat.add_assoc P (C + M) 1, Nat.add_assoc P (C + M + 1) 1]] at h0
      exact h0
    rw [listLenAppLocal, hLP] at hsum
    exact natAddLeftCancelLocal hsum
  cases hr1 : (splitListAt P sp).2 with
  | nil =>
    rw [hr1] at hR1
    exact False.elim (Nat.noConfusion hR1)
  | cons motive r2 =>
    rw [hr1] at h1 hR1
    have hR2 : r2.length = C + M + 1 := Nat.succ.inj hR1
    have ⟨h2, hLC⟩ := splitListAtSpec C r2 (by
      rw [hR2]; exact Nat.le_trans (Nat.le_add_right C M) (Nat.le_add_right _ 1))
    have hR3 : (splitListAt C r2).2.length = M.succ := by
      have hsum : ((splitListAt C r2).1 ++ (splitListAt C r2).2).length = C + M.succ := h2 ▸ hR2
      rw [listLenAppLocal, hLC] at hsum
      exact natAddLeftCancelLocal hsum
    have ⟨h3, hLM⟩ := splitListAtSpec M (splitListAt C r2).2 (by rw [hR3]; exact Nat.le_add_right M 1)
    have hR4 : (splitListAt M (splitListAt C r2).2).2.length = Nat.succ 0 := by
      have hsum : ((splitListAt M (splitListAt C r2).2).1 ++ (splitListAt M (splitListAt C r2).2).2).length = M + Nat.succ 0 :=
        h3 ▸ hR3
      rw [listLenAppLocal, hLM] at hsum
      exact natAddLeftCancelLocal hsum
    cases hr4 : (splitListAt M (splitListAt C r2).2).2 with
    | nil =>
      rw [hr4] at hR4
      exact False.elim (Nat.noConfusion hR4)
    | cons major r5 =>
      cases r5 with
      | nil =>
        rw [hr4] at h3
        refine ⟨(splitListAt P sp).1, motive, (splitListAt C r2).1,
          (splitListAt M (splitListAt C r2).2).1, major, ?_, hLP, hLC, hLM⟩
        rw [listAppendAssocLocal, listAppendAssocLocal, listAppendAssocLocal]
        rw [h3] at h2; rw [h2] at h1; exact h1
      | cons _ _ =>
        rw [hr4] at hR4
        exact False.elim (Nat.noConfusion (Nat.succ.inj hR4))

private theorem listLengthDropDTm {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, _ => rfl
  | _ + 1, [] => (Nat.zero_sub _).symm
  | n + 1, _ :: xs => by
    change (xs.drop n).length = (xs.length + 1) - (n + 1)
    rw [Nat.succ_sub_succ]; exact listLengthDropDTm n xs

/-- Unconditional erased soundness of `nbeWhnfFuel` into `ErConv`. -/
private theorem isClosedAtAppList (bound : Nat) :
    ∀ {f : DTm} {sp : List DTm},
      isClosedAt bound f = true → isClosedAtList bound sp = true →
      isClosedAt bound (appList f sp) = true
  | _, [], hf, _ => hf
  | f, a :: as, hf, hsp =>
    have ⟨ha, has⟩ := boolAndTrue hsp
    isClosedAtAppList bound (f := .app f a) (by change (isClosedAt bound f && isClosedAt bound a) = true; rw [hf, ha]; rfl) has

private theorem isClosedAtMkLams :
    ∀ {ds : List DTm} {body : DTm} {bound : Nat},
      isClosedAtList bound ds = true → isClosedAt (bound + ds.length) body = true →
      isClosedAt bound (mkLams ds body) = true
  | [], _, _, _, hb => hb
  | d :: ds, body, bound, hds, hb => by
    have ⟨hd, hrest⟩ := boolAndTrue hds
    change (isClosedAt bound d && isClosedAt (bound + 1) (mkLams ds body)) = true
    have hrest' : isClosedAtList (bound + 1) ds = true :=
      isClosedAtMonoList (b₁ := bound) (b₂ := bound + 1) (Nat.le_succ bound) ds hrest
    have hb' : isClosedAt ((bound + 1) + ds.length) body = true := by
      have hidx : (bound + 1) + ds.length = bound + (ds.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 ds.length]
      rw [hidx]; exact hb
    exact boolAndIntro hd (isClosedAtMkLams hrest' hb')

private theorem isClosedAtParamVars :
    ∀ (n offset bound : Nat), offset + n ≤ bound → isClosedAtList bound (paramVars n offset) = true
  | 0, _, _, _ => rfl
  | n + 1, offset, bound, hle => by
    change (natBlt (offset + n) bound && isClosedAtList bound (paramVars n offset)) = true
    exact boolAndIntro
      (natBltOfLt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (offset + n)) hle))
      (isClosedAtParamVars n offset bound (Nat.le_trans (Nat.le_succ (offset + n)) hle))

private theorem isClosedAtAppend {bound : Nat} :
    ∀ {xs ys : List DTm},
      isClosedAtList bound xs = true → isClosedAtList bound ys = true →
      isClosedAtList bound (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: _, _, hx, hy =>
    have ⟨h1, h2⟩ := boolAndTrue hx
    boolAndIntro h1 (isClosedAtAppend h2 hy)

private theorem isClosedAtGetTmOrSort0 {bound : Nat} :
    ∀ {xs : List DTm} (k : Nat), isClosedAtList bound xs = true → isClosedAt bound (getTmOrSort0 xs k) = true
  | [], _, _ => rfl
  | _ :: _, 0, hx => (boolAndTrue hx).1
  | _ :: _, k + 1, hx => isClosedAtGetTmOrSort0 k (boolAndTrue hx).2

private theorem isClosedAtTake {bound : Nat} :
    ∀ (n : Nat) {xs : List DTm}, isClosedAtList bound xs = true → isClosedAtList bound (listTake n xs) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, _ :: _, hx =>
    have ⟨h1, h2⟩ := boolAndTrue hx
    boolAndIntro h1 (isClosedAtTake n h2)

private theorem isClosedAtShiftCut :
    ∀ {b : Nat} (cut d : Nat) {t : DTm},
      isClosedAt b t = true → isClosedAt (b + d) (shift d cut t) = true
  | b, cut, d, .var k, ht => by
    have hk := natBltTrueLt ht
    show isClosedAt (b + d) (match natBle cut k with | true => .var (k + d) | false => .var k) = true
    cases hble : natBle cut k with
    | true => exact natBltOfLt (Nat.add_lt_add_right hk d)
    | false => exact natBltOfLt (Nat.lt_of_lt_of_le hk (Nat.le_add_right b d))
  | _, _, _, .sort _, _ => rfl
  | _, _, _, .const _ _, _ => rfl
  | _, _, _, .ind _ _, _ => rfl
  | _, _, _, .ctor _ _ _, _ => rfl
  | _, _, _, .recTm _ _, _ => rfl
  | b, cut, d, .pi A B, ht => by
    have ⟨hA, hB⟩ := boolAndTrue ht
    have hB' := isClosedAtShiftCut (cut + 1) d hB
    have hidx : b + 1 + d = b + d + 1 := Nat.add_right_comm b 1 d
    rw [hidx] at hB'
    exact boolAndIntro (isClosedAtShiftCut cut d hA) hB'
  | b, cut, d, .lam A B, ht => by
    have ⟨hA, hB⟩ := boolAndTrue ht
    have hB' := isClosedAtShiftCut (cut + 1) d hB
    have hidx : b + 1 + d = b + d + 1 := Nat.add_right_comm b 1 d
    rw [hidx] at hB'
    exact boolAndIntro (isClosedAtShiftCut cut d hA) hB'
  | _, cut, d, .app F A, ht => by
    have ⟨hF, hA⟩ := boolAndTrue ht
    exact boolAndIntro (isClosedAtShiftCut cut d hF) (isClosedAtShiftCut cut d hA)
  | b, cut, d, .letBind Ty V B, ht => by
    have ⟨h12, hB⟩ := boolAndTrue ht
    have ⟨hTy, hV⟩ := boolAndTrue h12
    have hB' := isClosedAtShiftCut (cut + 1) d hB
    have hidx : b + 1 + d = b + d + 1 := Nat.add_right_comm b 1 d
    rw [hidx] at hB'
    exact boolAndIntro (boolAndIntro (isClosedAtShiftCut cut d hTy) (isClosedAtShiftCut cut d hV)) hB'
  | b, cut, d, .fix Ty B, ht => by
    have ⟨hTy, hB⟩ := boolAndTrue ht
    have hB' := isClosedAtShiftCut (cut + 1) d hB
    have hidx : b + 1 + d = b + d + 1 := Nat.add_right_comm b 1 d
    rw [hidx] at hB'
    exact boolAndIntro (isClosedAtShiftCut cut d hTy) hB'

private theorem isClosedAtShiftList0 :
    ∀ {b : Nat} (d : Nat) {ts : List DTm},
      isClosedAtList b ts = true → isClosedAtList (b + d) (shiftList d 0 ts) = true
  | _, _, [], _ => rfl
  | _, d, _ :: _, hts =>
    have ⟨h1, h2⟩ := boolAndTrue hts
    boolAndIntro (isClosedAtShiftCut 0 d h1) (isClosedAtShiftList0 d h2)

private theorem isClosedAtSubstAt :
    ∀ {j b : Nat} {s u : DTm},
      isClosedAt (b + 1) u = true → isClosedAt b s = true → j ≤ b →
      isClosedAt b (substAt j s u) = true
  | j, b, s, .var k, hu, hs, hj => by
    have hk : k < b + 1 := natBltTrueLt hu
    show isClosedAt b (match natCmp k j with | .lt => .var k | .eq => s | .gt => .var (k - 1)) = true
    cases hcmp : natCmp k j with
    | lt => exact natBltOfLt (Nat.lt_of_lt_of_le (natCmpLtSpec hcmp) hj)
    | eq => exact hs
    | gt =>
      have hgt : j < k := natCmpGtSpec hcmp
      cases k with
      | zero => exact absurd hgt (Nat.not_lt_zero _)
      | succ k' => exact natBltOfLt (Nat.lt_of_succ_lt_succ hk)
  | _, _, _, .sort _, _, _, _ => rfl
  | _, _, _, .const _ _, _, _, _ => rfl
  | _, _, _, .ind _ _, _, _, _ => rfl
  | _, _, _, .ctor _ _ _, _, _, _ => rfl
  | _, _, _, .recTm _ _, _, _, _ => rfl
  | j, b, s, .pi A B, hu, hs, hj => by
    have ⟨hA, hB⟩ := boolAndTrue hu
    exact boolAndIntro (isClosedAtSubstAt hA hs hj)
      (isClosedAtSubstAt hB (isClosedAtShiftCut 0 1 hs) (Nat.succ_le_succ hj))
  | j, b, s, .lam A B, hu, hs, hj => by
    have ⟨hA, hB⟩ := boolAndTrue hu
    exact boolAndIntro (isClosedAtSubstAt hA hs hj)
      (isClosedAtSubstAt hB (isClosedAtShiftCut 0 1 hs) (Nat.succ_le_succ hj))
  | j, b, s, .app F A, hu, hs, hj => by
    have ⟨hF, hA⟩ := boolAndTrue hu
    exact boolAndIntro (isClosedAtSubstAt hF hs hj) (isClosedAtSubstAt hA hs hj)
  | j, b, s, .letBind Ty V B, hu, hs, hj => by
    have ⟨h12, hB⟩ := boolAndTrue hu
    have ⟨hTy, hV⟩ := boolAndTrue h12
    exact boolAndIntro (boolAndIntro (isClosedAtSubstAt hTy hs hj) (isClosedAtSubstAt hV hs hj))
      (isClosedAtSubstAt hB (isClosedAtShiftCut 0 1 hs) (Nat.succ_le_succ hj))
  | j, b, s, .fix Ty B, hu, hs, hj => by
    have ⟨hTy, hB⟩ := boolAndTrue hu
    exact boolAndIntro (isClosedAtSubstAt hTy hs hj)
      (isClosedAtSubstAt hB (isClosedAtShiftCut 0 1 hs) (Nat.succ_le_succ hj))

private theorem isClosedAtSubstArgs {bound : Nat} :
    ∀ {args : List DTm} {c : Nat} {t : DTm},
      isClosedAtList bound args = true →
      isClosedAt (bound + c + args.length) t = true →
      isClosedAt (bound + c) (substArgs c args t) = true
  | [], _, _, _, ht => ht
  | a :: as, c, t, hargs, ht => by
    have ⟨ha, has⟩ := boolAndTrue hargs
    have hsh : isClosedAt (bound + c + as.length) (shift (c + as.length) 0 a) = true := by
      have h1 := isClosedAtShiftCut 0 (c + as.length) ha
      have hidx : bound + (c + as.length) = bound + c + as.length := (Nat.add_assoc bound c as.length).symm
      rw [hidx] at h1; exact h1
    have ht1 : isClosedAt (bound + c + as.length)
        (substAt (c + as.length) (shift (c + as.length) 0 a) t) = true :=
      isClosedAtSubstAt (by
        have hidx : bound + c + (as.length + 1) = (bound + c + as.length) + 1 := (Nat.add_assoc (bound + c) as.length 1).symm
        exact hidx ▸ ht) hsh (Nat.add_le_add_right (Nat.le_add_left c bound) as.length)
    exact isClosedAtSubstArgs (args := as) (c := c) has ht1

private theorem isClosedAtInstUnivList (sub : Nat → XingLevel) :
    ∀ {bound : Nat} {ts : List DTm},
      isClosedAtList bound ts = true → isClosedAtList bound (instUnivList sub ts) = true
  | _, [], _ => rfl
  | _, t :: _, hts =>
    have ⟨h1, h2⟩ := boolAndTrue hts
    boolAndIntro (instUnivClosed sub _ t h1) (isClosedAtInstUnivList sub h2)

private theorem ctorsDescWfGet {tag ub P M : Nat} :
    ∀ {cs : List CtorDesc} {ci : Nat} {c : CtorDesc},
      ctorsDescWfBool tag ub P M cs = true →
      getCtorDesc cs ci = some c →
      ctorDescWfBool tag ub P M c = true
  | [], _, _, _, h => nomatch h
  | c0 :: _, 0, _, hwf, h => by cases Option.some.inj h; exact (boolAndTrue hwf).1
  | _ :: cs, ci + 1, _, hwf, h => ctorsDescWfGet (boolAndTrue hwf).2 h

private def isClosedAtTel : Nat → List DTm → Bool
  | _, [] => true
  | bound, d :: ds => isClosedAt bound d && isClosedAtTel (bound + 1) ds

private theorem isClosedAtMkLamsTel :
    ∀ {ds : List DTm} {body : DTm} {bound : Nat},
      isClosedAtTel bound ds = true → isClosedAt (bound + ds.length) body = true →
      isClosedAt bound (mkLams ds body) = true
  | [], _, _, _, hb => hb
  | d :: ds, body, bound, hds, hb => by
    have ⟨hd, hrest⟩ := boolAndTrue hds
    have hb' : isClosedAt ((bound + 1) + ds.length) body = true := by
      have hidx : (bound + 1) + ds.length = bound + (ds.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 ds.length]
      rw [hidx]; exact hb
    exact boolAndIntro hd (isClosedAtMkLamsTel hrest hb')

private theorem isClosedAtBuildIhs {bound tag : Nat} {indD : IndDesc}
    (hwf : IndDescWf tag indD) (lvls : List XingLevel)
    {recPrefix : DTm} {params fields : List DTm}
    (hrec : isClosedAt bound recPrefix = true)
    (hp : isClosedAtList bound params = true)
    (hf : isClosedAtList bound fields = true)
    (hplen : params.length = indD.params.length) :
    ∀ (j : Nat) (fs : List DescField),
      j + fs.length ≤ fields.length →
      descFieldsWfBool tag indD.univParams indD.indices.length (indD.params.length + j) fs = true →
      isClosedAtList bound (buildIhs lvls recPrefix params fields j fs) = true
  | _, [], _, _ => rfl
  | j, .plain _ _ :: fs, hj, hfWf => by
    have ⟨_, hrest⟩ := boolAndTrue hfWf
    have hidx : indD.params.length + j + 1 = indD.params.length + (j + 1) := Nat.add_assoc indD.params.length j 1
    have hj' : j + 1 + fs.length ≤ fields.length := by
      have : j + (fs.length + 1) = j + 1 + fs.length := by rw [Nat.add_assoc, Nat.add_comm fs.length 1]
      exact this ▸ hj
    exact isClosedAtBuildIhs hwf lvls hrec hp hf hplen (j + 1) fs hj' (hidx ▸ hrest)
  | j, .recField binders retIndices :: fs, hj, hfWf => by
    have ⟨hfb, hrest⟩ := boolAndTrue hfWf
    have ⟨h1234, _⟩ := boolAndTrue hfb
    have ⟨h123, _⟩ := boolAndTrue h1234
    have ⟨h12, hriCl0⟩ := boolAndTrue h123
    have ⟨hbt, _⟩ := boolAndTrue h12
    have hprefix : isClosedAtList bound (params ++ listTake j fields) = true :=
      isClosedAtAppend hp (isClosedAtTake j hf)
    have hjLe : j ≤ fields.length :=
      Nat.le_trans (Nat.le_add_right j (DescField.recField binders retIndices :: fs).length) hj
    have hprefLen : (params ++ listTake j fields).length = indD.params.length + j := by
      rw [listLengthAppend, hplen, listTakeLenLe j fields hjLe]
    have hbtCl : isClosedAtTel bound
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst))) = true := by
      have htel : ∀ (d0 c : Nat) (bs : List (DTm × XingLevel)),
          telWfBool tag indD.univParams (d0 + c) bs = true →
          d0 = (params ++ listTake j fields).length →
          isClosedAtTel (bound + c)
            (substArgsTel c (params ++ listTake j fields) (instUnivList (levelAt lvls) (bs.map Prod.fst))) = true := by
        intro d0 c bs
        induction bs generalizing c with
        | nil => intro _ _; rfl
        | cons b bs ih =>
          intro htb hd0
          have ⟨hb1, hbs⟩ := boolAndTrue htb
          have ⟨hb2, _⟩ := boolAndTrue hb1
          have ⟨hb3, _⟩ := boolAndTrue hb2
          have ⟨hbw, _⟩ := boolAndTrue hb3
          have h1 := isClosedAtSubstArgs (bound := bound) (args := params ++ listTake j fields)
            (c := c) (t := instUnivTm (levelAt lvls) b.1) hprefix
            (isClosedAtMono (b₁ := d0 + c) (b₂ := bound + c + (params ++ listTake j fields).length)
              (by
                rw [hd0, Nat.add_comm ((params ++ listTake j fields).length) c]
                exact Nat.add_le_add_right (Nat.le_add_left c bound) _)
              (instUnivTm (levelAt lvls) b.1) (instUnivClosed (levelAt lvls) _ b.1 hbw))
          have h2 := ih (c + 1) (by
            have hidx : d0 + (c + 1) = d0 + c + 1 := (Nat.add_assoc d0 c 1).symm
            rw [hidx]; exact hbs) hd0
          have hidx2 : bound + (c + 1) = bound + c + 1 := (Nat.add_assoc bound c 1).symm
          rw [hidx2] at h2
          exact boolAndIntro h1 h2
      have := htel (indD.params.length + j) 0 binders (by rw [Nat.add_zero]; exact hbt) hprefLen.symm
      exact this
    have hriCl : isClosedAtList (bound + binders.length)
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields))) = true := by
      have hinst := isClosedAtInstUnivList (levelAt lvls) hriCl0
      clear hrest hbt hbtCl h123 h1234 hfb h12
      generalize instUnivList (levelAt lvls) retIndices = rs at hinst ⊢
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        have ⟨hr, hrs⟩ := boolAndTrue hinst
        exact boolAndIntro
          (isClosedAtSubstArgs (bound := bound) (args := params ++ listTake j fields)
            (c := binders.length) (t := r) hprefix
            (isClosedAtMono (b₁ := indD.params.length + j + binders.length)
              (b₂ := bound + binders.length + (params ++ listTake j fields).length)
              (by
                rw [hprefLen, Nat.add_comm (indD.params.length + j) binders.length]
                exact Nat.add_le_add_right (Nat.le_add_left binders.length bound) _) r hr))
          (ih hrs)
    have hbtLen : (substArgsTel 0 (params ++ listTake j fields)
        (instUnivList (levelAt lvls) (binders.map Prod.fst))).length = binders.length := by
      have h1 : ∀ c (args : List DTm) (ts : List DTm), (substArgsTel c args ts).length = ts.length := by
        intro c args ts; induction ts generalizing c with
        | nil => rfl
        | cons _ _ ih => exact congrArg Nat.succ (ih (c + 1))
      rw [h1, instUnivListLen, listMapLen]
    have hih : isClosedAt bound (mkIhValue recPrefix (getTmOrSort0 fields j)
        (substArgsTel 0 (params ++ listTake j fields) (instUnivList (levelAt lvls) (binders.map Prod.fst)))
        ((instUnivList (levelAt lvls) retIndices).map (substArgs binders.length (params ++ listTake j fields)))) = true := by
      unfold mkIhValue
      refine isClosedAtMkLamsTel hbtCl ?_
      rw [hbtLen]
      refine isClosedAtAppList (bound + binders.length) (isClosedAtShiftCut 0 binders.length hrec) ?_
      refine isClosedAtAppend hriCl ?_
      change (isClosedAt (bound + binders.length) _ && true) = true
      rw [isClosedAtAppList (bound + binders.length)
        (isClosedAtShiftCut 0 binders.length (isClosedAtGetTmOrSort0 j hf))
        (isClosedAtParamVars binders.length 0 (bound + binders.length)
          (by rw [Nat.zero_add]; exact Nat.le_add_left binders.length bound))]
      rfl
    change (isClosedAt bound _ && isClosedAtList bound _) = true
    have hidx : indD.params.length + j + 1 = indD.params.length + (j + 1) := Nat.add_assoc indD.params.length j 1
    have hj' : j + 1 + fs.length ≤ fields.length := by
      have : j + (fs.length + 1) = j + 1 + fs.length := by rw [Nat.add_assoc, Nat.add_comm fs.length 1]
      exact this ▸ hj
    rw [hih, isClosedAtBuildIhs hwf lvls hrec hp hf hplen (j + 1) fs hj' (hidx ▸ hrest)]
    rfl

private theorem iotaRhsClosedAt {bound tag ci : Nat} {indD : IndDesc} {c : CtorDesc}
    {recLvls : List XingLevel} {params minors fields : List DTm} {motive : DTm}
    (hwf : IndDescWf tag indD) (hgc : getCtorDesc indD.ctors ci = some c)
    (hp : isClosedAtList bound params = true)
    (hm : isClosedAt bound motive = true)
    (hmin : isClosedAtList bound minors = true)
    (hf : isClosedAtList bound fields = true)
    (hplen : params.length = indD.params.length)
    (_hmlen : minors.length = indD.ctors.length)
    (hflen : fields.length = c.fields.length) :
    isClosedAt bound (iotaRhs tag ci indD c recLvls params motive minors fields) = true := by
  unfold iotaRhs
  have hrec : isClosedAt bound (appList (.recTm tag recLvls) (params ++ [motive] ++ minors)) = true :=
    isClosedAtAppList bound (f := .recTm tag recLvls) rfl
      (isClosedAtAppend (isClosedAtAppend hp (by
        change (isClosedAt bound motive && true) = true; rw [hm]; rfl)) hmin)
  have hcWf := ctorsDescWfGet hwf.ctorsWf hgc
  unfold ctorDescWfBool at hcWf
  have ⟨h1, _⟩ := boolAndTrue hcWf
  have ⟨h2, _⟩ := boolAndTrue h1
  have ⟨h3, _⟩ := boolAndTrue h2
  have ⟨hfWf, _⟩ := boolAndTrue h3
  have hihs := isClosedAtBuildIhs hwf (recIndLvls indD recLvls) hrec hp hf hplen 0 c.fields
    (by rw [Nat.zero_add, hflen]; exact Nat.le_refl _) (by rw [Nat.add_zero]; exact hfWf)
  exact isClosedAtAppList bound (isClosedAtGetTmOrSort0 ci hmin) (isClosedAtAppend hf hihs)

/-! ### Unconditional Closedness of Readback and `nbeConvFuelSoundErased` -/

mutual
  /-- Every term returned by `quoteValFuel` at depth `d` is closed at `d`. -/
  theorem quoteValFuelClosedAt :
      ∀ {fuel d : Nat} {v : NVal} {q : DTm},
        quoteValFuel fuel d v = some q → isClosedAt d q = true
    | 0, _, _, _, h => nomatch h
    | _ + 1, _, .sort _, _, h => by cases Option.some.inj h; rfl
    | fuel + 1, d, .pi dom cod, _, h => by
      unfold quoteValFuel at h
      cases hA : quoteValFuel fuel d dom with
      | none => rw [hA] at h; cases h
      | some A =>
        cases hb : nbeInstFuel fuel cod (nFresh d) with
        | none => rw [hA, hb] at h; cases h
        | some b =>
          rw [hA, hb] at h; dsimp only at h
          cases hB : quoteValFuel fuel (d + 1) b with
          | none => rw [hB] at h; cases h
          | some B =>
            rw [hB] at h; cases Option.some.inj h
            exact boolAndIntro (quoteValFuelClosedAt hA) (quoteValFuelClosedAt hB)
    | fuel + 1, d, .lam dom body, _, h => by
      unfold quoteValFuel at h
      cases hA : quoteValFuel fuel d dom with
      | none => rw [hA] at h; cases h
      | some A =>
        cases hb : nbeInstFuel fuel body (nFresh d) with
        | none => rw [hA, hb] at h; cases h
        | some b =>
          rw [hA, hb] at h; dsimp only at h
          cases hB : quoteValFuel fuel (d + 1) b with
          | none => rw [hB] at h; cases h
          | some B =>
            rw [hB] at h; cases Option.some.inj h
            exact boolAndIntro (quoteValFuelClosedAt hA) (quoteValFuelClosedAt hB)
    | fuel + 1, d, .neu hd sp, _, h => by
      unfold quoteValFuel at h
      cases hh : quoteHeadFuel fuel d hd with
      | none => rw [hh] at h; cases h
      | some h' =>
        rw [hh] at h; dsimp only at h
        exact quoteSpineFuelClosedAt (quoteHeadFuelClosedAt hh) h

  theorem quoteHeadFuelClosedAt :
      ∀ {fuel d : Nat} {h : NHead} {q : DTm},
        quoteHeadFuel fuel d h = some q → isClosedAt d q = true
    | 0, _, _, _, h => nomatch h
    | _ + 1, d, .var lvl, _, h => by
      unfold quoteHeadFuel at h
      cases hb : natBlt lvl d with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h; cases Option.some.inj h
        have hlt := natBltTrueLt hb
        exact natBltOfLt (Nat.lt_of_le_of_lt (Nat.sub_le (d - 1) lvl)
          (Nat.pred_lt (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le lvl) hlt))))
    | _ + 1, _, .const _ _, _, h => by cases Option.some.inj h; rfl
    | _ + 1, _, .ind _ _, _, h => by cases Option.some.inj h; rfl
    | _ + 1, _, .ctor _ _ _, _, h => by cases Option.some.inj h; rfl
    | _ + 1, _, .recTm _ _, _, h => by cases Option.some.inj h; rfl
    | fuel + 1, d, .fix ty clo, _, h => by
      unfold quoteHeadFuel at h
      cases hA : quoteValFuel fuel d ty with
      | none => rw [hA] at h; cases h
      | some A =>
        cases hb : nbeInstFuel fuel clo (nFresh d) with
        | none => rw [hA, hb] at h; cases h
        | some b =>
          rw [hA, hb] at h; dsimp only at h
          cases hB : quoteValFuel fuel (d + 1) b with
          | none => rw [hB] at h; cases h
          | some B =>
            rw [hB] at h; cases Option.some.inj h
            exact boolAndIntro (quoteValFuelClosedAt hA) (quoteValFuelClosedAt hB)

  theorem quoteSpineFuelClosedAt :
      ∀ {fuel d : Nat} {f : DTm} {sp : List NVal} {q : DTm},
        isClosedAt d f = true → quoteSpineFuel fuel d f sp = some q → isClosedAt d q = true
    | 0, _, _, [], _, hf, h => by cases Option.some.inj h; exact hf
    | _ + 1, _, _, [], _, hf, h => by cases Option.some.inj h; exact hf
    | 0, _, _, _ :: _, _, _, h => nomatch h
    | fuel + 1, d, f, a :: as, _, hf, h => by
      unfold quoteSpineFuel at h
      cases ha : quoteValFuel fuel d a with
      | none => rw [ha] at h; cases h
      | some a' =>
        rw [ha] at h; dsimp only at h
        exact quoteSpineFuelClosedAt (f := .app f a') (boolAndIntro hf (quoteValFuelClosedAt ha)) h
end

theorem quoteListFuelClosedAt :
    ∀ {fuel d : Nat} {vs : List NVal} {qs : List DTm},
      quoteListFuel fuel d vs = some qs → isClosedAtList d qs = true
  | _, _, [], _, h => by cases Option.some.inj h; rfl
  | fuel, d, v :: vs, _, h => by
    unfold quoteListFuel at h
    cases hv : quoteValFuel fuel d v with
    | none => rw [hv] at h; cases h
    | some t =>
      cases hvs : quoteListFuel fuel d vs with
      | none => rw [hv, hvs] at h; cases h
      | some ts =>
        rw [hv, hvs] at h; cases Option.some.inj h
        exact boolAndIntro (quoteValFuelClosedAt hv) (quoteListFuelClosedAt hvs)

/-- Unconditional erased soundness of `nbeConvFuel` into `ErConv` (covers lazy δ, semantic
    universe level equality via `levelEqDec`, Π-η via `erConvFunEta`, and neutral spines). -/
theorem nbeWhnfFuelSoundErased {env : DescIndEnv} {sig : DSig}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (fuel : Nat) {Γ : List DCtxEntry} {v v' : NVal} {dv : DTm},
      denoteVal Γ.length v = some dv →
      nbeWhnfFuel env sig fuel Γ.length v = some v' →
      ∃ dv', denoteVal Γ.length v' = some dv' ∧
        ErConv env sig (eraseCtx Γ) (erase dv) (erase dv')
  | 0, _, _, _, _, hv, hw => by cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .sort l, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .pi d c, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .lam d c, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .neu (.var lvl) sp, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .neu (.ind tag ls) sp, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .neu (.ctor tag ci ls) sp, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .neu (.fix ty b) sp, _, _, hv, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl _⟩
  | fuel + 1, Γ, .neu (.const id ls) sp, v', dv, hv, hw => by
    unfold nbeWhnfFuel at hw
    cases hu : sig.unfoldOf id with
    | none => rw [hu] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl _⟩
    | some body =>
      rw [hu] at hw; dsimp only at hw
      cases hlen : natEqBool ls.length (sig.arity id) with
      | false => rw [hlen] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl _⟩
      | true =>
        rw [hlen] at hw; dsimp only at hw
        cases hev : nbeEvalFuel fuel [] (instUnivTm (levelAt ls) body) with
        | none => rw [hev] at hw; cases hw
        | some f =>
          rw [hev] at hw; dsimp only at hw
          cases happ : nbeApplyAllFuel fuel f sp with
          | none => rw [happ] at hw; cases hw
          | some mid =>
            rw [happ] at hw; dsimp only at hw
            unfold denoteVal at hv
            cases hsp : denoteSpine Γ.length sp with
            | none =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases hv
            | some dsp =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases Option.some.inj hv
              have hcl := hc id body hu
              have hρ0 : denoteEnv Γ.length [] = some [] := rfl
              have ⟨df, hdf, hEqF⟩ := nbeEvalFuelSoundErased hc he hρ0 hev
              rw [pSubstIdOn (instUnivClosed (levelAt ls) 0 body hcl) (fun _ h => absurd h (Nat.not_lt_zero _))] at hEqF
              have hDelta : ErConv env sig (eraseCtx Γ)
                  (erase (.const id ls)) (erase (instUnivTm (levelAt ls) body)) := by
                rw [eraseInstUnivTm]
                exact .step (.deltaConst (eraseCtx Γ) id ls body hu (natEqBoolTrue hlen))
              have ⟨dmid, hdmid, hEqApp⟩ :=
                (erSoundAtAll env sig hc he fuel).applyAllSound Γ f sp df dsp mid hdf hsp happ
              have ⟨dv', hdv', hEqRest⟩ := nbeWhnfFuelSoundErased hc he fuel hdmid hw
              refine ⟨dv', hdv', .trans ?_ (.trans hEqApp hEqRest)⟩
              rw [eraseAppList, eraseAppList]
              exact erConvAppListStep (.trans hDelta hEqF)
  | fuel + 1, Γ, .neu (.recTm tag recLvls) sp, v', dv, hv, hw => by
    unfold nbeWhnfFuel at hw
    cases henv : env tag with
    | none => rw [henv] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl _⟩
    | some indD =>
      rw [henv] at hw; dsimp only at hw
      cases hlen : natEqBool recLvls.length (recLevelArity indD) &&
          natEqBool sp.length (indD.params.length + 1 + indD.ctors.length + indD.indices.length + 1) with
      | false => rw [hlen] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl _⟩
      | true =>
        rw [hlen] at hw; dsimp only at hw
        have ⟨_, hspB⟩ := boolAndTrue hlen
        have hspLen := natEqBoolTrue hspB
        unfold denoteVal at hv
        cases hsp : denoteSpine Γ.length sp with
        | none =>
          change (match some (DTm.recTm tag recLvls), denoteSpine Γ.length sp with
            | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
          rw [hsp] at hv; cases hv
        | some dsp =>
          change (match some (DTm.recTm tag recLvls), denoteSpine Γ.length sp with
            | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
          rw [hsp] at hv; cases Option.some.inj hv
          let P := indD.params.length
          let C := indD.ctors.length
          let M := indD.indices.length
          let major := getValOrSort0 sp (P + 1 + C + M)
          have hdmaj : denoteVal Γ.length major = some (getTmOrSort0 dsp (P + 1 + C + M)) :=
            denoteSpineGet Γ.length (P + 1 + C + M) hsp
          cases hwmaj : nbeWhnfFuel env sig fuel Γ.length major with
          | none => rw [hwmaj] at hw; cases hw
          | some majW =>
            rw [hwmaj] at hw
            have ⟨dmajW, hdmajW, hEqMaj⟩ := nbeWhnfFuelSoundErased hc he fuel hdmaj hwmaj
            cases majW with
            | sort _ | pi _ _ | lam _ _ =>
              cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
            | neu mh cargs =>
              cases mh with
              | var _ | const _ _ | ind _ _ | recTm _ _ | fix _ _ =>
                cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
              | ctor tag' ci clvls =>
                dsimp only at hw
                cases htEq : natEqBool tag tag' with
                | false => rw [htEq] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                | true =>
                  rw [htEq] at hw; dsimp only at hw
                  have hTagEq := natEqBoolTrue htEq; subst hTagEq
                  cases hgc : getCtorDesc indD.ctors ci with
                  | none => rw [hgc] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                  | some c =>
                    rw [hgc] at hw; dsimp only at hw
                    cases hcLenB : natEqBool cargs.length (P + c.fields.length) with
                    | false => rw [hcLenB] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                    | true =>
                      rw [hcLenB] at hw; dsimp only at hw
                      have hcLen := natEqBoolTrue hcLenB
                      cases hqp : quoteListFuel fuel Γ.length (listTakeVal P sp) with
                      | none => rw [hqp] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                      | some qp =>
                        cases hqm : quoteValFuel fuel Γ.length (getValOrSort0 sp P) with
                        | none => rw [hqp, hqm] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                        | some qm =>
                          cases hqmin : quoteListFuel fuel Γ.length (listTakeVal C (listDropVal (P + 1) sp)) with
                          | none => rw [hqp, hqm, hqmin] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                          | some qmin =>
                            cases hqf : quoteListFuel fuel Γ.length (listDropVal P cargs) with
                            | none => rw [hqp, hqm, hqmin, hqf] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl _⟩
                            | some qf =>
                              rw [hqp, hqm, hqmin, hqf] at hw; dsimp only at hw
                              let rhsTm := iotaRhs tag ci indD c recLvls qp qm qmin qf
                              cases hevR : nbeEvalFuel fuel (nFreshEnv Γ.length) rhsTm with
                              | none => rw [hevR] at hw; cases hw
                              | some rhsV =>
                                rw [hevR] at hw; dsimp only at hw
                                have ⟨drhsV, hdrhsV, hEqR⟩ :=
                                  nbeEvalFuelSoundErased hc he (denoteEnvFresh Γ.length) hevR
                                have ⟨dv', hdv', hEqRest⟩ := nbeWhnfFuelSoundErased hc he fuel hdrhsV hw
                                -- Step 1: reduce major to ctor in erAppList
                                have hdspLen : dsp.length = P + 1 + C + M + 1 :=
                                  (denoteSpineLen Γ.length hsp).trans hspLen
                                have ⟨params, motive, minors, idxs, majTm, hDecomp, hLP, hLC, hLM⟩ :=
                                  erConvSpineDecomp dsp P C M hdspLen
                                have hMajGet : getTmOrSort0 dsp (P + 1 + C + M) = majTm := by
                                  rw [hDecomp]
                                  have hpre : (params ++ [motive] ++ minors ++ idxs).length = P + 1 + C + M := by
                                    rw [listLengthAppend, listLengthAppend, listLengthAppend, hLP, hLC, hLM]
                                    rfl
                                  rw [← hpre]
                                  generalize params ++ [motive] ++ minors ++ idxs = pre
                                  induction pre with
                                  | nil => rfl
                                  | cons _ _ ih => exact ih
                                rw [hMajGet] at hEqMaj
                                -- Step 2: decompose dmajW as appList (.ctor tag ci clvls) dcargs
                                unfold denoteVal at hdmajW
                                cases hdcargs : denoteSpine Γ.length cargs with
                                | none =>
                                  change (match some (DTm.ctor tag ci clvls), denoteSpine Γ.length cargs with
                                    | some h', some sp' => some (appList h' sp') | _, _ => none) = some dmajW at hdmajW
                                  rw [hdcargs] at hdmajW; cases hdmajW
                                | some dcargs =>
                                  change (match some (DTm.ctor tag ci clvls), denoteSpine Γ.length cargs with
                                    | some h', some sp' => some (appList h' sp') | _, _ => none) = some dmajW at hdmajW
                                  rw [hdcargs] at hdmajW; cases Option.some.inj hdmajW
                                  have hdcLen : dcargs.length = P + c.fields.length :=
                                    (denoteSpineLen Γ.length hdcargs).trans hcLen
                                  have hCpSplit : ∃ cparams fields, dcargs = cparams ++ fields ∧
                                      cparams.length = P ∧ fields.length = c.fields.length := by
                                    have hTake : (listTake P dcargs).length = P :=
                                      listTakeLenLe P dcargs (by rw [hdcLen]; exact Nat.le_add_right P _)
                                    have hSplitAll : ∀ (n : Nat) (xs : List DTm), xs = listTake n xs ++ listDropDTm n xs := by
                                      intro n; induction n with
                                      | zero => intro xs; rfl
                                      | succ n ih => intro xs; cases xs with | nil => rfl | cons x xs => exact congrArg (List.cons x) (ih xs)
                                    have hDrop : (listDropDTm P dcargs).length = c.fields.length := by
                                      have h1 := congrArg List.length (hSplitAll P dcargs)
                                      rw [listLengthAppend, hTake, hdcLen] at h1
                                      exact natAddLeftCancelLocal h1.symm
                                    exact ⟨listTake P dcargs, listDropDTm P dcargs, hSplitAll P dcargs, hTake, hDrop⟩
                                  have ⟨cparams, fields, hdcSplit, hCP, hFL⟩ := hCpSplit
                                  have hStepMaj : ErConv env sig (eraseCtx Γ)
                                      (erase (appList (.recTm tag recLvls) dsp))
                                      (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++
                                          eraseList idxs ++
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList fields)])) := by
                                    rw [hDecomp, eraseAppList, eraseListAppend, eraseListAppend,
                                        eraseListAppend, eraseListAppend]
                                    have hStepMajEq : erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs ++ [erase majTm]) =
                                      erAppList (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs)) [erase majTm] :=
                                      erConvAppListAppend _ _ _
                                    have hStepMajEq2 : erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs ++
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList fields)]) =
                                      erAppList (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs))
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList fields)] :=
                                      erConvAppListAppend _ _ _
                                    change ErConv env sig (eraseCtx Γ)
                                      (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs ++ [erase majTm]))
                                      (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++ eraseList idxs ++
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList fields)]))
                                    rw [hStepMajEq, hStepMajEq2]
                                    refine erConvAppList (.refl _) (.cons ?_ .nil)
                                    rw [← eraseListAppend, ← hdcSplit]
                                    exact (show ErConv env sig (eraseCtx Γ) (erase majTm)
                                        (erase (appList (.ctor tag ci clvls) dcargs)) from hEqMaj) |> fun h0 => by
                                      rwa [eraseAppList] at h0
                                  have hStepIota := erParStepIotaRefl (env := env) (sig := sig)
                                    (Γ := eraseCtx Γ) (tag := tag) (ci := ci) (d := indD) (c := c)
                                    (recLvls := recLvls) (clvls := clvls)
                                    (motive := erase motive)
                                    henv hgc
                                    ((eraseListLen params).trans hLP)
                                    ((eraseListLen minors).trans hLC)
                                    ((eraseListLen idxs).trans hLM)
                                    ((eraseListLen cparams).trans hCP)
                                    ((eraseListLen fields).trans hFL)
                                  -- Note: relate quoted qp/qm/qmin/qf to params/motive/minors/fields
                                  have hwf := he tag indD henv
                                  have hqParams : ErConvList env sig (eraseCtx Γ) (eraseList params) (eraseList qp) := by
                                    have hdp := denoteSpineTake Γ.length P hsp
                                    rw [hDecomp] at hdp
                                    have : listTake P (params ++ [motive] ++ minors ++ idxs ++ [majTm]) = params := by
                                      rw [← hLP, listAppendAssocLocal, listAppendAssocLocal, listAppendAssocLocal]
                                      exact listTakeAppendExact params _
                                    rw [this] at hdp
                                    exact quoteListFuelSoundErased hc he hdp hqp
                                  have hqMotive : ErConv env sig (eraseCtx Γ) (erase motive) (erase qm) := by
                                    have hdm := denoteSpineGet Γ.length P hsp
                                    rw [hDecomp] at hdm
                                    have hget : ∀ (ps : List DTm),
                                        getTmOrSort0 (ps ++ [motive] ++ minors ++ idxs ++ [majTm]) ps.length = motive := by
                                      intro ps; induction ps with
                                      | nil => rfl
                                      | cons _ _ ih => exact ih
                                    rw [← hLP, hget params] at hdm
                                    exact quoteValFuelSoundErased hc he (by rw [← hLP]; exact hdm) hqm
                                  have hqMinors : ErConvList env sig (eraseCtx Γ) (eraseList minors) (eraseList qmin) := by
                                    have hdmin := denoteSpineTake Γ.length C (denoteSpineDrop Γ.length (P + 1) hsp)
                                    rw [hDecomp] at hdmin
                                    have hDropEq : listDropDTm (P + 1) (params ++ [motive] ++ minors ++ idxs ++ [majTm]) =
                                        minors ++ idxs ++ [majTm] := by
                                      have hlenPM : P + 1 = (params ++ [motive]).length := by rw [listLengthAppend, hLP]; rfl
                                      rw [hlenPM, show params ++ [motive] ++ minors ++ idxs ++ [majTm] =
                                        (params ++ [motive]) ++ (minors ++ idxs ++ [majTm]) by
                                          rw [listAppendAssocLocal (params ++ [motive]) minors idxs,
                                              listAppendAssocLocal (params ++ [motive]) (minors ++ idxs) [majTm]]]
                                      exact listDropAppendExact (params ++ [motive]) (minors ++ idxs ++ [majTm])
                                    have hTakeM : listTake C (minors ++ idxs ++ [majTm]) = minors := by
                                      rw [← hLC, show minors ++ idxs ++ [majTm] = minors ++ (idxs ++ [majTm]) by rw [listAppendAssocLocal]]
                                      exact listTakeAppendExact minors (idxs ++ [majTm])
                                    rw [hDropEq, hTakeM] at hdmin
                                    exact quoteListFuelSoundErased hc he hdmin hqmin
                                  have hqFields : ErConvList env sig (eraseCtx Γ) (eraseList fields) (eraseList qf) := by
                                    have hdf := denoteSpineDrop Γ.length P hdcargs
                                    rw [hdcSplit, ← hCP, listDropAppendExact] at hdf
                                    rw [hCP] at hdf
                                    exact quoteListFuelSoundErased hc he hdf hqf
                                  have hStepQuote : ErConv env sig (eraseCtx Γ)
                                      (erAppList (.recTm tag recLvls)
                                        (eraseList params ++ [erase motive] ++ eraseList minors ++
                                          eraseList idxs ++
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList fields)]))
                                      (erAppList (.recTm tag recLvls)
                                        (eraseList qp ++ [erase qm] ++ eraseList qmin ++
                                          eraseList idxs ++
                                          [erAppList (.ctor tag ci clvls) (eraseList cparams ++ eraseList qf)])) := by
                                    refine erConvAppList (.refl _) ?_
                                    refine erConvListAppend (erConvListAppend (erConvListAppend
                                      (erConvListAppend hqParams (.cons hqMotive .nil)) hqMinors)
                                      (erConvListRefl _ _)) (.cons ?_ .nil)
                                    exact erConvAppList (.refl _) (erConvListAppend (erConvListRefl _ _) hqFields)
                                  have hwf := he tag indD henv
                                  have hStepIota := erParStepIotaRefl (env := env) (sig := sig)
                                    (Γ := eraseCtx Γ) (tag := tag) (ci := ci) (d := indD) (c := c)
                                    (recLvls := recLvls) (clvls := clvls)
                                    (motive := erase qm)
                                    henv hgc
                                    ((erConvListLen hqParams).symm.trans ((eraseListLen params).trans hLP))
                                    ((erConvListLen hqMinors).symm.trans ((eraseListLen minors).trans hLC))
                                    ((eraseListLen idxs).trans hLM)
                                    ((eraseListLen cparams).trans hCP)
                                    ((erConvListLen hqFields).symm.trans ((eraseListLen fields).trans hFL))
                                  have hRhsId : pSubst (envSub (freshVars Γ.length)) rhsTm = rhsTm :=
                                    pSubstIdOn (by
                                      have hRhsCl : isClosedAt Γ.length rhsTm = true :=
                                        iotaRhsClosedAt (he tag indD henv) hgc
                                          (quoteListFuelClosedAt hqp)
                                          (quoteValFuelClosedAt hqm)
                                          (quoteListFuelClosedAt hqmin)
                                          (quoteListFuelClosedAt hqf)
                                          ((eraseListLen qp).symm.trans ((erConvListLen hqParams).symm.trans ((eraseListLen params).trans hLP)))
                                          ((eraseListLen qmin).symm.trans ((erConvListLen hqMinors).symm.trans ((eraseListLen minors).trans hLC)))
                                          ((eraseListLen qf).symm.trans ((erConvListLen hqFields).symm.trans ((eraseListLen fields).trans hFL)))
                                      exact hRhsCl) (fun _ h => envSubFresh h)
                                  rw [hRhsId] at hEqR
                                  refine ⟨dv', hdv', .trans hStepMaj (.trans hStepQuote (.trans hStepIota ?_))⟩
                                  rw [← eraseIotaRhs tag ci indD c recLvls qp qm qmin qf]
                                  exact .trans hEqR hEqRest

private theorem nbeConvFuelSoundErasedAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env) :
    ∀ (fuel : Nat),
      (∀ (Γ : List DCtxEntry) (a b : NVal) (da db : DTm),
        denoteVal Γ.length a = some da → denoteVal Γ.length b = some db →
        nbeConvFuel env sig w fuel Γ.length a b = true →
        ErConv env sig (eraseCtx Γ) (erase da) (erase db)) ∧
      (∀ (Γ : List DCtxEntry) (h₁ h₂ : NHead) (dh₁ dh₂ : DTm),
        denoteHead Γ.length h₁ = some dh₁ → denoteHead Γ.length h₂ = some dh₂ →
        nbeHeadConvFuel env sig w fuel Γ.length h₁ h₂ = true →
        ErConv env sig (eraseCtx Γ) (erase dh₁) (erase dh₂)) ∧
      (∀ (Γ : List DCtxEntry) (s₁ s₂ : List NVal) (ds₁ ds₂ : List DTm),
        denoteSpine Γ.length s₁ = some ds₁ → denoteSpine Γ.length s₂ = some ds₂ →
        nbeSpinesConvFuel env sig w fuel Γ.length s₁ s₂ = true →
        ErConvList env sig (eraseCtx Γ) (eraseList ds₁) (eraseList ds₂))
  | 0 => ⟨fun _ _ _ _ _ _ _ h => Bool.noConfusion h,
          fun _ _ _ _ _ _ _ h => Bool.noConfusion h,
          fun _ s₁ s₂ _ _ h1 h2 h => by
            cases s₁ with
            | nil =>
              cases s₂ with
              | nil => cases Option.some.inj h1; cases Option.some.inj h2; exact .nil
              | cons _ _ => exact Bool.noConfusion h
            | cons _ _ => exact Bool.noConfusion h⟩
  | fuel + 1 => by
    have ihAll := nbeConvFuelSoundErasedAux (w := w) hc he fuel
    have ihC := ihAll.1
    have ihH := ihAll.2.1
    have ihS := ihAll.2.2
    refine ⟨?_, ?_, ?_⟩
    -- conv
    · intro Γ a b da db ha hb h
      unfold nbeConvFuel at h
      cases hlazy : (match a, b with
          | .neu (.const id₁ ls₁) s₁, .neu (.const id₂ ls₂) s₂ =>
            match natEqBool id₁ id₂ && natEqBool s₁.length s₂.length &&
                wallLeBool (sig.wallOf id₁) w &&
                natEqBool ls₁.length (sig.arity id₁) &&
                levelListEqDec ls₁ ls₂ with
            | true =>
              match sig.unfoldOf id₁ with
              | some _ => nbeSpinesConvFuel env sig w fuel Γ.length s₁ s₂
              | none => false
            | false => false
          | _, _ => false) with
      | true =>
        cases a with
        | neu h1 s1 =>
          cases h1 with
          | const id1 ls1 =>
            cases b with
            | neu h2 s2 =>
              cases h2 with
              | const id2 ls2 =>
                dsimp only at hlazy
                cases hchk : natEqBool id1 id2 && natEqBool s1.length s2.length &&
                    wallLeBool (sig.wallOf id1) w &&
                    natEqBool ls1.length (sig.arity id1) &&
                    levelListEqDec ls1 ls2 with
                | false => rw [hchk] at hlazy; exact Bool.noConfusion hlazy
                | true =>
                  rw [hchk] at hlazy; dsimp only at hlazy
                  cases hu : sig.unfoldOf id1 with
                  | none => rw [hu] at hlazy; exact Bool.noConfusion hlazy
                  | some _ =>
                    rw [hu] at hlazy; dsimp only at hlazy
                    have ⟨h1234, hll⟩ := boolAndTrue hchk
                    have ⟨h123, _⟩ := boolAndTrue h1234
                    have ⟨h12, _⟩ := boolAndTrue h123
                    have ⟨hid, _⟩ := boolAndTrue h12
                    have hidEq := natEqBoolTrue hid; subst hidEq
                    unfold denoteVal at ha hb
                    cases hs1 : denoteSpine Γ.length s1 with
                    | none =>
                      change (match some (DTm.const id1 ls1), denoteSpine Γ.length s1 with
                        | some h', some sp' => some (appList h' sp') | _, _ => none) = some da at ha
                      rw [hs1] at ha; cases ha
                    | some ds1 =>
                      cases hs2 : denoteSpine Γ.length s2 with
                      | none =>
                        change (match some (DTm.const id1 ls2), denoteSpine Γ.length s2 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some db at hb
                        rw [hs2] at hb; cases hb
                      | some ds2 =>
                        change (match some (DTm.const id1 ls1), denoteSpine Γ.length s1 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some da at ha
                        change (match some (DTm.const id1 ls2), denoteSpine Γ.length s2 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some db at hb
                        rw [hs1] at ha; rw [hs2] at hb
                        cases Option.some.inj ha; cases Option.some.inj hb
                        rw [eraseAppList, eraseAppList]
                        exact erConvAppList (.level (.const id1 (levelListEqDecSound hll)))
                          (ihS Γ s1 s2 ds1 ds2 hs1 hs2 hlazy)
              | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion hlazy
            | sort _ | pi _ _ | lam _ _ => exact Bool.noConfusion hlazy
          | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion hlazy
        | sort _ | pi _ _ | lam _ _ => exact Bool.noConfusion hlazy
      | false =>
        rw [hlazy] at h; dsimp only at h
        cases hwa : nbeWhnfFuel env sig fuel Γ.length a with
        | none => rw [hwa] at h; exact Bool.noConfusion h
        | some aW =>
          cases hwb : nbeWhnfFuel env sig fuel Γ.length b with
          | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
          | some bW =>
            rw [hwa, hwb] at h; dsimp only at h
            have ⟨daW, hdaW, hEqA⟩ := nbeWhnfFuelSoundErased hc he fuel ha hwa
            have ⟨dbW, hdbW, hEqB⟩ := nbeWhnfFuelSoundErased hc he fuel hb hwb
            have hMid : ErConv env sig (eraseCtx Γ) (erase daW) (erase dbW) := by
              cases aW with
              | sort x =>
                cases bW with
                | sort y =>
                  cases Option.some.inj hdaW; cases Option.some.inj hdbW
                  exact .level (.sort (levelEqDecSound h))
                | pi _ _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
              | pi d1 c1 =>
                cases bW with
                | pi d2 c2 =>
                  dsimp only at h
                  cases hdom : nbeConvFuel env sig w fuel Γ.length d1 d2 with
                  | false => rw [hdom] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hdom] at h; dsimp only at h
                    cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with
                    | none => rw [hp] at h; exact Bool.noConfusion h
                    | some p =>
                      cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with
                      | none => rw [hp, hq] at h; exact Bool.noConfusion h
                      | some q =>
                        rw [hp, hq] at h; dsimp only at h
                        unfold denoteVal at hdaW hdbW
                        cases hd1 : denoteVal Γ.length d1 with
                        | none => rw [hd1] at hdaW; cases hdaW
                        | some dd1 =>
                          cases hc1 : denoteClo Γ.length c1 with
                          | none => rw [hd1, hc1] at hdaW; cases hdaW
                          | some dc1 =>
                            cases hd2 : denoteVal Γ.length d2 with
                            | none => rw [hd2] at hdbW; cases hdbW
                            | some dd2 =>
                              cases hc2 : denoteClo Γ.length c2 with
                              | none => rw [hd2, hc2] at hdbW; cases hdbW
                              | some dc2 =>
                                rw [hd1, hc1] at hdaW; rw [hd2, hc2] at hdbW
                                cases Option.some.inj hdaW; cases Option.some.inj hdbW
                                have hEqD := ihC Γ d1 d2 dd1 dd2 hd1 hd2 hdom
                                cases c1 with | mk e1 b1 =>
                                cases c2 with | mk e2 b2 =>
                                unfold denoteClo at hc1 hc2
                                cases he1 : denoteSpine Γ.length e1 with
                                | none => rw [he1] at hc1; cases hc1
                                | some ss1 =>
                                  cases he2 : denoteSpine Γ.length e2 with
                                  | none => rw [he2] at hc2; cases hc2
                                  | some ss2 =>
                                    rw [he1] at hc1; rw [he2] at hc2
                                    cases Option.some.inj hc1; cases Option.some.inj hc2
                                    have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                                    have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                                    have ⟨dp, hdp, hEqP⟩ := nbeEvalFuelSoundErased hc he
                                      (Γ := .bind dd1 :: Γ) hr1 hp
                                    have ⟨dq, hdq, hEqQ⟩ := nbeEvalFuelSoundErased hc he
                                      (Γ := .bind dd1 :: Γ) hr2 hq
                                    rw [hs1] at hEqP; rw [hs2] at hEqQ
                                    have hEqPQ := ihC (.bind dd1 :: Γ) p q dp dq hdp hdq h
                                    exact erConvPi hEqD (.trans hEqP (.trans hEqPQ (.symm hEqQ)))
                | sort _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
              | lam d1 c1 =>
                cases bW with
                | lam d2 c2 =>
                  dsimp only at h
                  cases hdom : nbeConvFuel env sig w fuel Γ.length d1 d2 with
                  | false => rw [hdom] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hdom] at h; dsimp only at h
                    cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with
                    | none => rw [hp] at h; exact Bool.noConfusion h
                    | some p =>
                      cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with
                      | none => rw [hp, hq] at h; exact Bool.noConfusion h
                      | some q =>
                        rw [hp, hq] at h; dsimp only at h
                        unfold denoteVal at hdaW hdbW
                        cases hd1 : denoteVal Γ.length d1 with
                        | none => rw [hd1] at hdaW; cases hdaW
                        | some dd1 =>
                          cases hc1 : denoteClo Γ.length c1 with
                          | none => rw [hd1, hc1] at hdaW; cases hdaW
                          | some dc1 =>
                            cases hd2 : denoteVal Γ.length d2 with
                            | none => rw [hd2] at hdbW; cases hdbW
                            | some dd2 =>
                              cases hc2 : denoteClo Γ.length c2 with
                              | none => rw [hd2, hc2] at hdbW; cases hdbW
                              | some dc2 =>
                                rw [hd1, hc1] at hdaW; rw [hd2, hc2] at hdbW
                                cases Option.some.inj hdaW; cases Option.some.inj hdbW
                                cases c1 with | mk e1 b1 =>
                                cases c2 with | mk e2 b2 =>
                                unfold denoteClo at hc1 hc2
                                cases he1 : denoteSpine Γ.length e1 with
                                | none => rw [he1] at hc1; cases hc1
                                | some ss1 =>
                                  cases he2 : denoteSpine Γ.length e2 with
                                  | none => rw [he2] at hc2; cases hc2
                                  | some ss2 =>
                                    rw [he1] at hc1; rw [he2] at hc2
                                    cases Option.some.inj hc1; cases Option.some.inj hc2
                                    have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                                    have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                                    have ⟨dp, hdp, hEqP⟩ := nbeEvalFuelSoundErased hc he
                                      (Γ := .bind dd1 :: Γ) hr1 hp
                                    have ⟨dq, hdq, hEqQ⟩ := nbeEvalFuelSoundErased hc he
                                      (Γ := .bind dd1 :: Γ) hr2 hq
                                    rw [hs1] at hEqP; rw [hs2] at hEqQ
                                    have hEqPQ := ihC (.bind dd1 :: Γ) p q dp dq hdp hdq h
                                    exact erConvLam (.trans hEqP (.trans hEqPQ (.symm hEqQ)))
                | neu h2 s2 =>
                  dsimp only at h
                  cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with
                  | none => rw [hp] at h; exact Bool.noConfusion h
                  | some p =>
                    cases hq : nbeApplyFuel fuel (.neu h2 s2) (nFresh Γ.length) with
                    | none => rw [hp, hq] at h; exact Bool.noConfusion h
                    | some q =>
                      rw [hp, hq] at h; dsimp only at h
                      unfold denoteVal at hdaW
                      cases hd1 : denoteVal Γ.length d1 with
                      | none => rw [hd1] at hdaW; cases hdaW
                      | some dd1 =>
                        cases hc1 : denoteClo Γ.length c1 with
                        | none => rw [hd1, hc1] at hdaW; cases hdaW
                        | some dc1 =>
                          rw [hd1, hc1] at hdaW; cases Option.some.inj hdaW
                          cases c1 with | mk e1 b1 =>
                          unfold denoteClo at hc1
                          cases he1 : denoteSpine Γ.length e1 with
                          | none => rw [he1] at hc1; cases hc1
                          | some ss1 =>
                            rw [he1] at hc1; cases Option.some.inj hc1
                            have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                            have ⟨dp, hdp, hEqP⟩ := nbeEvalFuelSoundErased hc he
                              (Γ := .bind dd1 :: Γ) hr1 hp
                            rw [hs1] at hEqP
                            have hdbW' := denoteValShift Γ.length hdbW
                            have ⟨dq, hdq, hEqQ⟩ := nbeApplyFuelSoundErased hc he
                              (Γ := .bind dd1 :: Γ) hdbW' (denoteValFresh Γ.length) hq
                            have hEqPQ := ihC (.bind dd1 :: Γ) p q dp dq hdp hdq h
                            have hBeta : ErConv env sig (.bind :: eraseCtx Γ)
                                (.app (erShift 1 0 (.lam (erase (pSubst (pLift (envSub ss1)) b1)))) (.var 0))
                                (erase (pSubst (pLift (envSub ss1)) b1)) := by
                              change ErConv env sig (.bind :: eraseCtx Γ)
                                (.app (.lam (erShift 1 1 (erase (pSubst (pLift (envSub ss1)) b1)))) (.var 0))
                                (erase (pSubst (pLift (envSub ss1)) b1))
                              have h1 : ErConv env sig (.bind :: eraseCtx Γ)
                                  (.app (.lam (erShift 1 1 (erase (pSubst (pLift (envSub ss1)) b1)))) (.var 0))
                                  (erSubstTop (.var 0) (erShift 1 1 (erase (pSubst (pLift (envSub ss1)) b1)))) :=
                                .step (.beta (erParStepRefl _ _) (erParStepRefl _ _))
                              rw [show erSubstTop (.var 0) (erShift 1 1 (erase (pSubst (pLift (envSub ss1)) b1))) =
                                  erase (pSubst (pLift (envSub ss1)) b1) from by
                                    rw [← eraseShift 1 1]
                                    change erSubstAt 0 (erase (.var 0)) (erase (shift 1 1 (pSubst (pLift (envSub ss1)) b1))) = _
                                    rw [← eraseSubstAt (.var 0) 0]; exact congrArg erase (substTopShift11 _)] at h1
                              exact h1
                            refine erConvFunEta (.trans hBeta (.trans hEqP (.trans hEqPQ (.symm ?_))))
                            have : erase ((shift 1 0 dbW).app (.var 0)) = (erShift 1 0 (erase dbW)).app (.var 0) := by
                              change (erase (shift 1 0 dbW)).app (.var 0) = (erShift 1 0 (erase dbW)).app (.var 0)
                              rw [eraseShift 1 0]
                            rwa [this] at hEqQ
                | sort _ | pi _ _ => exact Bool.noConfusion h
              | neu h1 s1 =>
                cases bW with
                | lam d2 c2 =>
                  dsimp only at h
                  cases hp : nbeApplyFuel fuel (.neu h1 s1) (nFresh Γ.length) with
                  | none => rw [hp] at h; exact Bool.noConfusion h
                  | some p =>
                    cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with
                    | none => rw [hp, hq] at h; exact Bool.noConfusion h
                    | some q =>
                      rw [hp, hq] at h; dsimp only at h
                      unfold denoteVal at hdbW
                      cases hd2 : denoteVal Γ.length d2 with
                      | none => rw [hd2] at hdbW; cases hdbW
                      | some dd2 =>
                        cases hc2 : denoteClo Γ.length c2 with
                        | none => rw [hd2, hc2] at hdbW; cases hdbW
                        | some dc2 =>
                          rw [hd2, hc2] at hdbW; cases Option.some.inj hdbW
                          cases c2 with | mk e2 b2 =>
                          unfold denoteClo at hc2
                          cases he2 : denoteSpine Γ.length e2 with
                          | none => rw [he2] at hc2; cases hc2
                          | some ss2 =>
                            rw [he2] at hc2; cases Option.some.inj hc2
                            have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                            have ⟨dq, hdq, hEqQ⟩ := nbeEvalFuelSoundErased hc he
                              (Γ := .bind dd2 :: Γ) hr2 hq
                            rw [hs2] at hEqQ
                            have hdaW' := denoteValShift Γ.length hdaW
                            have ⟨dp, hdp, hEqP⟩ := nbeApplyFuelSoundErased hc he
                              (Γ := .bind dd2 :: Γ) hdaW' (denoteValFresh Γ.length) hp
                            have hEqPQ := ihC (.bind dd2 :: Γ) p q dp dq hdp hdq h
                            have hBeta : ErConv env sig (.bind :: eraseCtx Γ)
                                (.app (erShift 1 0 (.lam (erase (pSubst (pLift (envSub ss2)) b2)))) (.var 0))
                                (erase (pSubst (pLift (envSub ss2)) b2)) := by
                              change ErConv env sig (.bind :: eraseCtx Γ)
                                (.app (.lam (erShift 1 1 (erase (pSubst (pLift (envSub ss2)) b2)))) (.var 0))
                                (erase (pSubst (pLift (envSub ss2)) b2))
                              have h1 : ErConv env sig (.bind :: eraseCtx Γ)
                                  (.app (.lam (erShift 1 1 (erase (pSubst (pLift (envSub ss2)) b2)))) (.var 0))
                                  (erSubstTop (.var 0) (erShift 1 1 (erase (pSubst (pLift (envSub ss2)) b2)))) :=
                                .step (.beta (erParStepRefl _ _) (erParStepRefl _ _))
                              rw [show erSubstTop (.var 0) (erShift 1 1 (erase (pSubst (pLift (envSub ss2)) b2))) =
                                  erase (pSubst (pLift (envSub ss2)) b2) from by
                                    rw [← eraseShift 1 1]
                                    change erSubstAt 0 (erase (.var 0)) (erase (shift 1 1 (pSubst (pLift (envSub ss2)) b2))) = _
                                    rw [← eraseSubstAt (.var 0) 0]; exact congrArg erase (substTopShift11 _)] at h1
                              exact h1
                            refine erConvFunEta (.trans ?_ (.trans hEqPQ (.trans (.symm hEqQ) (.symm hBeta))))
                            have : erase ((shift 1 0 daW).app (.var 0)) = (erShift 1 0 (erase daW)).app (.var 0) := by
                              change (erase (shift 1 0 daW)).app (.var 0) = (erShift 1 0 (erase daW)).app (.var 0)
                              rw [eraseShift 1 0]
                            rwa [this] at hEqP
                | neu h2 s2 =>
                  dsimp only at h
                  have ⟨h12, hsp⟩ := boolAndTrue h
                  have ⟨_, hhd⟩ := boolAndTrue h12
                  unfold denoteVal at hdaW hdbW
                  cases hh1 : denoteHead Γ.length h1 with
                  | none => rw [hh1] at hdaW; cases hdaW
                  | some dh1 =>
                    cases hs1 : denoteSpine Γ.length s1 with
                    | none => rw [hh1, hs1] at hdaW; cases hdaW
                    | some ds1 =>
                      cases hh2 : denoteHead Γ.length h2 with
                      | none => rw [hh2] at hdbW; cases hdbW
                      | some dh2 =>
                        cases hs2 : denoteSpine Γ.length s2 with
                        | none => rw [hh2, hs2] at hdbW; cases hdbW
                        | some ds2 =>
                          rw [hh1, hs1] at hdaW; rw [hh2, hs2] at hdbW
                          cases Option.some.inj hdaW; cases Option.some.inj hdbW
                          rw [eraseAppList, eraseAppList]
                          exact erConvAppList (ihH Γ h1 h2 dh1 dh2 hh1 hh2 hhd)
                            (ihS Γ s1 s2 ds1 ds2 hs1 hs2 hsp)
                | sort _ | pi _ _ => exact Bool.noConfusion h
            exact .trans hEqA (.trans hMid (.symm hEqB))
    -- headConv
    · intro Γ h1 h2 dh1 dh2 hh1 hh2 h
      cases h1 with
      | var l1 =>
        cases h2 with
        | var l2 =>
          have hl := natEqBoolTrue h; subst hl
          unfold denoteHead at hh1 hh2
          cases hb : natBlt l1 Γ.length with
          | false => rw [hb] at hh1; cases hh1
          | true => rw [hb] at hh1 hh2; cases Option.some.inj hh1; cases Option.some.inj hh2; exact .refl _
        | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion h
      | const id1 ls1 =>
        cases h2 with
        | const id2 ls2 =>
          have ⟨h123, hll⟩ := boolAndTrue h
          have ⟨h12, _⟩ := boolAndTrue h123
          have ⟨hid, _⟩ := boolAndTrue h12
          have hidEq := natEqBoolTrue hid; subst hidEq
          cases Option.some.inj hh1; cases Option.some.inj hh2
          exact .level (.const id1 (levelListEqDecSound hll))
        | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion h
      | ind t1 ls1 =>
        cases h2 with
        | ind t2 ls2 =>
          have ⟨ht, hll⟩ := boolAndTrue h
          have htEq := natEqBoolTrue ht; subst htEq
          cases Option.some.inj hh1; cases Option.some.inj hh2
          exact .level (.ind t1 (levelListEqDecSound hll))
        | var _ | const _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion h
      | ctor t1 c1 ls1 =>
        cases h2 with
        | ctor t2 c2 ls2 =>
          have ⟨h12, hll⟩ := boolAndTrue h
          have ⟨ht, hc1⟩ := boolAndTrue h12
          have htEq := natEqBoolTrue ht; subst htEq
          have hcEq := natEqBoolTrue hc1; subst hcEq
          cases Option.some.inj hh1; cases Option.some.inj hh2
          exact .level (.ctor t1 c1 (levelListEqDecSound hll))
        | var _ | const _ _ | ind _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion h
      | recTm t1 ls1 =>
        cases h2 with
        | recTm t2 ls2 =>
          have ⟨ht, hll⟩ := boolAndTrue h
          have htEq := natEqBoolTrue ht; subst htEq
          cases Option.some.inj hh1; cases Option.some.inj hh2
          exact .level (.recTm t1 (levelListEqDecSound hll))
        | var _ | const _ _ | ind _ _ | ctor _ _ _ | fix _ _ => exact Bool.noConfusion h
      | fix ty1 b1 =>
        cases h2 with
        | fix ty2 b2 =>
          unfold nbeHeadConvFuel at h
          cases hyun : w.yun with
          | false => rw [hyun] at h; exact Bool.noConfusion h
          | true =>
            rw [hyun] at h; dsimp only at h
            cases hty : nbeConvFuel env sig w fuel Γ.length ty1 ty2 with
            | false => rw [hty] at h; exact Bool.noConfusion h
            | true =>
              rw [hty] at h; dsimp only at h
              cases hp : nbeInstFuel fuel b1 (nFresh Γ.length) with
              | none => rw [hp] at h; exact Bool.noConfusion h
              | some p =>
                cases hq : nbeInstFuel fuel b2 (nFresh Γ.length) with
                | none => rw [hp, hq] at h; exact Bool.noConfusion h
                | some q =>
                  rw [hp, hq] at h; dsimp only at h
                  unfold denoteHead at hh1 hh2
                  cases ht1 : denoteVal Γ.length ty1 with
                  | none => rw [ht1] at hh1; cases hh1
                  | some dt1 =>
                    cases hb1 : denoteClo Γ.length b1 with
                    | none => rw [ht1, hb1] at hh1; cases hh1
                    | some db1 =>
                      cases ht2 : denoteVal Γ.length ty2 with
                      | none => rw [ht2] at hh2; cases hh2
                      | some dt2 =>
                        cases hb2 : denoteClo Γ.length b2 with
                        | none => rw [ht2, hb2] at hh2; cases hh2
                        | some db2 =>
                          rw [ht1, hb1] at hh1; rw [ht2, hb2] at hh2
                          cases Option.some.inj hh1; cases Option.some.inj hh2
                          have hEqT := ihC Γ ty1 ty2 dt1 dt2 ht1 ht2 hty
                          cases b1 with | mk e1 bd1 =>
                          cases b2 with | mk e2 bd2 =>
                          unfold denoteClo at hb1 hb2
                          cases he1 : denoteSpine Γ.length e1 with
                          | none => rw [he1] at hb1; cases hb1
                          | some ss1 =>
                            cases he2 : denoteSpine Γ.length e2 with
                            | none => rw [he2] at hb2; cases hb2
                            | some ss2 =>
                              rw [he1] at hb1; rw [he2] at hb2
                              cases Option.some.inj hb1; cases Option.some.inj hb2
                              have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 bd1 he1
                              have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 bd2 he2
                              have ⟨dp, hdp, hEqP⟩ := nbeEvalFuelSoundErased hc he
                                (Γ := .bind dt1 :: Γ) hr1 hp
                              have ⟨dq, hdq, hEqQ⟩ := nbeEvalFuelSoundErased hc he
                                (Γ := .bind dt1 :: Γ) hr2 hq
                              rw [hs1] at hEqP; rw [hs2] at hEqQ
                              have hEqPQ := ihC (.bind dt1 :: Γ) p q dp dq hdp hdq h
                              exact erConvFix hEqT (.trans hEqP (.trans hEqPQ (.symm hEqQ)))
        | var _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => exact Bool.noConfusion h
    -- spinesConv
    · intro Γ s1 s2 ds1 ds2 hs1 hs2 h
      cases s1 with
      | nil =>
        cases s2 with
        | nil => cases Option.some.inj hs1; cases Option.some.inj hs2; exact .nil
        | cons _ _ => exact Bool.noConfusion h
      | cons x xs =>
        cases s2 with
        | nil => exact Bool.noConfusion h
        | cons y ys =>
          have ⟨hxy, hrest⟩ := boolAndTrue h
          unfold denoteSpine at hs1 hs2
          cases hx : denoteVal Γ.length x with
          | none => rw [hx] at hs1; cases hs1
          | some dx =>
            cases hxs : denoteSpine Γ.length xs with
            | none => rw [hx, hxs] at hs1; cases hs1
            | some dxs =>
              cases hy : denoteVal Γ.length y with
              | none => rw [hy] at hs2; cases hs2
              | some dy =>
                cases hys : denoteSpine Γ.length ys with
                | none => rw [hy, hys] at hs2; cases hs2
                | some dys =>
                  rw [hx, hxs] at hs1; rw [hy, hys] at hs2
                  cases Option.some.inj hs1; cases Option.some.inj hs2
                  exact .cons (ihC Γ x y dx dy hx hy hxy) (ihS Γ xs ys dxs dys hxs hys hrest)

theorem nbeConvFuelSoundErased {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (hc : DescSigUnfoldClosed sig) (he : DescEnvWf env)
    {Γ : List DCtxEntry} {fuel : Nat} {a b : NVal} {da db : DTm}
    (ha : denoteVal Γ.length a = some da) (hb : denoteVal Γ.length b = some db)
    (hconv : nbeConvFuel env sig w fuel Γ.length a b = true) :
    ErConv env sig (eraseCtx Γ) (erase da) (erase db) :=
  (nbeConvFuelSoundErasedAux hc he fuel).1 Γ a b da db ha hb hconv

/-! ## 6. Typed Soundness into `DHasType` and `DEqTm` -/

/-- Exact, explicit metatheory interface used for the typed (`DHasType` / `DEqTm`) NbE soundness
    theorems. Neither field is needed for `ErConv` soundness or for `nbeWhnfDeltaFuelSound`:
    1. `piInj`: typed Π-injectivity (stronger than `XingDescTyping.dEqTmPiInjErased`, which
       proves erased `ErConv` injectivity). `DEqTm` contains no Π-injectivity constructor, so
       proving `piInj` directly runs into the standard MLTT circularity between `β`-subject
       reduction and Π-injectivity.
    2. `iotaSR`: ι subject reduction on possibly non-canonical redexes (matching the `hR`
       premise required by `XingDescTyping.dSubjectReductionTypedIota`, and additionally needing
       `piInj` and typed `Ind`-injectivity to equate convertible `clvls`/`cparams`/`indices` to
       the canonical `DEqTm.iota` form).

    Previously bundled `typeUniq` and `sortUniq` fields have been eliminated: `typeUniq` is
    derived from `piInj` in `XingDescTyping.dTypeUniqOfPiInj` (using unconditional `dEqTmValid`),
    and `sortUniq` is replaced by `nbeConvFuelSortUniq` and
    `XingDescTyping.dSortUniqSameOfPiInj`. -/
structure NbeTypingMeta (env : DescIndEnv) (sig : DSig) (w : WallMask) : Prop where
  piInj : ∀ {Γ : List DCtxEntry} {A₁ A₂ B₁ B₂ : DTm} {l₁ l₂ l₁' l₂' : XingLevel},
    DHasType env sig w Γ A₁ (.sort l₁) →
    DHasType env sig w (.bind A₁ :: Γ) B₁ (.sort l₂) →
    DHasType env sig w Γ A₂ (.sort l₁') →
    DHasType env sig w (.bind A₂ :: Γ) B₂ (.sort l₂') →
    DTypeChain env sig w Γ (.pi A₁ B₁) (.pi A₂ B₂) →
    LevelEq l₁ l₁' ∧ LevelEq l₂ l₂' ∧
    DEqTm env sig w Γ A₁ A₂ (.sort l₁) ∧
    DEqTm env sig w (.bind A₁ :: Γ) B₁ B₂ (.sort l₂)
  iotaSR : ∀ {Γ : List DCtxEntry} (tag ci : Nat) (d : IndDesc) (c : CtorDesc)
    (recLvls clvls : List XingLevel)
    (params minors indices cparams fields : List DTm) (motive T : DTm),
    env tag = some d → getCtorDesc d.ctors ci = some c →
    recLvls.length = recLevelArity d →
    params.length = d.params.length →
    minors.length = d.ctors.length →
    indices.length = d.indices.length →
    cparams.length = d.params.length →
    fields.length = c.fields.length →
    DHasType env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++ indices ++
          [appList (.ctor tag ci clvls) (cparams ++ fields)])) T →
    DHasType env sig w Γ (iotaRhs tag ci d c recLvls params motive minors fields) T ∧
    DEqTm env sig w Γ
      (appList (.recTm tag recLvls)
        (params ++ [motive] ++ minors ++ indices ++
          [appList (.ctor tag ci clvls) (cparams ++ fields)]))
      (iotaRhs tag ci d c recLvls params motive minors fields) T

private theorem dIndInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag : Nat} {lvls : List XingLevel}, tm = .ind tag lvls →
      ∃ d, env tag = some d ∧ lvls.length = d.univParams ∧ DTypeChain env sig w Γ (indArity d lvls) T :=
  match h with
  | .ind tag lvls d hd hlen => fun ht => by
    cases ht; exact ⟨d, hd, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, hd, hlen, hch⟩ := dIndInvAux ht0 ht
    ⟨d, hd, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

private theorem dCtorInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag ci : Nat} {lvls : List XingLevel}, tm = .ctor tag ci lvls →
      ∃ d c, env tag = some d ∧ getCtorDesc d.ctors ci = some c ∧
        lvls.length = d.univParams ∧ DTypeChain env sig w Γ (ctorType tag d c lvls) T :=
  match h with
  | .ctor tag ci lvls d c hd hc hlen => fun ht => by
    cases ht; exact ⟨d, c, hd, hc, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, c, hd, hc, hlen, hch⟩ := dCtorInvAux ht0 ht
    ⟨d, c, hd, hc, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .recTm _ _ _ _ _ =>
    fun ht => nomatch ht

private theorem dRecInvAux {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {tm T : DTm} (h : DHasType env sig w Γ tm T) :
    ∀ {tag : Nat} {lvls : List XingLevel}, tm = .recTm tag lvls →
      ∃ d, env tag = some d ∧ lvls.length = recLevelArity d ∧ DTypeChain env sig w Γ (recType tag d lvls) T :=
  match h with
  | .recTm tag lvls d hd hlen => fun ht => by
    cases ht; exact ⟨d, hd, hlen, .refl _⟩
  | .conv ht0 hB hEq => fun ht =>
    let ⟨d, hd, hlen, hch⟩ := dRecInvAux ht0 ht
    ⟨d, hd, hlen, .step hch hB hEq⟩
  | .var _ | .sort _ | .const _ _ _ _ _ _ | .ind _ _ _ _ _ | .pi _ _ | .lam _ _ | .app _ _
  | .letBind _ _ _ | .fix _ _ _ | .ctor _ _ _ _ _ _ _ _ =>
    fun ht => nomatch ht

/-- Right-to-left induction on lists (avoids importing `List.reverseRecOn`). -/
private theorem appListSnoc (f : DTm) (xs : List DTm) (x : DTm) :
    appList f (xs ++ [x]) = .app (appList f xs) x :=
  appListAppend f xs [x]

private theorem listRevInd {α : Type} {motive : List α → Prop}
    (nil : motive [])
    (snoc : ∀ (xs : List α) (x : α), motive xs → motive (xs ++ [x])) :
    ∀ xs : List α, motive xs := by
  intro xs
  have haux : ∀ (xs0 ys : List α), motive ys → motive (ys ++ xs0) := by
    intro xs0
    induction xs0 with
    | nil => intro ys h; rw [listAppendNilLocal]; exact h
    | cons x xs0 ih =>
      intro ys h
      rw [show ys ++ x :: xs0 = (ys ++ [x]) ++ xs0 by rw [listAppendAssocLocal]; rfl]
      exact ih (ys ++ [x]) (snoc ys x h)
  exact haux xs [] nil

/-- Unconditional typed soundness of pure δ weak-head reduction (`nbeWhnfDeltaFuel`) into
    `DEqTm` and `DHasType` — requires zero `NbeTypingMeta` hypotheses. -/
theorem nbeWhnfDeltaFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig) :
    ∀ (fuel : Nat) {Γ : List DCtxEntry} {v v' : NVal} {dv T : DTm},
      DCtxWf env sig w Γ →
      denoteVal Γ.length v = some dv →
      DHasType env sig w Γ dv T →
      nbeWhnfDeltaFuel sig fuel v = some v' →
      (∀ {f : NVal} {df : DTm} {tf : Nat} {t : DTm} {U : DTm},
        nbeEvalFuel tf [] t = some f →
        DHasType env sig w Γ t U →
        denoteVal Γ.length f = some df →
        DEqTm env sig w Γ t df U ∧ DHasType env sig w Γ df U) →
      (∀ {f r : NVal} {sp : List NVal} {df dr : DTm} {dsp : List DTm} {tf : Nat} {U : DTm},
        denoteVal Γ.length f = some df → denoteSpine Γ.length sp = some dsp →
        DHasType env sig w Γ (appList df dsp) U →
        nbeApplyAllFuel tf f sp = some r →
        denoteVal Γ.length r = some dr →
        DEqTm env sig w Γ (appList df dsp) dr U ∧ DHasType env sig w Γ dr U) →
      ∃ dv', denoteVal Γ.length v' = some dv' ∧
        DEqTm env sig w Γ dv dv' T ∧ DHasType env sig w Γ dv' T
  | 0, _, _, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .sort l, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .pi d c, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .lam d c, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.var lvl) sp, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.ind tag ls) sp, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.ctor tag ci ls) sp, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.recTm tag ls) sp, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.fix ty b) sp, _, _, _, _, hv, ht, hw, _, _ => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.const id ls) sp, v', dv, T, hΓ, hv, ht, hw, hEv, hApp => by
    unfold nbeWhnfDeltaFuel at hw
    cases hu : sig.unfoldOf id with
    | none => rw [hu] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
    | some body =>
      rw [hu] at hw; dsimp only at hw
      cases hlen : natEqBool ls.length (sig.arity id) with
      | false => rw [hlen] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
      | true =>
        rw [hlen] at hw; dsimp only at hw
        cases hev : nbeEvalFuel fuel [] (instUnivTm (levelAt ls) body) with
        | none => rw [hev] at hw; cases hw
        | some f =>
          rw [hev] at hw; dsimp only at hw
          cases happ : nbeApplyAllFuel fuel f sp with
          | none => rw [happ] at hw; cases hw
          | some mid =>
            rw [happ] at hw; dsimp only at hw
            unfold denoteVal at hv
            cases hsp : denoteSpine Γ.length sp with
            | none =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases hv
            | some dsp =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases Option.some.inj hv
              -- Peel the spine to extract DHasType on (.const id ls) and lift deltaConst back up
              have hLiftDelta : ∀ {hd : DTm} {sp' : List DTm} {U : DTm},
                  DHasType env sig w Γ (appList hd sp') U →
                  hd = .const id ls →
                  ∃ df, denoteVal Γ.length f = some df ∧
                    DHasType env sig w Γ (appList df sp') U ∧
                    DEqTm env sig w Γ (appList hd sp') (appList df sp') U := by
                intro hd sp'
                induction sp' using listRevInd generalizing hd with
                | nil =>
                  intro U hht hEqHd
                  subst hEqHd
                  have ⟨hBT, hEq1⟩ := dSubjectReductionDeltaConst he hs hsD hht hu
                  have ⟨df, hdf, _⟩ := nbeEvalFuelSoundErased (fun i b h => hs.closedDef i b (unfoldOfSomeToDefOf h)) he
                    (Γ := Γ) (ρ := []) (ss := []) rfl hev
                  have ⟨hEq2, hDfT⟩ := hEv hev hBT hdf
                  exact ⟨df, hdf, hDfT, .trans hEq1 hEq2⟩
                | snoc xs x ih =>
                  intro U hht hEqHd
                  rw [appListSnoc] at hht
                  have ⟨A, B, hfn, hx, hch⟩ := dAppInv hht
                  have ⟨df, hdf, hDfFn, hEqFn⟩ := ih hfn hEqHd
                  refine ⟨df, hdf, ?_, ?_⟩
                  · rw [appListSnoc]; exact dTypeChainApply (DHasType.app hDfFn hx) hch
                  · rw [appListSnoc, appListSnoc]; exact dTypeChainApplyEq (DEqTm.appCong hEqFn (.refl hx)) hch
              have ⟨df, hdf, hDfApp, hEq1⟩ := hLiftDelta ht rfl
              have ⟨dmid, hdmid, _⟩ :=
                (erSoundAtAll env sig (fun i b h => hs.closedDef i b (unfoldOfSomeToDefOf h)) he fuel).applyAllSound
                  Γ f sp df dsp mid hdf hsp happ
              have ⟨hEq2, hMidT⟩ := hApp hdf hsp hDfApp happ hdmid
              have ⟨dv', hdv', hEq3, hDv'T⟩ :=
                nbeWhnfDeltaFuelSound he heT hs hsD fuel hΓ hdmid hMidT hw hEv hApp
              exact ⟨dv', hdv', .trans hEq1 (.trans hEq2 hEq3), hDv'T⟩
where
  unfoldOfSomeToDefOf {sig : DSig} {id : Nat} {body : DTm} (h : sig.unfoldOf id = some body) :
      sig.defOf id = some body := by
    unfold DSig.unfoldOf at h
    cases hh : sig.isHidden id with
    | true => rw [hh] at h; cases h
    | false => rw [hh] at h; exact h

/-- Typed soundness for `nbeEvalFuel`, `nbeApplyFuel`, `nbeApplyAllFuel`, and `quoteValFuel`
    into `DEqTm` and `DHasType` under `NbeTypingMeta`. -/
private structure TypedSoundAt (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) (fuel : Nat) : Prop where
  evalSound : ∀ Γ ρ ss t T v,
    DCtxWf env sig w Γ →
    denoteEnv Γ.length ρ = some ss →
    DHasType env sig w Γ (pSubst (envSub ss) t) T →
    nbeEvalFuel fuel ρ t = some v →
    ∃ dv, denoteVal Γ.length v = some dv ∧
      DEqTm env sig w Γ (pSubst (envSub ss) t) dv T ∧ DHasType env sig w Γ dv T
  applySound : ∀ Γ f a df da A B r,
    DCtxWf env sig w Γ →
    denoteVal Γ.length f = some df →
    denoteVal Γ.length a = some da →
    DHasType env sig w Γ df (.pi A B) →
    DHasType env sig w Γ da A →
    nbeApplyFuel fuel f a = some r →
    ∃ dr, denoteVal Γ.length r = some dr ∧
      DEqTm env sig w Γ (.app df da) dr (substTop da B) ∧ DHasType env sig w Γ dr (substTop da B)
  applyAllSound : ∀ Γ f sp df dsp T r,
    DCtxWf env sig w Γ →
    denoteVal Γ.length f = some df →
    denoteSpine Γ.length sp = some dsp →
    DHasType env sig w Γ (appList df dsp) T →
    nbeApplyAllFuel fuel f sp = some r →
    ∃ dr, denoteVal Γ.length r = some dr ∧
      DEqTm env sig w Γ (appList df dsp) dr T ∧ DHasType env sig w Γ dr T
  quoteSound : ∀ Γ v dv T q,
    DCtxWf env sig w Γ →
    denoteVal Γ.length v = some dv →
    DHasType env sig w Γ dv T →
    quoteValFuel fuel Γ.length v = some q →
    DEqTm env sig w Γ dv q T ∧ DHasType env sig w Γ q T
  quoteHeadSound : ∀ Γ h dh T q,
    DCtxWf env sig w Γ →
    denoteHead Γ.length h = some dh →
    DHasType env sig w Γ dh T →
    quoteHeadFuel fuel Γ.length h = some q →
    DEqTm env sig w Γ dh q T ∧ DHasType env sig w Γ q T
  quoteSpineSound : ∀ Γ f sp df dsp T q,
    DCtxWf env sig w Γ →
    denoteSpine Γ.length sp = some dsp →
    DHasType env sig w Γ (appList df dsp) T →
    DHasType env sig w Γ (appList f dsp) T →
    DEqTm env sig w Γ (appList df dsp) (appList f dsp) T →
    quoteSpineFuel fuel Γ.length f sp = some q →
    DEqTm env sig w Γ (appList df dsp) q T ∧ DHasType env sig w Γ q T

private theorem typedSoundAtZero (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    TypedSoundAt env sig w he heT hs hsD hmeta 0 where
  evalSound := fun _ _ _ _ _ _ _ _ _ h => nomatch h
  applySound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h
  applyAllSound := fun _ _ sp df dsp _ _ _ hf hsp ht h => by
    cases sp with
    | nil => cases Option.some.inj h; cases Option.some.inj hsp; exact ⟨df, hf, .refl ht, ht⟩
    | cons _ _ => nomatch h
  quoteSound := fun _ _ _ _ _ _ _ _ h => nomatch h
  quoteHeadSound := fun _ _ _ _ _ _ _ _ h => nomatch h
  quoteSpineSound := fun _ _ sp _ dsp _ _ _ hsp _ hfT heq h => by
    cases sp with
    | nil =>
      cases Option.some.inj h; cases Option.some.inj hsp
      exact ⟨heq, hfT⟩
    | cons _ _ => nomatch h

private theorem typedSoundAtStep {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) {fuel : Nat}
    (ih : TypedSoundAt env sig w he heT hs hsD hmeta fuel) :
    TypedSoundAt env sig w he heT hs hsD hmeta (fuel + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- evalSound
  · intro Γ ρ ss t T v hΓ hρ ht heval
    cases t with
    | var k =>
      have ⟨dv, hdv, hss⟩ := denoteEnvGetOpt Γ.length hρ heval
      change DHasType env sig w Γ (envSub ss k) T at ht
      change ∃ dv, denoteVal Γ.length v = some dv ∧ DEqTm env sig w Γ (envSub ss k) dv T ∧ DHasType env sig w Γ dv T
      rw [envSubOfGetOpt hss] at ht ⊢
      exact ⟨dv, hdv, .refl ht, ht⟩
    | sort l => cases Option.some.inj heval; exact ⟨.sort l, rfl, .refl ht, ht⟩
    | const id ls => cases Option.some.inj heval; exact ⟨.const id ls, rfl, .refl ht, ht⟩
    | ind tag ls => cases Option.some.inj heval; exact ⟨.ind tag ls, rfl, .refl ht, ht⟩
    | ctor tag ci ls => cases Option.some.inj heval; exact ⟨.ctor tag ci ls, rfl, .refl ht, ht⟩
    | recTm tag ls => cases Option.some.inj heval; exact ⟨.recTm tag ls, rfl, .refl ht, ht⟩
    | pi A B =>
      unfold nbeEvalFuel at heval
      cases hA : nbeEvalFuel fuel ρ A with
      | none => rw [hA] at heval; cases heval
      | some vA =>
        rw [hA] at heval; cases Option.some.inj heval
        have ⟨l₁, l₂, htA, htB, hch⟩ := dPiInv ht
        have ⟨dA, hdA, hEqA, hdAT⟩ := ih.evalSound Γ ρ ss A (.sort l₁) vA hΓ hρ htA hA
        have htB' := dCtxConvBind he hs htA hEqA htB
        have hPiEq : DEqTm env sig w Γ (.pi (pSubst (envSub ss) A) (pSubst (pLift (envSub ss)) B))
            (.pi dA (pSubst (pLift (envSub ss)) B)) (.sort (.imax l₁ l₂)) :=
          .piCong hEqA (.refl htB)
        refine ⟨.pi dA (pSubst (pLift (envSub ss)) B), ?_,
          dTypeChainApplyEq hPiEq hch,
          dTypeChainApply (.pi hdAT htB') hch⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        unfold denoteVal denoteClo; rw [hdA, hsp]
    | lam A body =>
      unfold nbeEvalFuel at heval
      cases hA : nbeEvalFuel fuel ρ A with
      | none => rw [hA] at heval; cases heval
      | some vA =>
        rw [hA] at heval; cases Option.some.inj heval
        have ⟨lA, B, htA, htb, hch⟩ := dLamInv ht
        have ⟨dA, hdA, hEqA, hdAT⟩ := ih.evalSound Γ ρ ss A (.sort lA) vA hΓ hρ htA hA
        have htb' := dCtxConvBind he hs htA hEqA htb
        have ⟨lB, hBS⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ htA) htb
        have hPiEq : DEqTm env sig w Γ (.pi dA B) (.pi (pSubst (envSub ss) A) B) (.sort (.imax lA lB)) :=
          .symm (.piCong hEqA (.refl hBS))
        refine ⟨.lam dA (pSubst (pLift (envSub ss)) body), ?_,
          dTypeChainApplyEq (.lamCong htA hEqA (.refl htb)) hch,
          dTypeChainApply (.conv (.lam hdAT htb') (.pi htA hBS) hPiEq) hch⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        unfold denoteVal denoteClo; rw [hdA, hsp]
    | app fn arg =>
      unfold nbeEvalFuel at heval
      cases hf : nbeEvalFuel fuel ρ fn with
      | none => rw [hf] at heval; cases heval
      | some vf =>
        cases ha : nbeEvalFuel fuel ρ arg with
        | none => rw [hf, ha] at heval; cases heval
        | some va =>
          rw [hf, ha] at heval; dsimp only at heval
          have ⟨A, B, hfn, harg, hch⟩ := dAppInv ht
          have ⟨df, hdf, hEqF, hdfT⟩ := ih.evalSound Γ ρ ss fn (.pi A B) vf hΓ hρ hfn hf
          have ⟨da, hda, hEqA, hdaT⟩ := ih.evalSound Γ ρ ss arg A va hΓ hρ harg ha
          have ⟨dr, hdr, hEqR, hdrT⟩ := ih.applySound Γ vf va df da A B v hΓ hdf hda hdfT hdaT heval
          have ⟨_, hPiV⟩ := dHasTypeValidType he heT hs hsD hΓ hfn
          have ⟨_, _, hAS, hBS, _⟩ := dPiInv hPiV
          have hTyEq := dSubstEqTm hAS hBS harg hdaT hEqA
          have hEq1 : DEqTm env sig w Γ (.app (pSubst (envSub ss) fn) (pSubst (envSub ss) arg))
              (.app df da) (substTop (pSubst (envSub ss) arg) B) := .appCong hEqF hEqA
          have hEq2 : DEqTm env sig w Γ (.app df da) dr (substTop (pSubst (envSub ss) arg) B) :=
            .conv hEqR (dSubstTopPreservesTyping he hs hBS harg) (.symm hTyEq)
          have hdrT' : DHasType env sig w Γ dr (substTop (pSubst (envSub ss) arg) B) :=
            .conv hdrT (dSubstTopPreservesTyping he hs hBS harg) (.symm hTyEq)
          exact ⟨dr, hdr, dTypeChainApplyEq (.trans hEq1 hEq2) hch, dTypeChainApply hdrT' hch⟩
    | letBind ty val body =>
      unfold nbeEvalFuel at heval
      cases hv : nbeEvalFuel fuel ρ val with
      | none => rw [hv] at heval; cases heval
      | some vv =>
        rw [hv] at heval; dsimp only at heval
        have ⟨lTy, B, hty, hval, hbody, hch⟩ := dLetInv ht
        have ⟨dv, hdv, hEqV, hdvT⟩ := ih.evalSound Γ ρ ss val (pSubst (envSub ss) ty) vv hΓ hρ hval hv
        have hρ' : denoteEnv Γ.length (vv :: ρ) = some (dv :: ss) := by
          exact denoteEnvCons hdv hρ
        have hbody' := dCtxConvDefn he hs hty (.refl hty) hEqV hbody
        have hSubT : DHasType env sig w Γ (pSubst (envSub (dv :: ss)) body) (substTop dv B) := by
          rw [← substTopPSubstLift dv ss body]
          exact dSubstTopPreservesTypingDefn he hs hbody' hdvT
        have ⟨dr, hdr, hEqB, hdrT⟩ := ih.evalSound Γ (vv :: ρ) (dv :: ss) body (substTop dv B) v hΓ hρ' hSubT heval
        rw [← substTopPSubstLift dv ss body] at hEqB
        have ⟨lB, hBV⟩ := dHasTypeValidType he heT hs hsD
          (.defn hΓ hty hval (dHasTypeWallBound hval)) hbody
        have hBV' := dCtxConvDefn he hs hty (.refl hty) hEqV hBV
        have hTyEq : DEqTm env sig w Γ (substTop dv B) (substTop (pSubst (envSub ss) val) B) (.sort lB) :=
          .trans (.symm (.zeta hty hdvT hBV'))
            (.trans (.symm (.letCong hty (.refl hty) hEqV (.refl hBV)))
              (.zeta hty hval hBV))
        have hStep1 : DEqTm env sig w Γ
            (.letBind (pSubst (envSub ss) ty) (pSubst (envSub ss) val) (pSubst (pLift (envSub ss)) body))
            (.letBind (pSubst (envSub ss) ty) dv (pSubst (pLift (envSub ss)) body))
            (substTop (pSubst (envSub ss) val) B) :=
          .letCong hty (.refl hty) hEqV (.refl hbody)
        have hStep2 : DEqTm env sig w Γ
            (.letBind (pSubst (envSub ss) ty) dv (pSubst (pLift (envSub ss)) body))
            (substTop dv (pSubst (pLift (envSub ss)) body))
            (substTop (pSubst (envSub ss) val) B) :=
          .conv (.zeta hty hdvT hbody') (dSubstTopPreservesTypingDefn he hs hBV hval) hTyEq
        have hStep3 : DEqTm env sig w Γ
            (substTop dv (pSubst (pLift (envSub ss)) body)) dr
            (substTop (pSubst (envSub ss) val) B) :=
          .conv hEqB (dSubstTopPreservesTypingDefn he hs hBV hval) hTyEq
        have hdrT' : DHasType env sig w Γ dr (substTop (pSubst (envSub ss) val) B) :=
          .conv hdrT (dSubstTopPreservesTypingDefn he hs hBV hval) hTyEq
        exact ⟨dr, hdr, dTypeChainApplyEq (.trans hStep1 (.trans hStep2 hStep3)) hch,
          dTypeChainApply hdrT' hch⟩
    | fix ty body =>
      unfold nbeEvalFuel at heval
      cases ht' : nbeEvalFuel fuel ρ ty with
      | none => rw [ht'] at heval; cases heval
      | some vt =>
        rw [ht'] at heval; cases Option.some.inj heval
        have ⟨lTy, hyun, hty, hb, hch⟩ := dFixInv ht
        have ⟨dt, hdt, hEqT, hdtT⟩ := ih.evalSound Γ ρ ss ty (.sort lTy) vt hΓ hρ hty ht'
        have hb' := dCtxConvBind he hs hty hEqT hb
        have hShEq : DEqTm env sig w (.bind dt :: Γ)
            (shift 1 0 (pSubst (envSub ss) ty)) (shift 1 0 dt) (.sort lTy) :=
          dWeakeningHeadEq he hs hEqT
        have hShT : DHasType env sig w (.bind dt :: Γ) (shift 1 0 dt) (.sort lTy) :=
          dWeakeningHead he hs hdtT
        have hb'' : DHasType env sig w (.bind dt :: Γ) (pSubst (pLift (envSub ss)) body) (shift 1 0 dt) :=
          .conv hb' hShT hShEq
        refine ⟨.fix dt (pSubst (pLift (envSub ss)) body), ?_,
          dTypeChainApplyEq (.fixCong hyun hty hEqT (.refl hb)) hch,
          dTypeChainApply (.conv (.fix hyun hdtT hb'') hty (.symm hEqT)) hch⟩
        have hsp : denoteSpine Γ.length ρ = some ss := hρ
        change (match (match denoteVal Γ.length vt, (match denoteSpine Γ.length ρ with | some s => some (pSubst (pLift (envSub s)) body) | none => none) with | some A, some b => some (DTm.fix A b) | _, _ => none), some [] with | some h', some sp' => some (appList h' sp') | _, _ => none) = some _
        rw [hdt, hsp]; rfl
  -- applySound
  · intro Γ f a df da A B r hΓ hf ha hfn harg happ
    cases f with
    | lam dom clo =>
      unfold nbeApplyFuel at happ
      unfold denoteVal at hf
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hf; cases hf
      | some dA =>
        cases hc : denoteClo Γ.length clo with
        | none => rw [hd, hc] at hf; cases hf
        | some db =>
          rw [hd, hc] at hf; cases Option.some.inj hf
          cases clo with
          | mk envC bodyC =>
            unfold denoteClo at hc
            cases hρ : denoteSpine Γ.length envC with
            | none => rw [hρ] at hc; cases hc
            | some ss =>
              rw [hρ] at hc; cases Option.some.inj hc
              have ⟨lA, B', hdA, hdb, hchPi⟩ := dLamInv hfn
              have ⟨_, hPiV⟩ := dHasTypeValidType he heT hs hsD hΓ hfn
              have ⟨l₁, l₂, hAS, hBS, _⟩ := dPiInv hPiV
              have ⟨l₂', hB'V⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hdA) hdb
              have ⟨_, hLvB, hEqDom, hEqCod⟩ := hmeta.piInj hdA hB'V hAS hBS hchPi
              have harg' : DHasType env sig w Γ da dA := .conv harg hdA (.symm hEqDom)
              have hρ' : denoteEnv Γ.length (a :: envC) = some (da :: ss) := by
                exact denoteEnvCons ha hρ
              have hSubT : DHasType env sig w Γ (pSubst (envSub (da :: ss)) bodyC) (substTop da B') := by
                rw [← substTopPSubstLift da ss bodyC]
                exact dSubstTopPreservesTyping he hs hdb harg'
              have ⟨dr, hdr, hEqB, hdrT⟩ := ih.evalSound Γ (a :: envC) (da :: ss) bodyC (substTop da B') r hΓ hρ' hSubT happ
              rw [← substTopPSubstLift da ss bodyC] at hEqB
              have hCodEq := dSubstTopPreservesEq he hs hEqCod harg'
              have hBT := dSubstTopPreservesTyping he hs hBS harg
              have hBT' : DHasType env sig w Γ (substTop da B) (.sort l₂') :=
                .conv hBT (.sort l₂') (.symm (.sortLvl hLvB))
              have hBeta : DEqTm env sig w Γ (.app (.lam dA (pSubst (pLift (envSub ss)) bodyC)) da)
                  (substTop da (pSubst (pLift (envSub ss)) bodyC)) (substTop da B') :=
                .beta hdA hdb harg'
              have hTot : DEqTm env sig w Γ (.app (.lam dA (pSubst (pLift (envSub ss)) bodyC)) da) dr (substTop da B) :=
                DEqTm.conv (.trans hBeta hEqB) hBT' hCodEq
              exact ⟨dr, hdr, hTot, DHasType.conv hdrT hBT' hCodEq⟩
    | neu h sp =>
      unfold nbeApplyFuel at happ; cases Option.some.inj happ
      unfold denoteVal at hf
      cases hh : denoteHead Γ.length h with
      | none => rw [hh] at hf; cases hf
      | some h' =>
        cases hs : denoteSpine Γ.length sp with
        | none => rw [hh, hs] at hf; cases hf
        | some sp' =>
          rw [hh, hs] at hf; cases Option.some.inj hf
          have hsp' : denoteSpine Γ.length (sp ++ [a]) = some (sp' ++ [da]) :=
            denoteSpineAppend Γ.length hs (denoteEnvCons ha rfl)
          have hAppT : DHasType env sig w Γ (.app (appList h' sp') da) (substTop da B) := .app hfn harg
          refine ⟨.app (appList h' sp') da, ?_, .refl hAppT, hAppT⟩
          unfold denoteVal; rw [hh, hsp']; dsimp only; rw [appListAppend]; rfl
    | sort _ => nomatch happ
    | pi _ _ => nomatch happ
  -- applyAllSound
  · intro Γ f sp df dsp T r hΓ hf hsp ht happ
    cases sp with
    | nil => cases Option.some.inj happ; cases Option.some.inj hsp; exact ⟨df, hf, .refl ht, ht⟩
    | cons a as =>
      unfold nbeApplyAllFuel at happ
      unfold denoteSpine at hsp
      cases ha : denoteVal Γ.length a with
      | none => rw [ha] at hsp; cases hsp
      | some da =>
        cases has : denoteSpine Γ.length as with
        | none => rw [ha, has] at hsp; cases hsp
        | some das =>
          rw [ha, has] at hsp; cases Option.some.inj hsp
          cases hf' : nbeApplyFuel fuel f a with
          | none => rw [hf'] at happ; cases happ
          | some f' =>
            rw [hf'] at happ; dsimp only at happ
            have hGetApp : ∀ {fn : DTm} {xs : List DTm} {U : DTm},
                DHasType env sig w Γ (appList fn xs) U →
                ∃ W, DHasType env sig w Γ fn W := by
              intro fn xs
              induction xs using listRevInd with
              | nil => intro U hht; exact ⟨U, hht⟩
              | snoc xs x ihxs =>
                intro U hht; rw [appListAppend] at hht
                have ⟨A, B, h1, _, _⟩ := dAppInv hht
                exact ihxs h1
            have ⟨W, hW⟩ := hGetApp (fn := .app df da) (xs := das) ht
            have ⟨A, B, hfn, harg, _⟩ := dAppInv hW
            have ⟨df', hdf', hEq1, hdf'T⟩ := ih.applySound Γ f a df da A B f' hΓ hf ha hfn harg hf'
            have hSubApp : ∀ {fn1 fn2 : DTm} {xs : List DTm} {U : DTm},
                DHasType env sig w Γ (appList fn1 xs) U →
                (∃ V, DHasType env sig w Γ fn1 V ∧ DHasType env sig w Γ fn2 V ∧ DEqTm env sig w Γ fn1 fn2 V) →
                DHasType env sig w Γ (appList fn2 xs) U ∧ DEqTm env sig w Γ (appList fn1 xs) (appList fn2 xs) U := by
              intro fn1 fn2 xs
              induction xs using listRevInd with
              | nil =>
                intro U hht ⟨V, h1, h2, heq⟩
                have hchVU := dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ h1 hht
                exact ⟨dTypeChainApply h2 hchVU, dTypeChainApplyEq heq hchVU⟩
              | snoc xs x ihxs =>
                intro U hht hex
                rw [appListSnoc] at hht
                rw [appListSnoc fn2 xs x, appListSnoc fn1 xs x]
                have ⟨A0, B0, h1, hx, hch0⟩ := dAppInv hht
                have ⟨h2, heq0⟩ := ihxs h1 hex
                exact ⟨dTypeChainApply (DHasType.app h2 hx) hch0,
                  dTypeChainApplyEq (DEqTm.appCong heq0 (.refl hx)) hch0⟩
            have ⟨hNextT, hEqHead⟩ := hSubApp (fn1 := .app df da) (fn2 := df') (xs := das) ht
              ⟨substTop da B, .app hfn harg, hdf'T, hEq1⟩
            have ⟨dr, hdr, hEq2, hdrT⟩ := ih.applyAllSound Γ f' as df' das T r hΓ hdf' has hNextT happ
            exact ⟨dr, hdr, .trans hEqHead hEq2, hdrT⟩
  -- quoteSound
  · intro Γ v dv T q hΓ hv ht hq
    cases v with
    | sort l => cases Option.some.inj hv; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | pi dom cod =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hv; cases hv
      | some dA =>
        cases hc : denoteClo Γ.length cod with
        | none => rw [hd, hc] at hv; cases hv
        | some dB =>
          rw [hd, hc] at hv; cases Option.some.inj hv
          cases hqA : quoteValFuel fuel Γ.length dom with
          | none => rw [hqA] at hq; cases hq
          | some qA =>
            cases hb : nbeInstFuel fuel cod (nFresh Γ.length) with
            | none => rw [hqA, hb] at hq; cases hq
            | some b =>
              rw [hqA, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                have ⟨l₁, l₂, hdA, hdB, hch⟩ := dPiInv ht
                have ⟨hEqA, hqAT⟩ := ih.quoteSound Γ dom dA (.sort l₁) qA hΓ hd hdA hqA
                cases cod with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have hdB' : DHasType env sig w (.bind dA :: Γ)
                        (pSubst (envSub (.var 0 :: ss.map (shift 1 0))) bodyC) (.sort l₂) := by
                      rw [hSub]; exact hdB
                    have ⟨db, hdb, hEq1, hdbT⟩ :=
                      ih.evalSound (.bind dA :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC (.sort l₂) b (.bind hΓ hdA) hρ' hdB' hb
                    rw [hSub] at hEq1
                    have ⟨hEq2, hqBT⟩ := ih.quoteSound (.bind dA :: Γ) b db (.sort l₂) qB (.bind hΓ hdA) hdb hdbT hqB
                    have hEqB : DEqTm env sig w (.bind dA :: Γ)
                        (pSubst (pLift (envSub ss)) bodyC) qB (.sort l₂) := .trans hEq1 hEq2
                    have hqBT' := dCtxConvBind he hs hdA hEqA hqBT
                    exact ⟨dTypeChainApplyEq (.piCong hEqA hEqB) hch,
                      dTypeChainApply (.pi hqAT hqBT') hch⟩
    | lam dom body =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hd : denoteVal Γ.length dom with
      | none => rw [hd] at hv; cases hv
      | some dA =>
        cases hc : denoteClo Γ.length body with
        | none => rw [hd, hc] at hv; cases hv
        | some dB =>
          rw [hd, hc] at hv; cases Option.some.inj hv
          cases hqA : quoteValFuel fuel Γ.length dom with
          | none => rw [hqA] at hq; cases hq
          | some qA =>
            cases hb : nbeInstFuel fuel body (nFresh Γ.length) with
            | none => rw [hqA, hb] at hq; cases hq
            | some b =>
              rw [hqA, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                have ⟨lA, B, hdA, hdb, hch⟩ := dLamInv ht
                have ⟨hEqA, hqAT⟩ := ih.quoteSound Γ dom dA (.sort lA) qA hΓ hd hdA hqA
                cases body with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have hdb' : DHasType env sig w (.bind dA :: Γ)
                        (pSubst (envSub (.var 0 :: ss.map (shift 1 0))) bodyC) B := by
                      rw [hSub]; exact hdb
                    have ⟨db, hdbV, hEq1, hdbT⟩ :=
                      ih.evalSound (.bind dA :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC B b (.bind hΓ hdA) hρ' hdb' hb
                    rw [hSub] at hEq1
                    have ⟨hEq2, hqBT⟩ := ih.quoteSound (.bind dA :: Γ) b db B qB (.bind hΓ hdA) hdbV hdbT hqB
                    have hEqB : DEqTm env sig w (.bind dA :: Γ)
                        (pSubst (pLift (envSub ss)) bodyC) qB B := .trans hEq1 hEq2
                    have hqBT' := dCtxConvBind he hs hdA hEqA hqBT
                    have ⟨_, hBS⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hdA) hdb
                    exact ⟨dTypeChainApplyEq (.lamCong hdA hEqA hEqB) hch,
                      dTypeChainApply (.conv (.lam hqAT hqBT') (.pi hdA hBS) (.symm (.piCong hEqA (.refl hBS)))) hch⟩
    | neu h sp =>
      unfold denoteVal at hv; unfold quoteValFuel at hq
      cases hh : denoteHead Γ.length h with
      | none => rw [hh] at hv; cases hv
      | some dh =>
        cases hs : denoteSpine Γ.length sp with
        | none => rw [hh, hs] at hv; cases hv
        | some dsp =>
          rw [hh, hs] at hv; cases Option.some.inj hv
          cases hqh : quoteHeadFuel fuel Γ.length h with
          | none => rw [hqh] at hq; cases hq
          | some qh =>
            rw [hqh] at hq; dsimp only at hq
            have hLiftHead : ∀ {fn : DTm} {xs : List DTm} {U : DTm},
                DHasType env sig w Γ (appList fn xs) U →
                (fn = dh) →
                DHasType env sig w Γ (appList qh xs) U ∧
                DEqTm env sig w Γ (appList fn xs) (appList qh xs) U := by
              intro fn xs
              induction xs using listRevInd generalizing fn with
              | nil =>
                intro U hht hEq
                subst hEq
                have ⟨heq, hqt⟩ := ih.quoteHeadSound Γ h fn U qh hΓ hh hht hqh
                exact ⟨hqt, heq⟩
              | snoc xs x ihxs =>
                intro U hht hEq
                rw [appListSnoc] at hht
                rw [appListSnoc qh xs x, appListSnoc fn xs x]
                have ⟨A, B, h1, hx, hch⟩ := dAppInv hht
                have ⟨h1', heq1⟩ := ihxs h1 hEq
                exact ⟨dTypeChainApply (DHasType.app h1' hx) hch,
                  dTypeChainApplyEq (DEqTm.appCong heq1 (.refl hx)) hch⟩
            have ⟨hqt0, heq0⟩ := hLiftHead ht rfl
            exact ih.quoteSpineSound Γ qh sp dh dsp T q hΓ hs ht hqt0 heq0 hq
  -- quoteHeadSound
  · intro Γ h dh T q hΓ hh ht hq
    cases h with
    | var lvl =>
      unfold denoteHead at hh; unfold quoteHeadFuel at hq
      cases hb : natBlt lvl Γ.length with
      | false => rw [hb] at hh; cases hh
      | true => rw [hb] at hh hq; cases Option.some.inj hh; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | const _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | ind _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | ctor _ _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | recTm _ _ => cases Option.some.inj hh; cases Option.some.inj hq; exact ⟨.refl ht, ht⟩
    | fix ty clo =>
      unfold denoteHead at hh; unfold quoteHeadFuel at hq
      cases hty : denoteVal Γ.length ty with
      | none => rw [hty] at hh; cases hh
      | some dT =>
        cases hc : denoteClo Γ.length clo with
        | none => rw [hty, hc] at hh; cases hh
        | some dB =>
          rw [hty, hc] at hh; cases Option.some.inj hh
          cases hqT : quoteValFuel fuel Γ.length ty with
          | none => rw [hqT] at hq; cases hq
          | some qT =>
            cases hb : nbeInstFuel fuel clo (nFresh Γ.length) with
            | none => rw [hqT, hb] at hq; cases hq
            | some b =>
              rw [hqT, hb] at hq; dsimp only at hq
              cases hqB : quoteValFuel fuel (Γ.length + 1) b with
              | none => rw [hqB] at hq; cases hq
              | some qB =>
                rw [hqB] at hq; cases Option.some.inj hq
                have ⟨lT, hyun, hdT, hdb, hch⟩ := dFixInv ht
                have ⟨hEqT, hqTT⟩ := ih.quoteSound Γ ty dT (.sort lT) qT hΓ hty hdT hqT
                cases clo with
                | mk envC bodyC =>
                  unfold denoteClo at hc
                  cases hρ : denoteSpine Γ.length envC with
                  | none => rw [hρ] at hc; cases hc
                  | some ss =>
                    rw [hρ] at hc; cases Option.some.inj hc
                    have ⟨hρ', hSub⟩ := erConvDenoteEnvLift Γ.length envC ss bodyC hρ
                    have hdb' : DHasType env sig w (.bind dT :: Γ)
                        (pSubst (envSub (.var 0 :: ss.map (shift 1 0))) bodyC) (shift 1 0 dT) := by
                      rw [hSub]; exact hdb
                    have ⟨db, hdbV, hEq1, hdbT⟩ :=
                      ih.evalSound (.bind dT :: Γ) (nFresh Γ.length :: envC)
                        (.var 0 :: ss.map (shift 1 0)) bodyC (shift 1 0 dT) b (.bind hΓ hdT) hρ' hdb' hb
                    rw [hSub] at hEq1
                    have ⟨hEq2, hqBT⟩ := ih.quoteSound (.bind dT :: Γ) b db (shift 1 0 dT) qB (.bind hΓ hdT) hdbV hdbT hqB
                    have hEqB : DEqTm env sig w (.bind dT :: Γ)
                        (pSubst (pLift (envSub ss)) bodyC) qB (shift 1 0 dT) := .trans hEq1 hEq2
                    have hqBT' := dCtxConvBind he hs hdT hEqT hqBT
                    have hqBT'' : DHasType env sig w (.bind qT :: Γ) qB (shift 1 0 qT) :=
                      .conv hqBT' (dWeakeningHead he hs hqTT) (dWeakeningHeadEq he hs hEqT)
                    exact ⟨dTypeChainApplyEq (.fixCong hyun hdT hEqT hEqB) hch,
                      dTypeChainApply (.conv (.fix hyun hqTT hqBT'') hdT (.symm hEqT)) hch⟩
  -- quoteSpineSound
  · intro Γ f sp df dsp T q hΓ hsp ht hfT heq hq
    cases sp with
    | nil => cases Option.some.inj hsp; cases Option.some.inj hq; exact ⟨heq, hfT⟩
    | cons a as =>
      unfold denoteSpine at hsp; unfold quoteSpineFuel at hq
      cases ha : denoteVal Γ.length a with
      | none => rw [ha] at hsp; cases hsp
      | some da =>
        cases has : denoteSpine Γ.length as with
        | none => rw [ha, has] at hsp; cases hsp
        | some das =>
          rw [ha, has] at hsp; cases Option.some.inj hsp
          cases hqa : quoteValFuel fuel Γ.length a with
          | none => rw [hqa] at hq; cases hq
          | some qa =>
            rw [hqa] at hq; dsimp only at hq
            -- Lift quoteSound of `a` to `qa` across the remaining spine `das`
            have hLiftArg : ∀ {fn : DTm} {xs : List DTm} {U : DTm},
                DHasType env sig w Γ (appList (.app fn da) xs) U →
                DHasType env sig w Γ (appList (.app fn qa) xs) U ∧
                DEqTm env sig w Γ (appList (.app fn da) xs) (appList (.app fn qa) xs) U := by
              intro fn xs
              induction xs using listRevInd with
              | nil =>
                intro U hht
                have ⟨A, B, hfn, hdaT, hch⟩ := dAppInv hht
                have ⟨hEqA, hqaT⟩ := ih.quoteSound Γ a da A qa hΓ ha hdaT hqa
                have ⟨_, hPiV⟩ := dHasTypeValidType he heT hs hsD hΓ hfn
                have ⟨_, _, hAS, hBS, _⟩ := dPiInv hPiV
                have hTyEq := dSubstEqTm hAS hBS hdaT hqaT hEqA
                exact ⟨dTypeChainApply (.conv (.app hfn hqaT) (dSubstTopPreservesTyping he hs hBS hdaT) (.symm hTyEq)) hch,
                  dTypeChainApplyEq (.appCong (.refl hfn) hEqA) hch⟩
              | snoc xs x ihxs =>
                intro U hht
                rw [appListSnoc] at hht
                rw [appListSnoc (.app fn qa) xs x, appListSnoc (.app fn da) xs x]
                have ⟨A, B, h1, hx, hch⟩ := dAppInv hht
                have ⟨h1', heq1⟩ := ihxs h1
                exact ⟨dTypeChainApply (DHasType.app h1' hx) hch,
                  dTypeChainApplyEq (DEqTm.appCong heq1 (.refl hx)) hch⟩
            have ⟨hfT', heqArg⟩ := hLiftArg (fn := f) (xs := das) hfT
            exact ih.quoteSpineSound Γ (.app f qa) as (.app df da) das T q hΓ has ht hfT'
              (.trans heq heqArg) hq

private theorem typedSoundAtAll {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ fuel : Nat, TypedSoundAt env sig w he heT hs hsD hmeta fuel
  | 0 => typedSoundAtZero env sig w he heT hs hsD hmeta
  | fuel + 1 => typedSoundAtStep he heT hs hsD hmeta
      (typedSoundAtAll he heT hs hsD hmeta fuel)

/-- Typed soundness of `nbeEvalFuel` into `DEqTm` and `DHasType`. -/
theorem nbeEvalFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {Γ : List DCtxEntry} {fuel : Nat} {ρ : NEnv} {ss : List DTm} {t T : DTm} {v : NVal}
    (hΓ : DCtxWf env sig w Γ)
    (hρ : denoteEnv Γ.length ρ = some ss)
    (ht : DHasType env sig w Γ (pSubst (envSub ss) t) T)
    (heval : nbeEvalFuel fuel ρ t = some v) :
    ∃ dv, denoteVal Γ.length v = some dv ∧
      DEqTm env sig w Γ (pSubst (envSub ss) t) dv T ∧ DHasType env sig w Γ dv T :=
  (typedSoundAtAll he heT hs hsD hmeta fuel).evalSound Γ ρ ss t T v hΓ hρ ht heval

/-- Typed soundness of `nbeApplyFuel` into `DEqTm` and `DHasType`. -/
theorem nbeApplyFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {Γ : List DCtxEntry} {fuel : Nat} {f a r : NVal} {df da A B : DTm}
    (hΓ : DCtxWf env sig w Γ)
    (hf : denoteVal Γ.length f = some df) (ha : denoteVal Γ.length a = some da)
    (hfn : DHasType env sig w Γ df (.pi A B)) (harg : DHasType env sig w Γ da A)
    (happ : nbeApplyFuel fuel f a = some r) :
    ∃ dr, denoteVal Γ.length r = some dr ∧
      DEqTm env sig w Γ (.app df da) dr (substTop da B) ∧ DHasType env sig w Γ dr (substTop da B) :=
  (typedSoundAtAll he heT hs hsD hmeta fuel).applySound Γ f a df da A B r hΓ hf ha hfn harg happ

/-- Typed soundness of `quoteValFuel` into `DEqTm` and `DHasType`. -/
theorem quoteValFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {Γ : List DCtxEntry} {fuel : Nat} {v : NVal} {dv T q : DTm}
    (hΓ : DCtxWf env sig w Γ)
    (hv : denoteVal Γ.length v = some dv) (ht : DHasType env sig w Γ dv T)
    (hq : quoteValFuel fuel Γ.length v = some q) :
    DEqTm env sig w Γ dv q T ∧ DHasType env sig w Γ q T :=
  (typedSoundAtAll he heT hs hsD hmeta fuel).quoteSound Γ v dv T q hΓ hv ht hq

/-- End-to-end typed soundness of NbE evaluation followed by readback into `DEqTm` and `DHasType`. -/
theorem nbeEvalQuoteSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {Γ : List DCtxEntry} {f₁ f₂ : Nat} {ρ : NEnv} {ss : List DTm} {t T q : DTm} {v : NVal}
    (hΓ : DCtxWf env sig w Γ)
    (hρ : denoteEnv Γ.length ρ = some ss)
    (ht : DHasType env sig w Γ (pSubst (envSub ss) t) T)
    (heval : nbeEvalFuel f₁ ρ t = some v)
    (hq : quoteValFuel f₂ Γ.length v = some q) :
    DEqTm env sig w Γ (pSubst (envSub ss) t) q T ∧ DHasType env sig w Γ q T :=
  let ⟨_, hdv, hEq1, hdvT⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hρ ht heval
  let ⟨hEq2, hqT⟩ := quoteValFuelSound he heT hs hsD hmeta hΓ hdv hdvT hq
  ⟨.trans hEq1 hEq2, hqT⟩

/-- Typed soundness of full `nbeWhnfFuel` (δ + ι, keeping `Hidden`/`Posited` constants and `fix`
    opaque) into `DEqTm` and `DHasType`. -/
theorem nbeWhnfFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ (fuel : Nat) {Γ : List DCtxEntry} {v v' : NVal} {dv T : DTm},
      DCtxWf env sig w Γ →
      denoteVal Γ.length v = some dv →
      DHasType env sig w Γ dv T →
      nbeWhnfFuel env sig fuel Γ.length v = some v' →
      ∃ dv', denoteVal Γ.length v' = some dv' ∧
        DEqTm env sig w Γ dv dv' T ∧ DHasType env sig w Γ dv' T
  | 0, _, _, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .sort l, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .pi d c, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .lam d c, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.var lvl) sp, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.ind tag ls) sp, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.ctor tag ci ls) sp, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.fix ty b) sp, _, _, _, _, hv, ht, hw => by
    cases Option.some.inj hw; exact ⟨_, hv, .refl ht, ht⟩
  | fuel + 1, Γ, .neu (.const id ls) sp, v', dv, T, hΓ, hv, ht, hw => by
    unfold nbeWhnfFuel at hw
    cases hu : sig.unfoldOf id with
    | none => rw [hu] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
    | some body =>
      rw [hu] at hw; dsimp only at hw
      cases hlen : natEqBool ls.length (sig.arity id) with
      | false => rw [hlen] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
      | true =>
        rw [hlen] at hw; dsimp only at hw
        cases hev : nbeEvalFuel fuel [] (instUnivTm (levelAt ls) body) with
        | none => rw [hev] at hw; cases hw
        | some f =>
          rw [hev] at hw; dsimp only at hw
          cases happ : nbeApplyAllFuel fuel f sp with
          | none => rw [happ] at hw; cases hw
          | some mid =>
            rw [happ] at hw; dsimp only at hw
            unfold denoteVal at hv
            cases hsp : denoteSpine Γ.length sp with
            | none =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases hv
            | some dsp =>
              change (match some (DTm.const id ls), denoteSpine Γ.length sp with
                | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
              rw [hsp] at hv; cases Option.some.inj hv
              have hLiftDelta : ∀ {hd : DTm} {sp' : List DTm} {U : DTm},
                  DHasType env sig w Γ (appList hd sp') U → hd = .const id ls →
                  ∃ df, denoteVal Γ.length f = some df ∧
                    DHasType env sig w Γ (appList df sp') U ∧
                    DEqTm env sig w Γ (appList hd sp') (appList df sp') U := by
                intro hd sp'
                induction sp' using listRevInd generalizing hd with
                | nil =>
                  intro U hht hEqHd; subst hEqHd
                  have ⟨hBT, hEq1⟩ := dSubjectReductionDeltaConst he hs hsD hht hu
                  have hcl : isClosedAt 0 (instUnivTm (levelAt ls) body) = true := by
                    have hdef : sig.defOf id = some body := by
                      unfold DSig.unfoldOf at hu
                      cases hh : sig.isHidden id with | true => rw [hh] at hu; cases hu | false => rw [hh] at hu; exact hu
                    exact instUnivClosed (levelAt ls) 0 body (hs.closedDef id body hdef)
                  have hBT' : DHasType env sig w Γ (pSubst (envSub []) (instUnivTm (levelAt ls) body)) U := by
                    rw [pSubstIdOn hcl (fun _ h => absurd h (Nat.not_lt_zero _))]; exact hBT
                  have ⟨df, hdf, hEq2, hDfT⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ rfl hBT' hev
                  rw [pSubstIdOn hcl (fun _ h => absurd h (Nat.not_lt_zero _))] at hEq2
                  exact ⟨df, hdf, hDfT, .trans hEq1 hEq2⟩
                | snoc xs x ih =>
                  intro U hht hEqHd
                  rw [appListSnoc] at hht
                  have ⟨A, B, hfn, hx, hch⟩ := dAppInv hht
                  have ⟨df, hdf, hDfFn, hEqFn⟩ := ih hfn hEqHd
                  refine ⟨df, hdf, ?_, ?_⟩
                  · rw [appListSnoc]; exact dTypeChainApply (DHasType.app hDfFn hx) hch
                  · rw [appListSnoc, appListSnoc]; exact dTypeChainApplyEq (DEqTm.appCong hEqFn (.refl hx)) hch
              have ⟨df, hdf, hDfApp, hEq1⟩ := hLiftDelta ht rfl
              have ⟨dmid, hdmid, hEq2, hMidT⟩ :=
                (typedSoundAtAll he heT hs hsD hmeta fuel).applyAllSound Γ f sp df dsp T mid hΓ hdf hsp hDfApp happ
              have ⟨dv', hdv', hEq3, hDv'T⟩ :=
                nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdmid hMidT hw
              exact ⟨dv', hdv', .trans hEq1 (.trans hEq2 hEq3), hDv'T⟩
  | fuel + 1, Γ, .neu (.recTm tag recLvls) sp, v', dv, T, hΓ, hv, ht, hw => by
    unfold nbeWhnfFuel at hw
    cases henv : env tag with
    | none => rw [henv] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
    | some indD =>
      rw [henv] at hw; dsimp only at hw
      cases hlen : natEqBool recLvls.length (recLevelArity indD) &&
          natEqBool sp.length (indD.params.length + 1 + indD.ctors.length + indD.indices.length + 1) with
      | false => rw [hlen] at hw; cases Option.some.inj hw; exact ⟨dv, hv, .refl ht, ht⟩
      | true =>
        rw [hlen] at hw; dsimp only at hw
        have ⟨hrLenB, hspB⟩ := boolAndTrue hlen
        have hrLen := natEqBoolTrue hrLenB
        have hspLen := natEqBoolTrue hspB
        unfold denoteVal at hv
        cases hsp : denoteSpine Γ.length sp with
        | none =>
          change (match some (DTm.recTm tag recLvls), denoteSpine Γ.length sp with
            | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
          rw [hsp] at hv; cases hv
        | some dsp =>
          change (match some (DTm.recTm tag recLvls), denoteSpine Γ.length sp with
            | some h', some sp' => some (appList h' sp') | _, _ => none) = some dv at hv
          rw [hsp] at hv; cases Option.some.inj hv
          let P := indD.params.length
          let C := indD.ctors.length
          let M := indD.indices.length
          let major := getValOrSort0 sp (P + 1 + C + M)
          have hdmaj : denoteVal Γ.length major = some (getTmOrSort0 dsp (P + 1 + C + M)) :=
            denoteSpineGet Γ.length (P + 1 + C + M) hsp
          cases hwmaj : nbeWhnfFuel env sig fuel Γ.length major with
          | none => rw [hwmaj] at hw; cases hw
          | some majW =>
            rw [hwmaj] at hw
            cases majW with
            | sort _ | pi _ _ | lam _ _ =>
              cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
            | neu mh cargs =>
              cases mh with
              | var _ | const _ _ | ind _ _ | recTm _ _ | fix _ _ =>
                cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
              | ctor tag' ci clvls =>
                dsimp only at hw
                cases htEq : natEqBool tag tag' with
                | false => rw [htEq] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                | true =>
                  rw [htEq] at hw; dsimp only at hw
                  have hTagEq := natEqBoolTrue htEq; subst hTagEq
                  cases hgc : getCtorDesc indD.ctors ci with
                  | none => rw [hgc] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                  | some c =>
                    rw [hgc] at hw; dsimp only at hw
                    cases hcLenB : natEqBool cargs.length (P + c.fields.length) with
                    | false => rw [hcLenB] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                    | true =>
                      rw [hcLenB] at hw; dsimp only at hw
                      have hcLen := natEqBoolTrue hcLenB
                      cases hqp : quoteListFuel fuel Γ.length (listTakeVal P sp) with
                      | none => rw [hqp] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                      | some qp =>
                        cases hqm : quoteValFuel fuel Γ.length (getValOrSort0 sp P) with
                        | none => rw [hqp, hqm] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                        | some qm =>
                          cases hqmin : quoteListFuel fuel Γ.length (listTakeVal C (listDropVal (P + 1) sp)) with
                          | none => rw [hqp, hqm, hqmin] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                          | some qmin =>
                            cases hqf : quoteListFuel fuel Γ.length (listDropVal P cargs) with
                            | none => rw [hqp, hqm, hqmin, hqf] at hw; cases Option.some.inj hw; exact ⟨_, by unfold denoteVal; rw [hsp]; rfl, .refl ht, ht⟩
                            | some qf =>
                              rw [hqp, hqm, hqmin, hqf] at hw; dsimp only at hw
                              let rhsTm := iotaRhs tag ci indD c recLvls qp qm qmin qf
                              cases hevR : nbeEvalFuel fuel (nFreshEnv Γ.length) rhsTm with
                              | none => rw [hevR] at hw; cases hw
                              | some rhsV =>
                                rw [hevR] at hw; dsimp only at hw
                                -- Step 1: reduce major via IH and quote params/motive/minors/fields
                                have hdspLen : dsp.length = P + 1 + C + M + 1 :=
                                  (denoteSpineLen Γ.length hsp).trans hspLen
                                have ⟨params, motive, minors, idxs, majTm, hDecomp, hLP, hLC, hLM⟩ :=
                                  erConvSpineDecomp dsp P C M hdspLen
                                rw [hDecomp] at ht
                                have htMaj : DHasType env sig w Γ
                                    (.app (appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ idxs)) majTm) T := by
                                  rwa [appListAppend] at ht
                                have ⟨A_maj, B_maj, hrecPrefixT, hmajT, hchMaj⟩ := dAppInv htMaj
                                have hdmaj' : denoteVal Γ.length major = some majTm := by
                                  rw [hdmaj, hDecomp]
                                  have hpre : (params ++ [motive] ++ minors ++ idxs).length = P + 1 + C + M := by
                                    rw [listLengthAppend, listLengthAppend, listLengthAppend, hLP, hLC, hLM]
                                    rfl
                                  rw [← hpre]; generalize params ++ [motive] ++ minors ++ idxs = pre
                                  induction pre with | nil => rfl | cons _ _ ih => exact ih
                                have ⟨dmajW, hdmajW, hEqMaj, hdmajWT⟩ :=
                                  nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdmaj' hmajT hwmaj
                                have ⟨_, hrecPiV⟩ := dHasTypeValidType he heT hs hsD hΓ hrecPrefixT
                                have ⟨_, _, hAMajS, hBMajS, _⟩ := dPiInv hrecPiV
                                have hMajTyEq := dSubstEqTm hAMajS hBMajS hmajT hdmajWT hEqMaj
                                have hStep1T : DHasType env sig w Γ
                                    (appList (.recTm tag recLvls)
                                      (params ++ [motive] ++ minors ++ idxs ++ [dmajW])) T := by
                                  rw [appListAppend]
                                  exact dTypeChainApply
                                    (.conv (.app hrecPrefixT hdmajWT) (dSubstTopPreservesTyping he hs hBMajS hmajT) (.symm hMajTyEq))
                                    hchMaj
                                have hStep1Eq : DEqTm env sig w Γ
                                    (appList (.recTm tag recLvls) dsp)
                                    (appList (.recTm tag recLvls)
                                      (params ++ [motive] ++ minors ++ idxs ++ [dmajW])) T := by
                                  rw [hDecomp, appListAppend (xs := params ++ [motive] ++ minors ++ idxs),
                                      appListAppend (xs := params ++ [motive] ++ minors ++ idxs)]
                                  change DEqTm env sig w Γ
                                    (.app (appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ idxs)) majTm)
                                    (.app (appList (.recTm tag recLvls) (params ++ [motive] ++ minors ++ idxs)) dmajW) T
                                  exact dTypeChainApplyEq (.appCong (.refl hrecPrefixT) hEqMaj) hchMaj
                                -- Step 2: quote list elements in-place
                                have hQuoteListTyped : ∀ {vs : List NVal} {ds qs : List DTm}
                                    {pre suf : List DTm} {f : DTm} {U : DTm},
                                    denoteSpine Γ.length vs = some ds →
                                    quoteListFuel fuel Γ.length vs = some qs →
                                    DHasType env sig w Γ (appList f (pre ++ ds ++ suf)) U →
                                    DHasType env sig w Γ (appList f (pre ++ qs ++ suf)) U ∧
                                    DEqTm env sig w Γ (appList f (pre ++ ds ++ suf)) (appList f (pre ++ qs ++ suf)) U := by
                                  intro vs
                                  induction vs with
                                  | nil =>
                                    intro ds qs pre suf f U hds hqs hht
                                    cases Option.some.inj hds; cases Option.some.inj hqs
                                    exact ⟨hht, .refl hht⟩
                                  | cons x xs ihvs =>
                                    intro ds qs pre suf f U hds hqs hht
                                    unfold denoteSpine at hds; unfold quoteListFuel at hqs
                                    cases hx : denoteVal Γ.length x with
                                    | none => rw [hx] at hds; cases hds
                                    | some dx =>
                                      cases hxs : denoteSpine Γ.length xs with
                                      | none => rw [hx, hxs] at hds; cases hds
                                      | some dxs =>
                                        cases hqx : quoteValFuel fuel Γ.length x with
                                        | none => rw [hqx] at hqs; cases hqs
                                        | some qx =>
                                          cases hqxs : quoteListFuel fuel Γ.length xs with
                                          | none => rw [hqx, hqxs] at hqs; cases hqs
                                          | some qxs =>
                                            rw [hx, hxs] at hds; rw [hqx, hqxs] at hqs
                                            cases Option.some.inj hds; cases Option.some.inj hqs
                                            have hLiftOne : ∀ {fn : DTm} {xs' : List DTm} {V : DTm},
                                                DHasType env sig w Γ (appList (.app fn dx) xs') V →
                                                DHasType env sig w Γ (appList (.app fn qx) xs') V ∧
                                                DEqTm env sig w Γ (appList (.app fn dx) xs') (appList (.app fn qx) xs') V := by
                                              intro fn xs'
                                              induction xs' using listRevInd with
                                              | nil =>
                                                intro V hv0
                                                have ⟨A0, B0, hfn0, hdxT, hch0⟩ := dAppInv hv0
                                                have ⟨heqx, hqxT⟩ := quoteValFuelSound he heT hs hsD hmeta hΓ hx hdxT hqx
                                                have ⟨_, hPi0V⟩ := dHasTypeValidType he heT hs hsD hΓ hfn0
                                                have ⟨_, _, hA0S, hB0S, _⟩ := dPiInv hPi0V
                                                have hTyEq0 := dSubstEqTm hA0S hB0S hdxT hqxT heqx
                                                exact ⟨dTypeChainApply
                                                    (.conv (.app hfn0 hqxT) (dSubstTopPreservesTyping he hs hB0S hdxT) (.symm hTyEq0)) hch0,
                                                  dTypeChainApplyEq (.appCong (.refl hfn0) heqx) hch0⟩
                                              | snoc xs' x' ihx =>
                                                intro V hv0
                                                rw [appListSnoc] at hv0
                                                rw [appListSnoc (.app fn qx) xs' x', appListSnoc (.app fn dx) xs' x']
                                                have ⟨A0, B0, h1, hx', hch0⟩ := dAppInv hv0
                                                have ⟨h1', heq1⟩ := ihx h1
                                                exact ⟨dTypeChainApply (DHasType.app h1' hx') hch0,
                                                  dTypeChainApplyEq (DEqTm.appCong heq1 (.refl hx')) hch0⟩
                                            have h1 : appList f (pre ++ dx :: dxs ++ suf) =
                                                appList (.app (appList f pre) dx) (dxs ++ suf) := by
                                              rw [show pre ++ dx :: dxs ++ suf = pre ++ ([dx] ++ (dxs ++ suf)) by
                                                    rw [listAppendAssocLocal pre (dx :: dxs) suf, List.cons_append,
                                                        ← List.singleton_append],
                                                  appListAppend]; rfl
                                            have h2 : appList f (pre ++ qx :: dxs ++ suf) =
                                                appList (.app (appList f pre) qx) (dxs ++ suf) := by
                                              rw [show pre ++ qx :: dxs ++ suf = pre ++ ([qx] ++ (dxs ++ suf)) by
                                                    rw [listAppendAssocLocal pre (qx :: dxs) suf, List.cons_append,
                                                        ← List.singleton_append],
                                                  appListAppend]; rfl
                                            rw [h1] at hht
                                            have ⟨hMidT, hMidEq⟩ := hLiftOne (fn := appList f pre) (xs' := dxs ++ suf) hht
                                            rw [← h2] at hMidT hMidEq
                                            rw [← h1] at hMidEq
                                            have hMidT' : DHasType env sig w Γ (appList f ((pre ++ [qx]) ++ dxs ++ suf)) U := by
                                              have hEqL : (pre ++ [qx]) ++ dxs ++ suf = pre ++ qx :: dxs ++ suf := by
                                                rw [listAppendAssocLocal pre [qx] dxs, List.singleton_append]
                                              rwa [hEqL]
                                            have ⟨hFinT, hFinEq⟩ := ihvs (pre := pre ++ [qx]) (suf := suf) hxs hqxs hMidT'
                                            have hEqL : (pre ++ [qx]) ++ dxs ++ suf = pre ++ qx :: dxs ++ suf := by
                                              rw [listAppendAssocLocal pre [qx] dxs, List.singleton_append]
                                            have hEqR : (pre ++ [qx]) ++ qxs ++ suf = pre ++ qx :: qxs ++ suf := by
                                              rw [listAppendAssocLocal pre [qx] qxs, List.singleton_append]
                                            rw [hEqR] at hFinT hFinEq
                                            rw [hEqL] at hFinEq
                                            exact ⟨hFinT, .trans hMidEq hFinEq⟩
                                have hdp : denoteSpine Γ.length (listTakeVal P sp) = some params := by
                                  have h1 := denoteSpineTake Γ.length P hsp
                                  rw [hDecomp] at h1
                                  have hTakeP : listTake P (params ++ [motive] ++ minors ++ idxs ++ [majTm]) = params := by
                                    rw [← hLP, listAppendAssocLocal, listAppendAssocLocal, listAppendAssocLocal]
                                    exact listTakeAppendExact params _
                                  rw [hTakeP] at h1; exact h1
                                have ⟨hP_T, hP_Eq⟩ := hQuoteListTyped (f := .recTm tag recLvls) (U := T)
                                  (pre := []) (suf := [motive] ++ minors ++ idxs ++ [dmajW])
                                  hdp hqp (by
                                    rw [List.nil_append, ← listAppendAssocLocal, ← listAppendAssocLocal, ← listAppendAssocLocal]
                                    exact hStep1T)
                                have hdm : denoteVal Γ.length (getValOrSort0 sp P) = some motive := by
                                  have h1 := denoteSpineGet Γ.length P hsp
                                  rw [hDecomp] at h1
                                  have hget : ∀ (ps : List DTm),
                                      getTmOrSort0 (ps ++ [motive] ++ minors ++ idxs ++ [majTm]) ps.length = motive := by
                                    intro ps; induction ps with
                                    | nil => rfl
                                    | cons _ _ ih => exact ih
                                  rw [← hLP, hget params] at h1
                                  rw [hLP] at h1; exact h1
                                have hM_Lift : DHasType env sig w Γ
                                      (appList (.recTm tag recLvls) (qp ++ [qm] ++ minors ++ idxs ++ [dmajW])) T ∧
                                    DEqTm env sig w Γ
                                      (appList (.recTm tag recLvls) (qp ++ [motive] ++ minors ++ idxs ++ [dmajW]))
                                      (appList (.recTm tag recLvls) (qp ++ [qm] ++ minors ++ idxs ++ [dmajW])) T := by
                                  have hdm1 : denoteSpine Γ.length [getValOrSort0 sp P] = some [motive] :=
                                    denoteEnvCons hdm rfl
                                  have hqm1 : quoteListFuel fuel Γ.length [getValOrSort0 sp P] = some [qm] := by
                                    unfold quoteListFuel; rw [hqm]; rfl
                                  have h1 := hQuoteListTyped (f := .recTm tag recLvls) (U := T)
                                    (pre := qp) (suf := minors ++ idxs ++ [dmajW])
                                    hdm1 hqm1 (by
                                      have hEq : qp ++ [motive] ++ (minors ++ idxs ++ [dmajW]) =
                                          [] ++ qp ++ ([motive] ++ minors ++ idxs ++ [dmajW]) := by
                                        rw [List.nil_append, listAppendAssocLocal qp [motive] (minors ++ idxs ++ [dmajW]),
                                            List.singleton_append,
                                            show ([motive] ++ minors) ++ idxs ++ [dmajW] =
                                              motive :: (minors ++ idxs ++ [dmajW]) by
                                                rw [List.singleton_append, List.cons_append, List.cons_append]]
                                      rw [hEq]; exact hP_T)
                                  refine ⟨?_, ?_⟩
                                  · have hEq : qp ++ [qm] ++ minors ++ idxs ++ [dmajW] =
                                        qp ++ [qm] ++ (minors ++ idxs ++ [dmajW]) := by
                                      rw [listAppendAssocLocal (qp ++ [qm]) minors idxs,
                                          listAppendAssocLocal (qp ++ [qm]) (minors ++ idxs) [dmajW]]
                                    rw [hEq]; exact h1.1
                                  · have hEqL : qp ++ [motive] ++ minors ++ idxs ++ [dmajW] =
                                        qp ++ [motive] ++ (minors ++ idxs ++ [dmajW]) := by
                                      rw [listAppendAssocLocal (qp ++ [motive]) minors idxs,
                                          listAppendAssocLocal (qp ++ [motive]) (minors ++ idxs) [dmajW]]
                                    have hEqR : qp ++ [qm] ++ minors ++ idxs ++ [dmajW] =
                                        qp ++ [qm] ++ (minors ++ idxs ++ [dmajW]) := by
                                      rw [listAppendAssocLocal (qp ++ [qm]) minors idxs,
                                          listAppendAssocLocal (qp ++ [qm]) (minors ++ idxs) [dmajW]]
                                    rw [hEqL, hEqR]; exact h1.2
                                have hdmin : denoteSpine Γ.length (listTakeVal C (listDropVal (P + 1) sp)) = some minors := by
                                  have h1 := denoteSpineTake Γ.length C (denoteSpineDrop Γ.length (P + 1) hsp)
                                  rw [hDecomp] at h1
                                  have hDropEq : listDropDTm (P + 1) (params ++ [motive] ++ minors ++ idxs ++ [majTm]) =
                                      minors ++ idxs ++ [majTm] := by
                                    have hlenPM : P + 1 = (params ++ [motive]).length := by rw [listLengthAppend, hLP]; rfl
                                    rw [hlenPM, show params ++ [motive] ++ minors ++ idxs ++ [majTm] =
                                      (params ++ [motive]) ++ (minors ++ idxs ++ [majTm]) by
                                        rw [listAppendAssocLocal (params ++ [motive]) minors idxs,
                                            listAppendAssocLocal (params ++ [motive]) (minors ++ idxs) [majTm]]]
                                    exact listDropAppendExact (params ++ [motive]) (minors ++ idxs ++ [majTm])
                                  have hTakeM : listTake C (minors ++ idxs ++ [majTm]) = minors := by
                                    rw [← hLC, listAppendAssocLocal minors idxs [majTm]]
                                    exact listTakeAppendExact minors (idxs ++ [majTm])
                                  rw [hDropEq, hTakeM] at h1; exact h1
                                have ⟨hMin_T, hMin_Eq⟩ := hQuoteListTyped (f := .recTm tag recLvls) (U := T)
                                  (pre := qp ++ [qm]) (suf := idxs ++ [dmajW])
                                  hdmin hqmin (by
                                    rw [← listAppendAssocLocal (qp ++ [qm] ++ minors) idxs [dmajW]]
                                    exact hM_Lift.1)
                                -- Decompose dmajW as appList (.ctor tag ci clvls) (cparams ++ fields)
                                unfold denoteVal at hdmajW
                                cases hdcargs : denoteSpine Γ.length cargs with
                                | none =>
                                  change (match some (DTm.ctor tag ci clvls), denoteSpine Γ.length cargs with
                                    | some h', some sp' => some (appList h' sp') | _, _ => none) = some dmajW at hdmajW
                                  rw [hdcargs] at hdmajW; cases hdmajW
                                | some dcargs =>
                                  change (match some (DTm.ctor tag ci clvls), denoteSpine Γ.length cargs with
                                    | some h', some sp' => some (appList h' sp') | _, _ => none) = some dmajW at hdmajW
                                  rw [hdcargs] at hdmajW; cases Option.some.inj hdmajW
                                  have hdcLen : dcargs.length = P + c.fields.length :=
                                    (denoteSpineLen Γ.length hdcargs).trans hcLen
                                  have hCpSplit : ∃ cparams fields, dcargs = cparams ++ fields ∧
                                      cparams.length = P ∧ fields.length = c.fields.length := by
                                    have hTake : (listTake P dcargs).length = P :=
                                      listTakeLenLe P dcargs (by rw [hdcLen]; exact Nat.le_add_right P _)
                                    have hEqSplit : ∀ n (xs : List DTm), xs = listTake n xs ++ listDropDTm n xs := by
                                      intro n; induction n with
                                      | zero => intro xs; rfl
                                      | succ n ih => intro xs; cases xs with | nil => rfl | cons x xs => exact congrArg (List.cons x) (ih xs)
                                    have hDrop : (listDropDTm P dcargs).length = c.fields.length := by
                                      have h1 := congrArg List.length (hEqSplit P dcargs)
                                      rw [listLengthAppend, hTake, hdcLen] at h1
                                      exact natAddLeftCancelLocal h1.symm
                                    exact ⟨listTake P dcargs, listDropDTm P dcargs, hEqSplit P dcargs, hTake, hDrop⟩
                                  have ⟨cparams, fields, hdcSplit, hCP, hFL⟩ := hCpSplit
                                  have hdf : denoteSpine Γ.length (listDropVal P cargs) = some fields := by
                                    have h1 := denoteSpineDrop Γ.length P hdcargs
                                    rw [hdcSplit, ← hCP, listDropAppendExact, hCP] at h1; exact h1
                                  have hMin_T' : DHasType env sig w Γ
                                      (appList (.recTm tag recLvls)
                                        (qp ++ [qm] ++ qmin ++ idxs ++
                                          [appList (.ctor tag ci clvls) (cparams ++ fields)])) T := by
                                    rw [← hdcSplit]
                                    rw [listAppendAssocLocal (qp ++ [qm] ++ qmin) idxs [appList (.ctor tag ci clvls) dcargs]]
                                    exact hMin_T
                                  have hMin_T'' : DHasType env sig w Γ
                                      (.app (appList (.recTm tag recLvls) (qp ++ [qm] ++ qmin ++ idxs))
                                        (appList (.ctor tag ci clvls) (cparams ++ fields))) T := by
                                    rwa [appListAppend] at hMin_T'
                                  have ⟨A_c, B_c, hpreT, hcT, hchC⟩ := dAppInv hMin_T''
                                  have ⟨hcQ_T, hcQ_Eq⟩ := hQuoteListTyped (f := .ctor tag ci clvls) (U := A_c)
                                    (pre := cparams) (suf := []) hdf hqf (by rw [listAppendNil]; exact hcT)
                                  rw [listAppendNilLocal (cparams ++ qf)] at hcQ_T hcQ_Eq
                                  rw [listAppendNilLocal (cparams ++ fields)] at hcQ_Eq
                                  have ⟨_, hprePiV⟩ := dHasTypeValidType he heT hs hsD hΓ hpreT
                                  have ⟨_, _, hAcS, hBcS, _⟩ := dPiInv hprePiV
                                  have hCTyEq := dSubstEqTm hAcS hBcS hcT hcQ_T hcQ_Eq
                                  have hFinLHS_T : DHasType env sig w Γ
                                      (appList (.recTm tag recLvls)
                                        (qp ++ [qm] ++ qmin ++ idxs ++
                                          [appList (.ctor tag ci clvls) (cparams ++ qf)])) T := by
                                    rw [appListAppend]
                                    exact dTypeChainApply
                                      (.conv (.app hpreT hcQ_T)
                                        (dSubstTopPreservesTyping he hs hBcS hcT) (.symm hCTyEq))
                                      hchC
                                  have hFinLHS_Eq : DEqTm env sig w Γ
                                      (appList (.recTm tag recLvls)
                                        (qp ++ [qm] ++ qmin ++ idxs ++
                                          [appList (.ctor tag ci clvls) (cparams ++ fields)]))
                                      (appList (.recTm tag recLvls)
                                        (qp ++ [qm] ++ qmin ++ idxs ++
                                          [appList (.ctor tag ci clvls) (cparams ++ qf)])) T := by
                                    rw [appListAppend (xs := qp ++ [qm] ++ qmin ++ idxs),
                                        appListAppend (xs := qp ++ [qm] ++ qmin ++ idxs)]
                                    change DEqTm env sig w Γ
                                      (.app (appList (.recTm tag recLvls) (qp ++ [qm] ++ qmin ++ idxs))
                                        (appList (.ctor tag ci clvls) (cparams ++ fields)))
                                      (.app (appList (.recTm tag recLvls) (qp ++ [qm] ++ qmin ++ idxs))
                                        (appList (.ctor tag ci clvls) (cparams ++ qf))) T
                                    exact dTypeChainApplyEq (.appCong (.refl hpreT) hcQ_Eq) hchC
                                  have hqPLen : qp.length = P := by
                                    have h1 := quoteListFuelClosedAt hqp
                                    have h2 : ∀ {vs : List NVal} {ds qs : List DTm},
                                        denoteSpine Γ.length vs = some ds → quoteListFuel fuel Γ.length vs = some qs →
                                        qs.length = ds.length := by
                                      intro vs; induction vs with
                                      | nil => intro ds qs h1 h2; cases Option.some.inj h1; cases Option.some.inj h2; rfl
                                      | cons _ _ ih =>
                                        intro ds qs h1 h2; unfold denoteSpine at h1; unfold quoteListFuel at h2
                                        cases ha0 : denoteVal Γ.length _ with | none => rw [ha0] at h1; cases h1 | some _ =>
                                        cases hb0 : denoteSpine Γ.length _ with | none => rw [ha0, hb0] at h1; cases h1 | some _ =>
                                        cases hc0 : quoteValFuel fuel Γ.length _ with | none => rw [hc0] at h2; cases h2 | some _ =>
                                        cases hd0 : quoteListFuel fuel Γ.length _ with | none => rw [hc0, hd0] at h2; cases h2 | some _ =>
                                        rw [ha0, hb0] at h1; rw [hc0, hd0] at h2; cases Option.some.inj h1; cases Option.some.inj h2
                                        exact congrArg Nat.succ (ih hb0 hd0)
                                    exact (h2 hdp hqp).trans hLP
                                  have hqMinLen : qmin.length = C := by
                                    have h2 : ∀ {vs : List NVal} {ds qs : List DTm},
                                        denoteSpine Γ.length vs = some ds → quoteListFuel fuel Γ.length vs = some qs →
                                        qs.length = ds.length := by
                                      intro vs; induction vs with
                                      | nil => intro ds qs h1 h2; cases Option.some.inj h1; cases Option.some.inj h2; rfl
                                      | cons _ _ ih =>
                                        intro ds qs h1 h2; unfold denoteSpine at h1; unfold quoteListFuel at h2
                                        cases ha0 : denoteVal Γ.length _ with | none => rw [ha0] at h1; cases h1 | some _ =>
                                        cases hb0 : denoteSpine Γ.length _ with | none => rw [ha0, hb0] at h1; cases h1 | some _ =>
                                        cases hc0 : quoteValFuel fuel Γ.length _ with | none => rw [hc0] at h2; cases h2 | some _ =>
                                        cases hd0 : quoteListFuel fuel Γ.length _ with | none => rw [hc0, hd0] at h2; cases h2 | some _ =>
                                        rw [ha0, hb0] at h1; rw [hc0, hd0] at h2; cases Option.some.inj h1; cases Option.some.inj h2
                                        exact congrArg Nat.succ (ih hb0 hd0)
                                    exact (h2 hdmin hqmin).trans hLC
                                  have hqFLen : qf.length = c.fields.length := by
                                    have h2 : ∀ {vs : List NVal} {ds qs : List DTm},
                                        denoteSpine Γ.length vs = some ds → quoteListFuel fuel Γ.length vs = some qs →
                                        qs.length = ds.length := by
                                      intro vs; induction vs with
                                      | nil => intro ds qs h1 h2; cases Option.some.inj h1; cases Option.some.inj h2; rfl
                                      | cons _ _ ih =>
                                        intro ds qs h1 h2; unfold denoteSpine at h1; unfold quoteListFuel at h2
                                        cases ha0 : denoteVal Γ.length _ with | none => rw [ha0] at h1; cases h1 | some _ =>
                                        cases hb0 : denoteSpine Γ.length _ with | none => rw [ha0, hb0] at h1; cases h1 | some _ =>
                                        cases hc0 : quoteValFuel fuel Γ.length _ with | none => rw [hc0] at h2; cases h2 | some _ =>
                                        cases hd0 : quoteListFuel fuel Γ.length _ with | none => rw [hc0, hd0] at h2; cases h2 | some _ =>
                                        rw [ha0, hb0] at h1; rw [hc0, hd0] at h2; cases Option.some.inj h1; cases Option.some.inj h2
                                        exact congrArg Nat.succ (ih hb0 hd0)
                                    exact (h2 hdf hqf).trans hFL
                                  have ⟨hRhsT, hIotaEq⟩ := hmeta.iotaSR tag ci indD c recLvls clvls
                                    qp qmin idxs cparams qf qm T henv hgc hrLen hqPLen hqMinLen hLM hCP hqFLen hFinLHS_T
                                  have hRhsId : pSubst (envSub (freshVars Γ.length)) rhsTm = rhsTm :=
                                    pSubstIdOn (iotaRhsClosedAt (he tag indD henv) hgc
                                      (quoteListFuelClosedAt hqp) (quoteValFuelClosedAt hqm)
                                      (quoteListFuelClosedAt hqmin) (quoteListFuelClosedAt hqf)
                                      hqPLen hqMinLen hqFLen) (fun _ h => envSubFresh h)
                                  have hRhsT' : DHasType env sig w Γ (pSubst (envSub (freshVars Γ.length)) rhsTm) T := by
                                    rw [hRhsId]; exact hRhsT
                                  have ⟨drhsV, hdrhsV, hEqR, hdrhsVT⟩ :=
                                    nbeEvalFuelSound he heT hs hsD hmeta hΓ (denoteEnvFresh Γ.length) hRhsT' hevR
                                  rw [hRhsId] at hEqR
                                  have ⟨dv', hdv', hEqRest, hDv'T⟩ :=
                                    nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdrhsV hdrhsVT hw
                                  refine ⟨dv', hdv',
                                    .trans hStep1Eq (.trans (by
                                        have hL : [] ++ params ++ ([motive] ++ minors ++ idxs ++ [appList (.ctor tag ci clvls) dcargs]) =
                                            params ++ [motive] ++ minors ++ idxs ++ [appList (.ctor tag ci clvls) dcargs] := by
                                          rw [List.nil_append, listAppendAssocLocal params [motive] minors,
                                              listAppendAssocLocal params ([motive] ++ minors) idxs,
                                              listAppendAssocLocal params ([motive] ++ minors ++ idxs) [appList (.ctor tag ci clvls) dcargs]]
                                        have hR : [] ++ qp ++ ([motive] ++ minors ++ idxs ++ [appList (.ctor tag ci clvls) dcargs]) =
                                            qp ++ [motive] ++ minors ++ idxs ++ [appList (.ctor tag ci clvls) dcargs] := by
                                          rw [List.nil_append, listAppendAssocLocal qp [motive] minors,
                                              listAppendAssocLocal qp ([motive] ++ minors) idxs,
                                              listAppendAssocLocal qp ([motive] ++ minors ++ idxs) [appList (.ctor tag ci clvls) dcargs]]
                                        rw [hL, hR] at hP_Eq; exact hP_Eq)
                                      (.trans hM_Lift.2
                                        (.trans (by
                                            rw [← hdcSplit]
                                            rw [listAppendAssocLocal (qp ++ [qm] ++ minors) idxs [appList (.ctor tag ci clvls) dcargs],
                                                listAppendAssocLocal (qp ++ [qm] ++ qmin) idxs [appList (.ctor tag ci clvls) dcargs]]
                                            exact hMin_Eq)
                                          (.trans hFinLHS_Eq (.trans hIotaEq (.trans hEqR hEqRest)))))),
                                    hDv'T⟩

/-- Helper: neutral head equality preserves `DEqTm` for matching heads. -/
private theorem shiftClosedZeroLocal (d : Nat) :
    ∀ {c : Nat} {t : DTm}, isClosedAt c t = true → shift d c t = t
  | c, .var k, ht => by
    have hlt := natBltTrueLt ht
    show (match natBle c k with | true => DTm.var (k + d) | false => DTm.var k) = DTm.var k
    have hge : natBle c k = false := by
      cases hb : natBle c k with
      | false => rfl
      | true =>
        have hle := natBleTrueLe hb
        exact absurd hlt (Nat.not_lt_of_ge hle)
    rw [hge]
  | _, .sort _, _ | _, .const _ _, _ | _, .ind _ _, _ | _, .ctor _ _ _, _ | _, .recTm _ _, _ => rfl
  | c, .pi a b, ht => by
    have ⟨ha, hb⟩ := boolAndTrue ht
    exact congr2 DTm.pi (shiftClosedZeroLocal d ha) (shiftClosedZeroLocal d hb)
  | c, .lam a b, ht => by
    have ⟨ha, hb⟩ := boolAndTrue ht
    exact congr2 DTm.lam (shiftClosedZeroLocal d ha) (shiftClosedZeroLocal d hb)
  | c, .app f a, ht => by
    have ⟨hf, ha⟩ := boolAndTrue ht
    exact congr2 DTm.app (shiftClosedZeroLocal d hf) (shiftClosedZeroLocal d ha)
  | c, .letBind ty v b, ht => by
    have ⟨h12, hb⟩ := boolAndTrue ht
    have ⟨ht', hv'⟩ := boolAndTrue h12
    exact congr3 DTm.letBind (shiftClosedZeroLocal d ht') (shiftClosedZeroLocal d hv') (shiftClosedZeroLocal d hb)
  | c, .fix ty b, ht => by
    have ⟨ht', hb⟩ := boolAndTrue ht
    exact congr2 DTm.fix (shiftClosedZeroLocal d ht') (shiftClosedZeroLocal d hb)

private theorem dWeakeningClosedEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {t u T : DTm} (h : DEqTm env sig w [] t u T) (Γ : List DCtxEntry)
    (ht : isClosedAt 0 t = true) (hu : isClosedAt 0 u = true) (hT : isClosedAt 0 T = true) :
    DEqTm env sig w Γ t u T := by
  have h1 := dWeakeningEq he hs h Γ
  rw [listAppendNil, shiftClosedZeroLocal Γ.length ht, shiftClosedZeroLocal Γ.length hu,
      shiftClosedZeroLocal Γ.length hT] at h1
  exact h1

private theorem instLevelCompLocal (sub₁ sub₂ : Nat → XingLevel) :
    ∀ l : XingLevel, instLevel sub₁ (instLevel sub₂ l) = instLevel (fun k => instLevel sub₁ (sub₂ k)) l
  | .zero => rfl
  | .param _ => rfl
  | .succ a => congrArg XingLevel.succ (instLevelCompLocal sub₁ sub₂ a)
  | .max a b => by
    change XingLevel.max _ _ = XingLevel.max _ _
    rw [instLevelCompLocal sub₁ sub₂ a, instLevelCompLocal sub₁ sub₂ b]
  | .imax a b => by
    change XingLevel.imax _ _ = XingLevel.imax _ _
    rw [instLevelCompLocal sub₁ sub₂ a, instLevelCompLocal sub₁ sub₂ b]

private theorem instLevelEqCongrLocal {sub₁ sub₂ : Nat → XingLevel}
    (hs : ∀ k, LevelEq (sub₁ k) (sub₂ k)) :
    ∀ l : XingLevel, LevelEq (instLevel sub₁ l) (instLevel sub₂ l)
  | .zero => levelEqRefl .zero
  | .param k => hs k
  | .succ a => levelEqSucc (instLevelEqCongrLocal hs a)
  | .max a b => levelEqMax (instLevelEqCongrLocal hs a) (instLevelEqCongrLocal hs b)
  | .imax a b => levelEqImax (instLevelEqCongrLocal hs a) (instLevelEqCongrLocal hs b)

private theorem instLevelListEqCongrLocal {sub₁ sub₂ : Nat → XingLevel}
    (hs : ∀ k, LevelEq (sub₁ k) (sub₂ k)) :
    ∀ ls : List XingLevel, LevelListEq (ls.map (instLevel sub₁)) (ls.map (instLevel sub₂))
  | [] => .nil
  | l :: ls => .cons (instLevelEqCongrLocal hs l) (instLevelListEqCongrLocal hs ls)

private theorem instUnivTmLevelAtLocal (sub : Nat → XingLevel) (lvls : List XingLevel) :
    ∀ t : DTm, instUnivTm sub (instUnivTm (levelAt lvls) t) = instUnivTm (levelAt (lvls.map (instLevel sub))) t := by
  have hfn : ∀ k, instLevel sub (levelAt lvls k) = levelAt (lvls.map (instLevel sub)) k := by
    intro k; induction lvls generalizing k with
    | nil => cases k <;> rfl
    | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k
  have hL : ∀ l : XingLevel, instLevel sub (instLevel (levelAt lvls) l) =
      instLevel (levelAt (lvls.map (instLevel sub))) l := by
    intro l; rw [instLevelCompLocal]
    induction l with
    | zero => rfl
    | param k => exact hfn k
    | succ a ih => exact congrArg XingLevel.succ ih
    | max a b iha ihb => change XingLevel.max _ _ = XingLevel.max _ _; rw [iha, ihb]
    | imax a b iha ihb => change XingLevel.imax _ _ = XingLevel.imax _ _; rw [iha, ihb]
  have hLs : ∀ ls : List XingLevel, (ls.map (instLevel (levelAt lvls))).map (instLevel sub) =
      ls.map (instLevel (levelAt (lvls.map (instLevel sub)))) := by
    intro ls; induction ls with | nil => rfl | cons x xs ih => exact congr2 List.cons (hL x) ih
  intro t
  induction t with
  | var _ => rfl
  | sort l => exact congrArg DTm.sort (hL l)
  | const id ls => exact congrArg (DTm.const id) (hLs ls)
  | ind tag ls => exact congrArg (DTm.ind tag) (hLs ls)
  | ctor tag ci ls => exact congrArg (DTm.ctor tag ci) (hLs ls)
  | recTm tag ls => exact congrArg (DTm.recTm tag) (hLs ls)
  | pi a b iha ihb => exact congr2 DTm.pi iha ihb
  | lam a b iha ihb => exact congr2 DTm.lam iha ihb
  | app f a ihf iha => exact congr2 DTm.app ihf iha
  | letBind ty v b iht ihv ihb =>
    exact congr3 DTm.letBind iht ihv ihb
  | fix ty b iht ihb => exact congr2 DTm.fix iht ihb

/-- Pointwise level-equal universe substitutions produce `DEqTm`-convertible instances of any
    well-typed term. -/
private theorem dInstUnivLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {sub₁ sub₂ : Nat → XingLevel} (hsub : ∀ k, LevelEq (sub₁ k) (sub₂ k)) :
    ∀ {Γ : List DCtxEntry} {t T : DTm},
      DHasType env sig w Γ t T →
      DEqTm env sig w (instUnivCtx sub₁ Γ) (instUnivTm sub₁ t) (instUnivTm sub₂ t) (instUnivTm sub₁ T)
  | Γ, _, _, .var hk => .refl (.var (lookupTyInstUniv sub₁ Γ _ _ hk))
  | _, _, _, .sort l => .sortLvl (instLevelEqCongrLocal hsub l)
  | _, _, _, .const id ls ty hty hlen hw => by
    rw [instUnivTmLevelAtLocal sub₁ ls ty]
    exact .constLvl id ty hty ((listMapLen (instLevel sub₁) ls).trans hlen)
      (instLevelListEqCongrLocal hsub ls) hw
  | _, _, _, .ind tag lvls d hd hlen => by
    rw [instUnivIndArity sub₁ d lvls]
    exact .indLvl tag d hd ((listMapLen (instLevel sub₁) lvls).trans hlen)
      (instLevelListEqCongrLocal hsub lvls)
  | _, _, _, .ctor tag ci lvls d c hd hc hlen => by
    rw [instUnivCtorType sub₁ tag d c lvls]
    exact .ctorLvl tag ci d c hd hc ((listMapLen (instLevel sub₁) lvls).trans hlen)
      (instLevelListEqCongrLocal hsub lvls)
  | _, _, _, .recTm tag recLvls d hd hlen => by
    rw [instUnivRecType sub₁ tag d recLvls]
    exact .recLvl tag d hd ((listMapLen (instLevel sub₁) recLvls).trans hlen)
      (instLevelListEqCongrLocal hsub recLvls)
  | _, _, _, .pi hA hB => .piCong (dInstUnivLevelEq hsub hA) (dInstUnivLevelEq hsub hB)
  | _, _, _, .lam hA hb =>
    .lamCong (dInstUnivPreservesTyping sub₁ hA) (dInstUnivLevelEq hsub hA) (dInstUnivLevelEq hsub hb)
  | _, _, _, .app hf ha => by
    change DEqTm env sig w _ (.app _ _) (.app _ _) (instUnivTm sub₁ (substTop _ _))
    unfold substTop; rw [instUnivSubst]
    exact .appCong (dInstUnivLevelEq hsub hf) (dInstUnivLevelEq hsub ha)
  | _, _, _, .letBind hty hv hb => by
    change DEqTm env sig w _ (.letBind _ _ _) (.letBind _ _ _) (instUnivTm sub₁ (substTop _ _))
    unfold substTop; rw [instUnivSubst]
    exact .letCong (dInstUnivPreservesTyping sub₁ hty) (dInstUnivLevelEq hsub hty)
      (dInstUnivLevelEq hsub hv) (dInstUnivLevelEq hsub hb)
  | _, _, _, .fix hyun hty hb => by
    have ihb := dInstUnivLevelEq hsub hb
    change DEqTm env sig w _ _ _ (instUnivTm sub₁ (shift 1 0 _)) at ihb
    rw [instUnivShift] at ihb
    exact .fixCong hyun (dInstUnivPreservesTyping sub₁ hty) (dInstUnivLevelEq hsub hty) ihb
  | _, _, _, .conv ht hB hEq =>
    .conv (dInstUnivLevelEq hsub ht) (dInstUnivPreservesTyping sub₁ hB) (dInstUnivPreservesEq sub₁ hEq)

private theorem nbeHeadConvFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ (fuel : Nat)
      (_ : ∀ {f : Nat}, f < fuel →
        ∀ {Γ : List DCtxEntry} {a b : NVal} {da db T : DTm},
          DCtxWf env sig w Γ →
          denoteVal Γ.length a = some da → denoteVal Γ.length b = some db →
          DHasType env sig w Γ da T → DHasType env sig w Γ db T →
          nbeConvFuel env sig w f Γ.length a b = true →
          DEqTm env sig w Γ da db T)
      (_ : ∀ {f : Nat}, f < fuel →
        ∀ {Γ : List DCtxEntry} {a b : NVal} {da db : DTm} {l₁ l₂ : XingLevel},
          DCtxWf env sig w Γ →
          denoteVal Γ.length a = some da → denoteVal Γ.length b = some db →
          DHasType env sig w Γ da (.sort l₁) → DHasType env sig w Γ db (.sort l₂) →
          nbeConvFuel env sig w f Γ.length a b = true →
          LevelEq l₁ l₂)
      {Γ : List DCtxEntry} {h₁ h₂ : NHead} {dh₁ dh₂ T : DTm},
      DCtxWf env sig w Γ →
      denoteHead Γ.length h₁ = some dh₁ → denoteHead Γ.length h₂ = some dh₂ →
      DHasType env sig w Γ dh₁ T → DHasType env sig w Γ dh₂ T →
      nbeHeadConvFuel env sig w fuel Γ.length h₁ h₂ = true →
      DEqTm env sig w Γ dh₁ dh₂ T
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, Γ, .var l₁, .var l₂, dh₁, dh₂, T, _, hh1, hh2, ht1, _, h => by
    have hl := natEqBoolTrue h; subst hl
    rw [hh1] at hh2; cases Option.some.inj hh2; exact .refl ht1
  | _ + 1, _, _, Γ, .const id₁ ls₁, .const id₂ ls₂, _, _, T, _, hh1, hh2, ht1, _, h => by
    have ⟨h123, hll⟩ := boolAndTrue h
    have ⟨h12, hlen⟩ := boolAndTrue h123
    have ⟨hid, hw⟩ := boolAndTrue h12
    have hidEq := natEqBoolTrue hid; subst hidEq
    cases Option.some.inj hh1; cases Option.some.inj hh2
    have ⟨ty, hty, _, _, hch⟩ := dConstInv ht1
    exact dTypeChainApplyEq
      (.constLvl id₁ ty hty (natEqBoolTrue hlen) (levelListEqDecSound hll) (wallLeBoolSound hw)) hch
  | _ + 1, _, _, Γ, .ind t₁ ls₁, .ind t₂ ls₂, _, _, T, _, hh1, hh2, ht1, _, h => by
    have ⟨ht, hll⟩ := boolAndTrue h
    have htEq := natEqBoolTrue ht; subst htEq
    cases Option.some.inj hh1; cases Option.some.inj hh2
    have ⟨d, hd, hlen, hch⟩ := dIndInvAux ht1 rfl
    exact dTypeChainApplyEq (.indLvl t₁ d hd hlen (levelListEqDecSound hll)) hch
  | _ + 1, _, _, Γ, .ctor t₁ c₁ ls₁, .ctor t₂ c₂ ls₂, _, _, T, _, hh1, hh2, ht1, _, h => by
    have ⟨h12, hll⟩ := boolAndTrue h
    have ⟨ht, hc1⟩ := boolAndTrue h12
    have htEq := natEqBoolTrue ht; subst htEq
    have hcEq := natEqBoolTrue hc1; subst hcEq
    cases Option.some.inj hh1; cases Option.some.inj hh2
    have ⟨d, c, hd, hc, hlen, hch⟩ := dCtorInvAux ht1 rfl
    exact dTypeChainApplyEq (.ctorLvl t₁ c₁ d c hd hc hlen (levelListEqDecSound hll)) hch
  | _ + 1, _, _, Γ, .recTm t₁ ls₁, .recTm t₂ ls₂, _, _, T, _, hh1, hh2, ht1, _, h => by
    have ⟨ht, hll⟩ := boolAndTrue h
    have htEq := natEqBoolTrue ht; subst htEq
    cases Option.some.inj hh1; cases Option.some.inj hh2
    have ⟨d, hd, hlen, hch⟩ := dRecInvAux ht1 rfl
    exact dTypeChainApplyEq (.recLvl t₁ d hd hlen (levelListEqDecSound hll)) hch
  | fuel + 1, hConvRec, hSortRec, Γ, .fix ty₁ b₁, .fix ty₂ b₂, _, _, T, hΓ, hh1, hh2, ht1, ht2, h => by
    unfold nbeHeadConvFuel at h
    cases hyun : w.yun with
    | false => rw [hyun] at h; exact Bool.noConfusion h
    | true =>
      rw [hyun] at h; dsimp only at h
      cases hty : nbeConvFuel env sig w fuel Γ.length ty₁ ty₂ with
      | false => rw [hty] at h; exact Bool.noConfusion h
      | true =>
        rw [hty] at h; dsimp only at h
        cases hp : nbeInstFuel fuel b₁ (nFresh Γ.length) with
        | none => rw [hp] at h; exact Bool.noConfusion h
        | some p =>
          cases hq : nbeInstFuel fuel b₂ (nFresh Γ.length) with
          | none => rw [hp, hq] at h; exact Bool.noConfusion h
          | some q =>
            rw [hp, hq] at h; dsimp only at h
            unfold denoteHead at hh1 hh2
            cases ht1v : denoteVal Γ.length ty₁ with
            | none => rw [ht1v] at hh1; cases hh1
            | some dt1 =>
              cases hb1v : denoteClo Γ.length b₁ with
              | none => rw [ht1v, hb1v] at hh1; cases hh1
              | some db1 =>
                cases ht2v : denoteVal Γ.length ty₂ with
                | none => rw [ht2v] at hh2; cases hh2
                | some dt2 =>
                  cases hb2v : denoteClo Γ.length b₂ with
                  | none => rw [ht2v, hb2v] at hh2; cases hh2
                  | some db2 =>
                    rw [ht1v, hb1v] at hh1; rw [ht2v, hb2v] at hh2
                    cases Option.some.inj hh1; cases Option.some.inj hh2
                    have ⟨l1, _, hdt1, hdb1, hch1⟩ := dFixInv ht1
                    have ⟨l2, _, hdt2, hdb2, _⟩ := dFixInv ht2
                    have hLv := hSortRec (Nat.lt_succ_self fuel) hΓ ht1v ht2v hdt1 hdt2 hty
                    have hdt2' : DHasType env sig w Γ dt2 (.sort l1) :=
                      .conv hdt2 (.sort l1) (.symm (.sortLvl hLv))
                    have hEqT := hConvRec (Nat.lt_succ_self fuel) hΓ ht1v ht2v hdt1 hdt2' hty
                    cases b₁ with | mk e1 bd1 =>
                    cases b₂ with | mk e2 bd2 =>
                    unfold denoteClo at hb1v hb2v
                    cases he1 : denoteSpine Γ.length e1 with | none => rw [he1] at hb1v; cases hb1v | some ss1 =>
                    cases he2 : denoteSpine Γ.length e2 with | none => rw [he2] at hb2v; cases hb2v | some ss2 =>
                    rw [he1] at hb1v; rw [he2] at hb2v
                    cases Option.some.inj hb1v; cases Option.some.inj hb2v
                    have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 bd1 he1
                    have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 bd2 he2
                    have hdb1' : DHasType env sig w (.bind dt1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss1.map (shift 1 0))) bd1) (shift 1 0 dt1) := by
                      rw [hs1]; exact hdb1
                    have hdb2Conv := dCtxConvBind he hs hdt2' (.symm hEqT) hdb2
                    have hdb2' : DHasType env sig w (.bind dt1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss2.map (shift 1 0))) bd2) (shift 1 0 dt1) := by
                      rw [hs2]
                      exact .conv hdb2Conv (dWeakeningHead he hs hdt1) (dWeakeningHeadEq he hs (.symm hEqT))
                    have ⟨dp, hdp, hEqP, hdpT⟩ :=
                      nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdt1) hr1 hdb1' hp
                    have ⟨dq, hdq, hEqQ, hdqT⟩ :=
                      nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdt1) hr2 hdb2' hq
                    rw [hs1] at hEqP; rw [hs2] at hEqQ
                    have hEqPQ := hConvRec (Nat.lt_succ_self fuel) (.bind hΓ hdt1) hdp hdq hdpT hdqT h
                    exact dTypeChainApplyEq (.fixCong hyun hdt1 hEqT (.trans hEqP (.trans hEqPQ (.symm hEqQ)))) hch1
  | _ + 1, _, _, _, .var _, .const _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .var _, .ind _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .var _, .ctor _ _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .var _, .recTm _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .var _, .fix _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .const _ _, .var _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .const _ _, .ind _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .const _ _, .ctor _ _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .const _ _, .recTm _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .const _ _, .fix _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ind _ _, .var _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ind _ _, .const _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ind _ _, .ctor _ _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ind _ _, .recTm _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ind _ _, .fix _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ctor _ _ _, .var _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ctor _ _ _, .const _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ctor _ _ _, .ind _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ctor _ _ _, .recTm _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .ctor _ _ _, .fix _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .recTm _ _, .var _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .recTm _ _, .const _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .recTm _ _, .ind _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .recTm _ _, .ctor _ _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .recTm _ _, .fix _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .fix _ _, .var _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .fix _ _, .const _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .fix _ _, .ind _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .fix _ _, .ctor _ _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, .fix _ _, .recTm _ _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h

/-- Helper: convert two equal-length well-typed spines applied to equal heads, also returning
    the `DTypeChain` linking the two inferred result types. -/
private theorem nbeSpinesConvFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ (fuel : Nat)
      (_ : ∀ {f : Nat}, f < fuel →
        ∀ {Γ : List DCtxEntry} {a b : NVal} {da db T : DTm},
          DCtxWf env sig w Γ →
          denoteVal Γ.length a = some da → denoteVal Γ.length b = some db →
          DHasType env sig w Γ da T → DHasType env sig w Γ db T →
          nbeConvFuel env sig w f Γ.length a b = true →
          DEqTm env sig w Γ da db T)
      {Γ : List DCtxEntry} {f₁ f₂ : DTm} {fTy : DTm}
      {s₁ s₂ : List NVal} {ds₁ ds₂ : List DTm} {T₁ T₂ : DTm},
      DCtxWf env sig w Γ →
      DHasType env sig w Γ f₁ fTy → DHasType env sig w Γ f₂ fTy →
      DEqTm env sig w Γ f₁ f₂ fTy →
      denoteSpine Γ.length s₁ = some ds₁ → denoteSpine Γ.length s₂ = some ds₂ →
      DHasType env sig w Γ (appList f₁ ds₁) T₁ →
      DHasType env sig w Γ (appList f₂ ds₂) T₂ →
      nbeSpinesConvFuel env sig w fuel Γ.length s₁ s₂ = true →
      DTypeChain env sig w Γ T₁ T₂ ∧ DEqTm env sig w Γ (appList f₁ ds₁) (appList f₂ ds₂) T₁
  | _, _, _, _, _, _, [], [], ds₁, ds₂, T₁, T₂, hΓ, hf1, hf2, hEqF, h1, h2, ht1, ht2, _ => by
    cases Option.some.inj h1; cases Option.some.inj h2
    have hch1 := dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hf1 ht1
    have hch2 := dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hf2 ht2
    exact ⟨dTypeChainTrans (dTypeChainSymm he heT hs hsD hΓ hch1) hch2, dTypeChainApplyEq hEqF hch1⟩
  | 0, _, _, _, _, _, _ :: _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | 0, _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | 0, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | _ + 1, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | fuel + 1, hConvRec, Γ, f₁, f₂, fTy, a₁ :: r₁, a₂ :: r₂, _, _, T₁, T₂, hΓ, hf1, hf2, hEqF, h1, h2, ht1, ht2, h => by
    have ⟨ha, hrest⟩ := boolAndTrue h
    unfold denoteSpine at h1 h2
    cases ha1 : denoteVal Γ.length a₁ with | none => rw [ha1] at h1; cases h1 | some da1 =>
    cases hr1 : denoteSpine Γ.length r₁ with | none => rw [ha1, hr1] at h1; cases h1 | some dr1 =>
    cases ha2 : denoteVal Γ.length a₂ with | none => rw [ha2] at h2; cases h2 | some da2 =>
    cases hr2 : denoteSpine Γ.length r₂ with | none => rw [ha2, hr2] at h2; cases h2 | some dr2 =>
    rw [ha1, hr1] at h1; rw [ha2, hr2] at h2
    cases Option.some.inj h1; cases Option.some.inj h2
    have hPeel1 : ∀ {fn : DTm} {xs : List DTm} {U : DTm},
        DHasType env sig w Γ (appList fn xs) U → ∃ W, DHasType env sig w Γ fn W := by
      intro fn xs; induction xs using listRevInd with
      | nil => intro U h0; exact ⟨U, h0⟩
      | snoc xs x ih =>
        intro U h0; rw [appListAppend] at h0; have ⟨_, _, h1', _, _⟩ := dAppInv h0; exact ih h1'
    have ⟨W₁, hW1⟩ := hPeel1 (fn := .app f₁ da1) (xs := dr1) ht1
    have ⟨W₂, hW2⟩ := hPeel1 (fn := .app f₂ da2) (xs := dr2) ht2
    have ⟨A₁, B₁, hf1Pi, hda1T, _⟩ := dAppInv hW1
    have ⟨A₂, B₂, hf2Pi, hda2T, _⟩ := dAppInv hW2
    have hch1 := dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hf1 hf1Pi
    have hf2Pi1 : DHasType env sig w Γ f₂ (.pi A₁ B₁) := dTypeChainApply hf2 hch1
    have hchPi := dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hf2Pi1 hf2Pi
    have ⟨_, hPi1V⟩ := dHasTypeValidType he heT hs hsD hΓ hf1Pi
    have ⟨_, hPi2V⟩ := dHasTypeValidType he heT hs hsD hΓ hf2Pi
    have ⟨_, _, hA1S, hB1S, _⟩ := dPiInv hPi1V
    have ⟨_, _, hA2S, hB2S, _⟩ := dPiInv hPi2V
    have ⟨_, _, hEqDom, _⟩ := hmeta.piInj hA1S hB1S hA2S hB2S hchPi
    have hda2T1 : DHasType env sig w Γ da2 A₁ := .conv hda2T hA1S (.symm hEqDom)
    have hEqA := hConvRec (Nat.lt_succ_self fuel) hΓ ha1 ha2 hda1T hda2T1 ha
    have hEqF1 : DEqTm env sig w Γ f₁ f₂ (.pi A₁ B₁) := dTypeChainApplyEq hEqF hch1
    have hEqApp : DEqTm env sig w Γ (.app f₁ da1) (.app f₂ da2) (substTop da1 B₁) :=
      .appCong hEqF1 hEqA
    have hTyEq := dSubstEqTm hA1S hB1S hda1T hda2T1 hEqA
    have hf1' : DHasType env sig w Γ (.app f₁ da1) (substTop da1 B₁) := .app hf1Pi hda1T
    have hf2' : DHasType env sig w Γ (.app f₂ da2) (substTop da1 B₁) :=
      .conv (.app hf2Pi1 hda2T1) (dSubstTopPreservesTyping he hs hB1S hda1T) (.symm hTyEq)
    exact nbeSpinesConvFuelSound he heT hs hsD hmeta fuel
      (fun hf' => hConvRec (Nat.lt_trans hf' (Nat.lt_succ_self fuel)))
      (f₁ := .app f₁ da1) (f₂ := .app f₂ da2) hΓ hf1' hf2' hEqApp hr1 hr2 ht1 ht2 hrest

/-- Typed soundness of `nbeConvFuel` into `DEqTm`.
    Requires both operands to be well-typed at a common type `T`, making explicit the Π-type
    precondition relied on by the η branch in `daoli-wen-li/src/nbe.rs` (lines 499–508). -/
private def idParamLvlsAux : Nat → Nat → List XingLevel
  | _, 0 => []
  | i, n + 1 => .param i :: idParamLvlsAux (i + 1) n

private theorem idParamLvlsAuxLen (i n : Nat) : (idParamLvlsAux i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i + 1))

private theorem mapInstLevelIdParam (ls : List XingLevel) :
    (idParamLvlsAux 0 ls.length).map (instLevel (levelAt ls)) = ls := by
  have haux : ∀ (xs : List XingLevel) (sub : Nat → XingLevel) (i : Nat),
      (∀ k, k < xs.length → sub (i + k) = levelAt xs k) →
      (idParamLvlsAux i xs.length).map (instLevel sub) = xs := by
    intro xs sub i h
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih =>
      change sub i :: (idParamLvlsAux (i + 1) xs.length).map (instLevel sub) = x :: xs
      have h0 : sub i = x := by
        have := h 0 (Nat.zero_lt_succ _)
        rw [Nat.add_zero] at this; exact this
      have hrest := ih (i + 1) (fun k hk => by
        have := h (k + 1) (Nat.succ_lt_succ hk)
        have hidx : i + 1 + k = i + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [hidx]; exact this)
      rw [h0, hrest]
  refine haux ls (levelAt ls) 0 (fun k _ => by rw [Nat.zero_add])

private theorem dIndArityLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag : Nat} {d : IndDesc} {ls1 ls2 : List XingLevel}
    (hd : env tag = some d) (hlen1 : ls1.length = d.univParams) (hll : LevelListEq ls1 ls2) :
    ∃ l, DHasType env sig w [] (indArity d ls1) (.sort l) ∧
      DEqTm env sig w [] (indArity d ls1) (indArity d ls2) (.sort l) := by
  have hlenP : (idParamLvlsAux 0 d.univParams).length = d.univParams := idParamLvlsAuxLen 0 d.univParams
  have hlen2 : ls2.length = d.univParams := (levelListEqLen hll).symm.trans hlen1
  have ⟨l0, h0⟩ := heT.arityTyped tag d (idParamLvlsAux 0 d.univParams) hd hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls1) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivIndArity, ← hlen1, mapInstLevelIdParam] at h1 hEq
  rw [instUnivIndArity, hlen1, ← hlen2, mapInstLevelIdParam] at hEq
  exact ⟨instLevel (levelAt ls1) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

private theorem dCtorTypeLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag ci : Nat} {d : IndDesc} {c : CtorDesc} {ls1 ls2 : List XingLevel}
    (hd : env tag = some d) (hc : getCtorDesc d.ctors ci = some c)
    (hlen1 : ls1.length = d.univParams) (hll : LevelListEq ls1 ls2) :
    ∃ l, DHasType env sig w [] (ctorType tag d c ls1) (.sort l) ∧
      DEqTm env sig w [] (ctorType tag d c ls1) (ctorType tag d c ls2) (.sort l) := by
  have hlenP : (idParamLvlsAux 0 d.univParams).length = d.univParams := idParamLvlsAuxLen 0 d.univParams
  have hlen2 : ls2.length = d.univParams := (levelListEqLen hll).symm.trans hlen1
  have ⟨l0, h0⟩ := heT.ctorTyped tag ci d c (idParamLvlsAux 0 d.univParams) hd hc hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls1) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivCtorType, ← hlen1, mapInstLevelIdParam] at h1 hEq
  rw [instUnivCtorType, hlen1, ← hlen2, mapInstLevelIdParam] at hEq
  exact ⟨instLevel (levelAt ls1) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

private theorem dRecTypeLevelEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (heT : DescEnvTypesWf env sig)
    {tag : Nat} {d : IndDesc} {ls1 ls2 : List XingLevel}
    (hd : env tag = some d) (hlen1 : ls1.length = recLevelArity d) (hll : LevelListEq ls1 ls2) :
    ∃ l, DHasType env sig w [] (recType tag d ls1) (.sort l) ∧
      DEqTm env sig w [] (recType tag d ls1) (recType tag d ls2) (.sort l) := by
  have hlenP : (idParamLvlsAux 0 (recLevelArity d)).length = recLevelArity d := idParamLvlsAuxLen 0 (recLevelArity d)
  have hlen2 : ls2.length = recLevelArity d := (levelListEqLen hll).symm.trans hlen1
  have ⟨l0, h0⟩ := heT.recTyped tag d (idParamLvlsAux 0 (recLevelArity d)) hd hlenP
  have h1 := dInstUnivPreservesTyping (levelAt ls1) h0
  have hEq := dInstUnivLevelEq (levelListEqAt hll) h0
  rw [instUnivRecType, ← hlen1, mapInstLevelIdParam] at h1 hEq
  rw [instUnivRecType, hlen1, ← hlen2, mapInstLevelIdParam] at hEq
  exact ⟨instLevel (levelAt ls1) l0, dWallMono (wallLeLi w) h1, dWallMonoEq (wallLeLi w) hEq⟩

private theorem nbeConvFuelSoundBothLe {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ (bound : Nat) {fuel : Nat}, fuel ≤ bound →
      ∀ {Γ : List DCtxEntry} {a b : NVal} {da db : DTm},
        DCtxWf env sig w Γ →
        denoteVal Γ.length a = some da → denoteVal Γ.length b = some db →
        nbeConvFuel env sig w fuel Γ.length a b = true →
        (∀ {T : DTm}, DHasType env sig w Γ da T → DHasType env sig w Γ db T →
          DEqTm env sig w Γ da db T) ∧
        (∀ {l₁ l₂ : XingLevel}, DHasType env sig w Γ da (.sort l₁) → DHasType env sig w Γ db (.sort l₂) →
          LevelEq l₁ l₂)
  | 0, 0, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | 0, _ + 1, hle, _, _, _, _, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, _, _, h => Bool.noConfusion h
  | bound + 1, fuel + 1, hle, Γ, a, b, da, db, hΓ, ha, hb, h => by
    have hfl : fuel ≤ bound := Nat.le_of_succ_le_succ hle
    have hConvRec : ∀ {f : Nat}, f < fuel →
        ∀ {Γ' : List DCtxEntry} {x y : NVal} {dx dy U : DTm},
          DCtxWf env sig w Γ' →
          denoteVal Γ'.length x = some dx → denoteVal Γ'.length y = some dy →
          DHasType env sig w Γ' dx U → DHasType env sig w Γ' dy U →
          nbeConvFuel env sig w f Γ'.length x y = true →
          DEqTm env sig w Γ' dx dy U :=
      fun {f} hf {Γ'} {x} {y} {dx} {dy} {U} hΓ' hx hy hdx hdy hcv =>
        (nbeConvFuelSoundBothLe he heT hs hsD hmeta bound (Nat.le_trans (Nat.le_of_lt hf) hfl) hΓ' hx hy hcv).1 hdx hdy
    have hSortRec : ∀ {f : Nat}, f < fuel →
        ∀ {Γ' : List DCtxEntry} {x y : NVal} {dx dy : DTm} {l₁ l₂ : XingLevel},
          DCtxWf env sig w Γ' →
          denoteVal Γ'.length x = some dx → denoteVal Γ'.length y = some dy →
          DHasType env sig w Γ' dx (.sort l₁) → DHasType env sig w Γ' dy (.sort l₂) →
          nbeConvFuel env sig w f Γ'.length x y = true →
          LevelEq l₁ l₂ :=
      fun {f} hf {Γ'} {x} {y} {dx} {dy} {l₁} {l₂} hΓ' hx hy hdx hdy hcv =>
        (nbeConvFuelSoundBothLe he heT hs hsD hmeta bound (Nat.le_trans (Nat.le_of_lt hf) hfl) hΓ' hx hy hcv).2 hdx hdy
    have hConvEq : ∀ {Γ' : List DCtxEntry} {x y : NVal} {dx dy U : DTm},
        DCtxWf env sig w Γ' →
        denoteVal Γ'.length x = some dx → denoteVal Γ'.length y = some dy →
        DHasType env sig w Γ' dx U → DHasType env sig w Γ' dy U →
        nbeConvFuel env sig w fuel Γ'.length x y = true →
        DEqTm env sig w Γ' dx dy U :=
      fun {Γ'} {x} {y} {dx} {dy} {U} hΓ' hx hy hdx hdy hcv =>
        (nbeConvFuelSoundBothLe he heT hs hsD hmeta bound hfl hΓ' hx hy hcv).1 hdx hdy
    have hSortEq : ∀ {Γ' : List DCtxEntry} {x y : NVal} {dx dy : DTm} {l₁ l₂ : XingLevel},
        DCtxWf env sig w Γ' →
        denoteVal Γ'.length x = some dx → denoteVal Γ'.length y = some dy →
        DHasType env sig w Γ' dx (.sort l₁) → DHasType env sig w Γ' dy (.sort l₂) →
        nbeConvFuel env sig w fuel Γ'.length x y = true →
        LevelEq l₁ l₂ :=
      fun {Γ'} {x} {y} {dx} {dy} {l₁} {l₂} hΓ' hx hy hdx hdy hcv =>
        (nbeConvFuelSoundBothLe he heT hs hsD hmeta bound hfl hΓ' hx hy hcv).2 hdx hdy
    unfold nbeConvFuel at h
    cases hlazy : (match a, b with
        | .neu (.const id₁ ls₁) s₁, .neu (.const id₂ ls₂) s₂ =>
          match natEqBool id₁ id₂ && natEqBool s₁.length s₂.length &&
              wallLeBool (sig.wallOf id₁) w &&
              natEqBool ls₁.length (sig.arity id₁) &&
              levelListEqDec ls₁ ls₂ with
          | true =>
            match sig.unfoldOf id₁ with
            | some _ => nbeSpinesConvFuel env sig w fuel Γ.length s₁ s₂
            | none => false
          | false => false
        | _, _ => false) with
    | true =>
      have hLazyBoth : ∀ {T₁ T₂ : DTm}, DHasType env sig w Γ da T₁ → DHasType env sig w Γ db T₂ →
          DTypeChain env sig w Γ T₁ T₂ ∧ DEqTm env sig w Γ da db T₁ := by
        intro T₁ T₂ hdaT hdbT
        cases a with
        | neu h1 s1 =>
          cases h1 with
          | const id1 ls1 =>
            cases b with
            | neu h2 s2 =>
              cases h2 with
              | const id2 ls2 =>
                dsimp only at hlazy
                cases hchk : natEqBool id1 id2 && natEqBool s1.length s2.length &&
                    wallLeBool (sig.wallOf id1) w &&
                    natEqBool ls1.length (sig.arity id1) &&
                    levelListEqDec ls1 ls2 with
                | false => rw [hchk] at hlazy; exact Bool.noConfusion hlazy
                | true =>
                  rw [hchk] at hlazy; dsimp only at hlazy
                  cases hu : sig.unfoldOf id1 with
                  | none => rw [hu] at hlazy; exact Bool.noConfusion hlazy
                  | some _ =>
                    rw [hu] at hlazy; dsimp only at hlazy
                    have ⟨h1234, hll⟩ := boolAndTrue hchk
                    have ⟨h123, hlen⟩ := boolAndTrue h1234
                    have ⟨h12, hw⟩ := boolAndTrue h123
                    have ⟨hid, _⟩ := boolAndTrue h12
                    have hidEq := natEqBoolTrue hid; subst hidEq
                    unfold denoteVal at ha hb
                    cases hs1 : denoteSpine Γ.length s1 with
                    | none =>
                      change (match some (DTm.const id1 ls1), denoteSpine Γ.length s1 with
                        | some h', some sp' => some (appList h' sp') | _, _ => none) = some da at ha
                      rw [hs1] at ha; cases ha
                    | some ds1 =>
                      cases hs2 : denoteSpine Γ.length s2 with
                      | none =>
                        change (match some (DTm.const id1 ls2), denoteSpine Γ.length s2 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some db at hb
                        rw [hs2] at hb; cases hb
                      | some ds2 =>
                        change (match some (DTm.const id1 ls1), denoteSpine Γ.length s1 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some da at ha
                        change (match some (DTm.const id1 ls2), denoteSpine Γ.length s2 with
                          | some h', some sp' => some (appList h' sp') | _, _ => none) = some db at hb
                        rw [hs1] at ha; rw [hs2] at hb
                        cases Option.some.inj ha; cases Option.some.inj hb
                        have hGetC : ∀ {hd : DTm} {sp : List DTm} {U : DTm},
                            DHasType env sig w Γ (appList hd sp) U → ∃ W, DHasType env sig w Γ hd W := by
                          intro hd sp; induction sp using listRevInd with
                          | nil => intro U h0; exact ⟨U, h0⟩
                          | snoc sp x ih =>
                            intro U h0; rw [appListAppend] at h0; have ⟨_, _, h1', _, _⟩ := dAppInv h0; exact ih h1'
                        have ⟨W, hW⟩ := hGetC hdaT
                        have ⟨ty, hty, _, _, _⟩ := dConstInv hW
                        have hc1 : DHasType env sig w Γ (.const id1 ls1) (instUnivTm (levelAt ls1) ty) :=
                          .const id1 ls1 ty hty (natEqBoolTrue hlen) (wallLeBoolSound hw)
                        have hllEq := levelListEqDecSound hll
                        have hEqC : DEqTm env sig w Γ (.const id1 ls1) (.const id1 ls2) (instUnivTm (levelAt ls1) ty) :=
                          .constLvl id1 ty hty (natEqBoolTrue hlen) hllEq (wallLeBoolSound hw)
                        have ⟨W2, hW2⟩ := hGetC hdbT
                        have ⟨_, _, hlen2, _, _⟩ := dConstInv hW2
                        have ⟨lTy0, hty0⟩ := hsD.tyTyped id1 ty hty
                        have hty1 : DHasType env sig w Γ (instUnivTm (levelAt ls1) ty) (.sort (instLevel (levelAt ls1) lTy0)) :=
                          dWeakeningClosed he hs (dWallMono (wallLeBoolSound hw) (dInstUnivPreservesTyping (levelAt ls1) hty0)) Γ
                            (instUnivClosed (levelAt ls1) 0 ty (hs.closedTy id1 ty hty)) rfl
                        have htyEq : DEqTm env sig w Γ (instUnivTm (levelAt ls1) ty) (instUnivTm (levelAt ls2) ty)
                            (.sort (instLevel (levelAt ls1) lTy0)) :=
                          dWeakeningClosedEq he hs
                            (dWallMonoEq (wallLeBoolSound hw) (dInstUnivLevelEq (levelListEqAt hllEq) hty0)) Γ
                            (instUnivClosed (levelAt ls1) 0 ty (hs.closedTy id1 ty hty))
                            (instUnivClosed (levelAt ls2) 0 ty (hs.closedTy id1 ty hty)) rfl
                        have hc2 : DHasType env sig w Γ (.const id1 ls2) (instUnivTm (levelAt ls1) ty) :=
                          .conv (.const id1 ls2 ty hty hlen2 (wallLeBoolSound hw)) hty1 (.symm htyEq)
                        exact nbeSpinesConvFuelSound he heT hs hsD hmeta fuel hConvRec
                          hΓ hc1 hc2 hEqC hs1 hs2 hdaT hdbT hlazy
              | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion hlazy
            | sort _ | pi _ _ | lam _ _ => exact Bool.noConfusion hlazy
          | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ => exact Bool.noConfusion hlazy
        | sort _ | pi _ _ | lam _ _ => exact Bool.noConfusion hlazy
      exact ⟨fun h1 h2 => (hLazyBoth h1 h2).2,
             fun h1 h2 => dTypeChainSortInj (descSigWfToUnfoldClosed hs) he (hLazyBoth h1 h2).1⟩
    | false =>
      rw [hlazy] at h; dsimp only at h
      cases hwa : nbeWhnfFuel env sig fuel Γ.length a with
      | none => rw [hwa] at h; exact Bool.noConfusion h
      | some aW =>
        cases hwb : nbeWhnfFuel env sig fuel Γ.length b with
        | none => rw [hwa, hwb] at h; exact Bool.noConfusion h
        | some bW =>
          rw [hwa, hwb] at h; dsimp only at h
          have hNeuBoth : ∀ {h1 h2 : NHead} {s1 s2 : List NVal} {daW dbW T₁ T₂ : DTm},
              aW = .neu h1 s1 → bW = .neu h2 s2 →
              denoteVal Γ.length aW = some daW → denoteVal Γ.length bW = some dbW →
              DHasType env sig w Γ daW T₁ → DHasType env sig w Γ dbW T₂ →
              DTypeChain env sig w Γ T₁ T₂ ∧ DEqTm env sig w Γ daW dbW T₁ := by
            intro h1 h2 s1 s2 daW dbW T₁ T₂ haW bWEq hdaW hdbW hdaWT hdbWT
            subst haW; subst bWEq
            dsimp only at h
            have ⟨h12, hsp⟩ := boolAndTrue h
            have ⟨_, hhd⟩ := boolAndTrue h12
            unfold denoteVal at hdaW hdbW
            cases hh1 : denoteHead Γ.length h1 with | none => rw [hh1] at hdaW; cases hdaW | some dh1 =>
            cases hs1 : denoteSpine Γ.length s1 with | none => rw [hh1, hs1] at hdaW; cases hdaW | some ds1 =>
            cases hh2 : denoteHead Γ.length h2 with | none => rw [hh2] at hdbW; cases hdbW | some dh2 =>
            cases hs2 : denoteSpine Γ.length s2 with | none => rw [hh2, hs2] at hdbW; cases hdbW | some ds2 =>
            rw [hh1, hs1] at hdaW; rw [hh2, hs2] at hdbW
            cases Option.some.inj hdaW; cases Option.some.inj hdbW
            have hGetH : ∀ {hd : DTm} {sp : List DTm} {U : DTm},
                DHasType env sig w Γ (appList hd sp) U → ∃ W, DHasType env sig w Γ hd W := by
              intro hd sp; induction sp using listRevInd with
              | nil => intro U h0; exact ⟨U, h0⟩
              | snoc sp x ih =>
                intro U h0; rw [appListAppend] at h0; have ⟨_, _, h1', _, _⟩ := dAppInv h0; exact ih h1'
            have ⟨W1, hW1⟩ := hGetH hdaWT
            have ⟨W2, hW2⟩ := hGetH hdbWT
            have hW2Eq : DHasType env sig w Γ dh2 W1 := by
              cases h1 with
              | var l1 =>
                cases h2 with
                | var l2 =>
                  have hl := natEqBoolTrue (by cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact hhd)
                  subst hl; rw [hh1] at hh2; cases Option.some.inj hh2; exact hW1
                | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
              | const id1 ls1 =>
                cases h2 with
                | const id2 ls2 =>
                  cases fuel with
                  | zero => exact Bool.noConfusion hhd
                  | succ _ =>
                    have ⟨h123, hll⟩ := boolAndTrue hhd
                    have ⟨h12', hlen⟩ := boolAndTrue h123
                    have ⟨hid, hw'⟩ := boolAndTrue h12'
                    have hidEq := natEqBoolTrue hid; subst hidEq
                    cases Option.some.inj hh1; cases Option.some.inj hh2
                    have ⟨ty, hty, _, _, hch1⟩ := dConstInv hW1
                    have ⟨_, _, hlen2, _, _⟩ := dConstInv hW2
                    have ⟨lTy0, hty0⟩ := hsD.tyTyped id1 ty hty
                    have hllEq := levelListEqDecSound hll
                    have hty1 : DHasType env sig w Γ (instUnivTm (levelAt ls1) ty) (.sort (instLevel (levelAt ls1) lTy0)) :=
                      dWeakeningClosed he hs (dWallMono (wallLeBoolSound hw') (dInstUnivPreservesTyping (levelAt ls1) hty0)) Γ
                        (instUnivClosed (levelAt ls1) 0 ty (hs.closedTy id1 ty hty)) rfl
                    have htyEq : DEqTm env sig w Γ (instUnivTm (levelAt ls1) ty) (instUnivTm (levelAt ls2) ty)
                        (.sort (instLevel (levelAt ls1) lTy0)) :=
                      dWeakeningClosedEq he hs
                        (dWallMonoEq (wallLeBoolSound hw') (dInstUnivLevelEq (levelListEqAt hllEq) hty0)) Γ
                        (instUnivClosed (levelAt ls1) 0 ty (hs.closedTy id1 ty hty))
                        (instUnivClosed (levelAt ls2) 0 ty (hs.closedTy id1 ty hty)) rfl
                    exact dTypeChainApply (.conv (.const id1 ls2 ty hty hlen2 (wallLeBoolSound hw')) hty1 (.symm htyEq)) hch1
                | var _ | ind _ _ | ctor _ _ _ | recTm _ _ | fix _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
              | ind t1 ls1 =>
                cases h2 with
                | ind t2 ls2 =>
                  cases fuel with
                  | zero => exact Bool.noConfusion hhd
                  | succ _ =>
                    have ⟨ht', hll⟩ := boolAndTrue hhd
                    have htEq := natEqBoolTrue ht'; subst htEq
                    cases Option.some.inj hh1; cases Option.some.inj hh2
                    have ⟨d, hd, hlen1, hch1⟩ := dIndInvAux hW1 rfl
                    have ⟨d2, hd2, hlen2, _⟩ := dIndInvAux hW2 rfl
                    rw [hd] at hd2; cases Option.some.inj hd2
                    have hllEq := levelListEqDecSound hll
                    have ⟨lAr, hArTy0, hEqTy0⟩ := dIndArityLevelEq (w := w) heT hd hlen1 hllEq
                    have hArTy := dWeakeningClosed he hs hArTy0 Γ (indArityClosed (he t1 d hd) ls1) rfl
                    have hEqTy := dWeakeningClosedEq he hs hEqTy0 Γ
                      (indArityClosed (he t1 d hd) ls1) (indArityClosed (he t1 d hd) ls2) rfl
                    exact dTypeChainApply (.conv (.ind t1 ls2 d hd hlen2) hArTy (.symm hEqTy)) hch1
                | var _ | const _ _ | ctor _ _ _ | recTm _ _ | fix _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
              | ctor t1 c1 ls1 =>
                cases h2 with
                | ctor t2 c2 ls2 =>
                  cases fuel with
                  | zero => exact Bool.noConfusion hhd
                  | succ _ =>
                    have ⟨h12', hll⟩ := boolAndTrue hhd
                    have ⟨ht', hc'⟩ := boolAndTrue h12'
                    have htEq := natEqBoolTrue ht'; subst htEq
                    have hcEq := natEqBoolTrue hc'; subst hcEq
                    cases Option.some.inj hh1; cases Option.some.inj hh2
                    have ⟨d, c, hd, hc, hlen1, hch1⟩ := dCtorInvAux hW1 rfl
                    have ⟨d2, _, hd2, _, hlen2, _⟩ := dCtorInvAux hW2 rfl
                    rw [hd] at hd2; cases Option.some.inj hd2
                    have hllEq := levelListEqDecSound hll
                    have ⟨lCt, hCtTy0, hEqTy0⟩ := dCtorTypeLevelEq (w := w) heT hd hc hlen1 hllEq
                    have hCtTy := dWeakeningClosed he hs hCtTy0 Γ (ctorTypeClosed (he t1 d hd) hc ls1) rfl
                    have hEqTy := dWeakeningClosedEq he hs hEqTy0 Γ
                      (ctorTypeClosed (he t1 d hd) hc ls1) (ctorTypeClosed (he t1 d hd) hc ls2) rfl
                    exact dTypeChainApply (.conv (.ctor t1 c1 ls2 d c hd hc hlen2) hCtTy (.symm hEqTy)) hch1
                | var _ | const _ _ | ind _ _ | recTm _ _ | fix _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
              | recTm t1 ls1 =>
                cases h2 with
                | recTm t2 ls2 =>
                  cases fuel with
                  | zero => exact Bool.noConfusion hhd
                  | succ _ =>
                    have ⟨ht', hll⟩ := boolAndTrue hhd
                    have htEq := natEqBoolTrue ht'; subst htEq
                    cases Option.some.inj hh1; cases Option.some.inj hh2
                    have ⟨d, hd, hlen1, hch1⟩ := dRecInvAux hW1 rfl
                    have ⟨d2, hd2, hlen2, _⟩ := dRecInvAux hW2 rfl
                    rw [hd] at hd2; cases Option.some.inj hd2
                    have hllEq := levelListEqDecSound hll
                    have ⟨lRc, hRcTy0, hEqTy0⟩ := dRecTypeLevelEq (w := w) heT hd hlen1 hllEq
                    have hRcTy := dWeakeningClosed he hs hRcTy0 Γ (recTypeClosed (he t1 d hd) ls1) rfl
                    have hEqTy := dWeakeningClosedEq he hs hEqTy0 Γ
                      (recTypeClosed (he t1 d hd) ls1) (recTypeClosed (he t1 d hd) ls2) rfl
                    exact dTypeChainApply (.conv (.recTm t1 ls2 d hd hlen2) hRcTy (.symm hEqTy)) hch1
                | var _ | const _ _ | ind _ _ | ctor _ _ _ | fix _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
              | fix ty1 b1 =>
                cases h2 with
                | fix ty2 b2 =>
                  cases fuel with
                  | zero => exact Bool.noConfusion hhd
                  | succ f0 =>
                    unfold nbeHeadConvFuel at hhd
                    cases hyun : w.yun with
                    | false => rw [hyun] at hhd; exact Bool.noConfusion hhd
                    | true =>
                      rw [hyun] at hhd; dsimp only at hhd
                      cases hty : nbeConvFuel env sig w f0 Γ.length ty1 ty2 with
                      | false => rw [hty] at hhd; exact Bool.noConfusion hhd
                      | true =>
                        unfold denoteHead at hh1 hh2
                        cases ht1v : denoteVal Γ.length ty1 with | none => rw [ht1v] at hh1; cases hh1 | some dt1 =>
                        cases hb1v : denoteClo Γ.length b1 with | none => rw [ht1v, hb1v] at hh1; cases hh1 | some db1 =>
                        cases ht2v : denoteVal Γ.length ty2 with | none => rw [ht2v] at hh2; cases hh2 | some dt2 =>
                        cases hb2v : denoteClo Γ.length b2 with | none => rw [ht2v, hb2v] at hh2; cases hh2 | some db2 =>
                        rw [ht1v, hb1v] at hh1; rw [ht2v, hb2v] at hh2
                        cases Option.some.inj hh1; cases Option.some.inj hh2
                        have ⟨l1, _, hdt1, _, hch1⟩ := dFixInv hW1
                        have ⟨l2, _, hdt2, hdb2, _⟩ := dFixInv hW2
                        have hLv := hSortRec (Nat.lt_succ_self f0) hΓ ht1v ht2v hdt1 hdt2 hty
                        have hdt2' : DHasType env sig w Γ dt2 (.sort l1) :=
                          .conv hdt2 (.sort l1) (.symm (.sortLvl hLv))
                        have hEqT := hConvRec (Nat.lt_succ_self f0) hΓ ht1v ht2v hdt1 hdt2' hty
                        exact dTypeChainApply (.conv (.fix hyun hdt2 hdb2) hdt1 (.symm hEqT)) hch1
                | var _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ =>
                  cases fuel with | zero => exact Bool.noConfusion hhd | succ _ => exact Bool.noConfusion hhd
            have hEqH := nbeHeadConvFuelSound he heT hs hsD hmeta fuel hConvRec hSortRec
              hΓ hh1 hh2 hW1 hW2Eq hhd
            exact nbeSpinesConvFuelSound he heT hs hsD hmeta fuel hConvRec
              hΓ hW1 hW2Eq hEqH hs1 hs2 hdaWT hdbWT hsp
          refine ⟨?_, ?_⟩
          · intro T hdaT hdbT
            have ⟨daW, hdaW, hEqA, hdaWT⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ ha hdaT hwa
            have ⟨dbW, hdbW, hEqB, hdbWT⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hb hdbT hwb
            have hMid : DEqTm env sig w Γ daW dbW T := by
              cases aW with
              | sort x =>
                cases bW with
                | sort y =>
                  cases Option.some.inj hdaW; cases Option.some.inj hdbW
                  exact dTypeChainApplyEq (.sortLvl (levelEqDecSound h)) (dSortInv hdaWT)
                | pi _ _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
              | pi d1 c1 =>
                cases bW with
                | pi d2 c2 =>
                  dsimp only at h
                  cases hdom : nbeConvFuel env sig w fuel Γ.length d1 d2 with
                  | false => rw [hdom] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hdom] at h; dsimp only at h
                    cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with | none => rw [hp] at h; exact Bool.noConfusion h | some p =>
                    cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with | none => rw [hp, hq] at h; exact Bool.noConfusion h | some q =>
                    rw [hp, hq] at h; dsimp only at h
                    unfold denoteVal at hdaW hdbW
                    cases hd1 : denoteVal Γ.length d1 with | none => rw [hd1] at hdaW; cases hdaW | some dd1 =>
                    cases hc1 : denoteClo Γ.length c1 with | none => rw [hd1, hc1] at hdaW; cases hdaW | some dc1 =>
                    cases hd2 : denoteVal Γ.length d2 with | none => rw [hd2] at hdbW; cases hdbW | some dd2 =>
                    cases hc2 : denoteClo Γ.length c2 with | none => rw [hd2, hc2] at hdbW; cases hdbW | some dc2 =>
                    rw [hd1, hc1] at hdaW; rw [hd2, hc2] at hdbW
                    cases Option.some.inj hdaW; cases Option.some.inj hdbW
                    have ⟨l₁, l₂, hdd1, hdc1, hch⟩ := dPiInv hdaWT
                    have ⟨l₁', l₂', hdd2, hdc2, _⟩ := dPiInv hdbWT
                    have hLv1 := hSortEq hΓ hd1 hd2 hdd1 hdd2 hdom
                    have hdd2' : DHasType env sig w Γ dd2 (.sort l₁) := .conv hdd2 (.sort l₁) (.symm (.sortLvl hLv1))
                    have hEqD := hConvEq hΓ hd1 hd2 hdd1 hdd2' hdom
                    cases c1 with | mk e1 b1 =>
                    cases c2 with | mk e2 b2 =>
                    unfold denoteClo at hc1 hc2
                    cases he1 : denoteSpine Γ.length e1 with | none => rw [he1] at hc1; cases hc1 | some ss1 =>
                    cases he2 : denoteSpine Γ.length e2 with | none => rw [he2] at hc2; cases hc2 | some ss2 =>
                    rw [he1] at hc1; rw [he2] at hc2
                    cases Option.some.inj hc1; cases Option.some.inj hc2
                    have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                    have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                    have hdc1' : DHasType env sig w (.bind dd1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss1.map (shift 1 0))) b1) (.sort l₂) := by rw [hs1]; exact hdc1
                    have hdc2Conv := dCtxConvBind he hs hdd2' (.symm hEqD) hdc2
                    have hdc2' : DHasType env sig w (.bind dd1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss2.map (shift 1 0))) b2) (.sort l₂') := by rw [hs2]; exact hdc2Conv
                    have ⟨dp, hdp, hEqP, hdpT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr1 hdc1' hp
                    have ⟨dq, hdq, hEqQ, hdqT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr2 hdc2' hq
                    rw [hs1] at hEqP; rw [hs2] at hEqQ
                    have hLv2 := hSortEq (.bind hΓ hdd1) hdp hdq hdpT hdqT h
                    have hdqT' : DHasType env sig w (.bind dd1 :: Γ) dq (.sort l₂) :=
                      .conv hdqT (.sort l₂) (.symm (.sortLvl hLv2))
                    have hEqPQ := hConvEq (.bind hΓ hdd1) hdp hdq hdpT hdqT' h
                    have hEqQ' : DEqTm env sig w (.bind dd1 :: Γ)
                        (pSubst (pLift (envSub ss2)) b2) dq (.sort l₂) :=
                      .conv hEqQ (.sort l₂) (.symm (.sortLvl hLv2))
                    exact dTypeChainApplyEq (.piCong hEqD (.trans hEqP (.trans hEqPQ (.symm hEqQ')))) hch
                | sort _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
              | lam d1 c1 =>
                cases bW with
                | lam d2 c2 =>
                  dsimp only at h
                  cases hdom : nbeConvFuel env sig w fuel Γ.length d1 d2 with
                  | false => rw [hdom] at h; exact Bool.noConfusion h
                  | true =>
                    rw [hdom] at h; dsimp only at h
                    cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with | none => rw [hp] at h; exact Bool.noConfusion h | some p =>
                    cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with | none => rw [hp, hq] at h; exact Bool.noConfusion h | some q =>
                    rw [hp, hq] at h; dsimp only at h
                    unfold denoteVal at hdaW hdbW
                    cases hd1 : denoteVal Γ.length d1 with | none => rw [hd1] at hdaW; cases hdaW | some dd1 =>
                    cases hc1 : denoteClo Γ.length c1 with | none => rw [hd1, hc1] at hdaW; cases hdaW | some dc1 =>
                    cases hd2 : denoteVal Γ.length d2 with | none => rw [hd2] at hdbW; cases hdbW | some dd2 =>
                    cases hc2 : denoteClo Γ.length c2 with | none => rw [hd2, hc2] at hdbW; cases hdbW | some dc2 =>
                    rw [hd1, hc1] at hdaW; rw [hd2, hc2] at hdbW
                    cases Option.some.inj hdaW; cases Option.some.inj hdbW
                    have ⟨l₁, B₁, hdd1, hdc1, hch1⟩ := dLamInv hdaWT
                    have ⟨l₂, B₂, hdd2, hdc2, hch2⟩ := dLamInv hdbWT
                    have hLv1 := hSortEq hΓ hd1 hd2 hdd1 hdd2 hdom
                    have hdd2' : DHasType env sig w Γ dd2 (.sort l₁) := .conv hdd2 (.sort l₁) (.symm (.sortLvl hLv1))
                    have hEqD := hConvEq hΓ hd1 hd2 hdd1 hdd2' hdom
                    have hdbW' : DHasType env sig w Γ (.lam dd2 dc2) (.pi dd1 B₁) :=
                      dTypeChainApply hdbWT (dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hdaWT (.lam hdd1 hdc1))
                    have ⟨lB1, hB1S⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hdd1) hdc1
                    have ⟨lB2, hB2S⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hdd2) hdc2
                    have hB2S_d2 := hB2S
                    have hPi21 : DTypeChain env sig w Γ (.pi dd2 B₂) (.pi dd1 B₁) :=
                      dTypeChainTrans hch2 (dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hdaWT (.lam hdd1 hdc1))
                    have ⟨_, hLvB, _, hCodEq21⟩ := hmeta.piInj hdd2' hB2S_d2 hdd1 hB1S hPi21
                    have hCodEq21_d1 : DEqTm env sig w (.bind dd1 :: Γ) B₂ B₁ (.sort lB2) :=
                      dCtxConvBindEq he hs hdd2' (.symm hEqD) hCodEq21
                    have hB1S' : DHasType env sig w (.bind dd1 :: Γ) B₁ (.sort lB2) :=
                      .conv hB1S (.sort lB2) (.symm (.sortLvl hLvB))
                    cases c1 with | mk e1 b1 =>
                    cases c2 with | mk e2 b2 =>
                    unfold denoteClo at hc1 hc2
                    cases he1 : denoteSpine Γ.length e1 with | none => rw [he1] at hc1; cases hc1 | some ss1 =>
                    cases he2 : denoteSpine Γ.length e2 with | none => rw [he2] at hc2; cases hc2 | some ss2 =>
                    rw [he1] at hc1; rw [he2] at hc2
                    cases Option.some.inj hc1; cases Option.some.inj hc2
                    have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                    have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                    have hdc1' : DHasType env sig w (.bind dd1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss1.map (shift 1 0))) b1) B₁ := by rw [hs1]; exact hdc1
                    have hdc2_d1 : DHasType env sig w (.bind dd1 :: Γ) (pSubst (pLift (envSub ss2)) b2) B₂ :=
                      dCtxConvBind he hs hdd2' (.symm hEqD) hdc2
                    have hdc2_d1B1 : DHasType env sig w (.bind dd1 :: Γ) (pSubst (pLift (envSub ss2)) b2) B₁ :=
                      .conv hdc2_d1 hB1S' hCodEq21_d1
                    have hdc2' : DHasType env sig w (.bind dd1 :: Γ)
                        (pSubst (envSub (.var 0 :: ss2.map (shift 1 0))) b2) B₁ := by rw [hs2]; exact hdc2_d1B1
                    have ⟨dp, hdp, hEqP, hdpT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr1 hdc1' hp
                    have ⟨dq, hdq, hEqQ, hdqT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr2 hdc2' hq
                    rw [hs1] at hEqP; rw [hs2] at hEqQ
                    have hEqPQ := hConvEq (.bind hΓ hdd1) hdp hdq hdpT hdqT h
                    have hBeta1 : DEqTm env sig w (.bind dd1 :: Γ)
                        (.app (shift 1 0 (.lam dd1 (pSubst (pLift (envSub ss1)) b1))) (.var 0))
                        (pSubst (pLift (envSub ss1)) b1) B₁ := by
                      have h1 : DEqTm env sig w (.bind dd1 :: Γ)
                          (.app (.lam (shift 1 0 dd1) (shift 1 1 (pSubst (pLift (envSub ss1)) b1))) (.var 0))
                          (substTop (.var 0) (shift 1 1 (pSubst (pLift (envSub ss1)) b1)))
                          (substTop (.var 0) (shift 1 1 B₁)) :=
                        .beta (dWeakeningHead he hs hdd1)
                          (dWeakeningAux he hs (e := .bind dd1) hdc1 [.bind dd1] rfl) (.var rfl)
                      rwa [substTopShift11, substTopShift11] at h1
                    have hBeta2 : DEqTm env sig w (.bind dd1 :: Γ)
                        (.app (shift 1 0 (.lam dd2 (pSubst (pLift (envSub ss2)) b2))) (.var 0))
                        (pSubst (pLift (envSub ss2)) b2) B₁ := by
                      have hw2 : DHasType env sig w (.bind (shift 1 0 dd1) :: .bind dd1 :: Γ)
                          (shift 1 1 (pSubst (pLift (envSub ss2)) b2)) (shift 1 1 B₁) :=
                        dWeakeningAux he hs (e := .bind dd1) hdc2_d1B1 [.bind dd1] rfl
                      have hw2' : DHasType env sig w (.bind (shift 1 0 dd2) :: .bind dd1 :: Γ)
                          (shift 1 1 (pSubst (pLift (envSub ss2)) b2)) (shift 1 1 B₁) :=
                        dCtxConvBind he hs (dWeakeningHead he hs hdd1) (dWeakeningHeadEq he hs hEqD) hw2
                      have hβ : DEqTm env sig w (.bind dd1 :: Γ)
                          (.app (.lam (shift 1 0 dd2) (shift 1 1 (pSubst (pLift (envSub ss2)) b2))) (.var 0))
                          (substTop (.var 0) (shift 1 1 (pSubst (pLift (envSub ss2)) b2)))
                          (substTop (.var 0) (shift 1 1 B₁)) :=
                        .beta (dWeakeningHead he hs hdd2') hw2'
                          (.conv (.var rfl) (dWeakeningHead he hs hdd2') (dWeakeningHeadEq he hs hEqD))
                      rwa [substTopShift11, substTopShift11] at hβ
                    exact dTypeChainApplyEq
                      (dEqTmFunEta hdd1 (.lam hdd1 hdc1) hdbW' (.trans hBeta1 (.trans hEqP (.trans hEqPQ (.symm (.trans hBeta2 hEqQ))))))
                      hch1
                | neu h2 s2 =>
                  dsimp only at h
                  cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with | none => rw [hp] at h; exact Bool.noConfusion h | some p =>
                  cases hq : nbeApplyFuel fuel (.neu h2 s2) (nFresh Γ.length) with | none => rw [hp, hq] at h; exact Bool.noConfusion h | some q =>
                  rw [hp, hq] at h; dsimp only at h
                  unfold denoteVal at hdaW
                  cases hd1 : denoteVal Γ.length d1 with | none => rw [hd1] at hdaW; cases hdaW | some dd1 =>
                  cases hc1 : denoteClo Γ.length c1 with | none => rw [hd1, hc1] at hdaW; cases hdaW | some dc1 =>
                  rw [hd1, hc1] at hdaW; cases Option.some.inj hdaW
                  have ⟨l₁, B₁, hdd1, hdc1, hch1⟩ := dLamInv hdaWT
                  have hdbW' : DHasType env sig w Γ dbW (.pi dd1 B₁) :=
                    dTypeChainApply hdbWT (dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hdaWT (.lam hdd1 hdc1))
                  cases c1 with | mk e1 b1 =>
                  unfold denoteClo at hc1
                  cases he1 : denoteSpine Γ.length e1 with | none => rw [he1] at hc1; cases hc1 | some ss1 =>
                  rw [he1] at hc1; cases Option.some.inj hc1
                  have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                  have hdc1' : DHasType env sig w (.bind dd1 :: Γ)
                      (pSubst (envSub (.var 0 :: ss1.map (shift 1 0))) b1) B₁ := by rw [hs1]; exact hdc1
                  have ⟨dp, hdp, hEqP, hdpT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr1 hdc1' hp
                  rw [hs1] at hEqP
                  have hdbWSh : DHasType env sig w (.bind dd1 :: Γ) (shift 1 0 dbW) (.pi (shift 1 0 dd1) (shift 1 1 B₁)) :=
                    dWeakeningHead he hs hdbW'
                  have ⟨dq, hdq, hEqQ, hdqT⟩ := nbeApplyFuelSound he heT hs hsD hmeta (.bind hΓ hdd1)
                    (denoteValShift Γ.length hdbW) (denoteValFresh Γ.length) hdbWSh (.var rfl) hq
                  rw [substTopShift11] at hEqQ hdqT
                  have hEqPQ := hConvEq (.bind hΓ hdd1) hdp hdq hdpT hdqT h
                  have hBeta1 : DEqTm env sig w (.bind dd1 :: Γ)
                      (.app (shift 1 0 (.lam dd1 (pSubst (pLift (envSub ss1)) b1))) (.var 0))
                      (pSubst (pLift (envSub ss1)) b1) B₁ := by
                    have h1 : DEqTm env sig w (.bind dd1 :: Γ)
                        (.app (.lam (shift 1 0 dd1) (shift 1 1 (pSubst (pLift (envSub ss1)) b1))) (.var 0))
                        (substTop (.var 0) (shift 1 1 (pSubst (pLift (envSub ss1)) b1)))
                        (substTop (.var 0) (shift 1 1 B₁)) :=
                      .beta (dWeakeningHead he hs hdd1)
                        (dWeakeningAux he hs (e := .bind dd1) hdc1 [.bind dd1] rfl) (.var rfl)
                    rwa [substTopShift11, substTopShift11] at h1
                  exact dTypeChainApplyEq
                    (dEqTmFunEta hdd1 (.lam hdd1 hdc1) hdbW' (.trans hBeta1 (.trans hEqP (.trans hEqPQ (.symm hEqQ)))))
                    hch1
                | sort _ | pi _ _ => exact Bool.noConfusion h
              | neu h1 s1 =>
                cases bW with
                | lam d2 c2 =>
                  dsimp only at h
                  cases hp : nbeApplyFuel fuel (.neu h1 s1) (nFresh Γ.length) with | none => rw [hp] at h; exact Bool.noConfusion h | some p =>
                  cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with | none => rw [hp, hq] at h; exact Bool.noConfusion h | some q =>
                  rw [hp, hq] at h; dsimp only at h
                  unfold denoteVal at hdbW
                  cases hd2 : denoteVal Γ.length d2 with | none => rw [hd2] at hdbW; cases hdbW | some dd2 =>
                  cases hc2 : denoteClo Γ.length c2 with | none => rw [hd2, hc2] at hdbW; cases hdbW | some dc2 =>
                  rw [hd2, hc2] at hdbW; cases Option.some.inj hdbW
                  have ⟨l₂, B₂, hdd2, hdc2, hch2⟩ := dLamInv hdbWT
                  have hdaW' : DHasType env sig w Γ daW (.pi dd2 B₂) :=
                    dTypeChainApply hdaWT (dTypeUniqOfPiInj he heT hs hsD hmeta.piInj hΓ hdbWT (.lam hdd2 hdc2))
                  cases c2 with | mk e2 b2 =>
                  unfold denoteClo at hc2
                  cases he2 : denoteSpine Γ.length e2 with | none => rw [he2] at hc2; cases hc2 | some ss2 =>
                  rw [he2] at hc2; cases Option.some.inj hc2
                  have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                  have hdc2' : DHasType env sig w (.bind dd2 :: Γ)
                      (pSubst (envSub (.var 0 :: ss2.map (shift 1 0))) b2) B₂ := by rw [hs2]; exact hdc2
                  have ⟨dq, hdq, hEqQ, hdqT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd2) hr2 hdc2' hq
                  rw [hs2] at hEqQ
                  have hdaWSh : DHasType env sig w (.bind dd2 :: Γ) (shift 1 0 daW) (.pi (shift 1 0 dd2) (shift 1 1 B₂)) :=
                    dWeakeningHead he hs hdaW'
                  have ⟨dp, hdp, hEqP, hdpT⟩ := nbeApplyFuelSound he heT hs hsD hmeta (.bind hΓ hdd2)
                    (denoteValShift Γ.length hdaW) (denoteValFresh Γ.length) hdaWSh (.var rfl) hp
                  rw [substTopShift11] at hEqP hdpT
                  have hEqPQ := hConvEq (.bind hΓ hdd2) hdp hdq hdpT hdqT h
                  have hBeta2 : DEqTm env sig w (.bind dd2 :: Γ)
                      (.app (shift 1 0 (.lam dd2 (pSubst (pLift (envSub ss2)) b2))) (.var 0))
                      (pSubst (pLift (envSub ss2)) b2) B₂ := by
                    have h1 : DEqTm env sig w (.bind dd2 :: Γ)
                        (.app (.lam (shift 1 0 dd2) (shift 1 1 (pSubst (pLift (envSub ss2)) b2))) (.var 0))
                        (substTop (.var 0) (shift 1 1 (pSubst (pLift (envSub ss2)) b2)))
                        (substTop (.var 0) (shift 1 1 B₂)) :=
                      .beta (dWeakeningHead he hs hdd2)
                        (dWeakeningAux he hs (e := .bind dd2) hdc2 [.bind dd2] rfl) (.var rfl)
                    rwa [substTopShift11, substTopShift11] at h1
                  exact dTypeChainApplyEq
                    (dEqTmFunEta hdd2 hdaW' (.lam hdd2 hdc2) (.trans hEqP (.trans hEqPQ (.trans (.symm hEqQ) (.symm hBeta2)))))
                    hch2
                | neu h2 s2 => exact (hNeuBoth rfl rfl hdaW hdbW hdaWT hdbWT).2
                | sort _ | pi _ _ => exact Bool.noConfusion h
            exact .trans hEqA (.trans hMid (.symm hEqB))
          · intro l₁ l₂ hdaT hdbT
            have ⟨daW, hdaW, _, hdaWT⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ ha hdaT hwa
            have ⟨dbW, hdbW, _, hdbWT⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hb hdbT hwb
            cases aW with
            | sort x =>
              cases bW with
              | sort y =>
                cases Option.some.inj hdaW; cases Option.some.inj hdbW
                have h1 := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he (dSortInv hdaWT)
                have h2 := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he (dSortInv hdbWT)
                exact levelEqTrans (levelEqSymm h1) (levelEqTrans (levelEqSucc (levelEqDecSound h)) h2)
              | pi _ _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
            | pi d1 c1 =>
              cases bW with
              | pi d2 c2 =>
                dsimp only at h
                cases hdom : nbeConvFuel env sig w fuel Γ.length d1 d2 with
                | false => rw [hdom] at h; exact Bool.noConfusion h
                | true =>
                  rw [hdom] at h; dsimp only at h
                  cases hp : nbeInstFuel fuel c1 (nFresh Γ.length) with | none => rw [hp] at h; exact Bool.noConfusion h | some p =>
                  cases hq : nbeInstFuel fuel c2 (nFresh Γ.length) with | none => rw [hp, hq] at h; exact Bool.noConfusion h | some q =>
                  rw [hp, hq] at h; dsimp only at h
                  unfold denoteVal at hdaW hdbW
                  cases hd1 : denoteVal Γ.length d1 with | none => rw [hd1] at hdaW; cases hdaW | some dd1 =>
                  cases hc1 : denoteClo Γ.length c1 with | none => rw [hd1, hc1] at hdaW; cases hdaW | some dc1 =>
                  cases hd2 : denoteVal Γ.length d2 with | none => rw [hd2] at hdbW; cases hdbW | some dd2 =>
                  cases hc2 : denoteClo Γ.length c2 with | none => rw [hd2, hc2] at hdbW; cases hdbW | some dc2 =>
                  rw [hd1, hc1] at hdaW; rw [hd2, hc2] at hdbW
                  cases Option.some.inj hdaW; cases Option.some.inj hdbW
                  have ⟨lA1, lB1, hdd1, hdc1, hch1⟩ := dPiInv hdaWT
                  have ⟨lA2, lB2, hdd2, hdc2, hch2⟩ := dPiInv hdbWT
                  have hLv1 := hSortEq hΓ hd1 hd2 hdd1 hdd2 hdom
                  have hdd2' : DHasType env sig w Γ dd2 (.sort lA1) := .conv hdd2 (.sort lA1) (.symm (.sortLvl hLv1))
                  have hEqD := hConvEq hΓ hd1 hd2 hdd1 hdd2' hdom
                  cases c1 with | mk e1 b1 =>
                  cases c2 with | mk e2 b2 =>
                  unfold denoteClo at hc1 hc2
                  cases he1 : denoteSpine Γ.length e1 with | none => rw [he1] at hc1; cases hc1 | some ss1 =>
                  cases he2 : denoteSpine Γ.length e2 with | none => rw [he2] at hc2; cases hc2 | some ss2 =>
                  rw [he1] at hc1; rw [he2] at hc2
                  cases Option.some.inj hc1; cases Option.some.inj hc2
                  have ⟨hr1, hs1⟩ := erConvDenoteEnvLift Γ.length e1 ss1 b1 he1
                  have ⟨hr2, hs2⟩ := erConvDenoteEnvLift Γ.length e2 ss2 b2 he2
                  have hdc1' : DHasType env sig w (.bind dd1 :: Γ)
                      (pSubst (envSub (.var 0 :: ss1.map (shift 1 0))) b1) (.sort lB1) := by rw [hs1]; exact hdc1
                  have hdc2Conv := dCtxConvBind he hs hdd2' (.symm hEqD) hdc2
                  have hdc2' : DHasType env sig w (.bind dd1 :: Γ)
                      (pSubst (envSub (.var 0 :: ss2.map (shift 1 0))) b2) (.sort lB2) := by rw [hs2]; exact hdc2Conv
                  have ⟨dp, hdp, _, hdpT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr1 hdc1' hp
                  have ⟨dq, hdq, _, hdqT⟩ := nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hdd1) hr2 hdc2' hq
                  have hLv2 := hSortEq (.bind hΓ hdd1) hdp hdq hdpT hdqT h
                  have h1 := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he hch1
                  have h2 := dTypeChainSortInj (descSigWfToUnfoldClosed hs) he hch2
                  exact levelEqTrans (levelEqSymm h1) (levelEqTrans (levelEqImax hLv1 hLv2) h2)
              | sort _ | lam _ _ | neu _ _ => exact Bool.noConfusion h
            | lam d1 c1 =>
              unfold denoteVal at hdaW
              cases hd1 : denoteVal Γ.length d1 with | none => rw [hd1] at hdaW; cases hdaW | some dd1 =>
              cases hc1 : denoteClo Γ.length c1 with | none => rw [hd1, hc1] at hdaW; cases hdaW | some dc1 =>
              rw [hd1, hc1] at hdaW; cases Option.some.inj hdaW
              exact False.elim (dLamNotSort (descSigWfToUnfoldClosed hs) he hdaWT)
            | neu h1 s1 =>
              cases bW with
              | lam d2 c2 =>
                unfold denoteVal at hdbW
                cases hd2 : denoteVal Γ.length d2 with | none => rw [hd2] at hdbW; cases hdbW | some dd2 =>
                cases hc2 : denoteClo Γ.length c2 with | none => rw [hd2, hc2] at hdbW; cases hdbW | some dc2 =>
                rw [hd2, hc2] at hdbW; cases Option.some.inj hdbW
                exact False.elim (dLamNotSort (descSigWfToUnfoldClosed hs) he hdbWT)
              | neu h2 s2 =>
                exact dTypeChainSortInj (descSigWfToUnfoldClosed hs) he
                  (hNeuBoth rfl rfl hdaW hdbW hdaWT hdbWT).1
              | sort _ | pi _ _ => exact Bool.noConfusion h

/-- Sort-level uniqueness for two sort-typed values accepted by `nbeConvFuel` (eliminates the
    former `NbeTypingMeta.sortUniq` field using only `piInj` via `dTypeUniqOfPiInj`). -/
theorem nbeConvFuelSortUniq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {fuel : Nat} {Γ : List DCtxEntry} {a b : NVal} {da db : DTm} {l₁ l₂ : XingLevel}
    (hΓ : DCtxWf env sig w Γ)
    (ha : denoteVal Γ.length a = some da) (hb : denoteVal Γ.length b = some db)
    (hdaT : DHasType env sig w Γ da (.sort l₁)) (hdbT : DHasType env sig w Γ db (.sort l₂))
    (h : nbeConvFuel env sig w fuel Γ.length a b = true) :
    LevelEq l₁ l₂ :=
  (nbeConvFuelSoundBothLe he heT hs hsD hmeta fuel (Nat.le_refl fuel) hΓ ha hb h).2 hdaT hdbT

/-- Typed soundness of `nbeConvFuel` into `DEqTm`.
    Requires both operands to be well-typed at a common type `T`, making explicit the Π-type
    precondition relied on by the η branch in `daoli-wen-li/src/nbe.rs` (lines 499–508). -/
theorem nbeConvFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {fuel : Nat} {Γ : List DCtxEntry} {a b : NVal} {da db T : DTm}
    (hΓ : DCtxWf env sig w Γ)
    (ha : denoteVal Γ.length a = some da) (hb : denoteVal Γ.length b = some db)
    (hdaT : DHasType env sig w Γ da T) (hdbT : DHasType env sig w Γ db T)
    (h : nbeConvFuel env sig w fuel Γ.length a b = true) :
    DEqTm env sig w Γ da db T :=
  (nbeConvFuelSoundBothLe he heT hs hsD hmeta fuel (Nat.le_refl fuel) hΓ ha hb h).1 hdaT hdbT

/-! ### Value Context Invariant and Bidirectional Checker Soundness -/

/-- Well-formedness correspondence between a syntactic context `Γ` and an NbE value context `cx`. -/
structure NCtxMatches (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (cx : NCtx) : Prop where
  depthEq : cx.depth = Γ.length
  envLen : cx.env.length = Γ.length
  envDenote : ∃ ss, denoteEnv Γ.length cx.env = some ss
  envOk : ∀ k v, listGetOpt cx.env k = some v →
    ∃ dv, denoteVal Γ.length v = some dv ∧
      match lookupVal Γ k with
      | some lv => ∃ T, lookupTy Γ k = some T ∧ DHasType env sig w Γ dv T ∧ DEqTm env sig w Γ lv dv T
      | none => dv = .var k
  tysOk : ∀ k tv, listGetOpt cx.tys k = some tv →
    ∃ dTy T l, lookupTy Γ k = some T ∧ denoteVal Γ.length tv = some dTy ∧
      DHasType env sig w Γ T (.sort l) ∧ DHasType env sig w Γ dTy (.sort l) ∧
      DEqTm env sig w Γ T dTy (.sort l)
  tysLen : cx.tys.length = Γ.length

theorem NCtxMatches.empty (env : DescIndEnv) (sig : DSig) (w : WallMask) :
    NCtxMatches env sig w [] NCtx.empty where
  depthEq := rfl
  envLen := rfl
  envDenote := ⟨[], rfl⟩
  envOk := fun _ _ h => nomatch h
  tysOk := fun _ _ h => nomatch h
  tysLen := rfl

private theorem NCtxMatches.bind {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {cx : NCtx} {A dA : DTm} {dv : NVal} {l : XingLevel}
    (hcx : NCtxMatches env sig w Γ cx)
    (hdv : denoteVal Γ.length dv = some dA)
    (hA : DHasType env sig w Γ A (.sort l))
    (hdA : DHasType env sig w Γ dA (.sort l))
    (hEq : DEqTm env sig w Γ A dA (.sort l)) :
    NCtxMatches env sig w (.bind A :: Γ) (cx.bind dv) where
  depthEq := congrArg Nat.succ hcx.depthEq
  envLen := congrArg Nat.succ hcx.envLen
  envDenote :=
    let ⟨ss, hden⟩ := hcx.envDenote
    ⟨.var 0 :: ss.map (shift 1 0), by
      change denoteEnv (Γ.length + 1) (nFresh cx.depth :: cx.env) = some (.var 0 :: ss.map (shift 1 0))
      rw [hcx.depthEq]; exact denoteEnvCons (denoteValFresh Γ.length) (denoteEnvShift Γ.length hden)⟩
  envOk := fun k v hk => by
    cases k with
    | zero =>
      cases Option.some.inj hk
      exact ⟨.var 0, by rw [hcx.depthEq]; exact denoteValFresh Γ.length, rfl⟩
    | succ k =>
      have ⟨dv', hdv', hm⟩ := hcx.envOk k v hk
      refine ⟨shift 1 0 dv', denoteValShift Γ.length hdv', ?_⟩
      cases hlv : lookupVal Γ k with
      | none =>
        have hlv' : lookupVal (.bind A :: Γ) (k + 1) = none := by
          change Option.map (shift 1 0) (lookupVal Γ k) = none; rw [hlv]; rfl
        rw [hlv']; rw [hlv] at hm; rw [hm]; rfl
      | some lv =>
        have hlv' : lookupVal (.bind A :: Γ) (k + 1) = some (shift 1 0 lv) := by
          change Option.map (shift 1 0) (lookupVal Γ k) = some (shift 1 0 lv); rw [hlv]; rfl
        rw [hlv']; rw [hlv] at hm
        have ⟨T, hkT, hdvT, heqT⟩ := hm
        exact ⟨shift 1 0 T, by change (lookupTy Γ k).map (shift 1 0) = some _; rw [hkT]; rfl,
          dWeakeningHead he hs hdvT, dWeakeningHeadEq he hs heqT⟩
  tysOk := fun k tv hk => by
    cases k with
    | zero =>
      cases Option.some.inj hk
      exact ⟨shift 1 0 dA, shift 1 0 A, l, rfl, denoteValShift Γ.length hdv,
        dWeakeningHead he hs hA, dWeakeningHead he hs hdA, dWeakeningHeadEq he hs hEq⟩
    | succ k =>
      have ⟨dTy, T, l', hT, hdv', hTS, hdS, heqT⟩ := hcx.tysOk k tv hk
      exact ⟨shift 1 0 dTy, shift 1 0 T, l',
        by change (lookupTy Γ k).map (shift 1 0) = some _; rw [hT]; rfl,
        denoteValShift Γ.length hdv',
        dWeakeningHead he hs hTS, dWeakeningHead he hs hdS, dWeakeningHeadEq he hs heqT⟩
  tysLen := congrArg Nat.succ hcx.tysLen

private theorem NCtxMatches.define {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {cx : NCtx} {ty dty val dval : DTm} {tv vv : NVal} {l : XingLevel}
    (hcx : NCtxMatches env sig w Γ cx)
    (htv : denoteVal Γ.length tv = some dty)
    (hvv : denoteVal Γ.length vv = some dval)
    (hty : DHasType env sig w Γ ty (.sort l))
    (hdty : DHasType env sig w Γ dty (.sort l))
    (hEqTy : DEqTm env sig w Γ ty dty (.sort l))
    (hdval : DHasType env sig w Γ dval ty)
    (hEqVal : DEqTm env sig w Γ val dval ty) :
    NCtxMatches env sig w (.defn ty val :: Γ) (cx.define tv vv) where
  depthEq := congrArg Nat.succ hcx.depthEq
  envLen := congrArg Nat.succ hcx.envLen
  envDenote :=
    let ⟨ss, hden⟩ := hcx.envDenote
    ⟨shift 1 0 dval :: ss.map (shift 1 0), by
      change denoteEnv (Γ.length + 1) (vv :: cx.env) = some (shift 1 0 dval :: ss.map (shift 1 0))
      exact denoteEnvCons (denoteValShift Γ.length hvv) (denoteEnvShift Γ.length hden)⟩
  envOk := fun k v hk => by
    cases k with
    | zero =>
      cases Option.some.inj hk
      exact ⟨shift 1 0 dval, denoteValShift Γ.length hvv,
        shift 1 0 ty, rfl, dWeakeningHead he hs hdval, dWeakeningHeadEq he hs hEqVal⟩
    | succ k =>
      have ⟨dv', hdv', hm⟩ := hcx.envOk k v hk
      refine ⟨shift 1 0 dv', denoteValShift Γ.length hdv', ?_⟩
      cases hlv : lookupVal Γ k with
      | none =>
        have hlv' : lookupVal (.defn ty val :: Γ) (k + 1) = none := by
          change Option.map (shift 1 0) (lookupVal Γ k) = none; rw [hlv]; rfl
        rw [hlv']; rw [hlv] at hm; rw [hm]; rfl
      | some lv =>
        have hlv' : lookupVal (.defn ty val :: Γ) (k + 1) = some (shift 1 0 lv) := by
          change Option.map (shift 1 0) (lookupVal Γ k) = some (shift 1 0 lv); rw [hlv]; rfl
        rw [hlv']; rw [hlv] at hm
        have ⟨T, hkT, hdvT, heqT⟩ := hm
        exact ⟨shift 1 0 T, by change (lookupTy Γ k).map (shift 1 0) = some _; rw [hkT]; rfl,
          dWeakeningHead he hs hdvT, dWeakeningHeadEq he hs heqT⟩
  tysOk := fun k tv' hk => by
    cases k with
    | zero =>
      cases Option.some.inj hk
      exact ⟨shift 1 0 dty, shift 1 0 ty, l, rfl, denoteValShift Γ.length htv,
        dWeakeningHead he hs hty, dWeakeningHead he hs hdty, dWeakeningHeadEq he hs hEqTy⟩
    | succ k =>
      have ⟨dTy, T, l', hT, hdv', hTS, hdS, heqT⟩ := hcx.tysOk k tv' hk
      exact ⟨shift 1 0 dTy, shift 1 0 T, l',
        by change (lookupTy Γ k).map (shift 1 0) = some _; rw [hT]; rfl,
        denoteValShift Γ.length hdv',
        dWeakeningHead he hs hTS, dWeakeningHead he hs hdS, dWeakeningHeadEq he hs heqT⟩
  tysLen := congrArg Nat.succ hcx.tysLen

/-- Substitution `σ` is pointwise `DEqTm`-equivalent to the identity variable map in `Γ`. -/
private def EnvSubIdEq (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (Γ : List DCtxEntry) (σ : Nat → DTm) : Prop :=
  ∀ k A, lookupTy Γ k = some A →
    DEqTm env sig w Γ (.var k) (σ k) A ∧ DHasType env sig w Γ (σ k) A

private theorem EnvSubIdEq.lift {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (hs : DescSigWf env sig)
    {Γ : List DCtxEntry} {σ : Nat → DTm} {e : DCtxEntry}
    (hσ : EnvSubIdEq env sig w Γ σ) :
    EnvSubIdEq env sig w (e :: Γ) (pLift σ) := by
  intro k A hk
  cases k with
  | zero => exact ⟨.refl (.var hk), .var hk⟩
  | succ k =>
    have hlu : (lookupTy Γ k).map (shift 1 0) = some A := by cases e <;> exact hk
    cases h0 : lookupTy Γ k with
    | none => rw [h0] at hlu; cases hlu
    | some A0 =>
      rw [h0] at hlu; cases Option.some.inj hlu
      have ⟨heq, ht⟩ := hσ k A0 h0
      exact ⟨dWeakeningHeadEq he hs heq, dWeakeningHead he hs ht⟩

private theorem dPSubstIdEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig) :
    ∀ {Γ : List DCtxEntry} {t T : DTm} {σ : Nat → DTm},
      DCtxWf env sig w Γ →
      EnvSubIdEq env sig w Γ σ →
      DHasType env sig w Γ t T →
      DEqTm env sig w Γ t (pSubst σ t) T ∧ DHasType env sig w Γ (pSubst σ t) T
  | _, _, _, _, _, hσ, .var hk => hσ _ _ hk
  | _, _, _, _, _, _, .sort l => ⟨.refl (.sort l), .sort l⟩
  | _, _, _, _, _, _, .const id ls ty hty hlen hw =>
    ⟨.refl (.const id ls ty hty hlen hw), .const id ls ty hty hlen hw⟩
  | _, _, _, _, _, _, .ind tag lvls d hd hlen =>
    ⟨.refl (.ind tag lvls d hd hlen), .ind tag lvls d hd hlen⟩
  | _, _, _, _, _, _, .ctor tag ci lvls d c hd hc hlen =>
    ⟨.refl (.ctor tag ci lvls d c hd hc hlen), .ctor tag ci lvls d c hd hc hlen⟩
  | _, _, _, _, _, _, .recTm tag recLvls d hd hlen =>
    ⟨.refl (.recTm tag recLvls d hd hlen), .recTm tag recLvls d hd hlen⟩
  | _, _, _, _, hΓ, hσ, .pi hA hB => by
    have ⟨hEqA, hA'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hA
    have ⟨hEqB, hB'⟩ := dPSubstIdEq he heT hs hsD (.bind hΓ hA) (hσ.lift he hs) hB
    exact ⟨.piCong hEqA hEqB, .pi hA' (dCtxConvBind he hs hA hEqA hB')⟩
  | _, _, _, _, hΓ, hσ, .lam hA hb => by
    have ⟨hEqA, hA'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hA
    have ⟨hEqB, hb'⟩ := dPSubstIdEq he heT hs hsD (.bind hΓ hA) (hσ.lift he hs) hb
    have ⟨_, hBS⟩ := dHasTypeValidType he heT hs hsD (.bind hΓ hA) hb
    exact ⟨.lamCong hA hEqA hEqB,
      .conv (.lam hA' (dCtxConvBind he hs hA hEqA hb')) (.pi hA hBS) (.symm (.piCong hEqA (.refl hBS)))⟩
  | _, _, _, _, hΓ, hσ, .app hf ha => by
    have ⟨hEqF, hf'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hf
    have ⟨hEqA, ha'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ ha
    have ⟨_, hPiV⟩ := dHasTypeValidType he heT hs hsD hΓ hf
    have ⟨_, _, hAS, hBS, _⟩ := dPiInv hPiV
    have hTyEq := dSubstEqTm hAS hBS ha ha' hEqA
    exact ⟨.appCong hEqF hEqA,
      .conv (.app hf' ha') (dSubstTopPreservesTyping he hs hBS ha) (.symm hTyEq)⟩
  | _, _, _, _, hΓ, hσ, .letBind hty hv hb => by
    have ⟨hEqTy, hty'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hty
    have ⟨hEqV, hv'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hv
    have ⟨hEqB, hb'⟩ := dPSubstIdEq he heT hs hsD (.defn hΓ hty hv (dHasTypeWallBound hv)) (hσ.lift he hs) hb
    have ⟨lB, hBS⟩ := dHasTypeValidType he heT hs hsD (.defn hΓ hty hv (dHasTypeWallBound hv)) hb
    have hhv' := DHasType.conv hv' hty' hEqTy
    have hBS' := dCtxConvDefn he hs hty hEqTy hEqV hBS
    have hb'' := dCtxConvDefn he hs hty hEqTy hEqV hb'
    have hTyEq : DEqTm env sig w _ (substTop _ _) (substTop _ _) (.sort lB) :=
      .trans (.symm (.zeta hty hv hBS))
        (.trans (.letCong hty hEqTy hEqV (.refl hBS)) (.zeta hty' hhv' hBS'))
    exact ⟨.letCong hty hEqTy hEqV hEqB,
      .conv (.letBind hty' hhv' hb'') (dSubstTopPreservesTypingDefn he hs hBS hv) (.symm hTyEq)⟩
  | _, _, _, _, hΓ, hσ, .fix hyun hty hb => by
    have ⟨hEqTy, hty'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ hty
    have ⟨hEqB, hb'⟩ := dPSubstIdEq he heT hs hsD (.bind hΓ hty) (hσ.lift he hs) hb
    have hb'' := DHasType.conv (dCtxConvBind he hs hty hEqTy hb')
      (dWeakeningHead he hs hty') (dWeakeningHeadEq he hs hEqTy)
    exact ⟨.fixCong hyun hty hEqTy hEqB, .conv (.fix hyun hty' hb'') hty (.symm hEqTy)⟩
  | _, _, _, _, hΓ, hσ, .conv ht hB hEq => by
    have ⟨hEqT, ht'⟩ := dPSubstIdEq he heT hs hsD hΓ hσ ht
    exact ⟨.conv hEqT hB hEq, .conv ht' hB hEq⟩

private theorem nbeEnvSubIdEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    {Γ : List DCtxEntry} {cx : NCtx} {ss : List DTm}
    (hcx : NCtxMatches env sig w Γ cx)
    (hden : denoteEnv Γ.length cx.env = some ss) :
    EnvSubIdEq env sig w Γ (envSub ss) := by
  intro k A hk
  have hlt : k < cx.env.length := by rw [hcx.envLen]; exact lookupTySomeLt hk
  have hget : ∃ v, listGetOpt cx.env k = some v := by
    clear hden hcx hk
    generalize cx.env = es at hlt ⊢
    induction es generalizing k with
    | nil => exact absurd hlt (Nat.not_lt_zero _)
    | cons x xs ih =>
      cases k with
      | zero => exact ⟨x, rfl⟩
      | succ k => exact ih k (Nat.lt_of_succ_lt_succ hlt)
  have ⟨v, hv⟩ := hget
  have ⟨dv, hdv, hss⟩ := denoteEnvGetOpt Γ.length hden hv
  have ⟨dv', hdv', hm⟩ := hcx.envOk k v hv
  rw [hdv] at hdv'; cases Option.some.inj hdv'
  rw [envSubOfGetOpt hss]
  cases hlv : lookupVal Γ k with
  | none =>
    rw [hlv] at hm; subst hm
    exact ⟨.refl (.var hk), .var hk⟩
  | some lv =>
    rw [hlv] at hm
    have ⟨T0, hkT0, hdvT, heqT⟩ := hm
    rw [hk] at hkT0; cases Option.some.inj hkT0
    exact ⟨.trans (.deltaLocal hk hlv) heqT, hdvT⟩

/-- If `cx` matches `Γ` and `t : T` in `Γ`, substituting `cx.env`'s denoted terms preserves
    both typing and `DEqTm` equality (since every `let`-bound variable satisfies `var k ≡ lv ≡ dv`). -/
private theorem nbeEnvSubstEq {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    {Γ : List DCtxEntry} {cx : NCtx} {ss : List DTm}
    (hΓ : DCtxWf env sig w Γ)
    (hcx : NCtxMatches env sig w Γ cx)
    (hden : denoteEnv Γ.length cx.env = some ss) :
    ∀ {t T : DTm}, DHasType env sig w Γ t T →
      DEqTm env sig w Γ t (pSubst (envSub ss) t) T ∧
      DHasType env sig w Γ (pSubst (envSub ss) t) T :=
  dPSubstIdEq he heT hs hsD hΓ (nbeEnvSubIdEq hcx hden)

private theorem substTopShift10 (s t : DTm) : substTop s (shift 1 0 t) = t := by
  unfold substTop
  have haux : ∀ (u : DTm) (j : Nat) (s : DTm), substAt j s (shift 1 j u) = u := by
    intro u
    induction u with
    | var k =>
      intro j s
      unfold shift substAt
      cases hb : natBle j k with
      | true =>
        have hle := natBleTrueLe hb
        have hgt : natCmp (k + 1) j = .gt := natCmpOfGt (Nat.lt_succ_of_le hle)
        dsimp only; rw [hgt]; rfl
      | false =>
        have hlt : k < j := by
          cases Nat.lt_or_ge k j with
          | inl h => exact h
          | inr h => have := natBleOfLe h; rw [this] at hb; cases hb
        have hcmp : natCmp k j = .lt := natCmpOfLt hlt
        dsimp only; rw [hcmp]
    | sort _ | const _ _ | ind _ _ | ctor _ _ _ | recTm _ _ => intro _ _; rfl
    | pi a b iha ihb => intro j s; exact congr2 DTm.pi (iha j s) (ihb (j + 1) (shift 1 0 s))
    | lam a b iha ihb => intro j s; exact congr2 DTm.lam (iha j s) (ihb (j + 1) (shift 1 0 s))
    | app f a ihf iha => intro j s; exact congr2 DTm.app (ihf j s) (iha j s)
    | letBind ty v b iht ihv ihb =>
      intro j s; exact congr3 DTm.letBind (iht j s) (ihv j s) (ihb (j + 1) (shift 1 0 s))
    | fix ty b iht ihb => intro j s; exact congr2 DTm.fix (iht j s) (ihb (j + 1) (shift 1 0 s))
  exact haux t 0 s

/-- Simultaneous soundness of `nbeInferFuel`, `nbeSortOfFuel`, and `nbeCheckFuel` into `DHasType`. -/
private structure CheckerSoundAt (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) (fuel : Nat) : Prop where
  inferSound : ∀ Γ cx t v, DCtxWf env sig w Γ → NCtxMatches env sig w Γ cx →
    nbeInferFuel env sig w fuel cx t = some v →
    ∃ dT lT, denoteVal Γ.length v = some dT ∧
      DHasType env sig w Γ dT (.sort lT) ∧ DHasType env sig w Γ t dT
  sortSound : ∀ Γ cx t l, DCtxWf env sig w Γ → NCtxMatches env sig w Γ cx →
    nbeSortOfFuel env sig w fuel cx t = some l →
    DHasType env sig w Γ t (.sort l)
  checkSound : ∀ Γ cx t v dT lT, DCtxWf env sig w Γ → NCtxMatches env sig w Γ cx →
    denoteVal Γ.length v = some dT → DHasType env sig w Γ dT (.sort lT) →
    nbeCheckFuel env sig w fuel cx t v = true →
    DHasType env sig w Γ t dT

private theorem checkerSoundAtZero (env : DescIndEnv) (sig : DSig) (w : WallMask)
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    CheckerSoundAt env sig w he heT hs hsD hmeta 0 where
  inferSound := fun _ _ _ _ _ _ h => nomatch h
  sortSound := fun _ _ _ _ _ _ h => nomatch h
  checkSound := fun _ _ _ _ _ _ _ _ _ _ h => Bool.noConfusion h

private theorem checkerSoundAtStep {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) {fuel : Nat}
    (ih : CheckerSoundAt env sig w he heT hs hsD hmeta fuel) :
    CheckerSoundAt env sig w he heT hs hsD hmeta (fuel + 1) := by
  refine ⟨?_, ?_, ?_⟩
  -- inferSound
  · intro Γ cx t v hΓ hcx h
    cases t with
    | var k =>
      have ⟨dTy, T, l, hk, hdv, hTS, hdS, hEq⟩ := hcx.tysOk k v h
      exact ⟨dTy, l, hdv, hdS, .conv (.var hk) hdS hEq⟩
    | sort l =>
      cases Option.some.inj h
      exact ⟨.sort (.succ l), .succ (.succ l), rfl, .sort (.succ l), .sort l⟩
    | const id ls =>
      unfold nbeInferFuel at h
      cases hty : sig.tyOf id with | none => rw [hty] at h; cases h | some ty =>
      rw [hty] at h; dsimp only at h
      cases hc : natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc] at h; dsimp only at h
        have ⟨hlen, hw⟩ := boolAndTrue hc
        have hC : DHasType env sig w Γ (.const id ls) (instUnivTm (levelAt ls) ty) :=
          .const id ls ty hty (natEqBoolTrue hlen) (wallLeBoolSound hw)
        have ⟨lTy, hTyV⟩ := dHasTypeValidType he heT hs hsD hΓ hC
        have hcl := instUnivClosed (levelAt ls) 0 ty (hs.closedTy id ty hty)
        have hTyV' : DHasType env sig w Γ (pSubst (envSub []) (instUnivTm (levelAt ls) ty)) (.sort lTy) := by
          rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]; exact hTyV
        have ⟨dT, hdT, hEqT, hdTS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ rfl hTyV' h
        rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))] at hEqT
        exact ⟨dT, lTy, hdT, hdTS, .conv hC hdTS hEqT⟩
    | ind tag lvls =>
      unfold nbeInferFuel at h
      cases hd : env tag with | none => rw [hd] at h; cases h | some d =>
      rw [hd] at h; dsimp only at h
      cases hl : natEqBool lvls.length d.univParams with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h; dsimp only at h
        have hI : DHasType env sig w Γ (.ind tag lvls) (indArity d lvls) :=
          .ind tag lvls d hd (natEqBoolTrue hl)
        have ⟨lTy, hTyV⟩ := dHasTypeValidType he heT hs hsD hΓ hI
        have hcl := indArityClosed (he tag d hd) lvls
        have hTyV' : DHasType env sig w Γ (pSubst (envSub []) (indArity d lvls)) (.sort lTy) := by
          rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]; exact hTyV
        have ⟨dT, hdT, hEqT, hdTS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ rfl hTyV' h
        rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))] at hEqT
        exact ⟨dT, lTy, hdT, hdTS, .conv hI hdTS hEqT⟩
    | ctor tag ci lvls =>
      unfold nbeInferFuel at h
      cases hd : env tag with | none => rw [hd] at h; cases h | some d =>
      rw [hd] at h; dsimp only at h
      cases hgc : getCtorDesc d.ctors ci with | none => rw [hgc] at h; cases h | some c =>
      rw [hgc] at h; dsimp only at h
      cases hl : natEqBool lvls.length d.univParams with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h; dsimp only at h
        have hK : DHasType env sig w Γ (.ctor tag ci lvls) (ctorType tag d c lvls) :=
          .ctor tag ci lvls d c hd hgc (natEqBoolTrue hl)
        have ⟨lTy, hTyV⟩ := dHasTypeValidType he heT hs hsD hΓ hK
        have hcl := ctorTypeClosed (he tag d hd) hgc lvls
        have hTyV' : DHasType env sig w Γ (pSubst (envSub []) (ctorType tag d c lvls)) (.sort lTy) := by
          rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]; exact hTyV
        have ⟨dT, hdT, hEqT, hdTS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ rfl hTyV' h
        rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))] at hEqT
        exact ⟨dT, lTy, hdT, hdTS, .conv hK hdTS hEqT⟩
    | recTm tag recLvls =>
      unfold nbeInferFuel at h
      cases hd : env tag with | none => rw [hd] at h; cases h | some d =>
      rw [hd] at h; dsimp only at h
      cases hl : natEqBool recLvls.length (recLevelArity d) with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h; dsimp only at h
        have hR : DHasType env sig w Γ (.recTm tag recLvls) (recType tag d recLvls) :=
          .recTm tag recLvls d hd (natEqBoolTrue hl)
        have ⟨lTy, hTyV⟩ := dHasTypeValidType he heT hs hsD hΓ hR
        have hcl := recTypeClosed (he tag d hd) recLvls
        have hTyV' : DHasType env sig w Γ (pSubst (envSub []) (recType tag d recLvls)) (.sort lTy) := by
          rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]; exact hTyV
        have ⟨dT, hdT, hEqT, hdTS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ rfl hTyV' h
        rw [pSubstIdOn hcl (fun _ h0 => absurd h0 (Nat.not_lt_zero _))] at hEqT
        exact ⟨dT, lTy, hdT, hdTS, .conv hR hdTS hEqT⟩
    | pi A B =>
      unfold nbeInferFuel at h
      cases hsA : nbeSortOfFuel env sig w fuel cx A with | none => rw [hsA] at h; cases h | some l₁ =>
      rw [hsA] at h; dsimp only at h
      cases hevA : nbeEvalFuel fuel cx.env A with | none => rw [hevA] at h; cases h | some dv =>
      rw [hevA] at h; dsimp only at h
      cases hsB : nbeSortOfFuel env sig w fuel (cx.bind dv) B with | none => rw [hsB] at h; cases h | some l₂ =>
      rw [hsB] at h; cases Option.some.inj h
      have hA := ih.sortSound Γ cx A l₁ hΓ hcx hsA
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqAS, hA_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hA
      have ⟨dA, hdA, hEqA, hdAS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hA_sub hevA
      have hB := ih.sortSound (.bind A :: Γ) (cx.bind dv) B l₂ (.bind hΓ hA)
        (hcx.bind he hs hdA hA hdAS (.trans hEqAS hEqA)) hsB
      exact ⟨.sort (.imax l₁ l₂), .succ (.imax l₁ l₂), rfl, .sort (.imax l₁ l₂), .pi hA hB⟩
    | lam A body =>
      unfold nbeInferFuel at h
      cases hsA : nbeSortOfFuel env sig w fuel cx A with | none => rw [hsA] at h; cases h | some lA =>
      rw [hsA] at h; dsimp only at h
      cases hevA : nbeEvalFuel fuel cx.env A with | none => rw [hevA] at h; cases h | some dv =>
      rw [hevA] at h; dsimp only at h
      cases hiB : nbeInferFuel env sig w fuel (cx.bind dv) body with | none => rw [hiB] at h; cases h | some bt =>
      rw [hiB] at h; dsimp only at h
      cases hq : quoteValFuel fuel (cx.bind dv).depth bt with | none => rw [hq] at h; cases h | some qbt =>
      rw [hq] at h; cases Option.some.inj h
      have hA := ih.sortSound Γ cx A lA hΓ hcx hsA
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqAS, hA_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hA
      have ⟨dA, hdA, hEqA, hdAS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hA_sub hevA
      have hcx' := hcx.bind he hs hdA hA hdAS (.trans hEqAS hEqA)
      have ⟨dB, lB, hdB, hdBS, hb⟩ := ih.inferSound (.bind A :: Γ) (cx.bind dv) body bt (.bind hΓ hA) hcx' hiB
      have hq' : quoteValFuel fuel (List.length (.bind A :: Γ)) bt = some qbt := by
        rw [← hcx'.depthEq]; exact hq
      have ⟨hEqQ, hqBS⟩ := quoteValFuelSound he heT hs hsD hmeta (.bind hΓ hA) hdB hdBS hq'
      have hbQ : DHasType env sig w (.bind A :: Γ) body qbt := .conv hb hqBS hEqQ
      have hqCl : isClosedAt (Γ.length + 1) qbt = true := quoteValFuelClosedAt hq'
      have hLiftId : pSubst (pLift (envSub (freshVars Γ.length))) qbt = qbt := by
        refine pSubstIdOn hqCl (fun k hk => ?_)
        cases k with
        | zero => rfl
        | succ k =>
          change shift 1 0 (envSub (freshVars Γ.length) k) = .var (k + 1)
          rw [envSubFresh (Nat.lt_of_succ_lt_succ hk)]; rfl
      have hdPi : denoteVal Γ.length (.pi dv ⟨nFreshEnv cx.depth, qbt⟩) = some (.pi dA qbt) := by
        unfold denoteVal denoteClo
        have hfr : denoteSpine Γ.length (nFreshEnv Γ.length) = some (freshVars Γ.length) :=
          denoteEnvFresh Γ.length
        rw [hdA, hcx.depthEq, hfr]; dsimp only
        rw [hLiftId]
      have hEqPi : DEqTm env sig w Γ (.pi A qbt) (.pi dA qbt) (.sort (.imax lA lB)) :=
        .piCong (.trans hEqAS hEqA) (.refl hqBS)
      have hqBS' : DHasType env sig w (.bind dA :: Γ) qbt (.sort lB) :=
        dCtxConvBind he hs hA (.trans hEqAS hEqA) hqBS
      exact ⟨.pi dA qbt, .imax lA lB, hdPi, .pi hdAS hqBS',
        .conv (.lam hA hbQ) (.pi hdAS hqBS') hEqPi⟩
    | app fn arg =>
      unfold nbeInferFuel at h
      cases hiF : nbeInferFuel env sig w fuel cx fn with | none => rw [hiF] at h; cases h | some ft =>
      rw [hiF] at h; dsimp only at h
      cases hwp : nbeWhnfToPi env sig fuel cx.depth ft with | none => rw [hwp] at h; cases h | some dc =>
      cases dc with | mk d c =>
      rw [hwp] at h; dsimp only at h
      cases hchA : nbeCheckFuel env sig w fuel cx arg d with | false => rw [hchA] at h; cases h | true =>
      rw [hchA] at h; dsimp only at h
      cases hevA : nbeEvalFuel fuel cx.env arg with | none => rw [hevA] at h; cases h | some av =>
      rw [hevA] at h; dsimp only at h
      have ⟨dFt, lFt, hdFt, hdFtS, hfn⟩ := ih.inferSound Γ cx fn ft hΓ hcx hiF
      unfold nbeWhnfToPi at hwp
      cases hw : nbeWhnfFuel env sig fuel cx.depth ft with | none => rw [hw] at hwp; cases hwp | some wft =>
      rw [hw] at hwp
      cases wft with
      | sort _ | lam _ _ | neu _ _ => cases hwp
      | pi d' c' =>
        cases Option.some.inj hwp
        rw [hcx.depthEq] at hw
        have ⟨dPi, hdPi, hEqPi, hPiS⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdFt hdFtS hw
        unfold denoteVal at hdPi
        cases hdd : denoteVal Γ.length d with | none => rw [hdd] at hdPi; cases hdPi | some dA =>
        cases hcc : denoteClo Γ.length c with | none => rw [hdd, hcc] at hdPi; cases hdPi | some dB =>
        rw [hdd, hcc] at hdPi; cases Option.some.inj hdPi
        have ⟨lA, lB, hdAS, hdBS, _⟩ := dPiInv hPiS
        have harg := ih.checkSound Γ cx arg d dA lA hΓ hcx hdd hdAS hchA
        have ⟨ss, hden⟩ := hcx.envDenote
        have ⟨hEqAS, harg_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden harg
        have ⟨da, hda, hEqA, hdaT⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden harg_sub hevA
        cases c with | mk envC bodyC =>
        unfold denoteClo at hcc
        cases hρC : denoteSpine Γ.length envC with | none => rw [hρC] at hcc; cases hcc | some ssC =>
        rw [hρC] at hcc; cases Option.some.inj hcc
        have hSubT : DHasType env sig w Γ (pSubst (envSub (da :: ssC)) bodyC) (.sort lB) := by
          rw [← substTopPSubstLift da ssC bodyC]
          exact dSubstTopPreservesTyping he hs hdBS hdaT
        have ⟨dr, hdr, hEqR, hdrS⟩ :=
          nbeEvalFuelSound he heT hs hsD hmeta hΓ (denoteEnvCons hda hρC) hSubT h
        rw [← substTopPSubstLift da ssC bodyC] at hEqR
        have hTyEq := dSubstEqTm hdAS hdBS harg hdaT (.trans hEqAS hEqA)
        have hfn' : DHasType env sig w Γ fn (.pi dA (pSubst (pLift (envSub ssC)) bodyC)) :=
          .conv hfn hPiS hEqPi
        exact ⟨dr, lB, hdr, hdrS, .conv (.app hfn' harg) hdrS (.trans hTyEq hEqR)⟩
    | letBind ty val body =>
      unfold nbeInferFuel at h
      cases hsT : nbeSortOfFuel env sig w fuel cx ty with | none => rw [hsT] at h; cases h | some lTy =>
      rw [hsT] at h; dsimp only at h
      cases hevT : nbeEvalFuel fuel cx.env ty with | none => rw [hevT] at h; cases h | some tv =>
      rw [hevT] at h; dsimp only at h
      cases hchV : nbeCheckFuel env sig w fuel cx val tv with | false => rw [hchV] at h; cases h | true =>
      rw [hchV] at h; dsimp only at h
      cases hevV : nbeEvalFuel fuel cx.env val with | none => rw [hevV] at h; cases h | some vv =>
      rw [hevV] at h; dsimp only at h
      cases hiB : nbeInferFuel env sig w fuel (cx.define tv vv) body with | none => rw [hiB] at h; cases h | some bt =>
      rw [hiB] at h; dsimp only at h
      cases hq : quoteValFuel fuel (cx.depth + 1) bt with | none => rw [hq] at h; cases h | some qbt =>
      rw [hq] at h; dsimp only at h
      have hty := ih.sortSound Γ cx ty lTy hΓ hcx hsT
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqTS, hty_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hty
      have ⟨dty, hdt, hEqT, hdtyS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hty_sub hevT
      have hvalT : DHasType env sig w Γ val dty := ih.checkSound Γ cx val tv dty lTy hΓ hcx hdt hdtyS hchV
      have hval : DHasType env sig w Γ val ty := .conv hvalT hty (.symm (.trans hEqTS hEqT))
      have ⟨hEqVS, hval_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hval
      have ⟨dval, hdvv, hEqV, hdvT⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hval_sub hevV
      have hcx' := hcx.define he hs hdt hdvv hty hdtyS (.trans hEqTS hEqT) hdvT (.trans hEqVS hEqV)
      have hΓ' : DCtxWf env sig w (.defn ty val :: Γ) := .defn hΓ hty hval (dHasTypeWallBound hval)
      have ⟨dB, lB, hdB, hdBS, hb⟩ := ih.inferSound (.defn ty val :: Γ) (cx.define tv vv) body bt hΓ' hcx' hiB
      have hq' : quoteValFuel fuel (List.length (.defn ty val :: Γ)) bt = some qbt := by
        change quoteValFuel fuel (Γ.length + 1) bt = some qbt
        rw [← hcx.depthEq]; exact hq
      have ⟨hEqQ, hqBS⟩ := quoteValFuelSound he heT hs hsD hmeta hΓ' hdB hdBS hq'
      have hbQ : DHasType env sig w (.defn ty val :: Γ) body qbt := .conv hb hqBS hEqQ
      have hqLift := dPSubstIdEq he heT hs hsD hΓ' ((nbeEnvSubIdEq hcx hden).lift he hs) hqBS
      have hqBS_sub : DHasType env sig w Γ (pSubst (envSub (dval :: ss)) qbt) (.sort lB) := by
        rw [← substTopPSubstLift dval ss qbt]
        exact dSubstTopPreservesTypingDefn he hs
          (dCtxConvDefn he hs hty (.refl hty) (.trans hEqVS hEqV) hqLift.2) hdvT
      have ⟨dr, hdr, hEqR, hdrS⟩ :=
        nbeEvalFuelSound he heT hs hsD hmeta hΓ (denoteEnvCons hdvv hden) hqBS_sub h
      rw [← substTopPSubstLift dval ss qbt] at hEqR
      have hTyEq : DEqTm env sig w Γ (substTop val qbt) (substTop dval (pSubst (pLift (envSub ss)) qbt)) (.sort lB) :=
        .trans (.symm (.zeta hty hval hqBS))
          (.trans (.letCong hty (.refl hty) (.trans hEqVS hEqV) hqLift.1)
            (.zeta hty hdvT (dCtxConvDefn he hs hty (.refl hty) (.trans hEqVS hEqV) hqLift.2)))
      exact ⟨dr, lB, hdr, hdrS,
        .conv (.letBind hty hval hbQ) hdrS (.trans hTyEq hEqR)⟩
    | fix ty body =>
      unfold nbeInferFuel at h
      cases hyun : w.yun with | false => rw [hyun] at h; cases h | true =>
      rw [hyun] at h; dsimp only at h
      cases hsT : nbeSortOfFuel env sig w fuel cx ty with | none => rw [hsT] at h; cases h | some lTy =>
      rw [hsT] at h; dsimp only at h
      cases hevT : nbeEvalFuel fuel cx.env ty with | none => rw [hevT] at h; cases h | some tv =>
      rw [hevT] at h; dsimp only at h
      cases hchB : nbeCheckFuel env sig w fuel (cx.bind tv) body tv with | false => rw [hchB] at h; cases h | true =>
      rw [hchB] at h; cases Option.some.inj h
      have hty := ih.sortSound Γ cx ty lTy hΓ hcx hsT
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqTS, hty_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hty
      have ⟨dty, hdt, hEqT, hdtyS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hty_sub hevT
      have hcx' := hcx.bind he hs hdt hty hdtyS (.trans hEqTS hEqT)
      have hbD := ih.checkSound (.bind ty :: Γ) (cx.bind v) body v (shift 1 0 dty) lTy
        (.bind hΓ hty) hcx' (denoteValShift Γ.length hdt) (dWeakeningHead he hs hdtyS) hchB
      have hb := DHasType.conv hbD (dWeakeningHead he hs hty) (.symm (dWeakeningHeadEq he hs (.trans hEqTS hEqT)))
      exact ⟨dty, lTy, hdt, hdtyS, .conv (.fix hyun hty hb) hdtyS (.trans hEqTS hEqT)⟩
  -- sortSound
  · intro Γ cx t l hΓ hcx h
    unfold nbeSortOfFuel at h
    cases hi : nbeInferFuel env sig w fuel cx t with | none => rw [hi] at h; cases h | some ty =>
    rw [hi] at h; dsimp only at h
    cases hw : nbeWhnfFuel env sig fuel cx.depth ty with | none => rw [hw] at h; cases h | some wty =>
    rw [hw] at h
    cases wty with
    | sort l0 =>
      cases Option.some.inj h
      have ⟨dT, lT, hdv, hdTS, ht⟩ := ih.inferSound Γ cx t ty hΓ hcx hi
      rw [hcx.depthEq] at hw
      have ⟨dW, hdW, hEq, hSort⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdv hdTS hw
      cases Option.some.inj hdW
      exact .conv ht hSort hEq
    | pi _ _ | lam _ _ | neu _ _ => cases h
  -- checkSound
  · intro Γ cx t v dT lT hΓ hcx hdv hdTS h
    cases t with
    | lam A body =>
      unfold nbeCheckFuel at h
      cases hsA : nbeSortOfFuel env sig w fuel cx A with | none => rw [hsA] at h; exact Bool.noConfusion h | some lA =>
      rw [hsA] at h; dsimp only at h
      cases hevA : nbeEvalFuel fuel cx.env A with | none => rw [hevA] at h; exact Bool.noConfusion h | some dv =>
      rw [hevA] at h; dsimp only at h
      cases hpi : nbeWhnfToPi env sig fuel cx.depth v with | none => rw [hpi] at h; exact Bool.noConfusion h | some dc =>
      cases dc with | mk d c =>
      rw [hpi] at h; dsimp only at h
      cases hcv : nbeConvFuel env sig w fuel cx.depth dv d with | false => rw [hcv] at h; exact Bool.noConfusion h | true =>
      rw [hcv] at h; dsimp only at h
      cases hcod : nbeInstFuel fuel c (nFresh cx.depth) with | none => rw [hcod] at h; exact Bool.noConfusion h | some cod =>
      rw [hcod] at h; dsimp only at h
      have hA := ih.sortSound Γ cx A lA hΓ hcx hsA
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqAS, hA_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hA
      have ⟨dA, hdA, hEqA, hdAS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hA_sub hevA
      rw [hcx.depthEq] at hpi hcv hcod
      unfold nbeWhnfToPi at hpi
      cases hw : nbeWhnfFuel env sig fuel Γ.length v with | none => rw [hw] at hpi; cases hpi | some wv =>
      rw [hw] at hpi
      cases wv with
      | sort _ | lam _ _ | neu _ _ => cases hpi
      | pi d' c' =>
        cases Option.some.inj hpi
        have ⟨dPi, hdPi, hEqPi, hPiS⟩ := nbeWhnfFuelSound he heT hs hsD hmeta fuel hΓ hdv hdTS hw
        unfold denoteVal at hdPi
        cases hdd : denoteVal Γ.length d with | none => rw [hdd] at hdPi; cases hdPi | some dd =>
        cases hcc : denoteClo Γ.length c with | none => rw [hdd, hcc] at hdPi; cases hdPi | some dc =>
        rw [hdd, hcc] at hdPi; cases Option.some.inj hdPi
        have ⟨ld, lB, hddS, hdcS, _⟩ := dPiInv hPiS
        have hLvD := nbeConvFuelSortUniq he heT hs hsD hmeta hΓ hdA hdd hdAS hddS hcv
        have hddS' : DHasType env sig w Γ dd (.sort lA) := .conv hddS (.sort lA) (.symm (.sortLvl hLvD))
        have hEqDom := nbeConvFuelSound he heT hs hsD hmeta hΓ hdA hdd hdAS hddS' hcv
        have hEqDomA : DEqTm env sig w Γ A dd (.sort lA) := .trans (.trans hEqAS hEqA) hEqDom
        cases c with | mk envC bodyC =>
        unfold denoteClo at hcc
        cases hρC : denoteSpine Γ.length envC with | none => rw [hρC] at hcc; cases hcc | some ssC =>
        rw [hρC] at hcc; cases Option.some.inj hcc
        have ⟨hrC, hSubC⟩ := erConvDenoteEnvLift Γ.length envC ssC bodyC hρC
        have hdcS_A : DHasType env sig w (.bind A :: Γ) (pSubst (pLift (envSub ssC)) bodyC) (.sort lB) :=
          dCtxConvBind he hs hddS' (.symm hEqDomA) hdcS
        have hdcS' : DHasType env sig w (.bind A :: Γ)
            (pSubst (envSub (.var 0 :: ssC.map (shift 1 0))) bodyC) (.sort lB) := by
          rw [hSubC]; exact hdcS_A
        have ⟨dc', hdc', hEqCod, hdc'S⟩ :=
          nbeEvalFuelSound he heT hs hsD hmeta (.bind hΓ hA) hrC hdcS' hcod
        rw [hSubC] at hEqCod
        have hcx' := hcx.bind he hs hdA hA hdAS (.trans hEqAS hEqA)
        have hb := ih.checkSound (.bind A :: Γ) (cx.bind dv) body cod dc' lB (.bind hΓ hA) hcx' hdc' hdc'S h
        have hb' : DHasType env sig w (.bind A :: Γ) body (pSubst (pLift (envSub ssC)) bodyC) :=
          .conv hb hdcS_A (.symm hEqCod)
        have hEqPiA : DEqTm env sig w Γ
            (.pi A (pSubst (pLift (envSub ssC)) bodyC))
            (.pi dd (pSubst (pLift (envSub ssC)) bodyC)) (.sort (.imax lA lB)) :=
          .piCong hEqDomA (.refl hdcS_A)
        have hLvPi : LevelEq (.imax lA lB) lT :=
          dSortUniqSameOfPiInj he heT hs hsD hmeta.piInj hΓ (.pi hddS' hdcS) hPiS
        have hEqPiA' : DEqTm env sig w Γ
            (.pi A (pSubst (pLift (envSub ssC)) bodyC))
            (.pi dd (pSubst (pLift (envSub ssC)) bodyC)) (.sort lT) :=
          .conv hEqPiA (.sort lT) (.symm (.sortLvl (levelEqSymm hLvPi)))
        exact .conv (.lam hA hb') hdTS (.symm (.trans hEqPi (.symm hEqPiA')))
    | letBind ty val body =>
      unfold nbeCheckFuel at h
      cases hsT : nbeSortOfFuel env sig w fuel cx ty with | none => rw [hsT] at h; exact Bool.noConfusion h | some lTy =>
      rw [hsT] at h; dsimp only at h
      cases hevT : nbeEvalFuel fuel cx.env ty with | none => rw [hevT] at h; exact Bool.noConfusion h | some tv =>
      rw [hevT] at h; dsimp only at h
      cases hchV : nbeCheckFuel env sig w fuel cx val tv with | false => rw [hchV] at h; exact Bool.noConfusion h | true =>
      rw [hchV] at h; dsimp only at h
      cases hevV : nbeEvalFuel fuel cx.env val with | none => rw [hevV] at h; exact Bool.noConfusion h | some vv =>
      rw [hevV] at h; dsimp only at h
      have hty := ih.sortSound Γ cx ty lTy hΓ hcx hsT
      have ⟨ss, hden⟩ := hcx.envDenote
      have ⟨hEqTS, hty_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hty
      have ⟨dty, hdt, hEqT, hdtyS⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hty_sub hevT
      have hvalT := ih.checkSound Γ cx val tv dty lTy hΓ hcx hdt hdtyS hchV
      have hval : DHasType env sig w Γ val ty := .conv hvalT hty (.symm (.trans hEqTS hEqT))
      have ⟨hEqVS, hval_sub⟩ := nbeEnvSubstEq he heT hs hsD hΓ hcx hden hval
      have ⟨dval, hdvv, hEqV, hdvT⟩ := nbeEvalFuelSound he heT hs hsD hmeta hΓ hden hval_sub hevV
      have hcx' := hcx.define he hs hdt hdvv hty hdtyS (.trans hEqTS hEqT) hdvT (.trans hEqVS hEqV)
      have hb := ih.checkSound (.defn ty val :: Γ) (cx.define tv vv) body v (shift 1 0 dT) lT
        (.defn hΓ hty hval (dHasTypeWallBound hval)) hcx'
        (denoteValShift Γ.length hdv) (dWeakeningHead he hs hdTS) h
      have hlet : DHasType env sig w Γ (.letBind ty val body) (substTop val (shift 1 0 dT)) :=
        .letBind hty hval hb
      rwa [substTopShift10] at hlet
    | var _ | sort _ | const _ _ | ind _ _ | pi _ _ | app _ _
    | fix _ _ | ctor _ _ _ | recTm _ _ =>
      unfold nbeCheckFuel at h
      cases hi : nbeInferFuel env sig w fuel cx _ with | none => rw [hi] at h; exact Bool.noConfusion h | some it =>
      rw [hi] at h; dsimp only at h
      have ⟨dI, lI, hdi, hdIS, ht⟩ := ih.inferSound Γ cx _ it hΓ hcx hi
      rw [hcx.depthEq] at h
      have hLv := nbeConvFuelSortUniq he heT hs hsD hmeta hΓ hdi hdv hdIS hdTS h
      have hdTS' : DHasType env sig w Γ dT (.sort lI) := .conv hdTS (.sort lI) (.symm (.sortLvl hLv))
      have hEq := nbeConvFuelSound he heT hs hsD hmeta hΓ hdi hdv hdIS hdTS' h
      exact .conv ht hdTS' hEq

private theorem checkerSoundAtAll {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w) :
    ∀ fuel : Nat, CheckerSoundAt env sig w he heT hs hsD hmeta fuel
  | 0 => checkerSoundAtZero env sig w he heT hs hsD hmeta
  | fuel + 1 => checkerSoundAtStep he heT hs hsD hmeta
      (checkerSoundAtAll he heT hs hsD hmeta fuel)

/-- Soundness of the bidirectional NbE type inferencer `nbeInferFuel` into `DHasType`. -/
theorem nbeInferFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {fuel : Nat} {Γ : List DCtxEntry} {cx : NCtx} {t : DTm} {v : NVal}
    (hΓ : DCtxWf env sig w Γ) (hcx : NCtxMatches env sig w Γ cx)
    (h : nbeInferFuel env sig w fuel cx t = some v) :
    ∃ dT lT, denoteVal Γ.length v = some dT ∧
      DHasType env sig w Γ dT (.sort lT) ∧ DHasType env sig w Γ t dT :=
  (checkerSoundAtAll he heT hs hsD hmeta fuel).inferSound Γ cx t v hΓ hcx h

/-- Soundness of `nbeSortOfFuel` into `DHasType _ _ _ _ t (.sort l)`. -/
theorem nbeSortOfFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {fuel : Nat} {Γ : List DCtxEntry} {cx : NCtx} {t : DTm} {l : XingLevel}
    (hΓ : DCtxWf env sig w Γ) (hcx : NCtxMatches env sig w Γ cx)
    (h : nbeSortOfFuel env sig w fuel cx t = some l) :
    DHasType env sig w Γ t (.sort l) :=
  (checkerSoundAtAll he heT hs hsD hmeta fuel).sortSound Γ cx t l hΓ hcx h

/-- Soundness of the bidirectional NbE type checker `nbeCheckFuel` into `DHasType`. -/
theorem nbeCheckFuelSound {env : DescIndEnv} {sig : DSig} {w : WallMask}
    (he : DescEnvWf env) (heT : DescEnvTypesWf env sig)
    (hs : DescSigWf env sig) (hsD : DescSigDefsWf env sig)
    (hmeta : NbeTypingMeta env sig w)
    {fuel : Nat} {Γ : List DCtxEntry} {cx : NCtx} {t : DTm} {v : NVal} {dT : DTm} {lT : XingLevel}
    (hΓ : DCtxWf env sig w Γ) (hcx : NCtxMatches env sig w Γ cx)
    (hdv : denoteVal Γ.length v = some dT) (hdTS : DHasType env sig w Γ dT (.sort lT))
    (h : nbeCheckFuel env sig w fuel cx t v = true) :
    DHasType env sig w Γ t dT :=
  (checkerSoundAtAll he heT hs hsD hmeta fuel).checkSound Γ cx t v dT lT hΓ hcx hdv hdTS h

/-! ## 7. Concrete Executable NbE Witnesses (`β`, `ζ`, `Π`-`η`, `ι`, `Hidden`, `Fix`) -/

/-- Witness 1 (β): `nbeEvalFuel` + `quoteValFuel` reduces `(λ x : Prop, x) P` to `P`
    in a de Bruijn level environment without syntactic shifting. -/
theorem nbeBetaWitness :
    let body := DTm.app (.lam (.sort .zero) (.var 0)) (.var 0)
    (do
      let v ← nbeEvalFuel 10 [nFresh 0] body
      quoteValFuel 10 1 v) = some (.var 0) := rfl

/-- Witness 2 (ζ): `nbeEvalFuel` + `quoteValFuel` reduces `let x : Prop := P in x`
    by pushing onto `NEnv` (no shifting). -/
theorem nbeZetaWitness :
    let body := DTm.letBind (.sort .zero) (.var 0) (.var 0)
    (do
      let v ← nbeEvalFuel 10 [nFresh 0] body
      quoteValFuel 10 1 v) = some (.var 0) := rfl

/-- Witness 3 (Π-η): `nbeConvFuel` equates neutral `f` with `λ x : Prop, f x` at depth `1`. -/
theorem nbePiEtaWitness :
    let fVal := nFresh 0
    let etaVal := NVal.lam (.sort .zero) ⟨[fVal], .app (.var 1) (.var 0)⟩
    nbeConvFuel wenCoreDescEnv emptyDSig WallMask.li 12 1 fVal etaVal = true := rfl

/-- Witness 4 (Π-η, negative): `nbeConvFuel` rejects two distinct neutral variables. -/
theorem nbeConvRejectsDistinctVars :
    nbeConvFuel wenCoreDescEnv emptyDSig WallMask.li 12 2 (nFresh 0) (nFresh 1) = false := rfl

/-- Witness 5 (ι on `Bool`): `Bool.rec (λ _, Bool) true false false ⟶ false`. -/
theorem nbeIotaBoolWitness :
    let m : NVal := .lam (.neu (.ind tagBool []) []) ⟨[], .ind tagBool []⟩
    let bTrue : NVal := .neu (.ctor tagBool 0 []) []
    let bFalse : NVal := .neu (.ctor tagBool 1 []) []
    let recApp : NVal := .neu (.recTm tagBool [.succ .zero]) [m, bTrue, bFalse, bFalse]
    nbeWhnfFuel wenCoreDescEnv emptyDSig 16 0 recApp = some bFalse := rfl

/-- Witness 6 (ι on `Nat`): `Nat.rec (λ _, Nat) zero (λ _ ih, succ ih) (succ zero) ≡ succ zero`. -/
theorem nbeIotaNatWitness :
    let natTy : NVal := .neu (.ind tagNat []) []
    let z : NVal := .neu (.ctor tagNat 0 []) []
    let m : NVal := .lam natTy ⟨[], .ind tagNat []⟩
    let step : NVal := .lam natTy ⟨[], .lam (.ind tagNat []) (.app (.ctor tagNat 1 []) (.var 0))⟩
    let one : NVal := .neu (.ctor tagNat 1 []) [z]
    let recApp : NVal := .neu (.recTm tagNat [.succ .zero]) [m, z, step, one]
    nbeConvFuel wenCoreDescEnv emptyDSig WallMask.li 32 0 recApp one = true := rfl

/-- Witness 7 (ι on indexed `Eq`): `Eq.rec A a m refl a (Eq.refl A a) ⟶ refl` at depth `2`. -/
theorem nbeIotaEqWitness :
    let pA : NVal := nFresh 0
    let pa : NVal := nFresh 1
    let refl : NVal := .neu (.ctor tagEq 0 [.zero]) [pA, pa]
    let mVal : NVal := .lam pA ⟨[pa, pA], .lam (appList (.ind tagEq [.zero]) [.var 2, .var 1, .var 0])
      (appList (.ind tagEq [.zero]) [.var 3, .var 1, .var 2])⟩
    let recApp : NVal := .neu (.recTm tagEq [.zero, .zero]) [pA, pa, mVal, refl, pa, refl]
    nbeWhnfFuel wenCoreDescEnv emptyDSig 24 2 recApp = some refl := rfl

/-- Witness 8 (`Hidden` opacity): `nbeCheckFuel` accepts a `Hidden` pure-`理` constant under
    `WallMask.li`, and `nbeConvFuel` refuses to unfold it to its body. -/
theorem nbeHiddenCheckWitness :
    nbeCheckFuel wenCoreDescEnv hiddenLiSig WallMask.li 12 NCtx.empty
      (.const 0 []) (.pi (.sort .zero) ⟨[], .sort .zero⟩) = true := rfl

theorem nbeHiddenOpaqueWitness :
    nbeConvFuel wenCoreDescEnv hiddenLiSig WallMask.li 12 0
      (.neu (.const 0 []) []) (.lam (.sort .zero) ⟨[], .var 0⟩) = false := rfl

/-- Witness 9 (`Fix` wall gating & opacity): rejected under `WallMask.li`, accepted under
    `yun` wall mask (`⟨false, false, false, true⟩`), and kept opaque by `nbeWhnfFuel`. -/
theorem nbeFixRejectedInLiWitness :
    nbeCheckFuel wenCoreDescEnv emptyDSig WallMask.li 12 NCtx.empty
      (.fix (.sort .zero) (.var 0)) (.sort .zero) = false := rfl

theorem nbeFixAcceptedInYunWitness :
    nbeCheckFuel wenCoreDescEnv emptyDSig ⟨false, false, false, true⟩ 12 NCtx.empty
      (.fix (.sort .zero) (.var 0)) (.sort .zero) = true := rfl

theorem nbeFixOpaqueWitness :
    let fv : NVal := .neu (.fix (.sort .zero) ⟨[], .var 0⟩) []
    nbeWhnfFuel wenCoreDescEnv emptyDSig 10 0 fv = some fv := rfl

/-- Witness 10 (ill-typed rejection): `nbeCheckFuel` rejects `Prop` applied to `Prop`. -/
theorem nbeCheckRejectsIllTypedWitness :
    nbeCheckFuel wenCoreDescEnv emptyDSig WallMask.li 12 NCtx.empty
      (.app (.sort .zero) (.sort .zero)) (.sort .zero) = false := rfl

/-- Witness 11 (semantic level equality): `nbeConvFuel` accepts `Sort (max u v) ≡ Sort (max v u)`. -/
theorem nbeConvMaxCommWitness :
    nbeConvFuel wenCoreDescEnv emptyDSig WallMask.li 8 0
      (.sort (.max (.param 0) (.param 1)))
      (.sort (.max (.param 1) (.param 0))) = true := rfl

/-- Witness 12 (`etaWitnessTm` accepted by `nbeCheckFuel`, matching `etaWitnessTyped`). -/
theorem nbeCheckAcceptsEtaWitness :
    nbeCheckFuel wenCoreDescEnv emptyDSig WallMask.li 24 NCtx.empty
      etaWitnessTm (.pi (.pi (.sort .zero) ⟨[], .sort .zero⟩)
        ⟨[], appList (.ind tagEq [.succ .zero])
          [.pi (.sort .zero) (.sort .zero), .var 0,
            .lam (.sort .zero) (.app (.var 1) (.var 0))]⟩) = true := rfl

end Dao.Core.WenSemantics.XingNbeCheck
