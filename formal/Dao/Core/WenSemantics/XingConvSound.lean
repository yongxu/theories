import Dao.Core.WenSemantics.XingUnifiedMeta

/-!
# When the conversion checker says yes, are the two terms really equal?

`uConvFuel` decides whether two terms count as the same. It evaluates both towards a head form, as
far as its fuel allows, compares the heads, and goes on into the parts.

**Main theorem.** `uConvFuelSound`: if `uConvFuel` answers `true` in a context, with any amount of
fuel, then the two terms are convertible (`UConv`) in that context.

This needs no premise. What it is worth depends on whether convertible says anything:

- `uConvFuelMeets`: when defined constants have closed bodies (`SigClosed`) and the inductive types
  are well formed (`EnvWf`), a yes means that the two terms reduce to terms that agree up to the
  value of their universe levels.
- `openDefinitionRelatesAll`: with one constant whose body has a free variable, all terms are
  convertible with each other. A yes is still correct there, and says nothing.

`uConvFuelSaysYes` shows that the checker does say yes to two terms that differ until one of them is
evaluated.

**The other direction fails.** A `false` does not mean that the terms differ. `uConvFuelMissesEqual`
gives two universes, `max u v` and `max v u`, that are convertible and get `false` at every fuel.
This is a gap in the function here: the Rust checker compares levels case by case and accepts them.

**Not shown:**
- that the type checker `uInferFuel`, which calls this function, is sound;
- that the Rust checker agrees with this function. It compares levels differently, as just said, and
  it accepts function η, which `UConv` lacks;
- that convertible terms are equal in any model, or that the calculus is consistent.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingConvSound

open Dao.Core.WenSemantics.XingUnifiedMeta

/-! ## 1. Reading the answers of the Boolean tests -/

private theorem andTrue : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

private theorem natEqSound : ∀ {m n : Nat}, natEqBool m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqSound h)

private theorem maxComm : ∀ a b : Nat, natMax a b = natMax b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg Nat.succ (maxComm a b)

/-! ## 2. Conversion passes through every term former -/

section Congruence

variable {env : IndEnv} {sig : Sig}

/-- A term with a hole carries conversion of the filling to conversion of the whole, once it does so
for one step and for equality of levels. The filling may live in a longer context. -/
private theorem through {Γ Δ : List CtxEntry} (C : UTm → UTm)
    (hs : ∀ {x y : UTm}, UStep env sig Δ x y → UStep env sig Γ (C x) (C y))
    (hl : ∀ {x y : UTm}, TermLevelEq x y → TermLevelEq (C x) (C y))
    {x y : UTm} (h : UConv env sig Δ x y) : UConv env sig Γ (C x) (C y) := by
  induction h with
  | refl _ => exact .refl _
  | step h => exact .step (hs h)
  | level h => exact .level (hl h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Two lists of the same length whose entries are convertible one by one. -/
inductive UConvList (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
    List UTm → List UTm → Prop where
  | nil : UConvList env sig Γ [] []
  | cons {x y : UTm} {xs ys : List UTm} :
      UConv env sig Γ x y → UConvList env sig Γ xs ys → UConvList env sig Γ (x :: xs) (y :: ys)

private theorem throughList {Γ : List CtxEntry} :
    ∀ {xs ys : List UTm}, UConvList env sig Γ xs ys → ∀ (C : List UTm → UTm),
      (∀ {us vs : List UTm}, UStepList env sig Γ us vs → UStep env sig Γ (C us) (C vs)) →
      (∀ {us vs : List UTm}, TermListLevelEq us vs → TermLevelEq (C us) (C vs)) →
      UConv env sig Γ (C xs) (C ys)
  | _, _, .nil, _, _, _ => .refl _
  | _ :: xs, y :: _, .cons h hs, C, hstep, hlvl =>
    .trans
      (through (fun z => C (z :: xs)) (fun s => hstep (.head s))
        (fun l => hlvl (.cons l (termListLevelEqRefl xs))) h)
      (throughList hs (fun zs => C (y :: zs)) (fun s => hstep (.tail s))
        (fun l => hlvl (.cons (termLevelEqRefl y) l)))

private theorem lam {Γ : List CtxEntry} {a₁ a₂ b₁ b₂ : UTm}
    (ha : UConv env sig Γ a₁ a₂) (hb : UConv env sig (.bind a₁ :: Γ) b₁ b₂) :
    UConv env sig Γ (.lam a₁ b₁) (.lam a₂ b₂) :=
  .trans
    (through (fun z => .lam a₁ z) .lamBody (fun l => .lam (termLevelEqRefl _) l) hb)
    (through (fun z => .lam z b₂) .lamDom (fun l => .lam l (termLevelEqRefl _)) ha)

private theorem fix {Γ : List CtxEntry} {t₁ t₂ b₁ b₂ : UTm}
    (ht : UConv env sig Γ t₁ t₂) (hb : UConv env sig (.bind t₁ :: Γ) b₁ b₂) :
    UConv env sig Γ (.fix t₁ b₁) (.fix t₂ b₂) :=
  .trans
    (through (fun z => .fix t₁ z) .fixBody (fun l => .fix (termLevelEqRefl _) l) hb)
    (through (fun z => .fix z b₂) .fixTy (fun l => .fix l (termLevelEqRefl _)) ht)

private theorem letBind {Γ : List CtxEntry} {t₁ t₂ v₁ v₂ b₁ b₂ : UTm}
    (ht : UConv env sig Γ t₁ t₂) (hv : UConv env sig Γ v₁ v₂)
    (hb : UConv env sig (.defn t₁ v₁ :: Γ) b₁ b₂) :
    UConv env sig Γ (.letBind t₁ v₁ b₁) (.letBind t₂ v₂ b₂) :=
  .trans
    (through (fun z => .letBind t₁ v₁ z) .letBody
      (fun l => .letBind (termLevelEqRefl _) (termLevelEqRefl _) l) hb)
    (.trans
      (through (fun z => .letBind t₁ z b₂) .letVal
        (fun l => .letBind (termLevelEqRefl _) l (termLevelEqRefl _)) hv)
      (through (fun z => .letBind z v₂ b₂) .letTy
        (fun l => .letBind l (termLevelEqRefl _) (termLevelEqRefl _)) ht))

private theorem ctor {Γ : List CtxEntry} (tag ci : Nat) {l₁ l₂ : List XingLevel}
    {as₁ as₂ : List UTm} (hl : LevelListEq l₁ l₂) (has : UConvList env sig Γ as₁ as₂) :
    UConv env sig Γ (.ctor tag ci l₁ as₁) (.ctor tag ci l₂ as₂) :=
  .trans
    (throughList has (fun zs => .ctor tag ci l₁ zs) .ctorArgs
      (fun l => .ctor tag ci (levelListEqRefl _) l))
    (.level (.ctor tag ci hl (termListLevelEqRefl _)))

private theorem recTm {Γ : List CtxEntry} (tag : Nat) {ml₁ ml₂ : XingLevel}
    {l₁ l₂ : List XingLevel} {m₁ m₂ mj₁ mj₂ : UTm} {ms₁ ms₂ : List UTm}
    (hml : LevelEq ml₁ ml₂) (hl : LevelListEq l₁ l₂) (hm : UConv env sig Γ m₁ m₂)
    (hms : UConvList env sig Γ ms₁ ms₂) (hmj : UConv env sig Γ mj₁ mj₂) :
    UConv env sig Γ (.recTm tag ml₁ l₁ m₁ ms₁ mj₁) (.recTm tag ml₂ l₂ m₂ ms₂ mj₂) :=
  .trans
    (through (fun z => .recTm tag ml₁ l₁ z ms₁ mj₁) .recMotive
      (fun l => .recTm tag (levelEqRefl _) (levelListEqRefl _) l (termListLevelEqRefl _)
        (termLevelEqRefl _)) hm)
    (.trans
      (throughList hms (fun zs => .recTm tag ml₁ l₁ m₂ zs mj₁) .recMinors
        (fun l => .recTm tag (levelEqRefl _) (levelListEqRefl _) (termLevelEqRefl _) l
          (termLevelEqRefl _)))
      (.trans
        (through (fun z => .recTm tag ml₁ l₁ m₂ ms₂ z) .recMajor
          (fun l => .recTm tag (levelEqRefl _) (levelListEqRefl _) (termLevelEqRefl _)
            (termListLevelEqRefl _) l) hmj)
        (.level (.recTm tag hml hl (termLevelEqRefl _) (termListLevelEqRefl _)
          (termLevelEqRefl _)))))

end Congruence

/-! ## 3. The checker's yes can be trusted -/

/-- What one amount of fuel gives: a yes on two terms, or on two lists, is a conversion. -/
private def SoundAt (env : IndEnv) (sig : Sig) (fuel : Nat) : Prop :=
  (∀ (Γ : List CtxEntry) (a b : UTm),
    uConvFuel env sig Γ fuel a b = true → UConv env sig Γ a b) ∧
  (∀ (Γ : List CtxEntry) (xs ys : List UTm),
    uConvListFuel env sig Γ fuel xs ys = true → UConvList env sig Γ xs ys)

/-- What `uConvFuel` does once both terms are evaluated: compare the heads, then the parts with one
less fuel. `uConvFuel` at `fuel + 1` is this by definition. It is written out so that the proof can
split on the two heads without `unfold`, which would leave generated declarations that use
`propext`. -/
private def compareHeads (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (fuel : Nat) :
    UTm → UTm → Bool
  | .var i, .var j => natEqBool i j
  | .sort l₁, .sort l₂ => levelEqNormBool l₁ l₂
  | .const i₁ l₁, .const i₂ l₂ => natEqBool i₁ i₂ && levelListEqNormBool l₁ l₂
  | .ind t₁ l₁, .ind t₂ l₂ => natEqBool t₁ t₂ && levelListEqNormBool l₁ l₂
  | .pi a₁ b₁, .pi a₂ b₂ =>
    uConvFuel env sig Γ fuel a₁ a₂ && uConvFuel env sig (.bind a₁ :: Γ) fuel b₁ b₂
  | .lam a₁ b₁, .lam a₂ b₂ =>
    uConvFuel env sig Γ fuel a₁ a₂ && uConvFuel env sig (.bind a₁ :: Γ) fuel b₁ b₂
  | .app f₁ a₁, .app f₂ a₂ =>
    uConvFuel env sig Γ fuel f₁ f₂ && uConvFuel env sig Γ fuel a₁ a₂
  | .letBind t₁ v₁ b₁, .letBind t₂ v₂ b₂ =>
    uConvFuel env sig Γ fuel t₁ t₂ && uConvFuel env sig Γ fuel v₁ v₂ &&
    uConvFuel env sig (.defn t₁ v₁ :: Γ) fuel b₁ b₂
  | .fix t₁ b₁, .fix t₂ b₂ =>
    uConvFuel env sig Γ fuel t₁ t₂ && uConvFuel env sig (.bind t₁ :: Γ) fuel b₁ b₂
  | .ctor t₁ c₁ l₁ as₁, .ctor t₂ c₂ l₂ as₂ =>
    natEqBool t₁ t₂ && natEqBool c₁ c₂ && levelListEqNormBool l₁ l₂ &&
    uConvListFuel env sig Γ fuel as₁ as₂
  | .recTm t₁ ml₁ l₁ m₁ ms₁ mj₁, .recTm t₂ ml₂ l₂ m₂ ms₂ mj₂ =>
    natEqBool t₁ t₂ && levelEqNormBool ml₁ ml₂ && levelListEqNormBool l₁ l₂ &&
    uConvFuel env sig Γ fuel m₁ m₂ && uConvListFuel env sig Γ fuel ms₁ ms₂ &&
    uConvFuel env sig Γ fuel mj₁ mj₂
  | _, _ => false

private theorem soundStep (env : IndEnv) (sig : Sig) (fuel : Nat)
    (ih : SoundAt env sig fuel) : SoundAt env sig (fuel + 1) := by
  refine ⟨fun Γ a b h => ?_, fun Γ xs ys h => ?_⟩
  · have ha := uWhnfFuelSound env sig Γ (fuel + 1) a
    have hb := uWhnfFuelSound env sig Γ (fuel + 1) b
    replace h : compareHeads env sig Γ fuel (uWhnfFuel env sig Γ (fuel + 1) a)
        (uWhnfFuel env sig Γ (fuel + 1) b) = true := h
    generalize uWhnfFuel env sig Γ (fuel + 1) a = wa at h ha
    generalize uWhnfFuel env sig Γ (fuel + 1) b = wb at h hb
    refine .trans ha (.trans ?_ (.symm hb))
    clear ha hb
    cases wa <;> cases wb <;> first | exact Bool.noConfusion h | skip
    case var.var i j =>
      cases natEqSound h; exact .refl _
    case sort.sort => exact .level (.sort (levelEqNormBoolSound h))
    case const.const =>
      have ⟨h₁, h₂⟩ := andTrue h
      cases natEqSound h₁; exact .level (.const _ (levelListEqNormBoolSound h₂))
    case ind.ind =>
      have ⟨h₁, h₂⟩ := andTrue h
      cases natEqSound h₁; exact .level (.ind _ (levelListEqNormBoolSound h₂))
    case pi.pi =>
      have ⟨h₁, h₂⟩ := andTrue h
      exact uConvPi (ih.1 _ _ _ h₁) (ih.1 _ _ _ h₂)
    case lam.lam =>
      have ⟨h₁, h₂⟩ := andTrue h
      exact lam (ih.1 _ _ _ h₁) (ih.1 _ _ _ h₂)
    case app.app =>
      have ⟨h₁, h₂⟩ := andTrue h
      exact uConvApp (ih.1 _ _ _ h₁) (ih.1 _ _ _ h₂)
    case letBind.letBind =>
      have ⟨h₁₂, h₃⟩ := andTrue h
      have ⟨h₁, h₂⟩ := andTrue h₁₂
      exact letBind (ih.1 _ _ _ h₁) (ih.1 _ _ _ h₂) (ih.1 _ _ _ h₃)
    case fix.fix =>
      have ⟨h₁, h₂⟩ := andTrue h
      exact fix (ih.1 _ _ _ h₁) (ih.1 _ _ _ h₂)
    case ctor.ctor =>
      have ⟨h₁₂₃, h₄⟩ := andTrue h
      have ⟨h₁₂, h₃⟩ := andTrue h₁₂₃
      have ⟨h₁, h₂⟩ := andTrue h₁₂
      cases natEqSound h₁; cases natEqSound h₂
      exact ctor _ _ (levelListEqNormBoolSound h₃) (ih.2 _ _ _ h₄)
    case recTm.recTm =>
      have ⟨h₁₅, h₆⟩ := andTrue h
      have ⟨h₁₄, h₅⟩ := andTrue h₁₅
      have ⟨h₁₃, h₄⟩ := andTrue h₁₄
      have ⟨h₁₂, h₃⟩ := andTrue h₁₃
      have ⟨h₁, h₂⟩ := andTrue h₁₂
      cases natEqSound h₁
      exact recTm _ (levelEqNormBoolSound h₂) (levelListEqNormBoolSound h₃)
        (ih.1 _ _ _ h₄) (ih.2 _ _ _ h₅) (ih.1 _ _ _ h₆)
  · cases xs <;> cases ys
    · exact .nil
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · have ⟨h₁, h₂⟩ := andTrue h
      exact .cons (ih.1 _ _ _ h₁) (ih.2 _ _ _ h₂)

private theorem soundAt (env : IndEnv) (sig : Sig) : ∀ fuel : Nat, SoundAt env sig fuel
  | 0 => ⟨fun _ _ _ h => Bool.noConfusion h, fun _ _ _ h => Bool.noConfusion h⟩
  | fuel + 1 => soundStep env sig fuel (soundAt env sig fuel)

/-- **A yes from the conversion checker is a conversion**, at every fuel, for all terms and in every
context, environment and signature. -/
theorem uConvFuelSound (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (fuel : Nat) {a b : UTm}
    (h : uConvFuel env sig Γ fuel a b = true) : UConv env sig Γ a b :=
  (soundAt env sig fuel).1 Γ a b h

/-- The same for lists: a yes means the same length and convertible entries, one by one. -/
theorem uConvListFuelSound (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) (fuel : Nat)
    {xs ys : List UTm} (h : uConvListFuel env sig Γ fuel xs ys = true) :
    UConvList env sig Γ xs ys :=
  (soundAt env sig fuel).2 Γ xs ys h

/-! ## 4. What a yes is worth -/

/-- **With closed definitions and well-formed inductive types, a yes means that the two terms
meet**: each reduces to a term, and the two results differ at most in how equal levels are written. -/
theorem uConvFuelMeets {env : IndEnv} {sig : Sig} (hc : SigClosed sig) (he : EnvWf env)
    (Γ : List CtxEntry) (fuel : Nat) {a b : UTm} (h : uConvFuel env sig Γ fuel a b = true) :
    ∃ u v, USteps env sig Γ a u ∧ USteps env sig Γ b v ∧ TermLevelEq u v :=
  uConvChurchRosser hc he (uConvFuelSound env sig Γ fuel h)

/-- Every constant is defined as a bare variable, which no binder of its own holds. -/
def openSig : Sig where
  arity := fun _ => 0
  tyOf := fun _ => none
  defOf := fun _ => some (.var 0)
  wallOf := fun _ => WallMask.li

/-- **`SigClosed` is needed for a yes to say anything.** When a definition has a free variable, all
terms are convertible. Unfolding it before or after a substitution gives different results, so any
term `a` is convertible with the variable `0`. -/
theorem openDefinitionRelatesAll (env : IndEnv) (Γ : List CtxEntry) (a b : UTm) :
    UConv env openSig Γ a b := by
  have toVar : ∀ t : UTm, UConv env openSig Γ t (.var 0) := by
    intro t
    have unfoldFirst : UConv env openSig Γ (.app (.lam t (.const 0 [])) t) t :=
      .trans (.step (.appFun (.lamBody (.deltaConst _ 0 [] (.var 0) rfl rfl))))
        (.step (.beta Γ t (.var 0) t))
    have applyFirst : UConv env openSig Γ (.app (.lam t (.const 0 [])) t) (.var 0) :=
      .trans (.step (.beta Γ t (.const 0 []) t)) (.step (.deltaConst Γ 0 [] (.var 0) rfl rfl))
    exact .trans (.symm unfoldFirst) applyFirst
  exact .trans (toVar a) (.symm (toVar b))

/-! ## 5. It does say yes, and it can miss -/

/-- With fuel 2 the checker accepts `(fun x : Prop => x) A` and `A`, for a free variable `A`. -/
theorem uConvFuelSaysYes (env : IndEnv) (sig : Sig) :
    uConvFuel env sig [.bind (.sort .zero)] 2
      (.app (.lam (.sort .zero) (.var 0)) (.var 0)) (.var 0) = true := rfl

/-- `Sort (max u v)` and `Sort (max v u)` are convertible, and no fuel makes the checker say so. So a
`false` from it is not a proof that two terms differ. -/
theorem uConvFuelMissesEqual (env : IndEnv) (sig : Sig) (Γ : List CtxEntry) :
    UConv env sig Γ (.sort (.max (.param 0) (.param 1))) (.sort (.max (.param 1) (.param 0))) ∧
    ∀ fuel : Nat, uConvFuel env sig Γ fuel
      (.sort (.max (.param 0) (.param 1))) (.sort (.max (.param 1) (.param 0))) = false := by
  refine ⟨.level (.sort fun val => ?_), fun fuel => ?_⟩
  · exact maxComm (val 0) (val 1)
  · cases fuel <;> rfl

end Dao.Core.WenSemantics.XingConvSound
