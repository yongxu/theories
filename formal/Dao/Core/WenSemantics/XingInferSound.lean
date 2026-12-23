import Dao.Core.WenSemantics.XingConvSound

/-!
# When the type checker gives a term a type, does the term have it?

`uInferFuel` computes a type for a term, or gives up. This file proves that a type it returns is one
the typing rules (`UHasType`) allow.

**Main theorem.** `uInferFuelSound`: if `uInferFuel` returns `T` for `t`, with any amount of fuel,
then `t` has type `T` in that context and under that mask.

It needs premises, and `uInferFuel` tests none of them. They say that what is given before the term is
in order:

- `SigWf` and `SigDefsWf`: constants are declared in order, their types are pure, each body has its
  declared type, and no constant under the pure wall lacks a body. Rust accepts such a constant when
  it is hidden, so signatures with hidden constants there are outside this theorem;
- `EnvWf` and `EnvTypesWf`: the inductive types are in order, and their fields are pure types at the
  levels declared for them;
- `CtxWf`: every entry of the context is a type, or a value of its stated type.

In the empty context the last one is free (`uInferFuelSoundClosed`). `uCheckSound` covers the way the
checker is used against a stated type: infer, then compare.

`letWitnessByChecker` runs the checker on a term whose typing here unfolds a local definition.
`copyOneByChecker` runs it where all the premises hold with the natural numbers and a constant.

**Not shown:**
- that a term the checker gives up on has no type. It gives up when fuel runs out, and it also
  inherits every wrong no of the conversion checker (`uConvFuelMissesEqual`);
- that each premise is needed. The proof uses only parts of them;
- that the Rust checker does what this function does;
- that the typing rules are consistent. A term typed here may still inhabit an empty type if the
  rules allow that.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.WenSemantics.XingInferSound

open Dao.Core.WenSemantics.XingUnifiedMeta
open Dao.Core.WenSemantics.XingConvSound

/-! ## 1. Reading a successful run backwards

The checker is a chain of steps that each may fail. Each combinator below is, by definition, one such
step, so a run can be restated with them and taken apart without `unfold`, which would leave extra
generated declarations behind. Lean sees that the two forms are equal only with `smartUnfolding`
off, since otherwise it stops at a branch that is not decided yet. -/

private def next {α β : Type} (o : Option α) (k : α → Option β) : Option β :=
  match o with
  | some x => k x
  | none => none

private def need {β : Type} (b : Bool) (o : Option β) : Option β :=
  match b with
  | true => o
  | false => none

private def onPi {β : Type} (t : UTm) (k : UTm → UTm → Option β) : Option β :=
  match t with
  | .pi A B => k A B
  | _ => none

private def onSort {β : Type} (t : UTm) (k : XingLevel → Option β) : Option β :=
  match t with
  | .sort l => k l
  | _ => none

private theorem nextSome {α β : Type} {o : Option α} {k : α → Option β} {r : β}
    (h : next o k = some r) : ∃ x, o = some x ∧ k x = some r := by
  cases o with
  | none => exact nomatch h
  | some x => exact ⟨x, rfl, h⟩

private theorem needSome {β : Type} {b : Bool} {o : Option β} {r : β}
    (h : need b o = some r) : b = true ∧ o = some r := by
  cases b with
  | false => exact nomatch h
  | true => exact ⟨rfl, h⟩

private theorem onPiSome {β : Type} {t : UTm} {k : UTm → UTm → Option β} {r : β}
    (h : onPi t k = some r) : ∃ A B, t = .pi A B ∧ k A B = some r := by
  cases t <;> first | exact ⟨_, _, rfl, h⟩ | exact nomatch h

private theorem onSortSome {β : Type} {t : UTm} {k : XingLevel → Option β} {r : β}
    (h : onSort t k = some r) : ∃ l, t = .sort l ∧ k l = some r := by
  cases t <;> first | exact ⟨_, rfl, h⟩ | exact nomatch h

private theorem orTrue : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => .inl rfl
  | false, _, h => .inr h

/-! ## 2. One amount of fuel to the next -/

section Step

variable {env : IndEnv} {sig : Sig} {w : WallMask}

private theorem keepsType (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {Γ : List CtxEntry} (hwf : CtxWf env sig w Γ) {t t' T : UTm}
    (hs : USteps env sig Γ t t') : UHasType env sig w Γ t T → UHasType env sig w Γ t' T := by
  induction hs with
  | refl _ => exact id
  | step h _ ih => exact fun ht => ih (uXingSubjectReduction hsig hdefs henv htwf hwf ht h)

/-- What one amount of fuel gives, for the four functions that call each other. The two list checks
are told beforehand that the types they compare with are types. -/
private structure SoundAt (env : IndEnv) (sig : Sig) (w : WallMask) (fuel : Nat) : Prop where
  infer : ∀ {Γ : List CtxEntry} {t T : UTm}, CtxWf env sig w Γ →
    uInferFuel env sig w Γ fuel t = some T → UHasType env sig w Γ t T
  sortOf : ∀ {Γ : List CtxEntry} {t : UTm} {l : XingLevel}, CtxWf env sig w Γ →
    uSortOfFuel env sig w Γ fuel t = some l → UHasType env sig w Γ t (.sort l)
  args : ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} (fs : List FieldSpec)
    (as : List UTm), CtxWf env sig w Γ →
    (∀ f, f ∈ fs → ∃ l, UHasType env sig w Γ (fieldTm tag lvls f) (.sort l)) →
    uCheckArgsFuel env sig w Γ fuel tag lvls fs as = true →
    UArgsHaveType env sig w Γ tag lvls fs as
  minors : ∀ {Γ : List CtxEntry} {tag : Nat} {lvls : List XingLevel} {motive : UTm} (ci : Nat)
    (cs : List CtorSpec) (ms : List UTm), CtxWf env sig w Γ →
    (∀ j sp, getCtorSpec cs j = some sp →
      ∃ l, UHasType env sig w Γ (minorType tag (ci + j) lvls motive sp.fields) (.sort l)) →
    uCheckMinorsFuel env sig w Γ fuel tag lvls motive ci cs ms = true →
    UMinorsHaveType env sig w Γ tag lvls motive ci cs ms

private theorem inferStep (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {fuel : Nat} (ih : SoundAt env sig w fuel)
    {Γ : List CtxEntry} (hwf : CtxWf env sig w Γ) :
    ∀ {t T : UTm}, uInferFuel env sig w Γ (fuel + 1) t = some T → UHasType env sig w Γ t T
  | .var k, T, h => .var (show lookupTy Γ k = some T from h)
  | .sort l, T, h => by
    cases Option.some.inj (show some (UTm.sort (.succ l)) = some T from h)
    exact .sort l
  | .const id ls, T, h => by
    replace h : next (sig.tyOf id) (fun ty =>
        need (natEqBool ls.length (sig.arity id) && wallLeBool (sig.wallOf id) w)
          (some (instUnivTm (levelAt ls) ty))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨ty, hty, h⟩ := nextSome h
    have ⟨hb, h⟩ := needSome h
    have ⟨hlen, hwall⟩ := andTrue hb
    cases Option.some.inj h
    exact .const id ls ty hty (natEqSound hlen) (wallLeBoolSound hwall)
  | .ind tag lvls, T, h => by
    replace h : next (env tag) (fun entry =>
        some (.sort (instLevel (levelAt lvls) entry.arityLvl))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨entry, hen, h⟩ := nextSome h
    cases Option.some.inj h
    exact .ind tag lvls entry hen
  | .pi A B, T, h => by
    replace h : next (uSortOfFuel env sig w Γ fuel A) (fun l₁ =>
        next (uSortOfFuel env sig w (.bind A :: Γ) fuel B) (fun l₂ =>
          some (.sort (.imax l₁ l₂)))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨l₁, hA, h⟩ := nextSome h
    have ⟨l₂, hB, h⟩ := nextSome h
    cases Option.some.inj h
    have hA := ih.sortOf hwf hA
    exact .pi hA (ih.sortOf (.bind hwf hA) hB)
  | .lam A body, T, h => by
    replace h : next (uSortOfFuel env sig w Γ fuel A) (fun _ =>
        next (uInferFuel env sig w (.bind A :: Γ) fuel body) (fun B =>
          some (.pi A B))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨l, hA, h⟩ := nextSome h
    have ⟨B, hb, h⟩ := nextSome h
    cases Option.some.inj h
    have hA := ih.sortOf hwf hA
    exact .lam hA (ih.infer (.bind hwf hA) hb)
  | .app fn arg, T, h => by
    replace h : next (uInferFuel env sig w Γ fuel fn) (fun fty =>
        onPi (uWhnfFuel env sig Γ (fuel + 1) fty) (fun A B =>
          next (uInferFuel env sig w Γ fuel arg) (fun aty =>
            need (uConvFuel env sig Γ fuel aty A) (some (substAt 0 arg B))))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨fty, hf, h⟩ := nextSome h
    have ⟨A, B, hpi, h⟩ := onPiSome h
    have ⟨aty, ha, h⟩ := nextSome h
    have ⟨hc, h⟩ := needSome h
    cases Option.some.inj h
    have hf := ih.infer hwf hf
    have hs := uWhnfFuelStepsSound env sig Γ (fuel + 1) fty
    rw [hpi] at hs
    have ⟨_, hfty⟩ := uHasTypeValidType hsig henv hwf hf
    have hPi := keepsType hsig hdefs henv htwf hwf hs hfty
    have ⟨_, _, hA, _, _⟩ := uPiInv hPi
    exact .app (.conv hf hPi (uConvOfSteps hs))
      (.conv (ih.infer hwf ha) hA (uConvFuelSound env sig Γ fuel hc))
  | .letBind ty val body, T, h => by
    replace h : next (uSortOfFuel env sig w Γ fuel ty) (fun _ =>
        next (uInferFuel env sig w Γ fuel val) (fun vty =>
          need (uConvFuel env sig Γ fuel vty ty)
            (next (uInferFuel env sig w (.defn ty val :: Γ) fuel body) (fun B =>
              some (substAt 0 val B))))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨l, hT, h⟩ := nextSome h
    have ⟨vty, hv, h⟩ := nextSome h
    have ⟨hc, h⟩ := needSome h
    have ⟨B, hb, h⟩ := nextSome h
    cases Option.some.inj h
    have hT := ih.sortOf hwf hT
    have hv := UHasType.conv (ih.infer hwf hv) hT (uConvFuelSound env sig Γ fuel hc)
    exact .letBind hT hv (ih.infer (.defn hwf hT hv (uHasTypeWallBound hv)) hb)
  | .fix ty body, T, h => by
    replace h : need w.yun (next (uSortOfFuel env sig w Γ fuel ty) (fun _ =>
        next (uInferFuel env sig w (.bind ty :: Γ) fuel body) (fun bty =>
          need (uConvFuel env sig (.bind ty :: Γ) fuel bty (shift 1 0 ty)) (some ty)))) =
        some T := by
      set_option smartUnfolding false in exact h
    have ⟨hyun, h⟩ := needSome h
    have ⟨l, hT, h⟩ := nextSome h
    have ⟨bty, hb, h⟩ := nextSome h
    have ⟨hc, h⟩ := needSome h
    cases Option.some.inj h
    have hT := ih.sortOf hwf hT
    have hT' : UHasType env sig w (.bind ty :: Γ) (shift 1 0 ty) (.sort l) :=
      uWeakening hsig henv Γ (.bind ty) hT
    exact .fix hyun hT
      (.conv (ih.infer (.bind hwf hT) hb) hT' (uConvFuelSound env sig _ fuel hc))
  | .ctor tag ci lvls args, T, h => by
    replace h : next (env tag) (fun entry =>
        next (getCtorSpec entry.ctors ci) (fun spec =>
          need (uCheckArgsFuel env sig w Γ fuel tag lvls spec.fields args)
            (some (.ind tag lvls)))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨entry, hen, h⟩ := nextSome h
    have ⟨spec, hsp, h⟩ := nextSome h
    have ⟨hargs, h⟩ := needSome h
    cases Option.some.inj h
    exact .ctor tag ci lvls args entry spec hen hsp
      (ih.args _ _ hwf (fun _ hf => fieldTmSortOfEnv hsig henv htwf hen hsp Γ lvls hf) hargs)
  | .recTm tag ml lvls motive minors major, T, h => by
    replace h : next (env tag) (fun entry =>
        need (entry.largeElim || isZeroSyn ml)
          (next (uInferFuel env sig w Γ fuel motive) (fun mty =>
            need (uConvFuel env sig Γ fuel mty (.pi (.ind tag lvls) (.sort ml)))
              (need (uCheckMinorsFuel env sig w Γ fuel tag lvls motive 0 entry.ctors minors)
                (next (uInferFuel env sig w Γ fuel major) (fun mjty =>
                  need (uConvFuel env sig Γ fuel mjty (.ind tag lvls))
                    (some (.app motive major)))))))) = some T := by
      set_option smartUnfolding false in exact h
    have ⟨entry, hen, h⟩ := nextSome h
    have ⟨hgate, h⟩ := needSome h
    have ⟨mty, hm, h⟩ := nextSome h
    have ⟨hmc, h⟩ := needSome h
    have ⟨hmins, h⟩ := needSome h
    have ⟨mjty, hj, h⟩ := nextSome h
    have ⟨hjc, h⟩ := needSome h
    cases Option.some.inj h
    have hInd : ∀ Δ, UHasType env sig w Δ (.ind tag lvls)
        (.sort (instLevel (levelAt lvls) entry.arityLvl)) := fun _ => .ind tag lvls entry hen
    have hm := UHasType.conv (ih.infer hwf hm) (.pi (hInd Γ) (.sort ml))
      (uConvFuelSound env sig Γ fuel hmc)
    have hallow : allowsMotive entry ml :=
      match orTrue hgate with
      | .inl hl => .inl hl
      | .inr hz => .inr (isZeroSynSound hz)
    refine .recTm tag ml lvls motive minors major entry hen hallow hm
      (ih.minors 0 _ _ hwf (fun j sp hsp => ?_) hmins)
      (.conv (ih.infer hwf hj) (hInd Γ) (uConvFuelSound env sig Γ fuel hjc))
    rw [Nat.zero_add]
    exact minorTypeSort hsig henv htwf hen hsp hm

private theorem soundZero : SoundAt env sig w 0 where
  infer := fun _ h => nomatch h
  sortOf := fun _ h => nomatch h
  args := fun fs as _ _ h => by
    cases fs <;> cases as
    · exact .nil
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
  minors := fun ci cs ms _ _ h => by
    cases cs <;> cases ms
    · exact .nil ci
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h

/-- One step of a list check: infer a type for the entry, compare it, go on. -/
private def nextAnd {α : Type} (o : Option α) (k : α → Bool) : Bool :=
  match o with
  | some x => k x
  | none => false

private theorem nextAndTrue {α : Type} {o : Option α} {k : α → Bool} (h : nextAnd o k = true) :
    ∃ x, o = some x ∧ k x = true := by
  cases o with
  | none => exact nomatch h
  | some x => exact ⟨x, rfl, h⟩

private theorem soundSucc (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {fuel : Nat} (ih : SoundAt env sig w fuel) :
    SoundAt env sig w (fuel + 1) where
  infer := fun hwf h => inferStep hsig hdefs henv htwf ih hwf h
  sortOf := fun {Γ t l} hwf h => by
    replace h : next (uInferFuel env sig w Γ fuel t) (fun ty =>
        onSort (uWhnfFuel env sig Γ (fuel + 1) ty) some) = some l := by
      set_option smartUnfolding false in exact h
    have ⟨ty, ht, h⟩ := nextSome h
    have ⟨l', hs, h⟩ := onSortSome h
    cases Option.some.inj h
    have hc := uWhnfFuelSound env sig Γ (fuel + 1) ty
    rw [hs] at hc
    exact .conv (ih.infer hwf ht) (.sort _) hc
  args := fun {Γ tag lvls} fs as hwf hty h => by
    cases fs with
    | nil =>
      cases as with
      | nil => exact .nil
      | cons _ _ => exact nomatch h
    | cons f fs =>
      cases as with
      | nil => exact nomatch h
      | cons a as =>
        replace h : nextAnd (uInferFuel env sig w Γ fuel a) (fun aty =>
            uConvFuel env sig Γ fuel aty (fieldTm tag lvls f) &&
            uCheckArgsFuel env sig w Γ fuel tag lvls fs as) = true := by
          set_option smartUnfolding false in exact h
        have ⟨aty, ha, h⟩ := nextAndTrue h
        have ⟨hc, hrest⟩ := andTrue h
        have ⟨_, hf⟩ := hty f (.head _)
        exact .cons (.conv (ih.infer hwf ha) hf (uConvFuelSound env sig Γ fuel hc))
          (ih.args fs as hwf (fun g hg => hty g (.tail _ hg)) hrest)
  minors := fun {Γ tag lvls motive} ci cs ms hwf hty h => by
    cases cs with
    | nil =>
      cases ms with
      | nil => exact .nil ci
      | cons _ _ => exact nomatch h
    | cons c cs =>
      cases ms with
      | nil => exact nomatch h
      | cons m ms =>
        replace h : nextAnd (uInferFuel env sig w Γ fuel m) (fun mty =>
            uConvFuel env sig Γ fuel mty (minorType tag ci lvls motive c.fields) &&
            uCheckMinorsFuel env sig w Γ fuel tag lvls motive (ci + 1) cs ms) = true := by
          set_option smartUnfolding false in exact h
        have ⟨mty, hm, h⟩ := nextAndTrue h
        have ⟨hc, hrest⟩ := andTrue h
        have ⟨_, hc0⟩ := hty 0 c rfl
        refine .cons (.conv (ih.infer hwf hm) hc0 (uConvFuelSound env sig Γ fuel hc))
          (ih.minors (ci + 1) cs ms hwf (fun j sp hsp => ?_) hrest)
        have hj := hty (j + 1) sp hsp
        rw [show ci + (j + 1) = (ci + 1) + j from
          (Nat.add_succ ci j).trans (Nat.succ_add ci j).symm] at hj
        exact hj

private theorem soundAt (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) : ∀ fuel : Nat, SoundAt env sig w fuel
  | 0 => soundZero
  | fuel + 1 => soundSucc hsig hdefs henv htwf (soundAt hsig hdefs henv htwf fuel)

end Step

/-! ## 3. The type it returns is a type of the term -/

section Main

variable {env : IndEnv} {sig : Sig} {w : WallMask}

/-- **A type returned by the checker is a type of the term**, at every fuel, when the signature, the
inductive types and the context are in order. -/
theorem uInferFuelSound (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {Γ : List CtxEntry} (hwf : CtxWf env sig w Γ) (fuel : Nat)
    {t T : UTm} (h : uInferFuel env sig w Γ fuel t = some T) : UHasType env sig w Γ t T :=
  (soundAt hsig hdefs henv htwf fuel).infer hwf h

/-- For a term checked in the empty context nothing is asked of the context. -/
theorem uInferFuelSoundClosed (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) (fuel : Nat) {t T : UTm}
    (h : uInferFuel env sig w [] fuel t = some T) : UHasType env sig w [] t T :=
  uInferFuelSound hsig hdefs henv htwf .nil fuel h

/-- When the checker finds a sort for a term, the term is a type at that level. -/
theorem uSortOfFuelSound (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {Γ : List CtxEntry} (hwf : CtxWf env sig w Γ) (fuel : Nat)
    {t : UTm} {l : XingLevel} (h : uSortOfFuel env sig w Γ fuel t = some l) :
    UHasType env sig w Γ t (.sort l) :=
  (soundAt hsig hdefs henv htwf fuel).sortOf hwf h

/-- **Checking against a stated type.** If the checker finds that `B` is a type, infers some `T` for
`t`, and answers yes when it compares `T` with `B`, then `t` has type `B`. -/
theorem uCheckSound (hsig : SigWf env sig) (hdefs : SigDefsWf env sig) (henv : EnvWf env)
    (htwf : EnvTypesWf env sig) {Γ : List CtxEntry} (hwf : CtxWf env sig w Γ) (fuel : Nat)
    {t T B : UTm} {l : XingLevel} (hB : uSortOfFuel env sig w Γ fuel B = some l)
    (ht : uInferFuel env sig w Γ fuel t = some T) (hc : uConvFuel env sig Γ fuel T B = true) :
    UHasType env sig w Γ t B :=
  .conv (uInferFuelSound hsig hdefs henv htwf hwf fuel ht)
    (uSortOfFuelSound hsig hdefs henv htwf hwf fuel hB) (uConvFuelSound env sig Γ fuel hc)

end Main

/-! ## 4. It is not empty -/

/-- The checker types `let T : Sort 1 := Prop in (fun f : T → T => f) (fun x : Prop => x)`, unfolding
the local definition `T` to compare types, and the theorem turns that run into a typing. -/
theorem letWitnessByChecker :
    uInferFuel emptyIndEnv emptySig WallMask.li [] 8 localLetWitnessTm =
      some (.pi (.sort .zero) (.sort .zero)) ∧
    UHasType emptyIndEnv emptySig WallMask.li [] localLetWitnessTm
      (.pi (.sort .zero) (.sort .zero)) :=
  have hrun : uInferFuel emptyIndEnv emptySig WallMask.li [] 8 localLetWitnessTm =
      some (.pi (.sort .zero) (.sort .zero)) := rfl
  ⟨hrun, uInferFuelSoundClosed emptySigWf (fun _ _ _ h => nomatch h) emptyIndEnvWf
    emptyIndEnvTypesWf 8 hrun⟩

/-- The natural numbers: `zero` is constructor 0 and `succ` is constructor 1. -/
def natEnv : IndEnv
  | 0 => some ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩], true⟩
  | _ => none

/-- One constant, `one : Nat := succ zero`. -/
def oneSig : Sig where
  arity := fun _ => 0
  tyOf := fun
    | 0 => some (.ind 0 [])
    | _ => none
  defOf := fun
    | 0 => some (.ctor 0 1 [] [.ctor 0 0 [] []])
    | _ => none
  wallOf := fun _ => WallMask.li

private theorem natSpec {P : CtorSpec → Prop} (zero : P ⟨[]⟩) (succ : P ⟨[.directRec]⟩) :
    ∀ {tag : Nat} {entry : IndEntry}, natEnv tag = some entry →
      ∀ {spec : CtorSpec}, (∃ ci, getCtorSpec entry.ctors ci = some spec) → P spec := by
  intro tag entry he spec hsp
  match tag, he with
  | 0, he =>
    cases Option.some.inj he
    match hsp with
    | ⟨0, h⟩ => cases Option.some.inj h; exact zero
    | ⟨1, h⟩ => cases Option.some.inj h; exact succ

private theorem natEntry : ∀ {tag : Nat} {entry : IndEntry}, natEnv tag = some entry →
    tag = 0 ∧ entry = ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩], true⟩
  | 0, _, h => ⟨rfl, (Option.some.inj h).symm⟩

private theorem oneType : ∀ {id : Nat} {ty : UTm}, oneSig.tyOf id = some ty →
    id = 0 ∧ ty = .ind 0 []
  | 0, _, h => ⟨rfl, (Option.some.inj h).symm⟩

private theorem oneBody : ∀ {id : Nat} {d : UTm}, oneSig.defOf id = some d →
    id = 0 ∧ d = .ctor 0 1 [] [.ctor 0 0 [] []]
  | 0, _, h => ⟨rfl, (Option.some.inj h).symm⟩

private theorem onlyDirect {P : FieldSpec → Prop} (h : P .directRec) :
    ∀ f, f ∈ [FieldSpec.directRec] → P f
  | _, .head _ => h

private theorem natFields {tag : Nat} {entry : IndEntry} (he : natEnv tag = some entry)
    {spec : CtorSpec} (hsp : ∃ ci, getCtorSpec entry.ctors ci = some spec) :
    ∀ f, f ∈ spec.fields → f = .directRec :=
  natSpec (P := fun sp => ∀ f, f ∈ sp.fields → f = .directRec)
    (fun _ hf => nomatch hf) (onlyDirect rfl) he hsp

/-- **The premises hold together** for the natural numbers with one defined constant. -/
theorem natOneWf : SigWf natEnv oneSig ∧ SigDefsWf natEnv oneSig ∧ EnvWf natEnv ∧
    EnvTypesWf natEnv oneSig := by
  have never : levelNeverZero (.succ .zero) := fun _ h => Nat.noConfusion h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact {
      closedDef := fun _ _ h => by have ⟨_, hd⟩ := oneBody h; rw [hd]; rfl
      wallBound := fun _ _ h => by have ⟨_, hd⟩ := oneBody h; rw [hd]; exact wallLeRefl _
      closedTy := fun _ _ h => by have ⟨_, ht⟩ := oneType h; rw [ht]; rfl
      tyValid := fun _ _ h => by
        have ⟨_, ht⟩ := oneType h; rw [ht]; exact ⟨_, .ind 0 [] _ rfl⟩
      declOrdered := ⟨id, fun _ _ h _ hm => by
        cases h with
        | inl h =>
          have ⟨_, ht⟩ := oneType h; rw [ht] at hm
          exact Bool.noConfusion (show false = true from hm)
        | inr h =>
          have ⟨_, hd⟩ := oneBody h; rw [hd] at hm
          exact Bool.noConfusion (show false = true from hm)⟩
      noAxiomLi := fun _ _ ht hd => by
        have ⟨hid, _⟩ := oneType ht; rw [hid] at hd; exact nomatch hd
      fieldsConstSafe := fun _ _ he _ hsp f hf cid hc => by
        rw [natFields he hsp f hf] at hc
        exact Bool.noConfusion (show false = true from hc) }
  · intro id d ty hd ht
    have ⟨_, hd⟩ := oneBody hd
    have ⟨_, ht⟩ := oneType ht
    rw [hd, ht]
    exact .ctor 0 1 [] _ _ ⟨[.directRec]⟩ rfl rfl
      (.cons (.ctor 0 0 [] [] _ ⟨[]⟩ rfl rfl .nil) .nil)
  · intro tag entry he spec hsp
    have ⟨htag, hentry⟩ := natEntry he
    rw [htag, hentry]
    exact natSpec (P := fun sp => allFieldsClosed sp.fields = true ∧
        allFieldsIndsLt 0 sp.fields = true ∧ CtorUnivOk (.succ .zero) sp.fields ∧
        LargeElimOk ⟨.succ .zero, [⟨[]⟩, ⟨[.directRec]⟩], true⟩ sp)
      ⟨rfl, rfl, .inr (fun _ hf => nomatch hf), fun _ => .inl never⟩
      ⟨rfl, rfl, .inr (onlyDirect fun _ => Nat.le.refl), fun _ => .inl never⟩ he hsp
  · exact fun _ _ he _ hsp =>
      ⟨fun _ _ hf => (nomatch natFields he hsp _ hf),
        fun _ _ hf => (nomatch natFields he hsp _ hf)⟩

/-- `one` copied by recursion: `zero` for `zero`, and `succ` of the copy for `succ`. -/
def copyOne : UTm :=
  .recTm 0 (.succ .zero) [] (.lam (.ind 0 []) (.ind 0 []))
    [.ctor 0 0 [] [], .lam (.ind 0 []) (.lam (.ind 0 []) (.ctor 0 1 [] [.var 0]))]
    (.const 0 [])

/-- The checker accepts `copyOne` as a natural number, and the theorem turns the run into a typing.
The run passes through a recursor, two constructors, a constant and an inductive type. -/
theorem copyOneByChecker : UHasType natEnv oneSig WallMask.li [] copyOne (.ind 0 []) :=
  have ⟨hsig, hdefs, henv, htwf⟩ := natOneWf
  uCheckSound (T := .app (.lam (.ind 0 []) (.ind 0 [])) (.const 0 [])) (l := .succ .zero)
    hsig hdefs henv htwf .nil 12 rfl rfl rfl

end Dao.Core.WenSemantics.XingInferSound
