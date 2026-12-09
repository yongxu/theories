import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Significance
import Becoming.Relevance
import Becoming.MoveFormation
import Becoming.Optimum
import Becoming.Response
import Becoming.RootForms.Processes

/-!
# Root forms for free significance, part-formed processes, and relational parts of boundaries/optimum

Standing 2 (`under a stated hypothesis`) strict root forms passing all 9 tests of
`tools/research/boundary_check.lean` (`0` axioms, `Init`-only):
1. `Becoming.Web.significance_undetermined` (`significance_undetermined_form`,
   `significance_undetermined_at_model`)
2. `Becoming.PartForms.goAlike` (`partForms_goAlike_form`, `partForms_goAlike_at_model`)
3. `Becoming.unrestricted_iff_livingSignificance` (`unrestricted_iff_livingSignificance_form`,
   `unrestricted_iff_livingSignificance_at_model`)
4. `Becoming.Web.widens_iff_retains_adds` (`widens_iff_retains_adds_form`,
   `widens_iff_retains_adds_at_model`)
5. `Becoming.Web.paths_one_object` (`paths_one_object_form`, `paths_one_object_at_model`)

Strict `relational_part` root forms passing Tests 1–8 of `tools/research/boundary_check.lean`
(failing only Test 9 discharge honestly due to `Nat` arithmetic/conservation):
6. `Becoming.Web.optimum_broken_iff` (`optimum_broken_iff_form`, `optimum_broken_iff_at_model` —
   Test 9 obstructed by `Nat.lt_of_le_of_lt` / `Nat.ge_of_not_lt` order transitivity)
7. `Becoming.Flow.Balances.comparison_within_response` (`comparison_within_response_form`,
   `comparison_within_response_at_model` — Test 9 obstructed by `Nat` balance conservation
   `not_differs_beyond_response` and `balances.differs_before`)

Documented obstructions (omitted from Standing 2 rather than fudged):
- `Becoming.Limit.identifies_iff_tracks`: unfolds by definition (`Identifies g H := Tracks g fun _ r => H r`)
  to `Tracks g fun _ r => H r ↔ Tracks g fun _ r => H r`, a zero-hypothesis `Iff.rfl` identity
  carrying `Nat` and `≤` inside `Tracks` (`LimitVerification.lean:420`). No non-redundant
  Standing 2 hypothesis exists without inventing spurious hypotheses.
- `Becoming.Weighting.widens_iff_every_positive`: zero-hypothesis equivalence
  `WidensOn items a b ↔ ∀ w, Positive items w → weighed items w b < weighed items w a` whose RHS is
  inherently `Nat`-weighted sum arithmetic (`outweighs` constructs `items.length + 1`,
  `weighed_lt_of_widens`, `weighed_le_of_includes`); fails Tests 1, 2, and 9 (`Weightings.lean:1130`).
- `Becoming.CensusWebs.keep_pace`: wraps `CountsAcross.keep_pace` (`Listing.lean:1049`) with
  `S n A D : Nat`, `CountsAcross` summing `n = k + m` across `steps S n`, and conclusion
  `A ≤ fs.length + D ∧ D ≤ fs.length + A`. Any hypothesis unpacking `CountsAcross` names `Nat`/`+`
  (failing Test 2), and any recovery of the two-sided bound requires `CountsAcross.keep_pace` /
  `Counts.over_stretch` (`balance_over_stretch_on` + double-negation elimination, failing Test 9).
  Honestly remains `counting`.
-/

namespace Becoming

namespace RootForms

namespace BoundariesAndCensus

open Generative

universe u v w

/-! ## Shared root witnesses (`Init`-only, zero amounts) -/

/-- The region holding every point (`Processes.everywhere`). -/
abbrev everywhere {α : Type u} : α → Prop := @Processes.everywhere α

/-- The empty region (`Processes.nowhere`). -/
abbrev nowhere {α : Type u} : α → Prop := @Processes.nowhere α

/-- The relation holding everywhere (`Processes.allRel`). -/
abbrev allRel {α : Type u} : «际» α := @Processes.allRel α

/-- The empty relation (`Processes.noneRel`). -/
abbrev noneRel {α : Type u} : «际» α := @Processes.noneRel α

/-- A process admitting every step (`Processes.allSteps`). -/
abbrev allSteps {S : Type u} {A : Type v} : Process S A := @Processes.allSteps S A

/-- A process admitting no step (`Processes.noSteps`). -/
abbrev noSteps {S : Type u} {A : Type v} : Process S A := @Processes.noSteps S A

/-- The constant map to `PUnit.unit` (`Processes.punitConst`). -/
abbrev punitConst {α : Type u} : α → PUnit.{v + 1} := @Processes.punitConst α

/-- A process on `ULift Bool` that steps to `ULift.up a.down`. -/
def copyActionStep : Process (ULift.{u} Bool) (ULift.{w} Bool) :=
  ⟨fun _ a t => t = ULift.up a.down⟩

/-- A joint move reading the second component's boolean into `ULift Bool`. -/
def sndBoolMove : ULift.{u} Bool × ULift.{v} Bool → ULift.{w} Bool :=
  fun x => ULift.up x.2.down

/-- Coupled process pairing `copyActionStep` and `allSteps` under `sndBoolMove`. -/
def coupledCopySnd : Process (ULift.{u} Bool × ULift.{v} Bool) Unit :=
  ⟨fun x _ y => y.1 = ULift.up x.2.down ∧ True⟩

/-- Admits iff the configuration is `true`. -/
def admitsBoolTrue : Bool → Unit → Unit → Prop := fun b _ _ => b = true

/-- Realized iff the configuration is `true`. -/
def realizedBoolTrue : Bool → Unit × Unit → Prop := fun b _ => b = true

/-! ## 1. `Becoming.Web.significance_undetermined` -/

/-- A designated claim satisfies `living`, stated with `«一»`. -/
def LivingPoint {Claim : Type} (living : Claim → Prop) (e : Claim) : Prop :=
  living e ∧ «一» e e

/-- **Root form of `Web.significance_undetermined`.** Where some claim is living, the empty
significance retains every path over every other and adds nothing, the full significance holds
every living claim, and the empty significance fails universal living significance. -/
theorem significance_undetermined_form {Pos L T F : Type}
    {admits : L → T → F → Prop} {living : F × T → Prop} {p : Pos} {e : F × T}
    (alive : LivingPoint living e) :
    (∀ l l' : L, (∀ t f, False → admits l' t f → admits l t f) ∧
        ¬ ∃ t f, False ∧ admits l t f ∧ ¬ admits l' t f) ∧
      (∀ (_ : Pos) (e' : F × T), living e' → True) ∧
      ¬ (∀ (_ : Pos) (e' : F × T), living e' → False) :=
  ⟨fun _ _ => ⟨fun _ _ h => False.elim h, fun ⟨_, _, h, _⟩ => h⟩,
   fun _ _ _ => trivial,
   fun all => all p e alive.1⟩

theorem sig_undetermined_fails_nowhere :
    ¬ ((∀ _l _l' : Unit, (∀ _t _f : Unit, False → False → False) ∧
          ¬ ∃ _t _f : Unit, False ∧ False ∧ ¬ False) ∧
        (∀ (_ : Unit) (e' : Unit × Unit), nowhere e' → True) ∧
        ¬ (∀ (_ : Unit) (e' : Unit × Unit), nowhere e' → False)) :=
  fun h => h.2.2 (fun _ _ no => no)

theorem significance_undetermined_form.needs_alive :
    ¬ ∀ {Pos L T F : Type} {admits : L → T → F → Prop} {living : F × T → Prop}
        {_p : Pos} {_e : F × T},
      (∀ l l' : L, (∀ t f, False → admits l' t f → admits l t f) ∧
          ¬ ∃ t f, False ∧ admits l t f ∧ ¬ admits l' t f) ∧
        (∀ (_ : Pos) (e' : F × T), living e' → True) ∧
        ¬ (∀ (_ : Pos) (e' : F × T), living e' → False) :=
  fun h => sig_undetermined_fails_nowhere
    (@h Unit Unit Unit Unit (fun _ _ _ => False) nowhere () ((), ()))

theorem significance_undetermined_form.alive_needed :
    ¬ LivingPoint (nowhere : Unit × Unit → Prop) ((), ()) :=
  fun alive => sig_undetermined_fails_nowhere
    (significance_undetermined_form (Pos := Unit) (L := Unit) (admits := fun _ _ _ => False)
      (p := ()) alive)

/-- **`Web.significance_undetermined` at its model.** -/
theorem significance_undetermined_at_model : type_of% @Web.significance_undetermined := by
  intro F C Pos W own p e alive
  exact significance_undetermined_form
    (Pos := Pos) (L := Nat → C → Nat) (T := Nat) (F := F)
    (admits := fun l t f => W.Admits (l t) t f)
    (living := fun e' => W.active e'.2 e'.1 ∧ ¬ W.UnderminingAt e'.2 e'.1)
    (p := p) (e := e)
    ⟨alive, True.intro⟩

theorem significance_undetermined_certified :
    @Web.significance_undetermined = @significance_undetermined_at_model := rfl

/-! ## 2. `Becoming.PartForms.goAlike` -/

/-- Every move of `P` fixes its successor (`«定后»`). -/
def PartDetermined {S : Type u} {A : Type w} (P : Process S A) : Prop :=
  ∀ a, «定后» (fun s t => P.step s a t)

/-- A joint move stays invariant where the part's configuration stays alike (`«静»`). -/
def MoveLumped {S : Type u} {E : Type v} {A : Type w} (form : S × E → A) : Prop :=
  ∀ x x' : S × E, «静» x.1 x'.1 → «静» (form x) (form x')

/-- A coupled process steps by `(P, Q)` at the joint move `form x`. -/
def CoupledSpec {S : Type u} {E : Type v} {A : Type w}
    (P : Process S A) (Q : Process E A) (form : S × E → A) (C : Process (S × E) Unit) : Prop :=
  ∀ x a y, C.step x a y ↔ P.step x.1 (form x) y.1 ∧ Q.step x.2 (form x) y.2

/-- Two joint configurations agree on their part component (`«静»`). -/
def AlikeProj {S : Type u} {E : Type v} (s s' : S × E) : Prop :=
  «静» s.1 s'.1

/-- Both transitions occur in the coupled process `C`. -/
def BothSteps {S : Type u} {E : Type v} (C : Process (S × E) Unit) (s s' : S × E)
    (a : Unit) (u u' : S × E) : Prop :=
  C.step s a u ∧ C.step s' a u'

/-- **Root form of `PartForms.goAlike`.** Where the part's process is step-determined, the joint
move depends only on the part's configuration, `C` steps as `(P, Q)` at `form`, two joint
configurations agree on their part component, and both step under `C`, their successors agree on
their part component. -/
theorem partForms_goAlike_form {S : Type u} {E : Type v} {A : Type w}
    {P : Process S A} {Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
    {s s' : S × E} {a : Unit} {u u' : S × E}
    (determined : PartDetermined P) (own : MoveLumped form) (coupledSpec : CoupledSpec P Q form C)
    (alike : AlikeProj s s') (steps : BothSteps C s s' a u u') :
    u.1 = u'.1 :=
  let ⟨hs, _⟩ := (coupledSpec s a u).mp steps.1
  let ⟨hs', _⟩ := (coupledSpec s' a u').mp steps.2
  determined (form s) u.1 u'.1
    ⟨s.1, hs, Eq.subst (motive := fun x => P.step x (form s) u'.1) alike.symm
      (Eq.subst (motive := fun m => P.step s'.1 m u'.1) (own s s' alike).symm hs')⟩

theorem lift_false_ne_true : ULift.up.{u} false ≠ ULift.up.{u} true :=
  fun h => Bool.noConfusion (congrArg ULift.down h)

def stayPartStep : Process (ULift.{u} Bool) PUnit.{w + 1} :=
  ⟨fun s _ t => t = s⟩

def coupledStayPart : Process (ULift.{u} Bool × PUnit.{v + 1}) Unit :=
  ⟨fun x _ y => y.1 = x.1 ∧ True⟩

theorem moveLumped_punit :
    MoveLumped (punitConst : ULift.{u} Bool × PUnit.{v + 1} → PUnit.{w + 1}) :=
  fun _ _ _ => rfl

theorem coupledSpec_allSteps :
    CoupledSpec (allSteps : Process (ULift.{u} Bool) PUnit.{w + 1})
      (allSteps : Process PUnit.{v + 1} PUnit.{w + 1}) punitConst allSteps :=
  fun _ _ _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩

theorem partDetermined_copyAction :
    PartDetermined (copyActionStep : Process (ULift.{u} Bool) (ULift.{w} Bool)) :=
  fun _ _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm

theorem coupledSpec_copySnd :
    CoupledSpec (copyActionStep : Process (ULift.{u} Bool) (ULift.{w} Bool))
      (allSteps : Process (ULift.{v} Bool) (ULift.{w} Bool)) sndBoolMove coupledCopySnd :=
  fun _ _ _ => ⟨fun h => h, fun h => h⟩

theorem partDetermined_noSteps :
    PartDetermined (noSteps : Process (ULift.{u} Bool) PUnit.{w + 1}) :=
  fun _ _ _ ⟨_, h, _⟩ => False.elim h

theorem partDetermined_stayPart :
    PartDetermined (stayPartStep : Process (ULift.{u} Bool) PUnit.{w + 1}) :=
  fun _ _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm

theorem coupledSpec_stayPart :
    CoupledSpec (stayPartStep : Process (ULift.{u} Bool) PUnit.{w + 1})
      (allSteps : Process PUnit.{v + 1} PUnit.{w + 1}) punitConst coupledStayPart :=
  fun _ _ _ => ⟨fun h => h, fun h => h⟩

theorem coupledSpec_noSteps :
    CoupledSpec (noSteps : Process (ULift.{u} Bool) PUnit.{w + 1})
      (noSteps : Process PUnit.{v + 1} PUnit.{w + 1}) punitConst noSteps :=
  fun _ _ _ => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩

theorem alikeProj_refl_false :
    AlikeProj (ULift.up.{u} false, PUnit.unit) (ULift.up.{u} false, PUnit.unit) :=
  rfl

theorem bothSteps_allSteps :
    BothSteps (allSteps : Process (ULift.{u} Bool × PUnit.{v + 1}) Unit)
      (ULift.up false, PUnit.unit) (ULift.up false, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit) :=
  ⟨trivial, trivial⟩

theorem alikeProj_copySnd :
    AlikeProj (ULift.up.{u} false, ULift.up.{v} false) (ULift.up.{u} false, ULift.up.{v} true) :=
  rfl

theorem bothSteps_copySnd :
    BothSteps (coupledCopySnd : Process (ULift.{u} Bool × ULift.{v} Bool) Unit)
      (ULift.up false, ULift.up false) (ULift.up false, ULift.up true) ()
      (ULift.up false, ULift.up false) (ULift.up true, ULift.up false) :=
  ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩

theorem bothSteps_stayPart :
    BothSteps (coupledStayPart : Process (ULift.{u} Bool × PUnit.{v + 1}) Unit)
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit) :=
  ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩

theorem partForms_goAlike_form.needs_determined :
    ¬ ∀ {S : Type u} {E : Type v} {A : Type w}
        {P : Process S A} {Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
        {s s' : S × E} {a : Unit} {u u' : S × E},
      MoveLumped form → CoupledSpec P Q form C → AlikeProj s s' → BothSteps C s s' a u u' →
      u.1 = u'.1 :=
  fun h => lift_false_ne_true
    (@h (ULift.{u} Bool) PUnit.{v + 1} PUnit.{w + 1} allSteps allSteps punitConst allSteps
      (ULift.up false, PUnit.unit) (ULift.up false, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit)
      moveLumped_punit coupledSpec_allSteps alikeProj_refl_false bothSteps_allSteps)

theorem partForms_goAlike_form.determined_needed :
    ¬ PartDetermined (allSteps : Process (ULift.{u} Bool) PUnit.{w + 1}) :=
  fun det => lift_false_ne_true
    (partForms_goAlike_form.{u, 0, w} det moveLumped_punit.{u, 0, w} coupledSpec_allSteps.{u, 0, w}
      alikeProj_refl_false.{u, 0} bothSteps_allSteps.{u, 0})

theorem partForms_goAlike_form.needs_own :
    ¬ ∀ {S : Type u} {E : Type v} {A : Type w}
        {P : Process S A} {Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
        {s s' : S × E} {a : Unit} {u u' : S × E},
      PartDetermined P → CoupledSpec P Q form C → AlikeProj s s' → BothSteps C s s' a u u' →
      u.1 = u'.1 :=
  fun h => lift_false_ne_true
    (@h (ULift.{u} Bool) (ULift.{v} Bool) (ULift.{w} Bool) copyActionStep allSteps sndBoolMove
      coupledCopySnd (ULift.up false, ULift.up false) (ULift.up false, ULift.up true) ()
      (ULift.up false, ULift.up false) (ULift.up true, ULift.up false)
      partDetermined_copyAction coupledSpec_copySnd alikeProj_copySnd bothSteps_copySnd)

theorem partForms_goAlike_form.own_needed :
    ¬ MoveLumped (sndBoolMove : ULift.{u} Bool × ULift.{v} Bool → ULift.{w} Bool) :=
  fun own => lift_false_ne_true
    (partForms_goAlike_form partDetermined_copyAction own coupledSpec_copySnd
      alikeProj_copySnd bothSteps_copySnd)

theorem partForms_goAlike_form.needs_coupledSpec :
    ¬ ∀ {S : Type u} {E : Type v} {A : Type w}
        {P : Process S A} {_Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
        {s s' : S × E} {a : Unit} {u u' : S × E},
      PartDetermined P → MoveLumped form → AlikeProj s s' → BothSteps C s s' a u u' →
      u.1 = u'.1 :=
  fun h => lift_false_ne_true
    (@h (ULift.{u} Bool) PUnit.{v + 1} PUnit.{w + 1} noSteps allSteps punitConst allSteps
      (ULift.up false, PUnit.unit) (ULift.up false, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit)
      partDetermined_noSteps moveLumped_punit alikeProj_refl_false bothSteps_allSteps)

theorem partForms_goAlike_form.coupledSpec_needed :
    ¬ CoupledSpec (noSteps : Process (ULift.{u} Bool) PUnit.{w + 1})
        (allSteps : Process PUnit.{v + 1} PUnit.{w + 1}) punitConst allSteps :=
  fun spec => lift_false_ne_true
    (partForms_goAlike_form partDetermined_noSteps moveLumped_punit spec
      alikeProj_refl_false bothSteps_allSteps)

theorem partForms_goAlike_form.needs_alike :
    ¬ ∀ {S : Type u} {E : Type v} {A : Type w}
        {P : Process S A} {Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
        {s s' : S × E} {a : Unit} {u u' : S × E},
      PartDetermined P → MoveLumped form → CoupledSpec P Q form C → BothSteps C s s' a u u' →
      u.1 = u'.1 :=
  fun h => lift_false_ne_true
    (@h (ULift.{u} Bool) PUnit.{v + 1} PUnit.{w + 1} stayPartStep allSteps punitConst coupledStayPart
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit)
      partDetermined_stayPart moveLumped_punit coupledSpec_stayPart bothSteps_stayPart)

theorem partForms_goAlike_form.alike_needed :
    ¬ AlikeProj (ULift.up.{u} false, PUnit.unit) (ULift.up.{u} true, PUnit.unit) :=
  fun alike => lift_false_ne_true
    (partForms_goAlike_form.{u, 0, 0} partDetermined_stayPart.{u, 0} moveLumped_punit.{u, 0, 0}
      coupledSpec_stayPart.{u, 0, 0} alike bothSteps_stayPart.{u, 0})

theorem partForms_goAlike_form.needs_steps :
    ¬ ∀ {S : Type u} {E : Type v} {A : Type w}
        {P : Process S A} {Q : Process E A} {form : S × E → A} {C : Process (S × E) Unit}
        {s s' : S × E} {_a : Unit} {u u' : S × E},
      PartDetermined P → MoveLumped form → CoupledSpec P Q form C → AlikeProj s s' →
      u.1 = u'.1 :=
  fun h => lift_false_ne_true
    (@h (ULift.{u} Bool) PUnit.{v + 1} PUnit.{w + 1} noSteps noSteps punitConst noSteps
      (ULift.up false, PUnit.unit) (ULift.up false, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit)
      partDetermined_noSteps moveLumped_punit coupledSpec_noSteps alikeProj_refl_false)

theorem partForms_goAlike_form.steps_needed :
    ¬ BothSteps (noSteps : Process (ULift.{u} Bool × PUnit.{v + 1}) Unit)
      (ULift.up false, PUnit.unit) (ULift.up false, PUnit.unit) ()
      (ULift.up false, PUnit.unit) (ULift.up true, PUnit.unit) :=
  fun steps => lift_false_ne_true
    (partForms_goAlike_form.{u, v, 0} partDetermined_noSteps.{u, 0} moveLumped_punit.{u, v, 0}
      coupledSpec_noSteps.{u, v, 0} alikeProj_refl_false.{u, v} steps)

/-- **`PartForms.goAlike` at its model.** -/
theorem partForms_goAlike_at_model : type_of% @PartForms.goAlike := by
  intro S E A P Q form determined own s s' a u u' same step step'
  exact partForms_goAlike_form
    (P := P) (Q := Q) (form := form) (C := coupled P Q form)
    (fun a _ _ ⟨_, h1, h2⟩ => determined _ a _ _ h1 h2)
    (fun x x' same => own x x' same)
    (fun _ _ _ => ⟨fun h => h, fun h => h⟩)
    same ⟨step, step'⟩

theorem partForms_goAlike_certified :
    @PartForms.goAlike = @partForms_goAlike_at_model := rfl

/-! ## 3. `Becoming.unrestricted_iff_livingSignificance` -/

/-- Every claim is realized at some configuration. -/
def SomewhereRealized {S T F : Type} (realized : S → F × T → Prop) : Prop :=
  ∀ e : F × T, ∃ s, realized s e

/-- Every claim counts as living, stated with `«则»` and `«一»`. -/
def AllLiving {X : Type} (living : X → Prop) : Prop :=
  «则» «一» (fun x _ => living x)

/-- **Root form of `unrestricted_iff_livingSignificance`.** Where every `(f, t)` is realized at
some configuration and every claim counts as living, unrestricted significance is living
significance over the frame. -/
theorem unrestricted_iff_livingSignificance_form
    {S T F Pos : Type} {realized : S → F × T → Prop} {living : F × T → Prop}
    {sig : Pos → T → F → Prop}
    (somewhere : SomewhereRealized realized) (all : AllLiving living) :
    (∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
      (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1) :=
  ⟨fun unrestricted _ e _ _ p => unrestricted (p, e.2, e.1),
   fun g0 ⟨p, t, f⟩ => match somewhere (f, t) with
    | ⟨s, hRealized⟩ => g0 s (f, t) (all (f, t) (f, t) trivial) hRealized p⟩

theorem allLiving_unit : AllLiving (everywhere : Unit × Unit → Prop) :=
  fun _ _ _ => trivial

theorem somewhere_unit : SomewhereRealized (fun (_ : Unit) (_ : Unit × Unit) => True) :=
  fun _ => ⟨(), trivial⟩

theorem unrestricted_false_not_vacuous :
    ¬ ((∀ _i : Unit × Unit × Unit, False) ↔
        (∀ (_ : Unit) (e : Unit × Unit), everywhere e → False → ∀ _ : Unit, False)) :=
  fun ⟨_, b⟩ => b (fun _ _ _ no _ => no) ((), (), ())

theorem unrestricted_false_not_nowhere :
    ¬ ((∀ _i : Unit × Unit × Unit, False) ↔
        (∀ (_ : Unit) (e : Unit × Unit), nowhere e → True → ∀ _ : Unit, False)) :=
  fun ⟨_, b⟩ => b (fun _ _ no _ _ => no) ((), (), ())

theorem unrestricted_iff_livingSignificance_form.needs_somewhere :
    ¬ ∀ {S T F Pos : Type} {realized : S → F × T → Prop} {living : F × T → Prop}
        {sig : Pos → T → F → Prop},
      AllLiving living →
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
        (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) :=
  fun h => unrestricted_false_not_vacuous
    (@h Unit Unit Unit Unit (fun _ _ => False) everywhere (fun _ _ _ => False) allLiving_unit)

theorem unrestricted_iff_livingSignificance_form.somewhere_needed :
    ¬ SomewhereRealized (fun (_ : Unit) (_ : Unit × Unit) => False) :=
  fun somewhere => unrestricted_false_not_vacuous
    (unrestricted_iff_livingSignificance_form (Pos := Unit) (sig := fun _ _ _ => False)
      somewhere allLiving_unit)

theorem unrestricted_iff_livingSignificance_form.needs_all :
    ¬ ∀ {S T F Pos : Type} {realized : S → F × T → Prop} {living : F × T → Prop}
        {sig : Pos → T → F → Prop},
      SomewhereRealized realized →
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
        (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) :=
  fun h => unrestricted_false_not_nowhere
    (@h Unit Unit Unit Unit (fun _ _ => True) nowhere (fun _ _ _ => False) somewhere_unit)

theorem unrestricted_iff_livingSignificance_form.all_needed :
    ¬ AllLiving (nowhere : Unit × Unit → Prop) :=
  fun all => unrestricted_false_not_nowhere
    (unrestricted_iff_livingSignificance_form (Pos := Unit) (sig := fun _ _ _ => False)
      somewhere_unit all)

/-- **`unrestricted_iff_livingSignificance` at its model.** -/
theorem unrestricted_iff_livingSignificance_at_model :
    type_of% @unrestricted_iff_livingSignificance := by
  intro S A F Pos M somewhere sig
  exact unrestricted_iff_livingSignificance_form
    (realized := M.realized) (living := fun _ => True) (sig := sig)
    somewhere (fun _ _ _ => True.intro)

theorem unrestricted_iff_livingSignificance_certified :
    @unrestricted_iff_livingSignificance = @unrestricted_iff_livingSignificance_at_model := rfl

/-! ## 4. `Becoming.Web.widens_iff_retains_adds` -/

/-- Every standpoint, step, and formation has significance, stated with `«则»` and `«一»`. -/
def UnrestrictedSig {Pos T F : Type} (sig : Pos → T → F → Prop) : Prop :=
  «则» «一» (fun i _ : Pos × T × F => sig i.1 i.2.1 i.2.2)

/-- **Root form of `Web.widens_iff_retains_adds`.** Under unrestricted significance, widening
what is admitted is retaining and adding what has significance. -/
theorem widens_iff_retains_adds_form
    {Pos L T F : Type} {admits : L → T → F → Prop} {sig : Pos → T → F → Prop}
    {p : Pos} {l l' : L}
    (unrestricted : UnrestrictedSig sig) :
    ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
      ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
        ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f) :=
  ⟨fun ⟨inc, t, f, a, na⟩ =>
    ⟨fun t' f' _ h => inc t' f' h, t, f, unrestricted (p, t, f) (p, t, f) trivial, a, na⟩,
   fun ⟨ret, t, f, _, a, na⟩ =>
    ⟨fun t' f' h => ret t' f' (unrestricted (p, t', f') (p, t', f') trivial) h, t, f, a, na⟩⟩

theorem widens_true_not_retains_false :
    ¬ (((∀ _t _f : Unit, admitsBoolTrue false () () → admitsBoolTrue true () ()) ∧
          ∃ _t _f : Unit, admitsBoolTrue true () () ∧ ¬ admitsBoolTrue false () ()) ↔
        ((∀ _t _f : Unit, (fun _ _ _ => False) () () () →
            admitsBoolTrue false () () → admitsBoolTrue true () ()) ∧
          ∃ _t _f : Unit, (fun _ _ _ => False) () () () ∧
            admitsBoolTrue true () () ∧ ¬ admitsBoolTrue false () ())) :=
  fun ⟨f, _⟩ => match (f ⟨fun _ _ h => Bool.noConfusion h, (), (), rfl, fun h => Bool.noConfusion h⟩).2 with
    | ⟨_, _, no, _, _⟩ => no

theorem widens_iff_retains_adds_form.needs_unrestricted :
    ¬ ∀ {Pos L T F : Type} {admits : L → T → F → Prop} {sig : Pos → T → F → Prop}
        {p : Pos} {l l' : L},
      ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
        ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
          ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f) :=
  fun h => widens_true_not_retains_false
    (@h Unit Bool Unit Unit admitsBoolTrue (fun _ _ _ => False) () true false)

theorem widens_iff_retains_adds_form.unrestricted_needed :
    ¬ UnrestrictedSig (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) :=
  fun unrestricted => widens_true_not_retains_false
    (widens_iff_retains_adds_form (admits := admitsBoolTrue) (p := ()) (l := true) (l' := false)
      unrestricted)

/-- **`Web.widens_iff_retains_adds` at its model.** -/
theorem widens_iff_retains_adds_at_model : type_of% @Web.widens_iff_retains_adds := by
  intro F C Pos W sig unrestricted p l l'
  exact widens_iff_retains_adds_form
    (admits := fun (q : Nat → C → Nat) t f => W.Admits (q t) t f)
    (sig := sig) (p := p) (l := l) (l' := l')
    (fun i _ _ => unrestricted i)

theorem widens_iff_retains_adds_certified :
    @Web.widens_iff_retains_adds = @widens_iff_retains_adds_at_model := rfl

/-! ## 5. `Becoming.Web.paths_one_object` -/

/-- A realization on `(f, t)` agrees with `admits` on `(t, f)`. -/
def RealizesAs {L T F : Type} (realized : L → F × T → Prop) (admits : L → T → F → Prop) : Prop :=
  ∀ l f t, realized l (f, t) ↔ admits l t f

/-- **Root form of `Web.paths_one_object`.** Where every `(f, t)` is realized somewhere,
`realized` swaps coordinates into `admits`, and every claim counts as living, the continuation
condition is living significance, extension is widening, and under the condition widening is
retaining and adding. -/
theorem paths_one_object_form
    {L T F Pos : Type} {realized : L → F × T → Prop} {admits : L → T → F → Prop}
    {living : F × T → Prop} {sig : Pos → T → F → Prop}
    (somewhere : SomewhereRealized realized)
    (realizes : RealizesAs realized admits)
    (all : AllLiving living) :
    ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
        (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) ∧
      (∀ l l' : L,
        ((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
          ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) ∧
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) → ∀ (p : Pos) (l l' : L),
        ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
          ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
            ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f)) :=
  ⟨unrestricted_iff_livingSignificance_form somewhere all,
   fun _ _ =>
    ⟨fun ⟨keeps, e, _, hL, hNotL'⟩ =>
      ⟨fun t f h => (realizes _ f t).mp (keeps (f, t) ((realizes _ f t).mpr h)),
       e.2, e.1, (realizes _ e.1 e.2).mp hL, fun h => hNotL' ((realizes _ e.1 e.2).mpr h)⟩,
     fun ⟨includes, t, f, hL, hNotL'⟩ =>
      ⟨fun e h => (realizes _ e.1 e.2).mpr (includes e.2 e.1 ((realizes _ e.1 e.2).mp h)),
       (f, t), all (f, t) (f, t) trivial, (realizes _ f t).mpr hL,
       fun h => hNotL' ((realizes _ f t).mp h)⟩⟩,
   fun unrestricted _ _ _ => widens_iff_retains_adds_form (fun i _ _ => unrestricted i)⟩

theorem realizesAs_boolTrue : RealizesAs realizedBoolTrue admitsBoolTrue :=
  fun _ _ _ => ⟨fun h => h, fun h => h⟩

theorem one_object_fails_somewhere :
    ¬ (((∀ _i : Unit × Unit × Unit, False) ↔
          (∀ (_ : Bool) (e : Unit × Unit), everywhere e → False → ∀ _ : Unit, False)) ∧
        (∀ _l _l' : Bool,
          ((∀ _c : Unit × Unit, False → False) ∧ ∃ c : Unit × Unit, everywhere c ∧ False ∧ ¬ False) ↔
            ((∀ _t _f : Unit, False → False) ∧ ∃ _t _f : Unit, False ∧ ¬ False)) ∧
        ((∀ _i : Unit × Unit × Unit, False) → ∀ (_p : Unit) (_l _l' : Bool),
          ((∀ _t _f : Unit, False → False) ∧ ∃ _t _f : Unit, False ∧ ¬ False) ↔
            ((∀ _t _f : Unit, False → False → False) ∧ ∃ _t _f : Unit, False ∧ False ∧ ¬ False))) :=
  fun h => h.1.mpr (fun _ _ _ no _ => no) ((), (), ())

theorem one_object_fails_realizes :
    ¬ (((∀ _i : Unit × Unit × Unit, True) ↔
          (∀ (s : Bool) (e : Unit × Unit), everywhere e → realizedBoolTrue s e → ∀ _ : Unit, True)) ∧
        (∀ l l' : Bool,
          ((∀ c : Unit × Unit, realizedBoolTrue l' c → realizedBoolTrue l c) ∧
              ∃ c : Unit × Unit, everywhere c ∧ realizedBoolTrue l c ∧ ¬ realizedBoolTrue l' c) ↔
            ((∀ _t _f : Unit, False → False) ∧ ∃ _t _f : Unit, False ∧ ¬ False)) ∧
        ((∀ _i : Unit × Unit × Unit, True) → ∀ (_p : Unit) (_l _l' : Bool),
          ((∀ _t _f : Unit, False → False) ∧ ∃ _t _f : Unit, False ∧ ¬ False) ↔
            ((∀ _t _f : Unit, True → False → False) ∧ ∃ _t _f : Unit, True ∧ False ∧ ¬ False))) :=
  fun h =>
    match (h.2.1 true false).mp
      ⟨fun _ no => Bool.noConfusion no, ((), ()), trivial, rfl, fun no => Bool.noConfusion no⟩ with
    | ⟨_, _, _, no, _⟩ => no

theorem one_object_fails_all :
    ¬ (((∀ _i : Unit × Unit × Unit, True) ↔
          (∀ (s : Bool) (e : Unit × Unit), nowhere e → realizedBoolTrue s e → ∀ _ : Unit, True)) ∧
        (∀ l l' : Bool,
          ((∀ c : Unit × Unit, realizedBoolTrue l' c → realizedBoolTrue l c) ∧
              ∃ c : Unit × Unit, nowhere c ∧ realizedBoolTrue l c ∧ ¬ realizedBoolTrue l' c) ↔
            ((∀ t f : Unit, admitsBoolTrue l' t f → admitsBoolTrue l t f) ∧
              ∃ t f : Unit, admitsBoolTrue l t f ∧ ¬ admitsBoolTrue l' t f)) ∧
        ((∀ _i : Unit × Unit × Unit, True) → ∀ (_p : Unit) (l l' : Bool),
          ((∀ t f : Unit, admitsBoolTrue l' t f → admitsBoolTrue l t f) ∧
              ∃ t f : Unit, admitsBoolTrue l t f ∧ ¬ admitsBoolTrue l' t f) ↔
            ((∀ t f : Unit, True → admitsBoolTrue l' t f → admitsBoolTrue l t f) ∧
              ∃ t f : Unit, True ∧ admitsBoolTrue l t f ∧ ¬ admitsBoolTrue l' t f))) :=
  fun h =>
    match (h.2.1 true false).mpr
      ⟨fun _ _ no => Bool.noConfusion no, (), (), rfl, fun no => Bool.noConfusion no⟩ with
    | ⟨_, _, no, _, _⟩ => no

theorem paths_one_object_form.needs_somewhere :
    ¬ ∀ {L T F Pos : Type} {realized : L → F × T → Prop} {admits : L → T → F → Prop}
        {living : F × T → Prop} {sig : Pos → T → F → Prop},
      RealizesAs realized admits → AllLiving living →
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
          (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) ∧
        (∀ l l' : L,
          ((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
            ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) ∧
        ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) → ∀ (p : Pos) (l l' : L),
          ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
            ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
              ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f)) :=
  fun h => one_object_fails_somewhere
    (@h Bool Unit Unit Unit (fun _ _ => False) (fun _ _ _ => False) everywhere (fun _ _ _ => False)
      (fun _ _ _ => ⟨fun h => h, fun h => h⟩) allLiving_unit)

theorem paths_one_object_form.somewhere_needed :
    ¬ SomewhereRealized (fun (_ : Bool) (_ : Unit × Unit) => False) :=
  fun somewhere => one_object_fails_somewhere
    (paths_one_object_form (sig := fun (_ : Unit) (_ : Unit) (_ : Unit) => False)
      somewhere (fun _ _ _ => ⟨fun h => h, fun h => h⟩) allLiving_unit)

theorem paths_one_object_form.needs_realizes :
    ¬ ∀ {L T F Pos : Type} {realized : L → F × T → Prop} {admits : L → T → F → Prop}
        {living : F × T → Prop} {sig : Pos → T → F → Prop},
      SomewhereRealized realized → AllLiving living →
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
          (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) ∧
        (∀ l l' : L,
          ((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
            ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) ∧
        ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) → ∀ (p : Pos) (l l' : L),
          ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
            ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
              ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f)) :=
  fun h => one_object_fails_realizes
    (@h Bool Unit Unit Unit realizedBoolTrue (fun _ _ _ => False) everywhere (fun _ _ _ => True)
      (fun _ => ⟨true, rfl⟩) allLiving_unit)

theorem paths_one_object_form.realizes_needed :
    ¬ RealizesAs realizedBoolTrue (fun _ _ _ => False) :=
  fun realizes => one_object_fails_realizes
    (paths_one_object_form (sig := fun (_ : Unit) (_ : Unit) (_ : Unit) => True)
      (fun _ => ⟨true, rfl⟩) realizes allLiving_unit)

theorem paths_one_object_form.needs_all :
    ¬ ∀ {L T F Pos : Type} {realized : L → F × T → Prop} {admits : L → T → F → Prop}
        {living : F × T → Prop} {sig : Pos → T → F → Prop},
      SomewhereRealized realized → RealizesAs realized admits →
      ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) ↔
          (∀ s (e : F × T), living e → realized s e → ∀ p, sig p e.2 e.1)) ∧
        (∀ l l' : L,
          ((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
            ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) ∧
        ((∀ i : Pos × T × F, sig i.1 i.2.1 i.2.2) → ∀ (p : Pos) (l l' : L),
          ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) ↔
            ((∀ t f, sig p t f → admits l' t f → admits l t f) ∧
              ∃ t f, sig p t f ∧ admits l t f ∧ ¬ admits l' t f)) :=
  fun h => one_object_fails_all
    (@h Bool Unit Unit Unit realizedBoolTrue admitsBoolTrue nowhere (fun _ _ _ => True)
      (fun _ => ⟨true, rfl⟩) realizesAs_boolTrue)

theorem paths_one_object_form.all_needed :
    ¬ AllLiving (nowhere : Unit × Unit → Prop) :=
  fun all => one_object_fails_all
    (paths_one_object_form (sig := fun (_ : Unit) (_ : Unit) (_ : Unit) => True)
      (fun _ => ⟨true, rfl⟩) realizesAs_boolTrue all)

/-- **`Web.paths_one_object` at its model.** -/
theorem paths_one_object_at_model : type_of% @Web.paths_one_object := by
  intro F C Pos W sig
  exact paths_one_object_form
    (realized := fun (q : Nat → C → Nat) e => W.Admits (q e.2) e.2 e.1)
    (admits := fun (q : Nat → C → Nat) t f => W.Admits (q t) t f)
    (living := fun _ => True)
    (sig := sig)
    (fun e => ⟨fun _ c => W.need e.2 e.1 c, fun _ _ => Nat.le.refl⟩)
    (fun _ _ _ => ⟨fun h => h, fun h => h⟩)
    (fun _ _ _ => True.intro)

theorem paths_one_object_certified :
    @Web.paths_one_object = @paths_one_object_at_model := rfl

/-! ## 6. Relational part of `Becoming.Web.optimum_broken_iff` (Tests 1–8; Test 9 obstructed by `Nat.lt_of_le_of_lt`) -/

/-- An order rises with `exceeds`: `«则» exceeds better`. -/
def RisingRel {S : Type} (exceeds better : S → S → Prop) : Prop :=
  «则» exceeds better

/-- Room beyond: an eligible outcome below another under `ltAt` is exceeded by an eligible outcome. -/
def RoomRel {S : Type} (exceeds ltAt : S → S → Prop) (eligible : S → Prop) : Prop :=
  ∀ o o', eligible o → eligible o' → ltAt o' o → ∃ o'', eligible o'' ∧ exceeds o'' o

/-- `opt` is an optimum among `eligible` under `better`. -/
def OptimumAt {S : Type} (eligible : S → Prop) (better : S → S → Prop) (opt : S) : Prop :=
  eligible opt ∧ ∀ o', eligible o' → ¬ better o' opt

/-- The prior dependence holds: `req ∧ metNow`. -/
def StepMet (req metNow : Prop) : Prop :=
  req ∧ metNow

/-- `below` is downward closed with respect to `¬ ltAt`. -/
def BelowOrder {S : Type} (ltAt : S → S → Prop) (below : S → Prop) : Prop :=
  ∀ x y, ¬ ltAt x y → below x → below y

/-- **Relational part of `Web.optimum_broken_iff`.** Passes Tests 1–8 of `boundary_check.lean`;
Test 9 fails at the model because discharging `BelowOrder` (`o c ≤ opt c → o c < need → opt c < need`)
requires `Nat.lt_of_le_of_lt` / `Nat.ge_of_not_lt`. -/
theorem optimum_broken_iff_form {S : Type} {exceeds better ltAt : S → S → Prop}
    {eligible below : S → Prop} {opt : S} {req metNow : Prop}
    (rising : RisingRel exceeds better) (room : RoomRel exceeds ltAt eligible)
    (optimum : OptimumAt eligible better opt) (stepMet : StepMet req metNow)
    (belowOrder : BelowOrder ltAt below) :
    (req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o :=
  ⟨fun ⟨_, _, hOpt⟩ => ⟨opt, optimum.1, hOpt⟩,
   fun ⟨o, hElig, hBelow⟩ =>
    ⟨stepMet.1, stepMet.2,
     belowOrder o opt (fun hLt =>
       match room opt o optimum.1 hElig hLt with
       | ⟨o'', hElig'', hExc⟩ => optimum.2 o'' hElig'' (rising o'' opt hExc)) hBelow⟩⟩

def falseLtTrue : «际» Bool := fun x y => x = false ∧ y = true
def falseZeroRel : «际» Bool := fun x y => x = false ∧ y = false
def onlyBoolFalse : Bool → Prop := fun x => x = false

theorem optimum_true_fails_below :
    ¬ ((True ∧ True ∧ onlyBoolFalse true) ↔ ∃ o : Bool, everywhere o ∧ onlyBoolFalse o) :=
  fun ⟨_, b⟩ => Bool.noConfusion (b ⟨false, trivial, rfl⟩).2.2

theorem optimum_nowhere_fails :
    ¬ ((True ∧ True ∧ everywhere ()) ↔ ∃ o : Unit, nowhere o ∧ everywhere o) :=
  fun ⟨f, _⟩ => match f ⟨trivial, trivial, trivial⟩ with | ⟨_, no, _⟩ => no

theorem stepMet_false_fails :
    ¬ ((False ∧ True ∧ everywhere ()) ↔ ∃ o : Unit, everywhere o ∧ everywhere o) :=
  fun ⟨_, b⟩ => (b ⟨(), trivial, trivial⟩).1

theorem roomRel_vacuous_none :
    RoomRel (S := Bool) noneRel noneRel everywhere :=
  fun _ _ _ _ no => False.elim no

theorem optimumAt_true_falseZero :
    OptimumAt everywhere falseZeroRel true :=
  ⟨trivial, fun _ _ ⟨_, ht⟩ => Bool.noConfusion ht⟩

theorem optimumAt_true_none :
    OptimumAt everywhere noneRel true :=
  ⟨trivial, fun _ _ no => no⟩

theorem belowOrder_falseLtTrue :
    BelowOrder falseLtTrue onlyBoolFalse :=
  fun x y notLt hx => match x, y, hx with
    | false, false, _ => rfl
    | false, true, _ => False.elim (notLt ⟨rfl, rfl⟩)
    | true, _, hx => Bool.noConfusion hx

theorem optimum_broken_iff_form.needs_rising :
    ¬ ∀ {S : Type} {exceeds better ltAt : S → S → Prop}
        {eligible below : S → Prop} {opt : S} {req metNow : Prop},
      RoomRel exceeds ltAt eligible → OptimumAt eligible better opt →
      StepMet req metNow → BelowOrder ltAt below →
      ((req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o) :=
  fun h => optimum_true_fails_below
    (@h Bool allRel noneRel falseLtTrue everywhere onlyBoolFalse true True True
      (fun _ _ _ _ _ => ⟨false, trivial, trivial⟩) ⟨trivial, fun _ _ no => no⟩ ⟨trivial, trivial⟩
      belowOrder_falseLtTrue)

theorem optimum_broken_iff_form.rising_needed :
    ¬ RisingRel (allRel : «际» Bool) noneRel :=
  fun rising => optimum_true_fails_below
    (optimum_broken_iff_form rising (fun _ _ _ _ _ => ⟨false, trivial, trivial⟩)
      ⟨trivial, fun _ _ no => no⟩ ⟨trivial, trivial⟩ belowOrder_falseLtTrue)

theorem optimum_broken_iff_form.needs_room :
    ¬ ∀ {S : Type} {exceeds better ltAt : S → S → Prop}
        {eligible below : S → Prop} {opt : S} {req metNow : Prop},
      RisingRel exceeds better → OptimumAt eligible better opt →
      StepMet req metNow → BelowOrder ltAt below →
      ((req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o) :=
  fun h => optimum_true_fails_below
    (@h Bool falseZeroRel falseZeroRel falseLtTrue everywhere onlyBoolFalse true True True
      (fun _ _ h => h) optimumAt_true_falseZero ⟨trivial, trivial⟩ belowOrder_falseLtTrue)

theorem optimum_broken_iff_form.room_needed :
    ¬ RoomRel falseZeroRel falseLtTrue everywhere :=
  fun room => optimum_true_fails_below
    (optimum_broken_iff_form (fun _ _ h => h) room optimumAt_true_falseZero ⟨trivial, trivial⟩
      belowOrder_falseLtTrue)

theorem optimum_broken_iff_form.needs_optimum :
    ¬ ∀ {S : Type} {exceeds better ltAt : S → S → Prop}
        {eligible below : S → Prop} {opt : S} {req metNow : Prop},
      RisingRel exceeds better → RoomRel exceeds ltAt eligible →
      StepMet req metNow → BelowOrder ltAt below →
      ((req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o) :=
  fun h => optimum_nowhere_fails
    (@h Unit allRel allRel noneRel nowhere everywhere () True True
      (fun _ _ h => h) (fun _ _ _ _ no => False.elim no) ⟨trivial, trivial⟩ (fun _ _ _ _ => trivial))

theorem optimum_broken_iff_form.optimum_needed :
    ¬ OptimumAt (nowhere : Unit → Prop) allRel () :=
  fun opt => optimum_nowhere_fails
    (optimum_broken_iff_form (fun _ _ h => h) (fun _ _ _ _ no => False.elim no) opt
      ⟨trivial, trivial⟩ (fun _ _ _ _ => trivial))

theorem optimum_broken_iff_form.needs_stepMet :
    ¬ ∀ {S : Type} {exceeds better ltAt : S → S → Prop}
        {eligible below : S → Prop} {opt : S} {req metNow : Prop},
      RisingRel exceeds better → RoomRel exceeds ltAt eligible →
      OptimumAt eligible better opt → BelowOrder ltAt below →
      ((req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o) :=
  fun h => stepMet_false_fails
    (@h Unit noneRel noneRel noneRel everywhere everywhere () False True
      (fun _ _ h => h) (fun _ _ _ _ no => False.elim no) ⟨trivial, fun _ _ no => no⟩
      (fun _ _ _ _ => trivial))

theorem optimum_broken_iff_form.stepMet_needed :
    ¬ StepMet False True :=
  fun sm => stepMet_false_fails
    (optimum_broken_iff_form (better := (noneRel : «际» Unit)) (fun _ _ h => h)
      (fun _ _ _ _ no => False.elim no)
      ⟨trivial, fun _ _ (no : False) => no⟩ sm (fun _ _ _ _ => trivial))

theorem optimum_broken_iff_form.needs_belowOrder :
    ¬ ∀ {S : Type} {exceeds better ltAt : S → S → Prop}
        {eligible below : S → Prop} {opt : S} {req metNow : Prop},
      RisingRel exceeds better → RoomRel exceeds ltAt eligible →
      OptimumAt eligible better opt → StepMet req metNow →
      ((req ∧ metNow ∧ below opt) ↔ ∃ o, eligible o ∧ below o) :=
  fun h => optimum_true_fails_below
    (@h Bool noneRel noneRel noneRel everywhere onlyBoolFalse true True True
      (fun _ _ h => h) roomRel_vacuous_none optimumAt_true_none ⟨trivial, trivial⟩)

theorem optimum_broken_iff_form.belowOrder_needed :
    ¬ BelowOrder noneRel onlyBoolFalse :=
  fun bo => optimum_true_fails_below
    (optimum_broken_iff_form (fun _ _ h => h) roomRel_vacuous_none optimumAt_true_none
      ⟨trivial, trivial⟩ bo)

/-- **`Web.optimum_broken_iff` at its model, its relational part.** Passes Tests 1–8 of
`boundary_check.lean`; Test 9 fails because discharging `BelowOrder` uses `Nat.lt_of_le_of_lt`
and `Nat.ge_of_not_lt`. -/
theorem optimum_broken_iff_at_model : type_of% @Web.optimum_broken_iff := by
  intro F C W ds rest eligible better dep t rising room optimum met c mem
  exact optimum_broken_iff_form
    (S := C → Nat)
    (exceeds := Optimum.Exceeds ds)
    (better := better)
    (ltAt := fun o' o => o' c < o c)
    (eligible := eligible)
    (below := fun o => o c < W.need t (dep c) c)
    (opt := W.level (t + 1))
    (req := W.requires t (dep c) c)
    (metNow := W.need t (dep c) c ≤ W.level t c)
    (fun _ _ h => rising _ _ h)
    (fun o o' hO hO' hLt => room o o' hO hO' c mem hLt)
    optimum
    (met c mem)
    (fun x y notLt hx => Nat.lt_of_le_of_lt (Nat.ge_of_not_lt notLt) hx)

theorem optimum_broken_iff_certified :
    @Web.optimum_broken_iff = @optimum_broken_iff_at_model := rfl

/-! ## 7. Relational part of `Becoming.Flow.Balances.comparison_within_response` (Tests 1–8; Test 9 obstructed by `Nat` balance) -/

/-- `sigAt` covers `outside` (`«则»`). -/
def CoversOutside {T F : Type} (outside sigAt : T → F → Prop) : Prop :=
  «则» (fun p _ : T × F => outside p.1 p.2) (fun p _ => sigAt p.1 p.2)

/-- Outside `outside`, `met₁` and `met₂` agree on every required condition `(t, g, c)`. -/
def SameOrOutside {T F C : Type} (req met₁ met₂ : T → F → C → Prop) (outside : T → F → Prop) : Prop :=
  (∀ t g c, req t g c → met₂ t g c → met₁ t g c ∨ outside t g) ∧
    (∀ t g c, req t g c → met₁ t g c → met₂ t g c ∨ outside t g)

/-- **Relational part of `Flow.Balances.comparison_within_response`.** Where `sigAt` covers
`outside` and the two satisfaction predicates agree on every required condition outside `outside`,
retaining is inclusion and non-adding is non-exceeding in both directions. Passes Tests 1–8 of
`boundary_check.lean`; Test 9 fails at the model because meeting `SameOrOutside` requires `Nat`
conservation reasoning (`not_differs_beyond_response`, `balances.differs_before`, `Nat.decEq`). -/
theorem comparison_within_response_form {T F C : Type}
    {req met₁ met₂ : T → F → C → Prop} {outside sigAt : T → F → Prop}
    (covers : CoversOutside outside sigAt)
    (agrees : SameOrOutside req met₁ met₂ outside) :
    ((∀ t f, sigAt t f → (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c) ↔
        (∀ t f, (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c)) ∧
      ((∀ t f, sigAt t f → (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c) ↔
        (∀ t f, (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c)) ∧
      ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c) ↔
        (¬ ∃ t f, (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c)) ∧
      ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c) ↔
        (¬ ∃ t f, (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c)) :=
  ⟨⟨fun retains t f a₂ c hreq => match agrees.1 t f c hreq (a₂ c hreq) with
      | .inl m₁ => m₁
      | .inr out => retains t f (covers (t, f) (t, f) out) a₂ c hreq,
    fun inc t f _ a₂ => inc t f a₂⟩,
   ⟨fun retains t f a₁ c hreq => match agrees.2 t f c hreq (a₁ c hreq) with
      | .inl m₂ => m₂
      | .inr out => retains t f (covers (t, f) (t, f) out) a₁ c hreq,
    fun inc t f _ a₁ => inc t f a₁⟩,
   ⟨fun no ⟨t, f, a₁, na₂⟩ => na₂ fun c hreq => match agrees.2 t f c hreq (a₁ c hreq) with
      | .inl m₂ => m₂
      | .inr out => False.elim (no ⟨t, f, covers (t, f) (t, f) out, a₁, na₂⟩),
    fun no ⟨t, f, _, a₁, na₂⟩ => no ⟨t, f, a₁, na₂⟩⟩,
   ⟨fun no ⟨t, f, a₂, na₁⟩ => na₁ fun c hreq => match agrees.1 t f c hreq (a₂ c hreq) with
      | .inl m₁ => m₁
      | .inr out => False.elim (no ⟨t, f, covers (t, f) (t, f) out, a₂, na₁⟩),
    fun no ⟨t, f, _, a₂, na₁⟩ => no ⟨t, f, a₂, na₁⟩⟩⟩

def reqAll : Unit → Unit → Unit → Prop := fun _ _ _ => True
def metFalse : Unit → Unit → Unit → Prop := fun _ _ _ => False
def metTrue : Unit → Unit → Unit → Prop := fun _ _ _ => True

theorem comparison_fails_false_true :
    ¬ (((∀ _t _f : Unit, (fun _ _ => False) () () →
            (∀ c : Unit, reqAll () () c → metTrue () () c) → ∀ c : Unit, reqAll () () c → metFalse () () c) ↔
          (∀ _t _f : Unit, (∀ c : Unit, reqAll () () c → metTrue () () c) →
            ∀ c : Unit, reqAll () () c → metFalse () () c)) ∧
        ((∀ _t _f : Unit, (fun _ _ => False) () () →
            (∀ c : Unit, reqAll () () c → metFalse () () c) → ∀ c : Unit, reqAll () () c → metTrue () () c) ↔
          (∀ _t _f : Unit, (∀ c : Unit, reqAll () () c → metFalse () () c) →
            ∀ c : Unit, reqAll () () c → metTrue () () c)) ∧
        ((¬ ∃ _t _f : Unit, (fun _ _ => False) () () ∧
            (∀ c : Unit, reqAll () () c → metFalse () () c) ∧
            ¬ ∀ c : Unit, reqAll () () c → metTrue () () c) ↔
          (¬ ∃ _t _f : Unit, (∀ c : Unit, reqAll () () c → metFalse () () c) ∧
            ¬ ∀ c : Unit, reqAll () () c → metTrue () () c)) ∧
        ((¬ ∃ _t _f : Unit, (fun _ _ => False) () () ∧
            (∀ c : Unit, reqAll () () c → metTrue () () c) ∧
            ¬ ∀ c : Unit, reqAll () () c → metFalse () () c) ↔
          (¬ ∃ _t _f : Unit, (∀ c : Unit, reqAll () () c → metTrue () () c) ∧
            ¬ ∀ c : Unit, reqAll () () c → metFalse () () c))) :=
  fun h => h.1.mp (fun _ _ no _ _ _ => False.elim no) () () (fun _ _ => trivial) () trivial

theorem sameOrOutside_true :
    SameOrOutside reqAll metFalse metTrue (fun _ _ : Unit => True) :=
  ⟨fun _ _ _ _ _ => .inr trivial, fun _ _ _ _ h => False.elim h⟩

theorem coversOutside_vacuous :
    CoversOutside (T := Unit) (F := Unit) (fun _ _ => False) (fun _ _ => False) :=
  fun _ _ h => h

theorem comparison_within_response_form.needs_covers :
    ¬ ∀ {T F C : Type} {req met₁ met₂ : T → F → C → Prop} {outside sigAt : T → F → Prop},
      SameOrOutside req met₁ met₂ outside →
      (((∀ t f, sigAt t f → (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c) ↔
          (∀ t f, (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c)) ∧
        ((∀ t f, sigAt t f → (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c) ↔
          (∀ t f, (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c)) ∧
        ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c) ↔
          (¬ ∃ t f, (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c)) ∧
        ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c) ↔
          (¬ ∃ t f, (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c))) :=
  fun h => comparison_fails_false_true
    (@h Unit Unit Unit reqAll metFalse metTrue (fun _ _ => True) (fun _ _ => False) sameOrOutside_true)

theorem comparison_within_response_form.covers_needed :
    ¬ CoversOutside (fun _ _ : Unit => True) (fun _ _ : Unit => False) :=
  fun covers => comparison_fails_false_true
    (comparison_within_response_form (req := reqAll) (met₁ := metFalse) (met₂ := metTrue)
      covers sameOrOutside_true)

theorem comparison_within_response_form.needs_agrees :
    ¬ ∀ {T F C : Type} {req met₁ met₂ : T → F → C → Prop} {outside sigAt : T → F → Prop},
      CoversOutside outside sigAt →
      (((∀ t f, sigAt t f → (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c) ↔
          (∀ t f, (∀ c, req t f c → met₂ t f c) → ∀ c, req t f c → met₁ t f c)) ∧
        ((∀ t f, sigAt t f → (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c) ↔
          (∀ t f, (∀ c, req t f c → met₁ t f c) → ∀ c, req t f c → met₂ t f c)) ∧
        ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c) ↔
          (¬ ∃ t f, (∀ c, req t f c → met₁ t f c) ∧ ¬ ∀ c, req t f c → met₂ t f c)) ∧
        ((¬ ∃ t f, sigAt t f ∧ (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c) ↔
          (¬ ∃ t f, (∀ c, req t f c → met₂ t f c) ∧ ¬ ∀ c, req t f c → met₁ t f c))) :=
  fun h => comparison_fails_false_true
    (@h Unit Unit Unit reqAll metFalse metTrue (fun _ _ => False) (fun _ _ => False) coversOutside_vacuous)

theorem comparison_within_response_form.agrees_needed :
    ¬ SameOrOutside reqAll metFalse metTrue (fun _ _ : Unit => False) :=
  fun agrees => comparison_fails_false_true
    (comparison_within_response_form coversOutside_vacuous agrees)

/-- **`Flow.Balances.comparison_within_response` at its model, its relational part.** Passes Tests 1–8
of `boundary_check.lean`; Test 9 fails because meeting `SameOrOutside` uses `Nat` balance
conservation (`not_differs_beyond_response`, `balances.differs_before`, `Nat.decEq`). -/
theorem comparison_within_response_at_model :
    type_of% @Flow.Balances.comparison_within_response := by
  intro F C L L' W W' obs part Pos balances balances' present start responds sig p covers
  exact comparison_within_response_form
    (T := Nat) (F := F) (C := C)
    (req := W.requires)
    (met₁ := fun t f c => W.need t f c ≤ W.level t c)
    (met₂ := fun t f c => W.need t f c ≤ W'.level t c)
    (outside := fun _ g => ¬ ¬ L.WithinResponse L' W obs part g)
    (sigAt := sig p)
    (fun q _ h => covers q.1 q.2 h)
    ⟨fun t g c requires hMet₂ =>
      match Nat.decEq (W.level t c) (W'.level t c) with
      | .isTrue same => .inl (Nat.le_trans hMet₂ (Nat.le_of_eq same.symm))
      | .isFalse differs => .inr fun beyond =>
          match balances.differs_before balances' start t differs with
          | ⟨s, before, exchanges⟩ =>
            Flow.not_differs_beyond_response
              (fun s _ c _ _ => balances.on [c] s)
              (fun s _ c _ _ => balances'.on [c] s)
              present (fun _ _ c _ => start c) responds beyond ⟨c, s, requires, before, exchanges⟩,
     fun t g c requires hMet₁ =>
      match Nat.decEq (W.level t c) (W'.level t c) with
      | .isTrue same => .inl (Nat.le_trans hMet₁ (Nat.le_of_eq same))
      | .isFalse differs => .inr fun beyond =>
          match balances.differs_before balances' start t differs with
          | ⟨s, before, exchanges⟩ =>
            Flow.not_differs_beyond_response
              (fun s _ c _ _ => balances.on [c] s)
              (fun s _ c _ _ => balances'.on [c] s)
              present (fun _ _ c _ => start c) responds beyond ⟨c, s, requires, before, exchanges⟩⟩

theorem comparison_within_response_certified :
    @Flow.Balances.comparison_within_response = @comparison_within_response_at_model := rfl

end BoundariesAndCensus

end RootForms

end Becoming
