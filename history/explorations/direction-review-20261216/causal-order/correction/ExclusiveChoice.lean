import LocalFeedback

/-!
# ExclusiveChoice: Irrevocable Mutually Exclusive Commitments

This module specializes reactive control (`ReactiveControl`) and local anonymous feedback
(`LocalFeedback`) to mutually exclusive substantive commitments `act : E → Prop`:
- `Exclusive H act` states that at most one `act` event occurs in any reachable history.
- All non-`act` events are both `free` and `optional`: the environment may alter conditions
  arbitrarily before commitment without being forced to deliver any particular arrival.
- `choiceTask H act good` requires never admitting a bad `act` event and, whenever at least
  one good `act` event is currently offered, admitting at least one offered `act` event.
- `choice_iff` reduces `Reacts` for `choiceTask` to the static selection condition `Selects`.
- `possible_choice_iff` and `feedback_choice_iff` characterize observational and local-feedback
  realizability by `PossibleChoice`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S} {H : Presentation D E}

/-- At most one event satisfying `act` can occur in any single history of `H`. -/
def Exclusive (H : Presentation D E) (act : E → Prop) : Prop :=
  ∀ x e f, act e → act f → H.seen x e → H.seen x f → e = f

/-- Event `e` is a substantive choice currently available at state `x`. -/
def Offer (H : Presentation D E) (act : E → Prop) (x : S) (e : E) : Prop :=
  act e ∧ Available H e x

/-- Reactive mandate for mutually exclusive choice: non-`act` events are free and optional,
service is needed whenever a good `act` is offered, and only good `act` events are allowed. -/
def choiceTask (H : Presentation D E) (act : E → Prop) (good : S → E → Prop) : Mandate S E where
  free := fun e => ¬ act e
  optional := fun e => ¬ act e
  external := fun _ h => h
  need := fun x => ∃ e, Offer H act x e ∧ good x e
  allow := fun x e _ => act e → good x e

/-- Selection criterion for `b`: every offered `act` admitted by `b` is good, and whenever
some offered `act` is good, `b` admits at least one offered `act`. -/
def Selects (H : Presentation D E) (act : E → Prop) (good b : S → E → Prop) : Prop :=
  (∀ x e, Offer H act x e → b x e → good x e) ∧
  ∀ x, (∃ e, Offer H act x e ∧ good x e) → ∃ e, Offer H act x e ∧ b x e

/-- Observational realizability of exclusive choice: whenever a good `act` is offered at `x`,
some offered `act` at `x` has an observation shared only by good offers. -/
def PossibleChoice (H : Presentation D E) (obs : S → E → O) (act : E → Prop)
    (good : S → E → Prop) : Prop :=
  ∀ x, (∃ e, Offer H act x e ∧ good x e) →
    ∃ e, Offer H act x e ∧ ∀ y f, Offer H act y f → obs y f = obs x e → good y f

variable {act : E → Prop} {b good : S → E → Prop} {x y : S} {e : E}

/-- Under `Exclusive H act`, any state offering an `act` event contains no prior `act` event. -/
theorem Offer.empty (ex : Exclusive H act) (o : Offer H act x e) :
    ∀ d, H.seen x d → ¬act d := by
  rcases o with ⟨he, y, hstep, hnxe, hye⟩
  intro d hxd hd
  have hyd : H.seen y d := (H.seen_step_iff hstep hnxe hye d).mpr (Or.inl hxd)
  exact hnxe (ex y d e hd he hyd hye ▸ hxd)

/-- Any state containing no `act` events is reachable under any gate that permits all non-`act` events. -/
theorem reach_of_no_act (free : ∀ z d, ¬act d → b z d)
    (hx : ∀ d, H.seen x d → ¬act d) : (gated H b).Reach D.root x := by
  revert hx
  induction H.laws.rooted x with
  | refl =>
    intro _
    exact Reach.refl D.root
  | tail _ hstep ih =>
    intro hv
    rcases (H.step_iff _ _).mp hstep with ⟨d, hnud, hseen⟩
    have hvd := (hseen d).mpr (Or.inr rfl)
    exact Reach.tail
      (ih fun c huc => hv c ((hseen c).mpr (Or.inl huc)))
      ⟨d, ⟨hstep, hnud, hvd⟩, free _ d (hv d hvd)⟩

/-- Under `Exclusive H act`, every state offering an `act` event is reachable whenever all
non-`act` events are admitted. -/
theorem Offer.reachable (ex : Exclusive H act) (o : Offer H act x e)
    (free : ∀ z d, ¬act d → b z d) : (gated H b).Reach D.root x :=
  reach_of_no_act free (Offer.empty ex o)

/-- For mutually exclusive choices, reactive control of `choiceTask` is equivalent to `Selects`. -/
theorem choice_iff (ex : Exclusive H act) (free : ∀ z d, ¬act d → b z d) :
    Reacts H (choiceTask H act good) b ↔ Selects H act good b := by
  constructor
  · intro r
    refine ⟨?_, ?_⟩
    · intro x e ho hb
      rcases ho.2 with ⟨y, hadd⟩
      exact r.safe x (Offer.reachable ex ho free) e y hadd hb ho.1
    · intro x hn
      rcases hn with ⟨e₀, ho₀, hg₀⟩
      rcases r.move (Offer.reachable ex ho₀ free) ⟨e₀, ho₀, hg₀⟩ with ⟨e, y, hadd, hno, hb⟩
      exact ⟨e, ⟨Classical.byContradiction hno, y, hadd⟩, hb⟩
  · intro hs
    refine ⟨?_, ?_⟩
    · intro x _ e y hadd hb he
      exact hs.1 x e ⟨he, y, hadd⟩ hb
    · intro x _
      by_cases hn : (choiceTask H act good).need x
      · rcases hs.2 x hn with ⟨e, ⟨he, y, hadd⟩, hb⟩
        refine Sure.more ⟨y, e, hadd, hb, fun hna => hna he⟩ fun t ht => ?_
        rcases ht with ⟨d, hadd', _, hno'⟩
        have hd : act d := Classical.byContradiction hno'
        apply Sure.hit
        rintro ⟨f, hof, _⟩
        exact Offer.empty ex hof d hadd'.2.2 hd
      · exact Sure.hit hn

/-- Existence of an observation-respecting reactive controller for `choiceTask` coincides with
`PossibleChoice`. -/
theorem possible_choice_iff (obs : S → E → O) (good : S → E → Prop) (ex : Exclusive H act) :
    (∃ c, Reads obs (fun e => ¬act e) c ∧ Reacts H (choiceTask H act good) c) ↔
      PossibleChoice H obs act good := by
  constructor
  · rintro ⟨c, ⟨rule, hrule⟩, hr⟩
    have hfree : ∀ z d, ¬act d → c z d := fun z d hnd => (hrule z d).mpr (Or.inl hnd)
    have hs : Selects H act good c := (choice_iff ex hfree).mp hr
    intro x hn
    rcases hs.2 x hn with ⟨e, hoe, hce⟩
    have hro : rule (obs x e) := ((hrule x e).mp hce).resolve_left fun hna => hna hoe.1
    refine ⟨e, hoe, fun y f hof hobs => hs.1 y f hof ((hrule y f).mpr (Or.inr ?_))⟩
    rw [hobs]
    exact hro
  · intro hp
    let rule : O → Prop := fun o => ∀ y f, Offer H act y f → obs y f = o → good y f
    let c : S → E → Prop := fun z d => ¬act d ∨ rule (obs z d)
    have hfree : ∀ z d, ¬act d → c z d := fun _ _ hnd => Or.inl hnd
    refine ⟨c, ⟨rule, fun _ _ => Iff.rfl⟩, (choice_iff ex hfree).mpr ⟨?_, ?_⟩⟩
    · intro x e hoe hce
      rcases hce with hna | hro
      · exact False.elim (hna hoe.1)
      · exact hro x e hoe rfl
    · intro x hn
      rcases hp x hn with ⟨e, hoe, hsafe⟩
      exact ⟨e, hoe, Or.inr hsafe⟩

/-- Existence of an anonymous local-feedback controller for `choiceTask` coincides with
`PossibleChoice` under `observation I C`. -/
theorem feedback_choice_iff (I : Feed H) (C : E → E → Prop) (good : S → E → Prop)
    (ex : Exclusive H act) :
    (∃ c, Feedback I C (fun e => ¬act e) c ∧ Reacts H (choiceTask H act good) c) ↔
      PossibleChoice H (observation I C) act good := by
  rw [← possible_choice_iff (observation I C) good ex]
  constructor
  · rintro ⟨c, hc, hr⟩
    exact ⟨c, feedback_iff.mp hc, hr⟩
  · rintro ⟨c, hc, hr⟩
    exact ⟨c, feedback_iff.mpr hc, hr⟩

end Intrinsic.Repair
