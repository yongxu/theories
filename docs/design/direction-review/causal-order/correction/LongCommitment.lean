import ExclusiveChoice

/-!
# LongCommitment: Enduring Mutually Exclusive Commitments under Local Feedback

Once an irrevocable mutually exclusive commitment (`Exclusive H act`) occurs, no further `act`
event can occur in any physical continuation, so every post-commitment physical future remains
reachable under any gate admitting all non-`act` events (`after_choice`).

Taking an externally supplied evaluation predicate `good : S → E → Prop` as given (without
deriving values from the order or assuming that a `good` offer exists):
- `Sound` requires every admitted available `act` event on a reachable state to be `good` at
  commitment time, while `Honored` requires every already-seen `act` event to remain `good`
  across all reachable continuations.
- `durable_iff` equates `Sound ∧ Honored` with admitting only `Lasting` offers—those that are
  `good` when offered and stay `good` throughout every physical future after their step.
- `secure` is the largest local-feedback gate satisfying `Sound ∧ Honored`: it admits every
  non-`act` event and any event whose canonical observation `observation I C` is shared only by
  `Lasting` offers (`secure_feedback`, `secure_safe`, `durable_le_secure`).
- `secure_choice_iff` characterizes when some local-feedback controller achieves both immediate
  reactive choice (`Reacts H (choiceTask H act good)`) and enduring approval (`Honored`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Every available `act` event admitted by `gate` at a reachable state is `good` at that state. -/
def Sound (H : Presentation D E) (act : E → Prop) (good gate : S → E → Prop) : Prop :=
  ∀ x, (gated H gate).Reach D.root x → ∀ d, act d → Available H d x → gate x d → good x d

/-- Every `act` event already seen at a reachable state remains `good` at that state. -/
def Honored (H : Presentation D E) (act : E → Prop) (good gate : S → E → Prop) : Prop :=
  ∀ x, (gated H gate).Reach D.root x → ∀ d, act d → H.seen x d → good x d

/-- Event `d` is `good` at `x` and remains `good` at every physical continuation after a `d`-step
from `x`. -/
def Lasting (H : Presentation D E) (good : S → E → Prop) (x : S) (d : E) : Prop :=
  good x d ∧ ∀ y, AddsOne H d x y → ∀ z, D.Reach y z → good z d

variable {H : Presentation D E} {act : E → Prop} {good gate : S → E → Prop}
    {d : E} {x y : S}

/-- Once an exclusive `act` event `d` has occurred, every physical continuation is reachable under
any gate that admits all non-`act` events. -/
theorem after_choice (ex : Exclusive H act) (free : ∀ z c, ¬act c → gate z c)
    (hd : act d) (hx : H.seen x d) (hxy : D.Reach x y) : (gated H gate).Reach x y := by
  induction hxy with
  | refl => exact Reach.refl x
  | tail hxu hstep ih =>
    rcases (H.step_iff _ _).mp hstep with ⟨c, hnuc, hseen⟩
    have hvc := (hseen c).mpr (Or.inr rfl)
    have hnc : ¬act c := fun hc => by
      have hud := (H.reach_iff _ _).mp hxu d hx
      have hvd := (hseen d).mpr (Or.inl hud)
      exact hnuc (ex _ d c hd hc hvd hvc ▸ hud)
    exact Reach.tail ih ⟨c, ⟨hstep, hnuc, hvc⟩, free _ c hnc⟩

/-- Any event seen at a reachable state under `gated H gate` entered through an admitted step
followed by a physical continuation to that state. -/
private theorem first_step_of_seen
    (hx : (gated H gate).Reach D.root x) (hxd : H.seen x d) :
    ∃ u v, AddsOne H d u v ∧ gate u d ∧ D.Reach v x := by
  revert hxd
  induction hx with
  | refl =>
    intro hxd
    exact False.elim (H.empty d hxd)
  | tail _ hstep ih =>
    intro hxd
    rcases hstep with ⟨e, hadd, hge⟩
    rcases (hadd.seen d).mp hxd with hseen | rfl
    · rcases ih hseen with ⟨u, v, hduv, hgu, hvprev⟩
      exact ⟨u, v, hduv, hgu, Reach.tail hvprev hadd.1⟩
    · exact ⟨_, _, hadd, hge, Reach.refl _⟩

/-- Under `Exclusive H act` and free non-`act` events, `Sound ∧ Honored` holds iff every admitted
offer is `Lasting`. -/
theorem durable_iff (ex : Exclusive H act) (free : ∀ z c, ¬act c → gate z c) :
    Sound H act good gate ∧ Honored H act good gate ↔
      ∀ x d, Offer H act x d → gate x d → Lasting H good x d := by
  constructor
  · rintro ⟨hsound, hhon⟩ x d ho hg
    have hx : (gated H gate).Reach D.root x := Offer.reachable ex ho free
    refine ⟨hsound x hx d ho.1 ho.2 hg, fun y hadd z hyz => ?_⟩
    have hy : (gated H gate).Reach D.root y := Reach.tail hx ⟨d, hadd, hg⟩
    have hz : (gated H gate).Reach D.root z :=
      hy.trans (after_choice ex free ho.1 hadd.2.2 hyz)
    exact hhon z hz d ho.1 ((H.reach_iff y z).mp hyz d hadd.2.2)
  · intro hlast
    refine ⟨fun x _ d hd hav hg => (hlast x d ⟨hd, hav⟩ hg).1, fun x hx d hd hxd => ?_⟩
    rcases first_step_of_seen hx hxd with ⟨u, v, hduv, hgu, hvx⟩
    exact (hlast u d ⟨hd, v, hduv⟩ hgu).2 v hduv x hvx

variable {I : Feed H} {C : E → E → Prop}

/-- Maximum local-feedback gate permitting non-`act` events and those events whose canonical
observation occurs only on `Lasting` offers. -/
def secure (I : Feed H) (C : E → E → Prop) (act : E → Prop) (good : S → E → Prop)
    (x : S) (d : E) : Prop :=
  ¬act d ∨ ∀ y f, Offer H act y f → observation I C y f = observation I C x d →
      Lasting H good y f

/-- `secure` is realizable by anonymous local feedback over `(I, C)`. -/
theorem secure_feedback (I : Feed H) (C : E → E → Prop) (act : E → Prop) (good : S → E → Prop) :
    Feedback I C (fun d => ¬act d) (secure I C act good) :=
  feedback_iff.mpr
    ⟨fun o => ∀ y f, Offer H act y f → observation I C y f = o → Lasting H good y f,
     fun _ _ => Iff.rfl⟩

/-- Under `Exclusive H act`, `secure` is both `Sound` and `Honored`. -/
theorem secure_safe (I : Feed H) (C : E → E → Prop) (good : S → E → Prop)
    (ex : Exclusive H act) :
    Sound H act good (secure I C act good) ∧ Honored H act good (secure I C act good) := by
  have hfree : ∀ z c, ¬act c → secure I C act good z c := fun _ _ hna => Or.inl hna
  refine (durable_iff ex hfree).mpr fun x d ho hs => ?_
  rcases hs with hna | hobs
  · exact False.elim (hna ho.1)
  · exact hobs x d ho rfl

/-- Every local-feedback gate that is both `Sound` and `Honored` is pointwise bounded by `secure`. -/
theorem durable_le_secure (ex : Exclusive H act)
    (fb : Feedback I C (fun d => ¬act d) gate)
    (safe : Sound H act good gate) (long : Honored H act good gate) :
    ∀ x d, gate x d → secure I C act good x d := by
  rcases feedback_iff.mp fb with ⟨rule, hrule⟩
  have hfree : ∀ z c, ¬act c → gate z c := fun z c hnc => (hrule z c).mpr (Or.inl hnc)
  have hlast : ∀ y f, Offer H act y f → gate y f → Lasting H good y f :=
    (durable_iff ex hfree).mp ⟨safe, long⟩
  intro x d hg
  rcases (hrule x d).mp hg with hna | hro
  · exact Or.inl hna
  · refine Or.inr fun y f hof hobs => hlast y f hof ((hrule y f).mpr (Or.inr ?_))
    rw [hobs]
    exact hro

/-- Exact criterion for simultaneous local-feedback reactive choice and enduring approval:
whenever a state offers at least one `good` choice, it must offer at least one `secure` choice. -/
theorem secure_choice_iff (I : Feed H) (C : E → E → Prop) (good : S → E → Prop)
    (ex : Exclusive H act) :
    (∃ b, Feedback I C (fun d => ¬act d) b ∧ Reacts H (choiceTask H act good) b ∧
      Honored H act good b) ↔
    ∀ x, (∃ d, Offer H act x d ∧ good x d) →
      ∃ d, Offer H act x d ∧ secure I C act good x d := by
  constructor
  · rintro ⟨b, hfb, hreact, hhon⟩ x hn
    have hfree : ∀ z c, ¬act c → b z c := by
      rcases feedback_iff.mp hfb with ⟨_, hrule⟩
      exact fun z c hnc => (hrule z c).mpr (Or.inl hnc)
    have hsel : Selects H act good b := (choice_iff ex hfree).mp hreact
    have hsound : Sound H act good b := fun z _ d hd hav hb => hsel.1 z d ⟨hd, hav⟩ hb
    have hle : ∀ z d, b z d → secure I C act good z d := durable_le_secure ex hfb hsound hhon
    rcases hsel.2 x hn with ⟨d, hod, hbd⟩
    exact ⟨d, hod, hle x d hbd⟩
  · intro h
    have hfree : ∀ z c, ¬act c → secure I C act good z c := fun _ _ hna => Or.inl hna
    have hsafe := secure_safe I C good ex
    refine ⟨secure I C act good, secure_feedback I C act good,
      (choice_iff ex hfree).mpr ⟨?_, h⟩, hsafe.2⟩
    intro x d hod hs
    exact hsafe.1 x (Offer.reachable ex hod hfree) d hod.1 hod.2 hs

end Intrinsic.Repair
