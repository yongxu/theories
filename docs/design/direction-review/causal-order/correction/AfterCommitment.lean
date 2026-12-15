import Aftercare
import FirstResponse

/-!
# AfterCommitment: Post-Commitment Recovery under Joint Aftercare

Once an exclusive substantive commitment `act c` has occurred (`H.seen x c`), no further `act`
event can be offered along any continuation (`Offer.empty ex`). Consequently, under a joint
local-feedback aftercare controller (`Joint I C act repair good fixed gate`), every active step
taken after commitment must be a `repair` event (`remedies H repair gate`).

When an admitted step `AddsOne H e x y` unsettles an already-committed state (`Settled` holds at
`x` and fails at `y`), `Joint.restore` exhibits an actually reachable post-commitment recovery:
- a first admitted `repair` step `AddsOne H d y z` (`gate y d`),
- followed by a finite `remedies H repair gate` path from `z` to a state `t` where `Settled` holds
  again (without assuming single-step effectiveness or guaranteed delivery of new signals),
- and either `e` immediately causally unlocks `d`, or `d` was already available at `x` yet closed
  there (`¬gate x d`) and `e` delivers a `Fresh` signal to `d` along `C`.

Scope note: the finite `remedies` path from `z` to `t` relies on the `active` progress semantics
(no further optional external arrivals during the recovery phase); it does not assume that recovery
locates the root cause, that a single repair suffices, or that the external `Settled` criterion is
passed into the controller.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Subsystem retaining only admitted `repair` steps of `gate`. -/
def remedies (H : Presentation D E) (repair : E → Prop) (gate : S → E → Prop) : System S :=
  gated H (fun x d => gate x d ∧ repair d)

variable {H : Presentation D E} {I : Feed H} {C : E → E → Prop}
  {act repair : E → Prop} {good fixed gate : S → E → Prop}

/-- Every `remedies` path is both a `gated H gate` path and an underlying `D` path. -/
theorem remedies_reach {x y : S} (p : (remedies H repair gate).Reach x y) :
    (gated H gate).Reach x y ∧ D.Reach x y := by
  induction p with
  | refl => exact ⟨Reach.refl x, Reach.refl x⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨d, hadd, hgd, _⟩
    exact ⟨Reach.tail ih.1 ⟨d, hadd, hgd⟩, Reach.tail ih.2 hadd.1⟩

/-- Once an exclusive `act c` is already seen, every active step under `aftercare` is a `repair`
step, so any finite `active` path lies in `remedies H repair gate` and preserves `H.seen _ c`. -/
private theorem active_to_remedies (ex : Exclusive H act) {c : E} (chosen : act c)
    {u v : S} (h : (active H (aftercare H act repair good fixed) gate).Reach u v)
    (huc : H.seen u c) :
    (remedies H repair gate).Reach u v ∧ H.seen v c := by
  induction h with
  | refl => exact ⟨Reach.refl u, huc⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨f, hadd, hgf, hno⟩
    have hrf : repair f := by
      have hact_or_rep : act f ∨ repair f := Classical.byContradiction hno
      rcases hact_or_rep with haf | hrf
      · exact False.elim (Offer.empty ex ⟨haf, _, hadd⟩ c ih.2 chosen)
      · exact hrf
    exact ⟨Reach.tail ih.1 ⟨f, hadd, hgf, hrf⟩, (hadd.seen c).mpr (Or.inl ih.2)⟩

/-- After an exclusive commitment `act c` is recorded at a reachable `Settled` state `x`, if an
admitted step `AddsOne H e x y` breaks `Settled`, then the same joint controller admits a first
`repair` step `d` from `y` to `z` followed by a finite `remedies` path to a `Settled` state `t`.
Moreover, either `e` immediately causally unlocks `d`, or `d` was already available at `x` with
`¬gate x d` and `e` delivers a `Fresh` signal to `d` along `C`. -/
theorem Joint.restore (run : Joint I C act repair good fixed gate) (ex : Exclusive H act)
    {x y : S} {c e : E} (hx : (gated H gate).Reach D.root x) (chosen : act c) (recorded : H.seen x c)
    (step : AddsOne H e x y) (pass : gate x e)
    (before : Settled H act good fixed x) (bad : ¬Settled H act good fixed y) :
    ∃ d z t, repair d ∧ AddsOne H d y z ∧ gate y d ∧ (remedies H repair gate).Reach z t ∧
      Settled H act good fixed t ∧
      ((immediate H).input e d ∨ (Available H d x ∧ ¬gate x d ∧ Fresh I C x d e)) := by
  rcases run with ⟨hfb, hreact⟩
  have hy : (gated H gate).Reach D.root y := Reach.tail hx ⟨e, step, pass⟩
  have hyc : H.seen y c := (step.seen c).mpr (Or.inl recorded)
  have hneed : (aftercare H act repair good fixed).need y := Or.inr bad
  rcases hreact.move hy hneed with ⟨d, z, hdz, hno, hgd⟩
  have hd : repair d := by
    have hact_or_rep : act d ∨ repair d := Classical.byContradiction hno
    rcases hact_or_rep with had | hd
    · exact False.elim (Offer.empty ex ⟨had, z, hdz⟩ c hyc chosen)
    · exact hd
  have hz : (gated H gate).Reach D.root z := Reach.tail hy ⟨d, hdz, hgd⟩
  have hzc : H.seen z c := (hdz.seen c).mpr (Or.inl hyc)
  rcases Sure.reaches (hreact.progress z hz) with ⟨t, hnotneed, hactive⟩
  have ht : Settled H act good fixed t :=
    Classical.byContradiction fun hns => hnotneed (Or.inr hns)
  have hrem : (remedies H repair gate).Reach z t :=
    (active_to_remedies ex chosen hactive hzc).1
  refine ⟨d, z, t, hd, hdz, hgd, hrem, ht, ?_⟩
  by_cases hav : Available H d x
  · have hng : ¬gate x d := by
      intro hgx
      rcases hav with ⟨w, hdw⟩
      exact (hreact.safe x hx d w hdw hgx).2 hd before
    have hfresh : Fresh I C x d e :=
      switch_requires hfb step fun hiff => hng (hiff.mpr hgd)
    exact Or.inr ⟨hav, hng, hfresh⟩
  · exact Or.inl ((new_offer_iff step ⟨z, hdz⟩).mp hav)

end Intrinsic.Repair
