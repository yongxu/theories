import PledgeGoals

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I M V : Type u} {D : System S} {A B : Type} {H : Presentation D I} {C : A → I → Prop}
  {supply : B → Cut H C → Node I A → Prop} {route : Node I A → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- Under `complete`, once a committed cut `(committed H C x a, v)` is reachable, pledge `a` must
already cover every historical event seen at `x`. -/
theorem after_claim
    (ok : Serves (model H C) (complete H C) supply route step init pick)
    {x : S} {a : A} {v : V}
    (reach : AtCut (model H C) supply route step init pick (committed H C x a) v) :
    Covers H C a x := by
  have hprog := ok.progress (committed H C x a, v) reach
  cases hprog with
  | hit hnot =>
    exact False.elim (hnot fun _ h => h)
  | more hstep _ =>
    rcases hstep with ⟨w, d, hadd, _, hno, _⟩
    cases d with
    | past _ =>
      exact False.elim (hno trivial)
    | claim _ =>
      exact False.elim (claim_requires hadd a rfl)
    | deliver b =>
      have hba : b = a := deliver_requires hadd
      subst hba
      exact delivery_iff.mp ⟨w.1, hadd⟩

/-- Under `complete`, reachability of a committed cut at `x` extends along any `D.Reach x y` path
to a reachable committed cut for the same pledge `a` at `y`. -/
theorem still_possible
    (ok : Serves (model H C) (complete H C) supply route step init pick)
    {x y : S} {a : A} {v : V}
    (reach : AtCut (model H C) supply route step init pick (committed H C x a) v)
    (hxy : D.Reach x y) :
    ∃ w, AtCut (model H C) supply route step init pick (committed H C y a) w := by
  induction hxy with
  | refl =>
    exact ⟨v, reach⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    rcases (H.step_iff _ _).mp hstep with ⟨g, hnot, hseen⟩
    have haddH : AddsOne H g _ _ := ⟨hstep, hnot, (hseen g).mpr (Or.inr rfl)⟩
    have hadd := lift_committed C a haddH
    have hsup := ok.free (_, w) hw (.past g) ⟨_, hadd⟩ trivial
    exact ⟨pushAt route step (.past g) w, Reach.tail hw (Or.inl ⟨.past g, hadd, hsup, rfl⟩)⟩

/-- Serving `complete` forces a single pledge `a` to cover every historical event in `I`, even with
unrestricted observation on the supply side. -/
theorem promised_everywhere
    (ok : Serves (model H C) (complete H C) supply route step init pick) : Uniform C := by
  have hroot : (driven (model H C) supply route step init pick).Reach
      ((world H C).root, init) ((world H C).root, init) :=
    Reach.refl _
  have hprog := ok.progress ((world H C).root, init) hroot
  cases hprog with
  | hit hnot =>
    exact False.elim (hnot fun _ h => h)
  | more hstep _ =>
    rcases hstep with ⟨w, d, hadd, hsup, hno, _⟩
    cases d with
    | past _ =>
      exact False.elim (hno trivial)
    | deliver _ =>
      exact False.elim (deliver_requires hadd)
    | claim a =>
      have hmid : AtCut (model H C) supply route step init pick w.1
          (pushAt route step (.claim a) init) :=
        Reach.tail hroot (Or.inl ⟨.claim a, hadd, hsup, rfl⟩)
      have hadd' : AddsOne (model H C) (.claim a) (waiting H C D.root) w.1 := by
        rw [← root_waiting H C]
        exact hadd
      have hw1 : w.1 = committed H C D.root a := same_add hadd' (claim_step H C D.root a)
      have hcomm : AtCut (model H C) supply route step init pick (committed H C D.root a)
          (pushAt route step (.claim a) init) := by
        rw [← hw1]
        exact hmid
      refine ⟨a, fun i => ?_⟩
      rcases H.visible i with ⟨x, hx⟩
      rcases still_possible ok hcomm (H.laws.rooted x) with ⟨v, hv⟩
      exact after_claim ok hv i hx

end Intrinsic.Repair.Receipt.Pledge
