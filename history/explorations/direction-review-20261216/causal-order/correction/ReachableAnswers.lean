import FiniteAnswers

set_option autoImplicit false

/-!
# Reachable-Answer Live Service Reduction

Refines `Serves.finite_answers` so that finiteness of controller outputs is required only on
actually reachable `(state, memory)` pairs of `driven`, rather than on all (possibly unreachable)
memory states.
-/

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {K : Mandate S E} {supply : B → S → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- Output `b` is actually used by `pick` at some reachable `(state, memory)` pair of `driven`. -/
def Used (H : Presentation D E) (supply : B → S → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (b : B) : Prop :=
  ∃ z, (driven H supply route step init pick).Reach (D.root, init) z ∧ pick z.2 = b

/-- Replacing `pick` by another selector `other` that agrees with `pick` on every memory state
reachable under `pick` preserves live reactive service `Serves`. -/
theorem Serves.congr_pick (ok : Serves H K supply route step init pick) {other : V → B}
    (agree : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z → other z.2 = pick z.2) :
    Serves H K supply route step init other := by
  have hreach : ∀ z, (driven H supply route step init other).Reach (D.root, init) z →
      (driven H supply route step init pick).Reach (D.root, init) z := by
    intro z hr
    induction hr with
    | refl => exact Reach.refl (D.root, init)
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hadd, hsup, hpush⟩ | ⟨d, hseen, hx, hpush⟩
      · rw [agree _ ih] at hsup
        exact Reach.tail ih (Or.inl ⟨d, hadd, hsup, hpush⟩)
      · exact Reach.tail ih (Or.inr ⟨d, hseen, hx, hpush⟩)
  have hpulse : ∀ z w, (driven H supply route step init pick).Reach (D.root, init) z →
      ((pulse H K supply route step init other).step z w ↔
        (pulse H K supply route step init pick).step z w) := by
    intro z w hz
    constructor
    · rintro ⟨d, hadd, hsup, hno, hburst⟩
      rw [agree z hz] at hsup
      exact ⟨d, hadd, hsup, hno, hburst⟩
    · rintro ⟨d, hadd, hsup, hno, hburst⟩
      rw [← agree z hz] at hsup
      exact ⟨d, hadd, hsup, hno, hburst⟩
  have hnext : ∀ z w, (driven H supply route step init pick).Reach (D.root, init) z →
      (pulse H K supply route step init pick).step z w →
      (driven H supply route step init pick).Reach (D.root, init) w := by
    rintro z ⟨y, v⟩ hz ⟨d, hadd, hsup, _, hburst⟩
    have hmid : (driven H supply route step init pick).Reach (D.root, init)
        (y, pushAt route step d z.2) :=
      Reach.tail hz (Or.inl ⟨d, hadd, hsup, rfl⟩)
    exact Burst.reach hburst hmid
  have hlift : ∀ z, Sure (pulse H K supply route step init pick) (fun w => ¬K.need w.1) z →
      (driven H supply route step init pick).Reach (D.root, init) z →
      Sure (pulse H K supply route step init other) (fun w => ¬K.need w.1) z := by
    intro z hs
    induction hs with
    | hit hnot =>
      intro _
      exact Sure.hit hnot
    | more hstep _ ih =>
      intro hz
      refine Sure.more ?_ ?_
      · rcases hstep with ⟨w, hw⟩
        exact ⟨w, (hpulse _ w hz).mpr hw⟩
      · intro w hw
        have hw' := (hpulse _ w hz).mp hw
        exact ih w hw' (hnext _ w hz hw')
  exact
    { free := fun z hz d hav hfree => by
        have hz' := hreach z hz
        rw [agree z hz']
        exact ok.free z hz' d hav hfree
      safe := fun z hz d y hadd hsup => by
        have hz' := hreach z hz
        rw [agree z hz'] at hsup
        exact ok.safe z hz' d y hadd hsup
      progress := fun z hz => by
        have hz' := hreach z hz
        exact hlift z (ok.progress z hz') hz' }

open Classical in
/-- Over a finite receipt alphabet `M`, any live serving controller that uses only finitely many
outputs across reachable `(state, memory)` pairs can be replaced by a first-receipt policy on
`(learn, [])`. -/
theorem Serves.used_first (ok : Serves H K supply route step init pick)
    (fm : FinitePred (fun _ : M => True))
    (fin : FinitePred (Used H supply route step init pick)) :
    ∃ f : List M → B, Serves H K supply route learn [] f := by
  let other : V → B := fun v =>
    if Used H supply route step init pick (pick v) then pick v else pick init
  have agree : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z →
      other z.2 = pick z.2 := by
    intro z hz
    exact if_pos ⟨z, hz, rfl⟩
  have fb : FinitePred (fun b => ∃ v, other v = b) := by
    rcases fin with ⟨xs, hxs⟩
    refine ⟨xs, ?_⟩
    rintro _ ⟨v, rfl⟩
    apply hxs
    rcases Classical.em (Used H supply route step init pick (pick v)) with h | h
    · have hv : other v = pick v := if_pos h
      rw [hv]
      exact h
    · have hv : other v = pick init := if_neg h
      rw [hv]
      exact ⟨(D.root, init), Reach.refl (D.root, init), rfl⟩
  exact (ok.congr_pick agree).finite_answers fm fb

end Intrinsic.Repair.Receipt
