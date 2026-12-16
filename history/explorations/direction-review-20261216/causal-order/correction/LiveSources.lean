import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {B : Type}

/-- At state `x`, source `b` supplies exactly the events allowed by `goal` among those physically
available in `H`. -/
def Matches (H : Presentation D E) (goal : S → E → Prop) (supply : B → S → E → Prop)
    (x : S) (b : B) : Prop :=
  ∀ d, Available H d x → (supply b x d ↔ goal x d)

/-- Joint execution inside a single presentation `H`: the physical step must be offered by the
currently selected source `useSource z.2` and updates receipt memory via `pushAt route step`;
already seen events may also be replayed into memory without advancing `H`. -/
def driven (H : Presentation D E) (supply : B → S → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (useSource : V → B) :
    System (S × V) where
  root := (D.root, init)
  step := fun z z' =>
    (∃ d, AddsOne H d z.1 z'.1 ∧ supply (useSource z.2) z.1 d ∧ z'.2 = pushAt route step d z.2) ∨
      ∃ d, H.seen z.1 d ∧ z'.1 = z.1 ∧ z'.2 = pushAt route step d z.2

/-- Exact realization of `goal` on all physically available events along every reachable `(state,
memory)` pair of `driven`. `useSource` depends only on receipt memory, with no external mode or
progress oracle; this characterizes exact realization of available choices, not learning `goal` or
guaranteeing progress. -/
def Executes (H : Presentation D E) (goal : S → E → Prop) (supply : B → S → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (useSource : V → B) : Prop :=
  let J := driven H supply route step init useSource
  ∀ z, J.Reach J.root z → Matches H goal supply z.1 (useSource z.2)

/-- `Executes` holds iff there is a repeat-tolerant routed observer invariant `fits` containing
`(D.root, init)` on which `useSource` matches `goal` at every available event. -/
theorem executes_iff {H : Presentation D E} {goal : S → E → Prop} {supply : B → S → E → Prop}
    {route : E → Option M} {step : M → V → V} {init : V} {useSource : V → B} :
    Executes H goal supply route step init useSource ↔
      ∃ fits, fits D.root init ∧
        Observer H goal route step fits ∧
        Repeats H (pushAt route step) fits ∧
        ∀ x v, fits x v → Matches H goal supply x (useSource v) := by
  constructor
  · intro h
    refine ⟨fun x v => (driven H supply route step init useSource).Reach (D.root, init) (x, v),
      Reach.refl (D.root, init), ?_, ?_, fun x v hv => h (x, v) hv⟩
    · exact
        { start := ⟨init, Reach.refl (D.root, init)⟩
          next := fun x v hv d y hadd hgoal => by
            have hsup : supply (useSource v) x d := (h (x, v) hv d ⟨y, hadd⟩).mpr hgoal
            exact Reach.tail hv (Or.inl ⟨d, hadd, hsup, rfl⟩) }
    · intro x v hv d hseen
      exact Reach.tail hv (Or.inr ⟨d, hseen, rfl, rfl⟩)
  · rintro ⟨fits, h0, ho, hrep, hmatch⟩
    have hfits : ∀ z, (driven H supply route step init useSource).Reach (D.root, init) z →
        fits z.1 z.2 := by
      intro z hr
      induction hr with
      | refl => exact h0
      | tail _ hstep ih =>
        rcases hstep with ⟨d, hadd, hsup, hpush⟩ | ⟨d, hseen, hx, hpush⟩
        · have hgoal := (hmatch _ _ ih d ⟨_, hadd⟩).mp hsup
          rw [hpush]
          exact ho.next _ _ ih d _ hadd hgoal
        · rw [hx, hpush]
          exact hrep _ _ ih d hseen
    intro z hr
    exact hmatch z.1 z.2 (hfits z hr)

/-- Under `Executes`, physical reachability in `gated H goal` coincides with the first projection
of reachability in `driven`. -/
theorem Executes.reach_iff {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {useSource : V → B}
    (ok : Executes H goal supply route step init useSource) (x : S) :
    (gated H goal).Reach D.root x ↔
      ∃ v, (driven H supply route step init useSource).Reach (D.root, init) (x, v) := by
  constructor
  · intro hx
    induction hx with
    | refl => exact ⟨init, Reach.refl (D.root, init)⟩
    | tail _ hstep ih =>
      rcases ih with ⟨v, hv⟩
      rcases hstep with ⟨d, hadd, hgoal⟩
      have hsup := (ok (_, v) hv d ⟨_, hadd⟩).mpr hgoal
      exact ⟨pushAt route step d v, Reach.tail hv (Or.inl ⟨d, hadd, hsup, rfl⟩)⟩
  · rintro ⟨v, hv⟩
    have hsound : ∀ z, (driven H supply route step init useSource).Reach (D.root, init) z →
        (gated H goal).Reach D.root z.1 := by
      intro z hr
      induction hr with
      | refl => exact Reach.refl D.root
      | tail hpre hstep ih =>
        rcases hstep with ⟨d, hadd, hsup, _⟩ | ⟨_, _, hx, _⟩
        · have hgoal := (ok _ hpre d ⟨_, hadd⟩).mp hsup
          exact Reach.tail ih ⟨d, hadd, hgoal⟩
        · rw [hx]
          exact ih
    exact hsound (x, v) hv

end Intrinsic.Repair.Receipt
