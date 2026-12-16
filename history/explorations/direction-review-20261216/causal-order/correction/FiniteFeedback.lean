import AnonymousBound
import LocalFeedback

/-!
# FiniteFeedback: Finite-Signal Realization of Local Anonymous Feedback

- `SmallFeedback I C free b n` refines `Feedback I C free b` by bounding the message
  carrier `V` by an exhaustive list of length at most `n`.
- `Covers I C free ys` packages an input-closed finite event list `ys` covering every
  non-free decision site `e` together with every visibility source `d` reaching `e` along `C`.
- `SmallFeedback.forget` drops the finite-carrier bound.
- `finite_feedback_iff` shows that under `Covers I C free ys`, local anonymous feedback
  realizability coincides with `SmallFeedback I C free b (ys.length + 1)`.
- Scope limit: this bounds only the number of distinct transmitted signal values; the
  update and readout functions are shown to exist mathematically over the abstract finite
  carrier, without claiming that they have been learned.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Local anonymous feedback realizability with a finite signal carrier of size at most `n`. -/
def SmallFeedback (I : Feed H) (C : E → E → Prop) (free : E → Prop)
    (b : S → E → Prop) (n : Nat) : Prop :=
  ∃ (V : Type u) (up : (V → Prop) → V) (test : V → (V → Prop) → Prop) (v : E → V),
    Signals I up v ∧ (∀ x e, b x e ↔ free e ∨ test (v e) (notice C (record H v x) e)) ∧
    ∃ xs : List V, xs.length ≤ n ∧ ∀ m, m ∈ xs

/-- Input-closed finite list covering all non-free decision sites and their visibility sources. -/
structure Covers (I : Feed H) (C : E → E → Prop) (free : E → Prop) (ys : List E) : Prop where
  down : ∀ e, e ∈ ys → ∀ d, I.input d e → d ∈ ys
  site : ∀ e, ¬free e → e ∈ ys
  sources : ∀ e, ¬free e → ∀ d, C d e → d ∈ ys

variable {I : Feed H} {C : E → E → Prop} {free : E → Prop} {b : S → E → Prop}

/-- Any finite-signal local feedback controller is in particular a local feedback controller. -/
theorem SmallFeedback.forget {n : Nat} (h : SmallFeedback I C free b n) :
    Feedback I C free b :=
  let ⟨V, up, test, v, hsig, hb, _⟩ := h
  ⟨V, up, test, v, hsig, hb⟩

/-- Under a finite input-closed cover of all non-free sites and visibility sources, local
anonymous feedback realizability coincides with finite-signal feedback using at most
`ys.length + 1` distinct signals. -/
theorem finite_feedback_iff {ys : List E} (h : Covers I C free ys) :
    Feedback I C free b ↔ SmallFeedback I C free b (ys.length + 1) := by
  constructor
  · intro hfb
    rcases feedback_iff.mp hfb with ⟨read, hread⟩
    rcases finite_signals I ys h.down (fun _ => False) (fun _ hf => False.elim hf) with
      ⟨V, up, _, v, hsig, reflect, _, size⟩
    let test : V → (V → Prop) → Prop := fun m A =>
      ∃ x e, ¬free e ∧ v e = m ∧ notice C (record H v x) e = A ∧ read (observation I C x e)
    refine ⟨V, up, test, v, hsig, ?_, size⟩
    intro x e
    rw [hread x e]
    constructor
    · rintro (hfe | hok)
      · exact Or.inl hfe
      · by_cases hfe : free e
        · exact Or.inl hfe
        · exact Or.inr ⟨x, e, hfe, rfl, rfl, hok⟩
    · rintro (hfe | ⟨y, f, hnf, hvfe, hnot, hok⟩)
      · exact Or.inl hfe
      · by_cases hfe : free e
        · exact Or.inl hfe
        · have hview : I.view f = I.view e := reflect f e (h.site f hnf) hvfe
          have hcan : notice C (record H I.view y) f = notice C (record H I.view x) e := by
            funext r
            apply propext
            constructor
            · rintro ⟨d, hdf, hyd, rfl⟩
              have hmem : notice C (record H v y) f (v d) := ⟨d, hdf, hyd, rfl⟩
              rw [hnot] at hmem
              rcases hmem with ⟨c, hce, hxc, hvc⟩
              exact ⟨c, hce, hxc, reflect c d (h.sources e hfe c hce) hvc⟩
            · rintro ⟨c, hce, hxc, rfl⟩
              have hmem : notice C (record H v x) e (v c) := ⟨c, hce, hxc, rfl⟩
              rw [← hnot] at hmem
              rcases hmem with ⟨d, hdf, hyd, hvd⟩
              exact ⟨d, hdf, hyd, reflect d c (h.sources f hnf d hdf) hvd⟩
          have hobs : observation I C y f = observation I C x e := by
            unfold observation
            rw [hview, hcan]
          rw [hobs] at hok
          exact Or.inr hok
  · exact SmallFeedback.forget

end Intrinsic.Repair
