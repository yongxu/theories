import Streaming

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E V : Type u} {D : System S}

/-- Joint execution of `monitored` extended with duplicate resends of already seen events in `dup`.
Models finite prefixes and physical state projection only; no progress guarantee is asserted under
unbounded resends. -/
def repeatRun (H : Presentation D E) (controlled dup : E → Prop)
    (push : E → V → V) (ask : E → V → Prop) (initial : V) : System (S × V) where
  root := (D.root, initial)
  step := fun z z' =>
    (monitored H controlled push ask initial).step z z' ∨
      ∃ d, dup d ∧ H.seen z.1 d ∧ z'.1 = z.1 ∧ z'.2 = push d z.2

/-- Duplicate-message tolerance restricted to events in `dup`. -/
def RepeatsOn (H : Presentation D E) (dup : E → Prop)
    (push : E → V → V) (fits : S → V → Prop) : Prop :=
  ∀ x m, fits x m → ∀ d, dup d → H.seen x d → fits x (push d m)

/-- Reachable `(state, summary)` pairs along finite prefixes of `repeatRun`. -/
def visits (H : Presentation D E) (controlled dup : E → Prop)
    (push : E → V → V) (ask : E → V → Prop) (initial : V) (x : S) (v : V) : Prop :=
  (repeatRun H controlled dup push ask initial).Reach (D.root, initial) (x, v)

/-- `visits` is closed under duplicate resends of already seen events in `dup`. -/
theorem visits_repeat (H : Presentation D E) (controlled dup : E → Prop)
    (push : E → V → V) (ask : E → V → Prop) (initial : V) :
    RepeatsOn H dup push (visits H controlled dup push ask initial) := by
  intro x m hm d hdup hseen
  exact Reach.tail hm (Or.inr ⟨d, hdup, hseen, rfl, rfl⟩)

section

variable {H : Presentation D E} {gate : S → E → Prop} {controlled dup : E → Prop}
  {push : E → V → V} {ask : E → V → Prop} {fits : S → V → Prop}

/-- Every finite prefix of `repeatRun` projects to a `gated H gate`-reachable physical state while
preserving `fits`. -/
theorem Reader.visit_sound (h : Reader H gate controlled push ask fits)
    (free : ∀ x d, ¬controlled d → gate x d) (rep : RepeatsOn H dup push fits)
    {initial : V} (h0 : fits D.root initial) {z : S × V}
    (hr : (repeatRun H controlled dup push ask initial).Reach (D.root, initial) z) :
    (gated H gate).Reach D.root z.1 ∧ fits z.1 z.2 := by
  induction hr with
  | refl => exact ⟨Reach.refl D.root, h0⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨d, hadd, hperm, hpush⟩ | ⟨d, hdup, hseen, hx, hpush⟩
    · have hgate := (h.permitted free ih.2 ⟨_, hadd⟩).mpr hperm
      refine ⟨Reach.tail ih.1 ⟨d, hadd, hgate⟩, ?_⟩
      rw [hpush]
      exact h.next _ _ ih.2 d _ hadd hgate
    · rw [hx, hpush]
      exact ⟨ih.1, rep _ _ ih.2 d hdup hseen⟩

/-- Physical reachability under `gated H gate` coincides with the first projection of `visits`. -/
theorem Reader.visit_iff (h : Reader H gate controlled push ask fits)
    (free : ∀ x d, ¬controlled d → gate x d) (rep : RepeatsOn H dup push fits)
    {initial : V} (h0 : fits D.root initial) (x : S) :
    (gated H gate).Reach D.root x ↔ ∃ v, visits H controlled dup push ask initial x v := by
  constructor
  · intro hx
    induction hx with
    | refl => exact ⟨initial, Reach.refl (D.root, initial)⟩
    | tail _ hstep ih =>
      rcases ih with ⟨v, hv⟩
      rcases hstep with ⟨d, hadd, hgate⟩
      have hf := (h.visit_sound free rep h0 hv).2
      have hperm := (h.permitted free hf ⟨_, hadd⟩).mp hgate
      exact ⟨push d v, Reach.tail hv (Or.inl ⟨d, hadd, hperm, rfl⟩)⟩
  · rintro ⟨_, hv⟩
    exact (h.visit_sound free rep h0 hv).1

end

/-- Certificate elimination for `repeatRun`: `ask` agrees with `gate` on all controlled available
events along `visits` iff there exists an invariant `fits` witnessing `Reader` and `RepeatsOn`. -/
theorem tracks_iff (H : Presentation D E) (gate : S → E → Prop)
    (controlled dup : E → Prop) (push : E → V → V) (ask : E → V → Prop) (initial : V)
    (free : ∀ x d, ¬controlled d → gate x d) :
    (∀ x m, visits H controlled dup push ask initial x m →
      ∀ d, controlled d → Available H d x → (gate x d ↔ ask d m)) ↔
    ∃ fits, fits D.root initial ∧
      Reader H gate controlled push ask fits ∧ RepeatsOn H dup push fits := by
  constructor
  · intro h
    refine ⟨visits H controlled dup push ask initial, Reach.refl (D.root, initial), ?_,
      visits_repeat H controlled dup push ask initial⟩
    exact
      { start := ⟨initial, Reach.refl (D.root, initial)⟩
        next := fun x m hm d y hadd hgate => by
          have hperm : ¬controlled d ∨ ask d m := by
            by_cases hc : controlled d
            · exact Or.inr ((h x m hm d hc ⟨y, hadd⟩).mp hgate)
            · exact Or.inl hc
          exact Reach.tail hm (Or.inl ⟨d, hadd, hperm, rfl⟩)
        answers := h }
  · rintro ⟨fits, h0, hr, hrep⟩ x m hm d hc ha
    exact hr.answers x m (hr.visit_sound free hrep h0 hm).2 d hc ha

end Intrinsic.Repair
