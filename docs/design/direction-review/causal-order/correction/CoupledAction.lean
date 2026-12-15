import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M U : Type u} {D : System S}

/-- Coupled transition system combining a gated presentation `H`, a routed memory `V` (with
optional duplicate replay under `dup`), and a downstream system `L` whose steps require `permit`. -/
def linked {V : Type u} (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (dup : Prop) (L : System U) (step : M → V → V) (initial : V) (permit : V → U → Prop) :
    System (S × V × U) where
  root := (D.root, initial, L.root)
  step := fun z z' =>
    (∃ d, AddsOne H d z.1 z'.1 ∧ gate z.1 d ∧ z'.2.1 = pushAt route step d z.2.1 ∧
      z'.2.2 = z.2.2) ∨
    (∃ d, dup ∧ H.seen z.1 d ∧ z'.1 = z.1 ∧ z'.2.1 = pushAt route step d z.2.1 ∧
      z'.2.2 = z.2.2) ∨
    (z'.1 = z.1 ∧ z'.2.1 = z.2.1 ∧ L.step z.2.2 z'.2.2 ∧ permit z.2.1 z.2.2)

/-- A downstream system `L` is operable for `want` if some memory and local permission rule make
every non-stuttering downstream step at reachable coupled states enabled iff `want` holds. -/
def Operable (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (dup : Prop) (L : System U) (want : S → Prop) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (initial : V) (permit : V → U → Prop),
    let J := linked H gate route dup L step initial permit
    ∀ x v p q, J.Reach J.root (x, v, p) → L.step p q → p ≠ q →
      (J.step (x, v, p) (x, v, q) ↔ want x)

/-- Under a productive downstream root, operability of `L` for `want` is equivalent to the
existence of an observer (repeat-tolerant when `dup` holds) whose memory decides `want`. -/
theorem operable_iff (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (dup : Prop) (L : System U) (want : S → Prop)
    (productive : ∃ q, L.step L.root q ∧ L.root ≠ q) :
    Operable H gate route dup L want ↔
      ∃ (V : Type u) (step : M → V → V) (fits : S → V → Prop) (ready : V → Prop),
        Observer H gate route step fits ∧
        (dup → Repeats H (pushAt route step) fits) ∧
        ∀ x v, fits x v → (ready v ↔ want x) := by
  constructor
  · rintro ⟨V, step, initial, permit, hop⟩
    dsimp only at hop
    let J := linked H gate route dup L step initial permit
    refine ⟨V, step, fun x v => J.Reach J.root (x, v, L.root), fun v => permit v L.root,
      ?_, ?_, ?_⟩
    · refine ⟨⟨initial, Reach.refl J.root⟩, ?_⟩
      intro x v hx d y hadd hgate
      exact Reach.tail hx (Or.inl ⟨d, hadd, hgate, rfl, rfl⟩)
    · intro hdup x v hx d hseen
      exact Reach.tail hx (Or.inr (Or.inl ⟨d, hdup, hseen, rfl, rfl, rfl⟩))
    · intro x v hx
      rcases productive with ⟨q, hstep, hne⟩
      refine Iff.trans ?_ (hop x v L.root q hx hstep hne)
      constructor
      · intro hperm
        exact Or.inr (Or.inr ⟨rfl, rfl, hstep, hperm⟩)
      · intro hjs
        rcases hjs with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, hperm⟩
        · exact False.elim (hne hEq.symm)
        · exact False.elim (hne hEq.symm)
        · exact hperm
  · rintro ⟨V, step, fits, ready, hobs, hrep, hready⟩
    rcases hobs.start with ⟨initial, hinit⟩
    refine ⟨V, step, initial, fun v _ => ready v, ?_⟩
    intro J
    have hfits : ∀ {z : S × V × U}, J.Reach J.root z → fits z.1 z.2.1 := by
      intro z hr
      induction hr with
      | refl => exact hinit
      | tail _ hstep ih =>
        rcases hstep with
          ⟨d, hadd, hgate, hpush, _⟩ | ⟨d, hdup, hseen, hx, hpush, _⟩ | ⟨hx, hv, _, _⟩
        · rw [hpush]
          exact hobs.next _ _ ih d _ hadd hgate
        · rw [hx, hpush]
          exact hrep hdup _ _ ih d hseen
        · rw [hx, hv]
          exact ih
    intro x v p q hr hstep hne
    refine Iff.trans ?_ (hready x v (hfits hr))
    constructor
    · intro hjs
      rcases hjs with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, hrdy⟩
      · exact False.elim (hne hEq.symm)
      · exact False.elim (hne hEq.symm)
      · exact hrdy
    · intro hrdy
      exact Or.inr (Or.inr ⟨rfl, rfl, hstep, hrdy⟩)

end Intrinsic.Repair.Receipt
