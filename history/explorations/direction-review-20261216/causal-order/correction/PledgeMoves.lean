import PledgeSpace
import RequestWindow

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {A : Type} {H : Presentation D I} {C : A → I → Prop} {x y : S}

/-- The root cut of `world H C` is the waiting cut at `D.root`. -/
theorem root_waiting (H : Presentation D I) (C : A → I → Prop) :
    (world H C).root = waiting H C D.root := by
  apply Subtype.ext
  funext e
  cases e with
  | past i => exact propext ⟨False.elim, fun hi => H.empty i hi⟩
  | claim _ => rfl
  | deliver _ => rfl

/-- Any single-event step of `H` lifts to a `.past` step between waiting cuts. -/
theorem lift_wait (C : A → I → Prop) {i : I} (h : AddsOne H i x y) :
    AddsOne (model H C) (.past i) (waiting H C x) (waiting H C y) := by
  refine ⟨⟨.past i, h.2.1, ?_⟩, h.2.1, h.2.2⟩
  intro f
  cases f with
  | past j =>
    constructor
    · intro hj
      rcases (h.seen j).mp hj with hxj | rfl
      · exact Or.inl hxj
      · exact Or.inr rfl
    · intro hj
      rcases hj with hxj | heq
      · exact (h.seen j).mpr (Or.inl hxj)
      · cases heq
        exact h.2.2
  | claim _ =>
    constructor
    · exact False.elim
    · rintro (hfalse | hne)
      · exact hfalse
      · cases hne
  | deliver _ =>
    constructor
    · exact False.elim
    · rintro (hfalse | hne)
      · exact hfalse
      · cases hne

/-- Any single-event step of `H` lifts to a `.past` step between committed cuts. -/
theorem lift_committed (C : A → I → Prop) (a : A) {i : I} (h : AddsOne H i x y) :
    AddsOne (model H C) (.past i) (committed H C x a) (committed H C y a) := by
  refine ⟨⟨.past i, h.2.1, ?_⟩, h.2.1, h.2.2⟩
  intro f
  cases f with
  | past j =>
    constructor
    · intro hj
      rcases (h.seen j).mp hj with hxj | rfl
      · exact Or.inl hxj
      · exact Or.inr rfl
    · intro hj
      rcases hj with hxj | heq
      · exact (h.seen j).mpr (Or.inl hxj)
      · cases heq
        exact h.2.2
  | claim b =>
    constructor
    · exact Or.inl
    · rintro (hba | hne)
      · exact hba
      · cases hne
  | deliver _ =>
    constructor
    · exact False.elim
    · rintro (hfalse | hne)
      · exact hfalse
      · cases hne

/-- From any waiting cut, committing to `a` is a single `.claim a` step. -/
theorem claim_step (H : Presentation D I) (C : A → I → Prop) (x : S) (a : A) :
    AddsOne (model H C) (.claim a) (waiting H C x) (committed H C x a) := by
  refine ⟨⟨.claim a, False.elim, ?_⟩, False.elim, rfl⟩
  intro f
  cases f with
  | past j =>
    constructor
    · exact Or.inl
    · rintro (hxj | hne)
      · exact hxj
      · cases hne
  | claim b =>
    constructor
    · intro hba
      exact Or.inr (congrArg Node.claim hba)
    · rintro (hfalse | heq)
      · exact False.elim hfalse
      · cases heq
        rfl
  | deliver _ =>
    constructor
    · exact False.elim
    · rintro (hfalse | hne)
      · exact hfalse
      · cases hne

/-- When `a` covers all past events seen at `x`, delivering `a` is a single step to `finished`. -/
theorem deliver_step {a : A} (ok : Covers H C a x) :
    AddsOne (model H C) (.deliver a) (committed H C x a) (finished H C x a ok) := by
  refine ⟨⟨.deliver a, False.elim, ?_⟩, False.elim, rfl⟩
  intro f
  cases f with
  | past j =>
    constructor
    · exact Or.inl
    · rintro (hxj | hne)
      · exact hxj
      · cases hne
  | claim b =>
    constructor
    · exact Or.inl
    · rintro (hba | hne)
      · exact hba
      · cases hne
  | deliver b =>
    constructor
    · intro hba
      exact Or.inr (congrArg Node.deliver hba)
    · rintro (hfalse | heq)
      · exact False.elim hfalse
      · cases heq
        rfl

/-- At a committed cut, `.deliver a` is immediately available iff `a` covers `x`. -/
theorem delivery_iff {a : A} :
    Available (model H C) (.deliver a) (committed H C x a) ↔ Covers H C a x := by
  constructor
  · intro h
    rcases ((model H C).next_iff (committed H C x a) (.deliver a)).mp h with ⟨_, w, hxw, hw⟩
    intro i hi
    have h1 : (world H C).Reach ((model H C).origin (.past i)) (committed H C x a) :=
      ((model H C).seen_iff_reach_origin (committed H C x a) (.past i)).mp hi
    have h2 : (model H C).seen w (.past i) :=
      ((model H C).seen_iff_reach_origin w (.past i)).mpr (h1.trans hxw)
    exact w.property.2.2.2 a i hw h2
  · intro ok
    exact ⟨finished H C x a ok, deliver_step ok⟩

/-- Any `.past i` step from a waiting cut reflects an `AddsOne H i` step and lands in a waiting cut. -/
theorem past_wait {i : I} {z : Cut H C} (step : AddsOne (model H C) (.past i) (waiting H C x) z) :
    ∃ y, AddsOne H i x y ∧ z = waiting H C y := by
  rcases z.property.2.1 with ⟨u, hu⟩
  have hdown : Down H.net (fun j => z.val (.past j)) := by
    intro p q hpq hq
    exact z.property.1 (p := .past p) (q := .past q) hpq hq
  rcases H.realize u (fun j => z.val (.past j)) hu hdown with ⟨y, hy⟩
  refine ⟨y, ?_, ?_⟩
  · refine ⟨(H.step_iff x y).mpr ⟨i, step.2.1, ?_⟩, step.2.1, (hy i).mpr step.2.2⟩
    intro f
    rw [hy f]
    constructor
    · intro hf
      rcases (step.seen (.past f)).mp hf with hxf | heq
      · exact Or.inl hxf
      · cases heq
        exact Or.inr rfl
    · intro hf
      rcases hf with hxf | rfl
      · exact (step.seen (.past f)).mpr (Or.inl hxf)
      · exact (step.seen (.past f)).mpr (Or.inr rfl)
  · apply Subtype.ext
    funext e
    cases e with
    | past j => exact propext (hy j).symm
    | claim b =>
      apply propext
      constructor
      · intro hb
        rcases (step.seen (.claim b)).mp hb with hfalse | hne
        · exact hfalse
        · cases hne
      · exact False.elim
    | deliver b =>
      apply propext
      constructor
      · intro hb
        rcases (step.seen (.deliver b)).mp hb with hfalse | hne
        · exact hfalse
        · cases hne
      · exact False.elim

/-- Adding the same node from the same cut determines the target cut uniquely. -/
theorem same_add {e : Node I A} {z t w : Cut H C}
    (one : AddsOne (model H C) e z t) (two : AddsOne (model H C) e z w) : t = w := by
  apply Subtype.ext
  funext f
  exact propext ((one.seen f).trans (two.seen f).symm)

/-- Any `.deliver a` step requires `.claim a` to have already occurred. -/
theorem deliver_requires {a : A} {z t : Cut H C} (h : AddsOne (model H C) (.deliver a) z t) :
    z.val (.claim a) :=
  h.ready.2 (.claim a) rfl

/-- Any `.claim a` step requires that no claim has occurred yet. -/
theorem claim_requires {a : A} {z t : Cut H C} (h : AddsOne (model H C) (.claim a) z t) :
    ∀ b, ¬z.val (.claim b) := by
  intro b hb
  have htb : t.val (.claim b) := (h.seen (.claim b)).mpr (Or.inl hb)
  have hba : b = a := t.property.2.2.1 b a htb h.2.2
  cases hba
  exact h.2.1 hb

end Intrinsic.Repair.Receipt.Pledge
