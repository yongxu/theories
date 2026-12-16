import ExpandHistory
import SharedChoice

/-!
# ExpansionSites: Choice Window and Shared-Input Channel of an Expanded History

Establishes the structural properties of the expanded presentation `B.model` over a background
causal net `B`:
- `Background.parent_iff` and `Background.no_output` characterize immediate causal inputs and
  outputs at the four added terminal events (`first`, `second`, `report`, `review`).
- `Background.exclusive` shows that `first` and `second` are mutually exclusive commitments.
- `Background.openPair` shows that `report` and `review` form an unordered `OpenPair` outside
  the strict past of `first` and `second`, jointly present while both actions remain available.
- `Background.shared` shows that the non-commitment events sharing an immediate predecessor with
  `first` or `second` are precisely `report` and `review`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- Immediate causal predecessors of an added terminal event are precisely its designated parents. -/
theorem Background.parent_iff (B : Background T) (i : T) (t : EndPoint) :
    (immediate B.model).input (.inl i) (.inr t) ↔ B.parents t i :=
  B.source_iff i t

/-- Added terminal events have no immediate causal successors. -/
theorem Background.no_output (B : Background T) (t : EndPoint) (j : Node T) :
    ¬ (immediate B.model).input (.inr t) j :=
  fun h => h.1

/-- The two candidate actions `first` and `second` cannot co-occur in any legal cut. -/
theorem Background.exclusive (B : Background T) :
    Exclusive B.model (EitherAct (.inr first) (.inr second)) := by
  intro x e f he hf hxe hxf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · rfl
  · exact False.elim (x.property.2 ⟨hxe, hxf⟩)
  · exact False.elim (x.property.2 ⟨hxf, hxe⟩)
  · rfl

/-- `report` and `review` form an unordered `OpenPair` with respect to `first` and `second`. -/
theorem Background.openPair (B : Background T) :
    OpenPair B.model (.inr first) (.inr second) (.inr report) (.inr review) := by
  let U : Node T → Prop := fun e => e ≠ .inr first ∧ e ≠ .inr second
  let U1 : Node T → Prop := fun e => e ≠ .inr second
  let U2 : Node T → Prop := fun e => e ≠ .inr first
  have hdownU : Down B.order U := by
    intro p _ hpq _
    cases p with
    | inl _ => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    | inr _ => exact False.elim hpq
  have hdownU1 : Down B.order U1 := by
    intro p _ hpq _
    cases p with
    | inl _ => intro h; cases h
    | inr _ => exact False.elim hpq
  have hdownU2 : Down B.order U2 := by
    intro p _ hpq _
    cases p with
    | inl _ => intro h; cases h
    | inr _ => exact False.elim hpq
  let w : Cut B := ⟨U, hdownU, fun h => h.1.1 rfl⟩
  let w1 : Cut B := ⟨U1, hdownU1, fun h => h.2 rfl⟩
  let w2 : Cut B := ⟨U2, hdownU2, fun h => h.1 rfl⟩
  have hstep1 : B.world.step w w1 := by
    refine ⟨.inr first, fun h => h.1 rfl, fun f => ?_⟩
    constructor
    · intro hns
      by_cases hf : f = .inr first
      · exact Or.inr hf
      · exact Or.inl ⟨hf, hns⟩
    · rintro (⟨_, hns⟩ | rfl)
      · exact hns
      · intro h; cases h
  have hstep2 : B.world.step w w2 := by
    refine ⟨.inr second, fun h => h.2 rfl, fun f => ?_⟩
    constructor
    · intro hnf
      by_cases hs : f = .inr second
      · exact Or.inr hs
      · exact Or.inl ⟨hnf, hs⟩
    · rintro (⟨hnf, _⟩ | rfl)
      · exact hnf
      · intro h; cases h
  exact
    { different := by intro h; cases h
      unordered := ⟨fun h => h, fun h => h⟩
      outside := ⟨⟨fun h => h, fun h => h⟩, ⟨fun h => h, fun h => h⟩⟩
      together :=
        ⟨w,
          ⟨⟨w1, hstep1, fun h => h.1 rfl, by intro h; cases h⟩,
           ⟨w2, hstep2, fun h => h.2 rfl, by intro h; cases h⟩⟩,
          ⟨(by intro h; cases h), (by intro h; cases h)⟩,
          ⟨(by intro h; cases h), (by intro h; cases h)⟩⟩ }

/-- Non-commitment events sharing an immediate predecessor with `first` or `second` are exactly
`report` and `review`. -/
theorem Background.shared (B : Background T) :
    SharedInputs B.model (.inr first) (.inr second) (.inr report) (.inr review) := by
  intro d hd c hnc
  constructor
  · rintro ⟨p, hpc, hpd⟩
    cases c with
    | inl j =>
      cases p with
      | inl i =>
        have hpar : ∃ t, B.parents t i := by
          rcases hd with rfl | rfl
          · exact ⟨first, (B.parent_iff i first).mp hpd⟩
          · exact ⟨second, (B.parent_iff i second).mp hpd⟩
        rcases hpar with ⟨_, hti⟩
        rcases hti with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact False.elim (B.maxP j hpc.1)
        · exact False.elim (B.maxD j hpc.1)
        · exact False.elim (B.maxU j hpc.1)
      | inr t =>
        exact False.elim (B.no_output t (.inl j) hpc)
    | inr t =>
      cases t with
      | first => exact False.elim (hnc (Or.inl rfl))
      | second => exact False.elim (hnc (Or.inr rfl))
      | report => exact Or.inl rfl
      | review => exact Or.inr rfl
  · rintro (rfl | rfl) <;> rcases hd with rfl | rfl
    · exact ⟨.inl B.p, (B.parent_iff B.p report).mpr (Or.inl rfl),
        (B.parent_iff B.p first).mpr (Or.inl rfl)⟩
    · exact ⟨.inl B.p, (B.parent_iff B.p report).mpr (Or.inl rfl),
        (B.parent_iff B.p second).mpr (Or.inl rfl)⟩
    · exact ⟨.inl B.p, (B.parent_iff B.p review).mpr (Or.inl rfl),
        (B.parent_iff B.p first).mpr (Or.inl rfl)⟩
    · exact ⟨.inl B.p, (B.parent_iff B.p review).mpr (Or.inl rfl),
        (B.parent_iff B.p second).mpr (Or.inl rfl)⟩

end Intrinsic.Repair.Expansion
