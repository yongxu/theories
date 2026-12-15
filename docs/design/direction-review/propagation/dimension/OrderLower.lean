import Mathlib.Logic.Equiv.Fin.Basic
import SimplexBalls
import Mathlib.Data.Real.Sqrt

/-! The origin and an arbitrary spatial basis at a common time
realize all cuts, with the same anchors in both directions. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

variable [FiniteDimensional ℝ V] [Fintype I] (B : Basis I ℝ V)
include g

theorem select (A : Set (Option I)) :
    ∃ y : V, ∃ r : ℝ, ∀ i, ‖y - sites B i‖ ≤ r ↔ i ∈ A := by
  classical
  by_cases h : A.Nonempty
  · let b (i : Option I) : ℝ := if i ∈ A then 1 else -1
    obtain ⟨y,t⟩ := margins g B b
    let u := ‖y‖^2 + b none
    obtain ⟨k,d⟩ := h
    have a : 0 ≤ u := by
      unfold u
      rw [← t k,show b k = 1 from if_pos d]
      positivity
    refine ⟨y,Real.sqrt u,fun i => ?_⟩
    rw [Real.le_sqrt (norm_nonneg _) a]
    unfold u
    rw [← t i]
    by_cases j : i ∈ A <;> simp [b,j]
  refine ⟨0,-1,fun i => iff_of_false ?_ (fun t => h ⟨i,t⟩)⟩
  linarith [norm_nonneg ((0:V) - sites B i)]

theorem simplex : Splits Flat (fun i => ((0,sites B i) : W)) := by
  intro A
  obtain ⟨y,r,h⟩ := select g B A
  refine ⟨⟨(r,y),fun i => ?_⟩,⟨(-r,y),fun i => ?_⟩⟩
  · change ‖y-sites B i‖ ≤ r-0 ↔ i ∈ A
    rw [sub_zero,h]
  change ‖sites B i-y‖ ≤ 0- -r ↔ i ∈ A
  rw [zero_sub,neg_neg,norm_sub_rev,h]

theorem lower : Allows (Flat (V := V)) (Fin (finrank ℝ V + 1)) :=
  ⟨_,(simplex g (finBasis ℝ V)).restrict (finSuccEquiv _).injective⟩

end
end Radar.CausalCuts
