import SourceRecovery

/-! Test alternative coefficients on the very same solution.
If the field invariant never changes, every proposed coefficient
can be absorbed into a different additive constant. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

variable {f : U → ℝ} {κ : ℝ}

variable {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {S : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

def trial (κ α C : ℝ) (H : U → (Op)) : U → (Op) :=
  mix κ (square H) (fun z => C - α * invariant H z)

theorem alternatives (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (κ α C : ℝ) :
    (∀ z ∈ F.region, Conserved F (Γ z) g z (trial κ α C H)) ↔
      α = κ/4 ∨ ∃ t, ∀ z ∈ F.region, invariant H z = t := by
  have d (y : U) (j : y ∈ F.region) :
      DifferentiableAt ℝ (fun y => C - α * invariant H y) y := by
    have e : DifferentiableAt ℝ (invariant H) y :=
      varying_trace (square_diff (h y j).2.1)
    exact (differentiableAt_const C).sub (e.const_mul α)
  rw [trial,single_shift κ l h d]
  constructor
  · rintro ⟨r,b⟩
    by_cases q : α = κ/4
    · exact Or.inl q
    refine Or.inr ⟨(C-r)/(α-κ/4),fun z i => ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr q)]
    linarith only [b z i]
  rintro (rfl'|⟨t,w⟩)
  · exact ⟨C,fun _ _ => by rw [rfl']; ring⟩
  exact ⟨C - α*t + κ*t/4,fun z i => by rw [w z i]; ring⟩

end Source
end
end Radar.Optics
