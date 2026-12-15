import RestOffset

/-! Symmetry, measured null response and conservation
are equivalent to the full electromagnetic stress with one
common scalar added throughout the region. -/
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

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ V] in
theorem value (g : Metric V) (κ : ℝ) (H : U → (Op)) (C : ℝ) (z : U) (v w : W) :
    g.tensor (calibrated κ H C z v) w =
      κ * stress g (H z) v w + C * g.tensor v w := by
  simp only [calibrated,mix,square,invariant,stress,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem allowed (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) (κ C : ℝ)
    (z : U) (i : z ∈ F.region) : Fits F (Γ z) g z H κ (calibrated κ H C) := by
  have s := (h z i).1
  refine ⟨fun v w => ?_,fun w => ?_,?_⟩
  · rw [value,value,stress_apply s,stress_apply s,g.tensor_symm (H z v),g.tensor_symm v w]
  · rw [value,stress_apply s,g.null,electricSq]
    ring
  have d (y : U) (j : y ∈ F.region) :
      DifferentiableAt ℝ (fun y => C - κ * invariant H y / 4) y := by
    have e : DifferentiableAt ℝ (invariant H) y :=
      varying_trace (square_diff (h y j).2.1)
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const C).sub ((e.const_mul κ).mul_const _)
  exact (single_shift κ l h d).mpr ⟨C,fun _ _ => rfl⟩ z i

theorem recover (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (h : ∀ z ∈ F.region, Vacuum F (Γ z) g z H) :
    (∀ z ∈ F.region, Fits F (Γ z) g z H κ S) ↔
      ∃ C, ∀ z ∈ F.region, ∀ v w,
        g.tensor (S z v) w = κ * stress g (H z) v w + C * g.tensor v w := by
  constructor
  · intro a
    obtain ⟨C,e⟩ := only l h a
    exact ⟨C,fun z i v w => by rw [e z i,value]⟩
  rintro ⟨C,e⟩ z i
  have p (y : U) (j : y ∈ F.region) : calibrated κ H C y = S y := by
    apply LinearMap.ext
    intro v
    apply g.nondegenerate
    intro w
    rw [value,e y j]
  have t := allowed l h κ C z i
  refine ⟨?_,?_,preserved i p t.2.2⟩
  · rw [← p z i]
    exact t.1
  rw [← p z i]
  exact t.2.1

end Source
end
end Radar.Optics
