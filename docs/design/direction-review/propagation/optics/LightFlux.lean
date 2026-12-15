import NoElectric
import NullFront

/-! One scalar energy-flux equality recognizes a null field
propagating in a specified null direction. No polarization or
rank assumption is required for this implication. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

theorem polar_trace (g : Metric V) (k a : W) (A : (Op)) :
    trace ℝ (W) (A.comp (polar g k a)) = g.tensor k (A a) - g.tensor a (A k) := by
  have eq : A.comp (polar g k a) =
      (g.tensor k).smulRight (A a) - (g.tensor a).smulRight (A k) := by
    apply LinearMap.ext
    intro u
    simp only [comp_apply,polar_apply,map_sub,map_smul,LinearMap.sub_apply,smulRight_apply]
  rw [eq,map_sub,trace_smulRight,trace_smulRight]

theorem polar_square (g : Metric V) (n : g.tensor k k = 0) (a : W) :
    trace ℝ (W) ((polar g k a).comp (polar g k a)) = 2*(g.tensor k a)^2 := by
  rw [polar_trace,polar_apply,polar_apply]
  simp only [map_sub,map_smul,n,g.tensor_symm a k,smul_eq_mul]
  ring

theorem deficit (w : Skew g A) (u : g.tensor k O = 1) (n : g.tensor k k = 0) :
    let B := A - polar g k (A O)
    trace ℝ (W) (B.comp B) =
      2*(g.tensor k (A O))^2 - 4*stress g A O k := by
  dsimp only
  rw [sub_comp,comp_sub,comp_sub,map_sub,map_sub,map_sub,
    trace_comp_comm' A (polar g k (A O)),polar_square g n,polar_trace,
    g.tensor_symm k (A (A O)),w (A O) k,stress_apply w,g.tensor_symm O k,u]
  ring

theorem light_flux (w : Skew g A) (u : g.tensor k O = 1) (n : g.tensor k k = 0) :
    stress g A O k = 0 ↔ Along g k A := by
  constructor
  · intro z
    have h := deficit w u n
    rw [z,mul_zero,_root_.sub_zero] at h
    have v : A - polar g k (A O) = 0 := by
      apply no_magnetism (g := g)
      · intro y l
        rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub g.tensor,LinearMap.sub_apply,
          map_sub,w,(polar_skew g k (A O)) y l]
        ring
      · rw [LinearMap.sub_apply,polar_apply,u,w.diagonal,one_smul,zero_smul]
        simp
      · rw [h]; positivity
    have e : g.tensor (A O) k = 0 := by
      rw [v] at h
      simp only [zero_comp,map_zero] at h
      rw [g.tensor_symm]
      nlinarith
    refine ⟨u,n,?_⟩
    rw [sub_eq_zero.mp v]
    exact polar_mode n e
  · intro j
    have h := deficit w u n
    dsimp only at h
    rw [← j.2.2.form j.1,sub_self,zero_comp,map_zero,g.tensor_symm k,j.cross] at h
    linarith

end
end Radar.Maxwell
