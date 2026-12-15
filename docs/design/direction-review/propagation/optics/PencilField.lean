import PencilRates

/-! An exact source-free test field on an open five-dimensional
region. The two contributions to closure cancel. In the second
equation the nonzero ordinary divergence cancels the metric term. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {l : ℝ × V} {s t : ℝ}

theorem fan_closed (g : Metric V) (k l a : W) (s : ℝ) :
    Closed g (fan_derivative g k l a s) := by
  intro u v w
  simp only [fan_derivative,symbol,smulRight_apply,polar_apply,map_smul,map_add,map_sub,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ V]
namespace Pencil
variable (p : Pencil g k l a)
include p

theorem current (s : ℝ) (v : W) :
    trace ℝ (W) (fan_derivative g k l a s v) = (s^2)⁻¹ * g.tensor a v := by
  simp only [fan_derivative,symbol,map_smul,map_add,trace_smulRight,polar_apply,map_sub,
    smul_eq_mul,g.tensor_symm l k,g.tensor_symm l a,g.tensor_symm a k,
    p.kl,p.al,p.beam.2.1]
  ring

omit [FiniteDimensional ℝ V] in
theorem term (s : ℝ) (v : W) :
    g.tensor (s⁻¹ • l) ((s⁻¹ • polar g k a : Op) v) = -(s^2)⁻¹ * g.tensor a v := by
  simp only [polar_apply,LinearMap.smul_apply,map_smul,map_sub,
    smul_eq_mul,g.tensor_symm l k,g.tensor_symm l a,p.kl,p.al,← inv_pow]
  ring

theorem field (pos : 0 < depth g l x) (rank : Module.finrank ℝ (W) = 5) :
    FreeAt g (depth g l) (fan g k l a) x := by
  have d := depth_gradient pos
  have j := p.move x
  have z : Skew g (fan g k l a x) := (polar_skew g _ _).scale _
  apply (((fan_rate pos k a).revise d).read d z).mpr
  refine ⟨revised_closed _ z _ (fan_closed _ _ _ _ _),fun v => ?_⟩
  rw [source z,j.current,fan,j.term,rank]
  norm_num

end Pencil
end
end Radar.Maxwell
