import AngularGradient

/-! The polar coordinate identities needed by the fields.
Use two orthonormal spatial directions, with no rank assumption
in the differential formulas. -/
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

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

structure Plane (g : Metric V) (p q : V) : Prop where
  pp : g.dot p p = 1
  pq : g.dot p q = 0
  qq : g.dot q q = 1

theorem tangent_clock (g : Metric V) (p q : V) (x : W) :
    (tangent g p q x).1 = 0 := by simp [tangent,swirl]

theorem tangent_side (g : Metric V) (p q : V) (x : W) :
    g.dot (unit x.2) (tangent g p q x).2 = 0 := by
  simp only [tangent,swirl,coord,Prod.smul_snd,Prod.snd_sub,unit,map_smul,map_sub,
    LinearMap.smul_apply,smul_eq_mul,g.sym x.2 p,g.sym x.2 q]
  ring

theorem tangent_ray (g : Metric V) (p q : V) (x : W) :
    g.tensor (ray x) (tangent g p q x) = 0 := by
  rw [Metric.tensor_apply,tangent_clock,ray,tangent_side,mul_zero,sub_zero]

theorem normal_ray (n : lengthSq g p q x ≠ 0) :
    g.tensor (ray x) (normal g p q x) = -‖x.2‖⁻¹ := by
  simp only [normal,arm,map_smul,map_add,smul_eq_mul,Metric.tensor_apply,ray,unit,coord,
    LinearMap.smul_apply,g.sym x.2 p,g.sym x.2 q]
  unfold lengthSq coord at n ⊢
  field_simp
  ring

theorem tangent_normal (t : Plane g p q) (x : W) :
    g.tensor (tangent g p q x) (normal g p q x) = 0 := by
  simp only [tangent,normal,swirl,arm,map_smul,map_sub,map_add,LinearMap.smul_apply,
    LinearMap.sub_apply,smul_eq_mul,Metric.tensor_apply,g.sym q p,t.pp,t.pq,t.qq]
  ring

theorem symmetric_shear (g : Metric V) (a b u v : W) :
    g.tensor (shear g a b u) v = g.tensor u (shear g a b v) := by
  simp only [shear,LinearMap.add_apply,smulRight_apply,map_add,map_smul,LinearMap.smul_apply,
    smul_eq_mul,g.tensor_symm u]
  ring

theorem inward (n : lengthSq g p q x ≠ 0) :
    shear g (tangent g p q x) (normal g p q x) (ray x) =
      -‖x.2‖⁻¹ • tangent g p q x := by
  simp only [shear,LinearMap.add_apply,smulRight_apply,← g.tensor_symm (ray x),
    tangent_ray,normal_ray n,zero_smul,zero_add]

theorem no_trace [FiniteDimensional ℝ V] (t : Plane g p q) (x : W) :
    trace ℝ (W) (shear g (tangent g p q x) (normal g p q x)) = 0 := by
  rw [shear,map_add,trace_smulRight,trace_smulRight,g.tensor_symm (normal g p q x),
    tangent_normal t,add_zero]

end Cone
end
end Radar.Maxwell
