import AngularIdentities
import WedgeChange
import Superpose

/-! A radial null field from an angular gradient, on the
open set where both the radius and the plane projection are
nonzero. Its coordinate divergence can be canceled by the
change of physical scale in any dimension. -/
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

def wave (g : Metric V) (p q : V) (x : W) := Maxwell.polar g (ray x) (tangent g p q x)

def frozen (x : W) := ‖x.2‖⁻¹

theorem frozen_scale (g : Metric V) (h : x.2 ≠ 0) :
    Gradient g frozen x (‖x.2‖⁻¹ • axis x) := by
  have n := norm_pos_iff.mpr h
  refine ⟨inv_pos.mpr n,fun u => ?_⟩
  convert (radius_rate g h u).inv (by simpa using n.ne') using 1
  rw [frozen,map_smul,LinearMap.smul_apply,smul_eq_mul,Metric.tensor_apply,axis]
  simp only [zero_mul,zero_sub,zero_smul,add_zero]
  field_simp

def Allowed (x b : W) :=
  Module.finrank ℝ (W) = 4 ∨ b = ‖x.2‖⁻¹ • axis x

variable [FiniteDimensional ℝ V]

theorem current (a : Plane g p q) (h : x.2 ≠ 0) (n : lengthSq g p q x ≠ 0) (v : W) :
    trace ℝ (W) (change g (ray x) (tangent g p q x) (spread g x)
      (shear g (tangent g p q x) (normal g p q x)) v) =
        -((Module.finrank ℝ (W) : ℝ)-4)*‖x.2‖⁻¹*g.tensor (tangent g p q x) v := by
  rw [divergence,no_trace a,sum g h,inward n,
    lateral (tangent_clock g p q x) (tangent_side g p q x),
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,g.tensor_symm v]
  ring

omit [FiniteDimensional ℝ V] in
theorem admitted (allow : Allowed x b) (h : x.2 ≠ 0) (p q : V) (v : W) :
    ((Module.finrank ℝ (W) : ℝ)-4)*g.tensor b (wave g p q x v) =
      ((Module.finrank ℝ (W) : ℝ)-4)*‖x.2‖⁻¹*g.tensor (tangent g p q x) v := by
  rcases allow with y|y
  · simp [y]
  have zero : g.tensor (axis x) (tangent g p q x) = 0 := by
    simp [axis,Metric.tensor_apply,tangent_side]
  have s : g.tensor (axis x) (ray x) = -1 := by
    simp [axis,ray,Metric.tensor_apply,g.dot_unit h]
  simp only [y,wave,polar_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,zero,s]
  ring

theorem lit (a : Plane g p q) (h : x.2 ≠ 0) (n : lengthSq g p q x ≠ 0)
    (d : Gradient g r x b) (allow : Allowed x b) : Lit g r (wave g p q) x (ray x) := by
  have null : g.tensor (ray x) (ray x) = 0 := by
    simp [ray,Metric.tensor_apply,g.dot_unit h]
  rw [lit_iff]
  refine ⟨?_,paired _ _,null,polar_mode null ((g.tensor_symm _ _).trans (tangent_ray g p q x))⟩
  refine solved d (polar_skew _ _ _) (derivative (rate g h) (tangent_deriv n))
    (closed _ _ (symmetric g x) (symmetric_shear g _ _)) ?_
  intro v
  rw [current a h n,admitted allow h]
  ring

end Cone
end
end Radar.Maxwell
