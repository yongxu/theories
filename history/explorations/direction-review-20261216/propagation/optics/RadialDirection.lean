import PhysicalEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The outgoing family of light cones of a fixed spatial
station. Obtain the transverse derivative directly from the
light direction, with no list of screen axes. -/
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

def ray (x : W) : W := (1,unit x.2)
def axis (x : W) : W := (0,unit x.2)

def spread (g : Metric V) (x : W) : (Op) :=
  ‖x.2‖⁻¹ • (LinearMap.id - (g.tensor O).smulRight O +
    (g.tensor (axis x)).smulRight (axis x))

theorem spread_apply (g : Metric V) (x u : W) :
    spread g x u = (0,‖x.2‖⁻¹ • g.residual (unit x.2) u.2) := by
  ext <;> simp [spread,axis,Metric.tensor_apply,Metric.residual,sub_eq_add_neg]

theorem radius_rate (g : Metric V) (h : x.2 ≠ 0) (u : W) :
    HasDerivAt (fun t : ℝ => ‖(x+t • u).2‖) (g.dot (unit x.2) u.2) 0 := by
  letI := g.spaceProduct
  have m : HasDerivAt (fun t : ℝ => (x+t • u).2) u.2 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u.2).const_add x.2)
  have n := norm_ne_zero_iff.mpr h
  have z := m.norm_sq.sqrt (by simp [n])
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _)] at z
  convert z using 1
  change g.dot (unit x.2) u.2 = 2*g.dot x.2 u.2 / (2*‖x.2‖)
  rw [unit,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

theorem rate (g : Metric V) (h : x.2 ≠ 0) (u : W) :
    HasDerivAt (fun t : ℝ => ray (x+t • u)) (spread g x u) 0 := by
  have n := norm_ne_zero_iff.mpr h
  have m : HasDerivAt (fun t : ℝ => (x+t • u).2) u.2 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u.2).const_add x.2)
  have d := ((radius_rate g h u).inv (by simpa using n)).smul m
  rw [spread_apply]
  refine (hasDerivAt_const _ (1:ℝ)).prodMk ?_
  convert d using 1
  simp only [zero_smul,add_zero,Metric.residual,unit,smul_sub,smul_smul,Pi.inv_apply,div_eq_mul_inv,← inv_pow]
  module

theorem along (e : V) (ee : ‖e‖ = 1) (h : 0 < t) :
    ray (t • ((1,e):W)) = (1,e) := by
  simp [ray,unit,norm_smul,ee,abs_of_pos h,inv_smul_smul₀ h.ne']

end Cone
end
end Radar.Maxwell
