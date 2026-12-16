import TiltedEnergy
import RayTrace

/-! The transverse trace vanishes. All the added null curvature
is accounted for by the very field used in the Maxwell test. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

theorem tilt_trace (i : x ∈ S.zone) (past : S.α x < 0) :
    trace ℝ (W) ((gauge S o d p).hess p x) = 0 := by
  have h : (gauge S o d p).hess p x =
      change (phase S o d x) • (g.tensor (K S o x)).smulRight (K S o x) := by
    apply LinearMap.ext
    intro v
    rw [hessian_here S o d p i past,LinearMap.smul_apply,smulRight_apply,smul_smul]
  rw [h,map_smul,trace_smulRight,normal,smul_zero]

theorem ricci_early (n : S.active = 2) (i : x ∈ S.zone) (past : S.α x < 0) (v w : W) :
    (gauge S o d p).frame.ricci p x v w =
      2 * magnitude S o d x ^ 2 * g.tensor (K S o x) v * g.tensor (K S o x) w := by
  rw [(gauge S o d p).ricci p i,Dark.incoming S p n i,
    (off S i past.le).2.2,tilt_trace S o d p i past,hessian_here S o d p i past,
    gradient_here S o d p i past,square S o d p i]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,normal]
  ring

theorem half_early (n : S.active = 2) (i : x ∈ S.zone) (past : S.α x < 0) :
    Patch.halfTrace e a b ((gauge S o d p).frame.ricci p) x = 0 := by
  have h := LocalFrame.ray_half p (F := (gauge S o d p).frame) (x := x)
    (j := 2*magnitude S o d x^2) (L := 0) (normal S o x) (by
      intro v w
      rw [ricci_early S o d p n i past,zero_mul,zero_add])
  rwa [mul_zero] at h

end SideWave
end
end Radar.Optics
