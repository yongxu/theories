import ScaleCurvature

/-! A direct null focusing computation. Only the second derivative
of the ruler in the indicated direction contributes. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}
variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)
include d

theorem Gradient.tide (h : x ∈ A.region) (k : W) (null : g.tensor k k = 0)
    (v : V) (vv : g.dot v v = 1) (perp : g.dot k.2 v = 0) :
    A.frame.tide p x k v v = g.tensor (A.frame.D k B x) k := by
  have t : g.tensor k (0,v) = 0 := by simp [Metric.tensor_apply,perp]
  have z : g.tensor (0,v) k = 0 := (g.tensor_symm _ _).trans t
  have m : g.tensor (0,v) (0,v) = -1 := by simp [Metric.tensor_apply,vv]
  rw [LocalFrame.tide,d.curvature p h,null,z]
  simp only [map_smul,map_sub,map_add,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.add_apply,smul_eq_mul,t,m]
  ring

theorem Gradient.focus (h : x ∈ A.region) (k : W) (one : k.1 = 1)
    (null : g.tensor k k = 0) :
    A.frame.ricci p x k k = 2 * A.rate x * g.tensor (fderiv ℝ B x k) k := by
  have nn : g.dot k.2 k.2 = 1 := by
    rw [Metric.tensor_apply,one] at null
    linarith
  obtain ⟨v,w,q⟩ := p.extend_unit nn
  rw [A.frame.screen_trace p h one q,d.tide p h k null v q.aa q.ea,
    d.tide p h k null w q.bb q.eb,LocalFrame.D,A.vec h,map_smul,map_smul g.tensor,
    LinearMap.smul_apply,smul_eq_mul]
  ring

end
end Radar.Ruler
