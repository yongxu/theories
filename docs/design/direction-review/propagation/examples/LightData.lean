import Ruler

/-! The ambiguity persists for all causal tracks and for light
geodesics. The local time comparison does see the new scale. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

theorem future (g : Metric V) (h : x ∈ A.region) (v : W) :
    A.frame.causal g x v ↔ Future v := by
  rw [A.frame.causal_iff,A.back h]
  have o := inv_pos.mpr (A.positive x h)
  simp only [Future,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,
    abs_of_pos o,smul_eq_mul,mul_le_mul_iff_right₀ o]

theorem cones (g : Metric V) : A.comparison.SameCones g := by
  intro x hx v
  change A.flat.frame.causal g x v ↔ A.frame.causal g x (fderiv ℝ id x v)
  rw [fderiv_id,ContinuousLinearMap.id_apply,A.flat.future g hx,A.future g hx]

theorem paths (g : Metric V) (v w : W) :
    LocalFrame.Joined A.region (A.flat.frame.causal g) v w ↔
    LocalFrame.Joined A.region (A.frame.causal g) v w := by
  have eq (y) (hy : y ∈ A.region) (z) : A.flat.frame.causal g y z ↔ A.frame.causal g y z :=
    (A.flat.future g hy z).trans (A.future g hy z).symm
  exact ⟨LocalFrame.Joined.agree eq,LocalFrame.Joined.agree fun y h z => (eq y h z).symm⟩

theorem light (h : x ∈ A.region) (u : W) (null : g.tensor u u = 0) :
    A.comparison.SamePath p p x u :=
  (A.cones g).light p p h u null

theorem comparison_factor (g : Metric V) (h : x ∈ A.region) :
    A.comparison.factor g x = ((A.rate x)⁻¹)^2 := by
  rw [Overlap.factor,A.matrix h,map_smul g.tensor,LinearMap.smul_apply,map_smul,g.clock_unit]
  simp [sq]

theorem value (g : Metric V) (h : x ∈ A.region) (v w : W) :
    A.frame.metricAt g x v w = ((A.rate x)⁻¹)^2 * g.tensor v w := by
  rw [A.frame.metric_read,A.back h,A.back h,map_smul g.tensor,LinearMap.smul_apply,map_smul]
  simp [sq,mul_assoc]

end
end Radar.Ruler
