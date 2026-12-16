import ScaleCurvature

/-! If the derivative of the gradient is scalar, compute every
curvature component and contract it using the measured frame. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}
variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)

include d in
theorem Gradient.isotropic (h : x ∈ A.region) {c : ℝ}
    (j : ∀ z, fderiv ℝ B x z = c • z)
    (u v w : W) : A.frame.riem p x u v w =
    (g.tensor (B x) (B x) - 2*A.rate x*c) • (g.tensor u w • v - g.tensor v w • u) := by
  have s (z : W) : A.frame.D z B x = A.rate x • c • z := by
    rw [LocalFrame.D,A.vec h,map_smul,j]
  rw [d.curvature p h]
  simp only [s,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem contract_space_form {c : ℝ} {F : LocalFrame (ℝ × V) (ℝ × V)}
    (j : ∀ u v w, F.riem p x u v w =
      c • (g.tensor u w • v - g.tensor v w • u)) :
    F.ricci p x = (-3*c) • g.tensor := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  have f := congrArg (fun y => g.tensor v y) (p.resolve w)
  simp only [Metric.raised,map_sub,map_smul,smul_eq_mul] at f
  have ea : g.tensor (0,e) (0,e) = -1 := by simp [Metric.tensor_apply,p.ee]
  have aa : g.tensor (0,a) (0,a) = -1 := by simp [Metric.tensor_apply,p.aa]
  have bb : g.tensor (0,b) (0,b) = -1 := by simp [Metric.tensor_apply,p.bb]
  rw [F.ricci_diagonal p p,Metric.diagonal]
  simp only [j,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
    ea,aa,bb,g.clock_unit,g.tensor_symm (1,0) w,g.tensor_symm (0,e) w,
    g.tensor_symm (0,a) w,g.tensor_symm (0,b) w]
  linarith only [congrArg (fun t => c*t) f]

include d in
theorem Gradient.ricci (h : x ∈ A.region) {c : ℝ} (j : ∀ z, fderiv ℝ B x z = c • z) :
    A.frame.ricci p x = (3*(2*A.rate x*c - g.tensor (B x) (B x))) • g.tensor := by
  rw [contract_space_form p (d.isotropic p h j)]
  congr 1
  ring

end
end Radar.Ruler
