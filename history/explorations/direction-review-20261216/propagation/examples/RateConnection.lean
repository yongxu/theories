import RateGradient
import ScaleCurvature

/-! Levi-Civita connection of a rescaled frame. Both the
initial frame and the reciprocal scale may vary. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

theorem frame_deriv (i : x ∈ F.region) (u v : W) :
    A.frame.D u A.frame.vec x v =
      A.rate x • (A.rate x • F.D u F.vec x v + F.D u A.rate x • F.vec x v) := by
  have h : ContDiffAt ℝ ∞ F.vec x := F.smooth _ i
  have k : ContDiffAt ℝ ∞ A.frame.vec x := A.frame.smooth _ i
  rw [A.D_scale,ContinuousLinearMap.smul_apply,← F.D_fixed k,
    F.D_congr i (g := fun y => A.rate y • F.vec y v) (fun y _ => A.vec y v),
    times F (A.smooth i) (h.clm_apply contDiffAt_const),F.D_fixed h]

theorem bracket (i : x ∈ F.region) (u v : W) :
    A.frame.bracket x u v = A.rate x • F.bracket x u v +
      g.tensor (A.grad p x) u • v - g.tensor (A.grad p x) v • u := by
  apply (A.frame.move x).injective
  change A.frame.vec x _ = A.frame.vec x _
  rw [A.frame.bracket_eq,A.frame_deriv i,A.frame_deriv i,A.vec]
  simp only [map_sub,map_add,map_smul,F.bracket_eq,A.gradient p]
  module

theorem omega (i : x ∈ F.region) (u v : W) :
    A.frame.omega p x u v = A.rate x • F.omega p x u v +
      (g.tensor u v • A.grad p x - g.tensor (A.grad p x) v • u) := by
  apply g.nondegenerate
  intro w
  rw [A.frame.omega_apply,A.frame.connection_eq,F.omega_apply]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,F.connection_eq]
  simp only [koszul,A.bracket p i,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,g.tensor_symm v u,
    g.tensor_symm w u,g.tensor_symm w v]
  ring

end LocalFrame.Units
end
end Radar
