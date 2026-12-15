import RateCurvature

/-! Take the operator trace in the four-dimensional frame.
The coefficient of the Hessian comes from the two transverse directions. -/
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

open LinearMap

theorem radial (i : x ∈ F.region) (v w : W) :
    A.frame.radial p x v w = A.rate x ^ 2 • F.radial p x v w +
      A.rate x • (g.tensor v w • A.hess p x -
        ((g.tensor w).comp (A.hess p x)).smulRight v -
        ((g.tensor w).smulRight (A.hess p x v) -
          g.tensor (A.hess p x v) w • LinearMap.id)) +
      g.tensor (A.grad p x) (A.grad p x) •
        ((g.tensor w).smulRight v - g.tensor v w • LinearMap.id) := by
  apply LinearMap.ext
  intro u
  change A.frame.riem p x u v w = _
  rw [A.curvature p i]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smulRight_apply,
    comp_apply,LinearMap.id_apply,g.tensor_symm w u,g.tensor_symm w (A.hess p x u)]
  rfl

theorem ricci (i : x ∈ F.region) (v w : W) :
    A.frame.ricci p x v w = A.rate x ^ 2 * F.ricci p x v w +
      A.rate x * (trace ℝ (W) (A.hess p x) * g.tensor v w + 2 * g.tensor (A.hess p x v) w) -
      3 * g.tensor (A.grad p x) (A.grad p x) * g.tensor v w := by
  haveI := p.finite
  have m : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  rw [A.frame.ricci_trace,F.ricci_trace,A.radial p i]
  simp only [map_add,map_sub,map_smul,trace_smulRight,trace_id,m,smul_eq_mul,
    comp_apply,g.tensor_symm w (A.hess p x v),g.tensor_symm w v]
  norm_num
  ring

end LocalFrame.Units
end
end Radar
