import RateDerivative

/-! The change in Riemann curvature for any smooth rate on
a moving Lorentz frame. We use the original frame for the Hessian. -/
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

theorem curvature (i : x ∈ F.region) (u v w : W) :
    A.frame.riem p x u v w =
      A.rate x ^ 2 • F.riem p x u v w +
      A.rate x • ((g.tensor v w • A.hess p x u - g.tensor (A.hess p x u) w • v) -
        (g.tensor u w • A.hess p x v - g.tensor (A.hess p x v) w • u)) +
      g.tensor (A.grad p x) (A.grad p x) • (g.tensor u w • v - g.tensor v w • u) := by
  have m (r s t : W) : g.tensor (F.omega p x r s) t = -g.tensor s (F.omega p x r t) :=
    eq_neg_of_add_eq_zero_left (F.metric p x r s t)
  rw [riem,riem,A.derivative p i,A.derivative p i]
  simp only [A.omega p i,A.bracket p i,← F.torsion p, A.hess_apply]
  simp only [map_add,map_sub,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,g.tensor_symm v u,
    g.tensor_symm u (A.grad p x),g.tensor_symm v (A.grad p x),m]
  module

end LocalFrame.Units
end
end Radar
