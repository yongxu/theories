import ShapeDerivative

/-! A rank-one null term contributes zero to the Hessian trace.
Evaluate the remaining trace against a normalized null pair. -/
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
variable {A p} {k l : ℝ × V} {t : ℝ}

theorem Shape.trace (h : A.Shape p x k t) (n : g.tensor k k = 0) (u : g.tensor l k = 1) :
    LinearMap.trace ℝ (W) (A.hess p x) = 4 * A.level p k l x := by
  haveI := p.finite
  have d : A.hess p x = A.level p k l x • LinearMap.id +
      t • (g.tensor k).smulRight k := by
    apply LinearMap.ext
    intro v
    rw [h.value n u,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.smul_apply,smulRight_apply,smul_smul]
  have m : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  rw [d,map_add,map_smul,trace_id,map_smul,trace_smulRight,m,n]
  simp only [smul_eq_mul,mul_zero,add_zero]
  push_cast
  ring

theorem Shape.scalar_change (i : x ∈ F.region)
    (h : A.Shape p x k t) (n : g.tensor k k = 0) (u : g.tensor l k = 1) :
    A.frame.ricci p x l k =
      A.rate x ^ 2 * F.ricci p x l k +
      6 * A.rate x * A.level p k l x - 3 * g.tensor (A.grad p x) (A.grad p x) := by
  rw [A.ricci p i,h.trace n u,h.value n u,u]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,n,u,smul_eq_mul]
  ring

end LocalFrame.Units
end
end Radar
