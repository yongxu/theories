import LorentzBasis
import Mathlib.LinearAlgebra.Trace

/-! A finite signed sum resolving the identity is enough to
raise indices and take traces. No cardinality is specified.
The original three spatial axes give one such resolution. -/
namespace Radar.Metric
noncomputable section
open scoped ContDiff
open LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V}
local notation "W" => ℝ × V

structure Resolution (g : Metric V) where
  finite : FiniteDimensional ℝ V
  size : ℕ
  axis : Fin size → ℝ × V
  weight : Fin size → ℝ
  expand : ∀ z, ∑ i, (weight i * g.tensor (axis i) z) • axis i = z

class Resolves (g : outParam (Metric V)) (P : Sort*) where
  data : P → Resolution g

instance : Resolves g (Resolution g) := ⟨fun x => x⟩

instance : Resolves g (g.Basis3 e a b) where
  data p := {
    finite := p.finite
    size := 4
    axis := ![(1,0),(0,e),(0,a),(0,b)]
    weight := ![1,-1,-1,-1]
    expand := by
      intro z
      conv_rhs => rw [p.expand_four z]
      simp [Fin.sum_univ_succ,tensor_apply,add_assoc] }

namespace Resolution
variable (r : Resolution g)

def raise (f : W → ℝ) : W := ∑ i, (r.weight i * f (r.axis i)) • r.axis i

theorem lower (f : W →ₗ[ℝ] ℝ) (v : W) : g.tensor (r.raise f) v = f v := by
  conv_rhs => rw [← r.expand v]
  simp only [raise,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def diagonal (f : W → ℝ) : ℝ := ∑ i, r.weight i * f (r.axis i)

theorem contract (A : Module.End ℝ (W)) :
    LinearMap.trace ℝ (W) A = r.diagonal (fun i => g.tensor (A i) i) := by
  haveI := r.finite
  have h : A = ∑ i, r.weight i • (g.tensor (r.axis i)).smulRight (A (r.axis i)) := by
    apply LinearMap.ext
    intro v
    conv_lhs => rw [← r.expand v]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smulRight_apply,smul_smul]
  conv_lhs => rw [h]
  simp only [diagonal,map_sum,map_smul,trace_smulRight,smul_eq_mul,g.tensor_symm _ (A _)]

end Resolution
end
end Radar.Metric
