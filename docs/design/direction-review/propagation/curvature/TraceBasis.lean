import LorentzBasis
import Mathlib.LinearAlgebra.Trace

/-! Trace and contraction in the measured orthonormal basis.
The operator trace gives independence of the resolving directions.
The change of the basis cancels in pairs for a skew connection. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
local notation "W" => ℝ × V

def diagonal (e a b : V) (f : (W) → ℝ) : ℝ :=
  f (1,0) - f (0,e) - f (0,a) - f (0,b)

include p in
theorem Basis3.resolve (z : W) : raised e a b (g.tensor z) = z := by
  apply g.nondegenerate
  intro w
  exact p.lower _ w

include p in
theorem Basis3.trace (A : Module.End ℝ (W)) :
    LinearMap.trace ℝ (W) A = diagonal e a b (fun u => g.tensor (A u) u) := by
  haveI := p.finite
  let r (v : W) := (g.tensor v).smulRight (A v)
  have eq : A = r (1,0) - r (0,e) - r (0,a) - r (0,b) := by
    apply LinearMap.ext
    intro z
    conv_lhs => rw [← p.resolve z]
    simp only [raised,map_sub,map_smul,r,LinearMap.sub_apply,LinearMap.smulRight_apply]
    simp only [g.tensor_symm z]
  conv_lhs => rw [eq]
  simp only [diagonal,r,map_sub,LinearMap.trace_smulRight,g.tensor_symm _ (A _)]

include p in
theorem Basis3.raise_map (Q : Form (W)) :
    ∃ A : Module.End ℝ (W), ∀ u v, g.tensor (A u) v = Q u v := by
  let A : Module.End ℝ (W) := {
    toFun := fun u => raised e a b (Q u)
    map_add' := by
      intro u v
      apply g.nondegenerate
      intro w
      rw [p.lower,map_add g.tensor,LinearMap.add_apply,p.lower,p.lower,map_add Q,
        LinearMap.add_apply]
    map_smul' := by
      intro c u
      apply g.nondegenerate
      intro w
      rw [p.lower,map_smul g.tensor,LinearMap.smul_apply,p.lower,map_smul Q,
        LinearMap.smul_apply,RingHom.id_apply] }
  exact ⟨A,fun u v => p.lower _ v⟩

include p in
theorem Basis3.cancel (A : Module.End ℝ (W))
    (skew : ∀ u v, g.tensor (A u) v + g.tensor u (A v) = 0) (Q : Form (W)) :
    diagonal e a b (fun u => Q (A u) u + Q u (A u)) = 0 := by
  haveI := p.finite
  obtain ⟨B,h⟩ := p.raise_map Q
  have eq : (fun u => Q (A u) u + Q u (A u)) =
      (fun u => g.tensor ((B.comp A - A.comp B) u) u) := by
    funext u
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub g.tensor,LinearMap.sub_apply]
    rw [← h,← h]
    linarith [skew (B u) u]
  rw [eq,← p.trace,map_sub,LinearMap.trace_comp_comm',sub_self]

end
end Radar.Metric
