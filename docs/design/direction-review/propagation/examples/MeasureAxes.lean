import MetricResolution
import TraceEstimate

/-! One time axis and any finite number of spatial axes.
The orthonormal basis is used only to prove existence of a
finite contraction. No measurement access is inferred. -/
namespace Radar.Metric
noncomputable section
open scoped ContDiff
open LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V}
local notation "W" => ℝ × V

variable [FiniteDimensional ℝ V]

theorem resolving_space (g : Metric V) :
    ∃ f : Fin (Module.finrank ℝ V) → V, ∀ v, ∑ i, g.dot (f i) v • f i = v := by
  letI := g.spaceProduct
  exact ⟨stdOrthonormalBasis ℝ V,(stdOrthonormalBasis ℝ V).sum_repr'⟩

theorem resolves (g : Metric V) : Nonempty (Resolution g) := by
  obtain ⟨f,h⟩ := g.resolving_space
  refine ⟨inferInstance,Module.finrank ℝ V + 1,
    Fin.cons (α := fun _ => ℝ × V) (1,0) (fun i => (0,f i)),
    Fin.cons (α := fun _ => ℝ) 1 (fun _ => -1),?_⟩
  intro z
  have t := congrArg (LinearMap.inr ℝ ℝ V) (h z.2)
  simp only [map_sum,map_smul,LinearMap.inr_apply] at t
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,tensor_apply,one_mul,map_zero,LinearMap.zero_apply,
    sub_zero,zero_mul,zero_sub,neg_mul,neg_neg,t]
  simp

end
end Radar.Metric
