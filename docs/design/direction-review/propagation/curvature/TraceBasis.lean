import MetricResolution

/-! Trace and contraction with an arbitrary finite resolution.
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

namespace Resolution
variable (r : Resolution g)

include r in
theorem raise_map (Q : Form (W)) :
    ∃ A : Module.End ℝ (W), ∀ u v, g.tensor (A u) v = Q u v := by
  let A : Module.End ℝ (W) := {
    toFun := fun u => r.raise (Q u)
    map_add' := by
      intro u v
      apply g.nondegenerate
      intro w
      rw [r.lower,map_add g.tensor,LinearMap.add_apply,r.lower,r.lower,map_add Q,
        LinearMap.add_apply]
    map_smul' := by
      intro c u
      apply g.nondegenerate
      intro w
      rw [r.lower,map_smul g.tensor,LinearMap.smul_apply,r.lower,map_smul Q,
        LinearMap.smul_apply,RingHom.id_apply] }
  exact ⟨A,fun u v => r.lower _ v⟩

include r in
theorem cancel (A : Module.End ℝ (W))
    (skew : ∀ u v, g.tensor (A u) v + g.tensor u (A v) = 0) (Q : Form (W)) :
    r.diagonal (fun u => Q (A u) u + Q u (A u)) = 0 := by
  haveI := r.finite
  obtain ⟨B,h⟩ := r.raise_map Q
  have eq : (fun u => Q (A u) u + Q u (A u)) =
      (fun u => g.tensor ((B.comp A - A.comp B) u) u) := by
    funext u
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub g.tensor,LinearMap.sub_apply]
    rw [← h,← h]
    linarith [skew (B u) u]
  rw [eq,← r.contract,map_sub,LinearMap.trace_comp_comm',sub_self]

end Resolution

include p in
theorem Basis3.diagonal_eq (f : W → ℝ) :
    (Resolves.data (g := g) p).diagonal f = diagonal e a b f := by
  change (∑ i : Fin 4, ![1,-1,-1,-1] i * f (![ (1,0),(0,e),(0,a),(0,b)] i)) = _
  simp [Fin.sum_univ_succ,diagonal]
  ring

include p in
theorem Basis3.trace (A : Module.End ℝ (W)) :
    LinearMap.trace ℝ (W) A = diagonal e a b (fun u => g.tensor (A u) u) := by
  rw [← p.diagonal_eq]
  exact (Resolves.data (g := g) p).contract A

include p in
theorem Basis3.raise_map (Q : Form (W)) :
    ∃ A : Module.End ℝ (W), ∀ u v, g.tensor (A u) v = Q u v :=
  (Resolves.data (g := g) p).raise_map Q

include p in
theorem Basis3.cancel (A : Module.End ℝ (W))
    (skew : ∀ u v, g.tensor (A u) v + g.tensor u (A v) = 0) (Q : Form (W)) :
    diagonal e a b (fun u => Q (A u) u + Q u (A u)) = 0 := by
  rw [← p.diagonal_eq]
  exact (Resolves.data (g := g) p).cancel A skew Q

end
end Radar.Metric
