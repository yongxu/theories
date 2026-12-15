import SheetAxis

/-! The only possible variation of the trace occurs where the
original source is dark and the comparison source is lit. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {S m}

variable {p : g.Basis3 e a b} {A : (S.frame m).Units}
  {q R : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem constant_rest (n : S.active = 2)
    (src : ∀ y ∈ S.zone, A.frame.AlongRay p y S.k (R y))
    (later : ∀ y ∈ S.zone, q y = 0 → R y ≠ 0 →
      ∃ v : W, Future v ∧ g.tensor v v = 1 ∧
        A.frame.D v (fun z => A.frame.ricci p z S.l S.k) y = 0) :
    ∃ L, ∀ y ∈ S.zone, A.frame.ricci p y S.l S.k = L := by
  apply (A.frame.patch p).constant_from_gradient
    (f := fun y => A.frame.ricci p y S.l S.k)
  · exact fun _ i => A.frame.ricci_differentiable p _ i _ _
  intro y i v
  change A.frame.D v (fun z => A.frame.ricci p z S.l S.k) y = 0
  rw [side_slope src i v]
  apply mul_eq_zero_of_right
  by_cases r : q y = 0 ∧ R y ≠ 0
  · obtain ⟨u,f,t,z⟩ := later y i r.1 r.2
    rw [side_slope src i u] at z
    exact (mul_eq_zero.mp z).resolve_left (S.phase_ne_zero f t)
  have h := d.aligned src
  have z : A.Shape p y S.k 0 := by
    by_cases lit : q y = 0
    · have dark := not_ne_iff.mp (fun k => r ⟨lit,k⟩)
      simpa only [dark,lit,sq,mul_zero,sub_zero,zero_div] using
        A.shape p i S.k (d.ray p i) (src y i)
    refine ⟨0,fun u => ?_⟩
    rw [(d.flat_jet i lit h).2 u,zero_smul,zero_mul,zero_smul,add_zero]
  rw [A.D_scale,d.trace_flow n h i z,mul_zero,zero_mul,smul_zero]

end Solution
end Sheet
end
end Radar.Optics
