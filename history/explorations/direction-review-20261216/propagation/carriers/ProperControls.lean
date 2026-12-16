import DirectionDeck
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The sign choices do not hard-code a dimension. All of
them are proper rotations except for an exchange of the two
ends of a one-dimensional bit, separately specified. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

namespace Test
variable {T : Test V P}
local notation "D" => (Module.finrank ℝ V)

def Steering (T : Test V P) [FiniteDimensional ℝ V] :=
  ∀ F : V →ₗ[ℝ] V, (∀ x, ‖F x‖ = ‖x‖) →
    (LinearMap.det F = 1 ∨ D = 1) → ∃ a : P, T.port a = F

variable [FiniteDimensional ℝ V]

theorem Steering.flip (c : T.Steering) (e : Even D ∨ D = 1) : T.Flip := by
  let F := (-1:ℝ) • (LinearMap.id : V →ₗ[ℝ] V)
  have f : ∀ x : V, F x = -x := by simp [F]
  have d : LinearMap.det F = 1 ∨ D = 1 := by
    rcases e with h|h
    · exact Or.inl (by unfold F; rw [LinearMap.det_smul,h.neg_one_pow,LinearMap.det_id,one_mul])
    exact Or.inr h
  obtain ⟨a,b⟩ := c F (fun x => by rw [f,norm_neg]) d
  exact ⟨a,fun x => by rw [b,f]⟩

theorem Steering.poles (c : T.Steering) (g : Metric V) (o : Odd D) : T.Poles g := by
  intro u b
  have z : u ≠ 0 := by intro h;simp [h] at b
  have r : ‖u‖^2 = 1 := (g.square u).symm.trans b
  letI := g.spaceProduct
  obtain ⟨j,s⟩ := o
  haveI : Fact (D = 2*j+1) := ⟨s⟩
  let A := (Submodule.span ℝ ({u} : Set V)).reflection
  have a : LinearMap.det A.toLinearMap = 1 := by
    rw [Submodule.det_reflection,Submodule.finrank_orthogonal_span_singleton (n := 2*j) z,
      (even_two_mul j).neg_one_pow]
  obtain ⟨p,f⟩ := c A.toLinearMap A.norm_map (Or.inl a)
  refine ⟨p,fun x => ?_⟩
  rw [f]
  change A x = _
  unfold A
  rw [Submodule.reflection_singleton_apply]
  change 2 • (g.dot u x / ‖u‖^2) • u - x = _
  rw [r,div_one,two_smul,two_mul,add_smul]

theorem Steering.settings (c : T.Steering) (g : Metric V) : T.Settings g :=
  ⟨c.flip,c.poles g⟩

end Test

end
end Radar.Carrier
