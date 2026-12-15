import IntegrateRate
import Isotropic
import Vacuum

/-! All positive reciprocal length factors on a connected open
Minkowski patch that pass the vacuum tests. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

theorem vacuum_of_profile {c r : ℝ} {u : W}
    (z : ∀ y ∈ A.region, A.rate y = potential g u c y + r) :
    A.frame.Vacuum p (3*(2*r*c - g.tensor u u)) := by
  intro y h
  have a := A.gradient_profile p z
  rw [a.ricci p h (profile_derivative u c y)]
  have eq : 2*A.rate y*c - g.tensor (profile u c y) (profile u c y) =
      2*r*c - g.tensor u u := by
    rw [z y h]
    simp only [profile,potential,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,g.tensor_symm y u]
    ring
  rw [eq]

theorem vacuum_classification (live : A.region.Nonempty) (Λ : ℝ) :
    A.frame.Vacuum p Λ ↔ ∃ (c : ℝ) (u : W) (r : ℝ),
      (∀ y ∈ A.region, A.rate y = potential g u c y + r) ∧
      Λ = 3*(2*r*c - g.tensor u u) := by
  constructor
  · intro h
    obtain ⟨c,u,r,z⟩ := A.shape p (by
      intro y hy i
      simp [h y hy,(p.lightlike i).2])
    have t := A.vacuum_of_profile p z
    obtain ⟨y,hy⟩ := live
    have eq := (h y hy).symm.trans (t y hy)
    refine ⟨c,u,r,z,?_⟩
    simpa [g.clock_unit] using LinearMap.congr_fun (LinearMap.congr_fun eq (1,0)) (1,0)
  · rintro ⟨c,u,r,z,rfl⟩
    exact A.vacuum_of_profile p z

theorem vacuum_test (live : A.region.Nonempty) (K : Horizon.Constants)
    {α : ℝ} {s : ℕ → ℝ} (pos : 0 < α) (past : Tendsto s atTop (𝓝[<] (0:ℝ))) :
    A.frame.NineGaps p 0 K α s ↔ ∃ (c : ℝ) (u : W) (r : ℝ),
      ∀ y ∈ A.region, A.rate y = potential g u c y + r := by
  rw [A.frame.vacuum_gaps p K pos past live]
  constructor
  · rintro ⟨Λ,a,_⟩
    obtain ⟨c,u,r,t,_⟩ := (A.vacuum_classification p live Λ).mp a
    exact ⟨c,u,r,t⟩
  · rintro ⟨c,u,r,t⟩
    have z := A.vacuum_of_profile p t
    refine ⟨_,z,fun Λ a => ?_⟩
    obtain ⟨y,hy⟩ := live
    have eq := (a y hy).symm.trans (z y hy)
    simpa [g.clock_unit] using LinearMap.congr_fun (LinearMap.congr_fun eq (1,0)) (1,0)

end
end Radar.Ruler
