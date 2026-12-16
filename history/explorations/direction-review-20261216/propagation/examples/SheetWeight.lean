import SheetUniform
import RayTests

/-! An arbitrary replacement of radiation strength is allowed.
Determine its weight at every event as well as the common scale. -/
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

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem ray (p : g.Basis3 e a b) (i : x ∈ S.zone) :
    (S.frame m).AlongRay p x S.k (2*j * q x^2) := by
  have r := (S.equation m p _ _ _).mpr d.gravity
  apply LocalFrame.ray_tests p i (((S.frame m).patch p).gives_nine p r)
  intro u v
  rw [S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,mul_assoc]

variable {R : (ℝ × V) → ℝ}
    (src : ∀ y ∈ S.zone, A.frame.AlongRay p y S.k (R y))
    (off : ∀ y ∈ S.zone, q y = 0 → R y = 0)

include src in
theorem aligned : S.Aligned m p A := by
  intro y i
  exact ⟨_,A.shape p i S.k (d.ray p i) (src y i)⟩

include src off in
theorem proportional (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S.zone, A.rate y = c ∧ R y = c^2 * (2*j * q y^2) := by
  have a := d.aligned src
  obtain ⟨c,r⟩ := d.uniform i lit a (by
    intro y t h
    have z := A.shape p t S.k (d.ray p t) (src y t)
    simpa [h,off y t h] using z)
  refine ⟨c,(r x i) ▸ A.pos x,fun y t => ⟨r y t,?_⟩⟩
  by_cases l : q y = 0
  · simp [l,off y t l]
  have u := (d.flat_jet t l a).2
  obtain ⟨z,b⟩ := A.shape p t S.k (d.ray p t) (src y t)
  have k := congrArg S.β (b S.l)
  rw [u,map_zero,map_add,map_smul,map_smul,S.ll,S.lk,smul_eq_mul,smul_eq_mul,
    show g.tensor S.k S.l = 1 from S.kl,mul_one,mul_zero,zero_add,mul_one] at k
  rw [← r y t]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp k.symm).resolve_right
    (mul_pos zero_lt_two (A.pos y)).ne')

end Solution
end Sheet
end
end Radar.Optics
