import SheetInvariant

/-! Read the mass function and the pulse on one section. Necessity
does not assume separability, radial decay, or equality of clocks. -/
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

variable (q : (ℝ × V) → ℝ) (j Λ : ℝ)

def Matches (M : Mass) (f : ℝ → ℝ) :=
  Differentiable ℝ f ∧ (∀ s, HasDerivAt M.value (j*f s^2) s) ∧
  EqOn q (S.strength f) S.zone ∧
  ∀ s r : ℝ, 0 < r → m.value (s,r) = (M.make Λ).value (s,r)

def Data :=
  0 < j ∧ S.active = 2 ∧ (Λ = 0 ∨ S.Full) ∧ ∃ M f, S.Matches m q j Λ M f

variable {S m q j Λ}
open PotentialData

theorem Solution.forces (a : S.Solution m q j Λ) (i : x ∈ S.zone) (lit : q x ≠ 0) :
    S.Data m q j Λ := by
  have n := a.active_two i lit
  have u (z) (h : z ∈ S.zone) := (S.light_iff m n _ _ _).mp (a.source h)
  obtain ⟨f,d,r⟩ := S.of_free m q a.regular a.free
  refine ⟨a.positive,n,(u x i).2.2.2,extracted m Λ,f,d,?_,r,
    S.determined m Λ n (fun z h => (u z h).2.1)⟩
  intro s
  have y := S.at_positive s one_pos
  have b := (u _ y).1
  rw [r y,J,strength,S.at_phase,δ,S.at_radius,S.at_coord,inv_one,mul_one,mul_one] at b
  have h := (section_deriv ((m.smooth (s,1) one_pos).differentiableAt (by simp))).1
  rw [b] at h
  exact h.sub_const (Λ/6)

end Sheet
end
end Radar.Optics
