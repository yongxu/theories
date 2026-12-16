import SheetMixed
import SheetScalar

/-! Where mass or light is present the gradient already
vanishes. Else the longitudinal tide is determined by the
cosmological term. Keep the conclusion pointwise at boundaries. -/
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

variable (n : S.active = 2) (h : S.Aligned m p A)
include n h

theorem mixed_read (i : x ∈ S.zone) :
    S.pol ((S.frame m).riem p x S.a S.l (A.grad p x)) =
      -(Λ/3) * S.β (A.grad p x) := by
  have z : A.grad p x = 0 ∨ (S.J m x = 0 ∧ S.cross m x = Λ/3) := by
    by_cases light : q x ≠ 0
    · exact Or.inl (d.flat_jet i light h).1
    have c := (S.light_iff m n _ _ _).mp (d.source i)
    have b₁ := c.2.2.1
    rw [baseRic,n] at b₁
    by_cases a₁ : S.bb m x = S.cross m x
    · exact Or.inr ⟨by simp [c.1,not_ne_iff.mp light],by linarith⟩
    refine Or.inl (h.no_shift i ((S.all_four n).mpr
      (show g.Three from ⟨e,a,b,p⟩).spacetime) ?_).1
    have r : ContinuousAt (S.cross m) x :=
      (S.b_smooth m i).continuousAt.mul (S.delta_smooth i).continuousAt
    have t : S.cross m x ≠ Λ/3 := by intro e;apply a₁;linarith
    filter_upwards [S.open_zone.mem_nhds i,r.eventually_ne t] with y u v
    have c' := ((S.light_iff m n _ _ _).mp (d.source u)).2.2.1
    rw [baseRic,n] at c'
    intro e
    apply v
    linarith
  rw [S.mixed m p i]
  rcases z with w|⟨y,r⟩
  · simp [w]
  rw [y,r]
  ring

theorem level_rate (i : x ∈ S.zone) {t : ℝ} (z : A.Shape p x S.k t) :
    (S.frame m).D S.l (A.level p S.k S.l) x =
    t * S.δ x - Λ/3 * S.β (A.grad p x) := by
  linarith only [(h.transport i z).symm.trans (d.mixed_read n h i)]

end Solution
end Sheet
end
end Radar.Optics
