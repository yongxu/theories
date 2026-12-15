import SheetPotential
import DarkProfile

/-! Choose two positive time increments so the radial contribution
cannot dominate the phase increment even at either end of the chart. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Maxwell.Cone
def phaseWeight (M : Mass) (Λ s : ℝ) := 1 + M.value s ^ 2 + Λ ^ 2
def radiusWeight (r : ℝ) := r / (1+r^2)^2

theorem phaseWeight_smooth (M : Mass) (Λ : ℝ) : ContDiff ℝ ∞ (phaseWeight M Λ) :=
  (contDiff_const.add (M.smooth.pow 2)).add contDiff_const

theorem radiusWeight_smooth : ContDiff ℝ ∞ radiusWeight :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
    (fun x => by change (1+x^2)^2 ≠ 0; positivity)

theorem radiusWeight_pos {r : ℝ} (p : 0 < r) : 0 < radiusWeight r := by unfold radiusWeight; positivity

theorem safe_ratio {r : ℝ} (p : 0 < r) (M Λ : ℝ) :
    0 < 1 + M^2 + Λ^2 - radiusWeight r * (M/r+Λ/6*r^2) := by
  have u : |M|+|Λ| < 1+M^2+Λ^2 := by
    nlinarith [sq_nonneg (|M|-1/2),sq_nonneg (|Λ|-1/2),sq_abs M,sq_abs Λ]
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ u
  have z : 0 < (1+r^2)^2 := by positivity
  have a : r^3 ≤ 6*(1+r^2)^2 := by
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (r-1)),sq_nonneg (r^2)]
  have b : 1 ≤ (1+r^2)^2 := by nlinarith [sq_nonneg r,sq_nonneg (r^2)]
  have j := mul_le_mul_of_nonneg_right a (abs_nonneg Λ)
  have k := mul_le_mul_of_nonneg_right b (abs_nonneg M)
  have l := mul_le_mul_of_nonneg_left (le_abs_self Λ) (pow_pos p 3).le
  rw [radiusWeight]
  field_simp
  linarith [le_abs_self M]

end Sheet
end
end Radar.Optics
