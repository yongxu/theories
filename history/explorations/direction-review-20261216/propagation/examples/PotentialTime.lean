import PotentialBox
import DoubleFlash

/-! Integrate the adjustable rates. The logarithmic coordinate
keeps both integrands continuous on the whole real line. -/
namespace Radar.Optics.Potential
noncomputable section
open Real Maxwell.Cone
open scoped ContDiff
variable (m : Potential)

def radialWeight (s : ℝ) := exp s / m.cap s

theorem radial_continuous : Continuous m.radialWeight :=
  continuous_exp.div m.cap_continuous (fun s => (m.cap_pos s).ne')

def vertical (r : ℝ) := totalTo m.radialWeight (log r)

theorem vertical_rate {r : ℝ} (p : 0 < r) :
    HasDerivAt m.vertical (m.cap (log r))⁻¹ r := by
  have d := (total_deriv m.radial_continuous (log r)).comp r (Real.hasDerivAt_log p.ne')
  rw [radialWeight,exp_log p,div_mul_eq_mul_div,mul_inv_cancel₀ p.ne',one_div] at d
  exact d

theorem primitive {w : ℝ → ℝ} (d : Continuous w) : ContDiff ℝ 1 (totalTo w) := by
  have t : deriv (totalTo w) = w := funext fun s => (total_deriv d s).deriv
  rw [contDiff_one_iff_deriv,t]
  exact ⟨fun s => (total_deriv d s).differentiableAt,d⟩

theorem vertical_smooth {r : ℝ} (p : 0 < r) : ContDiffAt ℝ 1 m.vertical r :=
  (primitive m.radial_continuous).contDiffAt.comp r (Real.contDiffAt_log.mpr p.ne')

end
end Radar.Optics.Potential
