import Orbit
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Choose the transponder on a specified free trajectory orthogonal
to the initial slice. Its two clock readings will be 0 and d. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology

def mirror (d : ℝ) := arsinh (tan d)
def arrival (d : ℝ) := 2 * arctan (sin d)
def radius (d : ℝ) := 2 * sin d / (1 + cos d)

variable {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1)

theorem zero_in : (0:ℝ) ∈ window := by
  constructor <;> linarith [pi_pos]

include h

theorem fits : d ∈ window := by
  constructor <;> linarith [h.1,h.2,one_le_pi_div_two]

theorem start_fits : -d ∈ window := by
  constructor <;> linarith [(fits h).1,(fits h).2]

theorem sine : 0 < sin d := by
  simpa only [sin_zero] using strictMonoOn_sin (Ioo_subset_Icc_self zero_in)
    (Ioo_subset_Icc_self (fits h)) h.1

theorem echo_fits : arrival d ∈ window := by
  have p := arctan_pos.mpr (sine h)
  have t := arctan_strictMono ((sin_lt h.1).trans h.2)
  rw [arctan_one] at t
  unfold arrival window
  constructor <;> linarith [pi_pos]

theorem sooner : arrival d < 2*d := by
  have t := lt_tan (arctan_pos.mpr (sine h)) (arctan_mem_Ioo _).2
  rw [tan_arctan] at t
  unfold arrival
  linarith [sin_lt h.1]

theorem mirror_reading : cosh (mirror d) = 1 / cos d := by
  have c := cos_pos_of_mem_Ioo (fits h)
  unfold mirror
  rw [cosh_arsinh,tan_eq_sin_div_cos,← Real.sqrt_sq (by positivity : 0 ≤ 1 / cos d)]
  congr 1
  field_simp
  linarith [sin_sq_add_cos_sq d]

theorem mirror_Y : Y 0 (mirror d) = radius d := by
  have c := cos_pos_of_mem_Ioo (fits h)
  have z : 0 < 1 + cos d := by linarith
  rw [Y,den,cos_zero,mirror_reading h,mirror,sinh_arsinh,tan_eq_sin_div_cos,radius]
  field_simp
  ring

theorem meets : X d (mirror d) = sin d ∧ Y d (mirror d) = sin d := by
  have c := cos_pos_of_mem_Ioo (fits h)
  have z : den d (mirror d) = 2 := by
    rw [den,mirror_reading h,mul_one_div_cancel c.ne']
    norm_num
  rw [X,Y,z,mirror,sinh_arsinh,tan_eq_sin_div_cos]
  constructor <;> field_simp

omit h in
theorem central (t : ℝ) : X t 0 = radius t := by simp [X,den,radius]

omit h in
theorem send (t : ℝ) : X (-t) 0 = -radius t := by simp [central,radius,neg_div]

omit h in
theorem receive (t : ℝ) : X (arrival t) 0 = 2*sin t := by
  rw [central,radius,arrival,sin_two_mul,cos_two_mul]
  have c := cos_arctan_pos (sin t)
  rw [show 1+(2*cos (arctan (sin t))^2 - 1) = 2*cos (arctan (sin t))^2 by ring]
  have a : sin (arctan (sin t)) = sin t * cos (arctan (sin t)) :=
    (div_eq_iff c.ne').mp ((tan_eq_sin_div_cos _).symm.trans (tan_arctan _))
  rw [a]
  field_simp

end
end Radar.Gradiometer
