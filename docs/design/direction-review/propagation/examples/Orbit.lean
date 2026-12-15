import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A synchronous family of worldlines in the two-dimensional
radial plane. The time and radial readings are t and r. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology

def window := Ioo (-(π/2)) (π/2)
def den (t r : ℝ) := 1 + cos t * cosh r
def X (t r : ℝ) := 2 * sin t / den t r
def Y (t r : ℝ) := 2 * cos t * sinh r / den t r
def M (t r : ℝ) := (cos t + cosh r) / den t r
def N (t r : ℝ) := -sin t * sinh r / den t r
def f (t r : ℝ) := 2 / den t r

variable {t : ℝ} (h : t ∈ window) (r : ℝ)
include h

theorem large : 1 < den t r := by
  have a := mul_pos (cos_pos_of_mem_Ioo h) (cosh_pos r)
  unfold den
  linarith

theorem live : 0 < den t r := zero_lt_one.trans (large h r)

theorem bounds : |X t r| < 2 ∧ |Y t r| < 2 := by
  have m := live h r
  have d := large h r
  have a := cos_pos_of_mem_Ioo h
  have j : |sinh r| < cosh r := (sq_lt_sq.mp (show sinh r ^ 2 < cosh r ^ 2 by
    linarith [cosh_sq_sub_sinh_sq r])).trans_eq (abs_of_pos (cosh_pos r))
  rw [X,Y,abs_div,abs_div,abs_of_pos m,div_lt_iff₀ m,div_lt_iff₀ m,
    abs_mul,abs_mul,abs_mul,abs_of_pos a,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · linarith [abs_sin_le_one t]
  · unfold den
    linarith [mul_lt_mul_of_pos_left j a]

theorem unit : M t r ^ 2 - N t r ^ 2 = 1 := by
  have d := (live h r).ne'
  unfold M N
  field_simp
  unfold den
  linear_combination -sinh r ^ 2 * sin_sq_add_cos_sq t +
    (1 - cos t ^ 2) * cosh_sq_sub_sinh_sq r

theorem ruler : 1 + (X t r * X t r - Y t r * Y t r) / 4 = f t r := by
  have d := (live h r).ne'
  unfold X Y f
  field_simp
  unfold den
  linear_combination 4 * sin_sq_add_cos_sq t + (4 * cos t ^ 2) * cosh_sq_sub_sinh_sq r

theorem coupling :
    (X t r * M t r - Y t r * N t r) / 2 = sin t * cosh r / den t r := by
  have d := (live h r).ne'
  unfold X Y M N
  field_simp
  unfold den
  linear_combination -sin t * cos t * cosh_sq_sub_sinh_sq r

end
end Radar.Gradiometer
