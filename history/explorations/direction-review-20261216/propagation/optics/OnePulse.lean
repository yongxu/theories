import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A compactly supported, continuously differentiable scalar
pulse. Its primitive inside the pulse is elementary. -/
namespace Radar.Maxwell.Cone
noncomputable section
open Filter Topology Set

def rise (s : ℝ) := s * max s 0
def packet (s : ℝ) := rise s * rise (1-s)
def count (s : ℝ) := s^3/3-s^4/2+s^5/5

theorem rise_diff (s : ℝ) : DifferentiableAt ℝ rise s := by
  rcases lt_trichotomy s 0 with h|h|h
  · apply (differentiableAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z i
    simp [rise,max_eq_right i.le]
  · subst s
    apply HasDerivAt.differentiableAt (f' := 0)
    rw [hasDerivAt_iff_tendsto_slope]
    have c : ContinuousAt (fun t : ℝ => max t 0) 0 := by fun_prop
    have d : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) :=
      by simpa using c.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
    apply d.congr'
    filter_upwards [self_mem_nhdsWithin] with t (n : t ≠ 0)
    simp [slope_def_field,rise,n]
  apply (differentiableAt_id.mul differentiableAt_id).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z i
  simp [rise,max_eq_left i.le]

theorem packet_diff (s : ℝ) : DifferentiableAt ℝ packet s :=
  (rise_diff s).mul ((rise_diff (1-s)).comp s ((differentiableAt_const (c := (1:ℝ))).sub differentiableAt_id))

theorem pulse_shape {s : ℝ} (h : s ∈ Ioo (0:ℝ) 1) :
    packet s = s^2 * (1-s)^2 := by
  simp [packet,rise,max_eq_left h.1.le,max_eq_left (sub_nonneg.mpr h.2.le),sq]

theorem pulse_pos {s : ℝ} (h : s ∈ Ioo (0:ℝ) 1) : 0 < packet s := by
  rw [pulse_shape h]
  exact mul_pos (pow_pos h.1 _) (pow_pos (sub_pos.mpr h.2) _)

theorem pulse_off {s : ℝ} (h : s ∉ Ioo (0:ℝ) 1) : packet s = 0 := by
  by_cases z : 0 < s
  · have t : 1-s ≤ 0 := sub_nonpos.mpr (le_of_not_gt fun i => h ⟨z,i⟩)
    simp [packet,rise,max_eq_right t]
  simp [packet,rise,max_eq_right (le_of_not_gt z)]

theorem count_rate {s : ℝ} (h : s ∈ Ioo (0:ℝ) 1) : HasDerivAt count (packet s) s := by
  have d := hasDerivAt_id' s
  convert (((d.pow 3).div_const 3).sub ((d.pow 4).div_const 2)).add
    ((d.pow 5).div_const 5) using 1
  rw [pulse_shape h]
  norm_num
  ring

theorem count_total : count 1 - count 0 = 1/30 := by norm_num [count]

end
end Radar.Maxwell.Cone
