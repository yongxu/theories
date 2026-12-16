import LoopGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The change of reciprocal proper time per charged
round trip is 1+s t+o(t). A log correction gives two clocks
whose changes bracket one. Neither clock is instrumented. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s M t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

def level (b t : ℝ) := t⁻¹ + b*Real.log t

variable (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
include h

theorem reciprocal :
    Tendsto (fun t => (t⁻¹-(F t)⁻¹-1)/t) (𝓝[>] 0) (𝓝 s) := by
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have m := (h.sub ((z.mul h).const_add 1)).div (norm_limit h) one_ne_zero
  rw [zero_mul,add_zero,add_sub_cancel_left,div_one] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin,(norm_limit h).eventually (lt_mem_nhds one_pos)] with t i o
  change (correctionAt F 1 t - (1+t*correctionAt F 1 t)) / normalized F 1 t = _
  have l : 0 < t := i
  have r : 0 < normalized F 1 t := o
  rw [reform F 1 l]
  field_simp
  unfold normalized
  ring

theorem log_gain :
    Tendsto (fun t => (Real.log (F t) - Real.log t)/t) (𝓝[>] 0) (𝓝 1) := by
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have m := (z.mul h).const_add 1
  rw [zero_mul,add_zero] at m
  have n := m.div (norm_limit h) one_ne_zero
  rw [div_one] at n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' n m ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,(norm_limit h).eventually (lt_mem_nhds one_pos)] with t i o
    have l : 0 < t := i
    have r : 0 < normalized F 1 t := o
    change (1+t*correctionAt F 1 t)/normalized F 1 t ≤ _
    rw [reform F 1 l,Real.log_mul l.ne' r.ne',add_sub_cancel_left]
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos r) l.le)
    apply le_of_eq
    field_simp
    unfold normalized
    ring
  filter_upwards [self_mem_nhdsWithin,(norm_limit h).eventually (lt_mem_nhds one_pos)] with t i o
  have l : 0 < t := i
  have r : 0 < normalized F 1 t := o
  rw [reform F 1 l,Real.log_mul l.ne' r.ne',add_sub_cancel_left]
  apply le_trans (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos r) l.le)
  change _ ≤ 1+t*correctionAt F 1 t
  apply le_of_eq
  unfold normalized
  field_simp
  ring

theorem gain (b : ℝ) :
    Tendsto (fun t => (level b t-level b (F t)-1)/t) (𝓝[>] 0) (𝓝 (s-b)) := by
  have m := (reciprocal h).sub ((log_gain h).const_mul b)
  rw [mul_one] at m
  apply m.congr'
  exact Eventually.of_forall fun t => by
    dsimp [level]
    ring

theorem grows_fast : ∀ᶠ t in 𝓝[>] 0, t < F t ∧ F t < 2*t := by
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have m := (z.mul h).const_add 1
  rw [zero_mul,add_zero] at m
  filter_upwards [self_mem_nhdsWithin,m.eventually (lt_mem_nhds one_pos),
    (norm_limit h).eventually (gt_mem_nhds one_lt_two)] with t i p r
  have l : 0 < t := i
  have j : 0 < 1+t*correctionAt F 1 t := p
  have k : 1 < normalized F 1 t := lt_add_of_pos_right _ (mul_pos l j)
  rw [reform F 1 l,mul_comm (2:ℝ)]
  exact ⟨lt_mul_of_one_lt_right l k,mul_lt_mul_of_pos_left r l⟩

end
end Radar.Radiation.Signal.Counting
