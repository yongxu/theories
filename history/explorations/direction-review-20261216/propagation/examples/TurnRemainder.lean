import TurnWindow
import FourthRead

/-! Control the error per step by the time elapsed in
that very step. Summation will work even over unboundedly many
neutral blocks. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

def reciprocalError (F : ℝ → ℝ) (s t : ℝ) := (t⁻¹-(F t)⁻¹-1-s*t)/t^2
def logError (F : ℝ → ℝ) (t : ℝ) := (Real.log (F t)-Real.log t-t)/t^2

theorem reciprocal_limit {C : ℝ}
    (h : Tendsto (Expansion.err (1+s) F) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (reciprocalError F s) (𝓝[>] 0) (𝓝 (C-(1+s)-s)) := by
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have k := Menu.short h
  have n := norm_limit k
  have v := ((h.sub k).sub (((z.mul k).const_add 1).const_mul s)).div n one_ne_zero
  rw [zero_mul,add_zero,mul_one,div_one] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,(maps_right k).eventually self_mem_nhdsWithin] with t a b
  have i : 0 < t := a
  have j : 0 < F t := b
  have m : normalized F 1 t = F t/t := by
    rw [eq_div_iff i.ne',mul_comm]
    exact (reform F 1 i).symm
  change (Expansion.err (1+s) F t - correctionAt F 1 t - s*(1+t*correctionAt F 1 t))/normalized F 1 t = _
  rw [m]
  dsimp [Expansion.err,correctionAt,reciprocalError]
  field_simp
  ring

theorem log_remainder (i : 0 < t) (j : 0 < F t) :
    (t⁻¹-(F t)⁻¹-1)/t ≤ logError F t ∧ logError F t ≤ correctionAt F 1 t := by
  unfold logError
  rw [← Real.log_div j.ne' i.ne']
  have p := div_pos j i
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (sub_le_sub (Real.one_sub_inv_le_log_of_pos p) (le_refl t)) (sq_nonneg t))
    apply le_of_eq
    field_simp
  refine le_trans (div_le_div_of_nonneg_right
    (sub_le_sub (Real.log_le_sub_one_of_pos p) (le_refl t)) (sq_nonneg t)) ?_
  apply le_of_eq
  unfold correctionAt
  field_simp

end
end Radar.Radiation.Signal.Memory
