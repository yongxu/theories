import TurnRemainder

/-! Each step of the reciprocal and log potential
misses a unit decrement by at most a constant times the actual
step width. The constant does not depend on the sign. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

def Accurate (F : ℝ → ℝ) (s t : ℝ) :=
  |level s t-level s (F t)-1| ≤ 32*(F t-t)

theorem drift_scale (i : 0 < t) :
    (level s t-level s (F t)-1)/t^2 =
      reciprocalError F s t - s * logError F t := by
  unfold level reciprocalError logError
  field_simp
  ring

theorem drift_control (d : s^2 = 1) (i : 0 < t) (j : 0 < F t)
    (k : |reciprocalError F s t| < 10) (m : -4 < (t⁻¹-(F t)⁻¹-1)/t)
    (n : |correctionAt F 1 t| < 4) (o : t < 1/8) : Accurate F s t := by
  have b := log_remainder i j
  have l : |logError F t| ≤ 4 :=
    abs_le.mpr ⟨m.le.trans b.1,b.2.trans (abs_lt.mp n).2.le⟩
  have q : |(level s t-level s (F t)-1)/t^2| ≤ 14 := by
    rw [drift_scale i]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,show |s| = 1 by rcases sq_eq_one_iff.mp d with r|r <;> simp [r],one_mul]
    linarith
  rw [abs_div,abs_of_pos (pow_pos i 2),div_le_iff₀ (pow_pos i 2)] at q
  apply q.trans
  have v : 1/2 ≤ 1+t*correctionAt F 1 t := by nlinarith [(abs_lt.mp n).1]
  have u : t^2*(1+t*correctionAt F 1 t) = F t-t := by
    unfold correctionAt
    field_simp
    ring
  rw [← u]
  nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg t)]

theorem near_unit (d : s^2 = 1)
    (h : Tendsto (Expansion.err (1+s) F) (𝓝[>] 0) (𝓝 (quartic s+1/3))) :
    ∀ᶠ t in 𝓝[>] 0, Accurate F s t := by
  have k := Menu.short h
  have p : |quartic s+1/3-(1+s)-s| < 10 := by
    rcases sq_eq_one_iff.mp d with m|m <;> rw [m,quartic] <;> norm_num
  have q : |1+s| < 4 := by
    rcases sq_eq_one_iff.mp d with m|m <;> rw [m] <;> norm_num
  have i : -4 < s := by rcases sq_eq_one_iff.mp d with m|m <;> linarith
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num),
    (maps_right k).eventually self_mem_nhdsWithin,
    (reciprocal_limit h).abs.eventually (gt_mem_nhds p),
    (reciprocal k).eventually (lt_mem_nhds i),
    k.abs.eventually (gt_mem_nhds q)] with t l r v u z
  exact drift_control d l.1 r v u z l.2

end
end Radar.Radiation.Signal.Memory
