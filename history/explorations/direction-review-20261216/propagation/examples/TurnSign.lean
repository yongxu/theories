import TurnRounding

/-! In three consecutive blocks the counts almost form
a geometric progression. The departure in one direction or
the other identifies the sign without knowing the ratio. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s D t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {L A P Q R : ℝ}

theorem enough (i : 32 ≤ D) : 2 ≤ Real.log D := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have v := Real.log_le_log (show (0:ℝ) < 2^4 by norm_num)
    (show (2:ℝ)^4 ≤ D by linarith)
  rw [Real.log_pow] at v
  norm_num at h v
  linarith

theorem Window.offset (h : Window s L A P) (d : s^2 = 1) (l : 2 ≤ L) :
    L/4 ≤ s*(A-P) ∧ s*(A-P) ≤ 2*L := by
  obtain ⟨x,y⟩ := h
  rcases sq_eq_one_iff.mp d with m|m <;> rw [m] at x y ⊢ <;> constructor <;> linarith

theorem Reading.sign (h : Reading s D A L P Q R) (d : s^2 = 1) (i : 32 ≤ D)
    (l : 2 ≤ L) (u : 0 ≤ Q) (j : 64*Q < P) : 0 < s*(Q^2-P*R) := by
  have x := h.1.offset d l
  have y := h.2.1.offset d l
  have z := h.2.2.offset d l
  have m : 0 < D := by linarith
  have v : -2*L ≤ s*(Q-P/D) := by
    rw [show s*(Q-P/D) = s*(A-P)/D-s*(A/D-Q) by ring]
    have k := div_nonneg (by linarith [x.1] : 0 ≤ s*(A-P)) m.le
    linarith [y.2]
  have w : L/8 ≤ s*(Q/D-R) := by
    rw [show s*(Q/D-R) = s*(A/D^2-R)-s*(A/D-Q)/D by ring]
    have k : s*(A/D-Q)/D ≤ L/8 := by
      rw [div_le_iff₀ m]
      nlinarith [y.2]
    linarith [z.1]
  have p : 0 < P := by linarith
  have b := mul_le_mul_of_nonneg_left v u
  have c := mul_le_mul_of_nonneg_left w p.le
  have t := mul_lt_mul_of_pos_right j (show 0 < L by linarith)
  have a : 0 ≤ Q*L := mul_nonneg u (by linarith)
  rw [show s*(Q^2-P*R) = Q*(s*(Q-P/D))+P*(s*(Q/D-R)) by ring]
  linarith

end
end Radar.Radiation.Signal.Counting
