import TurnRounding

/-! A large observed ratio certifies enough separation.
A still longer block eventually passes that test. The start
threshold can depend on the unknown fixed dilation. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s D t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {L A P Q R : ℝ}

def slack (L : ℝ) := 2*L+1

theorem Window.coarse (h : Window s L A P) (d : s^2 = 1) (l : 0 ≤ L) :
    A-slack L ≤ P ∧ P ≤ A+slack L := by
  obtain ⟨x,y⟩ := h
  unfold slack
  rcases sq_eq_one_iff.mp d with m|m <;> rw [m] at x y <;> constructor <;> linarith

theorem Reading.lower (h : Reading s D A L P Q R) (d : s^2 = 1) (o : 1 < D)
    (l : 0 ≤ L) (i : 132*slack L < A) (j : 64*Q < P) : 32 ≤ D := by
  by_contra! u
  have p := h.1.coarse d l
  have q := h.2.1.coarse d l
  have k : 0 < slack L := by unfold slack;linarith
  have a : 0 < A := by linarith
  have m : A/32 < A/D := div_lt_div_of_pos_left a (one_pos.trans o) u
  linarith

theorem Reading.upper (h : Reading s D A L P Q R) (d : s^2 = 1) (o : 128 < D)
    (l : 0 ≤ L) (i : 132*slack L < A) : 64*Q < P := by
  have p := h.1.coarse d l
  have q := h.2.1.coarse d l
  have k : 0 < slack L := by unfold slack;linarith
  have a : 0 < A := by linarith
  have m : A/D < A/128 := div_lt_div_of_pos_left a (by norm_num) o
  linarith

theorem long_enough (o : 1 < D) : ∀ᶠ t in 𝓝[>] 0,
    132*slack (Real.log D) < spanSize D t := by
  have l := Real.log_pos o
  have k : 0 < 132*slack (Real.log D) := by unfold slack; positivity
  have n := sub_pos.mpr (inv_lt_one_of_one_lt₀ o)
  filter_upwards [Ioo_mem_nhdsGT (div_pos n k)] with t j
  rw [spanSize,lt_div_iff₀ j.1,mul_comm]
  exact (lt_div_iff₀ k).mp j.2

end
end Radar.Radiation.Signal.Counting
