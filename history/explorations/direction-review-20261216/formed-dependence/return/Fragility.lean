import Bounds
import Quartet

namespace Return
open Filter Topology

/-- A comparison valid after the first round. The second scalar can vanish. -/
theorem keep_gap {s t : ℝ} (p : 0 < s) (u : s ≤ 1) (q : 0 ≤ t) (v : t ≤ 1)
    (g : t < 3*s) : gain t < 3 * gain s := by
  rcases le_or_gt t s with le | lt
  · have a : gain t ≤ 9*t/4 := by
      have : (3-t)^2 ≤ 9 := by nlinarith
      unfold gain
      linarith [mul_le_mul_of_nonneg_left this q]
    have b : s ≤ gain s := by
      rcases u.eq_or_lt with eq | lt
      · rw [eq]; norm_num [gain]
      · exact (increase p lt).le
    linarith
  · have sq : (3-t)^2 < (3-s)^2 := by nlinarith
    have b := mul_lt_mul_of_pos_right g (sq_pos_of_pos (show 0 < 3-t by linarith))
    have c := mul_lt_mul_of_pos_left sq (show 0 < 3*s by linarith)
    unfold gain
    linarith

theorem gap_after {x : ℝ} (p : 0 < x) (h : 3*x ≤ 4) (n : Nat) :
    gain^[n+1] (3*x) < 3 * gain^[n+1] x := by
  have range (y : ℝ) (py : 0 ≤ y) (hy : y ≤ 4) (m : Nat) :
      0 ≤ gain^[m+1] y ∧ gain^[m+1] y ≤ 1 := by
    induction m with
    | zero => exact ⟨div_nonneg (mul_nonneg py (sq_nonneg _)) (by norm_num),ceiling hy⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply' gain (m+1)]
      exact ⟨div_nonneg (mul_nonneg ih.1 (sq_nonneg _)) (by norm_num),
        ceiling (ih.2.trans (by norm_num))⟩
  induction n with
  | zero =>
    change gain (3*x) < 3 * gain x
    have e : gain (3*x) - 3*gain x = 3*x^2*(2*x-3) := by unfold gain; ring
    have b := mul_neg_of_pos_of_neg (show 0 < 3*x^2 by exact mul_pos (by norm_num) (sq_pos_of_pos p)) (show 2*x-3 < 0 by linarith)
    linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply' gain (n+1),Function.iterate_succ_apply' gain (n+1)]
    have a := range x p.le (by linarith) n
    have b := range (3*x) (by linarith) h n
    exact keep_gap (by linarith [b.1]) a.2 b.1 b.2 ih

namespace Pairs
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] (four : Fintype.card α = 4)
include four

/-- The new effect persists at every positive time throughout this interval. -/
theorem permanent {a : ℝ} (p : 0 < a^2) (h : 3*a^2 ≤ 4) {s t : Cell α}
    (ne : s ≠ t) (apart : (s.val ∩ t.val).card = 0) (n : Nat) :
    Acts (update^[n+1] (a • initial α)) t s ∧
    response (update^[n+1] (a • initial α)) s t < 0 := by
  rw [acts_iff _ ne,strengths four,apart,Nat.cast_zero]
  constructor
  · apply ne_of_lt
    linarith [gap_after p h n]
  · linarith [gap_after p h n]

/-- Removing the old effect, by contrast, takes exact tuning. -/
theorem knife_edge {a : ℝ} (p : 0 < a^2) (h : 3*a^2 ≤ 4) {s t : Cell α}
    (ne : s ≠ t) (touch : (s.val ∩ t.val).card = 1) (n : Nat) :
    ¬Acts (update^[n+1] (a • initial α)) t s ↔ a^2 = 1 := by
  rw [acts_iff _ ne,strengths four,touch,Nat.cast_one,sub_self,mul_zero,zero_add,
    ne_eq,not_not,div_eq_zero_iff,or_iff_left (by norm_num : (6:ℝ) ≠ 0),
    extinction (x := 3*a^2) (by linarith) h n]
  constructor <;> intro k <;> linarith

theorem off_scale {a : ℝ} (p : 0 < a^2) (h : 3*a^2 ≤ 4) (ne : a^2 ≠ 1)
    (s t : Cell α) :
    Tendsto (fun n : Nat => response (update^[n] (a • initial α)) s t) atTop
      (𝓝 ((((s.val ∩ t.val).card : ℝ)/2 - 1/2) + 1/6)) := by
  have l := converge p (by linarith) (by linarith)
  have m := converge (x := 3*a^2) (by linarith) h (by intro z; apply ne; linarith)
  have w := (l.mul_const (((s.val ∩ t.val).card : ℝ)/2 - 1/2)).add (m.div_const 6)
  simp only [strengths four]
  simpa only [one_mul] using w

end Pairs
end Return
