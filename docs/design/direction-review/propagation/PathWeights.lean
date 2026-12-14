import Residual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp

namespace Pulse.Path
noncomputable section
open Matrix Finset

def tailTerm (i : ℕ) : ℝ := (1/((i:ℝ)+1))^2

theorem tail_estimate (m : ℕ) :
    (∑ i ∈ range (m+2), tailTerm i) + 1/((m:ℝ)+2) ≤ 7/4 := by
  induction m with
  | zero => norm_num [sum_range_succ,tailTerm]
  | succ m ih =>
    have d : tailTerm (m+2) + 1/(((m+1:ℕ):ℝ)+2) ≤ 1/((m:ℝ)+2) := by
      unfold tailTerm
      push_cast
      rw [show (m:ℝ)+1+2 = (m:ℝ)+2+1 by ring]
      have q : (0:ℝ) < m + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have r : (0:ℝ) < m + 2 + 1 := by linarith
      field_simp
      linarith
    rw [show m+1+2 = m+2+1 by omega,sum_range_succ]
    linarith

theorem tail_limit (L : ℕ) : ∑ i : Fin (L+1), tailTerm i.val ≤ 7/4 := by
  rw [Fin.sum_univ_eq_sum_range tailTerm]
  cases L with
  | zero => norm_num [tailTerm]
  | succ m =>
    have h := tail_estimate m
    have p : (0:ℝ) < 1 / (m+2) := by positivity
    linarith

variable {L : ℕ}

/-- The weight at distance d from the nearer endpoint is 1/(1+d).
Use its reciprocal so that no nonzero input link becomes arbitrarily weak. -/
def height (i : Fin (L+1)) : ℝ := (min i.val i.rev.val : ℕ) + (1 : ℝ)

def top (j : Fin L) := max (height j.castSucc) (height j.succ)
def sign (n : ℕ) := (-1:ℝ)^n

def quiet (L : ℕ) (i : Fin (L+1)) := sign i.val / height i

theorem sign_sq (n : ℕ) : sign n ^ 2 = 1 := by
  rw [sign,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem sign_next (n : ℕ) : sign (n+1) = - sign n := by simp [sign,pow_succ]

theorem height_pos (i : Fin (L+1)) : 0 < height i := by
  unfold height
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos

theorem height_le (i : Fin (L+1)) : height i ≤ (L:ℝ)+1 := by
  apply add_le_add_left
  exact Nat.cast_le.mpr (le_trans (min_le_left _ _) (Nat.le_of_lt_succ i.isLt))

theorem top_le (j : Fin L) : top j ≤ (L:ℝ)+1 :=
  max_le (height_le _) (height_le _)

theorem top_pos (j : Fin L) : 0 < top j := (height_pos _).trans_le (le_max_left _ _)

theorem left_height (L : ℕ) : height (0 : Fin (L+1)) = 1 := by
  simp [height]

theorem right_height (L : ℕ) : height (Fin.last L) = 1 := by
  simp [height]

theorem quiet_zero (L : ℕ) : quiet L 0 = 1 := by
  simp [quiet,sign,left_height]

theorem quiet_mass (L : ℕ) : mass (quiet L) ≤ 7/2 := by
  have one (i : Fin (L+1)) :
      quiet L i * quiet L i ≤ tailTerm i.val + tailTerm i.rev.val := by
    rw [← sq,quiet,div_pow,sign_sq]
    unfold height tailTerm
    rw [div_pow,div_pow,one_pow]
    rcases le_total i.val i.rev.val with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum (s := univ) fun i _ => one i).trans
  have rev : ∑ i : Fin (L+1), tailTerm i.rev.val = ∑ i : Fin (L+1), tailTerm i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin (L+1) => tailTerm i.val)
  rw [sum_add_distrib,rev]
  linarith [tail_limit L]

end
end Pulse.Path
