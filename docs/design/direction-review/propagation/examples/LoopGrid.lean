import ExactTurns
import Mathlib.Algebra.Order.Floor.Ring

/-! A backward construction in reciprocal time. Each narrow
interval is carried into the next by division, while the gaps
between the chosen integers stay large. -/
namespace Radar.Radiation.Signal.Memory
noncomputable section
open Filter Topology Set Menu Counting

variable {s t u v w y : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {M : ℝ} {b N L T : ℕ}

def stretch (M : ℝ) (b : ℕ) := ⌈M*b⌉₊
def grid (M : ℝ) (b N i : ℕ) := (stretch M)^[N-i] b
def start (M : ℝ) (b N : ℕ) := ((grid M b N 0:ℝ)+1/2)⁻¹

theorem first_multiple (M : ℝ) (b N : ℕ) (h : i < N) :
    grid M b N i = stretch M (grid M b N (i+1)) := by
  unfold grid
  rw [show N-i = (N-(i+1))+1 by omega,Function.iterate_succ_apply']

theorem start_pos (M : ℝ) (b N : ℕ) : 0 < start M b N := by
  unfold start
  positivity

theorem root (M : ℝ) (b N : ℕ) :
    (start M b N)⁻¹ = (grid M b N 0:ℝ)+1/2 := inv_inv _

variable (m : 32 ≤ M)
include m

theorem growth (b : ℕ) : 32*b ≤ stretch M b := by
  have l := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg b)
  exact_mod_cast l.trans (Nat.le_ceil (M*b))

theorem base (b N i : ℕ) : b ≤ grid M b N i := by
  have a (n : ℕ) : b ≤ (stretch M)^[n] b := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have k := growth m ((stretch M)^[n] b)
      omega
  exact a _

theorem big_gap (b : ℕ) (l : i < N) :
    grid M b N (i+1)+b ≤ grid M b N i := by
  rw [first_multiple _ _ _ l]
  have j := base m b N (i+1)
  have k := growth m (grid M b N (i+1))
  omega

theorem segment (b : ℕ) (h : (stretch M b:ℝ) ≤ y) (l : y ≤ (stretch M b:ℝ)+1/2) :
    (b:ℝ) ≤ y/M ∧ y/M ≤ b+1/8 := by
  have o : 0 < M := by linarith
  rw [le_div_iff₀ o,div_le_iff₀ o]
  have u : M*(b:ℝ) ≤ stretch M b := Nat.le_ceil _
  have v : (stretch M b:ℝ) < M*b+1 :=
    Nat.ceil_lt_add_one (mul_nonneg o.le (Nat.cast_nonneg b))
  constructor <;> linarith

theorem in_grid (b N : ℕ) (j : i ≤ N) :
    (grid M b N i:ℝ) ≤ (M^i * start M b N)⁻¹ ∧
      (M^i * start M b N)⁻¹ ≤ grid M b N i + if i = 0 then 1/2 else 1/8 := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul,root,if_pos rfl]
    exact ⟨by linarith,le_rfl⟩
  | succ i ih =>
    obtain ⟨h,k⟩ := ih (Nat.le_of_succ_le j)
    rw [first_multiple _ _ _ j] at h k
    have o : (M^i * start M b N)⁻¹ ≤ (stretch M (grid M b N (i+1)):ℝ)+1/2 := by
      split_ifs at k <;> linarith
    rw [if_neg (Nat.succ_ne_zero _),pow_succ' M i,mul_assoc,mul_inv]
    simpa only [div_eq_mul_inv,mul_comm] using segment m _ h o

theorem launch_bound (h : 0 < b) (N : ℕ) (l : i ≤ N) :
    0 < M^i * start M b N ∧ M^i * start M b N ≤ (b:ℝ)⁻¹ := by
  have o : 0 < M := by linarith
  have a := mul_pos (pow_pos o i) (start_pos M b N)
  refine ⟨a,(le_inv_comm₀ a (by exact_mod_cast h)).mpr ?_⟩
  exact (show (b:ℝ) ≤ grid M b N i by exact_mod_cast base m b N i).trans (in_grid m b N l).1

end
end Radar.Radiation.Signal.Memory
