import ExactLines
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fin.VecNotation

/-! All finite selections are coded by one integer. Use a
rational circle for the stations and a perpendicular axis
for the receivers. Every distance is rational. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

theorem digits (n : ℕ) (A : Set (Fin n)) :
    ∃ k : ℕ, ∀ i : Fin n, k.testBit i.val = true ↔ i ∈ A := by
  classical
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih {i | i.succ ∈ A}
    refine ⟨Nat.bit (decide (0 ∈ A)) k,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.val_succ,Nat.testBit_bit_succ]
      exact h j

def px (t : ℝ) := 2*t/(1+t^2)
def py (t : ℝ) := (1-t^2)/(1+t^2)
def ht (b : ℝ) := (b^2-1)/(2*b)
def len (b : ℝ) := (b^2+1)/(2*b)

def point (i : ℕ) : E 3 := WithLp.toLp 2 ![px (i+1),py (i+1),0]
def axis (k : ℕ) : E 3 := WithLp.toLp 2 ![0,0,ht (k+2)]
def distance (k : ℕ) := len (k+2)
def line (i k : ℕ) := point i + axis k

theorem circle (t : ℝ) : px t ^ 2 + py t ^ 2 = 1 := by
  have u : 0 < 1+t^2 := by positivity
  unfold px py
  field_simp
  ring

theorem triangle (b : ℝ) (h : 0 < b) : 1 + ht b ^ 2 = len b ^ 2 := by
  unfold ht len
  field_simp
  ring

theorem length (i k : ℕ) : ‖line i k‖ = distance k := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ distance k from by unfold distance len; positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (px (i+1)+0)^2 + (py (i+1)+0)^2 + (0+ht (k+2))^2 = _
  rw [add_zero,add_zero,zero_add,circle]
  exact triangle _ (by positivity)

end
end Relay.Deadline
