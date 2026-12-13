import Dao.Core.LocalRegeneration
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar field whose threshold readings follow the original four-neighbour rule

The input and dynamics live on the real line. Time is discrete. Sampling at
x + i*h and reading at threshold z are both observer operations. There is no
opening filter or delay as in the pulse model. No continuum limit is assumed.
-/

namespace FieldThreshold

open Dao.Core.LocalRegeneration

noncomputable section

/-- The second largest, counting ties. Either two votes come from one
pair or at least one vote comes from each pair. -/
def second {α : Type*} [LinearOrder α] (a b c d : α) : α :=
  max (max (min a b) (min c d)) (min (max a b) (max c d))

private theorem twoVotes : ∀ a b c d : Bool, fire a b c d = true ↔
    ((a = true ∧ b = true) ∨ (c = true ∧ d = true)) ∨
    ((a = true ∨ b = true) ∧ (c = true ∨ d = true)) := by decide

variable {α : Type*} [LinearOrder α]

theorem above (a b c d z : α) :
    z ≤ second a b c d ↔
      fire (decide (z ≤ a)) (decide (z ≤ b)) (decide (z ≤ c)) (decide (z ≤ d)) = true := by
  simp only [second, le_max_iff, le_min_iff, twoVotes, decide_eq_true_eq]

/-- Requiring agreement at *all* thresholds forces the scalar output.
Agreement only on Boolean inputs does not give this hypothesis. -/
theorem unique (a b c d out : α) :
    (∀ z, z ≤ out ↔
      fire (decide (z ≤ a)) (decide (z ≤ b)) (decide (z ≤ c)) (decide (z ≤ d)) = true)
      ↔ out = second a b c d := by
  simp only [← above]
  exact ⟨fun h => le_antisymm ((h out).mp le_rfl) ((h _).mpr le_rfl),
    fun e => by rw [e]; exact fun _ => Iff.rfl⟩

def advance (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  second (u (x-2*h)) (u (x-h)) (u (x+h)) (u (x+2*h))

def run (h : ℝ) (u : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0 => u
  | n+1 => advance h (run h u n)

def read (h x z : ℝ) (u : ℝ → ℝ) : State := fun i => decide (z ≤ u (x + i * h))

theorem oneStep (h x z : ℝ) (u : ℝ → ℝ) :
    Same (read h x z (advance h u)) (step (read h x z u)) := by
  intro i
  unfold step read advance
  rw [Bool.eq_iff_iff, decide_eq_true_eq, above]
  push_cast
  rw [show x + ((i : ℝ)-2)*h = x + i*h - 2*h by ring,
      show x + ((i : ℝ)-1)*h = x + i*h - h by ring,
      show x + ((i : ℝ)+1)*h = x + i*h + h by ring,
      show x + ((i : ℝ)+2)*h = x + i*h + 2*h by ring]

/-- For every initial profile, origin, common spacing, threshold and tick.
The field update never consults the threshold. -/
theorem allTimes (h x z : ℝ) (u : ℝ → ℝ) (n : Nat) :
    Same (read h x z (run h u n)) (evolve (read h x z u) n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact (oneStep h x z _).trans ih.step

private theorem ordered (a b c d : ℝ) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    second a b c d = c := by
  unfold second
  rw [min_eq_left ab, min_eq_left cd, max_eq_right ab, max_eq_right cd,
    max_eq_right (ab.trans bc), min_eq_left (bc.trans cd), max_eq_left bc]

/-- Exact response to a slope at finite spacing, including negative slopes. -/
theorem affine (h : ℝ) (hh : 0 ≤ h) (a m x : ℝ) :
    advance h (fun y => a + m*y) x = a + m*x + h*|m| := by
  unfold advance
  rcases le_total 0 m with pos | neg
  · have := mul_nonneg pos hh
    rw [ordered _ _ _ _ (by linarith) (by linarith) (by linarith), abs_of_nonneg pos]
    ring
  · have := mul_nonpos_of_nonpos_of_nonneg neg hh
    have rev (p q r s : ℝ) : second p q r s = second s r q p := by
      unfold second
      rw [min_comm s r, min_comm q p, max_comm s r, max_comm q p,
        max_comm (min r s) (min p q), min_comm (max r s) (max p q)]
    rw [rev, ordered _ _ _ _ (by linarith) (by linarith) (by linarith), abs_of_nonpos neg]
    ring

#print axioms above
#print axioms unique
#print axioms oneStep
#print axioms allTimes
#print axioms affine

end
end FieldThreshold
