import RepairVisit
import Mathlib.Tactic

/-!
One stored classical bit. The writer knows the actual old port and the
reader learns the pair after the loss. A public seed independent of the
six cases may correlate the two strategies. Neither gets another trial.
-/
namespace RepairVisit
open AfterLoss
noncomputable section

def win (p : Pair) (h left : Bool) : Bool :=
  match outcome p h left with
  | some (.protect, 5, 0) => true
  | _ => false

theorem win_eq (p : Pair) (h : Bool) : win p h (!h) = true ∧ win p h h = false := by
  simp only [win, (finish p h).1, (finish p h).2, and_self]

def meanSix (f : Pair → Bool → ℝ) : ℝ :=
  (f .zeroTwo false + f .zeroTwo true + f .zeroThree false + f .zeroThree true +
    f .twoThree false + f .twoThree true) / 6

/-- The encoder cannot see which rival will appear later. -/
def score (write : Nat → Bool) (read : Pair → Bool → Bool) (p : Pair) (h : Bool) : ℝ :=
  if win p h (read p (write (cause p h))) then 1 else 0

private theorem unit (w : Nat → Bool) (r : Pair → Bool → Bool) (p : Pair) (h : Bool) :
    score w r p h ≤ 1 := by
  unfold score; split <;> norm_num

private theorem collision (w : Nat → Bool) (r : Pair → Bool → Bool) (p : Pair)
    (same : w p.left = w p.right) : score w r p false + score w r p true = 1 := by
  simp only [score, cause, Bool.false_eq_true, if_false, if_true, same]
  have e := win_eq p false
  have f := win_eq p true
  cases out : r p (w p.right) <;> simp_all

theorem oneBit (w : Nat → Bool) (r : Pair → Bool → Bool) : meanSix (score w r) ≤ 5/6 := by
  have equal : w 0 = w 2 ∨ w 0 = w 3 ∨ w 2 = w 3 := by
    cases w 0 <;> cases w 2 <;> cases w 3 <;> decide
  have bound (p : Pair) := add_le_add (unit w r p false) (unit w r p true)
  unfold meanSix
  rcases equal with a | b | c
  · linarith only [collision w r .zeroTwo a, bound .zeroThree, bound .twoThree]
  · linarith only [collision w r .zeroThree b, bound .zeroTwo, bound .twoThree]
  · linarith only [collision w r .twoThree c, bound .zeroTwo, bound .zeroThree]

theorem publicCoin {ι : Type} [Fintype ι] (μ : ι → ℝ) (nn : ∀ i, 0 ≤ μ i)
    (mass : ∑ i, μ i = 1) (w : ι → Nat → Bool) (r : ι → Pair → Bool → Bool) :
    ∑ i, μ i * meanSix (score (w i) (r i)) ≤ 5/6 := by
  calc
    _ ≤ ∑ i, μ i * (5/6) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (oneBit _ _) (nn i)
    _ = _ := by rw [← Finset.sum_mul, mass, one_mul]

theorem attained :
    meanSix (score (fun i => i == 0) (fun _ y => y)) = 5/6 := by
  change (1 + 1 + 1 + 1 + 0 + 1 : ℝ) / 6 = 5/6
  norm_num

/-- A three-symbol record erases the claimed advantage. -/
theorem threeSymbols (p : Pair) (h : Bool) :
    win p h (cause p h == p.left) = true := by
  cases p <;> cases h <;> rfl

end
#print axioms oneBit
#print axioms publicCoin
#print axioms attained
#print axioms threeSymbols
end RepairVisit
