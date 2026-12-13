import BitLimit

/-! An early binary measurement cannot beat the one-bit bound even if the
recipient learns the pair before processing its result. The measurement's
probabilities may be any numbers in [0,1]. -/
namespace RepairVisit
open AfterLoss
noncomputable section

def UnitRate (x : ℝ) := 0 ≤ x ∧ x ≤ 1

/-- t is the probability of signal 1 for a port. a and b are the
probabilities of choosing left on signal 1 and 0 for this pair. -/
def leftChance (t a b : ℝ) := t*a + (1-t)*b

theorem onePair {a b : ℝ} (ha : UnitRate a) (hb : UnitRate b) (x y : ℝ) :
    leftChance x a b + (1 - leftChance y a b) ≤ 1 + |x-y| := by
  calc
    _ = 1 + (x-y)*(a-b) := by unfold leftChance; ring
    _ ≤ 1 + |x-y| := by
      have diff : |a-b| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
      have h := le_abs_self ((x-y)*(a-b))
      rw [abs_mul] at h
      linarith [mul_le_mul_of_nonneg_left diff (abs_nonneg (x-y))]

private theorem spread {x y z : ℝ} (hx : UnitRate x) (hy : UnitRate y) (hz : UnitRate z) :
    |x-y| + |x-z| + |y-z| ≤ 2 := by
  unfold UnitRate at *
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

def post (t : Nat → ℝ) (a b : Pair → ℝ) (p : Pair) (h : Bool) :=
  let l := leftChance (t (cause p h)) (a p) (b p)
  if h then 1-l else l

/-- Even a randomized decoder selected specifically for each pair cannot
compensate for having to use a fixed binary measurement on all pairs. -/
theorem fixedRead (t : Nat → ℝ) (ht : ∀ i, UnitRate (t i))
    (a b : Pair → ℝ) (ha : ∀ p, UnitRate (a p)) (hb : ∀ p, UnitRate (b p)) :
    meanSix (post t a b) ≤ 5/6 := by
  simp only [meanSix, post, cause, Bool.false_eq_true, if_false, if_true, Pair.left, Pair.right]
  linarith only [onePair (ha .zeroTwo) (hb .zeroTwo) (t 0) (t 2),
    onePair (ha .zeroThree) (hb .zeroThree) (t 0) (t 3),
    onePair (ha .twoThree) (hb .twoThree) (t 2) (t 3), spread (ht 0) (ht 2) (ht 3)]

end
#print axioms fixedRead
end RepairVisit
