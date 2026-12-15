import Certificate

/-! Account for a switch relative to the ordinary action when only one can actually be
    tried. Sums over the two sides of a fair coin avoid dividing by two. -/
set_option autoImplicit false

namespace Asked.Advice
open Finset
variable {ι K : Type} [Field K]

def credit (use : Bool) (outcome : K) : K :=
  if use then 2*outcome-1 else 1-2*outcome

/-- A veto or a lost request on both arms is permitted. If the local action does
not change, no trial or postage is needed and the difference is zero. -/
theorem pair (a b reach : K) (g : Bool) (same : g = false → a = b) :
    (if g then reach*credit true a + reach*credit false b else 0) =
      2*reach*(a-b) := by
  cases g
  · simp [same rfl]
  · simp [credit]; ring

/-- Separate the contribution of the change from how often each side answers. -/
theorem unequal (a b p q : K) :
    p*credit true a + q*credit false b =
      (p+q)*(a-b)+(p-q)*(a+b-1) := by
  simp [credit]
  ring

/-- Missing at the same *constant* rate throughout only rescales the total.
If delivery varies by recipient, the weighted total can favor a different action. -/
theorem constantReach (s : Finset ι) (a b : ι → K) (p : K) (different : ι → Bool)
    (same : ∀ i, different i = false → a i = b i) :
    (∑ i ∈ s, if different i then p*credit true (a i) + p*credit false (b i) else 0) =
      2*p*((∑ i ∈ s, a i) - ∑ i ∈ s, b i) := by
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun i _ => pair (a i) (b i) p (different i) (same i))

/-- Even perfect within-site symmetry is not enough for population ordering.
In one group ten out of a hundred reports arrive, elsewhere all arrive.
Totals, in common units, compare +30%, -10% with -10%, +3%. -/
theorem selection :
    let f := (30 : Int)
    let g := (-10 : Int)
    let h := (-10 : Int)
    let k := (3 : Int)
    f+g > h+k ∧ f+g > 0 ∧ h+k < 0 ∧
      10*f+100*g < 10*h+100*k ∧ 10*f+100*g < 0 ∧ 10*h+100*k > 0 := by decide

end Asked.Advice
