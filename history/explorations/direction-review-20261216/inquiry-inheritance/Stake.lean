import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paying for one more check

After seeing the inputs, choose the signed forecasts before learning any
outcome. The guarantee covers *all* sign vectors on this finite batch.
The exact worst sign vector need not occur in a restricted environment.
Everything below uses integers. Scale S = 1024 is one instance.

The numerator is S² times total squared-loss improvement over predicting
zero. Dividing by 2S gives each of two people their share, in ticks of
size 1/S. Both pay from their own balances. The fixed future commitments
are specified separately from the current wager.
-/
namespace Stake

variable {I : Type} [Fintype I]

def signs (y : I → ℤ) := ∀ i, y i = 1 ∨ y i = -1

def numerator (S : ℕ) (a y : I → ℤ) :=
  ∑ i, (2 * (S : ℤ) * a i * y i - (a i)^2)

def exposure (S : ℕ) (a : I → ℤ) :=
  ∑ i, (2 * (S : ℤ) * |a i| + (a i)^2)

def adverse (a : I → ℤ) (i : I) : ℤ := if a i < 0 then 1 else -1

theorem lower (S : ℕ) (a y : I → ℤ) (hy : signs y) :
    -exposure S a ≤ numerator S a y := by
  unfold exposure numerator
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have bound : -|a i| ≤ a i * y i := by
    have high := le_abs_self (a i)
    have low : -a i ≤ |a i| := by simpa using le_abs_self (-a i)
    rcases hy i with h | h
    · rw [h, mul_one]
      omega
    · rw [h, mul_neg_one]
      exact neg_le_neg high
  have step := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2 * (S : ℤ) by omega)
  linarith only [step]

theorem attained (S : ℕ) (a : I → ℤ) :
    signs (adverse a) ∧ numerator S a (adverse a) = -exposure S a := by
  constructor
  · intro i
    unfold adverse
    split <;> simp
  unfold numerator exposure
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold adverse
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]
    ring

/-- B is the available budget in numerator units, net of commitments. -/
theorem safe_iff (S : ℕ) (a : I → ℤ) (B : ℤ) :
    (∀ y, signs y → -B ≤ numerator S a y) ↔ exposure S a ≤ B := by
  constructor
  · intro safe
    obtain ⟨allowed,equal⟩ := attained S a
    have test := safe _ allowed
    rw [equal, neg_le_neg_iff] at test
    exact test
  · intro enough y hy
    exact (neg_le_neg enough).trans (lower S a y hy)

theorem monotone (S : ℕ) (a b : I → ℤ) (h : ∀ i, |a i| ≤ |b i|) :
    exposure S a ≤ exposure S b := by
  apply Finset.sum_le_sum
  intro i _
  have sq : (a i)^2 ≤ (b i)^2 := by
    rw [← sq_abs, ← sq_abs (b i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  exact add_le_add (mul_le_mul_of_nonneg_left (h i) (by omega)) sq

/-- t has already been quantized. Division is on natural magnitudes,
then the original sign is restored, including on negative inputs. -/
def scaled (S : ℕ) (t : I → ℤ) (c : ℕ) (i : I) : ℤ :=
  let magnitude : ℤ := (c * (t i).natAbs / S : ℕ)
  if t i < 0 then -magnitude else magnitude

omit [Fintype I] in
theorem magnitude (S : ℕ) (t : I → ℤ) (c : ℕ) (i : I) :
    |scaled S t c i| = ((c * (t i).natAbs / S : ℕ) : ℤ) := by
  unfold scaled
  split
  · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]

omit [Fintype I] in
theorem full (S : ℕ) (hs : 0 < S) (t : I → ℤ) : scaled S t S = t := by
  funext i
  unfold scaled
  rw [Nat.mul_div_cancel_left _ hs, Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h, neg_neg]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

theorem scaled_mono (S : ℕ) (t : I → ℤ) :
    Monotone (fun c => exposure S (scaled S t c)) := by
  intro c d h
  apply monotone
  intro i
  rw [magnitude, magnitude, Int.ofNat_le]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Ascend from zero, retaining the last affordable level. -/
def ascend (cost : ℕ → ℤ) (budget : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let k := ascend cost budget n
    if k = n ∧ cost (n+1) ≤ budget then n+1 else k

theorem ascend_spec (cost : ℕ → ℤ) (B : ℤ)
    (mono : Monotone cost) (start : cost 0 ≤ B) (n : ℕ) :
    ascend cost B n ≤ n ∧ cost (ascend cost B n) ≤ B ∧
    ∀ c ≤ n, cost c ≤ B → c ≤ ascend cost B n := by
  induction n with
  | zero => exact ⟨le_rfl,start,fun _ h _ => h⟩
  | succ n ih =>
    obtain ⟨lim,ok,maximal⟩ := ih
    rw [ascend]
    split
    · rename_i h
      exact ⟨le_rfl,h.2,fun _ hc _ => hc⟩
    · rename_i h
      refine ⟨lim.trans (Nat.le_succ _),ok,?_⟩
      intro c hc affordable
      rcases Nat.eq_or_lt_of_le hc with eq | lt
      · subst c
        have atN := (mono (Nat.le_succ n)).trans affordable
        exact (h ⟨le_antisymm lim (maximal n le_rfl atN),affordable⟩).elim
      · exact maximal c (Nat.le_of_lt_succ lt) affordable

def choose (S : ℕ) (t : I → ℤ) (B : ℤ) :=
  ascend (fun c => exposure S (scaled S t c)) B S

/-- Safety at level c is exactly the initial interval ending at the
computed choice. The algorithm has no access to the outcome vector. -/
theorem largest (S : ℕ) (t : I → ℤ) (B : ℤ) (nonneg : 0 ≤ B) :
    choose S t B ≤ S ∧
    ∀ c ≤ S, c ≤ choose S t B ↔
      ∀ y, signs y → -B ≤ numerator S (scaled S t c) y := by
  have base : exposure S (scaled S t 0) ≤ B := by
    simpa [scaled,exposure] using nonneg
  obtain ⟨lim,ok,maximal⟩ := ascend_spec _ _ (scaled_mono S t) base S
  refine ⟨lim,?_⟩
  intro c hc
  rw [safe_iff]
  exact ⟨fun h => (scaled_mono S t h).trans ok, maximal c hc⟩

/-! Each person's income is the total numerator divided by 2S,
rounded to the nearest tick. On a tie choose the even neighbor.
Euclidean division makes q the floor also for a negative numerator. -/

def income (S : ℕ) (z : ℤ) : ℤ :=
  let q := z / (2 * (S : ℤ))
  let r := z % (2 * (S : ℤ))
  if r < S ∨ (r = S ∧ q % 2 = 0) then q else q + 1

/-- Exact inclusive threshold, including negative half-ticks. -/
theorem rounded_iff (S : ℕ) (hs : 0 < S) (z k : ℤ) :
    k ≤ income S z ↔ 2 * (S : ℤ) * k - S + k % 2 ≤ z := by
  let d : ℤ := 2 * (S : ℤ)
  let q := z / d
  let r := z % d
  have pos : 0 < d := by unfold d; omega
  have div : d * q + r = z := Int.mul_ediv_add_emod z d
  have lo : 0 ≤ r := Int.emod_nonneg z pos.ne'
  have hi : r < d := by
    simpa only [Int.natCast_natAbs, abs_of_nonneg pos.le] using Int.emod_lt z pos.ne'
  have double : d = 2 * (S : ℤ) := rfl
  change k ≤ (if r < S ∨ (r = S ∧ q % 2 = 0) then q else q + 1) ↔
      d * k - S + k % 2 ≤ z
  by_cases large : k ≤ q
  · have enough := mul_le_mul_of_nonneg_left large pos.le
    split <;> omega
  by_cases small : q + 2 ≤ k
  · have short := mul_le_mul_of_nonneg_left small pos.le
    rw [mul_add, mul_two] at short
    split <;> omega
  have boundary : k = q + 1 := by omega
  rw [boundary, mul_add, mul_one]
  split <;> omega

/-- Amount in numerator units that one can lose while retaining a
given integer slack after settlement. The half-tick depends on parity. -/
def allowance (S : ℕ) (slack : ℤ) :=
  2 * (S : ℤ) * slack + S - slack % 2

def kept (S : ℕ) (a : I → ℤ) (left right dueL dueR : ℤ) :=
  ∀ y, signs y →
    dueL ≤ left + income S (numerator S a y) ∧
    dueR ≤ right + income S (numerator S a y)

theorem pair_iff (S : ℕ) (hs : 0 < S) (a : I → ℤ) (left right dueL dueR : ℤ) :
    kept S a left right dueL dueR ↔
      exposure S a ≤ allowance S (min (left-dueL) (right-dueR)) := by
  rw [← safe_iff]
  unfold kept
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  let slack := min (left-dueL) (right-dueR)
  have both : ∀ v : ℤ, (dueL ≤ left + v ∧ dueR ≤ right + v) ↔ -slack ≤ v := by
    intro v
    change _ ↔ -min _ _ ≤ v
    rw [neg_le, le_min_iff]
    omega
  rw [both, rounded_iff _ hs]
  change _ ↔ -allowance S slack ≤ numerator S a y
  unfold allowance
  rw [mul_neg]
  omega

/-- A conservative choice ignoring the partial tick is sufficient.
The exact additional room is available via pair_iff above. -/
theorem retain (S : ℕ) (hs : 0 < S) (t : I → ℤ) (left right dueL dueR : ℤ)
    (hl : dueL ≤ left) (hr : dueR ≤ right) :
    kept S (scaled S t (choose S t (2 * (S : ℤ) * min (left-dueL) (right-dueR))))
      left right dueL dueR := by
  let slack := min (left-dueL) (right-dueR)
  have ok : 0 ≤ slack := le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  let B := 2 * (S : ℤ) * slack
  have lim := largest S t B (mul_nonneg (by omega) ok)
  have guarantee := (safe_iff S _ B).mp ((lim.2 _ lim.1).mp le_rfl)
  rw [pair_iff _ hs]
  refine guarantee.trans ?_
  change B ≤ allowance S slack
  unfold allowance B
  omega

/-- The same scan is exact for two separate accounts when its budget
includes the half-tick allowed by the actual settlement convention. -/
theorem pair_largest (S : ℕ) (hs : 0 < S) (t : I → ℤ) (left right dueL dueR : ℤ)
    (hl : dueL ≤ left) (hr : dueR ≤ right) :
    let B := allowance S (min (left-dueL) (right-dueR))
    choose S t B ≤ S ∧
    ∀ c ≤ S, c ≤ choose S t B ↔ kept S (scaled S t c) left right dueL dueR := by
  let slack := min (left-dueL) (right-dueR)
  have ok : 0 ≤ slack := le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have enough : 0 ≤ allowance S slack := by
    unfold allowance
    have prod := mul_nonneg (show 0 ≤ 2 * (S : ℤ) by omega) ok
    omega
  obtain ⟨lim,exactly⟩ := largest S t _ enough
  refine ⟨lim,?_⟩
  intro c hc
  rw [exactly c hc, safe_iff, pair_iff _ hs]

-- A negative prediction is scaled toward zero. At S = 4 and slack 5,
-- level 3 can lose 42 numerator units, which round to five ticks.
private def trial (i : Fin 2) : ℤ := if i.val = 0 then 4 else -2
#guard scaled 4 trial 3 1 == -1
#guard exposure 4 (scaled 4 trial 3) == 42
#guard numerator 4 (scaled 4 trial 3) (adverse (scaled 4 trial 3)) == -42
#guard choose 4 trial 40 == 2
#guard choose 4 trial (allowance 4 5) == 3
#guard income 4 (-42) == -5
#guard income 1024 (-1024) == 0
#guard income 1024 (-3072) == -2
#guard income 1024 (-3071) == -1
#guard income 1024 3072 == 2

#print axioms lower
#print axioms attained
#print axioms safe_iff
#print axioms monotone
#print axioms magnitude
#print axioms full
#print axioms scaled_mono
#print axioms ascend_spec
#print axioms largest
#print axioms rounded_iff
#print axioms pair_iff
#print axioms retain
#print axioms pair_largest
end Stake
