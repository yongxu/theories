import Becoming.ConditionalWeights
import Becoming.Cascade
import Becoming.GrammarLaws
import Becoming.Loops
import Becoming.ReadInTime
import Becoming.LegacyPrelude

/-!
# When an odd jury improves on one judge

On one binary question each judge is correct with natural weight `p` and wrong with weight
`q`. The judges have the same weights, and weights multiply along a course. With `2*k+1`
judges, `errorMass` counts the weight having at least `k+1` errors. The whole weighs
`(p+q)^(2*k+1)`; a share is read when the whole is positive.

Adding two judges can reverse a verdict only across the two middle counts. Those counts have
equal multiplicity. Their balance (`jury_balance`) holds for all weights. Each added pair
strictly lowers the error share for `0 < q < p` (`jury_improves`) and strictly raises it
for `0 < p < q` (`jury_worsens`). For `q ≤ p`, `jury_step` gives the exact error reduction,
`jury_vs_one` bounds the error by one judge's, and `jury_tail` bounds the error mass
by `2*q*(4*p*q)^k`. Exchanging the weights complements the error mass (`jury_complement`).
The error share tends to zero for `q < p` (`jury_vanishes`) and to one for `p < q`
(`jury_error_tends_to_one`). At equal positive weights it stays at one half at every
odd size (`fair_stays_half`). The two unanimous courses (`unanimous_course`) give lower
bounds on error and correct mass (`unanimous_error_le`, `unanimous_correct_le`). Each verdict
has positive mass exactly when its vote weight is positive (`jury_error_pos_iff`,
`jury_correct_pos_iff`).

By proof the counts use Typicality's course extension, product weights and exponential tilt,
Loops' Pascal counts, and the outgrowth of powers. On any weighted list of worlds, the
majority of any positive number of reports copying the first has exactly the first report's
share (`copy_share`, through the copying turns and ConditionalWeights' mass congruence).
Copied witnesses and reviewer counts by cause are related readings under their own premises.

Three periphery results in `CorrectionPopulation` correspond by recognition at three judges.
`independent_error_formula` gives 3x² − 2x³ at x = q/(p+q), `independent_gain` is the first
strict improvement, and `shared_error_no_gain` is the copying equality. The periphery's
`common_mode_floor` and `common_mode_floor_any_count` give the error floor in a different
model where a common shock makes every report wrong.

At weights (2,1), three copies, three independent judges, and an equal mixture have majority
error shares 1/3, 7/27 and 8/27. Every judge in the mixture errs on 18 of 54. Worse-than-chance
judges can raise majority error, the tail bound fails at (0,1), and counting ties wrong can
make two judges worse than one. With three individually strict rankings, pairwise majority
can favor A over B, B over C, and C over A (`majority_cycle`).

Read as 兼听则明，偏信则暗, independent judgments can improve a majority while copies preserve
one source's error. The saying asks how a ruler weighs advisers, beyond a binary vote count.
-/

namespace Becoming
namespace JudgingTogether

open Typicality

/-- Total weight of courses with at least k errors. True records an error. -/
def tailMass (p q n k : Nat) : Nat := total (Typicality.courses n) (atLeast q p k)

/-- The error mass of an odd jury. -/
def errorMass (p q k : Nat) : Nat := tailMass p q (2 * k + 1) (k + 1)

def indicator (k i : Nat) : Nat := if i = k then 1 else 0

/-- Count courses by the number of errors (true) or correct votes (false). -/
def tally (errors : Bool) (n : Nat) (f : Nat → Nat) : Nat :=
  total (Typicality.courses n) (fun w => f (if errors then ones w else zeros w))

theorem tally_step (b : Bool) (n : Nat) (f : Nat → Nat) :
    tally b (n + 1) f = tally b n (fun i => f (i + 1) + f i) := by
  unfold tally
  rw [Typicality.courses, total_extend]
  apply total_congr
  intro w
  cases b
  · exact Nat.add_comm _ _
  · rfl

theorem tally_indicator (b : Bool) : ∀ n k, tally b n (indicator k) = Loops.binom n k
  | 0, 0 => by cases b <;> rfl
  | 0, k + 1 => by cases b <;> rfl
  | n + 1, 0 => by
    rw [tally_step]
    have drop : ∀ i, indicator 0 (i + 1) + indicator 0 i = indicator 0 i := fun i =>
      (congrArg (· + indicator 0 i) (if_neg (Naturals.succ_ne_zero i))).trans (Nat.zero_add _)
    exact (total_congr (fun w => drop _) _).trans ((tally_indicator b n 0).trans
      ((Loops.binom_zero n).trans (Loops.binom_zero (n + 1)).symm))
  | n + 1, k + 1 => by
    have next (i : Nat) : indicator (k + 1) (i + 1) = indicator k i := by
      unfold indicator
      by_cases e : i = k
      · rw [if_pos e, if_pos (congrArg Nat.succ e)]
      · rw [if_neg e, if_neg (fun h => e (Nat.succ.inj h))]
    rw [tally_step]
    change total _ (fun w => indicator (k + 1) _ + indicator (k + 1) _) = _
    rw [total_add, total_congr (fun w => next (if b then ones w else zeros w))]
    exact Naturals.add_congr (tally_indicator b n k) (tally_indicator b n (k + 1))

theorem tail_step (p q n k : Nat) :
    tailMass p q (n + 1) (k + 1) = q * tailMass p q n k + p * tailMass p q n (k + 1) := by
  unfold tailMass
  rw [Typicality.courses, total_extend, ← total_mul, ← total_mul, ← total_add]
  apply total_congr
  intro w
  change (if k + 1 ≤ ones w + 1 then q * weight q p w else 0) +
      (if k + 1 ≤ ones w then p * weight q p w else 0) = _
  unfold atLeast
  apply Naturals.add_congr
  · cases Nat.decLe k (ones w) with
    | isTrue h => rw [if_pos (Nat.succ_le_succ h), if_pos h]
    | isFalse h => rw [if_neg (fun e => h (Nat.le_of_succ_le_succ e)), if_neg h, Nat.mul_zero]
  · cases Nat.decLe (k + 1) (ones w) with
    | isTrue h => rw [if_pos h, if_pos h]
    | isFalse h => rw [if_neg h, if_neg h, Nat.mul_zero]

/-- Peeling off exactly a errors and b correct votes. Either count indexes the Pascal row. -/
theorem tail_cut (p q a b : Nat) (errors : Bool) :
    tailMass p q (a + b) a = tailMass p q (a + b) (a + 1) +
      Loops.binom (a + b) (if errors then a else b) * (q ^ a * p ^ b) := by
  rw [← tally_indicator errors]
  unfold tailMass tally
  rw [← total_mul_right, ← total_add]
  apply total_congr_mem
  intro w mem
  have lengthSum := (ones_add_zeros w).trans (mem_courses_iff.mp mem)
  have pair : ones w = a ↔ zeros w = b :=
    ⟨fun e => Naturals.add_left_cancel (e ▸ lengthSum),
     fun e => add_right_cancel _ (e ▸ lengthSum)⟩
  have index : (if errors then ones w else zeros w) = (if errors then a else b) ↔ ones w = a := by
    cases errors
    · exact pair.symm
    · exact Iff.rfl
  unfold atLeast indicator
  rcases Nat.lt_trichotomy (ones w) a with early | exactCount | late
  · rw [if_neg (Nat.not_le_of_gt early), if_neg (Nat.not_le_of_gt (Nat.lt_succ_of_lt early)),
      if_neg (fun e => (Nat.ne_of_lt early) (index.mp e)), Nat.zero_mul]
  · rw [if_pos (Nat.le_of_eq exactCount.symm),
      if_neg (exactCount ▸ Nat.not_succ_le_self a : ¬ a + 1 ≤ ones w),
      if_pos (index.mpr exactCount), Nat.one_mul, Nat.zero_add, weight_pow,
      pair.mp exactCount, exactCount]
  · rw [if_pos (Nat.le_of_lt late), if_pos (show a + 1 ≤ ones w from late),
      if_neg (fun e => (Nat.ne_of_gt late) (index.mp e)), Nat.zero_mul, Nat.add_zero]

/-- On the enlarged course space, new error mass plus recovered errors equals
old error mass plus errors introduced by the two new judges. -/
theorem jury_balance (p q k : Nat) :
    errorMass p q (k + 1) + Loops.binom (2 * k + 1) k * (p * q) ^ (k + 1) * p =
      (p + q) ^ 2 * errorMass p q k + Loops.binom (2 * k + 1) k * (p * q) ^ (k + 1) * q := by
  let n := 2 * k + 1
  have lo : k + (k + 1) = n := by unfold n; rw [Naturals.two_mul]; rfl
  have hi : (k + 1) + k = n := (Nat.add_comm _ _).trans lo
  have low := tail_cut p q k (k + 1) true
  have high := tail_cut p q (k + 1) k false
  rw [lo] at low
  rw [hi] at high
  change tailMass p q n k = tailMass p q n (k + 1) + Loops.binom n k * (q ^ k * p ^ (k + 1)) at low
  change tailMass p q n (k + 1) = tailMass p q n (k + 2) + Loops.binom n k * (q ^ (k + 1) * p ^ k) at high
  change tailMass p q (n + 2) (k + 2) + _ = (p + q) ^ 2 * tailMass p q n (k + 1) + _
  let c := Loops.binom n k * (p * q) ^ k
  have lower : Loops.binom n k * (q ^ k * p ^ (k + 1)) = c * p := by
    unfold c
    rw [Nat.pow_succ, Naturals.mul_pow_eq]
    simp only [-eq_self, mul_assoc_nat, Nat.mul_comm]
    rfl
  have upper : Loops.binom n k * (q ^ (k + 1) * p ^ k) = c * q := by
    unfold c
    rw [Nat.pow_succ, Naturals.mul_pow_eq]
    simp only [-eq_self, mul_assoc_nat, mul_turn, Nat.mul_comm]
    rfl
  rw [lower] at low
  rw [upper] at high
  have gain : Loops.binom n k * (p * q) ^ (k + 1) = c * (p * q) := (mul_assoc_nat _ _ _).symm
  rw [tail_step p q (n + 1) (k + 1), tail_step p q n k, tail_step p q n (k + 1), low, high, gain]
  generalize tailMass p q n (k + 2) = t
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, add_mul_split]
  simp only [mul_assoc_nat, mul_turn, Nat.mul_comm]
  simp only [-eq_self, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rfl

/-- The exact reduction in error mass, with both juries weighed on the enlarged space. -/
theorem jury_step (p q k : Nat) (h : q ≤ p) :
    errorMass p q (k + 1) + Loops.binom (2 * k + 1) k * (p * q) ^ (k + 1) * (p - q) =
      (p + q) ^ 2 * errorMass p q k := by
  apply add_right_cancel (Loops.binom (2 * k + 1) k * (p * q) ^ (k + 1) * q)
  rw [Nat.add_assoc, Nat.add_comm (_ * (p - q)), ← Nat.mul_add, add_sub_of_le h]
  exact jury_balance p q k

theorem binom_pos : ∀ n i, i ≤ n → 0 < Loops.binom n i
  | n, 0, _ => (Loops.binom_zero n).symm ▸ Nat.zero_lt_one
  | 0, i + 1, h => False.elim (Nat.not_succ_le_zero i h)
  | n + 1, i + 1, h =>
    Nat.lt_of_lt_of_le (binom_pos n i (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem jury_improves (p q k : Nat) (hq : 0 < q) (h : q < p) :
    errorMass p q (k + 1) < (p + q) ^ 2 * errorMass p q k := by
  have index : k ≤ 2 * k + 1 := by
    rw [Naturals.two_mul]
    exact Nat.le_trans (Nat.le_add_right k k) (Nat.le_succ _)
  rw [← jury_step p q k (Nat.le_of_lt h)]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (binom_pos _ _ index) (Nat.pow_pos (Nat.mul_pos (Nat.lt_trans hq h) hq)))
    (SupportGated.sub_pos_of_lt h))

/-- When wrong votes have the greater weight, each added pair raises the error share. -/
theorem jury_worsens (p q k : Nat) (hp : 0 < p) (below : p < q) :
    (p + q) ^ 2 * errorMass p q k < errorMass p q (k + 1) := by
  let pivot := Loops.binom (2*k+1) k * (p*q)^(k+1)
  have index : k ≤ 2*k+1 := by
    rw [Naturals.two_mul]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  have pos : 0 < pivot :=
    Nat.mul_pos (binom_pos _ _ index) (Nat.pow_pos (Nat.mul_pos hp (Nat.lt_trans hp below)))
  apply Nat.lt_of_not_ge
  intro noRise
  exact Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt noRise (Nat.mul_lt_mul_of_pos_left below pos))
    (jury_balance p q k)

/-- At an odd size, exchanging correct and wrong weights counts the complementary mass.
In the two balance equations each gain is the other equation's loss. -/
theorem jury_complement (p q k : Nat) :
    errorMass p q k + errorMass q p k = (p + q) ^ (2*k+1) := by
  induction k with
  | zero =>
    change (q*1 + (0+0)) + (p*1 + (0+0)) = 1*(p+q)
    rw [Nat.mul_one, Nat.mul_one, Nat.one_mul]
    exact Nat.add_comm q p
  | succ k ih =>
    let pivot := Loops.binom (2*k+1) k * (p*q)^(k+1)
    have mirror := jury_balance q p k
    rw [Nat.add_comm q p, Nat.mul_comm q p] at mirror
    have both := Naturals.add_congr (jury_balance p q k) mirror
    change (_ + pivot*p) + (_ + pivot*q) = (_ + pivot*q) + (_ + pivot*p) at both
    rw [Nat.add_add_add_comm, Nat.add_add_add_comm (_ * errorMass p q k),
      Nat.add_comm (pivot*q)] at both
    have step := add_right_cancel _ both
    rw [← Nat.mul_add, ih, ← Naturals.pow_add, Nat.add_comm 2 (2*k+1)] at step
    exact step.trans (congrArg ((p+q)^·) (by rw [Nat.mul_succ]))

theorem fair_stays_half (p k : Nat) : errorMass p p k = p * (2 * p) ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step := jury_step p p k (Nat.le_refl p)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero, ← Naturals.two_mul p, ih] at step
    calc
      errorMass p p (k + 1) = (2 * p) ^ 2 * (p * (2 * p) ^ (2 * k)) := step
      _ = p * (2 * p) ^ (2 * (k + 1)) := by
        rw [Nat.mul_succ 2 k, Naturals.pow_add, mul_turn, Nat.mul_comm ((2 * p) ^ 2)]

theorem jury_vs_one (p q k : Nat) (h : q ≤ p) :
    errorMass p q k ≤ q * (p + q) ^ (2 * k) := by
  induction k with
  | zero =>
    show q * 1 + (0 + 0) ≤ q * 1
    exact Nat.le_refl _
  | succ k ih =>
    calc
      errorMass p q (k + 1) ≤ _ := Nat.le_add_right _ _
      _ = _ := jury_step p q k h
      _ ≤ (p + q) ^ 2 * (q * (p + q) ^ (2 * k)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.mul_succ, Naturals.pow_add, mul_turn, Nat.mul_comm ((p + q) ^ 2)]

/-- Exponential tilt of the majority threshold. -/
theorem jury_tail (p q k : Nat) (h : q ≤ p) : errorMass p q k ≤ 2 * q * (4 * p * q) ^ k := by
  cases q with
  | zero =>
    apply Nat.le_trans (jury_vs_one p 0 k h)
    rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_mul]
    exact Nat.le_refl _
  | succ j =>
    let q := j + 1
    have pos : 0 < q := Nat.succ_pos j
    have bound := concentrated q p (k + 1) (2 * k + 1) h
    change errorMass p q k * (p ^ (k + 1) * q ^ (2 * k + 1)) ≤ (q * p + p * q) ^ (2 * k + 1) * q ^ (k + 1) at bound
    apply Nat.le_of_mul_le_mul_right (b := 2 * q * (4 * p * q) ^ k)
      (c := p ^ (k + 1) * q ^ (2 * k + 1)) _ (Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le pos h)) (Nat.pow_pos pos))
    apply Nat.le_trans bound (Nat.le_of_eq ?_)
    rw [Nat.mul_comm q p, ← Naturals.two_mul]
    -- Both sides are their one-vote factors times the k-th power of their two-vote factors.
    simp only [Nat.pow_succ, ← Loops.pow_mul_nat, Naturals.mul_pow_eq,
      Nat.pow_zero, Nat.one_mul]
    change _ = 2 * q * ((2 * 2) ^ k * p ^ k * q ^ k) * _
    rw [Naturals.mul_pow_eq 2 2]
    simp only [-eq_self, mul_assoc_nat, mul_turn, Nat.mul_comm]
    rfl

theorem jury_vanishes (p q M : Nat) (h : q < p) :
    ∃ K, ∀ k ≥ K, M * errorMass p q k < (p + q) ^ (2 * k + 1) := by
  obtain ⟨d, e⟩ := le_dest (Nat.succ_le_of_lt h)
  have square : 4 * p * q < (p + q) ^ 2 := by
    have gap : (p + q) ^ 2 = 4 * p * q + (d + 1) * (d + 1) := by
      rw [e, Nat.succ_add]
      change (q + d + 1 + q) ^ 2 = (2 + 2) * (q + d + 1) * q + (d + 1) * (d + 1)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
        add_mul_split, Nat.mul_add, Naturals.two_mul]
      simp only [-eq_self, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rfl
    rw [gap]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  obtain ⟨K, first⟩ := powers_outgrow (4 * p * q) (M * (2 * q))
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at first
  have start := Nat.lt_of_lt_of_le first (Nat.pow_le_pow_left (Nat.succ_le_of_lt square) K)
  have basePos : 0 < (p + q) ^ 2 := Nat.lt_of_le_of_lt (Nat.zero_le _) square
  refine ⟨K, fun k hk => ?_⟩
  have grow : M * (2 * q) * (4 * p * q) ^ k < ((p + q) ^ 2) ^ k := by
    induction hk with
    | refl => exact start
    | step hk ih =>
      rw [Nat.pow_succ, Nat.pow_succ ((p + q) ^ 2), ← mul_assoc_nat]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt square))
        (Nat.mul_lt_mul_of_pos_right ih basePos)
  have sPos := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.le_add_right p q)
  rw [Loops.pow_mul_nat] at grow
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M (jury_tail p q k (Nat.le_of_lt h)))
    (Nat.lt_of_lt_of_le ((mul_assoc_nat _ _ _) ▸ grow)
      (Nat.le_mul_of_pos_right _ sPos))

/-- The correct share tends to zero whenever wrong votes outweigh correct votes. -/
theorem jury_error_tends_to_one (p q M : Nat) (below : p < q) :
    ∃ K, ∀ k ≥ K, M * ((p+q)^(2*k+1) - errorMass p q k) < (p+q)^(2*k+1) := by
  obtain ⟨K, vanishes⟩ := jury_vanishes q p M below
  refine ⟨K, fun k late => ?_⟩
  have complement := jury_complement p q k
  rw [← complement, Naturals.add_sub_cancel_left, complement, Nat.add_comm p q]
  exact vanishes k late

/-- Strict majority, with true meaning error when the reports are error bits. -/
def maj (w : List Bool) : Bool := decide (w.length < 2 * ones w)

/-- The same majority test used for copied reports has the stated numerator and denominator
on the product courses. -/
theorem jury_share (p q k : Nat) :
    ConditionalWeights.share (Typicality.courses (2 * k + 1)) (weight q p) maj =
      ⟨errorMass p q k, (p + q) ^ (2 * k + 1)⟩ := by
  unfold ConditionalWeights.share
  rw [ConditionalWeights.whole_typical, Nat.add_comm q p, ConditionalWeights.mass_eq_total]
  apply congrArg (fun m => ConditionalWeights.Share.mk m _)
  apply total_congr_mem
  intro w mem
  unfold maj atLeast
  rw [mem_courses_iff.mp mem]
  cases Nat.lt_or_ge k (ones w) with
  | inl more =>
    have enough := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt more)
    have wins : 2 * k + 1 < 2 * ones w := enough
    rw [if_pos (decide_eq_true wins), if_pos (Nat.succ_le_of_lt more)]
  | inr fewer =>
    have small := Nat.mul_le_mul_left 2 fewer
    have loses := Nat.not_lt_of_ge (Nat.le_trans small (Nat.le_succ _))
    rw [if_neg (fun e => loses (of_decide_eq_true e)), if_neg (show ¬ k + 1 ≤ ones w from Nat.not_lt_of_ge fewer)]

theorem copied_acts {W : Type u} (r : Nat → W → Bool) (fallback : Bool) (w : W) :
    ∀ n, (Turns.Copying.turns r fallback).acts w n = List.replicate n (r 0 w)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    change _ ++ [(Turns.Copying.turns r fallback).law (n + 1) _ _] = _
    rw [copied_acts r fallback w (n + 1)]
    exact (GrammarLaws.replicate_succ_append (r 0 w) (n + 1)).symm

theorem maj_copies (b : Bool) (n : Nat) : maj (List.replicate (n + 1) b) = b := by
  have count : ∀ m, ones (List.replicate m b) = if b then m else 0 := by
    intro m
    induction m with
    | zero => cases b <;> rfl
    | succ m ih => cases b <;> first | exact ih | exact congrArg Nat.succ ih
  unfold maj
  rw [GrammarLaws.length_replicate, count]
  cases b
  · exact decide_eq_false (Nat.not_lt_zero _)
  · exact decide_eq_true (by rw [Naturals.two_mul]; exact Nat.lt_add_of_pos_right (Nat.succ_pos n))

/-- The all-wrong and all-correct courses, their verdicts and their weights. -/
theorem unanimous_course (p q k : Nat) (b : Bool) :
    let n := 2*k+1
    let w := List.replicate n b
    w ∈ Typicality.courses n ∧ maj w = b ∧ weight q p w = (if b then q else p)^n := by
  have wt : ∀ n, weight q p (List.replicate n b) = (if b then q else p)^n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => cases b <;> exact (congrArg (_ * ·) ih).trans (Nat.mul_comm _ _)
  exact ⟨mem_courses_iff.mpr (GrammarLaws.length_replicate b _), maj_copies b _, wt _⟩

theorem unanimous_error_le (p q k : Nat) : q^(2*k+1) ≤ errorMass p q k := by
  obtain ⟨inside, verdict, wt⟩ := unanimous_course p q k true
  have part := congrArg ConditionalWeights.Share.part (jury_share p q k)
  change mass _ _ maj = errorMass p q k at part
  rw [ConditionalWeights.mass_eq_total] at part
  change weight q p _ = q^(2*k+1) at wt
  rw [← part, ← wt]
  have counted := le_total_of_mem (q := fun w => if maj w = true then weight q p w else 0) inside
  change (if maj (List.replicate (2*k+1) true) = true then _ else _) ≤ _ at counted
  rw [if_pos verdict] at counted
  exact counted

theorem jury_error_pos_iff (p q k : Nat) : 0 < errorMass p q k ↔ 0 < q := by
  constructor
  · intro pos
    cases q with
    | zero =>
      have bound := jury_vs_one p 0 k (Nat.zero_le p)
      rw [Nat.zero_mul] at bound
      exact Nat.lt_of_lt_of_le pos bound
    | succ q => exact Nat.succ_pos q
  · intro pos
    exact Nat.lt_of_lt_of_le (Nat.pow_pos pos) (unanimous_error_le p q k)

/-- The correct majority has at least the all-correct course's weight, for every q. -/
theorem unanimous_correct_le (p q k : Nat) :
    p^(2*k+1) ≤ (p+q)^(2*k+1) - errorMass p q k := by
  rw [← jury_complement p q k, Naturals.add_sub_cancel_left]
  exact unanimous_error_le q p k

theorem jury_correct_pos_iff (p q k : Nat) :
    0 < (p+q)^(2*k+1) - errorMass p q k ↔ 0 < p := by
  rw [← jury_complement p q k, Naturals.add_sub_cancel_left]
  exact jury_error_pos_iff q p k

theorem copy_share {W : Type u} (Ω : List W) (μ : W → Nat)
    (r : Nat → W → Bool) (fallback : Bool) (n : Nat) :
    ConditionalWeights.share Ω μ (fun w => maj ((Turns.Copying.turns r fallback).acts w (n + 1))) =
      ConditionalWeights.share Ω μ (r 0) := by
  unfold ConditionalWeights.share
  apply congrArg (fun m => ConditionalWeights.Share.mk m _)
  apply ConditionalWeights.mass_congr
  intro w
  rw [copied_acts, maj_copies]

/-- The same three independent source bits feed either three distinct readings or three copies
of the first. Each branch therefore has weight 27. -/
def copiedReports (w : List Bool) : List Bool :=
  (Turns.Copying.turns (fun i bits => Law.memberAt false bits i) false).acts w 3

def copiedError (w : List Bool) : Bool := maj (copiedReports w)

theorem mixture_wall :
    let ws := Typicality.courses 3
    let wt := weight 1 2
    let copies := ConditionalWeights.share ws wt copiedError
    let independent := ConditionalWeights.share ws wt maj
    let worlds := ws.map (fun w => (true, w)) ++ ws.map (fun w => (false, w))
    let reports (bw : Bool × List Bool) := if bw.1 then copiedReports bw.2 else bw.2
    let mixedShare (test : List Bool → Bool) :=
      ConditionalWeights.share worlds (fun bw => wt bw.2) (fun bw => test (reports bw))
    let mixed := mixedShare maj
    let judge (i : Nat) := mixedShare (fun bits => Law.memberAt false bits i)
    copies.part = 9 ∧ copies.whole = 27 ∧ independent.part = 7 ∧ independent.whole = 27 ∧
      mixed.part = 16 ∧ mixed.whole = 54 ∧
      (judge 0).part = 18 ∧ (judge 0).whole = 54 ∧
      (judge 1).part = 18 ∧ (judge 1).whole = 54 ∧
      (judge 2).part = 18 ∧ (judge 2).whole = 54 := by decide

/-- With all the weight on error, the three-judge error mass exceeds the tail bound. -/
theorem tail_bound_fails :
    errorMass 0 1 1 = 1 ∧ 2 * 1 * (4 * 0 * 1) ^ 1 < errorMass 0 1 1 := by decide

theorem competence_and_tie_walls :
    errorMass 1 1 1 = 4 ∧ errorMass 1 2 1 = 20 ∧
      tailMass 2 1 2 1 = 5 ∧ errorMass 2 1 1 = 7 ∧ errorMass 2 1 2 = 51 := by decide

-- The frozen enumeration at (2,1), from three to five judges.
example : errorMass 2 1 2 + 12 = 9 * errorMass 2 1 1 ∧
    4 * errorMass 2 1 2 < 3 ^ 5 ∧ errorMass 2 1 2 ≤ 2 * 8 ^ 2 := by decide

inductive Option3 where | a | b | c

/-- A ballot assigns each alternative its rank, starting at zero. -/
def cycleProfile : List (Option3 → Nat) :=
  [fun | .a => 0 | .b => 1 | .c => 2,
   fun | .a => 2 | .b => 0 | .c => 1,
   fun | .a => 1 | .b => 2 | .c => 0]

abbrev beats (profile : List (Option3 → Nat)) (x y : Option3) : Prop :=
  profile.length < 2 * ones (profile.map (fun rank => decide (rank x < rank y)))

/-- A beats B, B beats C, and C beats A, each by two ballots to one. -/
theorem majority_cycle :
    beats cycleProfile .a .b ∧ beats cycleProfile .b .c ∧ beats cycleProfile .c .a ∧
      ¬ (∀ x y z, beats cycleProfile x y → beats cycleProfile y z → beats cycleProfile x z) := by
  have ab : beats cycleProfile .a .b := by decide
  have bc : beats cycleProfile .b .c := by decide
  exact ⟨ab, bc, by decide, fun trans =>
    (by decide : ¬ beats cycleProfile .a .c) (trans .a .b .c ab bc)⟩

end JudgingTogether
end Becoming
