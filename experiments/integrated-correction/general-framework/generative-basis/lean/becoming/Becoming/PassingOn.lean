import Becoming.Drift
import Becoming.FreeEnergyCounting
import Becoming.Change

/-!
# When the best learner rises above the teacher

Each learner copies the same best teacher, scoring 2 for a gain and 0 for a loss against
the teacher's 1. With independent copies of natural weights `a` and `b`, a nonempty
cohort's best gains unless all lose. Its expected score after one handoff is above, at
or below the teacher's level according as the whole weight exceeds, equals or falls below
twice the all-loss weight. With positive gain weight, the expected best exceeds the
teacher's level from a first size at most `b + 1`. The counting identities include size
zero by scoring an empty course at zero. Reading the weighted score as the expected
maximum requires a nonempty cohort and positive total weight.

The proof joins the lost and total course weights to the maximum of the actual scores,
then uses the counting Bernoulli inequality and the first true test. Cultural transmission
is a reading when the copying premises fit. One learner can tie or fall, zero gain never
rises, and an empty cohort has no best. Sharing one error, retaining the teacher, or
copying a weaker teacher changes the comparison.
-/

namespace Becoming
namespace PassingOn

open Typicality

/-- The best score among the actual learners. An empty cohort contributes no score. -/
def best? (w : List Bool) : Option Nat := (w.map (fun g => if g then 2 else 0)).max?

def B (a b N : Nat) : Nat :=
  total (Typicality.courses N) (fun w => (best? w).getD 0 * weight a b w)

def T (a b N : Nat) : Nat := (a + b) ^ N

theorem best_cons : ∀ (g : Bool) (w : List Bool),
    best? (g :: w) = some (if ones (g :: w) = 0 then 0 else 2)
  | g, [] => by cases g <;> rfl
  | g, h :: w => by
    cases g <;> cases h
    · exact best_cons false w
    · exact best_cons true w
    · exact best_cons true w
    · exact best_cons true w

theorem best_balance (a b N : Nat) :
    B a b N + 2 * b ^ N = 2 * T a b N := by
  unfold B T
  rw [← Drift.lost_weight a b N, ← total_weight a b N, ← total_mul, ← total_mul, ← total_add]
  apply Typicality.total_congr
  intro w
  cases w with
  | nil => rfl
  | cons g w =>
    rw [best_cons]
    unfold Drift.lost
    split
    · change 0 * _ + _ = _
      rw [Nat.zero_mul, Nat.zero_add]
    · rfl

theorem best_direction (a b N : Nat) :
    compare (B a b N) (T a b N) = compare (T a b N) (2 * b ^ N) := by
  have balance := best_balance a b N
  rw [Naturals.two_mul (T a b N)] at balance
  have shift (x y c : Nat) : compare (x + c) (y + c) = compare x y := by
    change compareOfLessAndEq _ _ = compareOfLessAndEq x y
    unfold compareOfLessAndEq
    if lt : x < y then rw [if_pos lt, if_pos (Nat.add_lt_add_right lt c)]
    else
      rw [if_neg lt, if_neg (fun h => lt (Nat.lt_of_add_lt_add_right h))]
      if eq : x = y then rw [if_pos eq, if_pos (congrArg (· + c) eq)]
      else rw [if_neg eq, if_neg (fun h => eq (add_right_cancel c h))]
  rw [← shift (B a b N) _ (2 * b ^ N), balance, Nat.add_comm (T a b N) (2 * b ^ N), shift]

/-- Bernoulli at exponent `b` leaves at least the positive count `b ^ b` to spare. -/
theorem rises_by_bound (a b : Nat) (gain : 0 < a) : 2 * b ^ (b + 1) < T a b (b + 1) := by
  have lower : b + 1 ≤ a + b := Nat.add_comm b a ▸ Nat.add_le_add_left gain b
  have bound := Nat.le_trans (Nat.mul_le_mul_right (b ^ b) (Nat.mul_le_mul_left (b + 1) lower))
    (FreeEnergyCounting.bernoulli (a + b) b b)
  rw [mul_assoc_nat, Nat.succ_mul b (b ^ b), Nat.mul_add, Nat.succ_mul, Nat.succ_mul,
    Nat.pow_succ b, Nat.mul_comm (b ^ b) b, Nat.add_assoc (b * (b * b ^ b)),
    ← Nat.add_assoc (b * b ^ b), ← Naturals.two_mul,
    Nat.add_comm ((a + b) ^ (b + 1))] at bound
  unfold T
  rw [Nat.pow_succ b, Nat.mul_comm (b ^ b) b]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (FreeEnergyCounting.self_pow_pos b))
    (Naturals.le_of_add_le_add_left bound)

theorem first_rising_size (a b : Nat) (gain : 0 < a) :
    ∃ k : Nat, 0 < k ∧ k ≤ b + 1 ∧
      ∀ N : Nat, k ≤ N ↔ T a b N < B a b N := by
  let rises := fun n => decide (2 * b ^ n < T a b n)
  have yes : rises (b + 1) = true := decide_eq_true (rises_by_bound a b gain)
  obtain ⟨k, clearBefore, yesK⟩ := Clear.first_of_true rises yes
  have least {n : Nat} (hit : rises n = true) : k ≤ n :=
    Nat.le_of_not_lt fun lt => Clear.not_both (Clear.false_before rises clearBefore lt) hit
  have positive : 0 < k := Nat.pos_of_ne_zero fun eq => by
    subst k
    contradiction
  refine ⟨k, positive, least yes, fun N => ?_⟩
  have balance := best_balance a b N
  rw [Naturals.two_mul (T a b N)] at balance
  have persist {n : Nat} (h : 2 * b ^ n < T a b n) : 2 * b ^ (n + 1) < T a b (n + 1) := by
    rw [Nat.pow_succ, ← mul_assoc_nat]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left b a))
      (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_lt_of_le gain (Nat.le_add_right a b)))
  have above {m : Nat} (le : k ≤ m) : 2 * b ^ m < T a b m := by
    induction le with
    | refl => exact of_decide_eq_true yesK
    | step _ ih => exact persist ih
  constructor
  · intro le
    exact Nat.lt_of_add_lt_add_right (balance.symm ▸ Nat.add_lt_add_left (above le) (T a b N))
  · intro high
    exact least (decide_eq_true (Nat.lt_of_add_lt_add_left
      (balance ▸ Nat.add_lt_add_right high (2 * b ^ N))))

theorem one_learner_falls {a b : Nat} (loss : a < b) : B a b 1 < T a b 1 := by
  change 2 * (a * 1) + (0 * (b * 1) + 0) < 1 * (a + b)
  rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Naturals.two_mul]
  exact Nat.add_lt_add_left loss a

theorem tie_wall : B 1 1 1 = T 1 1 1 := by decide

theorem no_gain_wall (N : Nat) : B 0 1 N = 0 := by
  have balance := best_balance 0 1 N
  change B 0 1 N + 2 * 1 ^ N = 2 * 1 ^ N at balance
  exact add_right_cancel _ (balance.trans (Nat.zero_add _).symm)

theorem empty_cohort : best? [] = none := rfl

/-- The independent pair's weighted score is 10 at total weight 9.
Repeating a single draw loses on weight 2 of 3. -/
theorem shared_error_wall : B 1 2 2 = 10 ∧ T 1 2 2 = 9 ∧
    total [true, false] (fun g => if best? [g, g] = some 0 then weight 1 2 [g] else 0) = 2 ∧
    T 1 2 1 = 3 := by decide

theorem retaining_teacher (w : List Bool) : 1 ≤ max 1 ((best? w).getD 0) := by
  change 1 ≤ if 1 ≤ (best? w).getD 0 then _ else _
  split
  · assumption
  · exact Nat.le_refl 1

theorem weaker_teacher_wall : best? [true] = some 2 ∧ (best? [true]).getD 0 < 3 := by decide

end PassingOn
end Becoming
