import Dao.Core.Observation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-!
# When can a reader use the answer?

Each table entry is payoff *mass*, including the probability of that
answer and everything its use changes downstream. In particular, we
do not hold the successor's action or wealth fixed when a sign changes.
No premise here identifies a simulated payoff from a real report.
-/
namespace Reopening
open Dao.Core.Observation.Response

/-- Matching the informed payoff with a coarser record means finding a
single maximizer on each fibre. Unattainable answers have zero mass. -/
theorem noLoss {Y A M : Type} [Fintype Y] (u : Y → A → ℚ)
    (message : Y → M) (pick : Y → A)
    (best : ∀ y a, u y a ≤ u y (pick y)) :
    (∃ choose : M → A, (∑ y, u y (choose (message y))) = ∑ y, u y (pick y)) ↔
    Shared (fun _ => True) message (fun y a => ∀ b, u y b ≤ u y a) := by
  constructor
  · rintro ⟨choose, eq⟩
    have zero : (∑ y, (u y (pick y) - u y (choose (message y)))) = 0 := by
      rw [Finset.sum_sub_distrib, eq, sub_self]
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => sub_nonneg.mpr (best y (choose (message y))))).mp zero
    refine ⟨choose, fun y _ b => ?_⟩
    exact (best y b).trans (le_of_eq (sub_eq_zero.mp (each y (Finset.mem_univ _))))
  · rintro ⟨choose, legal⟩
    refine ⟨choose, Finset.sum_congr rfl fun y _ => ?_⟩
    exact le_antisymm (best y _) (legal y trivial _)

/-- Pairwise disagreement excludes equality even for a reader with a
perfect model. The action itself may be an entire continuation. -/
theorem strictLoss {Y A M : Type} [Fintype Y] (u : Y → A → ℚ)
    (message : Y → M) (pick : Y → A) (best : ∀ y a, u y a ≤ u y (pick y))
    (x y : Y) (same : message x = message y)
    (apart : ∀ a, (∀ b, u x b ≤ u x a) → (∀ b, u y b ≤ u y a) → False)
    (choose : M → A) :
    (∑ z, u z (choose (message z))) < ∑ z, u z (pick z) := by
  apply lt_of_le_of_ne (Finset.sum_le_sum fun z _ => best z _)
  intro eq
  have share := (noLoss u message pick best).mp ⟨choose, eq⟩
  exact conflict (B := fun _ => True) (ok := fun z a => ∀ b, u z b ≤ u z a)
    trivial trivial same apart share

/-- Advantage of the second root over the first, separately for the
minus and plus answer. Both sums may include losses. -/
def gain (m p : ℚ) : ℚ := max 0 m + max 0 p - max 0 (m+p)

theorem difference (a b c d : ℚ) :
    max a b + max c d - max (a+c) (b+d) = gain (b-a) (d-c) := by
  have h (u v : ℚ) : max u v = u + max 0 (v-u) := by
    rcases le_total u v with le|le
    · rw [max_eq_right le, max_eq_right (sub_nonneg.mpr le)]
      linarith
    · rw [max_eq_left le, max_eq_left (sub_nonpos.mpr le), add_zero]
  unfold gain
  rw [h a b, h c d, h (a+c) (b+d), show b+d-(a+c) = b-a+(d-c) by linarith]
  linarith

/-- An average advantage and its signed counterpart suffice. The
useful part of the signed contrast is what exceeds the average bias. -/
theorem moment (m p : ℚ) :
    2 * gain m p = max 0 (|p-m| - |p+m|) := by
  have twice (x : ℚ) : 2*max 0 x = x + |x| := by
    rcases le_total x 0 with h|h
    · rw [max_eq_left h, abs_of_nonpos h]; linarith
    · rw [max_eq_right h, abs_of_nonneg h]; linarith
  have envelope : |m| + |p| = max |p+m| |p-m| := by
    apply le_antisymm
    · rcases le_total 0 m with a|a <;> rcases le_total 0 p with b|b
      · rw [abs_of_nonneg a, abs_of_nonneg b]
        exact le_max_of_le_left (by linarith [le_abs_self (p+m)])
      · rw [abs_of_nonneg a, abs_of_nonpos b]
        exact le_max_of_le_right (by linarith [neg_le_abs (p-m)])
      · rw [abs_of_nonpos a, abs_of_nonneg b]
        exact le_max_of_le_right (by linarith [le_abs_self (p-m)])
      · rw [abs_of_nonpos a, abs_of_nonpos b]
        exact le_max_of_le_left (by linarith [neg_le_abs (p+m)])
    · exact max_le (by linarith [abs_add_le p m]) (by linarith [abs_sub p m])
  unfold gain
  rw [mul_sub, mul_add, twice, twice, twice, show |m+p| = |p+m| by rw [add_comm m p]]
  rcases le_total |p+m| |p-m| with h|h
  · rw [max_eq_right h] at envelope
    rw [max_eq_right (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_left h] at envelope
    rw [max_eq_left (sub_nonpos.mpr h)]
    linarith

/-- A positive value for timing alone requires opposite strict
rankings. The difference between two after-the-fact outcomes is weaker. -/
theorem flips (m p : ℚ) :
    0 < gain m p ↔ (m < 0 ∧ 0 < p) ∨ (p < 0 ∧ 0 < m) := by
  unfold gain
  simp only [max_def]
  split_ifs <;> constructor <;> intro h <;> first | linarith | grind

/-- Compare with the better old arrangement, not merely a reader forced
to pay for an answer it cannot use. The gap includes all downstream
effects and can have either sign. The loss is for the rule actually used. -/
theorem worthChanging (a b c d old actual : ℚ) :
    old < actual ↔
    2*((old - max (a+c) (b+d)) + (max a b + max c d - actual)) <
      max 0 (|(d-c)-(b-a)| - |(d-c)+(b-a)|) := by
  rw [← moment, ← difference]
  constructor <;> intro h <;> linarith


/-!
Two possible sites of an informative question. During exploration the
question, answer, action and an independent hidden bit are uniform and
independent. If the question is relevant, the reward tests whether action
and answer agree. Otherwise it tests agreement with the hidden bit.
The observer records only the first three bits and the reward.
-/
def paid (world question answer act hidden : Bool) : Bool :=
  act == (if question == world then answer else hidden)

/-- Frequency of one four-column row out of 16 exploratory trials. -/
def count (w q y a r : Bool) : Nat :=
  (if paid w q y a false = r then 1 else 0) +
  (if paid w q y a true = r then 1 else 0)

/-- Every three-column table, *all four together*. -/
def projections (w : Bool) (i j k : Bool) : Nat × Nat × Nat × Nat :=
  (count w false i j k + count w true i j k,
   count w i false j k + count w i true j k,
   count w i j false k + count w i j true k,
   count w i j k false + count w i j k true)

theorem triples : projections false = projections true := by
  funext i j k
  cases i <;> cases j <;> cases k <;> decide

/-- Performance for a fixed question and a rule on the observed sign.
The four equally likely trials vary the answer and the hidden bit. -/
def successes (w q : Bool) (act : Bool → Bool) : Nat :=
  count w q false (act false) true + count w q true (act true) true

theorem fixed (w q a : Bool) : successes w q (fun _ => a) = 2 := by
  cases w <;> cases q <;> cases a <;> decide

theorem useful (w q : Bool) (act : Bool → Bool) :
    2 < successes w q act ↔ q = w ∧ act false = false ∧ act true = true := by
  unfold successes
  cases w <;> cases q <;> cases act false <;> cases act true <;> decide

/-- No rule from even the exact projections can pick a useful question
in both worlds. This is not a lower bound on the size of a clever code. -/
theorem cannotChoose : ¬ Shared (fun _ => True) projections
    (fun w q => ∃ act, 2 < successes w q act) := by
  refine conflict (s := false) (t := true) trivial trivial triples ?_
  rintro q ⟨f, hf⟩ ⟨g, hg⟩
  have e := ((useful _ _ _).mp hf).1.symm.trans ((useful _ _ _).mp hg).1
  contradiction

/-- Change the training action instead. With act = answer, the question
and the reward alone now supply an identifying population statistic.
The same statistic can also be recovered by retaining matched rows. -/
theorem follow (w q : Bool) : successes w q id = if q = w then 4 else 2 := by
  cases w <;> cases q <;> decide

theorem recover : Shared (fun _ => True) (fun w => successes w false id)
    (fun w q => 2 < successes w q id) := by
  refine ⟨fun n => decide (n = 2), fun w _ => ?_⟩
  cases w <;> decide

/-- A single failure identifies the other question. A success is possible
with either question; even an adaptive sequence can encounter only wins. -/
theorem fromFailure (w q y h : Bool) (lost : paid w q y y h = false) : (!q) = w := by
  revert lost
  cases w <;> cases q <;> cases y <;> cases h <;> decide

theorem stillPossible (w : Bool) (choose : List Bool → Bool) (n : Nat) :
    ∃ answers hidden : Fin n → Bool, ∀ i,
      paid w (choose (List.replicate i.val true)) (answers i) (answers i) (hidden i) = true := by
  refine ⟨fun _ => true, fun _ => true, fun i => ?_⟩
  simp [paid]

end Reopening

#print axioms Reopening.noLoss
#print axioms Reopening.strictLoss
#print axioms Reopening.difference
#print axioms Reopening.moment
#print axioms Reopening.flips
#print axioms Reopening.worthChanging
#print axioms Reopening.triples
#print axioms Reopening.fixed
#print axioms Reopening.useful
#print axioms Reopening.cannotChoose
#print axioms Reopening.follow
#print axioms Reopening.recover
#print axioms Reopening.fromFailure
#print axioms Reopening.stillPossible
