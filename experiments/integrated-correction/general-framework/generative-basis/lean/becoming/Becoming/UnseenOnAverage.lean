import Becoming.CoreHelpers
import Becoming.SurvivingDraws
import Becoming.TypicalRuns

/-!
# Guessing an unread bit from its context
AI-written (row PL, 29 November 2026).

A listed context of weight `a r` has two completions. The unread bit has
weights `p` on true and `q` on false, independent of the context. This product
weight gives the completions weights `a r * p` and `a r * q`. A total guess
reads the same context in both and disagrees with exactly one completion.

* `paired_misses`, told beside `Learning.claim_missed_on_one`, counts the
  pairs directly with `ConditionalWeights.mass_joinMap`. Guessing true
  contributes `a r * q`, and guessing false contributes `a r * p`.
  Repeated contexts count per entry.
* `next_value` identifies misses on i.i.d. Boolean courses under
  `Typicality.weight` with misses on paired completions of the shorter courses.
  The head is the new bit and the predictor reads the tail. Any complete
  listing gives the same count by `TypicalRuns.total_listing` and
  `TypicalRuns.courses_records`. With fair bits, `fair_course` gives half the
  whole course weight by `fair_half` and `TypicalRuns.records_weight`.
  `draws_bool_eq_courses` shows that Boolean `SurvivingDraws.draws` and
  `Typicality.courses` give the same weighted total for every function of
  the bit sequence, by `SurvivingDraws.draw_sum_succ` and `TypicalRuns.total_listing`.
* `fair_half` gives twice the miss weight as the whole when the two bit weights
  agree. `lighter_le` gives the lower bound for any two weights. By
  `lighter_eq_iff_majority`, equality holds exactly when the guess chooses a
  bit of maximal weight at every positive-weight listed context. The proof
  uses `total_lt_of_mem` to detect a single strict loss. `majority_attains`
  attains the floor with a constant guess. Under this product weight, where
  the bit is independent of its context, reading the context gives no
  advantage over the best constant guess. `copied_below_floor` shows how
  dependence can give the context predictive value.
* `independent_coins` gives the exact mixture of the misses for fixed coins
  when coins and contexts have product weights. It applies `paired_misses`
  to the sample–coin pair and groups the misses by coin using
  `SurvivingDraws.sum_swap`. The guess is total on this larger context,
  so `lighter_le` and `fair_half`
  apply there under the same bit-weight premises.
* `copied_below_floor` uses `SurvivingDraws.copyWeight` to put weight two
  on each constant two-bit course. The copied and independent fair weights
  both total four, with fair marginals in both positions. Copying the last
  observed bit misses zero under copying against the product floor of two.
* `silence` gives the always-silent predictor zero miss weight. On the
  `three_to_one` instance, the constant true guess misses one unit in four,
  and `silence_below_floor` puts silence strictly below the total-guess floor of one.
  Told beside this totality premise, `SurvivingDraws.output_can_abstain`
  exhibits an empty learner output when the target is absent.

Told beside the count, `Learning.no_prefix_fixes_next` gives incompatible
futures after one prefix and `Learning.every_free` supplies extensions off the record.
-/

namespace Becoming.UnseenOnAverage

open ConditionalWeights CoreHelpers

variable {R C : Type}

/-- Event mass on both completions of every listed context, with weight `p`
on true and `q` on false before multiplying by the context weight. -/
def completionMass (rs : List R) (a : R → Nat) (p q : Nat) (e : R × Bool → Bool) : Nat :=
  mass (openSteps rs [true, false]) (pairWeight a (fun _ b => bif b then p else q)) e

/-- The two completions receive the same proposal. Only a proposed, wrong
value contributes to this mass. -/
def missWeight (rs : List R) (a : R → Nat) (p q : Nat) (guess : R → Option Bool) : Nat :=
  completionMass rs a p q (fun c => decide (Learning.Misses (guess c.1) c.2))

/-- A total guess misses precisely the weight on the opposite completion. -/
theorem paired_misses (rs : List R) (a : R → Nat) (p q : Nat) (g : R → Bool) :
    missWeight rs a p q (fun r => some (g r)) =
      total rs (fun r => a r * (bif g r then q else p)) := by
  unfold missWeight completionMass openSteps
  rw [mass_joinMap, mass_eq_total]
  apply total_congr _ rs
  intro r
  change (if decide (Learning.Misses (some (g r)) true) then a r * p else 0) +
      ((if decide (Learning.Misses (some (g r)) false) then a r * q else 0) + 0) = _
  cases g r
  · rfl
  · exact Nat.zero_add _

/-- The newest bit is unread. Only the earlier bits are passed to the guess. -/
def nextMiss (g : List Bool → Bool) : List Bool → Bool
  | [] => false
  | b :: r => decide (Learning.Misses (some (g r)) b)

open SurvivingDraws in
/-- Forgetting the unit outcome sends Boolean draws to the same weighted totals
as any complete listing of Boolean courses. For the canonical listing take
`TypicalRuns.courses_records n`. The reading `F` may use the entire sequence in order. -/
theorem draws_bool_eq_courses (p q n : Nat) (F : List Bool → Nat) {full : List (List Bool)}
    (listed : TypicalRuns.Records n full) :
    weightedSum (draws [true, false] n) (drawWeight (fun b => bif b then p else q))
      (fun c => F (c.map Prod.fst)) = weightedSum full (Typicality.weight p q) F := by
  refine Eq.trans ?_ (TypicalRuns.total_listing (TypicalRuns.courses_records n) listed _)
  clear listed full
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [draw_sum_succ]
    let w := Typicality.weight p q
    let tails := draws [true, false] n
    let dw := drawWeight (fun b => bif b then p else q)
    change p * weightedSum tails dw (fun c => F (true :: c.map Prod.fst)) +
      (q * weightedSum tails dw (fun c => F (false :: c.map Prod.fst)) + 0) =
      total (Typicality.extend (Typicality.courses n)) (fun s => w s * F s)
    rw [ih (fun r => F (true :: r)), ih (fun r => F (false :: r)), Nat.add_zero,
      Typicality.total_extend, ← total_mul, ← total_mul, ← total_add]
    exact total_congr (fun r => Naturals.add_congr (mul_assoc_nat p (w r) _).symm
      (mul_assoc_nat q (w r) _).symm) _

/-- Count next-value misses on every course of length `n + 1`, listed once
each. For `full := Typicality.courses (n + 1)`, the listing premise is
`TypicalRuns.courses_records (n + 1)`. -/
theorem next_value (p q n : Nat) (g : List Bool → Bool) {full : List (List Bool)}
    (listed : TypicalRuns.Records (n + 1) full) :
    mass full (Typicality.weight p q) (nextMiss g) =
      missWeight (Typicality.courses n) (Typicality.weight p q) p q (fun r => some (g r)) := by
  let pack (c : List Bool × Bool) := c.2 :: c.1
  have layout (rs : List (List Bool)) :
      (openSteps rs [true, false]).map pack = Typicality.extend rs := by
    induction rs with
    | nil => rfl
    | cons r _ ih => exact congrArg (fun rest => (true :: r) :: (false :: r) :: rest) ih
  let w := Typicality.weight p q
  calc
    mass full w (nextMiss g) = mass (Typicality.courses (n + 1)) w (nextMiss g) :=
      (mass_eq_total _ _ _).trans
        ((TypicalRuns.total_listing listed (TypicalRuns.courses_records _) _).trans
          (mass_eq_total _ _ _).symm)
    _ = missWeight (Typicality.courses n) w p q (fun r => some (g r)) := by
      change mass (Typicality.extend (Typicality.courses n)) w (nextMiss g) = _
      rw [← layout, mass_map]
      apply mass_congr
      intro ⟨r, b⟩
      cases b <;> exact congrArg (fun z => if decide (Learning.Misses (some (g r)) _) then z else 0)
        (Nat.mul_comm _ _)

/-- Summing both completions gives the whole weight. -/
theorem whole_completions (rs : List R) (a : R → Nat) (p q : Nat) :
    completionMass rs a p q (fun _ => true) = total rs a * (p + q) :=
  (evidence a (fun _ b => bif b then p else q) rs [true, false] (fun _ => true)).trans
    ((mass_eq_total _ _ _).trans (Loops.total_mul_const a (p + q) rs))

/-- Equal weights on the two completions give every total guess half the whole. -/
theorem fair_half (rs : List R) (a : R → Nat) (p : Nat) (g : R → Bool) :
    2 * missWeight rs a p p (fun r => some (g r)) = completionMass rs a p p (fun _ => true) := by
  rw [paired_misses, whole_completions]
  have same : ∀ r, a r * (bif g r then p else p) = a r * p := by
    intro r
    cases g r <;> rfl
  rw [total_congr same rs, Loops.total_mul_const, Nat.two_mul, Nat.mul_add]

/-- On any complete listing of fair i.i.d. courses, every total next-value
guess misses exactly half the weight. -/
theorem fair_course (p n : Nat) (g : List Bool → Bool) {full : List (List Bool)}
    (listed : TypicalRuns.Records (n + 1) full) :
    2 * mass full (Typicality.weight p p) (nextMiss g) = total full (Typicality.weight p p) := by
  rw [next_value p p n g listed, fair_half, whole_completions, Typicality.total_weight,
    TypicalRuns.records_weight listed p p, Nat.pow_succ]

/-- At a single context the opposite completion weighs at least the minimum. -/
theorem lighter_le_opposite (p q : Nat) (b : Bool) :
    natMin p q ≤ (bif b then q else p) := by
  cases b
  · exact natMin_le_left p q
  · exact natMin_le_right p q

/-- The opposite completion weighs the minimum exactly when the chosen bit
weighs at least as much as its opposite. -/
theorem opposite_eq_min_iff (p q : Nat) (b : Bool) :
    (bif b then q else p) = natMin p q ↔ (bif b then q ≤ p else p ≤ q) := by
  cases b
  · exact ⟨fun eq => Nat.le_trans (Nat.le_of_eq eq) (natMin_le_right p q),
      fun le => (natMin_eq_left le).symm⟩
  · exact ⟨fun eq => Nat.le_trans (Nat.le_of_eq eq) (natMin_le_left p q),
      fun le => (natMin_eq_right le).symm⟩

/-- Each total guess misses at least the lighter completion weight per context. -/
theorem lighter_le (rs : List R) (a : R → Nat) (p q : Nat) (g : R → Bool) :
    total rs a * natMin p q ≤ missWeight rs a p q (fun r => some (g r)) := by
  rw [paired_misses, ← Loops.total_mul_const]
  exact total_le rs fun r _ => Nat.mul_le_mul_left (a r) (lighter_le_opposite p q (g r))

/-- At positive-weight contexts a minimizing guess must choose a heavier or
equally heavy bit. Zero-weight contexts permit either guess. -/
theorem lighter_eq_iff_majority (rs : List R) (a : R → Nat) (p q : Nat) (g : R → Bool) :
    missWeight rs a p q (fun r => some (g r)) = total rs a * natMin p q ↔
      ∀ r, r ∈ rs → 0 < a r → (bif g r then q ≤ p else p ≤ q) := by
  rw [paired_misses, ← Loops.total_mul_const]
  have lower (r : R) := Nat.mul_le_mul_left (a r) (lighter_le_opposite p q (g r))
  constructor
  · intro eq r mem pos
    apply (opposite_eq_min_iff p q (g r)).mp
    cases Nat.lt_or_ge (natMin p q) (bif g r then q else p) with
    | inl lt =>
      have strict := total_lt_of_mem mem (Naturals.mul_lt_mul_of_pos pos lt) (fun s _ => lower s)
      exact absurd strict (Nat.not_lt_of_le (Nat.le_of_eq eq))
    | inr le => exact Nat.le_antisymm le (lighter_le_opposite p q (g r))
  · intro majority
    apply Nat.le_antisymm _ (total_le rs fun r _ => lower r)
    apply total_le rs
    intro r mem
    cases Loops.zero_or_pos (a r) with
    | inl zero =>
      rw [zero, Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    | inr pos => exact Nat.le_of_eq (congrArg (a r * ·)
        ((opposite_eq_min_iff p q (g r)).mpr (majority r mem pos)))

/-- Under context-independent bit weights, the constant majority guess attains
the floor, choosing true at a tie. Reading the context cannot lower its miss weight. -/
theorem majority_attains (rs : List R) (a : R → Nat) (p q : Nat) :
    missWeight rs a p q (fun _ => some (decide (q ≤ p))) =
      total rs a * natMin p q := by
  apply (lighter_eq_iff_majority rs a p q (fun _ => decide (q ≤ p))).mpr
  intro _ _ _
  cases h : decide (q ≤ p) with
  | true => exact of_decide_eq_true (p := q ≤ p) h
  | false => exact Nat.le_of_lt (Nat.gt_of_not_le (of_decide_eq_false h))

/-- Pair each sample with an independent coin. The total miss weight is the
coin-weighted sum of the deterministic miss weights obtained by fixing the coin. -/
theorem independent_coins (rs : List R) (a : R → Nat) (coins : List C) (k : C → Nat)
    (p q : Nat) (g : R → C → Bool) :
    missWeight (openSteps rs coins) (fun z => a z.1 * k z.2) p q (fun z => some (g z.1 z.2)) =
      total coins (fun c => k c * missWeight rs a p q (fun r => some (g r c))) := by
  rw [paired_misses, openSteps, Routes.total_joinMap]
  let opposite := fun r c => bif g r c then q else p
  calc
    _ = SurvivingDraws.weightedSum rs a (fun r => SurvivingDraws.weightedSum coins k (opposite r)) := by
      apply total_congr _ rs
      intro r
      rw [total_map, ← total_mul]
      exact total_congr (fun c => mul_assoc_nat (a r) (k c) _) coins
    _ = _ := (SurvivingDraws.sum_swap rs coins a k opposite).trans (total_congr
      (fun c => congrArg (k c * ·) (paired_misses rs a p q (fun r => g r c)).symm) coins)

/-- The always-silent predictor has zero miss weight for every weighting. -/
theorem silence (rs : List R) (a : R → Nat) (p q : Nat) :
    (∀ b : Bool, ¬ Learning.Misses none b) ∧ missWeight rs a p q (fun _ => none) = 0 :=
  ⟨fun _ ⟨_, made, _⟩ => (nomatch made), mass_none _ _⟩

/-- One context, true weight three and false weight one. Guessing true misses
one unit out of four. -/
theorem three_to_one :
    missWeight [()] (fun _ => 1) 3 1 (fun _ => some true) = 1 ∧
      completionMass [()] (fun _ => 1) 3 1 (fun _ => true) = 4 :=
  ⟨rfl, rfl⟩

/-- On the three-to-one instance, silence scores zero against the floor of one
for total guesses. -/
theorem silence_below_floor :
    let rs := [()]
    let a := fun _ : Unit => 1
    let missed := missWeight rs a 3 1 (fun _ => none)
    let floor := total rs a * natMin 3 1
    missed = 0 ∧ floor = 1 ∧ missed < floor :=
  ⟨(silence [()] (fun _ => 1) 3 1).2, rfl, Nat.zero_lt_one⟩

/-- At each position true and false each weigh two. If the two bits are
copied, reading the previous bit misses zero, below the corresponding
independent fair floor on the same four courses. -/
theorem copied_below_floor :
    let full := Typicality.courses 2
    let bit := Law.memberAt false
    let copied := fun r : List Bool => SurvivingDraws.copyWeight (fun _ => 2) (r.map (·, ()))
    let missed := mass full copied (nextMiss (fun r => bit r 0))
    let floor := total (Typicality.courses 1) (Typicality.weight 1 1) * natMin 1 1
    total full copied = 4 ∧ total full (Typicality.weight 1 1) = 4 ∧
      (∀ b : Bool, mass full copied (fun w => bit w 0 == b) = 2 ∧
        mass full copied (fun w => bit w 1 == b) = 2) ∧
      missed = 0 ∧ floor = 2 ∧ missed < floor := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, Nat.zero_lt_succ 1⟩
  intro b
  cases b <;> exact ⟨rfl, rfl⟩

end Becoming.UnseenOnAverage
