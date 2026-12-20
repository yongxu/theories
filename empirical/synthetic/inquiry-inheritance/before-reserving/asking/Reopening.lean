import Stake
import Mathlib.Algebra.BigOperators.Ring.Finset
import Dao.Core.Kernel.Observation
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
open Dao.Core.Kernel.Observation.Response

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

/-!
Feedback when working, and the price of a usable handoff.

An exact per-row receipt, unlike an end-of-day report, reveals the sign
at any nonzero exposure. This models a feature of our accounting protocol.
A common price for exposure bounds even an oracle that knows each mean.
All means below are in tick units: μ = S*m. Divide sums by n*S².
-/

theorem tells (S a y z : ℤ) (hs : 0 < S) :
    2*S*a*y-a^2 = 2*S*a*z-a^2 ↔ a = 0 ∨ y = z := by
  rw [sub_left_inj, ← sub_eq_zero, ← mul_sub, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, mul_eq_zero]
  simp [ne_of_gt hs]

theorem opposite (μ a : ℚ) :
    (2*μ*a-a^2) + (2*(-μ)*a-a^2) = -(2*a^2) := by ring

def excess (S t μ : ℚ) : ℚ := max 0 (|μ|-t*S)
def margin (S t μ : ℚ) : ℚ := (excess S t μ)^2 / (1+t)

/-- Subtract a common price per unit of worst loss, then complete the
square. No assumption that the sign or even the mean can be observed. -/
theorem priced (S t μ a : ℚ) (ht : 0 ≤ t) :
    2*μ*a-a^2 ≤ t*(2*S*|a|+a^2) + margin S t μ := by
  have h : 0 < 1+t := by linarith
  have h₁ : μ*a ≤ |μ| * |a| := by rw [← abs_mul]; exact le_abs_self _
  have h₂ := mul_le_mul_of_nonneg_right
    (show |μ|-t*S ≤ excess S t μ from le_max_right _ _) (abs_nonneg a)
  have h₃ : 2*excess S t μ*|a| - (1+t)*|a|^2 ≤ margin S t μ := by
    unfold margin
    rw [le_div_iff₀ h]
    linarith only [sq_nonneg (excess S t μ - (1+t)*|a|)]
  rw [sq_abs] at h₃
  linarith only [h₁, h₂, h₃]

/-- The row bound is attained for a signed, continuously sized action
whose magnitude is the positive excess divided by 1+t. -/
theorem tight (S t μ a : ℚ) (ht : 0 ≤ t) (orient : μ*a = |μ| * |a|)
    (size : (1+t)*|a| = excess S t μ) :
    2*μ*a-a^2 = t*(2*S*|a|+a^2) + margin S t μ := by
  have h : 0 < 1+t := by linarith
  have e : excess S t μ * |a| = (|μ|-t*S)*|a| := by
    rcases le_total 0 (|μ|-t*S) with plus|minus
    · rw [excess, max_eq_right plus]
    · rw [excess, max_eq_left minus] at size
      have z := (mul_eq_zero.mp size).resolve_left (ne_of_gt h)
      simp [z]
  have value : margin S t μ = excess S t μ * |a| := by
    unfold margin
    rw [div_eq_iff (ne_of_gt h), ← size]
    ring
  rw [value, mul_assoc 2 μ a, orient, ← sq_abs a]
  have scale := congrArg (fun x : ℚ => x*|a|) size
  dsimp at scale
  linarith only [e, scale]

theorem free (S μ : ℚ) : margin S 0 μ = μ^2 := by
  simp [margin, excess, sq_abs]

theorem full (S μ : ℚ) (hm : |μ| ≤ S) : margin S 1 μ = 0 := by
  simp [margin, excess, max_eq_left (sub_nonpos.mpr hm)]

/-- Price the very same worst loss used by the integer solvency theorem,
including the one-tick parity adjustment at settlement. -/
theorem solvent {I : Type} [Fintype I] (S : ℕ) (hs : 0 < S) (t : ℚ) (ht : 0 ≤ t)
    (μ : I → ℚ) (a : I → ℤ) (l r d e : ℤ)
    (safe : Stake.kept S a l r d e) :
    (∑ i, (2 * μ i * (a i:ℚ) - (a i:ℚ)^2)) ≤
      t * (Stake.allowance S (min (l-d) (r-e)) : ℚ) + ∑ i, margin S t (μ i) := by
  have budget : (∑ i, (2*(S:ℚ)*|(a i:ℚ)| + (a i:ℚ)^2)) ≤
      (Stake.allowance S (min (l-d) (r-e)) : ℚ) := by
    have h := (Stake.pair_iff S hs a l r d e).mp safe
    unfold Stake.exposure at h
    exact_mod_cast h
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left budget ht) _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => priced S t (μ i) (a i) ht


/-- Fixed public inputs can be built into the rule. It sees its own
previous ledger, not the hidden outcomes. Newest entry comes first. -/
def journal (S : ℤ) (choose : ℕ → List ℤ → ℤ) (y : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 =>
    let past := journal S choose y n
    let a := choose n past
    (2*S*a*y n-a^2) :: past

/-- A necessary and sufficient test on just one path. The policy can
depend arbitrarily on earlier postings. Equal histories induce equal
future decisions on the same public inputs. -/
theorem sameHistory (S : ℤ) (hs : 0 < S) (choose : ℕ → List ℤ → ℤ) (y z : ℕ → ℤ) (n : ℕ) :
    journal S choose y n = journal S choose z n ↔
      ∀ i, i < n → choose i (journal S choose y i) = 0 ∨ y i = z i := by
  induction n with
  | zero => simp [journal]
  | succ n ih =>
    simp only [journal, List.cons.injEq]
    constructor
    · rintro ⟨current, previous⟩ i bound
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with old|rfl
      · exact ih.mp previous _ old
      · rw [← previous] at current
        exact (tells _ _ _ _ hs).mp current
    · intro same
      have previous := ih.mpr fun i bound => same i (Nat.lt_succ_of_lt bound)
      refine ⟨?_,previous⟩
      rw [← previous]
      exact (tells _ _ _ _ hs).mpr (same n (Nat.lt_succ_self _))

/-- The same possible world may give *different* outcomes under the
two rules. Apply the general observation criterion to the question
"would that particular book have resulted?" for every target book.
Logical determination does not give the participant a learned decoder. -/
theorem replayCriterion {W : Type} (S : ℤ) (hs : 0 < S)
    (actual other : ℕ → List ℤ → ℤ) (seen would : W → ℕ → ℤ) (n : ℕ) :
    Dao.Core.Kernel.Observation.ExactSummary
        (fun target w => journal S other (would w) n = target)
        (fun w => journal S actual (seen w) n) ↔
      ∀ u v, (∀ i, i < n → actual i (journal S actual (seen u) i) = 0 ∨ seen u i = seen v i) →
             ∀ i, i < n → other i (journal S other (would u) i) = 0 ∨ would u i = would v i := by
  rw [Dao.Core.Kernel.Observation.exactSummaryIffFibers]
  constructor
  · intro h u v same
    have eq := h u v ((sameHistory S hs actual _ _ n).mpr same)
    exact (sameHistory S hs other _ _ n).mp ((eq _).mpr rfl)
  · intro h u v same target
    have eq := (sameHistory S hs other (would u) (would v) n).mpr
      (h u v ((sameHistory S hs actual _ _ n).mp same))
    exact ⟨fun e => eq.symm.trans e, fun e => eq.trans e⟩

/-- In this special case the two rules see the same underlying signs.
Public inputs and policies stay fixed, each policy responding to its
own previous postings. Every single-coordinate reversal is possible. -/
theorem canReplay (S : ℤ) (hs : 0 < S) (actual other : ℕ → List ℤ → ℤ)
    (y : ℕ → ℤ) (n : ℕ) (nonzero : ∀ i, i < n → y i ≠ 0) :
    (∀ z : ℕ → ℤ, (∀ i, z i = y i ∨ z i = -(y i)) →
      journal S actual y n = journal S actual z n →
      journal S other y n = journal S other z n) ↔
    ∀ i, i < n → actual i (journal S actual y i) = 0 →
      other i (journal S other y i) = 0 := by
  constructor
  · intro reconstruct i hi silent
    let z := fun j => if j = i then -(y j) else y j
    have flipsOne : ∀ j, z j = y j ∨ z j = -(y j) := by
      intro j
      by_cases h : j = i <;> simp [z, h]
    have same : journal S actual y n = journal S actual z n := by
      rw [sameHistory S hs]
      intro j _
      by_cases h : j = i
      · exact .inl (h.symm ▸ silent)
      exact .inr (by simp [z, h])
    have changed : y i ≠ z i := by
      simp only [z, if_pos rfl]
      intro e
      exact nonzero i hi (by omega)
    exact ((sameHistory S hs other y z n).mp (reconstruct z flipsOne same) i hi).resolve_right
      changed
  · intro covers z _ same
    rw [sameHistory S hs] at same ⊢
    intro i hi
    exact (same i hi).imp_left (covers i hi)

/-- If two alternatives give opposite advice whenever a sign differs,
taking their arithmetic mean erases precisely those observations.
This example is conditional. A noisy physical change need not occur
exactly where two imperfect estimates disagree. -/
theorem middle (S : ℤ) (hs : 0 < S) (choose : ℕ → List ℤ → ℤ)
    (first second y z : ℕ → ℤ) (n : ℕ)
    (split : ∀ i, i < n → y i ≠ z i → first i + second i = 0)
    (still : ∀ i, i < n → first i + second i = 0 →
      choose i (journal S choose y i) = 0) :
    journal S choose y n = journal S choose z n := by
  rw [sameHistory S hs]
  intro i bound
  by_cases equal : y i = z i
  · exact .inr equal
  exact .inl (still i bound (split i bound equal))


/-- The score of a common action across two possible futures. -/
def improvement (m a : ℚ) := 2*m*a-a^2

theorem commonAction (m n a : ℚ) :
    (improvement m a+improvement n a)/2 =
      ((m+n)/2)^2 - (a-(m+n)/2)^2 := by
  unfold improvement
  ring

/-- Comparing two authorities is different from asking how far one
should actually depart from their midpoint. -/
theorem tilt (y c d b : ℚ) :
    improvement y (c+b*d)-improvement y c = 2*b*((y-c)*d)-b^2*d^2 := by
  unfold improvement
  ring

/-- C and D may be calculated from observed signs, or from the true
conditional means for an audit. These are different comparisons. -/
theorem aggregate {I : Type} [Fintype I] (y c d : I → ℚ) (b : ℚ) :
    (∑ i, (improvement (y i) (c i+b*d i)-improvement (y i) (c i))) =
      2*b*(∑ i, (y i-c i)*d i)-b^2*(∑ i, (d i)^2) := by
  simp_rw [tilt]
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

theorem decides (C D : ℚ) :
    max (2*C-D) (-2*C-D) = 2*|C|-D := by
  rcases le_total 0 C with h|h
  · rw [max_eq_left (by linarith), abs_of_nonneg h]
  · rw [max_eq_right (by linarith), abs_of_nonpos h]
    ring

/-- The regularizer r is an analyst's choice. Solving this problem on
the prefix is not a guarantee about the suffix or its budget. -/
theorem inside (C D r x b : ℚ) (hp : 0 < D+r) (eq : (D+r)*x = C) :
    (2*b*C-b^2*D-r*b^2) + (D+r)*(b-x)^2 =
      2*x*C-x^2*D-r*x^2 ∧
    (b ≠ x → 2*b*C-b^2*D-r*b^2 < 2*x*C-x^2*D-r*x^2) := by
  have identity : (2*b*C-b^2*D-r*b^2) + (D+r)*(b-x)^2 =
      2*x*C-x^2*D-r*x^2 := by rw [← eq]; ring
  refine ⟨identity,fun h => ?_⟩
  rw [← identity]
  exact lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))


/-!
Even an uninterrupted stream of profitable actions can close a door.
One row with scale S can add at most S². We model magnitudes, with a
favourable and an adverse branch. No lump sums or new fees during a job.
B stands for the allowance after all postings so far, in numerator units.
-/

def down (S a : ℤ) := 2*S*a+a^2
def up (S a : ℤ) := 2*S*a-a^2

/-- In allowance units, the floor for having K ticks in the smaller
wallet at close. The offset matters for an odd charge. -/
def floorFor (S : ℕ) (r K : ℤ) :=
  Stake.allowance S r + (2 * (S : ℤ) * (K-r) - S + (K-r)%2)

theorem atClose (S : ℕ) (hs : 0 < S) (r K z : ℤ) :
    K ≤ r + Stake.income S z ↔ floorFor S r K ≤ Stake.allowance S r + z := by
  rw [← sub_le_iff_le_add', Stake.rounded_iff S hs]
  unfold floorFor
  omega

/-- Existence of a favourable path, not a guarantee or a prediction. -/
def possible (S K : ℤ) : ℕ → ℤ → Prop
  | 0, B => K ≤ B
  | n+1, B => ∃ a, 0 ≤ a ∧ a ≤ S ∧ 8 * down S a ≤ B ∧
    (possible S K n (B+up S a) ∨ possible S K n (B-down S a))

theorem bestCase (S K : ℤ) (hs : 0 < S) (n : ℕ) (B : ℤ)
    (p : possible S K n B) : K ≤ B + (n : ℤ)*S^2 := by
  induction n generalizing B with
  | zero => simpa [possible] using p
  | succ n ih =>
    obtain ⟨a,ha,_,_,hp⟩ := p
    push_cast
    rcases hp with good | bad
    · have t := ih _ good
      unfold up at t
      linarith only [t, sq_nonneg (S-a)]
    · have t := ih _ bad
      unfold down at t
      linarith only [t, sq_nonneg S, sq_nonneg a, mul_nonneg hs.le ha]

/-- When a full action is already affordable the upper bound is sharp.
A fixed direction and a favourable sign every time suffice. -/
theorem enoughRoom (S K : ℤ) (hs : 0 < S) (n : ℕ) (B : ℤ)
    (fullNow : 8 * down S S ≤ B) :
    possible S K n B ↔ K ≤ B+(n : ℤ)*S^2 := by
  refine ⟨bestCase S K hs n B, ?_⟩
  induction n generalizing B with
  | zero => simp [possible]
  | succ n ih =>
    intro can
    push_cast at can
    refine ⟨S,hs.le,le_rfl,fullNow,.inl (ih _ ?_ ?_)⟩
    · unfold up
      linarith only [fullNow, sq_nonneg S]
    · unfold up
      linarith only [can]

/-- Test a given current magnitude before its outcome is available. -/
theorem beforeAction (S K a : ℤ) (hs : 0 < S) (ha : 0 ≤ a) (n : ℕ) (B : ℤ)
    (fullNext : 8 * down S S ≤ B+up S a) :
    (possible S K n (B+up S a) ∨ possible S K n (B-down S a)) ↔
    (S-a)^2 ≤ B + ((n:ℤ)+1)*S^2 - K := by
  rw [enoughRoom S K hs n _ fullNext]
  constructor
  · rintro (h|h)
    · unfold up at h
      linarith only [h]
    · have t := bestCase S K hs _ _ h
      unfold down at t
      linarith only [t, mul_nonneg hs.le ha]
  · intro h
    left
    unfold up
    linarith only [h]

/-- A different quantifier. Every row must reveal a sign, and the
floor must survive both outcomes. Later actions may depend on them. -/
def keepReading (S K : ℤ) : ℕ → ℤ → Prop
  | 0, B => K ≤ B
  | n+1, B => ∃ a, 1 ≤ a ∧ a ≤ S ∧ 8 * down S a ≤ B ∧
    keepReading S K n (B+up S a) ∧ keepReading S K n (B-down S a)

theorem stillReading (S K : ℤ) (hs : 0 < S) (n : ℕ) (B : ℤ) :
    keepReading S K n B ↔
    K + (n:ℤ)*(2*S+1) ≤ B ∧ (n=0 ∨ ((n:ℤ)+7)*(2*S+1) ≤ B) := by
  induction n generalizing B with
  | zero => simp [keepReading]
  | succ n ih =>
    rw [keepReading]
    simp only [Nat.cast_succ, Nat.succ_ne_zero, false_or]
    constructor
    · rintro ⟨a,ha,_,cap,_,bad⟩
      have step : 2*S+1 ≤ down S a := by
        unfold down
        have h := mul_nonneg hs.le (sub_nonneg.mpr ha)
        linarith only [ha,h,sq_nonneg (a-1)]
      obtain ⟨k,q⟩ := (ih _).mp bad
      refine ⟨by linarith only [k,step],?_⟩
      rcases q with h | h
      · subst n
        simp only [Nat.cast_zero]
        linarith only [cap,step]
      linarith only [h,step]
    · rintro ⟨k,q⟩
      refine ⟨1,le_rfl,hs,?_,(ih _).mpr ?_,(ih _).mpr ?_⟩
      · unfold down
        have h := mul_nonneg (Int.natCast_nonneg n) hs.le
        linarith only [q,h,Int.natCast_nonneg n]
      · unfold up
        exact ⟨by linarith only [k,hs], .inr (by linarith only [q,hs])⟩
      · unfold down
        exact ⟨by linarith only [k], .inr (by linarith only [q])⟩

theorem oneDay (r : ℤ) :
    keepReading 1024 0 256 (Stake.allowance 1024 r) ↔ 263 ≤ r := by
  rw [stillReading _ _ (by decide)]
  unfold Stake.allowance
  norm_num
  omega

/-- More allowance cannot remove an action. In each step the
candidate may choose its own continuation after the posting. -/
theorem extraRoom (S K : ℤ) (n : ℕ) {b d : ℤ} (larger : b ≤ d)
    (p : possible S K n b) : possible S K n d := by
  induction n generalizing b d with
  | zero => exact le_trans p larger
  | succ n ih =>
    obtain ⟨a,lo,hi,cap,sign⟩ := p
    refine ⟨a,lo,hi,le_trans cap larger,?_⟩
    rcases sign with h | h
    · exact .inl (ih (by omega) h)
    · exact .inr (ih (by omega) h)

/-- Even below the full-action cutoff the favourable ceiling is
exact. Take the largest currently legal magnitude at each step. -/
theorem nextBest (S K a : ℤ) (n : ℕ) (B : ℤ) (h : 0 ≤ a) (hi : a ≤ S)
    (cap : 8 * down S a ≤ B)
    (maximal : ∀ x, 0 ≤ x → x ≤ S → 8 * down S x ≤ B → x ≤ a) :
    possible S K (n+1) B ↔ possible S K n (B+up S a) := by
  constructor
  · rintro ⟨x,xlo,xhi,xc,y⟩
    have amax := maximal x xlo xhi xc
    have better : up S x ≤ up S a := by
      have t := mul_nonneg (sub_nonneg.mpr amax) (show 0 ≤ 2*S-a-x by omega)
      unfold up
      linarith only [t]
    rcases y with y | y
    · exact extraRoom S K n (by omega) y
    · apply extraRoom S K n _ y
      have t := mul_nonneg (show 0 ≤ S by omega) xlo
      unfold down up at *
      linarith only [t,better]
  · exact fun y => ⟨a,h,hi,cap,.inl y⟩

/-- Making each row just large enough to leave the target possible
can rule out even one additional tick. Here a-1 fails the *unrestricted*
ceiling test. Failure under the actual cap alone is weaker. -/
theorem bareFee (S : ℕ) (hs : 0 < S) (r K a B z : ℤ) (n : ℕ)
    (ha : 1 ≤ a)
    (less : B + up S (a-1) + (n:ℤ)*(S:ℤ)^2 < floorFor S r K)
    (final : Stake.allowance S r + z ≤ B + up S a + (n:ℤ)*(S:ℤ)^2)
    (paid : K ≤ r + Stake.income S z) : r + Stake.income S z = K := by
  have gap : floorFor S r K + (2*(S:ℤ)-1) ≤ floorFor S r (K+1) := by
    unfold floorFor
    rw [show K+1-r=K-r+1 by omega, mul_add]
    omega
  have step : up S a ≤ up S (a-1) + (2*(S:ℤ)-1) := by
    unfold up
    linarith only [ha]
  have no : ¬ K+1 ≤ r + Stake.income S z := by
    rw [atClose S hs]
    omega
  omega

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
#print axioms Reopening.tells
#print axioms Reopening.opposite
#print axioms Reopening.priced
#print axioms Reopening.tight
#print axioms Reopening.free
#print axioms Reopening.full
#print axioms Reopening.solvent
#print axioms Reopening.sameHistory
#print axioms Reopening.replayCriterion
#print axioms Reopening.canReplay
#print axioms Reopening.middle
#print axioms Reopening.commonAction
#print axioms Reopening.tilt
#print axioms Reopening.aggregate
#print axioms Reopening.decides
#print axioms Reopening.inside
#print axioms Reopening.atClose
#print axioms Reopening.bestCase
#print axioms Reopening.enoughRoom
#print axioms Reopening.beforeAction
#print axioms Reopening.stillReading
#print axioms Reopening.oneDay
#print axioms Reopening.extraRoom
#print axioms Reopening.nextBest
#print axioms Reopening.bareFee
