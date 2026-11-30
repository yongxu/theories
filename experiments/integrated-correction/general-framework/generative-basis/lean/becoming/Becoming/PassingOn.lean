import Becoming.Drift
import Becoming.FreeEnergyCounting
import Becoming.Change
import Becoming.FinerTraces
import Becoming.JudgingTogether

/-!
# Passing the best learner’s level across generations

Each learner copies the same best teacher, scoring 2 for a gain and 0 for a loss against
the teacher's 1. With independent copies of natural weights `a` and `b`, a nonempty
cohort's best gains unless all lose. Its expected score after one handoff is above, at
or below the teacher's level according as the whole weight exceeds, equals or falls below
twice the all-loss weight. With positive gain weight, the expected best exceeds the
teacher's level from a first size at most `b + 1`. The counting identities include size
zero by scoring an empty course at zero. Reading the weighted score as the expected
maximum requires a nonempty cohort and positive total weight.

Each new cohort copies the preceding best. A fall (true) means its maximum scores 0,
and a rise (false) means it scores 2. Induction on the number of cohorts assigns every
learner history exactly one such course. Summing their weights gives the endpoint mass
out of the full learner weight T^G. At or above the start means at least as many rises
as falls. Across independent cohorts the mean change is linear in G. At odd horizons
the share ending at or above the start vanishes where falls weigh more, and the share
ending at or below vanishes where rises weigh more. Equal positive weights split evenly.

By proof, the handoff uses the all-loss count, the counting Bernoulli inequality and the
first true test. The endpoint uses the product of event masses and the odd-jury theorem.
The signed change uses the weighted counts of rises and falls. A single learner can tie
or fall, zero gain never rises, and an empty cohort has no best. Sharing one draw within
a cohort gives a single learner’s weights at every size. Sharing luck across generations
can keep a positive share on the disfavored side. Even horizons allow exact returns.
Retaining the teacher or copying a weaker teacher changes the comparison. The threshold
can be read with Henrich (2004). This counting form takes one-level steps. His Gumbel
gains grow with ln N.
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

/-! ## Independent cohorts over successive handoffs -/

def riseWeight (a b N : Nat) := T a b N - b ^ N

theorem handoff_total (a b N : Nat) : riseWeight a b N + b ^ N = T a b N :=
  Naturals.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_add_left b a) N)

/-- Test the actual maximum in a cohort. True on the generation course means a fall. -/
def matchesHandoff (fall : Bool) (w : List Bool) : Bool :=
  decide (best? w = some (if fall then 0 else 2))

theorem handoff_weights (a b n : Nat) :
    let ws := Typicality.courses (n + 1)
    mass ws (weight a b) (matchesHandoff true) = b ^ (n + 1) ∧
    mass ws (weight a b) (matchesHandoff false) = riseWeight a b (n + 1) := by
  dsimp only
  rw [ConditionalWeights.mass_eq_total, ConditionalWeights.mass_eq_total]
  have nonempty {w : List Bool} (mem : w ∈ Typicality.courses (n + 1)) : w ≠ [] := by
    intro empty
    exact Nat.noConfusion (empty ▸ mem_courses_iff.mp mem : [].length = n + 1)
  have down : total (Typicality.courses (n + 1))
      (fun w => if matchesHandoff true w then weight a b w else 0) = b ^ (n + 1) := by
    rw [← Drift.lost_weight]
    apply total_congr_mem
    intro w mem
    cases w with
    | nil => exact False.elim (nonempty mem rfl)
    | cons g w =>
      unfold matchesHandoff Drift.lost
      rw [best_cons]
      split <;> rfl
  refine ⟨down, ?_⟩
  have sum := total_weight a b (n + 1)
  have partition : total (Typicality.courses (n + 1)) (fun w =>
      (if matchesHandoff false w then weight a b w else 0) +
      (if matchesHandoff true w then weight a b w else 0)) = T a b (n + 1) := by
    refine Eq.trans (total_congr_mem _ fun w mem => ?_) sum
    cases w with
    | nil => exact False.elim (nonempty mem rfl)
    | cons g w =>
      unfold matchesHandoff
      rw [best_cons]
      split
      · exact Nat.zero_add _
      · exact Nat.add_zero _
  rw [total_add, down] at partition
  unfold riseWeight
  rw [← partition, Naturals.add_sub_cancel]

/-- Each raw history chooses a fresh cohort at each step. Sum all histories matching a
specified sequence of best-score changes, retaining the product weights of individual draws. -/
theorem generation_course_weight (a b n : Nat) (pattern : List Bool) :
    mass (Becoming.courses [()] (Typicality.courses (n + 1)) pattern.length)
      (ConditionalWeights.independentWeight (fun c => weight a b c.2) [])
      (ConditionalWeights.meetsEach (pattern.map fun f (c : Unit × List Bool) => matchesHandoff f c.2)) =
      weight (b ^ (n + 1)) (riseWeight a b (n + 1)) pattern := by
  let ws := Typicality.courses (n + 1)
  let wt := fun (c : Unit × List Bool) => weight a b c.2
  let test := fun f (c : Unit × List Bool) => matchesHandoff f c.2
  have one (f : Bool) : mass (openSteps [()] ws) wt (test f) =
      (if f then b ^ (n + 1) else riseWeight a b (n + 1)) := by
    change mass (ws.map (fun w => ((), w)) ++ []) wt (test f) = _
    rw [ListTests.append_nil, ConditionalWeights.mass_map]
    cases f
    · exact (handoff_weights a b n).2
    · exact (handoff_weights a b n).1
  have product := ConditionalWeights.mass_meetsEach wt [()] ws (pattern.map test) []
  rw [length_map] at product
  refine product.trans ?_
  clear product
  induction pattern with
  | nil => rfl
  | cons f fs ih =>
    change mass (openSteps [()] ws) wt (test f) * _ = _
    rw [one, ih]
    cases f <;> rfl

/-- False generations rise. Their count, multiplied by the course weight and summed. -/
theorem generations_balance (u d G : Nat) :
    total (Typicality.courses G) (fun w => weight d u w * zeros w) =
      G * u * (u + d) ^ (G - 1) := by
  cases G with
  | zero => rw [Nat.zero_mul]; rfl
  | succ g =>
    rw [Nat.succ_sub_one, Drift.weighted_zeros_step, Drift.expected_zeros, Nat.add_comm d u, Nat.succ_mul g,
      add_mul_split]

/-- Cross-multiplication keeps the signed difference of the weighted rise and fall counts
in naturals. For positive whole weight it gives mean change G (u − d) / (u + d). -/
theorem generations_change (u d G : Nat) :
    (u + d) * total (Typicality.courses G) (fun w => weight d u w * zeros w) +
        G * d * (u + d) ^ G =
    (u + d) * total (Typicality.courses G) (fun w => weight d u w * ones w) +
        G * u * (u + d) ^ G := by
  rw [Nat.add_comm u d, Drift.expected_zeros, Drift.expected_ones, Nat.add_comm]

/-- The signed change is rises minus falls. Compare the two counts directly so ties count
on both weak sides, including at even horizons. -/
def endsToward (fall : Bool) (w : List Bool) : Bool :=
  if fall then decide (zeros w ≤ ones w) else decide (ones w ≤ zeros w)

def endMass (u d G : Nat) (fall : Bool) : Nat :=
  total (Typicality.courses G) (fun w => if endsToward fall w then weight d u w else 0)

/-- The changes of the best read from the actual learner draws, one cohort at a time. -/
def learnerCourse (h : List (Unit × List Bool)) : List Bool :=
  h.map fun c => matchesHandoff true c.2

def matchesCourse (w : List Bool) (h : List (Unit × List Bool)) : Bool :=
  ConditionalWeights.meetsEach (w.map fun f (c : Unit × List Bool) => matchesHandoff f c.2) h

/-- Among all G-step patterns precisely the one read from the G nonempty cohorts contributes. -/
theorem matching_course_total (n G : Nat) {h : List (Unit × List Bool)}
    (listed : h ∈ Becoming.courses [()] (Typicality.courses (n + 1)) G)
    (F : List Bool → Nat) :
    total (Typicality.courses G) (fun w => if matchesCourse w h then F w else 0) =
      F (learnerCourse h) := by
  induction G generalizing h F with
  | zero =>
    obtain rfl := ListTests.mem_singleton_iff.mp listed
    rfl
  | succ g ih =>
    obtain ⟨c, step, tail⟩ := FinerTraces.of_mem_joinMap listed
    obtain ⟨rest, earlier, rfl⟩ := ListTests.mem_map_iff.mp tail
    have nonempty : c.2 ≠ [] := by
      have length := mem_courses_iff.mp (FinerTraces.of_mem_openSteps step).2
      intro empty
      rw [empty] at length
      exact Nat.noConfusion length
    have opposite : matchesHandoff false c.2 = !(matchesHandoff true c.2) := by
      cases eq : c.2 with
      | nil => exact False.elim (nonempty eq)
      | cons x xs => unfold matchesHandoff; rw [best_cons]; split <;> rfl
    rw [Typicality.courses, total_extend]
    refine (Typicality.total_congr (fun w => ?_) _).trans
      (ih earlier (fun w => F (matchesHandoff true c.2 :: w)))
    change (if matchesHandoff true c.2 && matchesCourse w rest then F (true :: w) else 0) +
        (if matchesHandoff false c.2 && matchesCourse w rest then F (false :: w) else 0) = _
    rw [opposite]
    cases matchesHandoff true c.2 <;> cases matchesCourse w rest <;> first | rfl | apply Nat.zero_add

/-- Any natural-valued statistic of the best's course has the same weighted total on
learner histories as on rise/fall courses. Group by the unique matching course and use
its independently derived weight. -/
theorem learner_course_total (a b n G : Nat) (F : List Bool → Nat) :
    total (Becoming.courses [()] (Typicality.courses (n + 1)) G) (fun h =>
      ConditionalWeights.independentWeight (fun c => weight a b c.2) [] h * F (learnerCourse h)) =
    total (Typicality.courses G) (fun w => weight (b ^ (n + 1)) (riseWeight a b (n + 1)) w * F w) := by
  let hs := Becoming.courses [()] (Typicality.courses (n + 1)) G
  let wt := ConditionalWeights.independentWeight (fun (c : Unit × List Bool) => weight a b c.2) []
  let entry := fun h w => if matchesCourse w h then wt h * F w else 0
  calc
    _ = total hs (fun h => total (Typicality.courses G) (entry h)) :=
      total_congr_on fun h mem => (matching_course_total n G mem (fun w => wt h * F w)).symm
    _ = _ := Becoming.total_swap entry _ _
    _ = _ := by
      apply Typicality.total_congr_mem
      intro w mem
      have fiber := generation_course_weight a b n w
      rw [mem_courses_iff.mp mem] at fiber
      exact (ConditionalWeights.mass_eq_total (fun h => wt h * F w) (matchesCourse w) hs).symm.trans
        ((ConditionalWeights.mass_mul_right (F w) wt (matchesCourse w) hs).trans
          (congrArg (· * F w) fiber))

/-- Compare the actual cohorts' rises and falls, weighing every learner draw in the history. -/
def learnerEndpointShare (a b N G : Nat) (fall : Bool) : ConditionalWeights.Share :=
  ConditionalWeights.share (Becoming.courses [()] (Typicality.courses N) G)
    (ConditionalWeights.independentWeight (fun c => weight a b c.2) [])
    (fun h => endsToward fall (learnerCourse h))

/-- Both the part on the chosen side and the whole are raw learner-history masses. -/
theorem learner_endpoint_mass (a b n G : Nat) (fall : Bool) :
    learnerEndpointShare a b (n + 1) G fall =
      ⟨endMass (riseWeight a b (n + 1)) (b ^ (n + 1)) G fall, T a b (n + 1) ^ G⟩ := by
  let ws := Typicality.courses (n + 1)
  let wt := fun (c : Unit × List Bool) => weight a b c.2
  let indicator := fun w => if endsToward fall w then 1 else 0
  have entry (v : Nat) (w : List Bool) :
      (if endsToward fall w then v else 0) = v * indicator w := by
    unfold indicator
    cases endsToward fall w
    · exact (Nat.mul_zero _).symm
    · exact (Nat.mul_one _).symm
  unfold learnerEndpointShare ConditionalWeights.share
  apply congr (congrArg ConditionalWeights.Share.mk ?_) ?_
  · rw [ConditionalWeights.mass_eq_total]
    exact (Becoming.total_congr (fun h => entry _ (learnerCourse h)) _).trans
      ((learner_course_total a b n G indicator).trans
        (Typicality.total_congr (fun w => (entry _ w).symm) _))
  · rw [ConditionalWeights.whole_courses]
    apply congrArg (· ^ G)
    change mass (ws.map (fun w => ((), w)) ++ []) wt (fun _ => true) = _
    rw [ListTests.append_nil, ConditionalWeights.mass_map]
    exact ConditionalWeights.whole_typical a b (n + 1)

theorem odd_endpoint (fall : Bool) {w : List Bool} {k : Nat} (len : w.length = 2 * k + 1) :
    endsToward fall w = true ↔ k + 1 ≤ (if fall then ones w else zeros w) := by
  have middle {x y : Nat} (size : x + y = 2 * k + 1) : y ≤ x ↔ k + 1 ≤ x := by
    constructor
    · intro toward
      apply Nat.lt_of_not_ge
      intro small
      have bound := Nat.add_le_add small (Nat.le_trans toward small)
      rw [size, ← Naturals.two_mul] at bound
      exact Nat.not_succ_le_self _ bound
    · intro enough
      apply Nat.le_of_not_lt
      intro away
      have bound := Nat.add_le_add enough (Nat.le_trans enough (Nat.le_of_lt away))
      rw [size, Nat.succ_add, Nat.add_succ, ← Naturals.two_mul] at bound
      exact Nat.not_succ_le_self _ bound
  have counts := (ones_add_zeros w).trans len
  cases fall
  · exact ⟨fun h => (middle ((Nat.add_comm _ _).trans counts)).mp (of_decide_eq_true h),
      fun h => decide_eq_true ((middle ((Nat.add_comm _ _).trans counts)).mpr h)⟩
  · exact ⟨fun h => (middle counts).mp (of_decide_eq_true h),
      fun h => decide_eq_true ((middle counts).mpr h)⟩

/-- Exchanging both counts permutes the full course enumeration. -/
theorem swap_counts (G : Nat) (F : Nat → Nat → Nat) :
    total (Typicality.courses G) (fun w => F (zeros w) (ones w)) =
      total (Typicality.courses G) (fun w => F (ones w) (zeros w)) := by
  induction G generalizing F with
  | zero => rfl
  | succ g ih =>
    rw [Typicality.courses, total_extend, total_extend]
    refine (ih (fun x y => F x (y + 1) + F (x + 1) y)).trans ?_
    exact total_congr (fun _ => Nat.add_comm _ _) _

/-- At odd horizons the mass on each side is the jury mass for a majority of steps to that side. -/
theorem odd_endpoint_mass (u d k : Nat) (fall : Bool) :
    endMass u d (2 * k + 1) fall =
      if fall then JudgingTogether.errorMass u d k else JudgingTogether.errorMass d u k := by
  let F := fun p q x y : Nat => if k + 1 ≤ x then p ^ x * q ^ y else 0
  have tail (p q : Nat) : total (Typicality.courses (2 * k + 1))
      (fun w => F p q (ones w) (zeros w)) = JudgingTogether.errorMass q p k := by
    apply total_congr
    intro w
    unfold atLeast
    rw [weight_pow]
  unfold endMass
  cases fall
  · refine Eq.trans (total_congr_mem _ fun w mem => ?_)
      ((swap_counts _ (F u d)).trans (tail u d))
    have h := odd_endpoint false (mem_courses_iff.mp mem)
    unfold F
    by_cases enough : k + 1 ≤ zeros w
    · rw [if_pos enough, if_pos (h.mpr enough), weight_pow, Nat.mul_comm]
    · rw [if_neg enough, if_neg (fun hit => enough (h.mp hit))]
  · refine Eq.trans (total_congr_mem _ fun w mem => ?_) (tail d u)
    have h := odd_endpoint true (mem_courses_iff.mp mem)
    unfold F
    by_cases enough : k + 1 ≤ ones w
    · rw [if_pos enough, if_pos (h.mpr enough), weight_pow]
    · rw [if_neg enough, if_neg (fun hit => enough (h.mp hit))]

theorem lost_generation_courses (u d M : Nat) (loss : u < d) :
    ∃ K, ∀ k ≥ K, M * endMass u d (2 * k + 1) false < (u + d) ^ (2 * k + 1) := by
  obtain ⟨K, small⟩ := JudgingTogether.jury_vanishes d u M loss
  exact ⟨K, fun k hk => by rw [odd_endpoint_mass, Nat.add_comm u d]; exact small k hk⟩

theorem kept_generation_courses (u d M : Nat) (rise : d < u) :
    ∃ K, ∀ k ≥ K, M * endMass u d (2 * k + 1) true < (u + d) ^ (2 * k + 1) := by
  obtain ⟨K, small⟩ := JudgingTogether.jury_vanishes u d M rise
  exact ⟨K, fun k hk => by rw [odd_endpoint_mass]; exact small k hk⟩

theorem tied_across_generations (p k : Nat) (fall : Bool) :
    endMass p p (2 * k + 1) fall = p * (2 * p) ^ (2 * k) := by
  rw [odd_endpoint_mass]
  cases fall <;> exact JudgingTogether.fair_stays_half p k

theorem lost_across_generations (a b n M : Nat) (loss : riseWeight a b (n + 1) < b ^ (n + 1)) :
    ∃ K, ∀ k ≥ K,
      let s := learnerEndpointShare a b (n + 1) (2 * k + 1) false
      M * s.part < s.whole := by
  obtain ⟨K, small⟩ := lost_generation_courses _ _ M loss
  refine ⟨K, fun k hk => ?_⟩
  dsimp only
  rw [learner_endpoint_mass]
  have bound := small k hk
  rw [handoff_total] at bound
  exact bound

theorem kept_across_generations (a b n M : Nat) (rise : b ^ (n + 1) < riseWeight a b (n + 1)) :
    ∃ K, ∀ k ≥ K,
      let s := learnerEndpointShare a b (n + 1) (2 * k + 1) true
      M * s.part < s.whole := by
  obtain ⟨K, small⟩ := kept_generation_courses _ _ M rise
  refine ⟨K, fun k hk => ?_⟩
  dsimp only
  rw [learner_endpoint_mass]
  have bound := small k hk
  rw [handoff_total] at bound
  exact bound

theorem handoff_bias (a b N : Nat) :
    (riseWeight a b N < b ^ N ↔ T a b N < 2 * b ^ N) ∧
    (T a b N < B a b N ↔ b ^ N < riseWeight a b N) := by
  have splitWeight := handoff_total a b N
  constructor
  · rw [← splitWeight, Naturals.two_mul]
    exact ⟨fun h => Nat.add_lt_add_right h _, Nat.lt_of_add_lt_add_right⟩
  · have direction := best_direction a b N
    have greater (x y : Nat) : compare x y = .gt ↔ y < x := by
      change compareOfLessAndEq x y = .gt ↔ y < x
      unfold compareOfLessAndEq
      rcases Nat.lt_trichotomy x y with lt | eq | gt
      · rw [if_pos lt]
        exact ⟨fun h => Ordering.noConfusion h, fun h => False.elim (Nat.lt_asymm lt h)⟩
      · subst y
        rw [if_neg (Nat.lt_irrefl x), if_pos rfl]
        exact ⟨fun h => Ordering.noConfusion h, fun h => False.elim (Nat.lt_irrefl x h)⟩
      · rw [if_neg (Nat.not_lt_of_gt gt), if_neg (Nat.ne_of_gt gt)]
        exact ⟨fun _ => gt, fun _ => rfl⟩
    refine (greater _ _).symm.trans ?_
    rw [direction, ← splitWeight, Naturals.two_mul]
    exact (greater _ _).trans ⟨Nat.lt_of_add_lt_add_right, fun h => Nat.add_lt_add_right h _⟩

theorem lost_iff_below_threshold (a b : Nat) (gain : 0 < a) :
    ∃ k, 0 < k ∧ k ≤ b + 1 ∧ ∀ N,
      (k ≤ N ↔ T a b N < B a b N) ∧
      (riseWeight a b N < b ^ N ↔ N < k ∧ riseWeight a b N ≠ b ^ N) := by
  obtain ⟨k, pos, bound, first⟩ := first_rising_size a b gain
  refine ⟨k, pos, bound, fun N => ⟨first N, ?_⟩⟩
  have high := (first N).trans (handoff_bias a b N).2
  constructor
  · intro lt
    exact ⟨Nat.lt_of_not_ge (fun above => Nat.lt_asymm lt (high.mp above)), Nat.ne_of_lt lt⟩
  · intro ⟨below, untied⟩
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt (fun h => Nat.not_le_of_gt below (high.mpr h))) untied

/-! ## Dependence and parity -/

/-- However many learners copy a single draw, the maximum still has that draw's weights. -/
theorem copied_learners (a b n : Nat) (fall : Bool) :
    ConditionalWeights.share [true, false] (fun gain => if gain then a else b)
      (fun gain => matchesHandoff fall (List.replicate (n + 1) gain)) =
        ⟨if fall then b else a, a + b⟩ := by
  have best (gain : Bool) (m : Nat) :
      best? (List.replicate (m + 1) gain) = some (if gain then 2 else 0) := by
    induction m with
    | zero => cases gain <;> rfl
    | succ m ih => cases gain <;> exact ih
  cases fall <;> unfold ConditionalWeights.share
  all_goals
    simp only [-eq_self, mass, matchesHandoff, best]
  · rfl
  · change ConditionalWeights.Share.mk (0 + (b + 0)) (a + b) = _
    rw [Nat.zero_add]
    rfl

/-- One common draw governs every generation. At every odd horizon a rise still has share 1/3. -/
theorem copied_luck_wall (k : Nat) :
    ConditionalWeights.share [true, false] (fun fall => if fall then 2 else 1)
      (fun fall => endsToward false (List.replicate (2 * k + 1) fall)) = ⟨1, 3⟩ := by
  have counts (b : Bool) (n : Nat) : zeros (List.replicate n b) = (if b then 0 else n) ∧
      ones (List.replicate n b) = (if b then n else 0) := by
    induction n with
    | zero => cases b <;> exact ⟨rfl, rfl⟩
    | succ n ih =>
      cases b
      · exact ⟨congrArg Nat.succ ih.1, ih.2⟩
      · exact ⟨ih.1, congrArg Nat.succ ih.2⟩
  have up : endsToward false (List.replicate (2 * k + 1) false) = true :=
    decide_eq_true (by change ones _ ≤ zeros _; rw [(counts false _).2]; exact Nat.zero_le _)
  have down : endsToward false (List.replicate (2 * k + 1) true) = false :=
    decide_eq_false (by change ¬ ones _ ≤ zeros _; rw [(counts true _).1, (counts true _).2];
                        exact Nat.not_succ_le_zero _)
  unfold ConditionalWeights.share
  simp only [-eq_self, mass, up, down]
  rfl

theorem even_tie_wall : endsToward false [true, false] = true ∧
    endsToward true [true, false] = true ∧ endMass 1 1 2 false = 3 ∧ endMass 1 1 2 true = 3 := by decide

-- Concrete learner and generation counts from the frozen enumeration.
example : B 1 2 1 = 2 ∧ B 1 2 2 = 10 ∧ B 1 1 1 = 2 := by decide
example : endMass 1 2 3 false = 7 ∧ endMass 1 2 3 true = 20 ∧
    endMass 5 4 3 false = 425 ∧ endMass 5 4 3 true = 304 ∧
    total (Typicality.courses 3) (fun w => weight 4 5 w * zeros w) = 1215 := by decide

example : learnerEndpointShare 1 2 1 3 false = ⟨7, 27⟩ ∧
    learnerEndpointShare 1 2 2 3 false = ⟨425, 729⟩ ∧
    learnerEndpointShare 1 2 2 3 true = ⟨304, 729⟩ ∧
    learnerEndpointShare 1 1 1 2 false = ⟨3, 4⟩ ∧
    learnerEndpointShare 0 0 1 0 true = ⟨1, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩

end PassingOn
end Becoming
