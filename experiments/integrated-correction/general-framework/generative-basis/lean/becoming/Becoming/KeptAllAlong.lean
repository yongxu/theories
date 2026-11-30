import Becoming.PassingOn

/-!
# A holding kept all along a line, not only at its endpoint

The generation walk of `PassingOn`: each cohort copies the preceding best, and the best rises
with weight `u` and falls with weight `d` (on learner histories `u = riseWeight a b N`,
`d = b ^ N`, `PassingOn.handoff_weights`). A holding passed on by record is read as kept at a
generation exactly when the line's level has at no generation so far fallen more than `h`
below the founder's: on every prefix in time, falls are at most `h` plus rises. This reading
is a premise, not derived. `keepMass u d h G` is the weight of the `G`-step courses that keep
it all along.

Proved, in counts:

* A floor at every horizon (`kept_floor`, `kept_share_floor`): the courses that lose the
  holding weigh, times `u ^ (h + 1)`, at most `d ^ (h + 1) · (u + d) ^ G`. Where `d < u`,
  the kept share is at least `1 − (d/u) ^ (h + 1)` at every horizon.
* Certain loss at and below the weight cutoff `u = d`, the tie included
  (`lost_at_or_below_cutoff`): where `u ≤ d` and `0 < d`, the kept share falls below every
  `1/M` from some horizon on. The proof
  stops the level at a ceiling: below or at the tie the weighted stopped level does not grow,
  so the courses reaching a high ceiling weigh little, and a course kept between floor and
  ceiling is ended by every block of straight falls of the ceiling's height.
* On learner histories (`learner_kept_mass`), by `PassingOn.learner_course_total`: the share
  kept is `keepMass (riseWeight a b N) (b ^ N) h G` out of `T a b N ^ G`. A learner history
  lists its first cohort first (`Weighted`'s `along`), the reverse of a course's order, so its
  course is reversed before keeping is read; a course's weight does not depend on the order of
  its steps (`total_reverse`).
* The cohort dichotomy (`kept_bounded_iff`, `kept_by_cohort_size`): with positive fall
  weight, a kept share bounded below at every horizon holds exactly when `d < u`, which for
  learner cohorts is exactly a size at or above `PassingOn.first_rising_size`'s first rising
  size; below it, where `u ≤ d`, the tie included, the kept share tends to zero.
* Keeping is never certain where falls have weight (`keeping_never_certain`,
  `learner_keeping_never_certain`): `h + 1` straight falls end it.
* At the unit tie keeping is the landed first-passage law read the other way
  (`kept_iff_not_falls`): `keptAlong h` is the negation of `ConditionalWeights.fallsWithin 1 1
  (h + 1)` with the step values swapped, so `ConditionalWeights.fallsWithin_bound` gives a
  finite-horizon floor, kept share at least `1 − G/(h + 1)²` (`kept_unit_floor`).

At the tie the endpoint laws give exactly one half at every odd horizon
(`PassingOn.tied_across_generations`) while the kept share tends to zero (`tie_contrast`):
endpoint laws do not see keeping. Keeping with no margin implies ending at or above the start
(`kept_le_ended`), so below the tie with no margin certain loss at odd horizons already follows
from the endpoint law `PassingOn.lost_generation_courses` through that inequality
(`lost_by_endpoint`, a corollary, not a case: the endpoint law is not a case of keeping). K2 is
stronger than that corollary, covering the tie, every margin and every horizon; it neither
implies nor is implied by the endpoint law, which is about a different event.
-/

namespace Becoming
namespace KeptAllAlong

open Typicality
open PassingOn

/-! ## Keeping along a course -/

/-- A course lists its latest step first, so its prefixes in time are its suffixes. True is a
fall. The holding is kept along `w` when on every prefix in time the falls are at most `h`
plus the rises. -/
def keptAlong (h : Nat) : List Bool → Bool
  | [] => true
  | s :: w => decide (ones (s :: w) ≤ h + zeros (s :: w)) && keptAlong h w

/-- A course's weight (fall `d`, rise `u`) where it keeps the holding, and nothing otherwise. -/
def keptWeight (u d h : Nat) (w : List Bool) : Nat :=
  if keptAlong h w then weight d u w else 0

/-- The weight of the `G`-step courses that keep the holding all along. -/
def keepMass (u d h G : Nat) : Nat :=
  total (Typicality.courses G) (keptWeight u d h)

/-- The same weight by the first step: from level `l` (margin `l − 1`), level `0` lost. -/
def keepFrom (u d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 1
  | l + 1, G + 1 => u * keepFrom u d (l + 1 + 1) G + d * keepFrom u d l G

theorem keepFrom_zero (u d : Nat) : ∀ G, keepFrom u d 0 G = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem keepFrom_step (u d l G : Nat) :
    keepFrom u d (l + 1) (G + 1) = u * keepFrom u d (l + 1 + 1) G + d * keepFrom u d l G := rfl

/-! ## The first step in time -/

theorem ones_snoc_true : ∀ w : List Bool, ones (w ++ [true]) = ones w + 1
  | [] => rfl
  | true :: w => congrArg (· + 1) (ones_snoc_true w)
  | false :: w => ones_snoc_true w

theorem ones_snoc_false : ∀ w : List Bool, ones (w ++ [false]) = ones w
  | [] => rfl
  | true :: w => congrArg (· + 1) (ones_snoc_false w)
  | false :: w => ones_snoc_false w

theorem zeros_snoc_true : ∀ w : List Bool, zeros (w ++ [true]) = zeros w
  | [] => rfl
  | true :: w => zeros_snoc_true w
  | false :: w => congrArg (· + 1) (zeros_snoc_true w)

theorem zeros_snoc_false : ∀ w : List Bool, zeros (w ++ [false]) = zeros w + 1
  | [] => rfl
  | true :: w => zeros_snoc_false w
  | false :: w => congrArg (· + 1) (zeros_snoc_false w)

theorem weight_snoc_true (p q : Nat) : ∀ w : List Bool, weight p q (w ++ [true]) = weight p q w * p
  | [] => (Nat.mul_one p).trans (Nat.one_mul p).symm
  | true :: w => (congrArg (p * ·) (weight_snoc_true p q w)).trans (mul_assoc_nat _ _ _).symm
  | false :: w => (congrArg (q * ·) (weight_snoc_true p q w)).trans (mul_assoc_nat _ _ _).symm

theorem weight_snoc_false (p q : Nat) : ∀ w : List Bool, weight p q (w ++ [false]) = weight p q w * q
  | [] => (Nat.mul_one q).trans (Nat.one_mul q).symm
  | true :: w => (congrArg (p * ·) (weight_snoc_false p q w)).trans (mul_assoc_nat _ _ _).symm
  | false :: w => (congrArg (q * ·) (weight_snoc_false p q w)).trans (mul_assoc_nat _ _ _).symm

/-- A first rise in time adds one to the margin. -/
theorem kept_snoc_false (h : Nat) : ∀ w : List Bool, keptAlong h (w ++ [false]) = keptAlong (h + 1) w
  | [] => by
    show (decide (0 ≤ h + (0 + 1)) && true) = true
    rw [decide_eq_true (Nat.zero_le (h + (0 + 1))), Bool.and_true]
  | s :: w => by
    show (decide (ones ((s :: w) ++ [false]) ≤ h + zeros ((s :: w) ++ [false])) &&
        keptAlong h (w ++ [false])) =
      (decide (ones (s :: w) ≤ h + 1 + zeros (s :: w)) && keptAlong (h + 1) w)
    rw [ones_snoc_false, zeros_snoc_false, kept_snoc_false h w, ← Nat.add_assoc,
      Nat.add_right_comm h (zeros (s :: w)) 1]

/-- A first fall in time with no margin loses the holding at once. -/
theorem kept_snoc_true_zero : ∀ w : List Bool, keptAlong 0 (w ++ [true]) = false
  | [] => by decide
  | s :: w => by
    show (decide (ones ((s :: w) ++ [true]) ≤ 0 + zeros ((s :: w) ++ [true])) &&
        keptAlong 0 (w ++ [true])) = false
    rw [kept_snoc_true_zero w, Bool.and_false]

theorem decide_succ_le (a b : Nat) : decide (a + 1 ≤ b + 1) = decide (a ≤ b) := by
  by_cases le : a ≤ b
  · rw [decide_eq_true le, decide_eq_true (show a + 1 ≤ b + 1 from Nat.succ_le_succ le)]
  · rw [decide_eq_false le,
      decide_eq_false (show ¬ (a + 1 ≤ b + 1) from fun up => le (Nat.le_of_succ_le_succ up))]

/-- A first fall in time with margin `h + 1` leaves margin `h`. -/
theorem kept_snoc_true_succ (h : Nat) :
    ∀ w : List Bool, keptAlong (h + 1) (w ++ [true]) = keptAlong h w
  | [] => by
    show (decide (1 ≤ h + 1 + 0) && true) = true
    rw [decide_eq_true (show 1 ≤ h + 1 + 0 from Nat.succ_le_succ (Nat.zero_le h)), Bool.and_true]
  | s :: w => by
    show (decide (ones ((s :: w) ++ [true]) ≤ h + 1 + zeros ((s :: w) ++ [true])) &&
        keptAlong (h + 1) (w ++ [true])) =
      (decide (ones (s :: w) ≤ h + zeros (s :: w)) && keptAlong h w)
    rw [ones_snoc_true, zeros_snoc_true, kept_snoc_true_succ h w,
      Nat.add_right_comm h 1 (zeros (s :: w)), decide_succ_le]

/-- Summing over courses by their first step in time (the last entry of the list). -/
theorem total_courses_first : ∀ (G : Nat) (f : List Bool → Nat),
    total (Typicality.courses (G + 1)) f =
      total (Typicality.courses G) (fun w => f (w ++ [true]) + f (w ++ [false]))
  | 0, f => by
    show f [true] + (f [false] + 0) = (f [true] + f [false]) + 0
    rw [Nat.add_zero, Nat.add_zero]
  | G + 1, f => by
    show total (Typicality.extend (Typicality.courses (G + 1))) f =
      total (Typicality.extend (Typicality.courses G)) (fun w => f (w ++ [true]) + f (w ++ [false]))
    rw [Typicality.total_extend, Typicality.total_extend, total_courses_first G]
    exact Typicality.total_congr (fun w => Nat.add_add_add_comm _ _ _ _) _

theorem keptWeight_snoc_false (u d h : Nat) (w : List Bool) :
    keptWeight u d h (w ++ [false]) = u * keptWeight u d (h + 1) w := by
  unfold keptWeight
  rw [kept_snoc_false, weight_snoc_false]
  cases keptAlong (h + 1) w
  · exact (Nat.mul_zero u).symm
  · exact Nat.mul_comm (weight d u w) u

theorem keptWeight_snoc_true_zero (u d : Nat) (w : List Bool) :
    keptWeight u d 0 (w ++ [true]) = 0 := by
  unfold keptWeight
  rw [kept_snoc_true_zero]
  rfl

theorem keptWeight_snoc_true_succ (u d h : Nat) (w : List Bool) :
    keptWeight u d (h + 1) (w ++ [true]) = d * keptWeight u d h w := by
  unfold keptWeight
  rw [kept_snoc_true_succ, weight_snoc_true]
  cases keptAlong h w
  · exact (Nat.mul_zero d).symm
  · exact Nat.mul_comm (weight d u w) d

/-- **The course total is the first-step recursion.** The kept weight with margin `h` is
`keepFrom` at level `h + 1`. -/
theorem keepMass_eq (u d : Nat) : ∀ G h, keepMass u d h G = keepFrom u d (h + 1) G
  | 0, _ => rfl
  | G + 1, h => by
    unfold keepMass
    rw [total_courses_first]
    cases h with
    | zero =>
      have pt : ∀ w, keptWeight u d 0 (w ++ [true]) + keptWeight u d 0 (w ++ [false]) =
          u * keptWeight u d (0 + 1) w := fun w => by
        rw [keptWeight_snoc_true_zero, keptWeight_snoc_false, Nat.zero_add]
      rw [Typicality.total_congr pt, Typicality.total_mul]
      show u * keepMass u d (0 + 1) G = _
      rw [keepMass_eq u d G (0 + 1), keepFrom_step, keepFrom_zero]
      exact (Nat.add_zero _).symm
    | succ h =>
      have pt : ∀ w, keptWeight u d (h + 1) (w ++ [true]) + keptWeight u d (h + 1) (w ++ [false]) =
          d * keptWeight u d h w + u * keptWeight u d (h + 1 + 1) w := fun w => by
        rw [keptWeight_snoc_true_succ, keptWeight_snoc_false]
      rw [Typicality.total_congr pt, Typicality.total_add, Typicality.total_mul, Typicality.total_mul]
      show d * keepMass u d h G + u * keepMass u d (h + 1 + 1) G = _
      rw [keepMass_eq u d G h, keepMass_eq u d G (h + 1 + 1), keepFrom_step]
      exact Nat.add_comm _ _

/-! ## Arithmetic in counts -/

theorem split_le {u d x y P : Nat} (hx : x ≤ P) (hy : y ≤ P) : u * x + d * y ≤ (u + d) * P := by
  rw [add_mul_split]
  exact Nat.add_le_add (Nat.mul_le_mul_left u hx) (Nat.mul_le_mul_left d hy)

theorem step_le {u d a b c P : Nat} (ha : a ≤ P) (hbc : b + c ≤ P) :
    u * a + d * b + d * c ≤ (u + d) * P := by
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact split_le ha hbc

theorem pow_succ_mul (x k B : Nat) : x ^ (k + 1) * B = x * (x ^ k * B) := by
  rw [Nat.pow_succ, Nat.mul_comm (x ^ k) x, mul_assoc_nat]

theorem keepFrom_le (u d : Nat) : ∀ G l, keepFrom u d l G ≤ (u + d) ^ G
  | G, 0 => by rw [keepFrom_zero]; exact Nat.zero_le _
  | 0, _ + 1 => Nat.le_refl 1
  | G + 1, l + 1 => by
    rw [keepFrom_step, Nat.pow_succ, Nat.mul_comm _ (u + d)]
    exact split_le (keepFrom_le u d G (l + 1 + 1)) (keepFrom_le u d G l)

/-! ## The floor (K1) -/

theorem floor_left (U u d P : Nat) : U * u * (P * (u + d)) = U * u * u * P + u * d * (U * P) := by
  rw [Nat.mul_add P u d, Nat.mul_add (U * u)]
  exact Naturals.add_congr
    ((mul_assoc_nat (U * u) P u).symm.trans (Naturals.mul_right_comm (U * u) P u))
    ((Naturals.mul_mul_mul_comm U u P d).trans (Nat.mul_comm (U * P) (u * d)))

theorem floor_right (U D u d P K₂ K₀ : Nat) :
    U * u * (u * K₂ + d * K₀) + D * d * (P * (u + d)) =
      (U * u * u * K₂ + D * d * d * P) + u * d * (U * K₀ + D * P) := by
  have e₁ : U * u * (u * K₂) = U * u * u * K₂ := (mul_assoc_nat (U * u) u K₂).symm
  have e₂ : U * u * (d * K₀) = u * d * (U * K₀) :=
    (mul_assoc_nat U u (d * K₀)).trans ((mul_turn U u (d * K₀)).trans
      ((congrArg (u * ·) (mul_turn U d K₀)).trans (mul_assoc_nat u d (U * K₀)).symm))
  have e₃ : D * d * (P * u) = u * d * (D * P) :=
    (Naturals.mul_mul_mul_comm D d P u).trans ((Nat.mul_comm (D * P) (d * u)).trans
      (congrArg (· * (D * P)) (Nat.mul_comm d u)))
  have e₄ : D * d * (P * d) = D * d * d * P :=
    (mul_assoc_nat (D * d) P d).symm.trans (Naturals.mul_right_comm (D * d) P d)
  rw [Nat.mul_add (U * u), Nat.mul_add P u d, Nat.mul_add (D * d), Nat.mul_add (u * d)]
  exact (Naturals.add_congr (Naturals.add_congr e₁ e₂)
    ((Nat.add_comm _ _).trans (Naturals.add_congr e₄ e₃))).trans (Nat.add_add_add_comm _ _ _ _)

/-- The floor on the first-step recursion, at every level `l` and horizon `G`. -/
theorem keepFrom_floor (u d : Nat) :
    ∀ G l, u ^ l * (u + d) ^ G ≤ u ^ l * keepFrom u d l G + d ^ l * (u + d) ^ G
  | G, 0 => Nat.le_of_eq (by
    rw [keepFrom_zero, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.pow_zero])
  | 0, l + 1 => by
    rw [Nat.pow_zero]
    exact Nat.le_add_right _ _
  | G + 1, l + 1 => by
    have i₂ := keepFrom_floor u d G (l + 1 + 1)
    have i₀ := keepFrom_floor u d G l
    rw [Nat.pow_succ u (l + 1), Nat.pow_succ u l, Nat.pow_succ d (l + 1), Nat.pow_succ d l] at i₂
    rw [keepFrom_step, Nat.pow_succ u l, Nat.pow_succ d l, Nat.pow_succ (u + d) G, floor_left,
      floor_right]
    exact Nat.add_le_add i₂ (Nat.mul_le_mul_left (u * d) i₀)

/-- **K1, the floor at every horizon.** For all weights `u` (rise) and `d` (fall), margin `h`
and horizon `G`, the courses that lose the holding weigh, times `u ^ (h + 1)`, at most
`d ^ (h + 1) · (u + d) ^ G`: written without subtraction,
`u^(h+1)·(u+d)^G ≤ u^(h+1)·keepMass + d^(h+1)·(u+d)^G`. No premise. It reads only where
`d < u`; there it bounds the kept share below by `1 − (d/u)^(h+1)` at every horizon. The
endpoint law `PassingOn.kept_across_generations` reads only where a course ends, at odd
horizons, and says nothing of the levels on the way. -/
theorem kept_floor (u d h G : Nat) :
    u ^ (h + 1) * (u + d) ^ G ≤ u ^ (h + 1) * keepMass u d h G + d ^ (h + 1) * (u + d) ^ G := by
  rw [keepMass_eq]
  exact keepFrom_floor u d G (h + 1)

/-- **K1 in the reader's form** (truncated subtraction):
`(u^(h+1) − d^(h+1)) · (u+d)^G ≤ u^(h+1) · keepMass u d h G`. -/
theorem kept_share_floor (u d h G : Nat) :
    (u ^ (h + 1) - d ^ (h + 1)) * (u + d) ^ G ≤ u ^ (h + 1) * keepMass u d h G := by
  match Nat.lt_or_ge (u ^ (h + 1)) (d ^ (h + 1)) with
  | .inl lt =>
    rw [sub_eq_zero_of_le (Nat.le_of_lt lt), Nat.zero_mul]
    exact Nat.zero_le _
  | .inr ge =>
    have floor := kept_floor u d h G
    have parts : u ^ (h + 1) * (u + d) ^ G =
        (u ^ (h + 1) - d ^ (h + 1)) * (u + d) ^ G + d ^ (h + 1) * (u + d) ^ G := by
      rw [← add_mul_split, Naturals.sub_add_cancel ge]
    rw [parts] at floor
    exact le_of_add_le_add_right _ floor

/-- Above the cutoff the kept share is bounded below at every horizon: `(u+d)^G` is at most
`u^(h+1)` times the kept weight. -/
theorem kept_floor_above {u d : Nat} (rise : d < u) (h G : Nat) :
    (u + d) ^ G ≤ u ^ (h + 1) * keepMass u d h G := by
  have floor := kept_floor u d h G
  have gap : (d ^ (h + 1) + 1) * (u + d) ^ G ≤ u ^ (h + 1) * (u + d) ^ G :=
    Nat.mul_le_mul_right _ (FreeEnergyCounting.pow_succ_lt_pow_succ rise h)
  rw [add_mul_split, Nat.one_mul] at gap
  rw [Nat.add_comm (u ^ (h + 1) * keepMass u d h G)] at floor
  exact Naturals.le_of_add_le_add_left (Nat.le_trans gap floor)

/-! ## Blocks of straight falls -/

/-- For any level function that is zero at level `0` and grows by at most one rise-or-fall
step, a block of `k` steps from a level `l ≤ k` loses at least the straight falls'
weight `d ^ k`. -/
theorem block {u d : Nat} {f : Nat → Nat → Nat} (zero : ∀ G, f 0 G = 0)
    (step : ∀ m G, f (m + 1) (G + 1) ≤ u * f (m + 1 + 1) G + d * f m G)
    {G Bd : Nat} (start : ∀ l, f l G ≤ Bd) :
    ∀ k l, f l (G + k) ≤ (u + d) ^ k * Bd ∧ (l ≤ k → f l (G + k) + d ^ k * Bd ≤ (u + d) ^ k * Bd)
  | 0, l => ⟨by rw [Nat.pow_zero, Nat.one_mul]; exact start l, fun le => by
      have l0 : l = 0 := Nat.eq_zero_of_le_zero le
      subst l0
      exact Nat.le_of_eq (by rw [zero, Nat.zero_add, Nat.pow_zero, Nat.pow_zero])⟩
  | k + 1, 0 => by
    rw [zero]
    exact ⟨Nat.zero_le _, fun _ => by
      rw [Nat.zero_add]
      exact Nat.mul_le_mul_right Bd (Nat.pow_le_pow_left (Nat.le_add_left d u) (k + 1))⟩
  | k + 1, m + 1 => by
    have i₂ := block zero step start k (m + 1 + 1)
    have i₀ := block zero step start k m
    have st := step m (G + k)
    refine ⟨?_, fun le => ?_⟩
    · rw [pow_succ_mul (u + d) k Bd]
      exact Nat.le_trans st (split_le i₂.1 i₀.1)
    · rw [pow_succ_mul (u + d) k Bd, pow_succ_mul d k Bd]
      exact Nat.le_trans (Nat.add_le_add_right st _)
        (step_le i₂.1 (i₀.2 (Nat.le_of_succ_le_succ le)))

/-- **Keeping is never certain where falls weigh.** With `0 < d`, from `h + 1` generations on
the kept weight is below the whole: the `h + 1` straight falls end the holding. -/
theorem keeping_never_certain {u d : Nat} (fall : 0 < d) (h : Nat) {G : Nat} (long : h + 1 ≤ G) :
    keepMass u d h G < (u + d) ^ G := by
  obtain ⟨j, rfl⟩ := exists_add_of_le long
  have whole : 0 < u + d := Nat.lt_of_lt_of_le fall (Nat.le_add_left d u)
  have b := (block (u := u) (d := d) (f := keepFrom u d) (keepFrom_zero u d)
    (fun m G => Nat.le_of_eq (keepFrom_step u d m G)) (G := j) (Bd := (u + d) ^ j)
    (fun l => keepFrom_le u d j l) (h + 1) (h + 1)).2 (Nat.le_refl _)
  have lossPos : 0 < d ^ (h + 1) * (u + d) ^ j := Nat.mul_pos (Nat.pow_pos fall) (Nat.pow_pos whole)
  rw [keepMass_eq, Naturals.pow_add, Nat.mul_comm ((u + d) ^ j)]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right lossPos) b

/-! ## Certain loss at and below the cutoff (K2) -/

/-- Weight of the courses from level `l` that stay strictly between `0` and the ceiling `C`. -/
def stayIn (u d C : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | l + 1, 0 => if l + 1 < C then 1 else 0
  | l + 1, G + 1 => if l + 1 < C then u * stayIn u d C (l + 1 + 1) G + d * stayIn u d C l G else 0

/-- Weight of the courses from level `l` that reach the ceiling `C` before level `0`. -/
def reachCeil (u d C : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | l + 1, 0 => if C ≤ l + 1 then 1 else 0
  | l + 1, G + 1 =>
    if C ≤ l + 1 then (u + d) ^ (G + 1) else u * reachCeil u d C (l + 1 + 1) G + d * reachCeil u d C l G

theorem stay_zero (u d C : Nat) : ∀ G, stayIn u d C 0 G = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem stay_step (u d C m G : Nat) : stayIn u d C (m + 1) (G + 1) =
    if m + 1 < C then u * stayIn u d C (m + 1 + 1) G + d * stayIn u d C m G else 0 := rfl

theorem stay_step_le (u d C m G : Nat) :
    stayIn u d C (m + 1) (G + 1) ≤ u * stayIn u d C (m + 1 + 1) G + d * stayIn u d C m G := by
  rw [stay_step]
  by_cases inside : m + 1 < C
  · exact Nat.le_of_eq (if_pos inside)
  · exact Nat.le_trans (Nat.le_of_eq (if_neg inside)) (Nat.zero_le _)

theorem stay_start_le (u d C : Nat) : ∀ l, stayIn u d C l 0 ≤ 1
  | 0 => Nat.zero_le _
  | m + 1 => by
    show (if m + 1 < C then 1 else 0) ≤ 1
    by_cases inside : m + 1 < C
    · exact Nat.le_of_eq (if_pos inside)
    · exact Nat.le_trans (Nat.le_of_eq (if_neg inside)) (Nat.zero_le _)

theorem stay_above (u d C : Nat) {l : Nat} (top : C ≤ l) : ∀ G, stayIn u d C l G = 0 := by
  cases l with
  | zero => exact stay_zero u d C
  | succ m =>
    intro G
    cases G with
    | zero => show (if m + 1 < C then 1 else 0) = 0; rw [if_neg (Nat.not_lt_of_le top)]
    | succ G => rw [stay_step, if_neg (Nat.not_lt_of_le top)]

/-- A kept course either stays between floor and ceiling or reaches the ceiling first. -/
theorem keep_split (u d C : Nat) : ∀ G l, keepFrom u d l G ≤ stayIn u d C l G + reachCeil u d C l G
  | G, 0 => by rw [keepFrom_zero]; exact Nat.zero_le _
  | 0, m + 1 => by
    show 1 ≤ (if m + 1 < C then 1 else 0) + (if C ≤ m + 1 then 1 else 0)
    by_cases inside : m + 1 < C
    · exact Nat.le_of_eq (by rw [if_pos inside, if_neg (Nat.not_le_of_gt inside), Nat.add_zero])
    · exact Nat.le_of_eq (by rw [if_neg inside, if_pos (Nat.le_of_not_lt inside), Nat.zero_add])
  | G + 1, m + 1 => by
    show keepFrom u d (m + 1) (G + 1) ≤
      (if m + 1 < C then u * stayIn u d C (m + 1 + 1) G + d * stayIn u d C m G else 0) +
      (if C ≤ m + 1 then (u + d) ^ (G + 1)
        else u * reachCeil u d C (m + 1 + 1) G + d * reachCeil u d C m G)
    by_cases inside : m + 1 < C
    · rw [if_pos inside, if_neg (Nat.not_le_of_gt inside), keepFrom_step]
      have i₂ := keep_split u d C G (m + 1 + 1)
      have i₀ := keep_split u d C G m
      refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left u i₂) (Nat.mul_le_mul_left d i₀)) ?_
      exact Nat.le_of_eq (by rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm])
    · rw [if_neg inside, if_pos (Nat.le_of_not_lt inside), Nat.zero_add]
      exact keepFrom_le u d (G + 1) (m + 1)

theorem reach_arith {u d : Nat} (ud : u ≤ d) (m P : Nat) :
    u * ((m + 1 + 1) * P) + d * (m * P) ≤ (m + 1) * (P * (u + d)) := by
  have left : u * ((m + 1 + 1) * P) + d * (m * P) = (u * (m * P) + d * (m * P) + u * P) + u * P := by
    rw [add_mul_split (m + 1) 1 P, add_mul_split m 1 P, Nat.one_mul, Nat.mul_add u (m * P + P) P,
      Nat.mul_add u (m * P) P]
    exact (Nat.add_right_comm (u * (m * P) + u * P) (u * P) (d * (m * P))).trans
      (congrArg (· + u * P) (Nat.add_right_comm (u * (m * P)) (u * P) (d * (m * P))))
  have right : (m + 1) * (P * (u + d)) = (u * (m * P) + d * (m * P) + u * P) + d * P := by
    rw [add_mul_split m 1, Nat.one_mul, Nat.mul_add P u d, Nat.mul_add m (P * u) (P * d)]
    exact (Naturals.add_congr
      (Naturals.add_congr ((mul_assoc_nat m P u).symm.trans (Nat.mul_comm (m * P) u))
        ((mul_assoc_nat m P d).symm.trans (Nat.mul_comm (m * P) d)))
      (Naturals.add_congr (Nat.mul_comm P u) (Nat.mul_comm P d))).trans (Nat.add_assoc _ _ _).symm
  rw [left, right]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right P ud) _

/-- **The stopped level does not grow at or below the tie.** With `u ≤ d`, the courses from
level `l` that reach the ceiling `C` within `G` steps weigh, times `C`, at most `l · (u+d)^G`. -/
theorem reach_bound {u d : Nat} (ud : u ≤ d) (C : Nat) :
    ∀ G l, C * reachCeil u d C l G ≤ l * (u + d) ^ G
  | G, 0 => by
    cases G <;> exact Nat.le_trans (Nat.le_of_eq (Nat.mul_zero C)) (Nat.zero_le _)
  | 0, m + 1 => by
    show C * (if C ≤ m + 1 then 1 else 0) ≤ (m + 1) * 1
    by_cases top : C ≤ m + 1
    · rw [if_pos top]; exact Nat.mul_le_mul_right 1 top
    · rw [if_neg top, Nat.mul_zero]; exact Nat.zero_le _
  | G + 1, m + 1 => by
    show C * (if C ≤ m + 1 then (u + d) ^ (G + 1)
        else u * reachCeil u d C (m + 1 + 1) G + d * reachCeil u d C m G) ≤ (m + 1) * (u + d) ^ (G + 1)
    by_cases top : C ≤ m + 1
    · rw [if_pos top]; exact Nat.mul_le_mul_right _ top
    · rw [if_neg top, Nat.mul_add, mul_turn C u, mul_turn C d, Nat.pow_succ]
      have i₂ := reach_bound ud C G (m + 1 + 1)
      have i₀ := reach_bound ud C G m
      exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left u i₂) (Nat.mul_le_mul_left d i₀))
        (reach_arith ud m _)

/-- Between floor and ceiling `c + 1`, every `c` steps keep at most the share `r / (u+d)^c`,
where `r + d^c = (u+d)^c`. -/
theorem stay_decay (u d c r : Nat) (hr : r + d ^ c = (u + d) ^ c) :
    ∀ q l, stayIn u d (c + 1) l (c * q) ≤ r ^ q
  | 0, l => stay_start_le u d (c + 1) l
  | q + 1, l => by
    have b := block (u := u) (d := d) (f := stayIn u d (c + 1)) (stay_zero u d (c + 1))
      (stay_step_le u d (c + 1)) (G := c * q) (Bd := r ^ q) (stay_decay u d c r hr q) c l
    show stayIn u d (c + 1) l (c * q + c) ≤ r ^ (q + 1)
    match Nat.lt_or_ge l (c + 1) with
    | .inl below =>
      have two := b.2 (Nat.le_of_lt_succ below)
      rw [← hr, add_mul_split] at two
      rw [Nat.pow_succ, Nat.mul_comm (r ^ q) r]
      exact le_of_add_le_add_right _ two
    | .inr top =>
      rw [stay_above u d (c + 1) top]
      exact Nat.zero_le _

theorem keepFrom_succ_le (u d : Nat) : ∀ G l, keepFrom u d l (G + 1) ≤ (u + d) * keepFrom u d l G
  | G, 0 => by rw [keepFrom_zero]; exact Nat.zero_le _
  | 0, m + 1 => by
    rw [keepFrom_step]
    exact split_le (keepFrom_le u d 0 (m + 1 + 1)) (keepFrom_le u d 0 m)
  | G + 1, m + 1 => by
    rw [keepFrom_step u d m (G + 1), keepFrom_step u d m G, Nat.mul_add, mul_turn (u + d) u,
      mul_turn (u + d) d]
    exact Nat.add_le_add (Nat.mul_le_mul_left u (keepFrom_succ_le u d G (m + 1 + 1)))
      (Nat.mul_le_mul_left d (keepFrom_succ_le u d G m))

theorem keepFrom_later (u d l G : Nat) : ∀ j, keepFrom u d l (G + j) ≤ (u + d) ^ j * keepFrom u d l G
  | 0 => Nat.le_of_eq (Nat.one_mul _).symm
  | j + 1 => by
    refine Nat.le_trans (keepFrom_succ_le u d (G + j) l) ?_
    rw [Nat.pow_succ, Nat.mul_comm ((u + d) ^ j) (u + d), mul_assoc_nat]
    exact Nat.mul_le_mul_left _ (keepFrom_later u d l G j)

theorem keepFrom_vanishes {u d : Nat} (ud : u ≤ d) (fall : 0 < d) (h M : Nat) :
    ∃ G₀, ∀ G, G₀ ≤ G → M * keepFrom u d (h + 1) G < (u + d) ^ G := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * M * (h + 1) := ⟨_, rfl⟩
  have whole : 0 < u + d := Nat.lt_of_lt_of_le fall (Nat.le_add_left d u)
  have within : d ^ c ≤ (u + d) ^ c := Nat.pow_le_pow_left (Nat.le_add_left d u) c
  obtain ⟨r, hr⟩ : ∃ r, r + d ^ c = (u + d) ^ c := ⟨_, Naturals.sub_add_cancel within⟩
  have room : r + 1 ≤ (u + d) ^ c := by
    rw [← hr]
    exact Nat.add_le_add_left (Nat.pow_pos fall) r
  obtain ⟨q, outgrow⟩ := powers_outgrow r (2 * M)
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at outgrow
  have stayed : 2 * M * stayIn u d (c + 1) (h + 1) (c * q) < (u + d) ^ (c * q) := by
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (stay_decay u d c r hr q (h + 1))) ?_
    refine Nat.lt_of_lt_of_le outgrow ?_
    rw [← Loops.pow_mul_nat]
    exact Nat.pow_le_pow_left room q
  have reached : 2 * M * reachCeil u d (c + 1) (h + 1) (c * q) ≤ (u + d) ^ (c * q) := by
    have bound := reach_bound ud (c + 1) (c * q) (h + 1)
    apply Nat.le_of_mul_le_mul_left (c := h + 1) _ (Nat.succ_pos h)
    calc (h + 1) * (2 * M * reachCeil u d (c + 1) (h + 1) (c * q))
        = c * reachCeil u d (c + 1) (h + 1) (c * q) := by
          rw [hc, Nat.mul_comm (h + 1), Naturals.mul_right_comm (2 * M)]
      _ ≤ (c + 1) * reachCeil u d (c + 1) (h + 1) (c * q) :=
          Nat.mul_le_mul_right _ (Nat.le_succ c)
      _ ≤ (h + 1) * (u + d) ^ (c * q) := bound
  have parts := keep_split u d (c + 1) (c * q) (h + 1)
  have twice : 2 * (M * keepFrom u d (h + 1) (c * q)) < 2 * (u + d) ^ (c * q) := by
    rw [← mul_assoc_nat, Naturals.two_mul ((u + d) ^ (c * q))]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ parts) ?_
    rw [Nat.mul_add]
    exact Nat.add_lt_add_of_lt_of_le stayed reached
  have once := Naturals.lt_of_mul_lt_mul_left twice
  refine ⟨c * q, fun G later => ?_⟩
  obtain ⟨j, rfl⟩ := le_dest later
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M (keepFrom_later u d (h + 1) (c * q) j)) ?_
  rw [mul_turn M, Naturals.pow_add, Nat.mul_comm ((u + d) ^ (c * q))]
  exact Nat.mul_lt_mul_of_pos_left once (Nat.pow_pos whole)

/-- **K2, certain loss at and below the cutoff, the tie included.** Where rises weigh no more
than falls (`u ≤ d`) and falls weigh (`0 < d`), for every margin `h` and every `M` there is a
horizon from which `M · keepMass u d h G < (u + d) ^ G`: the kept share tends to zero. Both
premises are used; without `0 < d` it fails (`no_weight_wall`). At the tie the endpoint share
is exactly one half at every odd horizon (`PassingOn.tied_across_generations`,
`tie_contrast`). -/
theorem lost_at_or_below_cutoff {u d : Nat} (ud : u ≤ d) (fall : 0 < d) (h M : Nat) :
    ∃ G₀, ∀ G, G₀ ≤ G → M * keepMass u d h G < (u + d) ^ G := by
  obtain ⟨G₀, small⟩ := keepFrom_vanishes ud fall h M
  exact ⟨G₀, fun G later => by rw [keepMass_eq]; exact small G later⟩

/-! ## The cohort dichotomy (K4) -/

/-- **K4, the dichotomy.** With positive fall weight, a kept share bounded below at every
horizon (`(u+d)^G ≤ M · keepMass` for one `M` and all `G`) holds exactly when rises weigh more
than falls. The margin `h` changes the floor, not the side. -/
theorem kept_bounded_iff (u d h : Nat) (fall : 0 < d) :
    (∃ M, ∀ G, (u + d) ^ G ≤ M * keepMass u d h G) ↔ d < u := by
  constructor
  · intro ⟨M, bounded⟩
    match Nat.lt_or_ge d u with
    | .inl rise => exact rise
    | .inr ud =>
      obtain ⟨G₀, small⟩ := lost_at_or_below_cutoff ud fall h M
      exact absurd (small G₀ (Nat.le_refl _)) (Nat.not_lt_of_le (bounded G₀))
  · intro rise
    exact ⟨u ^ (h + 1), kept_floor_above rise h⟩

/-! ## Reading a course in the other order -/

theorem append_assoc_bool : ∀ (xs ys zs : List Bool), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_bool xs ys zs)

theorem reverseAux_append : ∀ (as bs : List Bool),
    List.reverseAux as bs = List.reverseAux as [] ++ bs
  | [], _ => rfl
  | a :: as, bs =>
    (reverseAux_append as (a :: bs)).trans
      ((append_assoc_bool (List.reverseAux as []) [a] bs).symm.trans
        (congrArg (· ++ bs) (reverseAux_append as [a]).symm))

theorem reverse_cons_bool (a : Bool) (w : List Bool) : (a :: w).reverse = w.reverse ++ [a] :=
  reverseAux_append w [a]

/-- **Reading the steps in the other order keeps every weighted total.** A course's weight
counts its rises and falls, not their order, so a statistic read on the reversed course has
the same weighted total over the courses of `G` steps. -/
theorem total_reverse (p q : Nat) : ∀ (G : Nat) (F : List Bool → Nat),
    total (Typicality.courses G) (fun w => weight p q w * F w.reverse) =
      total (Typicality.courses G) (fun w => weight p q w * F w)
  | 0, _ => rfl
  | G + 1, F => by
    have left : ∀ w, weight p q (true :: w) * F (true :: w).reverse +
        weight p q (false :: w) * F (false :: w).reverse =
          weight p q w * (fun v => p * F (v ++ [true]) + q * F (v ++ [false])) w.reverse :=
      fun w => by
        rw [reverse_cons_bool, reverse_cons_bool]
        exact (Naturals.add_congr
          ((mul_assoc_nat p (weight p q w) _).trans (mul_turn p (weight p q w) _))
          ((mul_assoc_nat q (weight p q w) _).trans (mul_turn q (weight p q w) _))).trans
          (Nat.mul_add (weight p q w) _ _).symm
    have right : ∀ w, weight p q (w ++ [true]) * F (w ++ [true]) +
        weight p q (w ++ [false]) * F (w ++ [false]) =
          weight p q w * (fun v => p * F (v ++ [true]) + q * F (v ++ [false])) w := fun w => by
      rw [weight_snoc_true, weight_snoc_false]
      exact (Naturals.add_congr (mul_assoc_nat (weight p q w) p _)
        (mul_assoc_nat (weight p q w) q _)).trans (Nat.mul_add (weight p q w) _ _).symm
    show total (Typicality.extend (Typicality.courses G)) _ = _
    rw [Typicality.total_extend, total_courses_first]
    exact (Typicality.total_congr left _).trans
      ((total_reverse p q G (fun v => p * F (v ++ [true]) + q * F (v ++ [false]))).trans
        (Typicality.total_congr right _).symm)

/-! ## On learner histories (K3) -/

/-- The share of learner histories whose best keeps the holding all along. A learner history
lists its first cohort first (`Weights.along` decomposes by the first step), so
`learnerCourse hist` lists the first step in time first; reversed, it is a course in this
module's order, latest step first, and keeping is read on that. -/
def learnerKeptShare (a b N G h : Nat) : ConditionalWeights.Share :=
  ConditionalWeights.share (Becoming.courses [()] (Typicality.courses N) G)
    (ConditionalWeights.independentWeight (fun c => weight a b c.2) [])
    (fun hist => keptAlong h (learnerCourse hist).reverse)

/-- **K3.** By `PassingOn.learner_course_total` with the kept indicator of the reversed course
as the statistic, and `total_reverse`, the learner-history share kept all along in time is
`keepMass (riseWeight a b N) (b ^ N) h G` out of `T a b N ^ G`, for every nonempty cohort size
`N = n + 1`. -/
theorem learner_kept_mass (a b n G h : Nat) :
    learnerKeptShare a b (n + 1) G h =
      ⟨keepMass (riseWeight a b (n + 1)) (b ^ (n + 1)) h G, T a b (n + 1) ^ G⟩ := by
  let ws := Typicality.courses (n + 1)
  let wt := fun (c : Unit × List Bool) => weight a b c.2
  let indicator := fun w => if keptAlong h w then 1 else 0
  have entry (v : Nat) (w : List Bool) :
      (if keptAlong h w then v else 0) = v * indicator w := by
    unfold indicator
    cases keptAlong h w
    · exact (Nat.mul_zero _).symm
    · exact (Nat.mul_one _).symm
  unfold learnerKeptShare ConditionalWeights.share
  apply congr (congrArg ConditionalWeights.Share.mk ?_) ?_
  · rw [ConditionalWeights.mass_eq_total]
    exact (Becoming.total_congr (fun hist => entry _ (learnerCourse hist).reverse) _).trans
      ((learner_course_total a b n G (fun w => indicator w.reverse)).trans
        ((total_reverse _ _ G indicator).trans
          (Typicality.total_congr (fun w => (entry _ w).symm) _)))
  · rw [ConditionalWeights.whole_courses]
    apply congrArg (· ^ G)
    change mass (ws.map (fun w => ((), w)) ++ []) wt (fun _ => true) = _
    rw [ListTests.append_nil, ConditionalWeights.mass_map]
    exact ConditionalWeights.whole_typical a b (n + 1)

/-- K1 on learner histories: the kept share is at least `1 − (b^N / riseWeight)^(h+1)`. -/
theorem learner_kept_floor (a b n G h : Nat) :
    let s := learnerKeptShare a b (n + 1) G h
    (riseWeight a b (n + 1) ^ (h + 1) - (b ^ (n + 1)) ^ (h + 1)) * s.whole ≤
      riseWeight a b (n + 1) ^ (h + 1) * s.part := by
  dsimp only
  rw [learner_kept_mass]
  show _ * T a b (n + 1) ^ G ≤ _
  rw [← handoff_total a b (n + 1)]
  exact kept_share_floor _ _ h G

/-- `keeping_never_certain` on learner histories: with positive loss weight, from `h + 1`
generations on, at every nonempty cohort size, the kept part is below the whole. -/
theorem learner_keeping_never_certain (a b n h : Nat) (loss : 0 < b) {G : Nat} (long : h + 1 ≤ G) :
    (learnerKeptShare a b (n + 1) G h).part < (learnerKeptShare a b (n + 1) G h).whole := by
  rw [learner_kept_mass]
  show _ < T a b (n + 1) ^ G
  rw [← handoff_total a b (n + 1)]
  exact keeping_never_certain (Nat.pow_pos loss) h long

-- Orientation: a history whose best rises, then falls, in time is read as the latest-first
-- course `[true, false]`; it keeps with no margin. Read without the reversal it would not.
example : keptAlong 0 [false, true].reverse = true ∧ keptAlong 0 [false, true] = false := by
  decide

/-- **K4 for learner cohorts.** With positive gain and loss weights there is a first rising
size `k ≤ b + 1` (`PassingOn.first_rising_size`). At every size from `k` on, the kept share
of learner histories is bounded below at every horizon. At every size below `k`, the tie
included, it falls below every `1/M` from some horizon on. -/
theorem kept_by_cohort_size (a b h : Nat) (gain : 0 < a) (loss : 0 < b) :
    ∃ k, 0 < k ∧ k ≤ b + 1 ∧ ∀ n,
      (k ≤ n + 1 → ∀ G, T a b (n + 1) ^ G ≤
        riseWeight a b (n + 1) ^ (h + 1) * (learnerKeptShare a b (n + 1) G h).part) ∧
      (n + 1 < k → ∀ M, ∃ G₀, ∀ G, G₀ ≤ G →
        M * (learnerKeptShare a b (n + 1) G h).part < T a b (n + 1) ^ G) := by
  obtain ⟨k, pos, bound, first⟩ := first_rising_size a b gain
  refine ⟨k, pos, bound, fun n => ⟨fun above G => ?_, fun below M => ?_⟩⟩
  · have rise := ((first (n + 1)).trans (handoff_bias a b (n + 1)).2).mp above
    rw [learner_kept_mass, ← handoff_total a b (n + 1)]
    exact kept_floor_above rise h G
  · have notRise : ¬ b ^ (n + 1) < riseWeight a b (n + 1) := fun rise =>
      Nat.not_le_of_gt below (((first (n + 1)).trans (handoff_bias a b (n + 1)).2).mpr rise)
    obtain ⟨G₀, small⟩ :=
      lost_at_or_below_cutoff (Nat.le_of_not_lt notRise) (Nat.pow_pos loss) h M
    refine ⟨G₀, fun G later => ?_⟩
    rw [learner_kept_mass, ← handoff_total a b (n + 1)]
    exact small G later

/-! ## Joins with the endpoint laws -/

theorem kept_head (h : Nat) : ∀ w : List Bool, keptAlong h w = true → ones w ≤ h + zeros w
  | [], _ => Nat.zero_le _
  | _ :: _, kept => of_decide_eq_true (ListTests.and_left kept)

/-- Keeping with no margin implies ending at or above the start, so the kept weight is at most
the endpoint weight of `PassingOn.endMass` on the rising side. -/
theorem kept_le_ended (u d G : Nat) : keepMass u d 0 G ≤ endMass u d G false := by
  unfold keepMass endMass
  apply Typicality.total_le
  intro w
  show (if keptAlong 0 w then weight d u w else 0) ≤ (if endsToward false w then weight d u w else 0)
  cases hk : keptAlong 0 w
  · exact Nat.zero_le _
  · have e : endsToward false w = true :=
      decide_eq_true (Nat.le_trans (kept_head 0 w hk) (Nat.le_of_eq (Nat.zero_add _)))
    exact Nat.le_of_eq (by rw [e])

/-- Below the tie and with no margin, certain loss at odd horizons already follows from the
endpoint law `PassingOn.lost_generation_courses` through `kept_le_ended`: a corollary obtained
by an inequality, not an instance. K2 covers more than this corollary: the tie, every margin
and every horizon. -/
theorem lost_by_endpoint (u d M : Nat) (loss : u < d) :
    ∃ K, ∀ k ≥ K, M * keepMass u d 0 (2 * k + 1) < (u + d) ^ (2 * k + 1) := by
  obtain ⟨K, small⟩ := lost_generation_courses u d M loss
  exact ⟨K, fun k hk => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M (kept_le_ended u d _)) (small k hk)⟩

/-- **The tie.** With equal positive weights the endpoint share is exactly one half at every
odd horizon (`PassingOn.tied_across_generations`), while for every margin the kept share
tends to zero. Endpoint laws do not see keeping. -/
theorem tie_contrast (p : Nat) (pos : 0 < p) :
    (∀ k, 2 * endMass p p (2 * k + 1) false = (p + p) ^ (2 * k + 1)) ∧
    (∀ h M, ∃ G₀, ∀ G, G₀ ≤ G → M * keepMass p p h G < (p + p) ^ G) := by
  refine ⟨fun k => ?_, fun h M => lost_at_or_below_cutoff (Nat.le_refl p) pos h M⟩
  rw [tied_across_generations, ← mul_assoc_nat, Nat.mul_comm (2 * p), ← Nat.pow_succ,
    Naturals.two_mul p]

/-! ## At the unit tie: the first-passage law read the other way -/

theorem ones_map_not : ∀ w : List Bool, ones (w.map not) = zeros w
  | [] => rfl
  | true :: w => ones_map_not w
  | false :: w => congrArg (· + 1) (ones_map_not w)

theorem zeros_map_not : ∀ w : List Bool, zeros (w.map not) = ones w
  | [] => rfl
  | true :: w => congrArg (· + 1) (zeros_map_not w)
  | false :: w => zeros_map_not w

/-- **Keeping is not reaching the loss, with the steps swapped.** At unit weights,
`keptAlong h w` is the negation of `ConditionalWeights.fallsWithin 1 1 (h + 1)` read on `w`
with every step value swapped (a fall read as a zero): the line keeps the holding exactly when
its level, started `h + 1` above the loss, reaches it at no step. -/
theorem kept_iff_not_falls (h : Nat) : ∀ w : List Bool,
    keptAlong h w = !(ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not))
  | [] => by
    show true = !(decide (Typicality.ahead 1 [] + (h + 1) ≤ Typicality.behind 1 []))
    rw [decide_eq_false (fun le : Typicality.ahead 1 [] + (h + 1) ≤ Typicality.behind 1 [] =>
      Nat.not_succ_le_zero h (Nat.le_trans (Nat.le_add_left (h + 1) _) le))]
    rfl
  | s :: w => by
    show (decide (ones (s :: w) ≤ h + zeros (s :: w)) && keptAlong h w) =
      !(ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) ||
        decide (Typicality.ahead 1 ((s :: w).map not) + (h + 1) ≤
          Typicality.behind 1 ((s :: w).map not)))
    have step : decide (ones (s :: w) ≤ h + zeros (s :: w)) =
        !decide (Typicality.ahead 1 ((s :: w).map not) + (h + 1) ≤
          Typicality.behind 1 ((s :: w).map not)) := by
      unfold Typicality.ahead Typicality.behind
      rw [ones_map_not, zeros_map_not, Nat.one_mul, Nat.one_mul]
      by_cases le : ones (s :: w) ≤ h + zeros (s :: w)
      · rw [decide_eq_true le, decide_eq_false (show ¬ (zeros (s :: w) + (h + 1) ≤ ones (s :: w)) from
          Nat.not_le_of_gt (Nat.lt_succ_of_le
            (Nat.le_trans le (Nat.le_of_eq (Nat.add_comm h (zeros (s :: w)))))))]
        rfl
      · rw [decide_eq_false le, decide_eq_true (show zeros (s :: w) + (h + 1) ≤ ones (s :: w) from
          Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) (Nat.add_comm (zeros (s :: w)) h)))
            (Nat.lt_of_not_le le))]
        rfl
    rw [step, kept_iff_not_falls h w]
    cases ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) <;>
      cases decide (Typicality.ahead 1 ((s :: w).map not) + (h + 1) ≤
        Typicality.behind 1 ((s :: w).map not)) <;> rfl

theorem weight_unit : ∀ w : List Bool, weight 1 1 w = 1
  | [] => rfl
  | true :: w => (Nat.one_mul _).trans (weight_unit w)
  | false :: w => (Nat.one_mul _).trans (weight_unit w)

/-- Swapping every step value keeps every total over the courses of `G` steps. -/
theorem total_map_not : ∀ (G : Nat) (F : List Bool → Nat),
    total (Typicality.courses G) (fun w => F (w.map not)) = total (Typicality.courses G) F
  | 0, _ => rfl
  | G + 1, F => by
    show total (Typicality.extend (Typicality.courses G)) _ =
      total (Typicality.extend (Typicality.courses G)) _
    rw [Typicality.total_extend, Typicality.total_extend]
    exact (total_map_not G (fun v => F (false :: v) + F (true :: v))).trans
      (Typicality.total_congr (fun w => Nat.add_comm _ _) _)

/-- **At the unit tie, a floor at every finite horizon.** Through `kept_iff_not_falls`, the
landed exit bound `ConditionalWeights.fallsWithin_bound` (Kolmogorov's maximal inequality)
gives, with equal unit weights, `(h+1)²·2^G ≤ (h+1)²·keepMass 1 1 h G + G·2^G`: the kept share
is at least `1 − G/(h+1)²`. Beside `tie_contrast`: near one while `G` is small against
`(h+1)²`, and tending to zero as `G` grows (K2). -/
theorem kept_unit_floor (h G : Nat) :
    (h + 1) * (h + 1) * (1 + 1) ^ G ≤
      (h + 1) * (h + 1) * keepMass 1 1 h G + G * (1 + 1) ^ G := by
  have parts : ∀ w, keptWeight 1 1 h w +
      (if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then weight 1 1 w else 0) =
        weight 1 1 w := fun w => by
    unfold keptWeight
    rw [kept_iff_not_falls]
    cases ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not)
    · rfl
    · exact Nat.zero_add _
  have whole : keepMass 1 1 h G + total (Typicality.courses G) (fun w =>
      if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then weight 1 1 w else 0) =
        (1 + 1) ^ G := by
    unfold keepMass
    rw [← Typicality.total_add]
    exact (Typicality.total_congr parts _).trans (Typicality.total_weight 1 1 G)
  have lost : total (Typicality.courses G) (fun w =>
      if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then weight 1 1 w else 0) =
        mass (Typicality.courses G) (weight 1 1)
          (ConditionalWeights.fallsWithin 1 1 (h + 1)) := by
    have point : ∀ w,
        (if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then weight 1 1 w
          else 0) =
        (if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then
          weight 1 1 (w.map not) else 0) := fun w => by
      rw [weight_unit w, weight_unit (w.map not)]
    exact (Typicality.total_congr point _).trans
      ((total_map_not G (fun v =>
        if ConditionalWeights.fallsWithin 1 1 (h + 1) v = true then weight 1 1 v else 0)).trans
        (ConditionalWeights.mass_eq_total _ _ _).symm)
  have bound := Nat.le_trans (Nat.le_of_eq (congrArg (· * ((h + 1) * (h + 1))) lost))
    (ConditionalWeights.fallsWithin_bound 1 1 (h + 1) G)
  calc (h + 1) * (h + 1) * (1 + 1) ^ G
      = (h + 1) * (h + 1) * keepMass 1 1 h G + total (Typicality.courses G) (fun w =>
          if ConditionalWeights.fallsWithin 1 1 (h + 1) (w.map not) = true then weight 1 1 w
            else 0) * ((h + 1) * (h + 1)) := by
        rw [← whole, Nat.mul_add ((h + 1) * (h + 1)), Nat.mul_comm ((h + 1) * (h + 1)) (total _ _)]
    _ ≤ (h + 1) * (h + 1) * keepMass 1 1 h G + G * (1 + 1) ^ G :=
        Nat.add_le_add_left (Nat.le_trans bound (Nat.le_of_eq (congrArg (G * ·)
          ((congrArg (· * (1 + 1) ^ G) (Nat.one_mul 1)).trans (Nat.one_mul _))))) _

/-! ## Walls -/

/-- **The cutoff is needed for K2.** With rise weight `2` and fall weight `1` the kept share
with no margin never falls below one half (by K1), so the certain-loss conclusion fails. -/
theorem rising_keeps_wall :
    ¬ ∀ M, ∃ G₀, ∀ G, G₀ ≤ G → M * keepMass 2 1 0 G < (2 + 1) ^ G := by
  intro lost
  obtain ⟨G₀, small⟩ := lost 2
  have floor := kept_floor 2 1 0 G₀
  change 2 * (2 + 1) ^ G₀ ≤ 2 * keepMass 2 1 0 G₀ + 1 * (2 + 1) ^ G₀ at floor
  rw [Nat.one_mul, Naturals.two_mul ((2 + 1) ^ G₀)] at floor
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (small G₀ (Nat.le_refl _))
    (le_of_add_le_add_right _ floor))

/-- **Positive fall weight is needed for K2.** With both weights zero the whole is zero from
the first generation, and no share falls below it. -/
theorem no_weight_wall (h G : Nat) : ¬ (1 * keepMass 0 0 h (G + 1) < (0 + 0) ^ (G + 1)) :=
  fun lt => Nat.not_lt_zero (1 * keepMass 0 0 h (G + 1))
    (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.mul_zero ((0 + 0) ^ G))))

-- Small counts: with equal unit weights, 3 of the 8 three-step courses and 6 of the 16
-- four-step courses keep with no margin; a single heir with gain 1 and loss 2 keeps 5 of 27.
example : keepMass 1 1 0 3 = 3 ∧ keepMass 1 1 0 4 = 6 ∧ keepMass 3 1 0 3 = 45 ∧
    keepMass 1 2 0 3 = 5 ∧ keepMass 2 1 1 3 = 24 := by decide

example : learnerKeptShare 1 2 1 3 0 = ⟨5, 27⟩ := rfl

end KeptAllAlong
end Becoming
