import Becoming.ConditionalWeights

/-!
# Balanced ruin: a margin is spent in time while its mean is kept

`Becoming.ConditionalWeights` reads a level standing `m` above a need on the courses of
`Becoming.Typicality`, and bounds from above the share of courses on which it reaches the need
within `n` steps (`fallsWithin_bound`): at most `n·p·q / m²`. That a balanced level leaves every
margin in time it left unproved ("a balanced walk recurs; not proved here"). This module proves it,
for unit steps (each one raises the level by one, each zero lowers it by one), in counts, with no
real number, no division, no logarithm and no axiom.

* **Reflection, exact** (`reflection`). For every margin `m` and horizon `n`, the courses of `n`
  balanced steps on which the level never reaches the need, its start included (`never`), are
  exactly as many as the courses whose ones less zeros end in `(−m, m]` (`band m m`). The proof is
  by the earliest step: a course of `n + 1` steps is an earliest step followed by a course of `n`
  (`courses_succ_first`, from `ConditionalWeights.courses_add`), an earliest one carries the margin
  to `m + 1` and an earliest zero to `m − 1` (`fallsWithin_true`, `fallsWithin_false`, from
  `ConditionalWeights.fallsWithin_append`), and the bands follow (`band_true`, `band_false`,
  `mass_band_split`). It fails at unequal weights (`reflection_needs_equal_weights`).
* **The mean is kept** (`mean_kept`). The level stopped at the need (`standing`) adds up to `m·2ⁿ`
  over the courses of `n` steps, at every `n`.
* **Between two walls the level leaves in time** (`exit_band`). Standing `m` above a lower wall and
  `k` below an upper one, it stays strictly between them through `n` steps on a count that, times
  `n`, is at most `m·k·2ⁿ`; its share is at most `m·k / n`.
* **Ruin in time** (`ruin_in_time`, `ruin_eventually`). Once `n` exceeds `(2·r·m)²`, the courses
  never reaching the need number, times `r`, fewer than `2ⁿ`. A finite margin buys time of order
  `m²`, not safety. Proved by an upper wall at `2·r·m` above the level: a course never reaching the
  need stays between the walls (`exit_band`) or reaches the upper wall first, a count bounded by the same
  earliest-step identity that keeps the mean (`two_sides`, `topFirst`, `top_bound`). With the kept mean, the share still standing falls to zero
  while their total stays `m·2ⁿ`, so their mean level rises past `r·m` (`kept_by_few`). With
  `reflection`, the central band thins (`band_thins`): at `m = 1` the central binomial count, times
  `r`, falls below `2ⁿ` from `n > 4r²`.
* **The margin's worth under drift** (`drift_bound`). With the same unit steps weighted `p` and `q`,
  the courses reaching the need from `m` weigh, times `pᵐ`, at most `qᵐ·(p + q)ⁿ`: share at most
  `(q/p)ᵐ` at every horizon, for every `p` and `q`. Where `p > q` the margin buys safety exponential
  in `m`; under favourable weights ruin in time fails (`no_ruin_under_favour`: with weights `2` and
  `1`, at least half the weight never reaches the need from `1`, at every horizon). Under adverse
  weights the level is ruined in time too, which is not proved here.

**Classical sources.** The reflection principle (André 1887; Feller vol. 1, ch. III); the gambler's
ruin and its expected duration `m·k` (Feller vol. 1, ch. XIV), of which `exit_band` is the bound
Markov's inequality reads off, proved here by the earliest step without the duration itself; the
recurrence of the simple symmetric walk (Pólya 1921), of which `ruin_in_time` is the counting form
on a half-line; the bound `(q/p)ᵐ` is Ville's inequality for the martingale `(q/p)^level`. Here they
are stated over counts of courses.

What is not derived: the balanced walk with steps of unequal size (`+q` with weight `p`, `−p` with
weight `q`, as in `ConditionalWeights.fallsWithin_bound`) recurs too, but not by these proofs, and is
not proved here; neither is the sharp rate `m·√(2/(π n))` of the never-reaching share, nor that its
share tends to one where `p < q`, nor an event on the courses whose count is `topFirst`. That an
actual store or margin meets these premises (independent steps, balanced or favourable, of unit
size) is a recognition, not a theorem. No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace BalancedRuin

open Typicality ConditionalWeights

/-! ## Decisions -/

theorem dec_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
  bool_eq_of_iff (ListTests.decide_true_iff.trans (h.trans ListTests.decide_true_iff.symm))

theorem dec_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P && decide Q) = decide (P ∧ Q) :=
  bool_eq_of_iff (ListTests.and_true_iff.trans
    ((show (decide P = true ∧ decide Q = true) ↔ (P ∧ Q) from
      ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
        fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩).trans ListTests.decide_true_iff.symm))

theorem dec_not (P : Prop) [Decidable P] : (!decide P) = decide (¬ P) :=
  bool_eq_of_iff (not_decide_iff.trans ListTests.decide_true_iff.symm)

/-! ## Counting courses by their earliest step -/

/-- Every course weighs one where each step weighs one. -/
theorem weight_one : ∀ w : List Bool, weight 1 1 w = 1
  | [] => rfl
  | true :: w => (Nat.one_mul _).trans (weight_one w)
  | false :: w => (Nat.one_mul _).trans (weight_one w)

/-- **The courses of `n + 1` steps, by their earliest step**: each course of `n` steps after an
earliest one, then each after an earliest zero (a course lists its latest step first). -/
theorem courses_succ_first (n : Nat) :
    Typicality.courses (n + 1) =
      (Typicality.courses n).map (· ++ [true]) ++
        ((Typicality.courses n).map (· ++ [false]) ++ []) := by
  have h := courses_add 1 n
  rw [Nat.add_comm 1 n] at h
  exact h

/-- Masses under weightings equal at every entry are equal. -/
theorem mass_weight_congr {w w' : List Bool → Nat} (same : ∀ x, w x = w' x) (e : List Bool → Bool) :
    ∀ l : List (List Bool), mass l w e = mass l w' e
  | [] => rfl
  | x :: l => by
    show (if e x = true then w x else 0) + mass l w e = (if e x = true then w' x else 0) + mass l w' e
    rw [same x, mass_weight_congr same e l]

/-- **A count over the courses of `n + 1` steps is the count after an earliest one with the count
after an earliest zero.** -/
theorem mass_first (n : Nat) (E : List Bool → Bool) :
    mass (Typicality.courses (n + 1)) (weight 1 1) E =
      mass (Typicality.courses n) (weight 1 1) (fun v => E (v ++ [true])) +
        mass (Typicality.courses n) (weight 1 1) (fun v => E (v ++ [false])) := by
  rw [courses_succ_first, mass_append, mass_append, mass_map, mass_map]
  rw [mass_weight_congr (fun v => (weight_one (v ++ [true])).trans (weight_one v).symm),
    mass_weight_congr (fun v => (weight_one (v ++ [false])).trans (weight_one v).symm)]
  exact congrArg (_ + ·) (Nat.add_zero _)

/-! ## The level and the band -/

/-- **The level never reaches the need**: a level standing `m` above a need, raised one by each one
and lowered one by each zero, stays above it at every step of the course, its start included
(`ConditionalWeights.fallsWithin` at `p = q = 1`, negated). -/
def never (m : Nat) (w : List Bool) : Bool := !fallsWithin 1 1 m w

/-- **The course ends in the band `(−a, b]`**: its ones less its zeros, the level's change over the
course, is above `−a` and at most `b`; stated without subtraction as `y < x + a` and `x ≤ y + b`
with `x = ahead 1 w`, the ones, and `y = behind 1 w`, the zeros. -/
def band (a b : Nat) (w : List Bool) : Bool :=
  decide (behind 1 w < ahead 1 w + a) && decide (ahead 1 w ≤ behind 1 w + b)

/-- The course ends in `(b, b + 2]`. -/
def top (b : Nat) (w : List Bool) : Bool :=
  decide (behind 1 w + b < ahead 1 w) && decide (ahead 1 w ≤ behind 1 w + (b + 2))

theorem ahead_true (v : List Bool) : ahead 1 (v ++ [true]) = ahead 1 v + 1 := by
  show 1 * ones (v ++ [true]) = 1 * ones v + 1
  rw [ones_append]
  exact Nat.mul_add 1 (ones v) (0 + 1)

theorem behind_true (v : List Bool) : behind 1 (v ++ [true]) = behind 1 v := by
  show 1 * zeros (v ++ [true]) = 1 * zeros v
  rw [zeros_append]
  rfl

theorem ahead_false (v : List Bool) : ahead 1 (v ++ [false]) = ahead 1 v := by
  show 1 * ones (v ++ [false]) = 1 * ones v
  rw [ones_append]
  rfl

theorem behind_false (v : List Bool) : behind 1 (v ++ [false]) = behind 1 v + 1 := by
  show 1 * zeros (v ++ [false]) = 1 * zeros v + 1
  rw [zeros_append]
  exact Nat.mul_add 1 (zeros v) (0 + 1)

theorem lt_of_not_le' {a b : Nat} (h : ¬ a ≤ b) : b < a :=
  match Nat.lt_or_ge b a with
  | .inl lt => lt
  | .inr ge => absurd ge h

theorem fallsWithin_zero (p q : Nat) : ∀ w : List Bool, fallsWithin p q 0 w = true
  | [] => decide_eq_true (Nat.le_refl 0)
  | _ :: w => ListTests.or_left _ (fallsWithin_zero p q w)

/-- An earliest one raises the margin by one. -/
theorem fallsWithin_true (k : Nat) (v : List Bool) :
    fallsWithin 1 1 (k + 1) (v ++ [true]) = fallsWithin 1 1 (k + 2) v := by
  rw [fallsWithin_append 1 1 (k + 1) (k + 2) (u := [true]) rfl v]
  have h0 : fallsWithin 1 1 (k + 1) [true] = false := by
    show (decide (1 * 0 + (k + 1) ≤ 1 * 0) || decide (1 * (0 + 1) + (k + 1) ≤ 1 * 0)) = false
    rw [decide_eq_false (show ¬ (1 * 0 + (k + 1) ≤ 1 * 0) from fun h => Nat.not_succ_le_zero _ h),
      decide_eq_false (show ¬ (1 * (0 + 1) + (k + 1) ≤ 1 * 0) from fun h => Nat.not_succ_le_zero _ h)]
    rfl
  rw [h0]
  rfl

/-- An earliest zero lowers the margin by one. -/
theorem fallsWithin_false (k : Nat) (v : List Bool) :
    fallsWithin 1 1 (k + 1) (v ++ [false]) = fallsWithin 1 1 k v := by
  rw [fallsWithin_append 1 1 (k + 1) k (u := [false]) rfl v]
  cases k with
  | zero => rw [fallsWithin_zero]; cases fallsWithin 1 1 (0 + 1) [false] <;> rfl
  | succ j =>
    have h0 : fallsWithin 1 1 (j + 1 + 1) [false] = false := by
      show (decide (1 * 0 + (j + 1 + 1) ≤ 1 * 0) || decide (1 * 0 + (j + 1 + 1) ≤ 1 * (0 + 1))) = false
      rw [decide_eq_false (show ¬ (1 * 0 + (j + 1 + 1) ≤ 1 * 0) from fun h => Nat.not_succ_le_zero _ h),
        decide_eq_false (show ¬ (1 * 0 + (j + 1 + 1) ≤ 1 * (0 + 1)) from
          fun h => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))]
      rfl
    rw [h0]
    rfl

theorem band_true (a b : Nat) (v : List Bool) : band a (b + 1) (v ++ [true]) = band (a + 1) b v := by
  unfold band
  rw [ahead_true, behind_true, Nat.add_assoc (ahead 1 v) 1 a, Nat.add_comm 1 a]
  exact congrArg (decide _ && ·) (dec_iff ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩)

theorem band_false (a b : Nat) (v : List Bool) : band (a + 1) b (v ++ [false]) = band a (b + 1) v := by
  unfold band
  rw [ahead_false, behind_false, Nat.add_assoc (behind 1 v) 1 b, Nat.add_comm 1 b]
  exact congrArg (· && decide _) (dec_iff ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩)

theorem never_zero (w : List Bool) : never 0 w = false := by
  unfold never
  rw [fallsWithin_zero]
  rfl

theorem band_zero (w : List Bool) : band 0 0 w = false := by
  unfold band
  rw [dec_and]
  exact decide_eq_false (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.1 h.2))

theorem never_start (k : Nat) : never (k + 1) [] = true :=
  congrArg (!·) (decide_eq_false (show ¬ (1 * 0 + (k + 1) ≤ 1 * 0) from
    fun h => Nat.not_succ_le_zero _ h))

theorem band_start (k : Nat) : band (k + 1) (k + 1) [] = true := by
  unfold band
  rw [dec_and]
  exact decide_eq_true ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.zero_le _⟩

/-- The band `(−a, b + 2]` is the band `(−a, b]` with the courses ending in `(b, b + 2]`. -/
theorem mass_band_split (a b n : Nat) :
    mass (Typicality.courses n) (weight 1 1) (band a (b + 2)) =
      mass (Typicality.courses n) (weight 1 1) (band a b) +
        mass (Typicality.courses n) (weight 1 1) (top b) := by
  rw [mass_split (band a b) (weight 1 1) (band a (b + 2)) (Typicality.courses n)]
  refine congr (congrArg (· + ·) (mass_congr (fun w => ?_) _)) (mass_congr (fun w => ?_) _)
  · have same : (band a (b + 2) w && band a b w) = band a b w := by
      unfold band
      rw [dec_and, dec_and, dec_and]
      exact dec_iff ⟨fun h => h.2,
        fun h => ⟨⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left (Nat.le_add_right b 2) _)⟩, h⟩⟩
    rw [same]
  · have same : (band a (b + 2) w && !band a b w) = top b w := by
      unfold band top
      rw [dec_and, dec_and, dec_and, dec_not, dec_and]
      exact dec_iff ⟨fun h => ⟨lt_of_not_le' fun le => h.2 ⟨h.1.1, le⟩, h.1.2⟩,
        fun h => ⟨⟨Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ b) h.1)
            (Nat.le_add_right _ a), h.2⟩,
          fun both => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.1 both.2)⟩⟩
    rw [same]

/-- **The reflection principle, in counts.** For every margin `m` and horizon `n`, the courses of
`n` balanced steps (each one raising the level by one, each zero lowering it by one, every course
counted once) on which a level standing `m` above a need never reaches it, at any step, its start
included, are exactly as many as the courses whose ones less zeros end in `(−m, m]`. No premise:
at `m = 0` both sides are zero, since the level stands at the need at the start.

It is proved by the earliest step: an earliest one moves the margin from `m` to `m + 1` and the band
from `(−m, m]` to `(−m−1, m−1]`, an earliest zero to `m − 1` and `(−m+1, m+1]`, and the two bands
differ from the two bands of the induction by the same courses, those ending in `(m − 1, m + 1]`.
No symmetry of the weights is used beyond each step weighing one. It sharpens
`ConditionalWeights.fallsWithin_bound` at `p = q = 1` from a bound to an exact count. -/
theorem reflection : ∀ n m : Nat,
    mass (Typicality.courses n) (weight 1 1) (never m) =
      mass (Typicality.courses n) (weight 1 1) (band m m)
  | n, 0 =>
    (mass_congr (e' := fun _ => false) (w' := weight 1 1) (fun w => by rw [never_zero]) _).trans
      ((mass_none _ _).trans
        ((mass_none _ _).symm.trans (mass_congr (fun w => by rw [band_zero]) _)))
  | 0, k + 1 => by
    show (if never (k + 1) [] = true then weight 1 1 [] else 0) + 0 =
      (if band (k + 1) (k + 1) [] = true then weight 1 1 [] else 0) + 0
    rw [never_start, band_start]
  | n + 1, k + 1 => by
    have n1 : mass (Typicality.courses n) (weight 1 1) (fun v => never (k + 1) (v ++ [true])) =
        mass (Typicality.courses n) (weight 1 1) (never (k + 2)) :=
      mass_congr (fun v => by unfold never; rw [fallsWithin_true]) _
    have n0 : mass (Typicality.courses n) (weight 1 1) (fun v => never (k + 1) (v ++ [false])) =
        mass (Typicality.courses n) (weight 1 1) (never k) :=
      mass_congr (fun v => by unfold never; rw [fallsWithin_false]) _
    have b1 : mass (Typicality.courses n) (weight 1 1) (fun v => band (k + 1) (k + 1) (v ++ [true])) =
        mass (Typicality.courses n) (weight 1 1) (band (k + 2) k) :=
      mass_congr (fun v => by rw [band_true]) _
    have b0 : mass (Typicality.courses n) (weight 1 1) (fun v => band (k + 1) (k + 1) (v ++ [false])) =
        mass (Typicality.courses n) (weight 1 1) (band k (k + 2)) :=
      mass_congr (fun v => by rw [band_false]) _
    rw [mass_first, mass_first, n1, n0, b1, b0, reflection n (k + 2), reflection n k,
      mass_band_split (k + 2) k n, mass_band_split k k n]
    exact (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) (Nat.add_comm _ _))

/-! ## Shared steps -/

/-- Masses of the events an earliest step carries to `F` and `G`. -/
theorem mass_first_step {E F G : List Bool → Bool} (n : Nat)
    (ht : ∀ v, E (v ++ [true]) = F v) (hf : ∀ v, E (v ++ [false]) = G v) :
    mass (Typicality.courses (n + 1)) (weight 1 1) E =
      mass (Typicality.courses n) (weight 1 1) F + mass (Typicality.courses n) (weight 1 1) G := by
  rw [mass_first]
  exact congr (congrArg (· + ·) (mass_congr (fun v => by rw [ht v]) _))
    (mass_congr (fun v => by rw [hf v]) _)

theorem never_true (k : Nat) (v : List Bool) : never (k + 1) (v ++ [true]) = never (k + 2) v := by
  unfold never; rw [fallsWithin_true]

theorem never_false (k : Nat) (v : List Bool) : never (k + 1) (v ++ [false]) = never k v := by
  unfold never; rw [fallsWithin_false]

theorem mass_zero_of {E : List Bool → Bool} (none : ∀ w, E w = false) (n : Nat) :
    mass (Typicality.courses n) (weight 1 1) E = 0 :=
  (mass_congr (e' := fun _ => false) (w' := weight 1 1) (fun w => by rw [none w]) _).trans
    (mass_none _ _)

/-- The courses of `n` steps number `2 ^ n`. -/
theorem count_all (n : Nat) : mass (Typicality.courses n) (weight 1 1) (fun _ => true) = 2 ^ n :=
  whole_typical 1 1 n

/-- No event takes more than the `2 ^ n` courses. -/
theorem count_le (n : Nat) (E : List Bool → Bool) : mass (Typicality.courses n) (weight 1 1) E ≤ 2 ^ n :=
  Nat.le_trans (mass_mono (weight 1 1) (fun _ _ _ => rfl)) (Nat.le_of_eq (count_all n))

/-- The never-reaching count, step by step: from `m + 1`, an earliest one leaves `m + 2` and an
earliest zero `m`. -/
theorem never_step (n k : Nat) :
    mass (Typicality.courses (n + 1)) (weight 1 1) (never (k + 1)) =
      mass (Typicality.courses n) (weight 1 1) (never (k + 2)) +
        mass (Typicality.courses n) (weight 1 1) (never k) :=
  mass_first_step n (never_true k) (never_false k)

theorem two_sides (a T : Nat) : (a + 2) * T + a * T = (a + 1) * (T * 2) := by
  rw [Nat.mul_comm T 2, Naturals.two_mul, Nat.mul_add, add_mul_split (a + 1) 1 T, Nat.one_mul,
    Nat.add_assoc, add_mul_split a 1 T, Nat.one_mul, Nat.add_comm T (a * T)]

/-! ## The mean is kept -/

/-- **The level stopped at the need**: `0` on a course on which the level reaches the need at some
step, and otherwise the level at the horizon, `m` with the ones less the zeros. -/
def standing (m : Nat) (w : List Bool) : Nat :=
  if fallsWithin 1 1 m w = true then 0 else m + ahead 1 w - behind 1 w

theorem standing_true (k : Nat) (v : List Bool) :
    standing (k + 1) (v ++ [true]) = standing (k + 2) v := by
  unfold standing
  rw [fallsWithin_true, ahead_true, behind_true,
    show k + 1 + (ahead 1 v + 1) = k + 2 + ahead 1 v from Nat.add_right_comm (k + 1) (ahead 1 v) 1]

theorem standing_false (k : Nat) (v : List Bool) :
    standing (k + 1) (v ++ [false]) = standing k v := by
  unfold standing
  rw [fallsWithin_false, ahead_false, behind_false,
    show k + 1 + ahead 1 v = k + ahead 1 v + 1 from Nat.succ_add k (ahead 1 v),
    Naturals.succ_sub_succ]

theorem standing_zero (w : List Bool) : standing 0 w = 0 := by
  unfold standing
  rw [fallsWithin_zero]
  rfl

theorem total_append (f : List Bool → Nat) :
    ∀ l l' : List (List Bool), total (l ++ l') f = total l f + total l' f
  | [], _ => (Nat.zero_add _).symm
  | x :: l, l' => (congrArg (f x + ·) (total_append f l l')).trans (Nat.add_assoc _ _ _).symm

theorem total_map (g : List Bool → List Bool) (f : List Bool → Nat) :
    ∀ l : List (List Bool), total (l.map g) f = total l (fun x => f (g x))
  | [] => rfl
  | x :: l => congrArg (f (g x) + ·) (total_map g f l)

theorem total_zero : ∀ l : List (List Bool), total l (fun _ => 0) = 0
  | [] => rfl
  | _ :: l => (Nat.zero_add _).trans (total_zero l)

/-- A total over the courses of `n + 1` steps, by the earliest step. -/
theorem total_first (n : Nat) (f : List Bool → Nat) :
    total (Typicality.courses (n + 1)) f =
      total (Typicality.courses n) (fun v => f (v ++ [true])) +
        total (Typicality.courses n) (fun v => f (v ++ [false])) := by
  rw [courses_succ_first, total_append, total_append, total_map, total_map]
  exact congrArg (_ + ·) (Nat.add_zero _)

/-- **The mean is kept.** Over the courses of `n` balanced steps, the level stopped at the need
(`standing`) adds up to `m · 2 ^ n`, at every horizon `n`: its mean over the courses stays the
margin `m`. No premise. Read with `ruin_in_time`, the mean is carried by fewer and fewer courses,
standing higher and higher (`kept_by_few`). It is the counting form of optional stopping for the
balanced walk, proved by the earliest step as `reflection` is. -/
theorem mean_kept : ∀ n m : Nat, total (Typicality.courses n) (standing m) = m * 2 ^ n
  | n, 0 => ((Typicality.total_congr standing_zero _).trans (total_zero _)).trans (Nat.zero_mul _).symm
  | 0, k + 1 => by
    show standing (k + 1) [] + 0 = (k + 1) * 1
    have start : fallsWithin 1 1 (k + 1) [] = false := ListTests.not_true_iff.mp (never_start k)
    unfold standing
    rw [start]
    exact (Nat.mul_one (k + 1)).symm
  | n + 1, k + 1 => by
    rw [total_first, Typicality.total_congr (standing_true k), Typicality.total_congr (standing_false k),
      mean_kept n (k + 2), mean_kept n k]
    exact two_sides k (2 ^ n)

/-! ## Between two walls -/

/-- A course with each step turned over: each one a zero and each zero a one. -/
def flip (w : List Bool) : List Bool := w.map (!·)

theorem flip_append (b : Bool) : ∀ v : List Bool, flip (v ++ [b]) = flip v ++ [!b]
  | [] => rfl
  | c :: v => congrArg ((!c) :: ·) (flip_append b v)

/-- **The level stays strictly between two walls**: standing `m` above the lower wall and `k` below
the upper one, it reaches neither at any step, its start included. Reaching the upper wall is the
turned-over course reaching a need `k` below (`flip`). -/
def inside (m k : Nat) (w : List Bool) : Bool := never m w && never k (flip w)

theorem inside_true (a c : Nat) (v : List Bool) :
    inside (a + 1) (c + 1) (v ++ [true]) = inside (a + 2) c v := by
  unfold inside
  rw [never_true, show flip (v ++ [true]) = flip v ++ [false] from flip_append true v, never_false]

theorem inside_false (a c : Nat) (v : List Bool) :
    inside (a + 1) (c + 1) (v ++ [false]) = inside a (c + 2) v := by
  unfold inside
  rw [never_false, show flip (v ++ [false]) = flip v ++ [true] from flip_append false v, never_true]

theorem inside_left (k : Nat) (w : List Bool) : inside 0 k w = false := by
  unfold inside; rw [never_zero]; rfl

theorem inside_right (m : Nat) (w : List Bool) : inside m 0 w = false := by
  unfold inside; rw [never_zero]; cases never m w <;> rfl

theorem inside_step (n a c : Nat) :
    mass (Typicality.courses (n + 1)) (weight 1 1) (inside (a + 1) (c + 1)) =
      mass (Typicality.courses n) (weight 1 1) (inside (a + 2) c) +
        mass (Typicality.courses n) (weight 1 1) (inside a (c + 2)) :=
  mass_first_step n (inside_true a c) (inside_false a c)

theorem poly (a c : Nat) : (a + 2) * c + a * (c + 2) + 2 = 2 * ((a + 1) * (c + 1)) := by
  rw [add_mul_split a 2 c, Nat.mul_add a c 2, Nat.mul_comm a 2, Nat.mul_add (a + 1) c 1,
    Nat.mul_one (a + 1), add_mul_split a 1 c, Nat.one_mul c, Nat.mul_add 2 (a * c + c) (a + 1),
    Nat.mul_add 2 (a * c) c, Naturals.two_mul (a * c), Nat.mul_add 2 a 1,
    ← Nat.add_assoc (a * c + 2 * c) (a * c) (2 * a), Nat.add_right_comm (a * c) (2 * c) (a * c),
    ← Nat.add_assoc (a * c + a * c + 2 * c) (2 * a) (2 * 1), Nat.mul_one 2]

/-- **A level between two walls leaves in time.** Under balanced steps, a level standing `m` above a
lower wall and `k` below an upper one stays strictly between them through `n` steps on a count of
courses that, times `n`, is at most `m · k · 2 ^ n`: its share is at most `m · k / n`, which falls
to zero as the horizon grows. No premise. Read as a store between empty and full (the candidate's
two-sided band), it is emptied or filled in time. It is the bound Markov's inequality reads off the
expected exit time `m · k` of the balanced walk (that expectation is not itself proved here), proved
by the earliest step through the identity `(m + 1)(k − 1) + (m − 1)(k + 1) + 2 = 2mk`. At unit steps
of equal weight it bounds from below the leaving of a two-walled band; the one-sided lower side,
against `ConditionalWeights.fallsWithin_bound`, is `ruin_in_time`, derived from it. -/
theorem exit_band : ∀ n m k : Nat,
    n * mass (Typicality.courses n) (weight 1 1) (inside m k) ≤ m * k * 2 ^ n
  | n, 0, k => by
    rw [mass_zero_of (inside_left k) n, Nat.mul_zero]; exact Nat.zero_le _
  | n, m + 1, 0 => by
    rw [mass_zero_of (inside_right (m + 1)) n, Nat.mul_zero]; exact Nat.zero_le _
  | 0, _ + 1, _ + 1 => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | n + 1, a + 1, c + 1 => by
    have whole := count_le (n + 1) (inside (a + 1) (c + 1))
    rw [inside_step] at whole
    rw [inside_step, Nat.succ_mul, Nat.mul_add]
    have h1 := exit_band n (a + 2) c
    have h2 := exit_band n a (c + 2)
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) whole) (Nat.le_of_eq ?_)
    show (a + 2) * c * 2 ^ n + a * (c + 2) * 2 ^ n + 2 ^ n * 2 = (a + 1) * (c + 1) * (2 ^ n * 2)
    rw [← add_mul_split, Nat.mul_comm (2 ^ n) 2, ← add_mul_split, poly, mul_assoc_nat 2 _ (2 ^ n),
      Nat.mul_comm 2 ((a + 1) * (c + 1) * 2 ^ n), mul_assoc_nat ((a + 1) * (c + 1)) (2 ^ n) 2,
      Nat.mul_comm (2 ^ n) 2]

/-! ## Ruin in time -/

/-- An auxiliary count, by the earliest-step recursion that the courses reaching the upper wall
before the lower would follow; it is used only to bound `never` (`never_le`, `top_bound`) and is not
identified here with an event on the courses. -/
def topFirst : Nat → Nat → Nat → Nat
  | 0, m, k => match m, k with
    | 0, _ => 0
    | _ + 1, 0 => 1
    | _ + 1, _ + 1 => 0
  | n + 1, m, k => match m, k with
    | 0, _ => 0
    | _ + 1, 0 => 2 ^ (n + 1)
    | m + 1, k + 1 => topFirst n (m + 2) k + topFirst n m (k + 2)

theorem topFirst_bottom (n k : Nat) : topFirst n 0 k = 0 := by cases n <;> rfl

theorem topFirst_top (n m : Nat) : topFirst n (m + 1) 0 = 2 ^ n := by cases n <;> rfl

theorem topFirst_step (n a c : Nat) :
    topFirst (n + 1) (a + 1) (c + 1) = topFirst n (a + 2) c + topFirst n a (c + 2) := rfl

/-- A course that never reaches the lower wall stays between the walls or reaches the upper first. -/
theorem never_le : ∀ n m k : Nat,
    mass (Typicality.courses n) (weight 1 1) (never m) ≤
      mass (Typicality.courses n) (weight 1 1) (inside m k) + topFirst n m k
  | n, 0, _ => by rw [mass_zero_of never_zero n]; exact Nat.zero_le _
  | n, m + 1, 0 => by
    rw [topFirst_top]
    exact Nat.le_trans (count_le n _) (Nat.le_add_left _ _)
  | 0, a + 1, c + 1 => by
    show (if never (a + 1) [] = true then weight 1 1 [] else 0) + 0 ≤
      (if inside (a + 1) (c + 1) [] = true then weight 1 1 [] else 0) + 0 + 0
    have start : inside (a + 1) (c + 1) [] = true := by
      show (never (a + 1) [] && never (c + 1) []) = true
      rw [never_start, never_start]; rfl
    rw [start]
    exact Nat.le_trans (Nat.add_le_add_right (entry_test_le _ _) 0) (Nat.le_refl _)
  | n + 1, a + 1, c + 1 => by
    rw [never_step, inside_step, topFirst_step]
    refine Nat.le_trans (Nat.add_le_add (never_le n (a + 2) c) (never_le n a (c + 2))) (Nat.le_of_eq ?_)
    exact Nat.add_add_add_comm _ _ _ _

/-- The courses reaching the upper wall first, times the distance between the walls, are at most
`m · 2 ^ n`: the mean `m` cannot carry more of them to the height `m + k`. -/
theorem top_bound : ∀ n m k : Nat, (m + k) * topFirst n m k ≤ m * 2 ^ n
  | n, 0, k => by rw [topFirst_bottom, Nat.mul_zero]; exact Nat.zero_le _
  | n, m + 1, 0 => by rw [topFirst_top]; exact Nat.le_refl _
  | 0, a + 1, c + 1 => by
    show (a + 1 + (c + 1)) * 0 ≤ (a + 1) * 2 ^ 0; rw [Nat.mul_zero]; exact Nat.zero_le _
  | n + 1, a + 1, c + 1 => by
    rw [topFirst_step]
    show (a + 1 + (c + 1)) * (topFirst n (a + 2) c + topFirst n a (c + 2)) ≤ (a + 1) * (2 ^ n * 2)
    rw [Nat.mul_add,
      show a + 1 + (c + 1) = a + 2 + c from Nat.add_right_comm (a + 1) c 1]
    have h2 := top_bound n a (c + 2)
    rw [show a + (c + 2) = a + 2 + c from
      ((Nat.add_assoc a 2 c).trans (congrArg (a + ·) (Nat.add_comm 2 c))).symm] at h2
    exact Nat.le_trans (Nat.add_le_add (top_bound n (a + 2) c) h2) (Nat.le_of_eq (two_sides a (2 ^ n)))

/-- **A balanced level is ruined in time.** For every margin `m` and every `r`, once the horizon
`n` exceeds `(2·r·m)²`, the courses of `n` balanced steps on which a level standing `m` above a need
never reaches it number, times `r`, fewer than `2 ^ n`: their share is below `1 / r`. So the share
never reaching the need tends to zero, and a finite margin is spent in time, at a horizon of order
`m²` for each fixed `r`. Beyond `n > (2rm)²`, the steps are balanced (each one and each zero weighs
one). Under favourable weights it fails (`no_ruin_under_favour`); under adverse weights it holds
too, which is not proved here.

The proof puts an upper wall `2·r·m` above the level: a course never reaching the need either stays
between the walls (`never_le`), on a share at most `m · 2rm / n` (`exit_band`), or reaches the upper
wall first, on a share at most `m / (m + 2rm) < 1 / (2r)` (`top_bound`). At unit steps of equal
weight it is the lower side that `ConditionalWeights.fallsWithin_bound` lacks; the record's general
balanced case (steps `+q` and `−p`, weighted `p` and `q`) is still not proved. -/
theorem ruin_in_time (r m n : Nat) (late : (2 * r * m) * (2 * r * m) < n) :
    r * mass (Typicality.courses n) (weight 1 1) (never m) < 2 ^ n := by
  cases m with
  | zero => rw [mass_zero_of never_zero n, Nat.mul_zero]; exact Naturals.two_pow_pos n
  | succ a =>
    have pos : 0 < 2 ^ n := Naturals.two_pow_pos n
    -- the share between the walls
    have between : 2 * r * mass (Typicality.courses n) (weight 1 1) (inside (a + 1) (2 * r * (a + 1))) <
        2 ^ n := by
      have hb := exit_band n (a + 1) (2 * r * (a + 1))
      have scaled := Nat.mul_le_mul_left (2 * r) hb
      rw [mul_turn (2 * r) n, ← mul_assoc_nat (2 * r) ((a + 1) * (2 * r * (a + 1))) (2 ^ n),
        ← mul_assoc_nat (2 * r) (a + 1) (2 * r * (a + 1))] at scaled
      exact Naturals.lt_of_mul_lt_mul_left
        (Nat.lt_of_le_of_lt scaled (Nat.mul_lt_mul_of_pos_right late pos))
    -- the share reaching the upper wall first
    have above : 2 * r * topFirst n (a + 1) (2 * r * (a + 1)) ≤ 2 ^ n := by
      have ht := top_bound n (a + 1) (2 * r * (a + 1))
      rw [show a + 1 + 2 * r * (a + 1) = (1 + 2 * r) * (a + 1) from
          (congrArg (· + 2 * r * (a + 1)) (Nat.one_mul (a + 1)).symm).trans
            (add_mul_split 1 (2 * r) (a + 1)).symm,
        Nat.mul_comm (1 + 2 * r) (a + 1), mul_assoc_nat] at ht
      have cancelled := Nat.le_of_mul_le_mul_left ht (Nat.succ_pos a)
      rw [add_mul_split, Nat.one_mul] at cancelled
      exact Nat.le_trans (Nat.le_add_left _ _) cancelled
    have split := Nat.mul_le_mul_left (2 * r) (never_le n (a + 1) (2 * r * (a + 1)))
    rw [Nat.mul_add] at split
    have twice : 2 * (r * mass (Typicality.courses n) (weight 1 1) (never (a + 1))) < 2 * 2 ^ n := by
      rw [← mul_assoc_nat, Naturals.two_mul (2 ^ n)]
      exact Nat.lt_of_le_of_lt split (Nat.lt_of_lt_of_le (Nat.add_lt_add_right between _)
        (Nat.add_le_add_left above _))
    exact Naturals.lt_of_mul_lt_mul_left twice

/-- **Ruin in time, as a limit**: for every margin `m` and every `r` there is a horizon from which
on the share of the courses never reaching the need stays below `1 / r`; `(2·r·m)² + 1` is one. -/
theorem ruin_eventually (r m : Nat) : ∃ N, ∀ n, N ≤ n →
    r * mass (Typicality.courses n) (weight 1 1) (never m) < 2 ^ n :=
  ⟨(2 * r * m) * (2 * r * m) + 1, fun _ late => ruin_in_time r m _ late⟩

/-- **The central band thins** (`reflection` with `ruin_in_time`): the courses whose ones less zeros
end in `(−m, m]` number, times `r`, fewer than `2 ^ n` once `n` exceeds `(2·r·m)²`. At `m = 1` this
is the count of the courses with as many ones as zeros, or one more: the central binomial term,
times `r`, is below `2 ^ n` from `n > 4r²` on. Here it is derived from ruin, where the candidate
derived ruin from it. -/
theorem band_thins (r m n : Nat) (late : (2 * r * m) * (2 * r * m) < n) :
    r * mass (Typicality.courses n) (weight 1 1) (band m m) < 2 ^ n :=
  reflection n m ▸ ruin_in_time r m n late

/-- **The mean is kept by fewer and higher courses.** Once `n` exceeds `(2·r·m)²`, the levels of the
courses still standing add up to `m · 2 ^ n` (`mean_kept`), while those courses number fewer than
`2 ^ n / r`: their levels add up to more than `r · m` times their number, so, where any stand,
their mean level exceeds `r · m`. -/
theorem kept_by_few (r m n : Nat) (pos : 0 < m) (late : (2 * r * m) * (2 * r * m) < n) :
    m * (r * mass (Typicality.courses n) (weight 1 1) (never m)) <
      total (Typicality.courses n) (standing m) :=
  (mean_kept n m).symm ▸ Naturals.mul_lt_mul_of_pos pos (ruin_in_time r m n late)

/-! ## The margin's worth under drift -/

theorem weight_true (p q : Nat) (v : List Bool) : weight p q (v ++ [true]) = p * weight p q v :=
  (weight_append p q [true] v).trans ((congrArg (weight p q v * ·) (Nat.mul_one p)).trans
    (Nat.mul_comm _ _))

theorem weight_false (p q : Nat) (v : List Bool) : weight p q (v ++ [false]) = q * weight p q v :=
  (weight_append p q [false] v).trans ((congrArg (weight p q v * ·) (Nat.mul_one q)).trans
    (Nat.mul_comm _ _))

/-- A weighted mass over the courses of `n + 1` steps, by the earliest step: `p` times the mass
after an earliest one with `q` times the mass after an earliest zero. -/
theorem mass_first_weighted (p q n : Nat) (E : List Bool → Bool) :
    mass (Typicality.courses (n + 1)) (weight p q) E =
      p * mass (Typicality.courses n) (weight p q) (fun v => E (v ++ [true])) +
        q * mass (Typicality.courses n) (weight p q) (fun v => E (v ++ [false])) := by
  rw [courses_succ_first, mass_append, mass_append, mass_map, mass_map,
    mass_weight_congr (weight_true p q), mass_weight_congr (weight_false p q),
    mass_mul_left, mass_mul_left]
  rfl

/-- **The margin's worth by drift** (the gambler's ruin bound, in counts). Under the same unit
steps, a one raising the level and a zero lowering it, but weighted `p` and `q`, the courses of `n`
steps on which a level standing `m` above a need reaches it at some step weigh, times `p ^ m`, at
most `q ^ m · (p + q) ^ n`: their share is at most `(q / p) ^ m` at every horizon. No premise on the
weights. Where `p > q` the margin buys safety exponentially in `m`, at every horizon; where
`p = q` the bound is void; at `p = q = 1`, `ruin_in_time` holds instead. It is the counting form of Ville's bound
for the martingale `(q / p) ^ level`, proved by the earliest step. -/
theorem drift_bound (p q : Nat) : ∀ n m : Nat,
    p ^ m * mass (Typicality.courses n) (weight p q) (fallsWithin 1 1 m) ≤ q ^ m * (p + q) ^ n
  | n, 0 => by
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul, ← whole_typical p q n]
    exact mass_mono (weight p q) (fun _ _ _ => rfl)
  | 0, k + 1 => by
    show p ^ (k + 1) * ((if fallsWithin 1 1 (k + 1) [] = true then weight p q [] else 0) + 0) ≤ _
    rw [ListTests.not_true_iff.mp (never_start k)]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_zero _)) (Nat.zero_le _)
  | n + 1, k + 1 => by
    have t1 : mass (Typicality.courses n) (weight p q) (fun v => fallsWithin 1 1 (k + 1) (v ++ [true])) =
        mass (Typicality.courses n) (weight p q) (fallsWithin 1 1 (k + 2)) :=
      mass_congr (fun v => by rw [fallsWithin_true]) _
    have t0 : mass (Typicality.courses n) (weight p q) (fun v => fallsWithin 1 1 (k + 1) (v ++ [false])) =
        mass (Typicality.courses n) (weight p q) (fallsWithin 1 1 k) :=
      mass_congr (fun v => by rw [fallsWithin_false]) _
    rw [mass_first_weighted, t1, t0]
    have h1 := drift_bound p q n (k + 2)
    have h0 := Nat.mul_le_mul_left (p * q) (drift_bound p q n k)
    show p ^ k * p * (p * _ + q * _) ≤ q ^ k * q * ((p + q) ^ n * (p + q))
    generalize mass (Typicality.courses n) (weight p q) (fallsWithin 1 1 (k + 2)) = F1 at h1 ⊢
    generalize mass (Typicality.courses n) (weight p q) (fallsWithin 1 1 k) = F0 at h0 ⊢
    generalize (p + q) ^ n = T at h1 h0 ⊢
    have eL : p ^ k * p * (p * F1 + q * F0) = p ^ (k + 2) * F1 + p * q * (p ^ k * F0) := by
      rw [Nat.mul_add]
      exact congr (congrArg (· + ·) (mul_assoc_nat (p ^ k * p) p F1).symm)
        ((congrArg (· * (q * F0)) (Nat.mul_comm (p ^ k) p)).trans
          (Naturals.mul_mul_mul_comm p (p ^ k) q F0))
    have e1 : q ^ (k + 2) * T = q ^ k * q * (T * q) :=
      (mul_assoc_nat (q ^ k * q) q T).trans (congrArg (q ^ k * q * ·) (Nat.mul_comm q T))
    have e2 : p * q * (q ^ k * T) = q ^ k * q * (T * p) :=
      (Nat.mul_comm (p * q) (q ^ k * T)).trans ((congrArg (q ^ k * T * ·) (Nat.mul_comm p q)).trans
        (Naturals.mul_mul_mul_comm (q ^ k) T q p))
    have eR : q ^ (k + 2) * T + p * q * (q ^ k * T) = q ^ k * q * (T * (p + q)) :=
      ((congr (congrArg (· + ·) e1) e2).trans (Nat.add_comm _ _)).trans
        ((congrArg (q ^ k * q * ·) (Nat.mul_add T p q)).trans (Nat.mul_add _ _ _)).symm
    rw [eL]
    exact Nat.le_trans (Nat.add_le_add h1 h0) (Nat.le_of_eq eR)

/-! ## Walls -/

/-- **Ruin in time fails under favourable drift** (a wall for `ruin_in_time`). With a one weighing `2` and a zero
`1`, the courses on which a level standing one above a need never reaches it weigh, times `2`, at
least `3 ^ n`, at every horizon: at least half of the whole weight `3 ^ n` never reaches the need.
From `drift_bound`. -/
theorem no_ruin_under_favour (n : Nat) :
    3 ^ n ≤ 2 * mass (Typicality.courses n) (weight 2 1) (never 1) := by
  have d := drift_bound 2 1 n 1
  change 2 * _ ≤ 1 * 3 ^ n at d
  rw [Nat.one_mul] at d
  have whole := mass_split (fallsWithin 1 1 1) (weight 2 1) (fun _ => true) (Typicality.courses n)
  rw [whole_typical] at whole
  have total3 : 3 ^ n = mass (Typicality.courses n) (weight 2 1) (fallsWithin 1 1 1) +
      mass (Typicality.courses n) (weight 2 1) (never 1) := whole
  have halves : mass (Typicality.courses n) (weight 2 1) (fallsWithin 1 1 1) +
      mass (Typicality.courses n) (weight 2 1) (fallsWithin 1 1 1) ≤
      mass (Typicality.courses n) (weight 2 1) (fallsWithin 1 1 1) +
      mass (Typicality.courses n) (weight 2 1) (never 1) := by
    rw [← Naturals.two_mul, ← total3]; exact d
  rw [Naturals.two_mul, total3]
  exact Nat.add_le_add_right (Naturals.le_of_add_le_add_left halves) _

/-- **The reflection count needs equal weights** (a wall for `reflection`). With a one weighing `2`
and a zero `1`, at two steps and margin one, the courses never reaching the need weigh `6` and those
ending in `(−1, 1]` weigh `4`. -/
theorem reflection_needs_equal_weights :
    mass (Typicality.courses 2) (weight 2 1) (never 1) = 6 ∧
      mass (Typicality.courses 2) (weight 2 1) (band 1 1) = 4 :=
  ⟨by decide, by decide⟩

end BalancedRuin

end Becoming
