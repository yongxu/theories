import Becoming.RuinAndTime
import Becoming.SurvivingDraws
import Becoming.LegacyPrelude

/-!
# Pooling across independent draws

AI-written (row FW7, 1 December 2026).

`n` bearers draw win or loss each step, independently, with natural weights `p` and `q`; a step
of the group is the list of their draws (`SurvivingDraws.draws`), weighted by the product. Alone,
a bearer multiplies its holding by `u` on a win and `d` on a loss. Pooled, the group splits its
total equally after every step, so each member's holding multiplies by `(k·u + (n−k)·d)/n` where
`k` bearers win: the pooled product over a course is `∏ pooled(t)` over `n^T` (`pooled`). This
module proves, in counts:

* **(i) The mean is kept** (`mean_kept`). The pooled product's weighted sum over the courses of
  `T` steps is `n^T` times the lone bearer's, which is `RuinAndTime.mean`'s `(p·u+q·d)^T` times
  the others' weight. No premise.
* **(ii) Ruin deferred, not escaped** (`ruin_deferred`, `ruin_in_time`). With `d = 0` and
  `u > 0`, the pooled group keeps a positive holding exactly on the courses in which every step
  has a win, weight `((p+q)^n − q^n)^T`, against `(p·(p+q)^(n−1))^T` for one bearer alone: the
  per-step ruin share falls from `q/(p+q)` to `(q/(p+q))^n`. With `q > 0` that share still falls
  below every fraction in time. This is `SurvivingDraws.mass_all` (the same product count as
  `ConditionalWeights.mass_meetsEach` at one repeated event, on `draws`; not derived from it) at
  the step event "some bearer wins".
* **Shared draws give nothing** (`copied_no_gain`, `copied_factor`). Where the bearers copy one
  draw each step, the pooled group survives on weight `p^T` of `(p+q)^T`, exactly
  `RuinAndTime.allIn`, through `SurvivingDraws.copied_does_not_decay`; and on a copied step the
  pooled factor is `n` times the lone one.
* **(iii) Typical growth raised.** With `n ≥ 2`, `p, q > 0`, and positive `u ≠ d`, the pooled
  block `∏ pooled(t)^w(t)` is strictly above the block of `n` times the lone factor, which is
  `n^N` times the lone block `u^(p(p+q)^(n−1))·d^(q(p+q)^(n−1))`, that is `G(u,d)^((p+q)^(n−1))`,
  with `N = (p+q)^n` (`block_raised`, `lone_block`; per step `FreeEnergyCounting.mean_two`, strict
  at a mixed step by `mean_two_strict`). By a finite-alphabet typical order
  (`typical_order_parts`), the courses on which the pooled member holds no more than the lone
  bearer weigh at most `C/T` of the whole (`pooled_ahead`).
* **(iv) The sign can turn** (`sign_turns`, `lone_ruined`, `pooled_grows_witness`). At
  `(u, d) = (15, 6)` against holding `10`, `p = q = 1`: the lone block `90` is below `100`, so a
  lone bearer falls below every fraction of its start on a share tending to one
  (`RuinAndTime.below_every_fraction`); two pooled are still below holding; three pooled are above,
  and the pooled member ends above its start except on a share at most `C/T`.

**The finite-alphabet typical order** (`typical_order_parts`) is the main new piece. Steps come
from any listed alphabet; each factor is read through finitely many classes of steps, each with a
positive factor (`partFactor`). A class's image of the course is a two-outcome course
(`pushforward`), so Chebyshev's bound at the horizon (`ConditionalWeights.deviates_bound`) holds
for each class count; a union over the classes (`SurvivingDraws.mass_any_le`) leaves the courses
where every count is within `h` of its mean, and there the larger block wins (`below_if_close`)
once `h` is a fixed fraction of `T` (`margin_of_block`, with `RuinAndTime.bracket` and
`powers_outgrow` as in `RuinAndTime.typical_order`). It extends `RuinAndTime.typical_order` from
two outcomes to any listed alphabet, at the cost of positive factors, which `typical_order` does
not need: `typical_order` at positive factors is its case on `bits` with the classes "win" and
"loss" (`typical_order_positive`, through `pushforward`).

**Walls.** The blocks are equal at `u = d` (`equal_blocks_same`), at `p = 0` or `q = 0`
(`equal_blocks_one_sided`) and with one bearer (`equal_blocks_one`), each for all other values; at
one instance of `d = 0` both are `0` (`raised_walls`). In counts, a holder at `(10, 10)` pooled
with `(16, 5)` multiplies by `26` or `15` per pair, by the second bearer's draw alone; their
two-outcome block, `G 1 1 26 15 = 390`, is below the holder's `20·20` (`raised_walls`; the
reduction to the second bearer's draw is argued, not modelled here, since `pooled` has
exchangeable bearers only). At `q = 0` the pooled group keeps a positive holding on the whole
weight at every horizon, so ruin in time needs a positive weight of all-at-once loss
(`ruin_wall`).

**Not reached.** A transfer cost per step, a member who takes from the pool and does not give,
and the stronger claim that the typical factor rises with `n` are not stated here.
-/

namespace Becoming
namespace PooledDraws

open ConditionalWeights SurvivingDraws

/-! ## Bearers, steps and courses -/

/-- The two outcomes of one bearer's draw, a win and a loss. -/
abbrev bits : List Bool := [true, false]

/-- A natural read off an outcome: `p` on a win and `q` on a loss (weights), or `u` on a win and
`d` on a loss (factors). -/
def bit (p q : Nat) : Bool → Nat
  | true => p
  | false => q

/-- One step of a group: one draw for each bearer, the first bearer's first. -/
abbrev Step := List (Bool × Unit)

/-- The steps of `n` bearers. -/
abbrev tuples (n : Nat) : List Step := draws bits n

/-- The weight of a step on independent draws: the product of its bearers' outcome weights. -/
abbrev stepWeight (p q : Nat) : Step → Nat := drawWeight (bit p q)

/-- The courses of `T` steps of `n` bearers, the earliest step first. -/
abbrev groups (n T : Nat) : List (List (Step × Unit)) := draws (tuples n) T

/-- The weight of a course of steps, each drawn independently of the others. -/
abbrev groupWeight (p q : Nat) : List (Step × Unit) → Nat := drawWeight (stepWeight p q)

/-- The wins in a step. -/
def wins : Step → Nat
  | [] => 0
  | (true, _) :: t => wins t + 1
  | (false, _) :: t => wins t

/-- The losses in a step. -/
def losses : Step → Nat
  | [] => 0
  | (true, _) :: t => losses t
  | (false, _) :: t => losses t + 1

/-- **The pooled factor** of a step, `u` for each win and `d` for each loss: what the group's
holdings multiply by when each of the `n` members holds one unit. Pooled equally after the step,
each member holds this over `n`; so over a course a member holds the product of these over `n^T`. -/
def pooled (u d : Nat) (t : Step) : Nat := u * wins t + d * losses t

/-- **The lone factor** of a step: what the first bearer's own holding multiplies by, `u` on its
win and `d` on its loss. -/
def lone (u d : Nat) : Step → Nat
  | [] => 1
  | s :: _ => bit u d s.1

/-- Whether the first bearer wins. -/
def first : Step → Nat
  | [] => 0
  | (true, _) :: _ => 1
  | (false, _) :: _ => 0

/-- Whether the first bearer loses. -/
def firstLoss : Step → Nat
  | [] => 0
  | (true, _) :: _ => 0
  | (false, _) :: _ => 1

/-! ## Sums over steps and courses -/

/-- A sum over the steps of `m + 1` bearers splits at the first bearer's draw. -/
theorem sum_step (p q m : Nat) (f : Step → Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) f =
      p * weightedSum (tuples m) (stepWeight p q) (fun c => f ((true, ()) :: c)) +
      q * weightedSum (tuples m) (stepWeight p q) (fun c => f ((false, ()) :: c)) :=
  (draw_sum_succ bits (bit p q) m f).trans
    (congrArg (p * weightedSum (tuples m) (stepWeight p q) (fun c => f ((true, ()) :: c)) + ·)
      (Nat.add_zero (q * weightedSum (tuples m) (stepWeight p q) (fun c => f ((false, ()) :: c)))))

/-- The steps of `m` bearers weigh `(p+q)^m` together. -/
theorem whole_step (p q : Nat) : ∀ m, weightedSum (tuples m) (stepWeight p q) (fun _ => 1) = (p+q)^m
  | 0 => rfl
  | m + 1 => by
    rw [sum_step, whole_step p q m, ← add_mul_split, Nat.pow_succ, Nat.mul_comm]

theorem sum_zero (p q m : Nat) : weightedSum (tuples m) (stepWeight p q) (fun _ => 0) = 0 :=
  (total_congr (fun _ => Nat.mul_zero _) _).trans (total_zero _)

theorem sum_const (p q m c : Nat) :
    weightedSum (tuples m) (stepWeight p q) (fun _ => c) = c * (p+q)^m :=
  (sum_congr (fun _ => (Nat.mul_one c).symm)).trans
    ((sum_scale _ _ (fun _ => 1) c).trans (congrArg (c * ·) (whole_step p q m)))

/-- Each added bearer adds its wins: `p` weight of one more win on every course of the rest. -/
theorem sum_wins_succ (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) wins =
      (p+q) * weightedSum (tuples m) (stepWeight p q) wins + p * (p+q)^m := by
  rw [sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) (fun c => wins c + 1) +
    q * weightedSum (tuples m) (stepWeight p q) wins = _
  rw [sum_add, whole_step, Nat.mul_add, Nat.add_right_comm, ← add_mul_split]

theorem sum_losses_succ (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) losses =
      (p+q) * weightedSum (tuples m) (stepWeight p q) losses + q * (p+q)^m := by
  rw [sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) losses +
    q * weightedSum (tuples m) (stepWeight p q) (fun c => losses c + 1) = _
  rw [sum_add, whole_step, Nat.mul_add, ← Nat.add_assoc, ← add_mul_split]

/-- A linear count over `m + 1` bearers, closed: if adding a bearer multiplies by `p+q` and adds
`a·(p+q)^m`, the count is `(m+1)·a·(p+q)^m`. -/
theorem linear_count (s a : Nat) (A : Nat → Nat) (zero : A 0 = 0)
    (succ : ∀ m, A (m+1) = s * A m + a * s^m) : ∀ m, A (m+1) = (m+1) * a * s^m
  | 0 => by rw [succ, zero, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.one_mul]
  | m + 1 => by
    rw [succ, linear_count s a A zero succ m]
    calc s * ((m+1) * a * s^m) + a * s^(m+1)
        = (m+1) * (a * s^(m+1)) + a * s^(m+1) := by
          rw [Nat.pow_succ, mul_assoc_nat (m+1) a, mul_turn s, ← mul_assoc_nat a, Nat.mul_comm s (a * s^m)]
      _ = (m+1+1) * a * s^(m+1) := by rw [mul_assoc_nat (m+1+1), Nat.succ_mul (m+1)]

theorem sum_wins (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) wins = (m+1) * p * (p+q)^m :=
  linear_count (p+q) p (fun m => weightedSum (tuples m) (stepWeight p q) wins) rfl
    (sum_wins_succ p q) m

theorem sum_losses (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) losses = (m+1) * q * (p+q)^m :=
  linear_count (p+q) q (fun m => weightedSum (tuples m) (stepWeight p q) losses) rfl
    (sum_losses_succ p q) m

/-- `u·(k·p·s) + d·(k·q·s) = k·(p·u + q·d)·s`. -/
theorem regroup (u d k p q s : Nat) :
    u * (k * p * s) + d * (k * q * s) = k * (p * u + q * d) * s := by
  rw [Nat.mul_add, add_mul_split]
  have one (u p : Nat) : u * (k * p * s) = k * (p * u) * s := by
    rw [mul_assoc_nat k p s, mul_turn u k, ← mul_assoc_nat u p s, Nat.mul_comm u p,
      ← mul_assoc_nat k (p * u) s]
  rw [one u p, one d q]

/-- **The pooled factor's weighted sum over a step**: `(m+1)·(p·u + q·d)·(p+q)^m`. -/
theorem sum_pooled (p q u d m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) (pooled u d) = (m+1) * (p*u + q*d) * (p+q)^m := by
  unfold pooled
  rw [sum_add, sum_scale, sum_scale, sum_wins, sum_losses]
  exact regroup u d (m+1) p q _

/-- **The lone factor's weighted sum over a step**: `(p·u + q·d)·(p+q)^m`. -/
theorem sum_lone (p q u d m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) (lone u d) = (p*u + q*d) * (p+q)^m := by
  rw [sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) (fun _ => u) +
    q * weightedSum (tuples m) (stepWeight p q) (fun _ => d) = _
  rw [sum_const, sum_const, ← mul_assoc_nat, ← mul_assoc_nat, ← add_mul_split]

theorem total_times {X : Type} (g : X → Nat) (c : Nat) :
    ∀ xs : List X, total xs (fun x => g x * c) = total xs g * c
  | [] => (Nat.zero_mul c).symm
  | x :: xs => (congrArg (g x * c + ·) (total_times g c xs)).trans (add_mul_split _ _ c).symm

/-- **Sums over courses of independent steps factor**: the weighted sum of a product of step
factors over the courses of `T` steps is the step's weighted sum to the power `T`. -/
theorem sum_courses {X : Type} (xs : List X) (w f : X → Nat) :
    ∀ T, weightedSum (draws xs T) (drawWeight w) (drawWeight f) = (weightedSum xs w f)^T
  | 0 => rfl
  | T + 1 => by
    rw [draw_sum_succ]
    change weightedSum xs w (fun x => weightedSum (draws xs T) (drawWeight w)
      (fun c => f x * drawWeight f c)) = _
    rw [sum_congr (fun x => sum_scale (draws xs T) (drawWeight w) (drawWeight f) (f x)),
      sum_courses xs w f T, Nat.pow_succ]
    exact (total_congr (fun x => (mul_assoc_nat (w x) (f x) _).symm) xs).trans
      ((total_times _ _ xs).trans (Nat.mul_comm _ _))

/-- The courses of `T` steps of `n` bearers weigh `((p+q)^n)^T` together. -/
theorem whole_groups (p q n T : Nat) :
    weightedSum (groups n T) (groupWeight p q) (fun _ => 1) = ((p+q)^n)^T := by
  rw [sum_congr (fun c => (draw_unit c).symm), sum_courses, whole_step]

/-! ## (i) The mean is unchanged -/

/-- **Pooling keeps the mean.** Over the courses of `T` steps of `m + 1` bearers drawing
independently, the weighted sum of the pooled product is `(m+1)^T` times that of the first
bearer's own product. The pooled member holds the pooled product over `(m+1)^T`, so its weighted
endpoint sum equals the lone bearer's at every horizon. The lone bearer's sum is
`RuinAndTime.mean`'s, `(p·u + q·d)^T`, times the weight `((p+q)^m)^T` of the others' draws; the
whole weight is `((p+q)^(m+1))^T`. No premise on the factors or weights. -/
theorem mean_kept (p q u d m T : Nat) :
    weightedSum (groups (m+1) T) (groupWeight p q) (drawWeight (pooled u d)) =
        (m+1)^T * weightedSum (groups (m+1) T) (groupWeight p q) (drawWeight (lone u d)) ∧
    weightedSum (groups (m+1) T) (groupWeight p q) (drawWeight (lone u d)) =
        total (Typicality.courses T) (fun w => Typicality.weight p q w * Typicality.weight u d w) *
          ((p+q)^m)^T ∧
    weightedSum (groups (m+1) T) (groupWeight p q) (fun _ => 1) = ((p+q)^(m+1))^T := by
  refine ⟨?_, ?_, whole_groups p q (m+1) T⟩
  · rw [sum_courses, sum_courses, sum_pooled, sum_lone, mul_assoc_nat (m+1) (p*u+q*d) ((p+q)^m),
      Naturals.mul_pow_eq (m+1) ((p*u+q*d) * (p+q)^m) T]
  · rw [sum_courses, sum_lone, RuinAndTime.mean, Naturals.mul_pow_eq]

/-! ## (ii) Ruin deferred, not escaped -/

theorem mul_pos_iff (a b : Nat) : 0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨Nat.pos_of_ne_zero (fun z => by rw [z, Nat.zero_mul] at h; exact Nat.lt_irrefl 0 h),
      Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at h; exact Nat.lt_irrefl 0 h)⟩,
    fun h => Nat.mul_pos h.1 h.2⟩

/-- A product of step factors is positive exactly where every step's factor is. -/
theorem positive_course {X : Type} (f : X → Nat) : ∀ c : List (X × Unit),
    decide (0 < drawWeight f c) = c.all (fun s => decide (0 < f s.1))
  | [] => rfl
  | s :: c => by
    change decide (0 < f s.1 * drawWeight f c) =
      (decide (0 < f s.1) && c.all (fun s => decide (0 < f s.1)))
    rw [← positive_course f c]
    exact bool_eq_of_iff ⟨fun h => ListTests.and_true_iff.mpr
        ⟨decide_eq_true ((mul_pos_iff _ _).mp (of_decide_eq_true h)).1,
         decide_eq_true ((mul_pos_iff _ _).mp (of_decide_eq_true h)).2⟩,
      fun h => decide_eq_true ((mul_pos_iff _ _).mpr
        ⟨of_decide_eq_true (ListTests.and_true_iff.mp h).1,
         of_decide_eq_true (ListTests.and_true_iff.mp h).2⟩)⟩

theorem all_congr {α : Type} {f g : α → Bool} (same : ∀ x, f x = g x) :
    ∀ l : List α, l.all f = l.all g
  | [] => rfl
  | x :: l => by
    change (f x && l.all f) = (g x && l.all g)
    rw [same x, all_congr same l]

theorem mass_congr_event {X : Type} {e e' : X → Bool} (same : ∀ x, e x = e' x) (w : X → Nat)
    (l : List X) : mass l w e = mass l w e' :=
  mass_congr (fun x => by rw [same x]) l

/-- A step has a win exactly where not every bearer loses. -/
theorem some_win : ∀ t : Step, decide (0 < wins t) = !(t.all (fun s => !s.1))
  | [] => rfl
  | (true, _) :: _ => decide_eq_true (Nat.succ_pos _)
  | (false, _) :: t => some_win t

theorem pooled_zero (u : Nat) (t : Step) : pooled u 0 t = u * wins t := by
  unfold pooled
  rw [Nat.zero_mul, Nat.add_zero]

theorem pooled_pos (u : Nat) (up : 0 < u) (t : Step) :
    decide (0 < pooled u 0 t) = decide (0 < wins t) := by
  rw [pooled_zero]
  exact bool_eq_of_iff ⟨fun h => decide_eq_true ((mul_pos_iff _ _).mp (of_decide_eq_true h)).2,
    fun h => decide_eq_true (Nat.mul_pos up (of_decide_eq_true h))⟩

/-- On independent draws every bearer loses a step with weight `q^n`
(`SurvivingDraws.mass_all`). -/
theorem all_lose (p q n : Nat) :
    mass (tuples n) (stepWeight p q) (fun t => t.all (fun s => !s.1)) = q^n := by
  rw [mass_all (bit p q) bits (fun b => !b) n]
  exact congrArg (· ^ n) (Nat.zero_add q)

/-- **A step with some win weighs `(p+q)^n − q^n`**: it and the all-loss step make the whole. -/
theorem survive_step (p q n : Nat) :
    mass (tuples n) (stepWeight p q) (fun t => decide (0 < wins t)) + q^n = (p+q)^n := by
  let r := fun t : Step => t.all (fun s => !s.1)
  have split := mass_split r (stepWeight p q) (fun _ => true) (tuples n)
  have e1 : mass (tuples n) (stepWeight p q) (fun t => decide (0 < wins t)) =
      mass (tuples n) (stepWeight p q) (fun t => true && !r t) :=
    mass_congr_event (fun t => some_win t) _ _
  have e2 : mass (tuples n) (stepWeight p q) (fun t => true && r t) = q^n := all_lose p q n
  have whole : mass (tuples n) (stepWeight p q) (fun _ => true) = (p+q)^n := whole_draws (bit p q) bits n
  rw [e1, ← e2]
  exact (Nat.add_comm _ _).trans (split.symm.trans whole)

/-- A product of step factors is positive on the courses whose every step's factor is
(`SurvivingDraws.mass_all`). -/
theorem positive_groups (w f : Step → Nat) (n T : Nat) :
    mass (draws (tuples n) T) (drawWeight w) (fun c => decide (0 < drawWeight f c)) =
      mass (tuples n) w (fun t => decide (0 < f t)) ^ T :=
  (mass_congr_event (fun c => positive_course f c) _ _).trans
    (mass_all w (tuples n) (fun t => decide (0 < f t)) T)

/-- The pooled group's holdings stay positive exactly on the courses in which every step has a
win, whatever the step weighting (`SurvivingDraws.mass_all`). -/
theorem survives_groups (w : Step → Nat) (u n T : Nat) (up : 0 < u) :
    mass (draws (tuples n) T) (drawWeight w) (fun c => decide (0 < drawWeight (pooled u 0) c)) =
      mass (tuples n) w (fun t => decide (0 < wins t)) ^ T :=
  (mass_congr_event (fun c => (positive_course (pooled u 0) c).trans
      (all_congr (fun s => pooled_pos u up s.1) c)) _ _).trans
    (mass_all w (tuples n) (fun t => decide (0 < wins t)) T)

/-- The first bearer survives a step exactly on its own win: weight `p·(p+q)^m`. -/
theorem lone_step (p q u m : Nat) (up : 0 < u) :
    mass (tuples (m+1)) (stepWeight p q) (fun t => decide (0 < lone u 0 t)) = p * (p+q)^m := by
  rw [← sum_indicator, sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) (fun _ => (decide (0 < u)).toNat) +
    q * weightedSum (tuples m) (stepWeight p q) (fun _ => (decide (0 < 0)).toNat) = _
  rw [decide_eq_true up]
  change p * weightedSum (tuples m) (stepWeight p q) (fun _ => 1) +
    q * weightedSum (tuples m) (stepWeight p q) (fun _ => 0) = _
  rw [whole_step, sum_zero, Nat.mul_zero, Nat.add_zero]

/-- **Ruin deferred, not escaped** (`d = 0`: a loss ends a lone bearer). Over the courses of `T`
steps of `m + 1` bearers on independent draws, the pooled group keeps a positive holding on weight
`((p+q)^(m+1) − q^(m+1))^T`, exactly the courses in which every step has a win; the first bearer
alone keeps one on weight `(p·(p+q)^m)^T`, out of the whole `((p+q)^(m+1))^T`. So the per-step
ruin share falls from `q/(p+q)` to `(q/(p+q))^(m+1)`. Premise: `u > 0`. This is
`SurvivingDraws.mass_all` (the same product count as `ConditionalWeights.mass_meetsEach` at one
repeated event, on `draws`; not derived from it) read at the step event "some bearer wins". -/
theorem ruin_deferred (p q u m T : Nat) (up : 0 < u) :
    mass (groups (m+1) T) (groupWeight p q) (fun c => decide (0 < drawWeight (pooled u 0) c)) =
      ((p+q)^(m+1) - q^(m+1))^T ∧
    mass (groups (m+1) T) (groupWeight p q) (fun c => decide (0 < drawWeight (lone u 0) c)) =
      (p * (p+q)^m)^T ∧
    mass (groups (m+1) T) (groupWeight p q) (fun _ => true) = ((p+q)^(m+1))^T := by
  refine ⟨?_, ?_, ?_⟩
  · rw [survives_groups (stepWeight p q) u (m+1) T up]
    exact congrArg (· ^ T) ((Naturals.add_sub_cancel _ (q^(m+1))).symm.trans
      (congrArg (· - q^(m+1)) (survive_step p q (m+1))))
  · exact (positive_groups (stepWeight p q) (lone u 0) (m+1) T).trans
      (congrArg (· ^ T) (lone_step p q u m up))
  · exact (whole_draws (stepWeight p q) (tuples (m+1)) T).trans
      (congrArg (· ^ T) (whole_draws (bit p q) bits (m+1)))

/-- A share below one shrinks below every fraction: with `a < b`, for each `r` the power
`r·a^T` falls below `b^T` from some horizon on. -/
theorem below_shrinks (a b : Nat) (lt : a < b) : ∀ r : Nat, ∃ N, ∀ T, N ≤ T → r * a^T < b^T := by
  intro r
  obtain ⟨N, hN⟩ := powers_outgrow a r
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at hN
  refine ⟨N, fun T late => ?_⟩
  obtain ⟨j, rfl⟩ := le_dest late
  rw [Naturals.pow_add, Naturals.pow_add, ← mul_assoc_nat]
  have first : r * a^N < b^N := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_left (Nat.succ_le_of_lt lt) N)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt lt) j))
    (Nat.mul_lt_mul_of_pos_right first (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) lt)))

/-- **Pooling does not escape ruin.** With `d = 0`, `u > 0` and `q > 0` (an all-loss step has
positive weight), the share of the courses of `T` steps on which the pooled group of `m + 1`
keeps a positive holding falls below every positive fraction `1/r` from some horizon on
(`ruin_deferred` with `below_shrinks`). -/
theorem ruin_in_time (p q u m : Nat) (up : 0 < u) (qp : 0 < q) :
    ∀ r : Nat, ∃ N, ∀ T, N ≤ T →
      r * mass (groups (m+1) T) (groupWeight p q) (fun c => decide (0 < drawWeight (pooled u 0) c)) <
        mass (groups (m+1) T) (groupWeight p q) (fun _ => true) := by
  intro r
  obtain ⟨N, late⟩ := below_shrinks _ _ (Nat.sub_lt (Nat.pow_pos (Nat.lt_of_lt_of_le qp
    (Nat.le_add_left q p))) (Nat.pow_pos (n := m+1) qp)) r
  refine ⟨N, fun T after => ?_⟩
  rw [(ruin_deferred p q u m T up).1, (ruin_deferred p q u m T up).2.2]
  exact late T after

/-! ### Shared draws: no gain -/

theorem bits_distinct : Distinct bits :=
  ⟨(fun mem => match mem_cons_cases mem with
    | .inl same => nomatch same
    | .inr rest => nomatch rest), ⟨(fun mem => nomatch mem), trivial⟩⟩

/-- On copied draws (the first bearer draws, the others copy it), the step with some win weighs
`p` of the step's whole `p + q` (`SurvivingDraws.copied_does_not_decay`). -/
theorem copied_step (p q m : Nat) :
    mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => decide (0 < wins t)) = p := by
  let r := fun t : Step => t.all (fun s => !s.1)
  have split := mass_split r (copyWeight (bit p q)) (fun _ => true) (tuples (m+1))
  have lose : mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && r t) = q :=
    (copied_does_not_decay (bit p q) bits (fun b => !b) (m+1) bits_distinct (Nat.succ_pos m)).trans
      (Nat.zero_add q)
  have whole : mass (tuples (m+1)) (copyWeight (bit p q)) (fun _ => true) = p + q :=
    copied_event (bit p q) bits bits_distinct m (fun _ => true)
  have e1 : mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => decide (0 < wins t)) =
      mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && !r t) :=
    mass_congr_event (fun t => some_win t) _ _
  apply add_right_cancel q
  rw [e1]
  calc mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && !r t) + q
      = q + mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && !r t) := Nat.add_comm _ _
    _ = mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && r t) +
        mass (tuples (m+1)) (copyWeight (bit p q)) (fun t => true && !r t) := by rw [lose]
    _ = p + q := split.symm.trans whole

/-- **Shared draws give pooling nothing.** Where each step's draws are copied across the bearers,
the pooled group keeps a positive holding on weight `p^T` out of `(p+q)^T`, the share on which a
lone bearer survives on its own course (`RuinAndTime.allIn`). Premise: `u > 0`. -/
theorem copied_no_gain (p q u m T : Nat) (up : 0 < u) :
    mass (groups (m+1) T) (drawWeight (copyWeight (bit p q)))
        (fun c => decide (0 < drawWeight (pooled u 0) c)) =
      RuinAndTime.mass p q T (fun w => decide (0 < Typicality.weight 2 0 w)) ∧
    mass (groups (m+1) T) (drawWeight (copyWeight (bit p q))) (fun _ => true) = (p+q)^T := by
  refine ⟨?_, ?_⟩
  · rw [survives_groups (copyWeight (bit p q)) u (m+1) T up, copied_step, RuinAndTime.allIn]
  · exact (whole_draws (copyWeight (bit p q)) (tuples (m+1)) T).trans
      (congrArg (· ^ T) (copied_event (bit p q) bits bits_distinct m (fun _ => true)))

theorem wins_copies (b : Bool) : ∀ n, wins (List.replicate n (b, ())) = n * (if b then 1 else 0)
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    cases b
    · exact (wins_copies false n).trans rfl
    · change wins (List.replicate n (true, ())) + 1 = (n+1) * 1
      rw [wins_copies true n]
      rfl

theorem losses_copies (b : Bool) : ∀ n, losses (List.replicate n (b, ())) = n * (if b then 0 else 1)
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    cases b
    · change losses (List.replicate n (false, ())) + 1 = (n+1) * 1
      rw [losses_copies false n]
      rfl
    · exact (losses_copies true n).trans rfl

/-- **On a copied step the pooled factor is `n` times the lone one**, so a pooled member's holding
is the lone bearer's on every course of copied steps. -/
theorem copied_factor (u d : Nat) (b : Bool) (n : Nat) :
    pooled u d (List.replicate n (b, ())) = n * bit u d b := by
  unfold pooled
  rw [wins_copies, losses_copies]
  cases b
  · change u * (n * 0) + d * (n * 1) = n * d
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.mul_comm]
  · change u * (n * 1) + d * (n * 0) = n * u
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_comm]

/-! ## (iii) The pooled block exceeds the lone block -/

/-- **The geometric block** of a step factor `f` under step weights `w`: `∏ f(x)^w(x)` over the
listed steps (`FreeEnergyCounting.powerProduct`). For two outcomes it is `RuinAndTime.G`. -/
abbrev block {X : Type} (f w : X → Nat) (xs : List X) : Nat := FreeEnergyCounting.powerProduct f w xs

theorem pow_pow (a k : Nat) : ∀ j, (a^k)^j = a^(k*j)
  | 0 => rfl
  | j + 1 => by
    rw [Nat.pow_succ, pow_pow a k j, ← Naturals.pow_add]
    exact congrArg (a ^ ·) (Nat.mul_succ k j).symm

theorem lt_of_pow_lt_pow {a b : Nat} (k : Nat) (lt : a^k < b^k) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl h => h
  | .inr h => absurd lt (Nat.not_lt_of_le (Nat.pow_le_pow_left h k))

theorem pow_lt_pow_of_pos {a b : Nat} (gap : a < b) : ∀ k, 0 < k → a^k < b^k
  | 0, pos => absurd pos (Nat.lt_irrefl 0)
  | k + 1, _ => FreeEnergyCounting.pow_succ_lt_pow_succ gap k

theorem block_congr {X : Type} {f g : X → Nat} (w : X → Nat) (same : ∀ x, f x = g x) :
    ∀ xs : List X, block f w xs = block g w xs
  | [] => rfl
  | x :: xs => by
    change f x ^ w x * block f w xs = g x ^ w x * block g w xs
    rw [same x, block_congr w same xs]

theorem block_mul {X : Type} (f g w : X → Nat) :
    ∀ xs : List X, block (fun x => f x * g x) w xs = block f w xs * block g w xs
  | [] => rfl
  | x :: xs => by
    change (f x * g x) ^ w x * block (fun x => f x * g x) w xs =
      f x ^ w x * block f w xs * (g x ^ w x * block g w xs)
    rw [block_mul f g w xs, Naturals.mul_pow_eq, Naturals.mul_mul_mul_comm]

theorem block_const {X : Type} (c : Nat) (w : X → Nat) :
    ∀ xs : List X, block (fun _ => c) w xs = c ^ weightedSum xs w (fun _ => 1)
  | [] => rfl
  | x :: xs => by
    change c ^ w x * block (fun _ => c) w xs = c ^ (w x * 1 + weightedSum xs w (fun _ => 1))
    rw [block_const c w xs, Nat.mul_one, Naturals.pow_add]

theorem block_powexp {X : Type} (c : Nat) (k w : X → Nat) :
    ∀ xs : List X, block (fun x => c ^ k x) w xs = c ^ weightedSum xs w k
  | [] => rfl
  | x :: xs => by
    change (c ^ k x) ^ w x * block (fun x => c ^ k x) w xs = c ^ (w x * k x + weightedSum xs w k)
    rw [block_powexp c k w xs, pow_pow, Naturals.pow_add, Nat.mul_comm (k x)]

theorem block_pow {X : Type} (f w : X → Nat) (j : Nat) :
    ∀ xs : List X, (block f w xs)^j = block (fun x => f x ^ j) w xs
  | [] => Nat.one_pow j
  | x :: xs => by
    change (f x ^ w x * block f w xs)^j = (f x ^ j) ^ w x * block (fun x => f x ^ j) w xs
    rw [Naturals.mul_pow_eq, block_pow f w j xs, pow_pow (f x) (w x) j, pow_pow (f x) j (w x),
      Nat.mul_comm (w x) j]

theorem block_le {X : Type} {f g : X → Nat} (w : X → Nat) :
    ∀ xs : List X, (∀ x, x ∈ xs → f x ≤ g x) → block f w xs ≤ block g w xs
  | [], _ => Nat.le_refl 1
  | x :: xs, le => Nat.mul_le_mul (Nat.pow_le_pow_left (le x (.head xs)) _)
      (block_le w xs fun y mem => le y (.tail x mem))

theorem block_pos {X : Type} {g : X → Nat} (w : X → Nat) :
    ∀ xs : List X, (∀ x, x ∈ xs → 0 < g x) → 0 < block g w xs
  | [], _ => Nat.one_pos
  | x :: xs, pos => Nat.mul_pos (Nat.pow_pos (pos x (.head xs)))
      (block_pos w xs fun y mem => pos y (.tail x mem))

/-- One listed step with positive weight strictly below, none above, and the upper factors
positive, make the block strictly below. -/
theorem block_lt {X : Type} {f g w : X → Nat} {x0 : X} (gap : f x0 < g x0) (wpos : 0 < w x0) :
    ∀ {xs : List X}, x0 ∈ xs → (∀ x, x ∈ xs → f x ≤ g x) → (∀ x, x ∈ xs → 0 < g x) →
      block f w xs < block g w xs
  | _ :: xs, .head _, le, pos =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (block_le w xs fun y mem => le y (.tail _ mem)))
      (Nat.mul_lt_mul_of_pos_right (pow_lt_pow_of_pos gap _ wpos)
        (block_pos w xs fun y mem => pos y (.tail _ mem)))
  | y :: _, .tail _ mem, le, pos =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le y (.head _)) _))
      (Nat.mul_lt_mul_of_pos_left (block_lt gap wpos mem (fun z m => le z (.tail _ m))
        (fun z m => pos z (.tail _ m))) (Nat.pow_pos (pos y (.head _))))

theorem drawWeight_pos {X : Type} {f : X → Nat} (pos : ∀ x, 0 < f x) :
    ∀ c : List (X × Unit), 0 < drawWeight f c
  | [] => Nat.one_pos
  | s :: c => Nat.mul_pos (pos s.1) (drawWeight_pos pos c)

theorem lone_pow (u d : Nat) : ∀ t : Step, lone u d t = u ^ first t * d ^ firstLoss t
  | [] => rfl
  | (true, _) :: _ => by
    show u = u ^ 1 * d ^ 0
    exact ((Nat.mul_one (1 * u)).trans (Nat.one_mul u)).symm
  | (false, _) :: _ => by
    show d = u ^ 0 * d ^ 1
    exact ((Nat.one_mul (1 * d)).trans (Nat.one_mul d)).symm

theorem sum_first (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) first = p * (p+q)^m := by
  rw [sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) (fun _ => 1) +
    q * weightedSum (tuples m) (stepWeight p q) (fun _ => 0) = _
  rw [whole_step, sum_zero, Nat.mul_zero, Nat.add_zero]

theorem sum_firstLoss (p q m : Nat) :
    weightedSum (tuples (m+1)) (stepWeight p q) firstLoss = q * (p+q)^m := by
  rw [sum_step]
  change p * weightedSum (tuples m) (stepWeight p q) (fun _ => 0) +
    q * weightedSum (tuples m) (stepWeight p q) (fun _ => 1) = _
  rw [whole_step, sum_zero, Nat.mul_zero, Nat.zero_add]

theorem wins_losses : ∀ t : Step, wins t + losses t = t.length
  | [] => rfl
  | (true, _) :: t => (Nat.add_right_comm _ _ _).trans (congrArg (· + 1) (wins_losses t))
  | (false, _) :: t => (Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) (wins_losses t))

theorem bearers {n : Nat} {t : Step} (mem : t ∈ tuples n) : wins t + losses t = n :=
  (wins_losses t).trans (draw_support bits n mem).1

/-- The arithmetic–geometric mean inequality at one step (`FreeEnergyCounting.mean_two`):
`k^k·u^wins·d^losses ≤ pooled^k` with `k` the number of bearers. -/
theorem amgm_step (u d : Nat) (t : Step) :
    (wins t + losses t)^(wins t + losses t) * (u ^ wins t * d ^ losses t) ≤
      pooled u d t ^ (wins t + losses t) := by
  have h := FreeEnergyCounting.mean_two (wins t) u d (losses t)
  unfold pooled
  rw [Nat.mul_comm u, Nat.mul_comm d]
  exact h

/-- Strict at a mixed step with `u ≠ d` (`FreeEnergyCounting.mean_two_strict`). -/
theorem amgm_strict (u d : Nat) (t : Step) (ne : u ≠ d) (hw : 0 < wins t) (hl : 0 < losses t) :
    (wins t + losses t)^(wins t + losses t) * (u ^ wins t * d ^ losses t) <
      pooled u d t ^ (wins t + losses t) := by
  unfold pooled
  cases h : losses t with
  | zero => rw [h] at hl; exact absurd hl (Nat.lt_irrefl 0)
  | succ k =>
    rw [Nat.mul_comm u, Nat.mul_comm d]
    exact FreeEnergyCounting.mean_two_strict (wins t) u d hw ne k

theorem pooled_positive {u d : Nat} (up : 0 < u) (dp : 0 < d) {t : Step}
    (some : 0 < wins t + losses t) : 0 < pooled u d t :=
  match Nat.eq_zero_or_pos (wins t) with
  | .inr wp => Nat.lt_of_lt_of_le (Nat.mul_pos up wp) (Nat.le_add_right _ _)
  | .inl w0 =>
    have lp : 0 < losses t := by rw [w0, Nat.zero_add] at some; exact some
    Nat.lt_of_lt_of_le (Nat.mul_pos dp lp) (Nat.le_add_left _ _)

theorem mem_tuples_cons {x : Bool} {c : Step} {n : Nat} (mem : c ∈ tuples n) (xm : x ∈ bits) :
    (x, ()) :: c ∈ tuples (n+1) :=
  mem_joinMap (fun p => (draws bits n).map (fun h => p :: h))
    (ListTests.mem_map_of (f := fun h => (x, ()) :: h) mem) (mem_openSteps xm (.head _))

theorem copies_mem : ∀ k, List.replicate k (false, ()) ∈ tuples k
  | 0 => .head _
  | k + 1 => mem_tuples_cons (copies_mem k) (.tail _ (.head _))

theorem regroup_pow (k W A B u d : Nat) :
    (k^W * (u^A * d^B))^k = (k^k)^W * (u^(k*A) * d^(k*B)) := by
  rw [Naturals.mul_pow_eq, Naturals.mul_pow_eq, pow_pow k W k, pow_pow u A k, pow_pow d B k,
    pow_pow k k W, Nat.mul_comm W k, Nat.mul_comm A k, Nat.mul_comm B k]

/-- **The block of `n` times the lone factor** (`n = m + 1` bearers, independent draws, weights
`p`, `q`): `n^N` times the lone block `u^(p·(p+q)^m)·d^(q·(p+q)^m)`, with `N = (p+q)^n` the
steps' whole weight; and the lone block is `RuinAndTime.G p q u d` to the `(p+q)^m`. No premise. -/
theorem lone_block (p q u d m : Nat) :
    block (fun t => (m+1) * lone u d t) (stepWeight p q) (tuples (m+1)) =
      (m+1) ^ ((p+q)^(m+1)) * (u ^ (p * (p+q)^m) * d ^ (q * (p+q)^m)) ∧
    u ^ (p * (p+q)^m) * d ^ (q * (p+q)^m) = RuinAndTime.G p q u d ^ ((p+q)^m) := by
  refine ⟨?_, ?_⟩
  · rw [block_mul (fun _ => m+1) (lone u d), block_const, whole_step, block_congr _ (lone_pow u d),
      block_mul (fun t => u ^ first t) (fun t => d ^ firstLoss t), block_powexp, block_powexp,
      sum_first, sum_firstLoss]
  · show _ = (u ^ p * d ^ q) ^ ((p+q)^m)
    rw [Naturals.mul_pow_eq, pow_pow u p, pow_pow d q]

/-- **The pooled block exceeds the lone block** (weighted AM–GM). With `n = m + 2` bearers on
independent draws, positive weights `p`, `q`, and positive factors `u ≠ d`, the geometric block of
the pooled factor over the steps, `∏ pooled(t)^w(t)`, is strictly above that of `n` times the
first bearer's own factor, which is `n^N` times the lone block (`lone_block`). Read in real
numbers (a reading, not proved here): the pooled member's typical factor a step, the block's
`(p+q)^n`-th root over `n`, is strictly above the lone bearer's, `RuinAndTime.G p q u d` to the
`1/(p+q)`. Proof: at each step `n^n·u^wins·d^losses ≤ pooled^n`
(`FreeEnergyCounting.mean_two`), strictly at the mixed step `(win, loss, …, loss)`
(`mean_two_strict`); the lower blocks multiply to the lone block to the `n`. -/
theorem block_raised (p q u d m : Nat) (pp : 0 < p) (qp : 0 < q) (up : 0 < u) (dp : 0 < d)
    (ne : u ≠ d) :
    block (fun t => (m+1+1) * lone u d t) (stepWeight p q) (tuples (m+1+1)) <
      block (pooled u d) (stepWeight p q) (tuples (m+1+1)) := by
  have mean_block : block (fun t => (m+1+1)^(m+1+1) * (u ^ wins t * d ^ losses t))
      (stepWeight p q) (tuples (m+1+1)) =
      ((m+1+1)^(m+1+1)) ^ ((p+q)^(m+1+1)) *
        (u ^ ((m+1+1) * (p * (p+q)^(m+1))) * d ^ ((m+1+1) * (q * (p+q)^(m+1)))) := by
    rw [block_mul (fun _ => (m+1+1)^(m+1+1)) (fun t => u ^ wins t * d ^ losses t), block_const,
      whole_step, block_mul (fun t => u ^ wins t) (fun t => d ^ losses t), block_powexp,
      block_powexp, sum_wins, sum_losses, mul_assoc_nat (m+1+1) p, mul_assoc_nat (m+1+1) q]
  have same : (block (fun t => (m+1+1) * lone u d t) (stepWeight p q) (tuples (m+1+1)))^(m+1+1) =
      block (fun t => (m+1+1)^(m+1+1) * (u ^ wins t * d ^ losses t))
        (stepWeight p q) (tuples (m+1+1)) := by
    rw [(lone_block p q u d (m+1)).1, mean_block, regroup_pow]
  let t0 : Step := (true, ()) :: List.replicate (m+1) (false, ())
  have mem0 : t0 ∈ tuples (m+1+1) := mem_tuples_cons (copies_mem (m+1)) (.head _)
  have l0 : losses t0 = (m+1) * 1 := losses_copies false (m+1)
  have gap0 := amgm_strict u d t0 ne (Nat.succ_pos _)
    (by rw [l0, Nat.mul_one]; exact Nat.succ_pos m)
  rw [bearers mem0] at gap0
  have lower : block (fun t => (m+1+1)^(m+1+1) * (u ^ wins t * d ^ losses t))
      (stepWeight p q) (tuples (m+1+1)) <
      block (fun t => pooled u d t ^ (m+1+1)) (stepWeight p q) (tuples (m+1+1)) :=
    block_lt gap0 (drawWeight_pos (fun b => match b with | true => pp | false => qp) t0) mem0
      (fun t mem => by have h := amgm_step u d t; rw [bearers mem] at h; exact h)
      (fun t mem => Nat.pow_pos (pooled_positive up dp
        (Nat.lt_of_lt_of_le (Nat.succ_pos (m+1)) (Nat.le_of_eq (bearers mem).symm))))
  rw [← same, ← block_pow] at lower
  exact lt_of_pow_lt_pow (m+1+1) lower

/-! ## (iv) The sign can turn -/

/-- **The stake that ruins a lone bearer grows once three pool** (witness at `(u, d) = (15, 6)`
against holding `10`, `p = q = 1`). Alone, the block `15·6 = 90` is below holding's `100`, so the
lone bearer ends below every fixed fraction of its start on a share tending to one
(`RuinAndTime.below_every_fraction`). Two pooled bearers are still below holding: block
`12·21·21·30 = 158760 < 20^4`. Three are above: the pooled factors `18, 27, 36, 45` with weights
`1, 3, 3, 1` give block `18·27^3·36^3·45 > 30^8`, holding's block for three. -/
theorem sign_turns :
    RuinAndTime.G 1 1 15 6 < RuinAndTime.G 1 1 10 10 ∧
    block (pooled 15 6) (stepWeight 1 1) (tuples 2) < block (fun _ => 2 * 10) (stepWeight 1 1) (tuples 2) ∧
    block (fun _ => 3 * 10) (stepWeight 1 1) (tuples 3) < block (pooled 15 6) (stepWeight 1 1) (tuples 3) := by
  decide

/-- The lone bearer at `(15, 6)` falls below every fraction `1/f` of holding `10` on a share
tending to one (`RuinAndTime.below_every_fraction` at the gap of `sign_turns`). -/
theorem lone_ruined (r f : Nat) : ∃ N, ∀ n, N ≤ n →
    r * RuinAndTime.mass 1 1 n (fun w => decide (10^n ≤ f * Typicality.weight 15 6 w)) < (1+1)^n :=
  RuinAndTime.below_every_fraction 1 1 15 6 10 sign_turns.1 r f

/-! ## A finite-alphabet typical order

`RuinAndTime.typical_order` compares two products over courses of two outcomes. Here the steps
come from any listed alphabet, and each factor is read through finitely many classes of steps
(tests), each class contributing its own positive factor where a step meets it. The class counts
of a course stay near their means on a share tending to one (Chebyshev, `deviates_bound`, through
the class's two-outcome image, `pushforward`), and where every count is near its mean the larger
geometric block wins. -/

/-- A part: a class of steps (a test) and the factor it contributes where a step meets it. -/
abbrev Part (X : Type) := (X → Bool) × Nat

/-- The product over parts of each part's factor to an exponent read off its class. -/
def partProduct {X : Type} (k : (X → Bool) → Nat) : List (Part X) → Nat
  | [] => 1
  | a :: ps => a.2 ^ k a.1 * partProduct k ps

/-- The factor parts give a step: the product of the factors of the classes it meets. -/
def partFactor {X : Type} (ps : List (Part X)) (x : X) : Nat := partProduct (fun e => (e x).toNat) ps

/-- The count of a class in a course: the wins of the course read through the class's test. -/
def hits {X : Type} (e : X → Bool) (c : List (X × Unit)) : Nat :=
  Typicality.ones (c.map (fun s => e s.1))

/-- A course deviates at a class by `h`: its count of the class, against the class's weight, is
`h` off either way (`ConditionalWeights.deviates` on the class's image). -/
def dev {X : Type} (xs : List X) (w : X → Nat) (h : Nat) (a : Part X) (c : List (X × Unit)) : Bool :=
  deviates (mass xs w a.1) (mass xs w (fun x => !a.1 x)) h (c.map (fun s => a.1 s.1))

theorem partProduct_congr {X : Type} {k j : (X → Bool) → Nat} (same : ∀ e, k e = j e) :
    ∀ ps : List (Part X), partProduct k ps = partProduct j ps
  | [] => rfl
  | a :: ps => by
    change a.2 ^ k a.1 * partProduct k ps = a.2 ^ j a.1 * partProduct j ps
    rw [same a.1, partProduct_congr same ps]

theorem partProduct_add {X : Type} (k j : (X → Bool) → Nat) :
    ∀ ps : List (Part X), partProduct (fun e => k e + j e) ps = partProduct k ps * partProduct j ps
  | [] => rfl
  | a :: ps => by
    change a.2 ^ (k a.1 + j a.1) * partProduct (fun e => k e + j e) ps =
      a.2 ^ k a.1 * partProduct k ps * (a.2 ^ j a.1 * partProduct j ps)
    rw [partProduct_add k j ps, Naturals.pow_add, Naturals.mul_mul_mul_comm]

theorem partProduct_scale {X : Type} (k : (X → Bool) → Nat) (c : Nat) :
    ∀ ps : List (Part X), partProduct (fun e => k e * c) ps = (partProduct k ps)^c
  | [] => (Nat.one_pow c).symm
  | a :: ps => by
    change a.2 ^ (k a.1 * c) * partProduct (fun e => k e * c) ps = (a.2 ^ k a.1 * partProduct k ps)^c
    rw [partProduct_scale k c ps, Naturals.mul_pow_eq, pow_pow]

theorem partProduct_zero {X : Type} : ∀ ps : List (Part X), partProduct (fun _ => 0) ps = 1
  | [] => rfl
  | a :: ps => by
    change a.2 ^ 0 * partProduct (fun _ => 0) ps = 1
    rw [partProduct_zero ps]
    exact Nat.mul_one _

theorem partProduct_mono {X : Type} {k j : (X → Bool) → Nat} :
    ∀ ps : List (Part X), (∀ a, a ∈ ps → 0 < a.2) → (∀ a, a ∈ ps → k a.1 ≤ j a.1) →
      partProduct k ps ≤ partProduct j ps
  | [], _, _ => Nat.le_refl 1
  | a :: ps, pos, le => Nat.mul_le_mul (Nat.pow_le_pow_right (pos a (.head _)) (le a (.head _)))
      (partProduct_mono ps (fun b m => pos b (.tail _ m)) (fun b m => le b (.tail _ m)))

theorem partProduct_pos {X : Type} (k : (X → Bool) → Nat) :
    ∀ ps : List (Part X), (∀ a, a ∈ ps → 0 < a.2) → 0 < partProduct k ps
  | [], _ => Nat.one_pos
  | a :: ps, pos => Nat.mul_pos (Nat.pow_pos (pos a (.head _)))
      (partProduct_pos k ps fun b m => pos b (.tail _ m))

theorem hits_cons {X : Type} (e : X → Bool) (s : X × Unit) (c : List (X × Unit)) :
    hits e (s :: c) = (e s.1).toNat + hits e c := by
  unfold hits
  change Typicality.ones (e s.1 :: c.map (fun s => e s.1)) = _
  cases e s.1
  · exact (Nat.zero_add _).symm
  · exact Nat.add_comm _ _

/-- **A product of part factors along a course is the parts' factors to the class counts.** -/
theorem drawWeight_partFactor {X : Type} (ps : List (Part X)) :
    ∀ c : List (X × Unit), drawWeight (partFactor ps) c = partProduct (fun e => hits e c) ps
  | [] => (partProduct_zero ps).symm
  | s :: c => by
    change partFactor ps s.1 * drawWeight (partFactor ps) c = _
    rw [drawWeight_partFactor ps c]
    unfold partFactor
    rw [← partProduct_add]
    exact partProduct_congr (fun e => (hits_cons e s c).symm) ps

/-- **The block of a part factor is the parts' factors to the class weights.** -/
theorem block_partFactor {X : Type} (ps : List (Part X)) (w : X → Nat) :
    ∀ xs : List X, block (partFactor ps) w xs = partProduct (fun e => mass xs w e) ps
  | [] => (partProduct_zero ps).symm
  | x :: xs => by
    change partFactor ps x ^ w x * block (partFactor ps) w xs =
      partProduct (fun e => (if e x = true then w x else 0) + mass xs w e) ps
    rw [block_partFactor ps w xs]
    unfold partFactor
    rw [← partProduct_scale, ← partProduct_add]
    refine partProduct_congr (fun e => ?_) ps
    cases e x
    · exact congrArg (· + mass xs w e) (Nat.zero_mul (w x))
    · exact congrArg (· + mass xs w e) (Nat.one_mul (w x))

theorem block_congr_mem {X : Type} {f g : X → Nat} (w : X → Nat) :
    ∀ {xs : List X}, (∀ x, x ∈ xs → f x = g x) → block f w xs = block g w xs
  | [], _ => rfl
  | x :: xs, same => by
    change f x ^ w x * block f w xs = g x ^ w x * block g w xs
    rw [same x (.head _), block_congr_mem w (fun y m => same y (.tail _ m))]

theorem drawWeight_congr_mem {X : Type} {f g : X → Nat} {xs : List X}
    (same : ∀ x, x ∈ xs → f x = g x) :
    ∀ c : List (X × Unit), (∀ s, s ∈ c → s.1 ∈ xs) → drawWeight f c = drawWeight g c
  | [], _ => rfl
  | s :: c, inside => by
    change f s.1 * drawWeight f c = g s.1 * drawWeight g c
    rw [same s.1 (inside s (.head _)), drawWeight_congr_mem same c (fun r m => inside r (.tail _ m))]

/-- **Where every class count is near its mean, the larger block wins.** For parts with positive
factors, a count function `cnt`, weights `wt`, a whole `W` and a horizon `T`: if each class of
`ps` is counted at most `h` above its mean (`cnt·W ≤ wt·T + h`) and each class of `qs` at most `h`
below (`wt·T ≤ cnt·W + h`), and the blocks have the margin
`Bf^T · (Kf·Kg)^h < Bg^T` (`Kf`, `Kg` the products of the parts' factors), then the `ps` product
is strictly below the `qs` product. -/
theorem below_if_close {X : Type} (ps qs : List (Part X)) (W T h : Nat) (cnt wt : (X → Bool) → Nat)
    (fpos : ∀ a, a ∈ ps → 0 < a.2) (gpos : ∀ a, a ∈ qs → 0 < a.2)
    (fclose : ∀ a, a ∈ ps → cnt a.1 * W ≤ wt a.1 * T + h)
    (gclose : ∀ a, a ∈ qs → wt a.1 * T ≤ cnt a.1 * W + h)
    (margin : partProduct wt ps ^ T * (partProduct (fun _ => 1) ps * partProduct (fun _ => 1) qs)^h <
      partProduct wt qs ^ T) :
    partProduct cnt ps < partProduct cnt qs := by
  have powH (rs : List (Part X)) : partProduct (fun _ => h) rs = (partProduct (fun _ => 1) rs)^h :=
    (partProduct_congr (fun _ => (Nat.one_mul h).symm) rs).trans (partProduct_scale _ h rs)
  have upper : (partProduct cnt ps)^W ≤ partProduct wt ps ^ T * (partProduct (fun _ => 1) ps)^h := by
    rw [← partProduct_scale cnt W ps, ← partProduct_scale wt T ps, ← powH ps,
      ← partProduct_add (fun e => wt e * T) (fun _ => h) ps]
    exact partProduct_mono ps fpos fclose
  have lower : partProduct wt qs ^ T ≤ (partProduct cnt qs)^W * (partProduct (fun _ => 1) qs)^h := by
    rw [← partProduct_scale cnt W qs, ← partProduct_scale wt T qs, ← powH qs,
      ← partProduct_add (fun e => cnt e * W) (fun _ => h) qs]
    exact partProduct_mono qs gpos gclose
  apply lt_of_pow_lt_pow W
  apply Naturals.lt_of_mul_lt_mul_right (v := (partProduct (fun _ => 1) qs)^h)
  calc (partProduct cnt ps)^W * (partProduct (fun _ => 1) qs)^h
      ≤ partProduct wt ps ^ T * (partProduct (fun _ => 1) ps)^h * (partProduct (fun _ => 1) qs)^h :=
        Nat.mul_le_mul_right _ upper
    _ = partProduct wt ps ^ T * (partProduct (fun _ => 1) ps * partProduct (fun _ => 1) qs)^h := by
        rw [Naturals.mul_pow_eq, mul_assoc_nat]
    _ < partProduct wt qs ^ T := margin
    _ ≤ _ := lower

/-- The margin from a block gap: with `K·Bf^k < Bg^k`, `K` positive, and `k·j ≤ T`, `j > 0`,
`Bf^T·K^j < Bg^T`. -/
theorem margin_of_block {Bf Bg K k j T : Nat} (strong : K * Bf^k < Bg^k) (jp : 0 < j)
    (lo : k * j ≤ T) (Kpos : 0 < K) : Bf^T * K^j < Bg^T := by
  have gap : Bf < Bg := lt_of_pow_lt_pow k
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ Kpos) strong)
  obtain ⟨r, rfl⟩ := le_dest lo
  have e : Bf^(k*j + r) * K^j = (K * Bf^k)^j * Bf^r := by
    rw [Naturals.pow_add, ← pow_pow Bf k j, Naturals.mul_pow_eq K, Naturals.mul_right_comm ((Bf^k)^j),
      Nat.mul_comm (K^j)]
  rw [e, Naturals.pow_add, ← pow_pow Bg k j]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt gap) r))
    (Nat.mul_lt_mul_of_pos_right (pow_lt_pow_of_pos strong j jp)
      (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le Bf) gap)))

theorem mass_extend (P Q : Nat) (E : List Bool → Bool) : ∀ ws : List (List Bool),
    mass (Typicality.extend ws) (Typicality.weight P Q) E =
      P * mass ws (Typicality.weight P Q) (fun v => E (true :: v)) +
      Q * mass ws (Typicality.weight P Q) (fun v => E (false :: v))
  | [] => rfl
  | v :: ws => by
    change (if E (true :: v) = true then P * Typicality.weight P Q v else 0) +
        ((if E (false :: v) = true then Q * Typicality.weight P Q v else 0) +
          mass (Typicality.extend ws) (Typicality.weight P Q) E) =
      P * ((if E (true :: v) = true then Typicality.weight P Q v else 0) +
          mass ws (Typicality.weight P Q) (fun v => E (true :: v))) +
      Q * ((if E (false :: v) = true then Typicality.weight P Q v else 0) +
          mass ws (Typicality.weight P Q) (fun v => E (false :: v)))
    rw [mass_extend P Q E ws, entry_mul_left, entry_mul_left, Nat.mul_add, Nat.mul_add]
    exact (Nat.add_assoc _ _ _).symm.trans (Nat.add_add_add_comm _ _ _ _)

theorem split_bool {X : Type} (w : X → Nat) (e : X → Bool) (R : Bool → Nat) : ∀ xs : List X,
    mass xs (fun x => w x * R (e x)) (fun _ => true) =
      mass xs w e * R true + mass xs w (fun x => !e x) * R false
  | [] => by
    show 0 = 0 * R true + 0 * R false
    rw [Nat.zero_mul, Nat.zero_mul]
  | x :: xs => by
    change w x * R (e x) + mass xs (fun x => w x * R (e x)) (fun _ => true) =
      ((if e x = true then w x else 0) + mass xs w e) * R true +
      ((if (!e x) = true then w x else 0) + mass xs w (fun x => !e x)) * R false
    rw [split_bool w e R xs]
    cases e x
    · show w x * R false + (mass xs w e * R true + mass xs w (fun x => !e x) * R false) =
        (0 + mass xs w e) * R true + (w x + mass xs w (fun x => !e x)) * R false
      rw [Nat.zero_add, add_mul_split, Nat.add_left_comm]
    · show w x * R true + (mass xs w e * R true + mass xs w (fun x => !e x) * R false) =
        (w x + mass xs w e) * R true + (0 + mass xs w (fun x => !e x)) * R false
      rw [Nat.zero_add, add_mul_split, Nat.add_assoc]

/-- **A class's image of independent draws is a two-outcome course** with the class's weight
and its complement's: an event of the image weighs over the courses of steps what it weighs over
`Typicality.courses` at those two weights. -/
theorem pushforward {X : Type} (xs : List X) (w : X → Nat) (e : X → Bool) :
    ∀ (T : Nat) (E : List Bool → Bool),
      mass (draws xs T) (drawWeight w) (fun c => E (c.map (fun s => e s.1))) =
        mass (Typicality.courses T) (Typicality.weight (mass xs w e) (mass xs w (fun x => !e x))) E
  | 0, _ => rfl
  | T + 1, E => by
    rw [draw_mass_succ]
    change mass xs (fun x => mass (draws xs T) (fun c => w x * drawWeight w c)
        (fun c => E (e x :: c.map (fun s => e s.1)))) (fun _ => true) =
      mass (Typicality.extend (Typicality.courses T))
        (Typicality.weight (mass xs w e) (mass xs w (fun x => !e x))) E
    rw [mass_extend]
    refine (mass_congr (e' := fun _ => true) (w' := fun x => w x * mass (Typicality.courses T)
        (Typicality.weight (mass xs w e) (mass xs w (fun x => !e x))) (fun v => E (e x :: v)))
        (fun x => ?_) xs).trans
      (split_bool w e (fun b => mass (Typicality.courses T)
        (Typicality.weight (mass xs w e) (mass xs w (fun x => !e x))) (fun v => E (b :: v))) xs)
    change mass (draws xs T) (fun c => w x * drawWeight w c)
      (fun c => E (e x :: c.map (fun s => e s.1))) = w x * _
    rw [mass_mul_left, pushforward xs w e T (fun v => E (e x :: v))]

theorem class_whole {X : Type} (xs : List X) (w : X → Nat) (e : X → Bool) :
    mass xs w e + mass xs w (fun x => !e x) = mass xs w (fun _ => true) :=
  (mass_split e w (fun _ => true) xs).symm

/-- **Chebyshev at a class**: the courses deviating at a class by `h` weigh, times `h·h`, at most
`T·W·W·W^T` (`ConditionalWeights.deviates_bound` through `pushforward`). -/
theorem deviation_mass {X : Type} (xs : List X) (w : X → Nat) (a : Part X) (h T : Nat) :
    mass (draws xs T) (drawWeight w) (dev xs w h a) * (h*h) ≤
      T * (mass xs w (fun _ => true) * mass xs w (fun _ => true) * mass xs w (fun _ => true) ^ T) := by
  have push := pushforward xs w a.1 T
    (deviates (mass xs w a.1) (mass xs w (fun x => !a.1 x)) h)
  refine Nat.le_trans (Nat.le_of_eq (congrArg (· * (h*h)) push)) ?_
  refine Nat.le_trans (deviates_bound _ _ h T) ?_
  rw [class_whole]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (class_whole xs w a.1)))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (class_whole xs w a.1)))

theorem total_const {α : Type} (c : Nat) : ∀ l : List α, total l (fun _ => c) = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => (congrArg (c + ·) (total_const c l)).trans
      ((Nat.add_comm _ _).trans (Nat.succ_mul _ c).symm)

/-- **The union over classes**: the courses deviating at some listed class weigh, times `h·h`,
at most the number of classes times `T·W·W·W^T` (`SurvivingDraws.mass_any_le`). -/
theorem union_deviation {X : Type} (xs : List X) (w : X → Nat) (cs : List (Part X)) (h T : Nat) :
    mass (draws xs T) (drawWeight w) (fun c => cs.any (fun a => dev xs w h a c)) * (h*h) ≤
      cs.length * (T * (mass xs w (fun _ => true) * mass xs w (fun _ => true) *
        mass xs w (fun _ => true) ^ T)) :=
  calc mass (draws xs T) (drawWeight w) (fun c => cs.any (fun a => dev xs w h a c)) * (h*h)
      ≤ total cs (fun a => mass (draws xs T) (drawWeight w) (dev xs w h a)) * (h*h) :=
        Nat.mul_le_mul_right _ (mass_any_le (draws xs T) (drawWeight w) cs (fun a c => dev xs w h a c))
    _ = total cs (fun a => mass (draws xs T) (drawWeight w) (dev xs w h a) * (h*h)) :=
        (total_times _ _ cs).symm
    _ ≤ total cs (fun _ => T * (mass xs w (fun _ => true) * mass xs w (fun _ => true) *
          mass xs w (fun _ => true) ^ T)) :=
        total_le cs (fun a _ => deviation_mass xs w a h T)
    _ = _ := total_const _ cs

theorem close_of_not_deviates (P Q h : Nat) (v : List Bool) (nd : deviates P Q h v = false) :
    Typicality.ones v * (P+Q) ≤ P * v.length + h ∧ P * v.length ≤ Typicality.ones v * (P+Q) + h := by
  have nd' : (decide (Q * Typicality.ones v + h ≤ P * Typicality.zeros v) ||
      decide (P * Typicality.zeros v + h ≤ Q * Typicality.ones v)) = false := nd
  have nA : ¬ (Q * Typicality.ones v + h ≤ P * Typicality.zeros v) := fun a => by
    rw [decide_eq_true a] at nd'
    exact Bool.noConfusion nd'
  have nB : ¬ (P * Typicality.zeros v + h ≤ Q * Typicality.ones v) := fun b => by
    rw [decide_eq_true b, ChanceFloors.or_true] at nd'
    exact Bool.noConfusion nd'
  have lA : P * Typicality.zeros v < Q * Typicality.ones v + h := Nat.gt_of_not_le nA
  have lB : Q * Typicality.ones v < P * Typicality.zeros v + h := Nat.gt_of_not_le nB
  have len := Typicality.ones_add_zeros v
  constructor
  · calc Typicality.ones v * (P+Q) = P * Typicality.ones v + Q * Typicality.ones v := by
          rw [Nat.mul_add, Nat.mul_comm (Typicality.ones v) P, Nat.mul_comm (Typicality.ones v) Q]
      _ ≤ P * Typicality.ones v + (P * Typicality.zeros v + h) :=
          Nat.add_le_add_left (Nat.le_of_lt lB) _
      _ = P * v.length + h := by rw [← len, Nat.mul_add, Nat.add_assoc]
  · calc P * v.length = P * Typicality.ones v + P * Typicality.zeros v := by rw [← len, Nat.mul_add]
      _ ≤ P * Typicality.ones v + (Q * Typicality.ones v + h) :=
          Nat.add_le_add_left (Nat.le_of_lt lA) _
      _ = Typicality.ones v * (P+Q) + h := by
          rw [← Nat.add_assoc, Nat.mul_add (Typicality.ones v) P Q,
            Nat.mul_comm (Typicality.ones v) P, Nat.mul_comm (Typicality.ones v) Q]

theorem close_class {X : Type} {xs : List X} {w : X → Nat} {h T : Nat} {a : Part X}
    {c : List (X × Unit)} (mem : c ∈ draws xs T) (nd : dev xs w h a c = false) :
    hits a.1 c * mass xs w (fun _ => true) ≤ mass xs w a.1 * T + h ∧
      mass xs w a.1 * T ≤ hits a.1 c * mass xs w (fun _ => true) + h := by
  have close := close_of_not_deviates _ _ h _ nd
  rw [class_whole, length_map, (draw_support xs T mem).1] at close
  exact close

theorem cancel_square {T M A J L V Q : Nat} (hMA : M ≤ A) (hA : A * J ≤ L * (T * V))
    (hTT : T * T ≤ Q * J) (hJ : 0 < J) : T * M ≤ Q * (L * V) := by
  apply Nat.le_of_mul_le_mul_right (c := J) _ hJ
  calc T * M * J ≤ T * A * J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left T hMA)
    _ = T * (A * J) := mul_assoc_nat _ _ _
    _ ≤ T * (L * (T * V)) := Nat.mul_le_mul_left T hA
    _ = T * T * (L * V) := by rw [mul_turn L T V, ← mul_assoc_nat T T]
    _ ≤ Q * J * (L * V) := Nat.mul_le_mul_right _ hTT
    _ = Q * (L * V) * J := Naturals.mul_right_comm Q J (L * V)

/-- **A finite-alphabet typical order.** Steps are drawn independently from a listed alphabet
`xs` with natural weights `w`. Two step factors `f` and `g` are each read through finitely many
classes with positive factors (`f = partFactor ps`, `g = partFactor qs` on the alphabet). If the
geometric block of `f` is strictly below that of `g`, the courses of `T` steps on which the
product of `g` is at most the product of `f` weigh at most `C/T` of the whole, for one `C` and
every `T`. This extends `RuinAndTime.typical_order` from two outcomes to any listed alphabet, at
the cost of positive factors (where `typical_order` allows zero ones): `typical_order` at positive
factors is the case `xs = bits` with the classes "win" and "loss", derived through `pushforward`
in `typical_order_positive`. -/
theorem typical_order_parts {X : Type} (xs : List X) (w f g : X → Nat) (ps qs : List (Part X))
    (fp : ∀ x, x ∈ xs → f x = partFactor ps x) (gq : ∀ x, x ∈ xs → g x = partFactor qs x)
    (fpos : ∀ a, a ∈ ps → 0 < a.2) (gpos : ∀ a, a ∈ qs → 0 < a.2)
    (gap : block f w xs < block g w xs) :
    ∃ C, ∀ T, T * mass (draws xs T) (drawWeight w)
        (fun c => decide (drawWeight g c ≤ drawWeight f c)) ≤ C * mass xs w (fun _ => true) ^ T := by
  rw [(block_congr_mem w fp).trans (block_partFactor ps w xs),
    (block_congr_mem w gq).trans (block_partFactor qs w xs)] at gap
  have Kpos : 0 < partProduct (fun _ => 1) ps * partProduct (fun _ => 1) qs :=
    Nat.mul_pos (partProduct_pos _ ps fpos) (partProduct_pos _ qs gpos)
  obtain ⟨k, hk⟩ := powers_outgrow (partProduct (fun e => mass xs w e) ps)
    (partProduct (fun _ => 1) ps * partProduct (fun _ => 1) qs)
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at hk
  have strong := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_left (Nat.succ_le_of_lt gap) k)
  have kp : 0 < k := by
    cases k with
    | zero =>
      have one : partProduct (fun _ => 1) ps * partProduct (fun _ => 1) qs * 1 < 1 := strong
      rw [Nat.mul_one] at one
      exact absurd (Nat.lt_of_lt_of_le Kpos (Nat.le_of_lt_succ one)) (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  refine ⟨k + k * k * (2 * 2) * ((ps ++ qs).length *
    (mass xs w (fun _ => true) * mass xs w (fun _ => true))), fun T => ?_⟩
  obtain ⟨j, lo, hi⟩ := RuinAndTime.bracket k kp T
  have all_le : mass (draws xs T) (drawWeight w) (fun c => decide (drawWeight g c ≤ drawWeight f c)) ≤
      mass xs w (fun _ => true) ^ T :=
    Nat.le_trans (Becoming.mass_mono _ (fun _ _ _ => rfl)) (Nat.le_of_eq (whole_draws w xs T))
  cases j with
  | zero =>
    have short : T ≤ k := by
      have h := Nat.le_of_lt hi
      rw [Nat.zero_add, Nat.mul_one] at h
      exact h
    exact Nat.le_trans (Nat.mul_le_mul short all_le)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  | succ j =>
    have margin := margin_of_block strong (Nat.succ_pos j) lo Kpos
    have incl : mass (draws xs T) (drawWeight w) (fun c => decide (drawWeight g c ≤ drawWeight f c)) ≤
        mass (draws xs T) (drawWeight w) (fun c => (ps ++ qs).any (fun a => dev xs w (j+1) a c)) := by
      apply Becoming.mass_mono
      intro c mem rev
      cases hany : (ps ++ qs).any (fun a => dev xs w (j+1) a c) with
      | true => exact hany
      | false =>
        have nd : ∀ a, a ∈ ps ++ qs → dev xs w (j+1) a c = false := fun a am => by
          cases hd : dev xs w (j+1) a c with
          | false => rfl
          | true =>
            have := ListTests.any_true_iff (p := fun a => dev xs w (j+1) a c) |>.mpr ⟨a, am, hd⟩
            exact Bool.noConfusion (hany.symm.trans this)
        have below := below_if_close ps qs (mass xs w (fun _ => true)) T (j+1) (fun e => hits e c)
          (fun e => mass xs w e) fpos gpos
          (fun a am => (close_class mem (nd a (mem_append_of_left qs am))).1)
          (fun a am => (close_class mem (nd a (mem_append_of_right ps am))).2) margin
        rw [← drawWeight_partFactor, ← drawWeight_partFactor,
          ← drawWeight_congr_mem fp c (draw_support xs T mem).2,
          ← drawWeight_congr_mem gq c (draw_support xs T mem).2] at below
        exact absurd (of_decide_eq_true rev) (Nat.not_le_of_lt below)
    have union := union_deviation xs w (ps ++ qs) (j+1) T
    have Tle : T ≤ k * (2 * (j+1)) := Nat.le_trans (Nat.le_of_lt hi)
      (Nat.mul_le_mul_left k (Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos j) (j+1))
        (Nat.le_of_eq (Nat.two_mul (j+1)).symm)))
    have TT : T * T ≤ k * k * (2 * 2) * ((j+1) * (j+1)) := by
      refine Nat.le_trans (Nat.mul_self_le_mul_self Tle) (Nat.le_of_eq ?_)
      rw [Naturals.mul_mul_mul_comm k (2 * (j+1)) k (2 * (j+1)),
        Naturals.mul_mul_mul_comm 2 (j+1) 2 (j+1), ← mul_assoc_nat (k * k)]
    have main := cancel_square incl union TT (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j))
    refine Nat.le_trans main (Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ k)))
    rw [← mul_assoc_nat ((ps ++ qs).length) (mass xs w (fun _ => true) * mass xs w (fun _ => true)),
      ← mul_assoc_nat (k * k * (2 * 2))]

/-- A course's product of two-outcome factors is `Typicality.weight` of its outcomes. -/
theorem drawWeight_bits (a b : Nat) : ∀ c : List (Bool × Unit),
    drawWeight (bit a b) c = Typicality.weight a b (c.map (fun s => s.1))
  | [] => rfl
  | (true, _) :: c => congrArg (a * ·) (drawWeight_bits a b c)
  | (false, _) :: c => congrArg (b * ·) (drawWeight_bits a b c)

/-- A two-outcome factor read through the classes "win" and "loss". -/
theorem bit_parts (a b : Nat) :
    ∀ x, x ∈ bits → bit a b x = partFactor [((fun y => y), a), ((fun y => !y), b)] x
  | true, _ => by
    show a = a ^ 1 * (b ^ 0 * 1)
    exact ((Nat.mul_one (1 * a)).trans (Nat.one_mul a)).symm
  | false, _ => by
    show b = a ^ 0 * (b ^ 1 * 1)
    exact ((Nat.one_mul _).trans ((Nat.mul_one (1 * b)).trans (Nat.one_mul b))).symm

theorem bit_parts_pos {a b : Nat} (ap : 0 < a) (bp : 0 < b) :
    ∀ x, x ∈ [((fun y : Bool => y), a), ((fun y : Bool => !y), b)] → 0 < x.2
  | _, .head _ => ap
  | _, .tail _ (.head _) => bp

/-- **`RuinAndTime.typical_order` at positive factors is a case of `typical_order_parts`**: the
alphabet `bits`, the classes "win" and "loss", and the course of outcomes read back through
`pushforward`. Premises: `u, d, v, z > 0` and `G p q u d < G p q v z`. -/
theorem typical_order_positive (p q u d v z : Nat) (up : 0 < u) (dp : 0 < d) (vp : 0 < v)
    (zp : 0 < z) (gap : RuinAndTime.G p q u d < RuinAndTime.G p q v z) :
    ∃ C, ∀ n, n * RuinAndTime.mass p q n
        (fun w => decide (Typicality.weight v z w ≤ Typicality.weight u d w)) ≤ C * (p+q)^n := by
  have gap' : block (bit u d) (bit p q) bits < block (bit v z) (bit p q) bits := by
    show u ^ p * (d ^ q * 1) < v ^ p * (z ^ q * 1)
    rw [Nat.mul_one, Nat.mul_one]
    exact gap
  obtain ⟨C, bound⟩ := typical_order_parts bits (bit p q) (bit u d) (bit v z)
    [((fun y => y), u), ((fun y => !y), d)] [((fun y => y), v), ((fun y => !y), z)]
    (bit_parts u d) (bit_parts v z) (bit_parts_pos up dp) (bit_parts_pos vp zp) gap'
  refine ⟨C, fun n => ?_⟩
  let E := fun w : List Bool => decide (Typicality.weight v z w ≤ Typicality.weight u d w)
  have push := pushforward bits (bit p q) (fun y => y) n E
  have mq : mass bits (bit p q) (fun x => !(fun y : Bool => y) x) = q := Nat.zero_add q
  rw [mq] at push
  have same : RuinAndTime.mass p q n E = mass (draws bits n) (drawWeight (bit p q))
      (fun c => decide (drawWeight (bit v z) c ≤ drawWeight (bit u d) c)) :=
    push.symm.trans (mass_congr (fun c => by rw [drawWeight_bits v z c, drawWeight_bits u d c]) _)
  rw [same]
  exact bound n

/-! ## (iii) Typical growth raised -/

theorem scaled_course {X : Type} (a : Nat) (f : X → Nat) :
    ∀ c : List (X × Unit), drawWeight (fun x => a * f x) c = a ^ c.length * drawWeight f c
  | [] => rfl
  | s :: c => by
    change a * f s.1 * drawWeight (fun x => a * f x) c = a ^ (c.length + 1) * (f s.1 * drawWeight f c)
    rw [scaled_course a f c, Nat.pow_succ, Naturals.mul_mul_mul_comm a (f s.1) (a ^ c.length),
      Nat.mul_comm (a ^ c.length) a]

theorem const_course {X : Type} (a : Nat) :
    ∀ c : List (X × Unit), drawWeight (fun _ => a) c = a ^ c.length
  | [] => rfl
  | _ :: c => by
    change a * drawWeight (fun _ => a) c = a ^ (c.length + 1)
    rw [const_course a c, Nat.pow_succ, Nat.mul_comm]

/-- Classes by the value of a count `σ` below `K`, the class `σ = k` contributing `G k`. -/
def classes {X : Type} (σ : X → Nat) (G : Nat → Nat) (K : Nat) : List (Part X) :=
  (Undecided.upto K).map (fun k => (fun x => decide (σ x = k), G k))

theorem classes_above {X : Type} (σ : X → Nat) (G : Nat → Nat) (x : X) :
    ∀ K, K ≤ σ x → partFactor (classes σ G K) x = 1
  | 0, _ => rfl
  | K + 1, le => by
    change G K ^ (decide (σ x = K)).toNat * partFactor (classes σ G K) x = 1
    rw [decide_eq_false (fun (e : σ x = K) => by rw [e] at le; exact Nat.lt_irrefl K le),
      classes_above σ G x K (Nat.le_of_succ_le le)]
    rfl

theorem classes_at {X : Type} (σ : X → Nat) (G : Nat → Nat) (x : X) :
    ∀ K, σ x < K → partFactor (classes σ G K) x = G (σ x)
  | 0, lt => absurd lt (Nat.not_lt_zero _)
  | K + 1, lt => by
    change G K ^ (decide (σ x = K)).toNat * partFactor (classes σ G K) x = G (σ x)
    by_cases h : σ x = K
    · rw [decide_eq_true h, classes_above σ G x K (Nat.le_of_eq h.symm), h]
      exact (Nat.mul_one (1 * G K)).trans (Nat.one_mul (G K))
    · have below : σ x < K := match Nat.lt_or_ge (σ x) K with
        | .inl b => b
        | .inr ge => absurd (Nat.le_antisymm (Nat.le_of_lt_succ lt) ge) h
      rw [decide_eq_false h, classes_at σ G x K below]
      exact Nat.one_mul _

theorem classes_pos {X : Type} (σ : X → Nat) (G : Nat → Nat) (K : Nat) (pos : ∀ k, 0 < G k) :
    ∀ a, a ∈ classes σ G K → 0 < a.2 := fun _ mem =>
  match ListTests.mem_map_iff.mp mem with
  | ⟨k, _, eq⟩ => eq ▸ pos k

theorem pooled_parts (u d n : Nat) {t : Step} (mem : t ∈ tuples n) :
    pooled u d t = partFactor (classes wins (fun k => u * k + d * (n - k)) (n+1)) t := by
  rw [classes_at wins _ t (n+1) (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq (bearers mem))))]
  unfold pooled
  rw [← bearers mem, Naturals.add_sub_cancel_left]

theorem first_lt : ∀ t : Step, first t < 2
  | [] => Nat.succ_pos 1
  | (true, _) :: _ => Nat.lt_succ_self 1
  | (false, _) :: _ => Nat.succ_pos 1

theorem lone_parts (u d m : Nat) {t : Step} (mem : t ∈ tuples (m+1)) :
    (m+1) * lone u d t =
      partFactor (classes first (fun k => (m+1) * (if k = 1 then u else d)) 2) t := by
  rw [classes_at first _ t 2 (first_lt t)]
  match t, (draw_support bits (m+1) mem).1 with
  | (true, _) :: _, _ => rfl
  | (false, _) :: _, _ => rfl

/-- **Pooling raises typical growth.** With `n = m + 2` bearers on independent draws, positive
weights `p`, `q`, and positive factors `u ≠ d`, the courses of `T` steps on which the pooled
member's holding (the pooled product over `n^T`) is at most the first bearer's own weigh at most
`C/T` of the whole, for one `C` and every `T`: the pooled member is ahead on a share tending to
one. This is `typical_order_parts` at the gap `block_raised`, with the lone factor read through
the classes "first bearer wins" and "loses" and the pooled factor through the number of wins. -/
theorem pooled_ahead (p q u d m : Nat) (pp : 0 < p) (qp : 0 < q) (up : 0 < u) (dp : 0 < d)
    (ne : u ≠ d) :
    ∃ C, ∀ T, T * mass (groups (m+1+1) T) (groupWeight p q)
        (fun c => decide (drawWeight (pooled u d) c ≤ (m+1+1)^T * drawWeight (lone u d) c)) ≤
      C * ((p+q)^(m+1+1))^T := by
  obtain ⟨C, bound⟩ := typical_order_parts (tuples (m+1+1)) (stepWeight p q)
    (fun t => (m+1+1) * lone u d t) (pooled u d)
    (classes first (fun k => (m+1+1) * (if k = 1 then u else d)) 2)
    (classes wins (fun k => u * k + d * (m+1+1 - k)) (m+1+1+1))
    (fun _ mem => lone_parts u d (m+1) mem) (fun _ mem => pooled_parts u d (m+1+1) mem)
    (classes_pos _ _ 2 (fun k => by
      by_cases h : k = 1
      · rw [if_pos h]; exact Nat.mul_pos (Nat.succ_pos _) up
      · rw [if_neg h]; exact Nat.mul_pos (Nat.succ_pos _) dp))
    (classes_pos _ _ _ (fun k => match k with
      | 0 => Nat.lt_of_lt_of_le (Nat.mul_pos dp (Nat.succ_pos (m+1))) (Nat.le_add_left _ _)
      | k + 1 => Nat.lt_of_lt_of_le (Nat.mul_pos up (Nat.succ_pos k)) (Nat.le_add_right _ _)))
    (block_raised p q u d m pp qp up dp ne)
  refine ⟨C, fun T => ?_⟩
  have same : mass (groups (m+1+1) T) (groupWeight p q)
      (fun c => decide (drawWeight (pooled u d) c ≤ (m+1+1)^T * drawWeight (lone u d) c)) =
      mass (groups (m+1+1) T) (groupWeight p q)
      (fun c => decide (drawWeight (pooled u d) c ≤ drawWeight (fun t => (m+1+1) * lone u d t) c)) :=
    mass_congr_mem (fun c mem => by rw [scaled_course, (draw_support _ T mem).1])
  rw [same]
  exact Nat.le_trans (bound T)
    (Nat.le_of_eq (congrArg (fun z => C * z ^ T) (whole_draws (bit p q) bits (m+1+1))))

/-- **The witness grows typically once three pool.** At `(u, d) = (15, 6)`, `p = q = 1`, three
bearers: the courses of `T` steps on which the pooled member's holding is at most holding `10`
(the pooled product at most `30^T`) weigh at most `C/T` of the whole. Read with `lone_ruined`
(on `RuinAndTime`'s one-bearer courses, not `groups 3 T`; that a bearer's view of the group course
is the one-bearer course is not proved here, so the joined sentence is a reading): the stake that
takes each bearer alone below every fraction of its start takes the pooled member above its start
on a share tending to one. -/
theorem pooled_grows_witness :
    ∃ C, ∀ T, T * mass (groups 3 T) (groupWeight 1 1)
        (fun c => decide (drawWeight (pooled 15 6) c ≤ (3 * 10)^T)) ≤
      C * ((1+1)^3)^T := by
  obtain ⟨C, bound⟩ := typical_order_parts (tuples 3) (stepWeight 1 1)
    (fun _ => 3 * 10) (pooled 15 6) [((fun _ => true), 3 * 10)]
    (classes wins (fun k => 15 * k + 6 * (3 - k)) (3+1))
    (fun _ _ => rfl) (fun _ mem => pooled_parts 15 6 3 mem)
    (fun a mem => match a, mem with
      | _, .head _ => by decide)
    (classes_pos _ _ _ (fun k => match k with
      | 0 => by decide
      | k + 1 => Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.succ_pos k)) (Nat.le_add_right _ _)))
    sign_turns.2.2
  refine ⟨C, fun T => ?_⟩
  have same : mass (groups 3 T) (groupWeight 1 1)
      (fun c => decide (drawWeight (pooled 15 6) c ≤ (3 * 10)^T)) =
      mass (groups 3 T) (groupWeight 1 1)
      (fun c => decide (drawWeight (pooled 15 6) c ≤ drawWeight (fun _ => 3 * 10) c)) :=
    mass_congr_mem (fun c mem => by rw [const_course, (draw_support _ T mem).1])
  rw [same]
  exact Nat.le_trans (bound T)
    (Nat.le_of_eq (congrArg (fun z => C * z ^ T) (whole_draws (bit 1 1) bits 3)))

/-! ## Walls -/

theorem block_congr_pow {X : Type} {f g w : X → Nat} :
    ∀ {xs : List X}, (∀ x, x ∈ xs → f x ^ w x = g x ^ w x) → block f w xs = block g w xs
  | [], _ => rfl
  | x :: xs, same => by
    change f x ^ w x * block f w xs = g x ^ w x * block g w xs
    rw [same x (.head _), block_congr_pow (fun y m => same y (.tail _ m))]

theorem lone_same (u : Nat) : ∀ t : Step, 0 < t.length → lone u u t = u
  | [], pos => absurd pos (Nat.lt_irrefl 0)
  | (true, _) :: _, _ => rfl
  | (false, _) :: _, _ => rfl

theorem succ_not_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem lone_uniform (u d : Nat) : ∀ t : Step, 0 < t.length →
    (losses t = 0 → lone u d t = u) ∧ (wins t = 0 → lone u d t = d)
  | [], pos => absurd pos (Nat.lt_irrefl 0)
  | (true, _) :: _, _ => ⟨fun _ => rfl, fun h => absurd h (succ_not_zero _)⟩
  | (false, _) :: _, _ => ⟨fun h => absurd h (succ_not_zero _), fun _ => rfl⟩

/-- At `q = 0` a step with a loss weighs nothing. -/
theorem loss_or_null (p : Nat) : ∀ t : Step, losses t = 0 ∨ stepWeight p 0 t = 0
  | [] => .inl rfl
  | (true, _) :: t => match loss_or_null p t with
    | .inl h => .inl h
    | .inr h => .inr ((congrArg (p * ·) h).trans (Nat.mul_zero p))
  | (false, _) :: _ => .inr (Nat.zero_mul _)

/-- At `p = 0` a step with a win weighs nothing. -/
theorem win_or_null (q : Nat) : ∀ t : Step, wins t = 0 ∨ stepWeight 0 q t = 0
  | [] => .inl rfl
  | (true, _) :: _ => .inr (Nat.zero_mul _)
  | (false, _) :: t => match win_or_null q t with
    | .inl h => .inl h
    | .inr h => .inr ((congrArg (q * ·) h).trans (Nat.mul_zero q))

theorem length_pos {m : Nat} {t : Step} (mem : t ∈ tuples (m+1)) : 0 < t.length := by
  rw [(draw_support bits (m+1) mem).1]
  exact Nat.succ_pos m

/-- **Wall for `block_raised` at `u = d`, in general**: for any number of bearers and any step
weights, the pooled block equals the block of `n` times the lone factor (pointwise
`pooled u u t = n·u`). -/
theorem equal_blocks_same (p q u m : Nat) :
    block (fun t => (m+1) * lone u u t) (stepWeight p q) (tuples (m+1)) =
      block (pooled u u) (stepWeight p q) (tuples (m+1)) :=
  block_congr_mem _ (fun t mem => by
    show (m+1) * lone u u t = u * wins t + u * losses t
    rw [← Nat.mul_add, bearers mem, lone_same u t (length_pos mem), Nat.mul_comm])

/-- **Wall for `block_raised` at `p·q = 0`, in general**: with `p = 0` or `q = 0`, for any number
of bearers and any factors, the pooled block equals the block of `n` times the lone factor (only
the all-loss, or all-win, step has positive weight, and on it `pooled = n` times the lone
factor). -/
theorem equal_blocks_one_sided (p q u d m : Nat) (zero : p = 0 ∨ q = 0) :
    block (fun t => (m+1) * lone u d t) (stepWeight p q) (tuples (m+1)) =
      block (pooled u d) (stepWeight p q) (tuples (m+1)) := by
  cases zero with
  | inr q0 =>
    subst q0
    refine block_congr_pow (fun t mem => ?_)
    show ((m+1) * lone u d t) ^ stepWeight p 0 t = (u * wins t + d * losses t) ^ stepWeight p 0 t
    cases loss_or_null p t with
    | inl h =>
      have w : wins t = m+1 := by
        have e := bearers mem
        rw [h, Nat.add_zero] at e
        exact e
      rw [(lone_uniform u d t (length_pos mem)).1 h, w, h, Nat.mul_zero, Nat.mul_comm (m+1) u]
      exact rfl
    | inr h => rw [h, Nat.pow_zero, Nat.pow_zero]
  | inl p0 =>
    subst p0
    refine block_congr_pow (fun t mem => ?_)
    show ((m+1) * lone u d t) ^ stepWeight 0 q t = (u * wins t + d * losses t) ^ stepWeight 0 q t
    cases win_or_null q t with
    | inl h =>
      have l : losses t = m+1 := by
        have e := bearers mem
        rw [h, Nat.zero_add] at e
        exact e
      rw [(lone_uniform u d t (length_pos mem)).2 h, l, h, Nat.mul_zero, Nat.zero_add,
        Nat.mul_comm (m+1) d]
    | inr h => rw [h, Nat.pow_zero, Nat.pow_zero]

/-- **Wall for `block_raised` with one bearer, in general**: pooling alone changes nothing, for
any factors and step weights. -/
theorem equal_blocks_one (p q u d : Nat) :
    block (fun t => 1 * lone u d t) (stepWeight p q) (tuples 1) =
      block (pooled u d) (stepWeight p q) (tuples 1) :=
  block_congr_mem _ (fun t mem => by
    show 1 * lone u d t = u * wins t + d * losses t
    match t, (draw_support bits 1 mem).1 with
    | [], h => exact absurd h.symm (succ_not_zero 0)
    | _ :: _ :: r, h => exact absurd (Nat.succ.inj h) (succ_not_zero r.length)
    | [(true, _)], _ =>
      show 1 * u = u * 1 + d * 0
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    | [(false, _)], _ =>
      show 1 * d = u * 0 + d * 1
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.zero_add])

/-- **Walls for `block_raised`, at instances**: at one instance each of `u = d`, `q = 0` and one
bearer the blocks are equal (each holds in general: `equal_blocks_same`, `equal_blocks_one_sided`,
`equal_blocks_one`); at one instance of `d = 0`, both are `0`. In counts, a holder at `(10, 10)`
pooled with `(16, 5)` multiplies by `26` or `15` per pair, by the second bearer's draw alone; their
two-outcome block, `G 1 1 26 15 = 390`, is below the holder's `20·20` (the reduction to the second
bearer's draw is argued, not modelled here: `pooled` has exchangeable bearers only). -/
theorem raised_walls :
    block (fun t => 2 * lone 3 3 t) (stepWeight 1 1) (tuples 2) =
      block (pooled 3 3) (stepWeight 1 1) (tuples 2) ∧
    block (fun t => 2 * lone 3 1 t) (stepWeight 1 0) (tuples 2) =
      block (pooled 3 1) (stepWeight 1 0) (tuples 2) ∧
    block (fun t => 1 * lone 3 1 t) (stepWeight 1 1) (tuples 1) =
      block (pooled 3 1) (stepWeight 1 1) (tuples 1) ∧
    block (fun t => 2 * lone 3 0 t) (stepWeight 1 1) (tuples 2) = 0 ∧
    block (pooled 3 0) (stepWeight 1 1) (tuples 2) = 0 ∧
    RuinAndTime.G 1 1 (10 + 16) (10 + 5) < RuinAndTime.G 1 1 (2 * 10) (2 * 10) := by
  decide

/-- **Wall for `ruin_in_time`**: with `q = 0` (and `d = 0`, `u > 0`), for any number of bearers,
the pooled group keeps a positive holding on the whole weight at every horizon `T`
(`ruin_deferred` at `q = 0`), so the conclusion of `ruin_in_time` fails (already at `r = 1`):
ruin in time needs a positive weight of all-at-once loss. -/
theorem ruin_wall (p u m : Nat) (up : 0 < u) :
    (∀ T, mass (groups (m+1) T) (groupWeight p 0) (fun c => decide (0 < drawWeight (pooled u 0) c)) =
      mass (groups (m+1) T) (groupWeight p 0) (fun _ => true)) ∧
    ¬ ∀ r : Nat, ∃ N, ∀ T, N ≤ T →
      r * mass (groups (m+1) T) (groupWeight p 0) (fun c => decide (0 < drawWeight (pooled u 0) c)) <
        mass (groups (m+1) T) (groupWeight p 0) (fun _ => true) := by
  have all : ∀ T, mass (groups (m+1) T) (groupWeight p 0)
      (fun c => decide (0 < drawWeight (pooled u 0) c)) =
      mass (groups (m+1) T) (groupWeight p 0) (fun _ => true) := fun T => by
    rw [(ruin_deferred p 0 u m T up).1, (ruin_deferred p 0 u m T up).2.2,
      show (0:Nat)^(m+1) = 0 from (Nat.pow_succ 0 m).trans (Nat.mul_zero _), Nat.sub_zero]
  refine ⟨all, fun late => ?_⟩
  obtain ⟨N, hN⟩ := late 1
  have h := hN N (Nat.le_refl N)
  rw [all N, Nat.one_mul] at h
  exact Nat.lt_irrefl _ h

end PooledDraws
end Becoming
