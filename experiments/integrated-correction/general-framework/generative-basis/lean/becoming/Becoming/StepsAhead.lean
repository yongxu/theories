import Becoming.Frequency
import Becoming.ReadInTime

/-!
# Steps ahead: when one multiplying count outgrows another, and when a share is kept

Let two positive starting counts multiply exactly by natural numbers `u t` and `v t`, with
`0 < v t ≤ u t` at every step. A strict step has `v t < u t`. With `v` bounded at strict
steps, the first eventually exceeds every fixed multiple of the second exactly when strict steps
occur arbitrarily late (`outgrows_iff_ahead_without_end`). With `u` bounded there and a schedule
marking exactly those steps, the second keeps a share exactly when the count of marks is bounded
(`keepsShare_iff_ahead_bounded`). A kept share means `a t ≤ M * b t` at all times for a single
`M`. The two statements use one-sided bounds in opposite directions.

* **Product bounds from marked steps.** Write `c = Frequency.count on n`. If `a` multiplies by at
  least `u` and `b` by at most `v`, weak advantage off marks and `v i * p ≤ u i * q` on marks give
  `a 0 * b n * p ^ c ≤ a n * b 0 * q ^ c` (`cross_by_marks`). Weak advantage everywhere and
  `v i < u i`, `v i ≤ K` on marks give `a 0 * b n * (K+1)^c ≤ a n * b 0 * K^c`
  (`growth_by_steps_ahead`). For the upper bound, let `a` multiply by at most `u`, `b` by at
  least `v`, with `u i ≤ v i` off marks and `u i ≤ K`, `0 < v i` on marks. Swapping the counts
  gives `a n * b 0 ≤ a 0 * b n * K^c` (`spread_by_steps_ahead`). By application, where the ratios are defined
  these bounds give factors of at least `((K+1)/K)^c` and at most `K^c` relative to the initial ratio.
  With `0 < b 0` and `c ≤ B`, the first is within `a 0 * (K+1)^B` times the second
  (`within_of_marks_le`). For the one-condition case of `Becoming.carried_le_count`, the amount
  in `Frequency.SelfLoop.carried_eq` multiplies by `1 + M` on marks and one elsewhere.
  By application, its upper bound takes `b := 1`, `v := 1`, `K := 1 + M` in `spread_by_steps_ahead`.
* **Outgrowth.** Let the first count multiply by at least `u`, be initially present, and have
  positive multipliers. Let the second multiply by at most `v`. Under the factor hypotheses of
  `cross_by_marks` at every time, `q < p` and arbitrarily late marks give outgrowth even for
  unbounded multipliers (`outgrows_of_marked_factor`). Taking `p = K+1`, `q = K` gives
  `outgrows_of_ahead_without_end` under weak advantage everywhere and `v ≤ K` at strict steps.
  For the converse let the first count multiply by at most `u` and the second by at least `v`,
  with the second initially present and `v` positive. A search of a finite interval finds a strict
  step or bounds the end counts by a cross product (`ahead_or_kept`). Outgrowth therefore forces
  arbitrarily late strict steps (`ahead_without_end_of_outgrows`).
* **Share.** With the first initially present and its multipliers positive, weak advantage
  everywhere, the lower recursion for the first and the upper for the second, a kept share bounds
  the number of marks if each mark is strict with `v ≤ K` (`ahead_bounded_of_keepsShare`).
  With the reverse recursions, the second initially present, `u ≤ v` off marks and `u ≤ K`,
  `0 < v` on marks, a bounded mark count gives a kept share (`keepsShare_of_ahead_bounded`).
* **Counterexamples.** In `Converging.ahead_every_step_within_twice` the first multiplier
  exceeds the second by one at every step and the second multiplier is unbounded. In
  `Alternating.ahead_without_end_within_twice` the direction alternates with both multipliers
  bounded. Both have `first n ≤ 2 * second n` at every time. In
  `NoOffspring.outgrown_after_one_step_ahead` the second multiplier is zero at the first step.
  The first then outgrows the second with just one strict step.
* **Generations.** If no offspring leaves a Boolean kind and each in-kind parent leaves at least
  `k` offspring at a step, its next count is at least its present count times `k`
  (`kind_step_at_least`). If no offspring enters and every in-kind parent leaves at most `k`,
  the corresponding upper bound holds (`kind_step_at_most`). In
  `kinds_outgrow_of_ahead_without_end` these bounds supply the one-sided recursions for two kinds,
  with the first present initially, `0 < u t` and `v t ≤ u t` throughout, bounded `v` at strict
  steps, and arbitrarily late strict steps. Other kinds may be present.

The power threshold in `pow_outgrow_at` is `x*M` for a positive smaller base `x`;
`pow_outgrow_from` also covers the zero base. The long-run proofs use `count_reaches`,
whose converse is `Frequency.recurs_of_unbounded`. No schedule-tail dichotomy is used.
The counts are unsampled. Under mixed advantage the equivalences can fail, while the one-sided
upper product bound and the implication from outgrowth still hold under their stated hypotheses.

This module has no axiom.
-/

namespace Becoming

namespace StepsAhead

/-! ## Counts that multiply -/

/-- Each step multiplies the count `n` by at least that step's number `u t`. -/
def MultipliesAtLeast (n u : Nat → Nat) : Prop := ∀ t, n t * u t ≤ n (t + 1)

/-- Each step multiplies the count `n` by at most that step's number `u t`. -/
def MultipliesAtMost (n u : Nat → Nat) : Prop := ∀ t, n (t + 1) ≤ n t * u t

/-- Each step multiplies the count `n` by exactly that step's number `u t`: the offspring each
parent leaves at that step. -/
def Multiplies (n u : Nat → Nat) : Prop := ∀ t, n (t + 1) = n t * u t

/-- A count multiplying exactly multiplies by at least. -/
theorem Multiplies.atLeast {n u : Nat → Nat} (m : Multiplies n u) : MultipliesAtLeast n u :=
  fun t => Nat.le_of_eq (m t).symm

/-- A count multiplying exactly multiplies by at most. -/
theorem Multiplies.atMost {n u : Nat → Nat} (m : Multiplies n u) : MultipliesAtMost n u :=
  fun t => Nat.le_of_eq (m t)

/-- A count positive at the start that multiplies by at least positive numbers is positive at every
step. -/
theorem MultipliesAtLeast.pos {n u : Nat → Nat} (m : MultipliesAtLeast n u) (start : 0 < n 0)
    (alive : ∀ i, 0 < u i) : ∀ t, 0 < n t
  | 0 => start
  | t + 1 => Nat.lt_of_lt_of_le (Nat.mul_pos (MultipliesAtLeast.pos m start alive t) (alive t)) (m t)

/-- The schedule marking the steps at which the first number is strictly the larger: the steps at
which the first kind is ahead. -/
def ahead (u v : Nat → Nat) (t : Nat) : Bool := decide (v t < u t)

/-- `ahead u v` marks exactly the steps at which `v t < u t`. -/
theorem ahead_marks (u v : Nat → Nat) (t : Nat) : ahead u v t = true ↔ v t < u t :=
  ListTests.decide_true_iff

/-- The first count outgrows the second by every factor: for each factor `M`, from some step on the
first is more than `M` times the second. `SelectionHorizon.persistent_advantage_exceeds`
and `locked_strict_start_exceeds` give the bound at an explicit factor. In
`locked_threshold_exceeds_iff` the quantified proposition is the left side of the equivalence. -/
def Outgrows (a b : Nat → Nat) : Prop := ∀ M, ∃ t₀, ∀ t, t₀ ≤ t → M * b t < a t

/-- The second count keeps a share: the first never exceeds one fixed multiple of it. -/
def KeepsShare (a b : Nat → Nat) : Prop := ∃ M, ∀ t, a t ≤ M * b t

/-- A share kept refutes outgrowing, by the definitions: if the first count never exceeds `M` times
the second, it does not outgrow the second by the factor `M`. No premise on how the counts move. -/
theorem not_outgrows_of_keepsShare {a b : Nat → Nat} (kept : KeepsShare a b) : ¬ Outgrows a b :=
  fun outgrows => match kept with
    | ⟨M, within⟩ => match outgrows M with
      | ⟨t₀, past⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (past t₀ (Nat.le_refl t₀)) (within t₀))

/-- Steps of one sort that come without end are steps of every sort the first implies. -/
theorem without_end_of_imp {P Q : Nat → Prop} (imp : ∀ s, P s → Q s)
    (recurs : ∀ t, ∃ s, t ≤ s ∧ P s) (t : Nat) : ∃ s, t ≤ s ∧ Q s :=
  match recurs t with
  | ⟨s, le, yes⟩ => ⟨s, le, imp s yes⟩

/-- Two sorts of step that are the same at each step come without end together. -/
theorem without_end_congr {P Q : Nat → Prop} (same : ∀ s, P s ↔ Q s) :
    (∀ t, ∃ s, t ≤ s ∧ P s) ↔ ∀ t, ∃ s, t ≤ s ∧ Q s :=
  ⟨without_end_of_imp fun s => (same s).mp, without_end_of_imp fun s => (same s).mpr⟩

/-! ## One step -/

/-- From `small < large` and `small ≤ K`, one extra offspring per parent gives
`small * (K + 1) ≤ large * K`. -/
theorem ahead_factor {small large K : Nat} (strict : small < large) (bounded : small ≤ K) :
    small * (K + 1) ≤ large * K :=
  calc small * (K + 1) = small * K + small := Nat.mul_succ _ _
    _ ≤ small * K + K := Nat.add_le_add_left bounded _
    _ = (small + 1) * K := (Nat.succ_mul _ _).symm
    _ ≤ large * K := Nat.mul_le_mul_right _ strict

/-- One step of the lower bound on the cross ratio. From `a₀ * bₙ * P ≤ aₙ * b₀ * Q`, a step factor
`v * p ≤ u * q`, the first count multiplying by at least `u` (`aₙ * u ≤ aₙ'`) and the second by at
most `v` (`bₙ' ≤ bₙ * v`): `a₀ * bₙ' * (P * p) ≤ aₙ' * b₀ * (Q * q)`. -/
theorem growth_step {a₀ b₀ aₙ bₙ aₙ' bₙ' u v P Q p q : Nat} (prior : a₀ * bₙ * P ≤ aₙ * b₀ * Q)
    (factor : v * p ≤ u * q) (la : aₙ * u ≤ aₙ') (mb : bₙ' ≤ bₙ * v) :
    a₀ * bₙ' * (P * p) ≤ aₙ' * b₀ * (Q * q) :=
  calc a₀ * bₙ' * (P * p) ≤ a₀ * (bₙ * v) * (P * p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mb)
    _ = a₀ * bₙ * P * (v * p) :=
        (congrArg (· * (P * p)) (mul_assoc_nat a₀ bₙ v).symm).trans
          (Naturals.mul_mul_mul_comm (a₀ * bₙ) v P p)
    _ ≤ aₙ * b₀ * Q * (u * q) := Nat.mul_le_mul prior factor
    _ = aₙ * u * b₀ * (Q * q) :=
        (Naturals.mul_mul_mul_comm (aₙ * b₀) Q u q).trans
          (congrArg (· * (Q * q)) (Naturals.mul_right_comm aₙ b₀ u))
    _ ≤ aₙ' * b₀ * (Q * q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ la)

/-- One step of the upper bound on the cross ratio. From `aₙ * b₀ ≤ a₀ * bₙ * Q`, a step factor
`u ≤ v * q`, the first count multiplying by at most `u` (`aₙ' ≤ aₙ * u`) and the second by at least
`v` (`bₙ * v ≤ bₙ'`): `aₙ' * b₀ ≤ a₀ * bₙ' * (Q * q)`. -/
theorem spread_step {a₀ b₀ aₙ bₙ aₙ' bₙ' u v Q q : Nat} (prior : aₙ * b₀ ≤ a₀ * bₙ * Q)
    (factor : u ≤ v * q) (ma : aₙ' ≤ aₙ * u) (lb : bₙ * v ≤ bₙ') :
    aₙ' * b₀ ≤ a₀ * bₙ' * (Q * q) := by
  rw [Nat.mul_comm aₙ b₀, Nat.mul_comm a₀ bₙ] at prior
  have step := growth_step (P := 1) (p := 1)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) prior)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _)) factor) lb ma
  rw [Nat.mul_one (b₀ * aₙ'), Nat.mul_comm b₀ aₙ', Nat.mul_comm bₙ' a₀] at step
  exact step

/-! ## Product bounds on a marked prefix -/

/-- For counts multiplying by at least `u` and at most `v`, a factor inequality
`v i * p ≤ u i * q` at marks and weak advantage elsewhere accumulate over the prefix.
The product form also covers zero counts and zero factors. -/
theorem cross_by_marks {a b u v : Nat → Nat} {on : Nat → Bool} {p q n : Nat}
    (la : MultipliesAtLeast a u) (mb : MultipliesAtMost b v)
    (off : ∀ i, i < n → on i = false → v i ≤ u i)
    (mark : ∀ i, i < n → on i = true → v i * p ≤ u i * q) :
    a 0 * b n * p ^ Frequency.count on n ≤ a n * b 0 * q ^ Frequency.count on n := by
  induction n with
  | zero => exact Nat.le_refl (a 0 * b 0 * 1)
  | succ n ih =>
    have prior := ih (fun i lt => off i (Nat.lt_succ_of_lt lt))
      (fun i lt => mark i (Nat.lt_succ_of_lt lt))
    cases h : on n with
    | true =>
      rw [Frequency.count_succ_on h]
      exact growth_step prior (mark n (Nat.lt_succ_self n) h) (la n) (mb n)
    | false =>
      rw [Frequency.count_succ_off h]
      have step := growth_step prior (Nat.mul_le_mul_right 1 (off n (Nat.lt_succ_self n) h))
        (la n) (mb n)
      rw [Nat.mul_one (p ^ Frequency.count on n), Nat.mul_one (q ^ Frequency.count on n)] at step
      exact step

/-- **Growth is counted by the steps ahead (the lower bound).** Let `a` multiply by at least `u` and
`b` by at most `v`. Along the prefix before `n`, let `v i ≤ u i` at every step, and at every step
the schedule `on` marks let `v i < u i` and `v i ≤ K`. Then
`a 0 * b n * (K + 1) ^ c ≤ a n * b 0 * K ^ c`, `c := Frequency.count on n` the number of marked steps
before `n`. Where the ratios are defined, the relative growth factor is at least `((K + 1) / K) ^ c`. Only
one direction of "the schedule marks the steps ahead" is used. -/
theorem growth_by_steps_ahead {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (la : MultipliesAtLeast a u) (mb : MultipliesAtMost b v) (n : Nat)
    (never : ∀ i, i < n → v i ≤ u i)
    (strict : ∀ i, i < n → on i = true → v i < u i)
    (bounded : ∀ i, i < n → on i = true → v i ≤ K) :
    a 0 * b n * (K + 1) ^ Frequency.count on n ≤ a n * b 0 * K ^ Frequency.count on n :=
  cross_by_marks la mb (fun i lt _ => never i lt)
    (fun i lt yes => ahead_factor (strict i lt yes) (bounded i lt yes))

/-- **Spread is counted by the steps ahead (the upper bound).** Let `a` multiply by at most `u` and
`b` by at least `v`. Along the prefix before `n`, let `u i ≤ v i` at every step the schedule `on`
does not mark, and at every marked step let `u i ≤ K` and `0 < v i`. Then
`a n * b 0 ≤ a 0 * b n * K ^ c`, `c := Frequency.count on n`: where the ratios are defined, the relative growth factor is at most `K ^ c`. That the first is never behind is not used. -/
theorem spread_by_steps_ahead {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (ma : MultipliesAtMost a u) (lb : MultipliesAtLeast b v) (n : Nat)
    (rest : ∀ i, i < n → on i = false → u i ≤ v i)
    (bounded : ∀ i, i < n → on i = true → u i ≤ K)
    (positive : ∀ i, i < n → on i = true → 0 < v i) :
    a n * b 0 ≤ a 0 * b n * K ^ Frequency.count on n := by
  have bound := cross_by_marks (p := 1) (q := K) lb ma rest fun i lt yes =>
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one (u i)))
      (Nat.le_trans (bounded i lt yes) (Loops.le_mul_of_pos (positive i lt yes) K))
  rw [Nat.one_pow, Nat.mul_one, Nat.mul_comm (b 0) (a n), Nat.mul_comm (b n) (a 0)] at bound
  exact bound

/-- **Boundedly many steps ahead leave a fixed multiple.** Under the premises of
`spread_by_steps_ahead` with the second count positive at the start, where at most `B` steps before
`n` are marked, `a n ≤ a 0 * (K + 1) ^ B * b n`. The base `K + 1` needs no positivity of `K`. -/
theorem within_of_marks_le {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (ma : MultipliesAtMost a u) (lb : MultipliesAtLeast b v) (other : 0 < b 0) (n : Nat)
    (rest : ∀ i, i < n → on i = false → u i ≤ v i)
    (bounded : ∀ i, i < n → on i = true → u i ≤ K)
    (positive : ∀ i, i < n → on i = true → 0 < v i)
    {B : Nat} (few : Frequency.count on n ≤ B) : a n ≤ a 0 * (K + 1) ^ B * b n :=
  calc a n ≤ a n * b 0 :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ other)
    _ ≤ a 0 * b n * K ^ Frequency.count on n := spread_by_steps_ahead ma lb n rest bounded positive
    _ ≤ a 0 * b n * (K + 1) ^ B :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Loops.pow_le_pow_base (Nat.le_succ K) _)
          (Loops.pow_le_pow_exp (Nat.succ_pos K) few))
    _ = a 0 * (K + 1) ^ B * b n := Naturals.mul_right_comm _ _ _

/-! ## Helpers: powers, the count, the cancellation -/

/-- For positive `x < y`, every exponent at least `x * M` separates the powers by
the strict factor `M`. Bernoulli's product bound gives the rate directly. -/
theorem pow_outgrow_at {x y M g : Nat} (pos : 0 < x) (lt : x < y) (enough : x * M ≤ g) :
    M * x ^ g < y ^ g := by
  rw [← ReadInTime.powers_eq_pow, ← ReadInTime.powers_eq_pow]
  have strict : x * (M * powers x g) < x * powers (x + 1) g := calc
    x * (M * powers x g) = (x * M) * powers x g := (mul_assoc_nat _ _ _).symm
    _ < (x + g) * powers x g :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt enough (Nat.lt_add_of_pos_left pos))
        (powers_pos pos g)
    _ ≤ x * powers (x + 1) g := bernoulli_powers x g
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt strict (Nat.mul_le_mul_left x ge))
    (ReadInTime.powers_base_le lt g)

/-- The tail starts at `x * M` for a positive smaller base, or at one for a zero base. -/
theorem pow_outgrow_from {x y : Nat} (lt : x < y) (M : Nat) :
    ∃ G, ∀ g, G ≤ g → M * x ^ g < y ^ g := by
  cases x with
  | zero =>
    refine ⟨1, fun g after => ?_⟩
    cases g with
    | zero => exact absurd after (Nat.not_succ_le_zero 0)
    | succ g =>
      change M * (0 ^ g * 0) < y ^ (g + 1)
      rw [Nat.mul_zero, Nat.mul_zero]
      rw [← ReadInTime.powers_eq_pow]
      exact powers_pos lt _
  | succ x => exact ⟨(x + 1) * M, fun _ => pow_outgrow_at (Nat.succ_pos x) lt⟩

/-- **From some exponent on, the powers of `K + 1` pass every multiple of those of `K`.** For every
`M` and `K`, zero included, there is `G` with `M * K ^ g < (K + 1) ^ g` at every `g ≥ G`. The case
`y := K + 1` of `pow_outgrow_from`. -/
theorem powers_outgrow_from (M K : Nat) : ∃ G, ∀ g, G ≤ g → M * K ^ g < (K + 1) ^ g :=
  pow_outgrow_from (Nat.lt_succ_self K) M

/-- **A schedule that marks steps without end has an unbounded count.** The converse is
`Frequency.recurs_of_unbounded`. -/
theorem count_reaches {on : Nat → Bool} (recurs : ∀ t, ∃ s, t ≤ s ∧ on s = true) :
    ∀ G, ∃ n, G ≤ Frequency.count on n
  | 0 => ⟨0, Nat.zero_le _⟩
  | G + 1 => match count_reaches recurs G with
    | ⟨n, le⟩ => match recurs n with
      | ⟨s, after, yes⟩ =>
        ⟨s + 1, Nat.le_trans (Nat.succ_le_succ (Nat.le_trans le (Frequency.count_mono on after)))
          (Nat.le_of_eq (Frequency.count_succ_on yes).symm)⟩

/-- **A grown cross ratio is a factor exceeded.** With `0 < a₀` and `0 < bₙ`, from
`a₀ * bₙ * P ≤ aₙ * b₀ * Q` and `M * b₀ * Q < P`: `M * bₙ < aₙ`. This is the case `L := b₀` of
`SelectionHorizon`'s private `past_factor`, restated here because this module sits below that
one. -/
theorem exceeds_of_growth {a₀ aₙ b₀ bₙ M P Q : Nat} (present : 0 < a₀) (pos : 0 < bₙ)
    (growth : a₀ * bₙ * P ≤ aₙ * b₀ * Q) (separates : M * b₀ * Q < P) : M * bₙ < aₙ :=
  match Nat.lt_or_ge (M * bₙ) aₙ with
  | .inl lt => lt
  | .inr small =>
    have cancelled : a₀ * P ≤ M * b₀ * Q :=
      Nat.le_of_mul_le_mul_left
        (calc bₙ * (a₀ * P) = a₀ * bₙ * P :=
              ((congrArg (· * P) (Nat.mul_comm a₀ bₙ)).trans (mul_assoc_nat bₙ a₀ P)).symm
          _ ≤ aₙ * b₀ * Q := growth
          _ ≤ M * bₙ * b₀ * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right b₀ small)
          _ = bₙ * (M * b₀ * Q) :=
              (congrArg (· * Q) (Naturals.mul_right_comm M bₙ b₀)).trans
                ((Naturals.mul_right_comm (M * b₀) bₙ Q).trans (Nat.mul_comm _ bₙ))) pos
    absurd (Nat.lt_of_le_of_lt cancelled
        (Nat.lt_of_lt_of_le separates (Loops.le_mul_of_pos present P))) (Nat.lt_irrefl _)

/-- At a step a schedule marking the steps ahead does not mark, the first number is not the
larger. -/
theorem not_ahead_of_unmarked {u v : Nat → Nat} {on : Nat → Bool} {i : Nat}
    (marks : on i = true ↔ v i < u i) (no : on i = false) : u i ≤ v i :=
  Nat.le_of_not_lt fun lt => Bool.noConfusion (no.symm.trans (marks.mpr lt))

/-! ## Outgrown by every factor exactly when behind without end -/

/-- A uniform relative advantage on arbitrarily late marks suffices for outgrowth, even
when the multipliers themselves are unbounded. Off marks the first multiplier must keep pace. -/
theorem outgrows_of_marked_factor {a b u v : Nat → Nat} {on : Nat → Bool} {p q : Nat}
    (la : MultipliesAtLeast a u) (mb : MultipliesAtMost b v)
    (present : 0 < a 0) (alive : ∀ i, 0 < u i) (gap : q < p)
    (off : ∀ i, on i = false → v i ≤ u i)
    (mark : ∀ i, on i = true → v i * p ≤ u i * q)
    (recurs : ∀ t, ∃ s, t ≤ s ∧ on s = true) : Outgrows a b := fun M =>
  match pow_outgrow_from gap (M * b 0) with
  | ⟨G, separates⟩ =>
    match count_reaches recurs G with
    | ⟨n₀, reached⟩ => ⟨n₀, fun t after =>
      match Nat.eq_zero_or_pos (b t) with
      | .inl zero =>
        Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg (M * ·) zero).trans (Nat.mul_zero M)))
          (la.pos present alive t)
      | .inr pos =>
        exceeds_of_growth present pos
          (cross_by_marks la mb (fun i _ => off i) (fun i _ => mark i))
          (separates _ (Nat.le_trans reached (Frequency.count_mono on after)))⟩

/-- **Steps ahead without end: outgrown by every factor.** Let `a` multiply by at least `u` and `b`
by at most `v`, with `0 < a 0`, every `u i` positive, `v i ≤ u i` at every step, and `v i ≤ K` at
every step with `v i < u i`. If steps with `v s < u s` come without end, `a` outgrows `b` by every
factor. `SelectionHorizon.persistent_advantage_exceeds` asks for strictness and the bound at every
step. -/
theorem outgrows_of_ahead_without_end {a b u v : Nat → Nat} {K : Nat}
    (la : MultipliesAtLeast a u) (mb : MultipliesAtMost b v)
    (present : 0 < a 0) (alive : ∀ i, 0 < u i)
    (never : ∀ i, v i ≤ u i) (bounded : ∀ i, v i < u i → v i ≤ K)
    (recurs : ∀ t, ∃ s, t ≤ s ∧ v s < u s) : Outgrows a b :=
  outgrows_of_marked_factor (on := ahead u v) la mb present alive (Nat.lt_succ_self K)
    (fun i _ => never i) (fun i yes =>
      let strict := (ahead_marks u v i).mp yes
      ahead_factor strict (bounded i strict))
    (without_end_of_imp (fun i => (ahead_marks u v i).mpr) recurs)

/-- **Across a stretch, a step ahead is found or the cross ratio has not risen.** Let `a` multiply
by at most `u` and `b` by at least `v`. For every step `t` and every length `m`: either some step `s`
with `t ≤ s < t + m` has `v s < u s`, or `a (t + m) * b t ≤ a t * b (t + m)`. Each step of the stretch
is decided by comparing its two numbers; nothing beyond the stretch is read. -/
theorem ahead_or_kept {a b u v : Nat → Nat} (ma : MultipliesAtMost a u) (lb : MultipliesAtLeast b v)
    (t : Nat) : ∀ m, (∃ s, t ≤ s ∧ s < t + m ∧ v s < u s) ∨ a (t + m) * b t ≤ a t * b (t + m)
  | 0 => .inr (Nat.le_refl (a t * b t))
  | m + 1 =>
    match ahead_or_kept ma lb t m with
    | .inl ⟨s, le, lt, yes⟩ => .inl ⟨s, le, Nat.lt_succ_of_lt lt, yes⟩
    | .inr kept =>
      match Nat.lt_or_ge (v (t + m)) (u (t + m)) with
      | .inl yes => .inl ⟨t + m, Nat.le_add_right t m, Nat.lt_succ_self (t + m), yes⟩
      | .inr no =>
        .inr (Nat.le_trans
          (spread_step (Q := 1) (q := 1) (Nat.le_trans kept (Nat.le_of_eq (Nat.mul_one _).symm))
            (Nat.le_trans no (Nat.le_of_eq (Nat.mul_one _).symm)) (ma (t + m)) (lb (t + m)))
          (Nat.le_of_eq (Nat.mul_one (a t * b (t + m + 1)))))

/-- **Outgrowing by every factor forces steps ahead without end.** Let `a` multiply by at most `u`
and `b` by at least `v`, with `0 < b 0` and every `v i` positive. If `a` outgrows `b` by every
factor, steps with `v s < u s` come after every step. No bound on either kind's numbers is asked,
and that `a` is never behind is not used. After a step `t`, outgrowing at the factor `a t` gives a
length within which `ahead_or_kept` finds the step ahead, so nothing is decided about the
schedule's tail. -/
theorem ahead_without_end_of_outgrows {a b u v : Nat → Nat}
    (ma : MultipliesAtMost a u) (lb : MultipliesAtLeast b v)
    (other : 0 < b 0) (positive : ∀ i, 0 < v i)
    (outgrows : Outgrows a b) : ∀ t, ∃ s, t ≤ s ∧ v s < u s := fun t =>
  match outgrows (a t) with
  | ⟨t₀, past⟩ =>
    match ahead_or_kept ma lb t t₀ with
    | .inl ⟨s, le, _, yes⟩ => ⟨s, le, yes⟩
    | .inr kept =>
      absurd
        (Nat.le_trans
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
            (Nat.mul_le_mul_left _ (lb.pos other positive t)))
          kept)
        (Nat.not_le_of_gt (past (t + t₀) (Nat.le_add_left t₀ t)))

/-- **Outgrown by every factor exactly when behind without end.** Let `a` and `b` multiply exactly
by `u` and `v`, both positive at the start, `v i ≤ u i` and `0 < v i` at every step, and `v i ≤ K`
at every step with `v i < u i`. Then `a` outgrows `b` by every factor exactly when steps with
`v s < u s` come after every step. The bound is on the numbers of the kind behind only, and only the
right-to-left half uses it. -/
theorem outgrows_iff_ahead_without_end {a b u v : Nat → Nat} {K : Nat}
    (ma : Multiplies a u) (mb : Multiplies b v)
    (present : 0 < a 0) (other : 0 < b 0)
    (never : ∀ i, v i ≤ u i) (positive : ∀ i, 0 < v i) (bounded : ∀ i, v i < u i → v i ≤ K) :
    Outgrows a b ↔ ∀ t, ∃ s, t ≤ s ∧ v s < u s :=
  ⟨ahead_without_end_of_outgrows ma.atMost mb.atLeast other positive,
   outgrows_of_ahead_without_end ma.atLeast mb.atMost present
    (fun i => Nat.lt_of_lt_of_le (positive i) (never i)) never bounded⟩

/-! ## A share kept exactly when behind boundedly often -/

/-- **A share kept bounds the steps ahead.** Let `a` multiply by at least `u` and `b` by at most
`v`, with `0 < a 0`, every `u i` positive and `v i ≤ u i` at every step. Let the schedule `on` mark
only steps with `v i < u i` and `v i ≤ K`. If `b` keeps a share (`a` never exceeds one fixed multiple
of `b`), the number of marked steps is bounded. Where `b` has fallen to zero the share is already
lost, since `a` stays positive. -/
theorem ahead_bounded_of_keepsShare {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (la : MultipliesAtLeast a u) (mb : MultipliesAtMost b v)
    (present : 0 < a 0) (alive : ∀ i, 0 < u i) (never : ∀ i, v i ≤ u i)
    (strict : ∀ i, on i = true → v i < u i) (bounded : ∀ i, on i = true → v i ≤ K)
    (kept : KeepsShare a b) : ∃ B, ∀ n, Frequency.count on n ≤ B :=
  match kept with
  | ⟨M, within⟩ => match powers_outgrow_from (M * b 0) K with
    | ⟨G, separates⟩ => ⟨G, fun n =>
      match Nat.lt_or_ge (Frequency.count on n) G with
      | .inl below => Nat.le_of_lt below
      | .inr reached =>
        absurd (within n) (Nat.not_le_of_gt
          (match Nat.eq_zero_or_pos (b n) with
          | .inl zero =>
            Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg (M * ·) zero).trans (Nat.mul_zero M)))
              (la.pos present alive n)
          | .inr pos =>
            exceeds_of_growth present pos
              (growth_by_steps_ahead (on := on) la mb n (fun i _ => never i)
                (fun i _ yes => strict i yes) (fun i _ yes => bounded i yes))
              (separates _ reached)))⟩

/-- **Boundedly many steps ahead keep a share.** Let `a` multiply by at most `u` and `b` by at least
`v`, with `0 < b 0`. Let `u i ≤ v i` at every step the schedule `on` does not mark, and `u i ≤ K` and
`0 < v i` at every step it marks. If at most `B` steps are ever marked, `a` never exceeds
`a 0 * (K + 1) ^ B` times `b`. `within_of_marks_le` at every prefix; that `a` is never behind is not
used, and the second's numbers need be positive at the marked steps only. -/
theorem keepsShare_of_ahead_bounded {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (ma : MultipliesAtMost a u) (lb : MultipliesAtLeast b v) (other : 0 < b 0)
    (rest : ∀ i, on i = false → u i ≤ v i) (bounded : ∀ i, on i = true → u i ≤ K)
    (positive : ∀ i, on i = true → 0 < v i)
    (few : ∃ B, ∀ n, Frequency.count on n ≤ B) : KeepsShare a b :=
  match few with
  | ⟨B, le⟩ => ⟨a 0 * (K + 1) ^ B, fun n =>
    within_of_marks_le (on := on) ma lb other n (fun i _ => rest i) (fun i _ => bounded i)
      (fun i _ => positive i) (le n)⟩

/-- **A share kept exactly when behind boundedly often.** Let `a` and `b` multiply exactly by `u`
and `v`, both positive at the start, `v i ≤ u i` and `0 < v i` at every step, and `u i ≤ K` at every
step with `v i < u i`; let the schedule `on` mark exactly the steps with `v i < u i`. Then `b` keeps
a share (`a` never exceeds one fixed multiple of `b`) exactly when the number of marked steps is
bounded. The pair `ahead_bounded_of_keepsShare`, `keepsShare_of_ahead_bounded`; no decision of the
schedule's tail is used. -/
theorem keepsShare_iff_ahead_bounded {a b u v : Nat → Nat} {on : Nat → Bool} {K : Nat}
    (ma : Multiplies a u) (mb : Multiplies b v)
    (present : 0 < a 0) (other : 0 < b 0)
    (never : ∀ i, v i ≤ u i) (positive : ∀ i, 0 < v i) (bounded : ∀ i, v i < u i → u i ≤ K)
    (marks : ∀ i, on i = true ↔ v i < u i) :
    KeepsShare a b ↔ ∃ B, ∀ n, Frequency.count on n ≤ B :=
  ⟨ahead_bounded_of_keepsShare ma.atLeast mb.atMost present
      (fun i => Nat.lt_of_lt_of_le (positive i) (never i)) never (fun i yes => (marks i).mp yes)
      (fun i yes => Nat.le_trans (Nat.le_of_lt ((marks i).mp yes)) (bounded i ((marks i).mp yes))),
   keepsShare_of_ahead_bounded ma.atMost mb.atLeast other
      (fun i no => not_ahead_of_unmarked (marks i) no) (fun i yes => bounded i ((marks i).mp yes))
      (fun i _ => positive i)⟩

/-! ## A kind in generations -/

/-- A kind's mark times `k` is at most `x` where, for a member of the kind, `k ≤ x`. -/
theorem mark_mul_le : ∀ (b : Bool) (k x : Nat), (b = true → k ≤ x) → (bif b then 1 else 0) * k ≤ x
  | true, k, _, le => Nat.le_trans (Nat.le_of_eq (Nat.one_mul k)) (le rfl)
  | false, k, x, _ => Nat.le_trans (Nat.le_of_eq (Nat.zero_mul k)) (Nat.zero_le x)

/-- `x` is at most a kind's mark times `k` where `x` is nothing outside the kind and at most `k`
inside it. -/
theorem le_mark_mul : ∀ (b : Bool) (k x : Nat), (b = false → x = 0) → (b = true → x ≤ k) →
    x ≤ (bif b then 1 else 0) * k
  | true, k, _, _, most => Nat.le_trans (most rfl) (Nat.le_of_eq (Nat.one_mul k).symm)
  | false, _, _, nothing, _ => Nat.le_trans (Nat.le_of_eq (nothing rfl)) (Nat.zero_le _)

/-- **A kind none of whose members' offspring leave it, each member leaving at least `k`,
multiplies by at least `k` in the step.** For generations `G`, a Boolean kind and a step `t`: if
every offspring at `t` of a member of the kind is of the kind, and every member of the kind in the
family at `t` leaves at least `k` offspring, then the number of the kind at `t`, times `k`, is at
most the number of the kind at `t + 1`. Offspring of outsiders may enter the kind. The premise `kept`
says member by member that nothing is revised out of the kind (`ReadingsSpread`'s
`revisedOut … = 0`); with it this is `Becoming.price` with nothing lowered and what is raised
dropped (reading). With exact transmission, `SelectionPace.sum_exact` equates the next total
to the parents’ amounts weighted by offspring number. -/
theorem kind_step_at_least {α : Type} {G : SelectionTerm.Generations α} {kind : α → Bool} {t k : Nat}
    (kept : ∀ p, p ∈ G.family t → kind p = true → ∀ q, q ∈ G.kids t p → kind q = true)
    (least : ∀ p, p ∈ G.family t → kind p = true → k ≤ G.offspringNumber t p) :
    total (G.family t) (fun p => bif kind p then 1 else 0) * k ≤
      total (G.family (t + 1)) (fun p => bif kind p then 1 else 0) :=
  calc total (G.family t) (fun p => bif kind p then 1 else 0) * k
      = total (G.family t) (fun p => (bif kind p then 1 else 0) * k) :=
        (Loops.total_mul_const _ k _).symm
    _ ≤ total (G.family t) (fun p => total (G.kids t p) (fun q => bif kind q then 1 else 0)) :=
        total_le _ fun p mem => mark_mul_le (kind p) k _ fun yes =>
          Nat.le_trans (least p mem yes)
            (Nat.le_trans (Nat.le_of_eq (total_ones (G.kids t p)).symm)
              (total_le _ fun q qmem => Nat.le_of_eq
                (congrArg (fun b => bif b then 1 else 0) (kept p mem yes q qmem)).symm))
    _ = total (G.family (t + 1)) (fun p => bif kind p then 1 else 0) :=
        (SelectionTerm.Generations.total_flatMap (G.kids t) _ (G.family t)).symm

/-- **A kind no outsider's offspring enter, each member leaving at most `k`, multiplies by at most
`k` in the step.** For generations `G`, a Boolean kind and a step `t`: if every offspring at `t` of a
member outside the kind is outside it, and every member of the kind in the family at `t` leaves at
most `k` offspring, then the number of the kind at `t + 1` is at most the number at `t` times `k`.
Offspring of members may leave the kind. The premise `closed` says member by member that nothing is
revised into the kind (`ReadingsSpread`'s `revisedIn … = 0`). -/
theorem kind_step_at_most {α : Type} {G : SelectionTerm.Generations α} {kind : α → Bool} {t k : Nat}
    (closed : ∀ p, p ∈ G.family t → kind p = false → ∀ q, q ∈ G.kids t p → kind q = false)
    (most : ∀ p, p ∈ G.family t → kind p = true → G.offspringNumber t p ≤ k) :
    total (G.family (t + 1)) (fun p => bif kind p then 1 else 0) ≤
      total (G.family t) (fun p => bif kind p then 1 else 0) * k :=
  calc total (G.family (t + 1)) (fun p => bif kind p then 1 else 0)
      = total (G.family t) (fun p => total (G.kids t p) (fun q => bif kind q then 1 else 0)) :=
        SelectionTerm.Generations.total_flatMap (G.kids t) _ (G.family t)
    _ ≤ total (G.family t) (fun p => (bif kind p then 1 else 0) * k) :=
        total_le _ fun p mem => le_mark_mul (kind p) k _
          (fun no => total_eq_zero fun q qmem =>
            congrArg (fun b => bif b then 1 else 0) (closed p mem no q qmem))
          (fun yes => Nat.le_trans (total_le _ fun q _ => cond_le_one (kind q))
            (Nat.le_trans (Nat.le_of_eq (total_ones (G.kids t p))) (most p mem yes)))
    _ = total (G.family t) (fun p => bif kind p then 1 else 0) * k :=
        Loops.total_mul_const _ k _

/-- **In generations, a kind ahead without end outgrows by every factor.** For any generations `G`
and two Boolean kinds: let every offspring of a member of the first kind be of it and every member of
it leave at least `u t` offspring at step `t`; let no offspring of an outsider enter the second kind
and every member of it leave at most `v t`. Let the first kind be present at the start, `0 < u i` and
`v i ≤ u i` at every step, `v i ≤ K` at every step with `v i < u i`, and such steps come without end.
Then the number of the first kind outgrows the number of the second by every factor. Offspring
numbers may differ within each kind; the two kinds need not be complements.
`outgrows_of_ahead_without_end` at the two counts, through `kind_step_at_least` and
`kind_step_at_most`. -/
theorem kinds_outgrow_of_ahead_without_end {α : Type} {G : SelectionTerm.Generations α}
    {kind kind' : α → Bool} {u v : Nat → Nat} {K : Nat}
    (kept : ∀ t p, p ∈ G.family t → kind p = true → ∀ q, q ∈ G.kids t p → kind q = true)
    (least : ∀ t p, p ∈ G.family t → kind p = true → u t ≤ G.offspringNumber t p)
    (closed : ∀ t p, p ∈ G.family t → kind' p = false → ∀ q, q ∈ G.kids t p → kind' q = false)
    (most : ∀ t p, p ∈ G.family t → kind' p = true → G.offspringNumber t p ≤ v t)
    (present : 0 < total (G.family 0) (fun p => bif kind p then 1 else 0))
    (alive : ∀ i, 0 < u i) (never : ∀ i, v i ≤ u i) (bounded : ∀ i, v i < u i → v i ≤ K)
    (recurs : ∀ t, ∃ s, t ≤ s ∧ v s < u s) :
    Outgrows (fun t => total (G.family t) (fun p => bif kind p then 1 else 0))
      (fun t => total (G.family t) (fun p => bif kind' p then 1 else 0)) :=
  outgrows_of_ahead_without_end (a := fun t => total (G.family t) (fun p => bif kind p then 1 else 0))
    (b := fun t => total (G.family t) (fun p => bif kind' p then 1 else 0))
    (fun t => kind_step_at_least (kept t) (least t)) (fun t => kind_step_at_most (closed t) (most t))
    present alive never bounded recurs

/-! ## Witness: the bound on the numbers is needed -/

namespace Converging

/-- `1, 3, 7, 15, …`: one less than the powers of two from the second on. -/
def m : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * m n + 1

/-- The count ahead: from one, multiplying by `2 * m n + 1` at step `n`. -/
def first : Nat → Nat
  | 0 => 1
  | n + 1 => first n * (2 * m n + 1)

/-- The count behind: from one, multiplying by `2 * m n` at step `n`. -/
def second : Nat → Nat
  | 0 => 1
  | n + 1 => second n * (2 * m n)

/-- `m n + 1` is the power of two after the `n`th. -/
theorem m_succ : ∀ n, m n + 1 = 2 ^ n * 2
  | 0 => rfl
  | n + 1 =>
    calc 2 * m n + 1 + 1 = 2 * (m n + 1) := (Nat.mul_succ 2 (m n)).symm
      _ = 2 * (2 ^ n * 2) := congrArg (2 * ·) (m_succ n)
      _ = 2 ^ n * 2 * 2 := Nat.mul_comm 2 _

/-- The invariant: `first n * 2 ^ n = m n * second n`. -/
theorem first_pow : ∀ n, first n * 2 ^ n = m n * second n
  | 0 => rfl
  | n + 1 =>
    calc first n * (2 * m n + 1) * (2 ^ n * 2)
        = first n * 2 ^ n * ((2 * m n + 1) * 2) := Naturals.mul_mul_mul_comm _ _ _ _
      _ = m n * second n * ((2 * m n + 1) * 2) := congrArg (· * ((2 * m n + 1) * 2)) (first_pow n)
      _ = (2 * m n + 1) * 2 * (m n * second n) := Nat.mul_comm _ _
      _ = (2 * m n + 1) * (2 * (m n * second n)) := mul_assoc_nat _ _ _
      _ = (2 * m n + 1) * (second n * (2 * m n)) :=
          congrArg ((2 * m n + 1) * ·)
            ((mul_assoc_nat 2 (m n) (second n)).symm.trans (Nat.mul_comm _ _))

/-- The first count is never past twice the second. -/
theorem within_twice (n : Nat) : first n ≤ 2 * second n :=
  Nat.le_of_mul_le_mul_left
    (calc 2 ^ n * first n = m n * second n := (Nat.mul_comm _ _).trans (first_pow n)
      _ ≤ 2 ^ n * 2 * second n :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ (m n)) (Nat.le_of_eq (m_succ n)))
      _ = 2 ^ n * (2 * second n) := mul_assoc_nat _ _ _)
    (one_le_pow_add 1 n)

/-- The schedule of the steps ahead marks every step: its count before `n` is `n`. -/
theorem count_ahead :
    ∀ n, Frequency.count (ahead (fun n => 2 * m n + 1) (fun n => 2 * m n)) n = n
  | 0 => rfl
  | n + 1 =>
    (Frequency.count_succ_on ((ahead_marks _ _ n).mpr (Nat.lt_succ_self (2 * m n)))).trans
      (congrArg (· + 1) (count_ahead n))

/-- **Witness: strict steps can recur without outgrowth when the losing multiplier is unbounded.** The two counts multiply by
`2 * m n + 1` and by `2 * m n`; both start at one; the smaller number is positive and strictly the
smaller at every step, so the first is never behind and ahead at every step. The first count is
never past twice the second, so it does not outgrow it and the second keeps a share, while the
schedule of the steps ahead marks every step and its count is unbounded. Every premise of
`outgrows_of_ahead_without_end` and of `keepsShare_iff_ahead_bounded` (at `on := ahead …`) holds
here but the bound `K`, and each conclusion fails. That no `K` bounds the numbers of the kind behind
is the last conjunct, proved by a call of `outgrows_of_ahead_without_end`: with a bound the first
would outgrow the second. -/
theorem ahead_every_step_within_twice :
    Multiplies first (fun n => 2 * m n + 1) ∧ Multiplies second (fun n => 2 * m n) ∧
      0 < first 0 ∧ 0 < second 0 ∧ (∀ n, 0 < 2 * m n) ∧ (∀ n, 2 * m n < 2 * m n + 1) ∧
      (∀ n, first n ≤ 2 * second n) ∧ ¬ Outgrows first second ∧
      (∀ B, ∃ n, B < Frequency.count (ahead (fun n => 2 * m n + 1) (fun n => 2 * m n)) n) ∧
      ¬ ∃ K, ∀ n, 2 * m n ≤ K :=
  have mfirst : Multiplies first (fun n => 2 * m n + 1) := fun _ => rfl
  have msecond : Multiplies second (fun n => 2 * m n) := fun _ => rfl
  have kept : ¬ Outgrows first second := not_outgrows_of_keepsShare ⟨2, within_twice⟩
  ⟨mfirst, msecond, Nat.one_pos, Nat.one_pos,
    fun n => Nat.mul_pos (Nat.succ_pos 1) (match n with
      | 0 => Nat.one_pos
      | _ + 1 => Nat.succ_pos _),
    fun n => Nat.lt_succ_self (2 * m n), within_twice, kept,
    fun B => ⟨B + 1,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_of_eq (count_ahead (B + 1)).symm)⟩,
    fun bound => match bound with
      | ⟨K, le⟩ => kept (outgrows_of_ahead_without_end (K := K) mfirst.atLeast msecond.atMost
          Nat.one_pos (fun i => Nat.succ_pos (2 * m i)) (fun i => Nat.le_succ (2 * m i))
          (fun i _ => le i) (fun t => ⟨t, Nat.le_refl t, Nat.lt_succ_self (2 * m t)⟩))⟩

end Converging

/-! ## Witness: "never behind" is needed -/

namespace Alternating

/-- The steps at which the first is ahead: every other step, from the first. -/
def turn : Nat → Bool
  | 0 => true
  | n + 1 => !turn n

/-- The first count: from one, doubling at the steps `turn` marks. -/
def first : Nat → Nat
  | 0 => 1
  | n + 1 => first n * (bif turn n then 2 else 1)

/-- The second count: from one, doubling at the steps `turn` does not mark. -/
def second : Nat → Nat
  | 0 => 1
  | n + 1 => second n * (bif turn n then 1 else 2)

/-- The invariant: the counts are equal before a marked step, and the first is twice the second
before an unmarked one. -/
theorem level : ∀ n, (turn n = true → first n = second n) ∧ (turn n = false → first n = 2 * second n)
  | 0 => ⟨fun _ => rfl, fun no => Bool.noConfusion (no : true = false)⟩
  | n + 1 => by
    have prior := level n
    show ((!turn n) = true → first n * (bif turn n then 2 else 1) =
        second n * (bif turn n then 1 else 2)) ∧
      ((!turn n) = false → first n * (bif turn n then 2 else 1) =
        2 * (second n * (bif turn n then 1 else 2)))
    cases h : turn n with
    | true =>
      exact ⟨fun yes => Bool.noConfusion (yes : false = true), fun _ =>
        (congrArg (· * 2) (prior.1 h)).trans
          ((Nat.mul_comm (second n) 2).trans (congrArg (2 * ·) (Nat.mul_one (second n)).symm))⟩
    | false =>
      exact ⟨fun _ => (Nat.mul_one (first n)).trans ((prior.2 h).trans (Nat.mul_comm 2 (second n))),
        fun no => Bool.noConfusion (no : true = false)⟩

/-- The first count is never past twice the second. -/
theorem within_twice (n : Nat) : first n ≤ 2 * second n :=
  match h : turn n with
  | true => Nat.le_trans (Nat.le_of_eq ((level n).1 h)) (Loops.le_mul_of_pos (Nat.succ_pos 1) _)
  | false => Nat.le_of_eq ((level n).2 h)

/-- At a marked step the first is ahead. -/
theorem ahead_of_turn : ∀ b : Bool, b = true → (bif b then 1 else 2) < (bif b then 2 else 1)
  | true, _ => Nat.lt_succ_self 1
  | false, yes => Bool.noConfusion yes

/-- **Witness: "never behind" is needed.** The two counts multiply by `2` and `1` at the steps `turn`
marks and by `1` and `2` at the others; both start at one; every number is positive and at most two.
Steps at which the first is strictly ahead come after every step, and the first count is never past
twice the second, so it does not outgrow it and the second keeps a share. Every premise of
`outgrows_of_ahead_without_end` and of `keepsShare_iff_ahead_bounded` holds here, with `K := 2`, but
that the first is never behind. -/
theorem ahead_without_end_within_twice :
    Multiplies first (fun n => bif turn n then 2 else 1) ∧
      Multiplies second (fun n => bif turn n then 1 else 2) ∧
      0 < first 0 ∧ 0 < second 0 ∧
      (∀ n, 0 < (bif turn n then 2 else 1) ∧ (bif turn n then 2 else 1) ≤ 2) ∧
      (∀ n, 0 < (bif turn n then 1 else 2) ∧ (bif turn n then 1 else 2) ≤ 2) ∧
      (∀ t, ∃ s, t ≤ s ∧ (bif turn s then 1 else 2) < (bif turn s then 2 else 1)) ∧
      (∀ n, first n ≤ 2 * second n) ∧ ¬ Outgrows first second :=
  ⟨fun _ => rfl, fun _ => rfl, Nat.one_pos, Nat.one_pos,
    fun n => match turn n with
      | true => ⟨Nat.succ_pos 1, Nat.le_refl 2⟩
      | false => ⟨Nat.one_pos, Nat.le_succ 1⟩,
    fun n => match turn n with
      | true => ⟨Nat.one_pos, Nat.le_succ 1⟩
      | false => ⟨Nat.succ_pos 1, Nat.le_refl 2⟩,
    fun t => match h : turn t with
      | true => ⟨t, Nat.le_refl t, ahead_of_turn (turn t) h⟩
      | false => ⟨t + 1, Nat.le_succ t, ahead_of_turn (turn (t + 1)) (congrArg (!·) h)⟩,
    within_twice, not_outgrows_of_keepsShare ⟨2, within_twice⟩⟩

end Alternating

/-! ## Witness: the positivity of the second's numbers is needed -/

namespace NoOffspring

/-- The second's numbers: no offspring at the first step, one each at every later step. -/
def number : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- The second count: one at the start, none after. -/
def second : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- The schedule marking the steps ahead marks the first step only. -/
theorem marked_once : ∀ n, Frequency.count (ahead (fun _ => 1) number) n ≤ 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | n + 2 =>
    Nat.le_trans
      (Nat.le_of_eq (Frequency.count_succ_off (on := ahead (fun _ => 1) number) (t := n + 1) rfl))
      (marked_once (n + 1))

/-- **Witness: the positivity of the second's numbers is needed.** The first count is one at every
step, multiplying by one; the second multiplies by `0` at the first step and by `1` after, from one.
Both multiply exactly and start positive; the second's number is never the larger and the first's is
at most one, so the first is never behind and both bounds hold at `K := 1`; from the second step on
the two numbers are equal, so no step is ahead after the first and the schedule of steps ahead marks
one step. The first outgrows the second by every factor and no share is kept. Every premise of
`ahead_without_end_of_outgrows`, of `keepsShare_of_ahead_bounded` and of the two equivalences holds
here but that the second's numbers are positive, and each conclusion fails. -/
theorem outgrown_after_one_step_ahead :
    Multiplies (fun _ => 1) (fun _ => 1) ∧ Multiplies second number ∧ 0 < second 0 ∧
      (∀ i, number i ≤ 1) ∧ (∀ s, 1 ≤ s → number s = 1) ∧
      (∀ n, Frequency.count (ahead (fun _ => 1) number) n ≤ 1) ∧
      Outgrows (fun _ => 1) second ∧ ¬ KeepsShare (fun _ => 1) second :=
  have outgrows : Outgrows (fun _ => 1) second := fun M => ⟨1, fun t after =>
    match t, after with
    | 0, after => absurd after (Nat.not_succ_le_zero 0)
    | _ + 1, _ => Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_zero M)) Nat.one_pos⟩
  ⟨fun _ => rfl,
   fun t => match t with
    | 0 => rfl
    | _ + 1 => rfl,
   Nat.one_pos,
   fun i => match i with
    | 0 => Nat.zero_le 1
    | _ + 1 => Nat.le_refl 1,
   fun s after => match s, after with
    | 0, after => absurd after (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl,
   marked_once, outgrows, fun kept => not_outgrows_of_keepsShare kept outgrows⟩

end NoOffspring

end StepsAhead

end Becoming
