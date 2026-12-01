import Becoming.ClosedCapture
import Becoming.Reproduction
import Becoming.FreeEnergyCounting
import Becoming.Recurrence

/-!
# Share mixing: two kinds that breed into each other forget where they started

Two kinds of member, carriers of a target and others. Each carrier leaves `u.carrier` carriers and
`u.other` others, each other leaves `v.carrier` carriers and `v.other` others. Every carrier and
every other leaves at least one other (`CarrierCounts.other_pos` of `u` and of `v`), so no rule of
this pool transmits the carriers exactly: exact transmission, a diagonal rule, is
`CarrierCounts.select`, treated apart under Walls. That premise is what makes the one-step factor
below one exactly where both kinds leave carriers (`factor_lt_one_iff`). One generation is the step
`ClosedCapture.Drawn.pool u v`, the two-by-two linear step whose pool of readings the stock reads at
a reading step; here it is read as offspring. A course is its orbit (`course`, through
`Law.orbit`). The two cross products of two populations `x`, `y` are `x.carrier * y.other` and
`y.carrier * x.other`; their difference (`Gap`) and their sum (`spread`) compare the two shares.
The ratio of the gap to the spread is `tanh` of half the projective (Hilbert) distance between the
two shares; that reading is classical and is not proved here.

* **The determinant law.** One step multiplies the cross gap of two populations exactly by the
  rule's determinant gap `e = |u.carrier * v.other - v.carrier * u.other|` (`pool_gap`, through
  `Drawn.cross` and `Drawn.rearrange_eq`; signed, `pool_kept`), and the spread of the images is
  exactly twice a part alike on both sides plus the rule's cross sum times the spread
  (`pool_spread_eq`). Along courses the gap is `e ^ t` times the start's and the spread is at least
  the cross sum to the `t` times the start's (`course_gap`, `course_spread`). The one-step factor
  `e / crossSum` is below one exactly where both kinds leave carriers (`factor_lt_one_iff`) and no
  smaller one-step factor holds over all pairs (`one_step_factor_sharp`).
* **Forgetting, exactly where the rule is primitive or carriers vanish at once.** Where the others
  leave carriers (`0 < v.carrier`), two generations are one step of a rule whose factor is below one
  (`pool_pool`, `two_step_factor`), and every pair of courses forgets its start uniformly: after
  `2 * N * (e * e + 1)` generations the gap is at most a `1 / N` share of the spread, whatever the
  starts (`uniform_forgetting`, through `FreeEnergyCounting.bernoulli`). Uniform forgetting holds
  exactly where the others leave carriers or the carriers leave none (`forgets_iff`); where the
  others leave none and the carriers some, the courses from one carrier with one other and from
  one other alone keep a gap equal to their spread at every step (`no_return_keeps_gap`). Within
  these counts `0 < v.carrier` is primitivity of the two-by-two step; the other disjunct,
  `u.carrier = 0` with `v.carrier = 0`, is a rule that is not primitive but leaves no carriers after
  one step, so every gap is zero. The modulus is linear in `N`, a Bernoulli floor of the exact
  geometric law `course_gap` (gap `e ^ t * g`, spread at least `g * crossSum ^ t`).
* **Where the courses settle.** Where each carrier's offspring favour the carriers at least as each
  other's do (`order.le v u`), every course from its first step on lies between the courses from
  `v` and from `u` (`bracketed`, through `Drawn.pool_mono`), and that bracket's gap over its spread
  is at most `(e / crossSum) ^ (t + 1)` (`bracket_width`). That is an explicit geometric bound, the
  one-step factor, below one exactly where `0 < v.carrier` (`bracket_factor_lt_one_iff`); where
  `v.carrier = 0 < u.carrier` (mutation) it is one and says nothing, and where both carriers are
  zero the bracket's gap is zero. It is an upper bound on the bracket's
  rate, not the ratio of the second eigenvalue to the first: for `⟨2, 1⟩`, `⟨1, 1⟩` the bound is
  `1 / 3`, the ratio `(3 - √5) / (3 + √5) ≈ 0.146` (a reading, not proved here).
* **Mutation is the case `v.carrier = 0`.** `Reproduction.Mutation.run k m w c d` is the course of
  `Drawn.pool ⟨k, m⟩ ⟨0, w⟩` from `⟨c, d⟩` wherever `m`, `w` and `d` are positive
  (`run_eq_course`); its balance `⟨s, m⟩`, with `k = w + s`, is an eigen-direction at `w + s`
  (`balance_eigen`, `balance_course`). With `k = w + s` and any counts, the deviation from the
  balance is multiplied by exactly `w` at every generation, with its sign (`mutation_below`,
  `mutation_above`, `mutation_deviation`, by induction on `Mutation.run`). At positive `m`, `w`, `d`
  the same law comes through the pool, as join witnesses and not as new results:
  `mutation_deviation_through_pool` (through `run_eq_course` and `pool_gap`) and
  `mutation_below_through_pool` (through `pool_kept`), from which `below_always_through_pool`
  re-derives the stock `Mutation.below_always` at those counts. Every run's own deviation falls to
  a `1 / N` share of its spread from generation `w * N * q` on, with `q` bounding the start's spread
  over its carriers' part (`mutation_converges`, through `mutation_deviation`); no number of
  generations does that for every start with carriers (`mutation_not_uniform`).
* **Walls.** Exact transmission (`CarrierCounts.select`, a diagonal rule) multiplies both cross
  products by the same factor and so keeps every gap of shares (`select_keeps_gap`;
  near-definitional). The same fixed mixing `Drawn.pool ⟨4, 1⟩ ⟨1, 4⟩` after selection by the
  proportional reading keeps every course that starts with carriers at least twice its others so
  for ever, and its mirror (`selectThenMix_up`, `selectThenMix_down`); so two mirrored courses stay
  four to one apart in cross ratio for ever (`selectThenMix_keeps_apart`, `selectThenMix_cross`),
  while the fixed mixing alone forgets (`mixing_alone_forgets`). So uniform forgetting
  (`uniform_forgetting`) is proved for fixed pool rules with `0 < v.carrier`, and a rule that reads
  the share can escape it (`selectThenMix_up`, `selectThenMix_down` at `K = 4`). Not every fixed
  rule forgets: `select` keeps every gap (`select_keeps_gap`), and a pool rule with
  `v.carrier = 0 < u.carrier` keeps a gap equal to the spread for ever (`no_return_keeps_gap`). A
  fixed rule can keep a side for ever and still forget (`fixed_symmetric_keeps_side_and_forgets`),
  so keeping a side is not a lock.
* **Calibration.** Under `Drawn.pool ⟨2, 1⟩ ⟨1, 1⟩` no population keeps its share
  (`no_share_kept_golden`), although every pair of its courses forgets its start (`uniform_forgetting`,
  factor `1 / 3`). The share they approach is read as the golden ratio, from the positive eigenvector
  `((1 + √5) / 2, 1)` of the same step on the Mathlib side (`Representation.Perron.golden_rate`); that
  limit is a reading, not proved here. So the core states the brackets and a geometric bound on
  their width, not a limit.

Not built here, and why: an iff that the pool keeps the share order where the determinant is
positive is `pool_gap` read through `CarrierCounts.order` (`Drawn.pool_mono`, `Drawn.pool_reads_iff`);
an iff for `select` is `CarrierCounts.select_mono` with a positive factor cancelled; that the corner
without carriers is absorbing under one-way mutation is one line. The count-read lock wall
`countReinforced_rises` (under `Drawn.pool ⟨x.carrier, 1⟩ ⟨1, x.other⟩` the share rises strictly
from step one) was the frozen alternative to `selectThenMix_keeps_apart` and is not built: the
share-read wall was taken because it joins `CarrierCounts.select` and `proportional`. Nor is the
threshold in `K` (numerically the two mirrored shares approach each other at `K = 2` and `K = 3`
and stay apart at `K = 4`). A reproductive-value law on a
fresh `n`-kind step is near-definitional; its right-eigenvector face is `LoopReturn.ring_even`.
The `n`-kind settling of proportions is not proved here.
-/

namespace Becoming

namespace ShareMixing

open RuleCapture RuleCapture.CarrierCounts ClosedCapture

/-! ## Gaps -/

/-- `a` and `b` differ by exactly `g`, in one direction or the other. -/
def Gap (a b g : Nat) : Prop := a = b + g ∨ b = a + g

/-- The spread of two populations: the sum of their two cross products. -/
def spread (x y : CarrierCounts) : Nat := x.carrier * y.other + y.carrier * x.other

/-- The cross sum of a rule: the sum of the two cross products of what a carrier and what another
leave. -/
def crossSum (u v : CarrierCounts) : Nat := u.carrier * v.other + v.carrier * u.other

/-- The course of a population under the rule: carriers leaving as `u`, others as `v`, for `t`
generations. -/
def course (u v x : CarrierCounts) (t : Nat) : CarrierCounts := Law.orbit (Drawn.pool u v) x t

theorem Gap.of_eq {a b g g' : Nat} (same : g = g') (gap : Gap a b g) : Gap a b g' := same ▸ gap

theorem Gap.congr {a a' b b' g g' : Nat} (ha : a = a') (hb : b = b') (hg : g = g')
    (gap : Gap a b g) : Gap a' b' g' := by
  subst ha; subst hb; subst hg; exact gap

theorem Gap.add_left {a b g : Nat} (S : Nat) : Gap a b g → Gap (S + a) (S + b) g
  | .inl h => .inl ((congrArg (S + ·) h).trans (Nat.add_assoc S b g).symm)
  | .inr h => .inr ((congrArg (S + ·) h).trans (Nat.add_assoc S a g).symm)

/-- A gap is at most the sum. -/
theorem Gap.le_add {a b g : Nat} : Gap a b g → g ≤ a + b
  | .inl h => by
    rw [h]; exact Nat.le_trans (Nat.le_add_left g b) (Nat.le_add_right (b + g) b)
  | .inr h => by
    rw [h]; exact Nat.le_trans (Nat.le_add_left g a) (Nat.le_add_left (a + g) a)

theorem add_eq_self {a k : Nat} (h : a + k = a) : k = 0 :=
  Naturals.add_left_cancel (h.trans (Nat.add_zero a).symm)

theorem zero_of_add_eq_zero : ∀ {m n : Nat}, m + n = 0 → m = 0 ∧ n = 0
  | 0, 0, _ => ⟨rfl, rfl⟩
  | _, _ + 1, h => absurd h (Naturals.succ_ne_zero _)
  | _ + 1, 0, h => absurd h (Naturals.succ_ne_zero _)

theorem gap_mixed {a b g g' : Nat} (h : a = b + g) (h' : b = a + g') : g = 0 ∧ g' = 0 :=
  match zero_of_add_eq_zero (add_eq_self ((Nat.add_assoc a g' g).symm.trans
      (h.trans (congrArg (· + g) h')).symm)) with
  | ⟨z', z⟩ => ⟨z, z'⟩

/-- A gap is determined by its two numbers. -/
theorem Gap.unique {a b g g' : Nat} : Gap a b g → Gap a b g' → g = g'
  | .inl h, .inl h' => Naturals.add_left_cancel (h.symm.trans h')
  | .inr h, .inr h' => Naturals.add_left_cancel (h.symm.trans h')
  | .inl h, .inr h' => (gap_mixed h h').1.trans (gap_mixed h h').2.symm
  | .inr h, .inl h' => (gap_mixed h' h).2.trans (gap_mixed h' h).1.symm

/-- Any two numbers have a gap. -/
theorem gap_exists (a b : Nat) : ∃ g, Gap a b g :=
  match Nat.lt_or_ge a b with
  | .inl lt => match le_dest (Nat.le_of_lt lt) with
    | ⟨g, h⟩ => ⟨g, .inr h⟩
  | .inr ge => match le_dest ge with
    | ⟨g, h⟩ => ⟨g, .inl h⟩

/-- A common positive factor of the two numbers and the gap cancels. -/
theorem Gap.cancel {K a b g : Nat} (pos : 0 < K) : Gap (K * a) (K * b) (K * g) → Gap a b g
  | .inl h => .inl (Nat.eq_of_mul_eq_mul_left pos (h.trans (Nat.mul_add K b g).symm))
  | .inr h => .inr (Nat.eq_of_mul_eq_mul_left pos (h.trans (Nat.mul_add K a g).symm))

theorem zero_or_pos : ∀ n : Nat, n = 0 ∨ 0 < n
  | 0 => .inl rfl
  | n + 1 => .inr (Nat.succ_pos n)

theorem pos_left_of_mul_pos : ∀ {a b : Nat}, 0 < a * b → 0 < a
  | 0, b, h => (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.zero_mul b)))).elim
  | _ + 1, _, _ => Nat.succ_pos _

/-! ## The determinant law -/

/-- **Cross products, each pair's first above its second**: where `P = P' + g` and `R = R' + e`, the
products paired alike exceed those paired crosswise by exactly `e * g` (`Drawn.rearrange_eq`). -/
theorem cross_kept {P P' R R' g e : Nat} (hp : P = P' + g) (hr : R = R' + e) :
    P * R + P' * R' = P' * R + P * R' + e * g := by
  subst hp; subst hr
  rw [Drawn.rearrange_eq P' g R' e, Nat.mul_comm g e]

/-- **The gap of cross products is the product of the gaps**, in all four orientations. -/
theorem gap_mul {P P' R R' g e : Nat} (hp : Gap P P' g) (hr : Gap R R' e) :
    Gap (P * R + P' * R') (P' * R + P * R') (e * g) :=
  match hp, hr with
  | .inl hp, .inl hr => .inl (cross_kept hp hr)
  | .inr hp, .inr hr => .inl ((Nat.add_comm (P * R) (P' * R')).trans ((cross_kept hp hr).trans
      (congrArg (· + e * g) (Nat.add_comm (P * R') (P' * R)))))
  | .inl hp, .inr hr => .inr ((Nat.add_comm (P' * R) (P * R')).trans ((cross_kept hp hr).trans
      (congrArg (· + e * g) (Nat.add_comm (P' * R') (P * R)))))
  | .inr hp, .inl hr => .inr (cross_kept hp hr)

/-- The first cross product of two pools, expanded (`Drawn.cross`): a part alike on both sides and
the cross part. -/
theorem pool_cross_left (u v x y : CarrierCounts) :
    (Drawn.pool u v x).carrier * (Drawn.pool u v y).other =
      (x.carrier * y.carrier * (u.carrier * u.other) + x.other * y.other * (v.carrier * v.other)) +
        (x.carrier * y.other * (u.carrier * v.other) + y.carrier * x.other * (v.carrier * u.other)) := by
  rw [Drawn.cross u v x y, Nat.mul_comm x.other y.carrier]

/-- The second cross product of two pools, expanded with the same part alike. -/
theorem pool_cross_right (u v x y : CarrierCounts) :
    (Drawn.pool u v y).carrier * (Drawn.pool u v x).other =
      (x.carrier * y.carrier * (u.carrier * u.other) + x.other * y.other * (v.carrier * v.other)) +
        (y.carrier * x.other * (u.carrier * v.other) + x.carrier * y.other * (v.carrier * u.other)) := by
  rw [Drawn.cross u v y x, Nat.mul_comm y.carrier x.carrier, Nat.mul_comm y.other x.other,
    Nat.mul_comm y.other x.carrier]

/-- **One step multiplies the cross gap by the rule's determinant gap.** Where the rule's two cross
products differ by `e` and the populations' by `g`, the images' differ by exactly `e * g`. -/
theorem pool_gap {u v x y : CarrierCounts} {e g : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e)
    (pop : Gap (x.carrier * y.other) (y.carrier * x.other) g) :
    Gap ((Drawn.pool u v x).carrier * (Drawn.pool u v y).other)
      ((Drawn.pool u v y).carrier * (Drawn.pool u v x).other) (e * g) := by
  rw [pool_cross_left, pool_cross_right]
  exact Gap.add_left _ (gap_mul pop rule)

/-- **Signed**: where the rule's determinant is `e ≥ 0` and `x` is above `y` in share by `g`, the
image of `x` is above that of `y` by exactly `e * g`. -/
theorem pool_kept {u v x y : CarrierCounts} {e g : Nat}
    (rule : u.carrier * v.other = v.carrier * u.other + e)
    (pop : x.carrier * y.other = y.carrier * x.other + g) :
    (Drawn.pool u v x).carrier * (Drawn.pool u v y).other =
      (Drawn.pool u v y).carrier * (Drawn.pool u v x).other + e * g := by
  rw [pool_cross_left, pool_cross_right]
  exact (congrArg (_ + ·) (cross_kept pop rule)).trans (Nat.add_assoc _ _ _).symm

/-- The four cross products of two pairs, summed. -/
theorem cross_sum (P P' R R' : Nat) :
    P * R + P' * R' + (P' * R + P * R') = (R + R') * (P + P') := by
  rw [add_mul_split, Nat.mul_add, Nat.mul_add, Nat.mul_comm R P, Nat.mul_comm R P',
    Nat.mul_comm R' P, Nat.mul_comm R' P']
  exact (Naturals.add_regroup _ _ _ _).symm

/-- **The spread of two pools, exactly**: twice the part alike on both sides, plus the rule's cross
sum times the populations' spread. -/
theorem pool_spread_eq (u v x y : CarrierCounts) :
    spread (Drawn.pool u v x) (Drawn.pool u v y) =
      2 * (x.carrier * y.carrier * (u.carrier * u.other) + x.other * y.other * (v.carrier * v.other)) +
        crossSum u v * spread x y := by
  show (Drawn.pool u v x).carrier * (Drawn.pool u v y).other +
    (Drawn.pool u v y).carrier * (Drawn.pool u v x).other = _
  rw [pool_cross_left, pool_cross_right]
  exact (Nat.add_add_add_comm _ _ _ _).trans
    (Naturals.add_congr (Naturals.two_mul _).symm (cross_sum _ _ _ _))

/-- The spread grows at least by the cross sum at each step. -/
theorem pool_spread (u v x y : CarrierCounts) :
    crossSum u v * spread x y ≤ spread (Drawn.pool u v x) (Drawn.pool u v y) :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (pool_spread_eq u v x y).symm)

/-! ## Along courses -/

theorem gap_along {u v x y : CarrierCounts} {e g : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e)
    (pop : Gap (x.carrier * y.other) (y.carrier * x.other) g) :
    ∀ t, Gap ((course u v x t).carrier * (course u v y t).other)
      ((course u v y t).carrier * (course u v x t).other) (e ^ t * g)
  | 0 => Gap.of_eq (Nat.one_mul g).symm pop
  | t + 1 => Gap.of_eq ((mul_assoc_nat e (e ^ t) g).symm.trans (congrArg (· * g) (Nat.mul_comm e (e ^ t))))
      (pool_gap rule (gap_along rule pop t))

/-- Along courses the spread is at least the cross sum to the `t` times the start's. -/
theorem course_spread (u v x y : CarrierCounts) :
    ∀ t, spread x y * crossSum u v ^ t ≤ spread (course u v x t) (course u v y t)
  | 0 => Nat.le_of_eq (Nat.mul_one _)
  | t + 1 =>
    calc spread x y * crossSum u v ^ (t + 1)
        = spread x y * crossSum u v ^ t * crossSum u v := (mul_assoc_nat _ _ _).symm
      _ ≤ spread (course u v x t) (course u v y t) * crossSum u v :=
          Nat.mul_le_mul_right _ (course_spread u v x y t)
      _ = crossSum u v * spread (course u v x t) (course u v y t) := Nat.mul_comm _ _
      _ ≤ spread (course u v x (t + 1)) (course u v y (t + 1)) := pool_spread u v _ _

/-- **Along courses**: the cross gap is exactly `e ^ t` times the start's, and the spread is at
least `g` times the cross sum to the `t`. -/
theorem course_gap {u v x y : CarrierCounts} {e g : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e)
    (pop : Gap (x.carrier * y.other) (y.carrier * x.other) g) (t : Nat) :
    Gap ((course u v x t).carrier * (course u v y t).other)
        ((course u v y t).carrier * (course u v x t).other) (e ^ t * g) ∧
      g * crossSum u v ^ t ≤ spread (course u v x t) (course u v y t) :=
  ⟨gap_along rule pop t, Nat.le_trans (Nat.mul_le_mul_right _ pop.le_add) (course_spread u v x y t)⟩

/-- Signed along courses, where the rule's determinant is `e ≥ 0`. -/
theorem course_kept {u v x y : CarrierCounts} {e g : Nat}
    (rule : u.carrier * v.other = v.carrier * u.other + e)
    (pop : x.carrier * y.other = y.carrier * x.other + g) :
    ∀ t, (course u v x t).carrier * (course u v y t).other =
      (course u v y t).carrier * (course u v x t).other + e ^ t * g
  | 0 => pop.trans (congrArg (_ + ·) (Nat.one_mul g).symm)
  | t + 1 => (pool_kept rule (course_kept rule pop t)).trans (congrArg (_ + ·)
      ((mul_assoc_nat e (e ^ t) g).symm.trans (congrArg (· * g) (Nat.mul_comm e (e ^ t)))))

theorem lt_double_add {a e : Nat} (lt : e < a + e + a) : 0 < a :=
  match a, lt with
  | 0, lt => (Nat.lt_irrefl e (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (Nat.zero_add e)))).elim
  | _ + 1, _ => Nat.succ_pos _

theorem lt_add_double {a e : Nat} (lt : e < a + (a + e)) : 0 < a :=
  match a, lt with
  | 0, lt => (Nat.lt_irrefl e (Nat.lt_of_lt_of_le lt
      (Nat.le_of_eq ((Nat.zero_add _).trans (Nat.zero_add e))))).elim
  | _ + 1, _ => Nat.succ_pos _

/-- **The one-step factor is below one exactly where both kinds leave carriers.** -/
theorem factor_lt_one_iff {u v : CarrierCounts} {e : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) :
    e < crossSum u v ↔ 0 < u.carrier ∧ 0 < v.carrier := by
  show e < u.carrier * v.other + v.carrier * u.other ↔ _
  constructor
  · intro lt
    cases rule with
    | inl h =>
      rw [h] at lt
      have r' : 0 < v.carrier * u.other := lt_double_add lt
      have r : 0 < u.carrier * v.other :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le r' (Nat.le_add_right _ e)) (Nat.le_of_eq h.symm)
      exact ⟨pos_left_of_mul_pos r, pos_left_of_mul_pos r'⟩
    | inr h =>
      rw [h] at lt
      have r : 0 < u.carrier * v.other := lt_add_double lt
      have r' : 0 < v.carrier * u.other :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le r (Nat.le_add_right _ e)) (Nat.le_of_eq h.symm)
      exact ⟨pos_left_of_mul_pos r, pos_left_of_mul_pos r'⟩
  · intro both
    have r : 0 < u.carrier * v.other := Nat.mul_pos both.1 v.other_pos
    have r' : 0 < v.carrier * u.other := Nat.mul_pos both.2 u.other_pos
    cases rule with
    | inl h =>
      rw [h]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left r') (Nat.le_add_right _ _)
    | inr h =>
      rw [h]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left r) (Nat.le_add_left _ _)

/-- The spread after one step of the pair `⟨0, 1⟩`, `⟨n, 1⟩`. -/
theorem spread_one_step (u v : CarrierCounts) (n : Nat) :
    spread (Drawn.pool u v ⟨0, 1, Nat.zero_lt_one⟩) (Drawn.pool u v ⟨n, 1, Nat.zero_lt_one⟩) =
      2 * (v.carrier * v.other) + crossSum u v * n := by
  rw [pool_spread_eq]
  show 2 * (0 * n * (u.carrier * u.other) + 1 * 1 * (v.carrier * v.other)) +
    crossSum u v * (0 * 1 + n * 1) = _
  rw [Nat.zero_mul n, Nat.zero_mul (u.carrier * u.other), Nat.zero_add (1 * 1 * (v.carrier * v.other)),
    Nat.one_mul 1, Nat.one_mul (v.carrier * v.other), Nat.zero_mul 1, Nat.zero_add (n * 1),
    Nat.mul_one n]

/-- **No smaller one-step factor holds over all pairs.** For every `c / d` below `e / crossSum`,
some pair (`⟨0, 1⟩` against `⟨n, 1⟩`, whose gap and spread are both `n`) has, after one step, gap
`e * n` and a gap over spread above `c / d`. -/
theorem one_step_factor_sharp {u v : CarrierCounts} {e c d : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) (below : c * crossSum u v < d * e) :
    ∃ n, Gap ((Drawn.pool u v ⟨0, 1, Nat.zero_lt_one⟩).carrier * (Drawn.pool u v ⟨n, 1, Nat.zero_lt_one⟩).other)
        ((Drawn.pool u v ⟨n, 1, Nat.zero_lt_one⟩).carrier * (Drawn.pool u v ⟨0, 1, Nat.zero_lt_one⟩).other)
        (e * n) ∧
      c * spread (Drawn.pool u v ⟨0, 1, Nat.zero_lt_one⟩) (Drawn.pool u v ⟨n, 1, Nat.zero_lt_one⟩) <
        d * (e * n) := by
  refine ⟨c * (2 * (v.carrier * v.other)) + 1, pool_gap rule (.inr ?_), ?_⟩
  · show (c * (2 * (v.carrier * v.other)) + 1) * 1 = 0 * 1 + (c * (2 * (v.carrier * v.other)) + 1)
    rw [Nat.zero_mul 1, Nat.zero_add, Nat.mul_one]
  · rw [spread_one_step]
    calc c * (2 * (v.carrier * v.other) + crossSum u v * (c * (2 * (v.carrier * v.other)) + 1))
        = c * (2 * (v.carrier * v.other)) +
            c * crossSum u v * (c * (2 * (v.carrier * v.other)) + 1) := by
          rw [Nat.mul_add, mul_assoc_nat c (crossSum u v)]
      _ < c * crossSum u v * (c * (2 * (v.carrier * v.other)) + 1) +
            (c * (2 * (v.carrier * v.other)) + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
      _ = (c * crossSum u v + 1) * (c * (2 * (v.carrier * v.other)) + 1) := by
          rw [add_mul_split, Nat.one_mul]
      _ ≤ d * e * (c * (2 * (v.carrier * v.other)) + 1) := Nat.mul_le_mul_right _ below
      _ = d * (e * (c * (2 * (v.carrier * v.other)) + 1)) := mul_assoc_nat _ _ _

/-! ## Uniform forgetting -/

theorem pow_le_pow_of_le {a b : Nat} (le : a ≤ b) : ∀ t, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (pow_le_pow_of_le le t) le

theorem pow_pos_of_pos {a : Nat} (pos : 0 < a) : ∀ t, 0 < a ^ t
  | 0 => Nat.zero_lt_one
  | t + 1 => Nat.mul_pos (pow_pos_of_pos pos t) pos

theorem bernoulli_identity (b k : Nat) :
    b ^ k * (b + k + 1) + k * b ^ (k + 1) = (k + 1) * (b + 1) * b ^ k := by
  show b ^ k * (b + k + 1) + k * (b ^ k * b) = _
  rw [mul_turn k (b ^ k) b, ← Nat.mul_add, Nat.mul_comm ((k + 1) * (b + 1)) (b ^ k),
    Nat.mul_succ (k + 1) b, Nat.succ_mul k b, Nat.add_comm (b + k + 1) (k * b), Nat.add_assoc b k 1,
    Nat.add_assoc (k * b) b (k + 1)]

/-- `b ^ k * (b + k + 1) ≤ (b + 1) ^ (k + 1)`, the case `x = b + 1`, `y = b` of
`FreeEnergyCounting.bernoulli`. -/
theorem bernoulli_floor (b k : Nat) : b ^ k * (b + k + 1) ≤ (b + 1) ^ (k + 1) :=
  le_of_add_le_add_right (k * b ^ (k + 1))
    (Nat.le_trans (Nat.le_of_eq (bernoulli_identity b k)) (FreeEnergyCounting.bernoulli (b + 1) b k))

theorem many_le_pow (b M k : Nat) (enough : M * b ≤ k + 1) : M * b ^ (k + 1) ≤ (b + 1) ^ (k + 1) :=
  calc M * b ^ (k + 1) = b ^ k * (M * b) := mul_turn M (b ^ k) b
    _ ≤ b ^ k * (b + k + 1) := Nat.mul_le_mul_left _
        (Nat.le_trans enough (Nat.add_le_add_right (Nat.le_add_left k b) 1))
    _ ≤ (b + 1) ^ (k + 1) := bernoulli_floor b k

theorem many_le_pow_mul (b : Nat) : ∀ N, N * b ^ (N * (b + 1)) ≤ (b + 1) ^ (N * (b + 1))
  | 0 => Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
  | n + 1 => many_le_pow b (n + 1) ((n + 1) * b + n)
      (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_succ _))

theorem eq_zero_of_mul_le_zero {b M : Nat} (hb : 0 < b) : b * M ≤ 0 → M = 0 :=
  match M with
  | 0 => fun _ => rfl
  | j + 1 => fun le => (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hb (Nat.le_add_left b (b * j))) le)).elim

/-- From `b * M ≤ t` on, `M * b ^ t ≤ (b + 1) ^ t`. -/
theorem pow_floor (b M : Nat) (hb : 0 < b) : ∀ t, b * M ≤ t → M * b ^ t ≤ (b + 1) ^ t
  | 0, enough => by
    rw [eq_zero_of_mul_le_zero hb enough]
    exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
  | k + 1, enough => many_le_pow b M k (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm M b)) enough)

/-- **Forgetting from a factor below one.** Where the rule's factor `e / crossSum` is below one,
after `N * (e + 1)` steps every pair's gap is at most a `1 / N` share of its spread. -/
theorem forgets_of_factor {u v : CarrierCounts} {e : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) (factor : e < crossSum u v) (N : Nat)
    {x y : CarrierCounts} {g : Nat} (pop : Gap (x.carrier * y.other) (y.carrier * x.other) g) :
    N * (e ^ (N * (e + 1)) * g) ≤ spread (course u v x (N * (e + 1))) (course u v y (N * (e + 1))) :=
  calc N * (e ^ (N * (e + 1)) * g) = N * e ^ (N * (e + 1)) * g := (mul_assoc_nat _ _ _).symm
    _ ≤ (e + 1) ^ (N * (e + 1)) * g := Nat.mul_le_mul_right g (many_le_pow_mul e N)
    _ ≤ crossSum u v ^ (N * (e + 1)) * g := Nat.mul_le_mul_right g (pow_le_pow_of_le (Nat.succ_le_of_lt factor) _)
    _ = g * crossSum u v ^ (N * (e + 1)) := Nat.mul_comm _ _
    _ ≤ spread (course u v x (N * (e + 1))) (course u v y (N * (e + 1))) := (course_gap rule pop _).2

theorem counts_ext : ∀ {x y : CarrierCounts}, x.carrier = y.carrier → x.other = y.other → x = y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

theorem regroup_two (a b P Q R S X Y : Nat) :
    (a * P + b * Q) * X + (a * R + b * S) * Y = a * (P * X + R * Y) + b * (Q * X + S * Y) := by
  rw [add_mul_split, add_mul_split, Nat.mul_add, Nat.mul_add, mul_assoc_nat a P X, mul_assoc_nat b Q X,
    mul_assoc_nat a R Y, mul_assoc_nat b S Y]
  exact Nat.add_add_add_comm _ _ _ _

/-- **Two generations are one step of the rule's square**: carriers leaving as `u`'s image, others
as `v`'s. -/
theorem pool_pool (u v x : CarrierCounts) :
    Drawn.pool u v (Drawn.pool u v x) = Drawn.pool (Drawn.pool u v u) (Drawn.pool u v v) x :=
  counts_ext (regroup_two x.carrier x.other u.carrier v.carrier u.other v.other u.carrier v.carrier)
    (regroup_two x.carrier x.other u.carrier v.carrier u.other v.other u.other v.other)

theorem course_two (u v x : CarrierCounts) :
    ∀ t, course u v x (2 * t) = course (Drawn.pool u v u) (Drawn.pool u v v) x t
  | 0 => rfl
  | t + 1 => (congrArg (fun z => Drawn.pool u v (Drawn.pool u v z)) (course_two u v x t)).trans
      (pool_pool u v _)

/-- **Where the others leave carriers, two generations contract**: the square's determinant gap is
`e * e` and lies below its cross sum (`factor_lt_one_iff`). -/
theorem two_step_factor {u v : CarrierCounts} {e : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) (hv : 0 < v.carrier) :
    Gap ((Drawn.pool u v u).carrier * (Drawn.pool u v v).other)
        ((Drawn.pool u v v).carrier * (Drawn.pool u v u).other) (e * e) ∧
      e * e < crossSum (Drawn.pool u v u) (Drawn.pool u v v) :=
  have gap := pool_gap rule rule
  ⟨gap, (factor_lt_one_iff gap).mpr
    ⟨Nat.lt_of_lt_of_le (Nat.mul_pos u.other_pos hv) (Nat.le_add_left _ _),
     Nat.lt_of_lt_of_le (Nat.mul_pos v.other_pos hv) (Nat.le_add_left _ _)⟩⟩

theorem pow_two_mul (e : Nat) : ∀ t, e ^ (2 * t) = (e * e) ^ t
  | 0 => rfl
  | t + 1 => (mul_assoc_nat (e ^ (2 * t)) e e).trans (congrArg (· * (e * e)) (pow_two_mul e t))

/-- **Uniform forgetting.** Where the others leave carriers, after `2 * N * (e * e + 1)` generations
the cross gap of every pair of courses, `e ^ (2 * N * (e * e + 1))` times the start's, is at most a
`1 / N` share of their spread, whatever the starts. -/
theorem uniform_forgetting {u v : CarrierCounts} {e : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) (hv : 0 < v.carrier) (N : Nat) :
    ∀ x y g, Gap (x.carrier * y.other) (y.carrier * x.other) g →
      N * (e ^ (2 * N * (e * e + 1)) * g) ≤
        spread (course u v x (2 * N * (e * e + 1))) (course u v y (2 * N * (e * e + 1))) := by
  intro x y g pop
  have two := two_step_factor rule hv
  rw [mul_assoc_nat 2 N (e * e + 1), course_two u v x, course_two u v y, pow_two_mul]
  exact forgets_of_factor two.1 two.2 N pop

theorem carriers_gone {u v : CarrierCounts} (hu : u.carrier = 0) (hv : v.carrier = 0)
    (x : CarrierCounts) : (Drawn.pool u v x).carrier = 0 := by
  show x.carrier * u.carrier + x.other * v.carrier = 0
  rw [hu, hv, Nat.mul_zero x.carrier, Nat.mul_zero x.other]

theorem none_return {u v x : CarrierCounts} (hv : v.carrier = 0) (hx : x.carrier = 0) :
    ∀ t, (course u v x t).carrier = 0
  | 0 => hx
  | t + 1 => by
    show (course u v x t).carrier * u.carrier + (course u v x t).other * v.carrier = 0
    rw [none_return hv hx t, hv, Nat.zero_mul, Nat.mul_zero]

theorem carriers_stay {u v x : CarrierCounts} (hu : 0 < u.carrier) (hx : 0 < x.carrier) :
    ∀ t, 0 < (course u v x t).carrier
  | 0 => hx
  | t + 1 => Nat.lt_of_lt_of_le (Nat.mul_pos (carriers_stay hu hx t) hu) (Nat.le_add_right _ _)

/-- **Without a way back no forgetting.** Where the others leave no carriers and the carriers leave
some, the courses from one carrier with one other and from one other alone have, at every step, a
cross gap equal to their spread, and that spread is positive. -/
theorem no_return_keeps_gap {u v : CarrierCounts} (hv : v.carrier = 0) (hu : 0 < u.carrier) (t : Nat) :
    Gap ((course u v ⟨1, 1, Nat.zero_lt_one⟩ t).carrier * (course u v ⟨0, 1, Nat.zero_lt_one⟩ t).other)
        ((course u v ⟨0, 1, Nat.zero_lt_one⟩ t).carrier * (course u v ⟨1, 1, Nat.zero_lt_one⟩ t).other)
        (spread (course u v ⟨1, 1, Nat.zero_lt_one⟩ t) (course u v ⟨0, 1, Nat.zero_lt_one⟩ t)) ∧
      0 < spread (course u v ⟨1, 1, Nat.zero_lt_one⟩ t) (course u v ⟨0, 1, Nat.zero_lt_one⟩ t) := by
  have z := none_return (u := u) (x := ⟨0, 1, Nat.zero_lt_one⟩) hv rfl t
  have p := Nat.mul_pos (carriers_stay (v := v) (x := ⟨1, 1, Nat.zero_lt_one⟩) hu Nat.zero_lt_one t)
    (course u v ⟨0, 1, Nat.zero_lt_one⟩ t).other_pos
  show Gap _ _ (_ * _ + (course u v ⟨0, 1, Nat.zero_lt_one⟩ t).carrier * _) ∧
    0 < _ * _ + (course u v ⟨0, 1, Nat.zero_lt_one⟩ t).carrier * _
  rw [z, Nat.zero_mul, Nat.add_zero]
  exact ⟨.inl (Nat.zero_add _).symm, p⟩

/-- **Uniform forgetting holds exactly where the others leave carriers, or the carriers leave
none.** For every `N` some number of generations brings every pair's gap within a `1 / N` share of
its spread exactly then. -/
theorem forgets_iff (u v : CarrierCounts) :
    (∀ N, ∃ T, ∀ x y g, Gap (x.carrier * y.other) (y.carrier * x.other) g → ∀ g',
        Gap ((course u v x T).carrier * (course u v y T).other)
          ((course u v y T).carrier * (course u v x T).other) g' →
        N * g' ≤ spread (course u v x T) (course u v y T)) ↔
      (0 < v.carrier ∨ u.carrier = 0) := by
  constructor
  · intro H
    cases zero_or_pos v.carrier with
    | inr hv => exact .inl hv
    | inl hv0 =>
      cases zero_or_pos u.carrier with
      | inl hu0 => exact .inr hu0
      | inr hu =>
        exfalso
        cases H 2 with
        | intro T h =>
          have keep := no_return_keeps_gap hv0 hu T
          have le := h ⟨1, 1, Nat.zero_lt_one⟩ ⟨0, 1, Nat.zero_lt_one⟩ 1 (.inl rfl) _ keep.1
          rw [Naturals.two_mul] at le
          exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le keep.2
            (Naturals.le_of_add_le_add_left (Nat.le_trans le (Nat.le_of_eq (Nat.add_zero _).symm))))
  · intro h N
    cases zero_or_pos v.carrier with
    | inr hv =>
      cases gap_exists (u.carrier * v.other) (v.carrier * u.other) with
      | intro e rule =>
        exact ⟨2 * N * (e * e + 1), fun x y g pop g' gap' =>
          Nat.le_trans (Nat.le_of_eq (congrArg (N * ·) (Gap.unique gap' (course_gap rule pop _).1)))
            (uniform_forgetting rule hv N x y g pop)⟩
    | inl hv0 =>
      have hu0 : u.carrier = 0 :=
        h.elim (fun hv => (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hv (Nat.le_of_eq hv0))).elim) id
      refine ⟨1, fun x y _ _ g' gap' => ?_⟩
      have zx : (course u v x 1).carrier = 0 := carriers_gone hu0 hv0 x
      have zy : (course u v y 1).carrier = 0 := carriers_gone hu0 hv0 y
      rw [zx, zy, Nat.zero_mul, Nat.zero_mul] at gap'
      rw [Gap.unique gap' (Or.inl rfl : Gap 0 0 0), Nat.mul_zero]
      exact Nat.zero_le _

/-! ## Where the courses settle -/

/-- **The mediant step**: where a carrier's offspring favour the carriers at least as another's do,
each generation lies between `v` and `u` in share. -/
theorem mediant_between {u v : CarrierCounts} (readers : order.le v u) (x : CarrierCounts) :
    order.le v (Drawn.pool u v x) ∧ order.le (Drawn.pool u v x) u :=
  ⟨calc v.carrier * (x.carrier * u.other + x.other * v.other)
        = x.carrier * (v.carrier * u.other) + x.other * (v.carrier * v.other) := by
          rw [Nat.mul_add, mul_turn v.carrier x.carrier, mul_turn v.carrier x.other]
      _ ≤ x.carrier * (u.carrier * v.other) + x.other * (v.carrier * v.other) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ readers) _
      _ = (x.carrier * u.carrier + x.other * v.carrier) * v.other := by
          rw [add_mul_split, mul_assoc_nat, mul_assoc_nat],
   calc (x.carrier * u.carrier + x.other * v.carrier) * u.other
        = x.carrier * (u.carrier * u.other) + x.other * (v.carrier * u.other) := by
          rw [add_mul_split, mul_assoc_nat, mul_assoc_nat]
      _ ≤ x.carrier * (u.carrier * u.other) + x.other * (u.carrier * v.other) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ readers) _
      _ = u.carrier * (x.carrier * u.other + x.other * v.other) := by
          rw [Nat.mul_add, mul_turn u.carrier x.carrier, mul_turn u.carrier x.other]⟩

theorem course_mono {u v a b : CarrierCounts} (readers : order.le v u) (le : order.le a b) :
    ∀ t, order.le (course u v a t) (course u v b t)
  | 0 => le
  | t + 1 => Drawn.pool_mono readers (course_mono readers le t)

/-- **Every course is bracketed from its first generation on** by the courses from `v` and from `u`
(`Drawn.pool_mono` pushes the mediant step forward). -/
theorem bracketed {u v : CarrierCounts} (readers : order.le v u) (x : CarrierCounts) (t : Nat) :
    order.le (course u v v t) (course u v x (t + 1)) ∧ order.le (course u v x (t + 1)) (course u v u t) :=
  ⟨Eq.subst (motive := fun z => order.le (course u v v t) z) (Law.orbit_shift (Drawn.pool u v) x t).symm
      (course_mono readers (mediant_between readers x).1 t),
   Eq.subst (motive := fun z => order.le z (course u v u t)) (Law.orbit_shift (Drawn.pool u v) x t).symm
      (course_mono readers (mediant_between readers x).2 t)⟩

/-- **The bracket's width at the rule's factor**: the courses from `u` and from `v` have, at step
`t`, cross gap `e ^ (t + 1)` and spread at least the cross sum to the `t + 1`; so the bracket's gap
over its spread is at most `(e / crossSum) ^ (t + 1)`, an upper bound that is below one only where
`bracket_factor_lt_one_iff` says. -/
theorem bracket_width {u v : CarrierCounts} {e : Nat}
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) (t : Nat) :
    Gap ((course u v u t).carrier * (course u v v t).other)
        ((course u v v t).carrier * (course u v u t).other) (e ^ (t + 1)) ∧
      crossSum u v ^ (t + 1) ≤ spread (course u v u t) (course u v v t) :=
  ⟨gap_along rule rule t, Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (course_spread u v u v t)⟩

/-- **Where a carrier's offspring favour the carriers at least as another's do, the bracket's factor
is below one exactly where the others leave carriers** (`factor_lt_one_iff`; `order.le v u` gives
`0 < u.carrier` from `0 < v.carrier`). Where `v.carrier = 0 < u.carrier`, as in mutation
(`k = w + s > 0`), `e = crossSum u v > 0` and the factor is one; where both carriers are zero,
`e = crossSum u v = 0`, there is no ratio, and the bracket's gap is zero. -/
theorem bracket_factor_lt_one_iff {u v : CarrierCounts} {e : Nat} (readers : order.le v u)
    (rule : Gap (u.carrier * v.other) (v.carrier * u.other) e) :
    e < crossSum u v ↔ 0 < v.carrier :=
  (factor_lt_one_iff rule).trans
    ⟨fun both => both.2, fun hv =>
      ⟨pos_left_of_mul_pos (Nat.lt_of_lt_of_le (Nat.mul_pos hv u.other_pos) readers), hv⟩⟩

/-! ## One-way mutation as the case `v.carrier = 0` -/

theorem run_parts {k m w c d : Nat} (hm : 0 < m) (hw : 0 < w) (hd : 0 < d) :
    ∀ t, (Reproduction.Mutation.run k m w c d t).1 = (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).carrier ∧
      (Reproduction.Mutation.run k m w c d t).2 = (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).other
  | 0 => ⟨rfl, rfl⟩
  | t + 1 =>
    match run_parts (k := k) (c := c) hm hw hd t with
    | ⟨h1, h2⟩ =>
      ⟨by
        show (Reproduction.Mutation.run k m w c d t).1 * k =
          (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).carrier * k +
            (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).other * 0
        rw [Nat.mul_zero, Nat.add_zero, h1],
       by
        show (Reproduction.Mutation.run k m w c d t).1 * m + (Reproduction.Mutation.run k m w c d t).2 * w =
          (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).carrier * m +
            (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).other * w
        rw [h1, h2]⟩

/-- **One-way mutation is a course of the pool**: carriers leaving `k` carriers and `m` others,
others leaving `w` others and no carriers. -/
theorem run_eq_course {k m w c d : Nat} (hm : 0 < m) (hw : 0 < w) (hd : 0 < d) (t : Nat) :
    ((Reproduction.Mutation.run k m w c d t).1, (Reproduction.Mutation.run k m w c d t).2) =
      ((course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).carrier, (course ⟨k, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).other) := by
  rw [(run_parts (k := k) (c := c) hm hw hd t).1, (run_parts (k := k) (c := c) hm hw hd t).2]

/-- **The balance is an eigen-direction**: with `k = w + s`, the population `⟨s, m⟩` is carried to
`w + s` times itself. -/
theorem balance_eigen (s m w : Nat) (hm : 0 < m) (hw : 0 < w) :
    Drawn.pool ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ ⟨s, m, hm⟩ =
      ⟨(w + s) * s, (w + s) * m, Nat.mul_pos (Nat.lt_of_lt_of_le hw (Nat.le_add_right w s)) hm⟩ :=
  counts_ext
    (by show s * (w + s) + m * 0 = (w + s) * s; rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm s (w + s)])
    (by show s * m + m * w = (w + s) * m; rw [add_mul_split, Nat.mul_comm m w, Nat.add_comm (s * m) (w * m)])

theorem pool_scale (u v : CarrierCounts) {y z : CarrierCounts} {K : Nat}
    (hc : z.carrier = K * y.carrier) (ho : z.other = K * y.other) :
    (Drawn.pool u v z).carrier = K * (Drawn.pool u v y).carrier ∧
      (Drawn.pool u v z).other = K * (Drawn.pool u v y).other := by
  constructor
  · show z.carrier * u.carrier + z.other * v.carrier = K * (y.carrier * u.carrier + y.other * v.carrier)
    rw [hc, ho, Nat.mul_add, mul_assoc_nat, mul_assoc_nat]
  · show z.carrier * u.other + z.other * v.other = K * (y.carrier * u.other + y.other * v.other)
    rw [hc, ho, Nat.mul_add, mul_assoc_nat, mul_assoc_nat]

theorem balance_course (s m w : Nat) (hm : 0 < m) (hw : 0 < w) :
    ∀ t, (course ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ ⟨s, m, hm⟩ t).carrier = (w + s) ^ t * s ∧
      (course ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ ⟨s, m, hm⟩ t).other = (w + s) ^ t * m
  | 0 => ⟨(Nat.one_mul s).symm, (Nat.one_mul m).symm⟩
  | t + 1 =>
    match balance_course s m w hm hw t with
    | ⟨hc, ho⟩ =>
      match pool_scale ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ (y := ⟨s, m, hm⟩) hc ho with
      | ⟨sc, so⟩ =>
        ⟨sc.trans ((congrArg (fun z : CarrierCounts => (w + s) ^ t * z.carrier) (balance_eigen s m w hm hw)).trans
            (mul_assoc_nat ((w + s) ^ t) (w + s) s).symm),
         so.trans ((congrArg (fun z : CarrierCounts => (w + s) ^ t * z.other) (balance_eigen s m w hm hw)).trans
            (mul_assoc_nat ((w + s) ^ t) (w + s) m).symm)⟩

theorem sum_pos {w s : Nat} (hw : 0 < w) : 0 < w + s := Nat.lt_of_lt_of_le hw (Nat.le_add_right w s)

/-! ### The deviation law, for all counts -/

/-- One generation below the balance: where `s * d = c * m + D`, the next generation of
`Mutation.run (w + s) m w` is below it by `w * D`. -/
theorem mutation_below_step {m w s c d D : Nat} (below : s * d = c * m + D) :
    s * (c * m + d * w) = c * (w + s) * m + w * D := by
  rw [Nat.mul_add, Nat.mul_comm d w, mul_turn s w d, below, Nat.mul_add, ← Nat.add_assoc,
    ← add_mul_split, Nat.add_comm s w, mul_assoc_nat c (w + s) m, mul_turn c (w + s) m]

/-- One generation above the balance: where `c * m = s * d + D`, the next generation is above it by
`w * D`. -/
theorem mutation_above_step {m w s c d D : Nat} (above : c * m = s * d + D) :
    c * (w + s) * m = s * (c * m + d * w) + w * D :=
  calc c * (w + s) * m = (w + s) * (c * m) := by rw [mul_assoc_nat c (w + s) m, mul_turn c (w + s) m]
    _ = w * (c * m) + s * (c * m) := add_mul_split w s (c * m)
    _ = w * (s * d + D) + s * (c * m) := congrArg (fun z => w * z + s * (c * m)) above
    _ = w * (s * d) + w * D + s * (c * m) := by rw [Nat.mul_add w (s * d) D]
    _ = s * (c * m) + w * (s * d) + w * D := by
        rw [Nat.add_right_comm (w * (s * d)) (w * D) (s * (c * m)),
          Nat.add_comm (w * (s * d)) (s * (c * m))]
    _ = s * (c * m) + s * (d * w) + w * D := by rw [Nat.mul_comm d w, mul_turn s w d]
    _ = s * (c * m + d * w) + w * D := by rw [Nat.mul_add]

theorem pow_succ_mul (w t g : Nat) : w * (w ^ t * g) = w ^ (t + 1) * g :=
  (mul_assoc_nat w (w ^ t) g).symm.trans (congrArg (· * g) (Nat.mul_comm w (w ^ t)))

theorem mutation_below_run {m w s c d g : Nat} (below : s * d = c * m + g) :
    ∀ t, s * (Reproduction.Mutation.run (w + s) m w c d t).2 =
      (Reproduction.Mutation.run (w + s) m w c d t).1 * m + w ^ t * g
  | 0 => below.trans (congrArg (c * m + ·) (Nat.one_mul g).symm)
  | t + 1 => (mutation_below_step (w := w) (mutation_below_run below t)).trans
      (congrArg (_ + ·) (pow_succ_mul w t g))

theorem mutation_above_run {m w s c d g : Nat} (above : c * m = s * d + g) :
    ∀ t, (Reproduction.Mutation.run (w + s) m w c d t).1 * m =
      s * (Reproduction.Mutation.run (w + s) m w c d t).2 + w ^ t * g
  | 0 => above.trans (congrArg (s * d + ·) (Nat.one_mul g).symm)
  | t + 1 => (mutation_above_step (w := w) (mutation_above_run above t)).trans
      (congrArg (_ + ·) (pow_succ_mul w t g))

/-- **Below the balance by `g` at the start, below it by `w ^ t * g` at every generation**, for all
counts, with `k = w + s` (by induction on `Mutation.run`). -/
theorem mutation_below {k m w s c d g : Nat} (hk : k = w + s) (below : s * d = c * m + g) :
    ∀ t, s * (Reproduction.Mutation.run k m w c d t).2 =
      (Reproduction.Mutation.run k m w c d t).1 * m + w ^ t * g := by
  subst hk
  exact mutation_below_run below

/-- **Above the balance by `g` at the start, above it by `w ^ t * g` at every generation**, for all
counts, with `k = w + s`. -/
theorem mutation_above {k m w s c d g : Nat} (hk : k = w + s) (above : c * m = s * d + g) :
    ∀ t, (Reproduction.Mutation.run k m w c d t).1 * m =
      s * (Reproduction.Mutation.run k m w c d t).2 + w ^ t * g := by
  subst hk
  exact mutation_above_run above

/-- **The deviation from the balance is multiplied by exactly `w`.** With `k = w + s` and any counts,
the gap between `c * m` and `s * d` at the start becomes `w ^ t` times itself after `t`
generations (`mutation_below`, `mutation_above`). -/
theorem mutation_deviation {k m w s c d g : Nat} (hk : k = w + s) (dev : Gap (c * m) (s * d) g) :
    ∀ t, Gap ((Reproduction.Mutation.run k m w c d t).1 * m)
      (s * (Reproduction.Mutation.run k m w c d t).2) (w ^ t * g) := fun t =>
  match dev with
  | .inl above => .inl (mutation_above hk above t)
  | .inr below => .inr (mutation_below hk below t)

/-! ### The same law through the pool (join witnesses) -/

/-- **Join witness, not a new result**: `mutation_deviation` at positive `m`, `w`, `d`, derived
through the pool: `run_eq_course`, `course_gap` (so `pool_gap`) at the balance `⟨s, m⟩`, and the
balance's course. It shows by proof term that `Mutation` is the `v.carrier = 0` case of the pool
law. -/
theorem mutation_deviation_through_pool {k m w s c d g : Nat} (hk : k = w + s) (hm : 0 < m)
    (hw : 0 < w) (hd : 0 < d) (dev : Gap (c * m) (s * d) g) :
    ∀ t, Gap ((Reproduction.Mutation.run k m w c d t).1 * m) (s * (Reproduction.Mutation.run k m w c d t).2)
      (w ^ t * g) := by
  subst hk
  intro t
  have rule : Gap ((w + s) * w) (0 * m) ((w + s) * w) := .inl (by rw [Nat.zero_mul, Nat.zero_add])
  have gap := (course_gap (u := ⟨w + s, m, hm⟩) (v := ⟨0, w, hw⟩) (x := ⟨c, d, hd⟩) (y := ⟨s, m, hm⟩)
    rule dev t).1
  have pair := run_eq_course (k := w + s) (c := c) hm hw hd t
  have p1 : (Reproduction.Mutation.run (w + s) m w c d t).1 =
      (course ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).carrier := congrArg Prod.fst pair
  have p2 : (Reproduction.Mutation.run (w + s) m w c d t).2 =
      (course ⟨w + s, m, hm⟩ ⟨0, w, hw⟩ ⟨c, d, hd⟩ t).other := congrArg Prod.snd pair
  have bal := balance_course s m w hm hw t
  rw [← p1, ← p2, bal.1, bal.2] at gap
  exact Gap.cancel (pow_pos_of_pos (sum_pos (s := s) hw) t)
    (Gap.congr (mul_turn _ _ _) (mul_assoc_nat _ _ _)
      ((congrArg (· * g) (Naturals.mul_pow_eq _ _ _)).trans (mul_assoc_nat _ _ _)) gap)

/-- **Join witness, signed**: `mutation_below` at positive `m`, `w`, `d`, derived through `pool_kept`
(`course_kept`) at the balance. -/
theorem mutation_below_through_pool {k m w s c d g : Nat} (hk : k = w + s) (hm : 0 < m) (hw : 0 < w)
    (hd : 0 < d) (below : s * d = c * m + g) :
    ∀ t, s * (Reproduction.Mutation.run k m w c d t).2 = (Reproduction.Mutation.run k m w c d t).1 * m + w ^ t * g := by
  subst hk
  intro t
  have rule : (w + s) * w = 0 * m + (w + s) * w := by rw [Nat.zero_mul, Nat.zero_add]
  have kept := course_kept (u := ⟨w + s, m, hm⟩) (v := ⟨0, w, hw⟩) (x := ⟨s, m, hm⟩) (y := ⟨c, d, hd⟩)
    rule below t
  have parts := run_parts (k := w + s) (c := c) hm hw hd t
  have bal := balance_course s m w hm hw t
  rw [← parts.1, ← parts.2, bal.1, bal.2] at kept
  have pos := pow_pos_of_pos (sum_pos (s := s) hw) t
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_add, ← mul_assoc_nat, kept, mul_turn, Naturals.mul_pow_eq, mul_assoc_nat]

/-- **Join witness for the stock law, not a new result**: the statement of the stock
`Reproduction.Mutation.below_always` (which holds for all counts), at `k = w + s` and positive `m`,
`w`, `d`, re-derived as the sign case of the pool law (`mutation_below_through_pool`, so
`course_kept` and `pool_kept`). Started at or below the balance, every generation is at or below
it. -/
theorem below_always_through_pool {k m w s c d : Nat} (hk : k = w + s) (hm : 0 < m) (hw : 0 < w) (hd : 0 < d)
    (below : c * m + d * w ≤ d * k) :
    ∀ t, (Reproduction.Mutation.run k m w c d t).1 * m + (Reproduction.Mutation.run k m w c d t).2 * w ≤
      (Reproduction.Mutation.run k m w c d t).2 * k := by
  subst hk
  intro t
  have le : c * m ≤ s * d := by
    rw [Nat.mul_add, Nat.add_comm (d * w) (d * s)] at below
    exact Nat.le_trans (le_of_add_le_add_right _ below) (Nat.le_of_eq (Nat.mul_comm d s))
  cases le_dest le with
  | intro g hg =>
    have b := mutation_below_through_pool rfl hm hw hd hg t
    rw [Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ (w ^ t * g))
        (Nat.le_of_eq (b.symm.trans (Nat.mul_comm _ _)))) _)
      (Nat.le_of_eq (Nat.add_comm _ _))

/-! ### Convergence to the balance, and its limit -/

theorem run_fst (k m w c d : Nat) : ∀ t, (Reproduction.Mutation.run k m w c d t).1 = c * k ^ t
  | 0 => (Nat.mul_one c).symm
  | t + 1 => (congrArg (· * k) (run_fst k m w c d t)).trans (mul_assoc_nat c (k ^ t) k)

/-- The arithmetic floor behind `mutation_converges`: where `c * m + s * d ≤ q * (c * m)`, from
generation `w * N * q` on, `N * (w ^ t * g)` is at most `run.1 * m + s * run.2`, for the start's
own gap `g` (`dev`; the proof uses only `g ≤ c * m + s * d`, `Gap.le_add`). -/
theorem deviation_floor {k m w s c d g q : Nat} (hk : k = w + s) (hs : 0 < s) (hw : 0 < w)
    (ratio : c * m + s * d ≤ q * (c * m)) (dev : Gap (c * m) (s * d) g) (N : Nat) :
    ∀ t, w * N * q ≤ t → N * (w ^ t * g) ≤
      (Reproduction.Mutation.run k m w c d t).1 * m + s * (Reproduction.Mutation.run k m w c d t).2 := by
  subst hk
  intro t enough
  calc N * (w ^ t * g)
      ≤ N * (w ^ t * (q * (c * m))) :=
        Nat.mul_le_mul_left N (Nat.mul_le_mul_left (w ^ t) (Nat.le_trans dev.le_add ratio))
    _ = N * q * w ^ t * (c * m) := by
        rw [← mul_assoc_nat (w ^ t) q, ← mul_assoc_nat N, Nat.mul_comm (w ^ t) q, ← mul_assoc_nat N q]
    _ ≤ (w + s) ^ t * (c * m) := Nat.mul_le_mul_right _ (Nat.le_trans
        (pow_floor w (N * q) hw t (Nat.le_trans (Nat.le_of_eq (mul_assoc_nat w N q).symm) enough))
        (pow_le_pow_of_le (Nat.add_le_add_left hs w) t))
    _ = (Reproduction.Mutation.run (w + s) m w c d t).1 * m := by
        rw [run_fst, ← mul_assoc_nat, Nat.mul_comm ((w + s) ^ t) c]
    _ ≤ _ := Nat.le_add_right _ _

/-- **Every run converges to the balance in share, at a rate uniform in the start's share.** With
`k = w + s`, `0 < s`, `0 < w` and `c * m + s * d ≤ q * (c * m)`: from generation `w * N * q` on,
the run's own deviation from the balance (the gap `g'` between `run.1 * m` and `s * run.2`) is at
most a `1 / N` share of `run.1 * m + s * run.2` (through `mutation_deviation` and `Gap.unique`). The
modulus is linear in `N`; the law itself is geometric, the deviation being exactly `w ^ t` times
the start's (`mutation_deviation`) and the carriers' part `c * m * (w + s) ^ t` (`run_fst`). -/
theorem mutation_converges {k m w s c d q : Nat} (hk : k = w + s) (hs : 0 < s) (hw : 0 < w)
    (ratio : c * m + s * d ≤ q * (c * m)) (N : Nat) :
    ∀ t, w * N * q ≤ t → ∀ g', Gap ((Reproduction.Mutation.run k m w c d t).1 * m)
        (s * (Reproduction.Mutation.run k m w c d t).2) g' →
      N * g' ≤ (Reproduction.Mutation.run k m w c d t).1 * m + s * (Reproduction.Mutation.run k m w c d t).2 := by
  intro t enough g' gap'
  cases gap_exists (c * m) (s * d) with
  | intro g dev =>
    rw [Gap.unique gap' (mutation_deviation hk dev t)]
    exact deviation_floor hk hs hw ratio dev N t enough

theorem le_mul_of_pos : ∀ {s : Nat}, 0 < s → ∀ d, d ≤ s * d
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | s + 1, _, d => Nat.le_trans (Nat.le_add_left d (s * d)) (Nat.le_of_eq (Nat.succ_mul s d).symm)

/-- **The convergence is not uniform in the start.** With `k = w + s` and `s`, `w`, `m` positive,
for every number of generations `T` some start with one carrier is, at `T`, still more than half its
spread away from the balance: its deviation `g'` has `run.1 * m + s * run.2 < 2 * g'`. -/
theorem mutation_not_uniform {k m w s : Nat} (hk : k = w + s) (hs : 0 < s) (hw : 0 < w) (hm : 0 < m)
    (T : Nat) :
    ∃ d g', Gap ((Reproduction.Mutation.run k m w 1 d T).1 * m)
        (s * (Reproduction.Mutation.run k m w 1 d T).2) g' ∧
      (Reproduction.Mutation.run k m w 1 d T).1 * m + s * (Reproduction.Mutation.run k m w 1 d T).2 <
        2 * g' := by
  subst hk
  refine ⟨m * (2 * (w + s) ^ T + 1) + m, ?_⟩
  cases le_dest (Nat.le_trans (Nat.le_add_left m (m * (2 * (w + s) ^ T + 1)))
      (le_mul_of_pos hs (m * (2 * (w + s) ^ T + 1) + m))) with
  | intro g hg =>
    have below : s * (m * (2 * (w + s) ^ T + 1) + m) = 1 * m + g :=
      hg.trans (congrArg (· + g) (Nat.one_mul m).symm)
    have b := mutation_below (w := w) rfl below T
    have r := run_fst (w + s) m w 1 (m * (2 * (w + s) ^ T + 1) + m) T
    have gbig : m * (2 * (w + s) ^ T + 1) ≤ g :=
      Naturals.le_of_add_le_add_left (k := m)
        (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
          (Nat.le_trans (le_mul_of_pos hs _) (Nat.le_of_eq hg)))
    have lt1 : (w + s) ^ T * m + (w + s) ^ T * m < m * (2 * (w + s) ^ T + 1) :=
      calc (w + s) ^ T * m + (w + s) ^ T * m = m * (2 * (w + s) ^ T) := by
            rw [Naturals.two_mul, Nat.mul_add, Nat.mul_comm ((w + s) ^ T) m]
        _ < m * (2 * (w + s) ^ T) + m := Nat.lt_add_of_pos_right hm
        _ = m * (2 * (w + s) ^ T + 1) := (Nat.mul_succ m (2 * (w + s) ^ T)).symm
    refine ⟨w ^ T * g, .inr b, ?_⟩
    rw [b, r, Nat.one_mul]
    calc (w + s) ^ T * m + ((w + s) ^ T * m + w ^ T * g)
        = (w + s) ^ T * m + (w + s) ^ T * m + w ^ T * g := (Nat.add_assoc _ _ _).symm
      _ < w ^ T * g + w ^ T * g := Nat.add_lt_add_right (Nat.lt_of_lt_of_le lt1
          (Nat.le_trans gbig (le_mul_of_pos (pow_pos_of_pos hw T) g))) _
      _ = 2 * (w ^ T * g) := (Naturals.two_mul _).symm

/-! ## Walls -/

/-- **Exact transmission keeps every gap of shares** (near-definitional): selection by a rule `g`
multiplies both cross products by `g.carrier * g.other`, so the gap over the spread is kept. -/
theorem select_keeps_gap (x y g : CarrierCounts) :
    (select x g).carrier * (select y g).other = (g.carrier * g.other) * (x.carrier * y.other) ∧
      (select y g).carrier * (select x g).other = (g.carrier * g.other) * (y.carrier * x.other) :=
  ⟨(Naturals.mul_mul_mul_comm x.carrier g.carrier y.other g.other).trans (Nat.mul_comm _ _),
   (Naturals.mul_mul_mul_comm y.carrier g.carrier x.other g.other).trans (Nat.mul_comm _ _)⟩

/-- Selection by the proportional reading (`CarrierCounts.proportional`), then fixed two-way mixing
`Drawn.pool ⟨K, 1⟩ ⟨1, K⟩`. -/
def selectThenMix (K : Nat) (hK : 0 < K) (x : CarrierCounts) : CarrierCounts :=
  Drawn.pool ⟨K, 1, Nat.zero_lt_one⟩ ⟨1, K, hK⟩ (select x (proportional x x))

theorem four_mul (a b : Nat) : (2 * a) * (2 * b) = 4 * (a * b) :=
  (mul_assoc_nat 2 a (2 * b)).trans ((congrArg (2 * ·) (mul_turn a 2 b)).trans
    (mul_assoc_nat 2 2 (a * b)).symm)

theorem mix_keeps_up {A B : Nat} (h4 : 4 * B ≤ A) : 2 * (A * 1 + B * 4) ≤ A * 4 + B * 1 :=
  calc 2 * (A * 1 + B * 4) = 2 * A + 2 * (4 * B) := by rw [Nat.mul_one A, Nat.mul_comm B 4, Nat.mul_add]
    _ ≤ 2 * A + 2 * A := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h4) _
    _ = A * 4 := (add_mul_split 2 2 A).symm.trans (Nat.mul_comm 4 A)
    _ ≤ A * 4 + B * 1 := Nat.le_add_right _ _

theorem mix_keeps_down {A B : Nat} (h4 : 4 * A ≤ B) : 2 * (A * 4 + B * 1) ≤ A * 1 + B * 4 :=
  calc 2 * (A * 4 + B * 1) = 2 * (4 * A) + 2 * B := by rw [Nat.mul_one B, Nat.mul_comm A 4, Nat.mul_add]
    _ ≤ 2 * B + 2 * B := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h4) _
    _ = B * 4 := (add_mul_split 2 2 B).symm.trans (Nat.mul_comm 4 B)
    _ ≤ A * 1 + B * 4 := Nat.le_add_left _ _

/-- **Selection by the share, then the same fixed mixing, keeps a side for ever**: from every start
whose carriers are at least twice its others, the carriers stay at least twice the others at every
step. -/
theorem selectThenMix_up (x : CarrierCounts) (up : 2 * x.other ≤ x.carrier) :
    ∀ t, 2 * (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) x t).other ≤
      (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) x t).carrier
  | 0 => up
  | t + 1 =>
    have h := selectThenMix_up x up t
    mix_keeps_up (Nat.le_trans (Nat.le_of_eq (four_mul _ _).symm) (Nat.mul_le_mul h h))

/-- **And the mirror**: from every start whose others are at least twice its carriers, the others
stay at least twice the carriers at every step. -/
theorem selectThenMix_down (x : CarrierCounts) (down : 2 * x.carrier ≤ x.other) :
    ∀ t, 2 * (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) x t).carrier ≤
      (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) x t).other
  | 0 => down
  | t + 1 =>
    have h := selectThenMix_down x down t
    mix_keeps_down (Nat.le_trans (Nat.le_of_eq (four_mul _ _).symm) (Nat.mul_le_mul h h))

/-- **So two mirrored courses keep their sides for ever**: from two carriers to one other, and from
one carrier to two others (`selectThenMix_up`, `selectThenMix_down`). -/
theorem selectThenMix_keeps_apart :
    ∀ t, 2 * (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨2, 1, Nat.zero_lt_one⟩ t).other ≤
        (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨2, 1, Nat.zero_lt_one⟩ t).carrier ∧
      2 * (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨1, 2, Nat.succ_pos 1⟩ t).carrier ≤
        (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨1, 2, Nat.succ_pos 1⟩ t).other := fun t =>
  ⟨selectThenMix_up ⟨2, 1, Nat.zero_lt_one⟩ (Nat.le_refl 2) t,
   selectThenMix_down ⟨1, 2, Nat.succ_pos 1⟩ (Nat.le_refl 2) t⟩

/-- **So the two courses stay four to one apart in cross ratio at every step.** -/
theorem selectThenMix_cross (t : Nat) :
    4 * ((Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨1, 2, Nat.succ_pos 1⟩ t).carrier *
        (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨2, 1, Nat.zero_lt_one⟩ t).other) ≤
      (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨2, 1, Nat.zero_lt_one⟩ t).carrier *
        (Law.orbit (selectThenMix 4 (Nat.succ_pos 3)) ⟨1, 2, Nat.succ_pos 1⟩ t).other :=
  match selectThenMix_keeps_apart t with
  | ⟨up, down⟩ => Nat.le_trans (Nat.le_of_eq ((congrArg (4 * ·) (Nat.mul_comm _ _)).trans (four_mul _ _).symm))
      (Nat.mul_le_mul up down)

/-- **The same fixed mixing alone forgets**: under `Drawn.pool ⟨4, 1⟩ ⟨1, 4⟩` (determinant gap 15)
every pair of courses forgets uniformly, and already one step from `⟨2, 1⟩` and `⟨1, 2⟩` the cross
ratio is below four. -/
theorem mixing_alone_forgets :
    (∀ N x y g, Gap (x.carrier * y.other) (y.carrier * x.other) g →
      N * (15 ^ (2 * N * (15 * 15 + 1)) * g) ≤
        spread (course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ x (2 * N * (15 * 15 + 1)))
          (course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ y (2 * N * (15 * 15 + 1)))) ∧
      (course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ ⟨2, 1, Nat.zero_lt_one⟩ 1).carrier *
          (course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ ⟨1, 2, Nat.succ_pos 1⟩ 1).other <
        4 * ((course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ ⟨1, 2, Nat.succ_pos 1⟩ 1).carrier *
          (course ⟨4, 1, Nat.zero_lt_one⟩ ⟨1, 4, Nat.succ_pos 3⟩ ⟨2, 1, Nat.zero_lt_one⟩ 1).other) :=
  ⟨fun N => uniform_forgetting (u := ⟨4, 1, Nat.zero_lt_one⟩) (v := ⟨1, 4, Nat.succ_pos 3⟩) (e := 15)
      (.inl rfl) Nat.zero_lt_one N, by decide⟩

theorem mul_two_add (a : Nat) : a * 2 = a + a :=
  (Nat.mul_succ a 1).trans (congrArg (· + a) (Nat.mul_one a))

theorem side_step {a b : Nat} (h : b < a) : a * 1 + b * 2 < a * 2 + b * 1 := by
  rw [Nat.mul_one a, Nat.mul_one b, mul_two_add a, mul_two_add b, ← Nat.add_assoc, Nat.add_right_comm a a b]
  exact Nat.add_lt_add_left h _

theorem symmetric_keeps_side (x : CarrierCounts) (more : x.other < x.carrier) :
    ∀ t, (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ x t).other <
      (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ x t).carrier
  | 0 => more
  | t + 1 => side_step (symmetric_keeps_side x more t)

/-- **Keeping a side is not a lock**: the fixed rule `Drawn.pool ⟨2, 1⟩ ⟨1, 2⟩` keeps more carriers
than others for ever where it starts so, and still every pair of courses forgets; from `⟨3, 1⟩` its
share falls to `7 / 5`, and from `⟨2, 1⟩` it is `5 / 4` after one step, below the two to one that
`selectThenMix_keeps_apart` keeps. -/
theorem fixed_symmetric_keeps_side_and_forgets :
    (∀ x, x.other < x.carrier → ∀ t,
      (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ x t).other <
        (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ x t).carrier) ∧
    (∀ N x y g, Gap (x.carrier * y.other) (y.carrier * x.other) g →
      N * (3 ^ (2 * N * (3 * 3 + 1)) * g) ≤
        spread (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ x (2 * N * (3 * 3 + 1)))
          (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ y (2 * N * (3 * 3 + 1)))) ∧
    (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ ⟨3, 1, Nat.zero_lt_one⟩ 1).carrier * 1 <
      3 * (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ ⟨3, 1, Nat.zero_lt_one⟩ 1).other ∧
    (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ ⟨2, 1, Nat.zero_lt_one⟩ 1).carrier <
      2 * (course ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 2, Nat.succ_pos 1⟩ ⟨2, 1, Nat.zero_lt_one⟩ 1).other := by
  exact ⟨symmetric_keeps_side, fun N => uniform_forgetting (u := ⟨2, 1, Nat.zero_lt_one⟩)
    (v := ⟨1, 2, Nat.succ_pos 1⟩) (e := 3) (.inl rfl) Nat.zero_lt_one N, by decide, by decide⟩

/-! ## Calibration: the settled share need not be a ratio of counts -/

theorem golden_descent : ∀ n a b, b ≤ n → 0 < b → a * a = a * b + b * b → False
  | 0, _, _, le, pos, _ => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le pos le)
  | n + 1, a, b, le, pos, h =>
    match Nat.lt_or_ge b a with
    | .inr ab =>
      Nat.lt_irrefl (a * a) (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a ab) (Nat.lt_add_of_pos_right (Nat.mul_pos pos pos)))
        (Nat.le_of_eq h.symm))
    | .inl ba =>
      match le_dest (Nat.le_of_lt ba) with
      | ⟨c, hc⟩ => by
        subst hc
        have step : (b + c) * c = b * b :=
          Naturals.add_left_cancel ((Nat.mul_add (b + c) b c).symm.trans h)
        have small : b * b = b * c + c * c := step.symm.trans (add_mul_split b c c)
        have cpos : 0 < c :=
          Naturals.le_of_add_le_add_left (k := b) ba
        cases Nat.lt_or_ge c b with
        | inl cb => exact golden_descent n b c (Nat.le_of_succ_le_succ (Nat.le_trans cb le)) cpos small
        | inr bc =>
          exact Nat.lt_irrefl (b * b) (Nat.lt_of_lt_of_le
            (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b bc) (Nat.lt_add_of_pos_right (Nat.mul_pos cpos cpos)))
            (Nat.le_of_eq small.symm))

theorem golden_reduce {a b : Nat} (h : (a * 2 + b * 1) * b = a * (a * 1 + b * 1)) :
    a * a = a * b + b * b := by
  rw [Nat.mul_one b, Nat.mul_one a, mul_two_add a, add_mul_split, add_mul_split, Nat.mul_add,
    Nat.add_assoc, Nat.add_comm (a * a) (a * b)] at h
  exact (Naturals.add_left_cancel h).symm

/-- **No population keeps its share under `Drawn.pool ⟨2, 1⟩ ⟨1, 1⟩`**: `a * a = a * b + b * b` has
no solution with `b ≥ 1` (descent `(a, b) ↦ (b, a - b)`). Its courses forget their starts
(`uniform_forgetting`); the share they approach is not formed here. -/
theorem no_share_kept_golden (x : CarrierCounts) :
    (Drawn.pool ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ x).carrier * x.other ≠
      x.carrier * (Drawn.pool ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ x).other :=
  fun h => golden_descent x.other x.carrier x.other (Nat.le_refl _) x.other_pos
    (golden_reduce (a := x.carrier) (b := x.other) h)

end ShareMixing

end Becoming
