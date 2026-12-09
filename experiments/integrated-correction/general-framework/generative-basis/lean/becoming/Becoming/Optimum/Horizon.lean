import Becoming.Optimum.LevelsAndCourses

namespace Becoming

open Requirement

variable {F C : Type}

/-! ## Courses ranked over a horizon

Above, the part chooses again at each step. Here it ranks whole courses: an order on the courses
open to it at a condition beyond, rising with what a course draws there across a horizon of steps.
Where at most `r` is given at each step, what a course draws, what it leaves after the horizon and
everything the renewal falls short of `r` add to the starting level with `r` for each step; so
what is drawn ranks courses exactly as the renewal they forgo with what they leave does, reversed,
and registers a level only through what is given there. Where what is given is a law `R` of
the level, at most `r`, a course from a start draws across `n + 1` steps at most the start with what
is given there and `r` for each step after, exactly where it stands at a level of greatest renewal
at every step from the first to the `n`-th and leaves nothing after the last; where such a level is
within reach and the capacity, every optimum of every order rising with what is drawn is such a
course. So every optimum breaks at the first step a dependence whose need lies above every level of
greatest renewal and leaves it unmet through the horizon; a dependence every such level meets stands
through the horizon and is broken at its end; and where the renewal is the same at every level at or
above a need, two courses standing there and ending alike draw the same, whatever dependence above
the need one keeps and the other breaks. -/

namespace Optimum

section Horizon

variable {x g : Nat → Nat} {r : Nat}

/-- Sums over `n` steps of what agrees at each of them are the same. -/
theorem sum_eq_of_eq {f f' : Nat → Nat} :
    ∀ {n : Nat}, (∀ t, t < n → f t = f' t) →
      Amounts.whole.sum f 0 n = Amounts.whole.sum f' 0 n
  | 0, _ => rfl
  | n + 1, same => by
    show Amounts.whole.sum f 0 n + f (0 + n) = Amounts.whole.sum f' 0 n + f' (0 + n)
    rw [Nat.zero_add, sum_eq_of_eq (n := n) (fun t lt => same t (Nat.lt_succ_of_lt lt)),
      same n (Nat.lt_succ_self n)]

/-- A sum across `n + 1` steps is the first step with the sum across the `n` after it. -/
theorem sum_succ_first (f : Nat → Nat) :
    ∀ n, Amounts.whole.sum f 0 (n + 1) = f 0 + Amounts.whole.sum (fun t => f (t + 1)) 0 n
  | 0 => show 0 + f (0 + 0) = f 0 + 0 from (Nat.zero_add _).trans (Nat.add_zero _).symm
  | n + 1 => by
    show Amounts.whole.sum f 0 (n + 1) + f (0 + (n + 1)) =
      f 0 + (Amounts.whole.sum (fun t => f (t + 1)) 0 n + f (0 + n + 1))
    rw [sum_succ_first f n, Nat.add_assoc, Nat.zero_add, Nat.zero_add]

/-- Nothing from two amounts added is nothing from each. -/
theorem eq_zero_of_add {a : Nat} : ∀ {b : Nat}, a + b = 0 → a = 0 ∧ b = 0
  | 0, zero => ⟨zero, rfl⟩
  | _ + 1, zero => absurd zero (Naturals.succ_ne_zero _)

/-- Of two equal sums of two amounts, the first amount of one is at most the first of the other
exactly where the second of the other is at most the second of the one. -/
theorem le_iff_of_add_eq {a b a' b' : Nat} (same : a + b = a' + b') : a ≤ a' ↔ b' ≤ b :=
  ⟨fun le => Naturals.le_of_add_le_add_left (k := a')
      (Nat.le_trans (Nat.le_of_eq same.symm) (Nat.add_le_add_right le b)),
   fun le => le_of_add_le_add_right (b)
      (Nat.le_trans (Nat.le_of_eq same) (Nat.add_le_add_left le a'))⟩

/-- A sum over `n` steps is nothing exactly where each step is nothing. -/
theorem sum_eq_zero_iff {f : Nat → Nat} :
    ∀ {n : Nat}, Amounts.whole.sum f 0 n = 0 ↔ ∀ t, t < n → f t = 0
  | 0 => ⟨fun _ _ lt => absurd lt (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => ⟨fun zero =>
      have both := eq_zero_of_add (a := Amounts.whole.sum f 0 n) (b := f (0 + n)) zero
      fun t lt => match Nat.lt_or_ge t n with
        | .inl before => sum_eq_zero_iff.mp both.1 t before
        | .inr later => (congrArg f ((Nat.le_antisymm (Nat.le_of_lt_succ lt) later).trans
            (Nat.zero_add n).symm)).trans both.2,
     fun all => show Amounts.whole.sum f 0 n + f (0 + n) = 0 from
       (congrArg (· + f (0 + n))
         (sum_eq_zero_iff.mpr fun t lt => all t (Nat.lt_succ_of_lt lt))).trans
         ((Nat.zero_add _).trans
           ((congrArg f (Nat.zero_add n)).trans (all n (Nat.lt_succ_self n))))⟩

/-- **What is given and what it falls short of.** Where at most `r` is given at each step,
everything given across `n` steps, with everything it falls short of `r`, is `r` for each step. -/
theorem sum_add_shortfall (renews : ∀ t, g t ≤ r) :
    ∀ n, Amounts.whole.sum g 0 n + Amounts.whole.sum (fun t => r - g t) 0 n = r * n
  | 0 => rfl
  | n + 1 => by
    show Amounts.whole.sum g 0 n + g (0 + n) +
        (Amounts.whole.sum (fun t => r - g t) 0 n + (r - g (0 + n))) = r * (n + 1)
    rw [Nat.zero_add, Nat.add_add_add_comm, sum_add_shortfall renews n, Naturals.add_sub_of_le (renews n),
      Nat.mul_succ]

/-- **What is given and what it falls short of, at the steps counted.** Where at most `r` is given at
each of `n` steps, everything given across them, with everything it falls short of `r`, is `r` for
each step: `sum_add_shortfall` for what is given at those steps and nothing after. -/
theorem sum_add_shortfall_up_to {n : Nat} (renews : ∀ t, t < n → g t ≤ r) :
    Amounts.whole.sum g 0 n + Amounts.whole.sum (fun t => r - g t) 0 n = r * n := by
  have given : Amounts.whole.sum g 0 n =
      Amounts.whole.sum (fun t => if t < n then g t else 0) 0 n :=
    sum_eq_of_eq fun _ lt => (if_pos lt).symm
  have short : Amounts.whole.sum (fun t => r - g t) 0 n =
      Amounts.whole.sum (fun t => r - if t < n then g t else 0) 0 n :=
    sum_eq_of_eq fun _ lt => congrArg (r - ·) (if_pos lt).symm
  rw [given, short]
  exact sum_add_shortfall (g := fun t => if t < n then g t else 0) (fun t => by
    show (if t < n then g t else 0) ≤ r
    match Nat.lt_or_ge t n with
    | .inl lt => rw [if_pos lt]; exact renews t lt
    | .inr ge => rw [if_neg (Nat.not_lt_of_ge ge)]; exact Nat.zero_le r) n

/-- **What a course draws, leaves and forgoes.** Where each step leaves at most the level with what
is given and at most `r` is given at each of `n` steps, what is drawn across them, with what stands
after them and everything the renewal falls short of `r`, is the starting level with `r` for each
step. -/
theorem drawn_add_shortfall_up_to (within : ∀ t, x (t + 1) ≤ x t + g t) {n : Nat}
    (renews : ∀ t, t < n → g t ≤ r) :
    Amounts.whole.sum (drawnAt x g) 0 n + x n + Amounts.whole.sum (fun t => r - g t) 0 n =
      x 0 + r * n := by
  rw [Nat.add_comm (Amounts.whole.sum (drawnAt x g) 0 n), level_add_drawn_of_within within n,
    Nat.add_assoc, sum_add_shortfall_up_to renews]

/-- **What a course draws, leaves and forgoes**, where at most `r` is given at every step: the case
of `drawn_add_shortfall_up_to`. -/
theorem drawn_add_shortfall (within : ∀ t, x (t + 1) ≤ x t + g t) (renews : ∀ t, g t ≤ r)
    (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 n + x n + Amounts.whole.sum (fun t => r - g t) 0 n =
      x 0 + r * n :=
  drawn_add_shortfall_up_to within fun t _ => renews t

/-- **What a course draws after its first step, leaves and forgoes.** Where each step leaves at most
the level with what is given and at most `r` is given at each of the `n` steps after the first,
what is drawn across `n + 1` steps, with what stands after them and everything the renewal falls
short of `r` at those steps, is the starting level with what is given at the first step and `r` for
each step after. -/
theorem drawn_add_shortfall_after_up_to (within : ∀ t, x (t + 1) ≤ x t + g t) {n : Nat}
    (renews : ∀ t, t < n → g (t + 1) ≤ r) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) + x (n + 1) +
        Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = x 0 + g 0 + r * n := by
  have later : Amounts.whole.sum (fun t => drawnAt x g (t + 1)) 0 n + x (n + 1) +
      Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = x 1 + r * n :=
    drawn_add_shortfall_up_to (x := fun t => x (t + 1)) (g := fun t => g (t + 1))
      (fun t => within (t + 1)) renews
  have first : x 1 + drawnAt x g 0 = x 0 + g 0 := Naturals.add_sub_of_le (within 0)
  rw [sum_succ_first, Nat.add_assoc (drawnAt x g 0), Nat.add_assoc (drawnAt x g 0), later,
    ← Nat.add_assoc, Nat.add_comm (drawnAt x g 0), first]

/-- **What a course draws after its first step, leaves and forgoes**, where at most `r` is given at
every step: the case of `drawn_add_shortfall_after_up_to`. -/
theorem drawn_add_shortfall_after (within : ∀ t, x (t + 1) ≤ x t + g t)
    (renews : ∀ t, g t ≤ r) (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) + x (n + 1) +
        Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = x 0 + g 0 + r * n :=
  drawn_add_shortfall_after_up_to within fun t _ => renews (t + 1)

/-- **The most a course draws.** Where each step leaves at most the level with what is given and at
most `r` is given at each step, no course draws across `n + 1` steps more than the starting level
with what is given at the first step and `r` for each step after. -/
theorem drawn_le_most (within : ∀ t, x (t + 1) ≤ x t + g t) (renews : ∀ t, g t ≤ r)
    (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) ≤ x 0 + g 0 + r * n :=
  Nat.le_trans (Nat.le_add_right _ (x (n + 1))) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq (drawn_add_shortfall_after within renews n)))

/-- **Exactly which courses draw the most.** Where each step leaves at most the level with what is
given and at most `r` is given at each step, a course draws across `n + 1` steps the starting level
with what is given at the first step and `r` for each step after exactly where `r` is given at every
step after the first and nothing stands after the last. -/
theorem most_iff (within : ∀ t, x (t + 1) ≤ x t + g t) (renews : ∀ t, g t ≤ r) (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) = x 0 + g 0 + r * n ↔
      x (n + 1) = 0 ∧ ∀ t, t < n → g (t + 1) = r :=
  have whole := drawn_add_shortfall_after within renews n
  ⟨fun most =>
    have rest : x (n + 1) + Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = 0 :=
      Naturals.add_left_cancel ((Nat.add_assoc _ _ _).symm.trans
        (whole.trans (most.symm.trans (Nat.add_zero _).symm)))
    have both := eq_zero_of_add rest
    ⟨both.1, fun t lt => Nat.le_antisymm (renews (t + 1))
        (le_of_sub_eq_zero (sum_eq_zero_iff.mp both.2 t lt))⟩,
   fun ⟨left, renewed⟩ => by
    have none : Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = 0 :=
      sum_eq_zero_iff.mpr fun t lt => (congrArg (r - ·) (renewed t lt)).trans (Nat.sub_self r)
    rw [left, none] at whole
    exact whole⟩

/-- **What a course draws and leaves, at most.** Where each step leaves at most the level with what
is given and at most `r` is given at each step, what a course draws across `n + 1` steps with what
stands after them is at most the starting level with what is given at the first step and `r` for each
step after. -/
theorem drawn_add_left_le_most (within : ∀ t, x (t + 1) ≤ x t + g t) (renews : ∀ t, g t ≤ r)
    (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) + x (n + 1) ≤ x 0 + g 0 + r * n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (drawn_add_shortfall_after within renews n))

/-- **Exactly which courses draw and leave the most.** Where each step leaves at most the level with
what is given and at most `r` is given at each step, what a course draws across `n + 1` steps with
what stands after them is the starting level with what is given at the first step and `r` for each
step after exactly where `r` is given at every step after the first, whatever stands after the last. -/
theorem most_left_iff (within : ∀ t, x (t + 1) ≤ x t + g t) (renews : ∀ t, g t ≤ r) (n : Nat) :
    Amounts.whole.sum (drawnAt x g) 0 (n + 1) + x (n + 1) = x 0 + g 0 + r * n ↔
      ∀ t, t < n → g (t + 1) = r :=
  have whole := drawn_add_shortfall_after within renews n
  ⟨fun most =>
    have none : Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = 0 :=
      Naturals.add_left_cancel (whole.trans (most.symm.trans (Nat.add_zero _).symm))
    fun t lt => Nat.le_antisymm (renews (t + 1)) (le_of_sub_eq_zero (sum_eq_zero_iff.mp none t lt)),
   fun renewed => by
    have none : Amounts.whole.sum (fun t => r - g (t + 1)) 0 n = 0 :=
      sum_eq_zero_iff.mpr fun t lt => (congrArg (r - ·) (renewed t lt)).trans (Nat.sub_self r)
    rw [none] at whole
    exact whole⟩

end Horizon

/-- What a course of levels `x` draws across `n` steps where `R` gives at each level. -/
def drawnOver (R : Nat → Nat) (x : Nat → Nat) (n : Nat) : Nat :=
  Amounts.whole.sum (drawnAt x fun t => R (x t)) 0 n

/-- **The courses open from a start.** From level `s`, where `R` gives at each level and at most
`k` may be drawn a step: each step leaves at most the level with what is given, and draws at most
`k`. -/
def OpenCourse (R : Nat → Nat) (k s : Nat) (x : Nat → Nat) : Prop :=
  x 0 = s ∧ ∀ t, x (t + 1) ≤ x t + R (x t) ∧ drawnAt x (fun t => R (x t)) t ≤ k

/-- The order of courses by what they draw across `n + 1` steps: more is better. -/
def byDrawn (R : Nat → Nat) (n : Nat) (b a : Nat → Nat) : Prop :=
  drawnOver R a (n + 1) < drawnOver R b (n + 1)

/-- From `s`, the course standing at `y` from the first step to the `n`-th and at `e` after. -/
def holdingTo (s y e n : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => if t < n then y else e

/-- From `s`, the course standing at `y` from the first step to the `n`-th and at nothing after: the
course holding `y` and ending at nothing. -/
def holding (s y n : Nat) : Nat → Nat := holdingTo s y 0 n

variable {R : Nat → Nat} {k r s y e n : Nat}

/-- The course holding `y` stands there from the first step to the `n`-th. -/
theorem holdingTo_before {t : Nat} (before : t < n) : holdingTo s y e n (t + 1) = y :=
  if_pos before

/-- The course holding `y` and ending at `e` stands at `e` after the `n`-th step. -/
theorem holdingTo_after {t : Nat} (after : n ≤ t) : holdingTo s y e n (t + 1) = e :=
  if_neg (Nat.not_lt_of_ge after)

/-- After its start, the course holding `y` and ending at `e` at most `y` stands at `e` or above. -/
theorem holdingTo_ge (settles : e ≤ y) (t : Nat) : e ≤ holdingTo s y e n (t + 1) :=
  match Nat.lt_or_ge t n with
  | .inl before => Nat.le_trans settles (Nat.le_of_eq (holdingTo_before before).symm)
  | .inr after => Nat.le_of_eq (holdingTo_after after).symm

/-- Each step of the course holding `y` and ending at `e` at most `y` leaves at most the level with
what is given, where `y` is within the start with what is given there. -/
theorem holdingTo_within (reach : y ≤ s + R s) (settles : e ≤ y) :
    ∀ t, holdingTo s y e n (t + 1) ≤ holdingTo s y e n t + R (holdingTo s y e n t)
  | 0 => match Nat.lt_or_ge 0 n with
    | .inl lt => Nat.le_trans (Nat.le_of_eq (holdingTo_before lt)) reach
    | .inr ge => Nat.le_trans (Nat.le_of_eq (holdingTo_after ge)) (Nat.le_trans settles reach)
  | t + 1 => match Nat.lt_or_ge (t + 1) n with
    | .inl lt => Nat.le_trans (Nat.le_of_eq ((holdingTo_before lt).trans
        (holdingTo_before (Nat.lt_of_succ_lt lt)).symm)) (Nat.le_add_right _ _)
    | .inr ge => Nat.le_trans (Nat.le_of_eq (holdingTo_after ge))
        (Nat.le_trans (holdingTo_ge settles t) (Nat.le_add_right _ _))

/-- The holding course stands at `y` from the first step to the `n`-th. -/
theorem holding_before {t : Nat} (before : t < n) : holding s y n (t + 1) = y :=
  holdingTo_before before

/-- The holding course stands at nothing after the `n`-th step. -/
theorem holding_after {t : Nat} (after : n ≤ t) : holding s y n (t + 1) = 0 :=
  holdingTo_after after

/-- Each step of the holding course leaves at most the level with what is given, where `y` is
within the start with what is given there. -/
theorem holding_within (reach : y ≤ s + R s) (n : Nat) :
    ∀ t, holding s y n (t + 1) ≤ holding s y n t + R (holding s y n t) :=
  holdingTo_within reach (Nat.zero_le y)

/-- **A course holding a level of greatest renewal draws the most.** Where `R` gives at most `r` at
every level and `r` at `y`, within the start with what is given there, the course holding `y` draws
across `n + 1` steps the start with what is given there and `r` for each step after. -/
theorem holding_most (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (n : Nat) : drawnOver R (holding s y n) (n + 1) = s + R s + r * n :=
  (most_iff (x := holding s y n) (g := fun t => R (holding s y n t)) (holding_within reach n)
    (fun _ => renews _) n).mpr
    ⟨holding_after (Nat.le_refl n), fun _ lt => (congrArg R (holding_before lt)).trans greatest⟩

/-- What a step draws is at most `k` where the level with what is given is at most the level after
with `k`. -/
theorem drawnAt_le_of {a b c k : Nat} (le : a + b ≤ c + k) : a + b - c ≤ k :=
  Nat.le_trans (sub_le_sub_right_of_le le c) (Nat.le_of_eq (Naturals.add_sub_cancel_left c k))

/-- **The steps of the course holding `y` and ending at `e` within the horizon, `e` within `y` with
`r`.** Over a horizon of at least two steps, with a capacity covering what the first step draws down
to `y`, `r`, and `y` with `r` down to `e`, each step to the `n`-th leaves at most the level with what
is given and draws at most `k`: the end may lie above `y`, regrown at the last step. -/
theorem holdingTo_steps_of (greatest : R y = r) (reach : y ≤ s + R s) (rises : e ≤ y + r)
    (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (holds : y + r ≤ e + k) (long : 0 < n) :
    ∀ t, t ≤ n → holdingTo s y e n (t + 1) ≤ holdingTo s y e n t + R (holdingTo s y e n t) ∧
      drawnAt (holdingTo s y e n) (fun t => R (holdingTo s y e n t)) t ≤ k
  | 0, _ => ⟨Nat.le_trans (Nat.le_of_eq (holdingTo_before long)) reach, drawnAt_le_of
      (Nat.le_trans drawsDown (Nat.le_of_eq (congrArg (· + k) (holdingTo_before long).symm)))⟩
  | t + 1, le =>
    have stands : holdingTo s y e n (t + 1) + R (holdingTo s y e n (t + 1)) = y + r :=
      (congrArg (fun z => z + R z) (holdingTo_before (Nat.lt_of_succ_le le))).trans
        (congrArg (y + ·) greatest)
    match Nat.lt_or_ge (t + 1) n with
    | .inl lt => ⟨Nat.le_trans (Nat.le_of_eq (holdingTo_before lt))
          (Nat.le_trans (Nat.le_add_right y r) (Nat.le_of_eq stands.symm)),
        drawnAt_le_of (Nat.le_trans (Nat.le_of_eq stands) (Nat.le_trans (Nat.add_le_add_left middle y)
          (Nat.le_of_eq (congrArg (· + k) (holdingTo_before lt).symm))))⟩
    | .inr ge => ⟨Nat.le_trans (Nat.le_of_eq (holdingTo_after ge))
          (Nat.le_trans rises (Nat.le_of_eq stands.symm)),
        drawnAt_le_of (Nat.le_trans (Nat.le_of_eq stands)
          (Nat.le_trans holds (Nat.le_of_eq (congrArg (· + k) (holdingTo_after ge).symm))))⟩

/-- **The steps of the course holding `y` and ending at `e` within the horizon.** Over a horizon of
at least two steps, with a capacity covering what the first step draws down to `y` and `y` with `r`
down to `e`, each step to the `n`-th leaves at most the level with what is given and draws at most
`k`: the case of `holdingTo_steps_of` ending at most at `y`. -/
theorem holdingTo_steps (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ e + k) (long : 0 < n) :
    ∀ t, t ≤ n → holdingTo s y e n (t + 1) ≤ holdingTo s y e n t + R (holdingTo s y e n t) ∧
      drawnAt (holdingTo s y e n) (fun t => R (holdingTo s y e n t)) t ≤ k :=
  holdingTo_steps_of greatest reach (Nat.le_trans settles (Nat.le_add_right y r)) drawsDown
    (Naturals.le_of_add_le_add_left (Nat.le_trans holds (Nat.add_le_add_right settles k))) holds long

/-- **The course holding `y` and ending at `e` is open**, over a horizon of at least two steps, with
a capacity covering what the first step draws down to `y`, `y` with `r` down to `e`, and what is
given at `e`. -/
theorem holdingTo_open (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ e + k) (rests : R e ≤ k) (long : 0 < n) :
    OpenCourse R k s (holdingTo s y e n) :=
  ⟨rfl, fun t => match Nat.lt_or_ge t (n + 1) with
    | .inl lt =>
      holdingTo_steps greatest reach settles drawsDown holds long t (Nat.le_of_lt_succ lt)
    | .inr ge => ⟨holdingTo_within reach settles t, match t, ge with
      | 0, ge => absurd ge (Nat.not_succ_le_zero n)
      | j + 1, ge => drawnAt_le_of (by
          show holdingTo s y e n (j + 1) + R (holdingTo s y e n (j + 1)) ≤
            holdingTo s y e n (j + 1 + 1) + k
          rw [holdingTo_after (Nat.le_of_succ_le_succ ge),
            holdingTo_after (Nat.le_succ_of_le (Nat.le_of_succ_le_succ ge))]
          exact Nat.add_le_add_left rests e)⟩⟩

/-- **The holding course is open**, over a horizon of at least two steps, with a capacity covering
what the first step draws down to `y` and `y` with `r`: the case of `holdingTo_open` ending at
nothing. -/
theorem holding_open (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ k) (long : 0 < n) :
    OpenCourse R k s (holding s y n) :=
  holdingTo_open greatest reach (Nat.zero_le y) drawsDown
    (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm))
    (Nat.le_trans (renews 0) (Nat.le_trans (Nat.le_add_left r y) holds)) long

/-- No open course draws across `n + 1` steps more than the start with what is given there and `r`
for each step after, where `R` gives at most `r`. -/
theorem open_le_most (renews : ∀ z, R z ≤ r) {x : Nat → Nat} (opens : OpenCourse R k s x)
    (n : Nat) : drawnOver R x (n + 1) ≤ s + R s + r * n :=
  Eq.subst (motive := fun z => drawnOver R x (n + 1) ≤ z + R z + r * n) opens.1
    (drawn_le_most (fun t => (opens.2 t).1) (fun t => renews (x t)) n)

/-- **The holding course is an optimum** of the order by what is drawn. -/
theorem holding_frontier (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (byDrawn R n) (holding s y n) :=
  ⟨holding_open renews greatest reach drawsDown holds long, fun _ opens more =>
    Nat.not_le_of_gt more (Nat.le_trans (open_le_most renews opens n)
      (Nat.le_of_eq (holding_most renews greatest reach n).symm))⟩

/-- **Every optimum holds a level of greatest renewal and leaves nothing.** Where `R` gives at most
`r` at every level and `r` at some `y` within the start with what is given there, over a horizon of
at least two steps, with a capacity covering what the first step draws down to `y` and `y` with
`r`, every optimum of every order on the courses open from the start that rises with what is drawn
across `n + 1` steps draws the most: it
stands at a level of greatest renewal at every step from the first to the `n`-th and at nothing
after the last. -/
theorem frontier_holds {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ k) (long : 0 < n) {x : Nat → Nat}
    (front : Frontier (OpenCourse R k s) better x) :
    x (n + 1) = 0 ∧ ∀ t, t < n → R (x (t + 1)) = r :=
  have most : drawnOver R x (n + 1) = s + R s + r * n :=
    Nat.le_antisymm (open_le_most renews front.1 n)
      (match Nat.lt_or_ge (drawnOver R x (n + 1)) (s + R s + r * n) with
      | .inl less => absurd (rising x (holding s y n) (Nat.lt_of_lt_of_le less
          (Nat.le_of_eq (holding_most renews greatest reach n).symm)))
          (front.2 _ (holding_open renews greatest reach drawsDown holds long))
      | .inr ge => ge)
  (most_iff (fun t => (front.1.2 t).1) (fun t => renews (x t)) n).mp
    (Eq.subst (motive := fun z => drawnOver R x (n + 1) = z + R z + r * n) front.1.1.symm most)

/-! ### Valuing what is left at the horizon -/

/-- The order of courses by what they draw across `n + 1` steps with what they leave after them,
valued alike: more is better. -/
def byDrawnLeft (R : Nat → Nat) (n : Nat) (b a : Nat → Nat) : Prop :=
  drawnOver R a (n + 1) + a (n + 1) < drawnOver R b (n + 1) + b (n + 1)

/-- No open course draws and leaves across `n + 1` steps more than the start with what is given there
and `r` for each step after, where `R` gives at most `r`. -/
theorem open_left_le_most (renews : ∀ z, R z ≤ r) {x : Nat → Nat} (opens : OpenCourse R k s x)
    (n : Nat) : drawnOver R x (n + 1) + x (n + 1) ≤ s + R s + r * n :=
  Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) ≤ z + R z + r * n) opens.1
    (drawn_add_left_le_most (fun t => (opens.2 t).1) (fun t => renews (x t)) n)

/-- The course holding `y` and leaving it stands at `y` at every step after its start. -/
theorem holdingTo_same (t : Nat) : holdingTo s y y n (t + 1) = y :=
  match Nat.lt_or_ge t n with
  | .inl before => holdingTo_before before
  | .inr after => holdingTo_after after

/-- **A course holding a level of greatest renewal and leaving it draws and leaves the most.** Where
`R` gives at most `r` at every level and `r` at `y`, within the start with what is given there, the
course holding `y` and leaving it draws across `n + 1` steps, with what it leaves after them, the
start with what is given there and `r` for each step after. -/
theorem keeping_left_most (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (n : Nat) :
    drawnOver R (holdingTo s y y n) (n + 1) + holdingTo s y y n (n + 1) = s + R s + r * n :=
  (most_left_iff (x := holdingTo s y y n) (g := fun t => R (holdingTo s y y n t))
    (holdingTo_within reach (Nat.le_refl y)) (fun _ => renews _) n).mpr
    fun t _ => (congrArg R (holdingTo_same t)).trans greatest

/-- **The course holding a level of greatest renewal and leaving it is open**, over any horizon, with
a capacity covering what the first step draws down to it and `r`: after the first step it draws only
what is given. -/
theorem keeping_open (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k)
    (holds : r ≤ k) : OpenCourse R k s (holdingTo s y y n) :=
  ⟨rfl, fun t => ⟨holdingTo_within reach (Nat.le_refl y) t, match t with
    | 0 => drawnAt_le_of (Nat.le_trans drawsDown
        (Nat.le_of_eq (congrArg (· + k) (holdingTo_same 0).symm)))
    | j + 1 => drawnAt_le_of (by
        show holdingTo s y y n (j + 1) + R (holdingTo s y y n (j + 1)) ≤
          holdingTo s y y n (j + 1 + 1) + k
        rw [holdingTo_same j, holdingTo_same (j + 1), greatest]
        exact Nat.add_le_add_left holds y)⟩⟩

/-- **Keeping is an optimum when what is left is valued.** The course holding a level of greatest
renewal and leaving it is an optimum of the order by what is drawn and left alike. -/
theorem keeping_frontier_left (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : r ≤ k) :
    Frontier (OpenCourse R k s) (byDrawnLeft R n) (holdingTo s y y n) :=
  ⟨keeping_open greatest reach drawsDown holds, fun _ opens more =>
    Nat.not_le_of_gt more (Nat.le_trans (open_left_le_most renews opens n)
      (Nat.le_of_eq (keeping_left_most renews greatest reach n).symm))⟩

/-- **Draining at the end is an optimum too.** The course holding a level of greatest renewal and
leaving nothing is an optimum of the order by what is drawn and left alike: valuing what is left as
much as what is drawn makes the last step's draw indifferent. -/
theorem holding_frontier_left (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (byDrawnLeft R n) (holding s y n) :=
  ⟨holding_open renews greatest reach drawsDown holds long, fun _ opens more =>
    Nat.not_le_of_gt more (Nat.le_trans (open_left_le_most renews opens n)
      (Nat.le_of_eq ((congr (congrArg HAdd.hAdd (holding_most renews greatest reach n))
        (holding_after (Nat.le_refl n))).trans (Nat.add_zero _)).symm))⟩

/-- **Without valuing what is left, keeping is no optimum.** Where a level of greatest renewal is
positive, the course holding it and leaving it is not an optimum of the order by what is drawn alone,
whose every optimum leaves nothing (`frontier_holds`). -/
theorem keeping_not_frontier (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + r ≤ k) (long : 0 < n) (positive : 0 < y) :
    ¬ Frontier (OpenCourse R k s) (byDrawn R n) (holdingTo s y y n) := fun front =>
  Nat.lt_irrefl 0 (Eq.subst (motive := fun z => 0 < z)
    ((holdingTo_after (Nat.le_refl n)).symm.trans
      (frontier_holds renews (fun _ _ more => more) greatest reach drawsDown holds long front).1)
    positive)

/-- **Every optimum valuing what is left holds a level of greatest renewal to the horizon.** Where `R`
gives at most `r` at every level and `r` at some `y` within the start with what is given there, over
any horizon, with a capacity covering what the first step draws down to `y` and `r`, every optimum of every order on the courses open from the start that rises with what is
drawn across `n + 1` steps and what is left after them, valued alike, stands at a level of greatest
renewal at every step from the first to the `n`-th; what it leaves is not fixed. -/
theorem frontier_holds_left {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) + a (n + 1) < drawnOver R b (n + 1) + b (n + 1) →
      better b a)
    (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k)
    (holds : r ≤ k) {x : Nat → Nat}
    (front : Frontier (OpenCourse R k s) better x) : ∀ t, t < n → R (x (t + 1)) = r :=
  have most : drawnOver R x (n + 1) + x (n + 1) = s + R s + r * n :=
    Nat.le_antisymm (open_left_le_most renews front.1 n)
      (match Nat.lt_or_ge (drawnOver R x (n + 1) + x (n + 1)) (s + R s + r * n) with
      | .inl less => absurd (rising x (holdingTo s y y n) (Nat.lt_of_lt_of_le less
          (Nat.le_of_eq (keeping_left_most renews greatest reach n).symm)))
          (front.2 _ (keeping_open greatest reach drawsDown holds))
      | .inr ge => ge)
  (most_left_iff (fun t => (front.1.2 t).1) (fun t => renews (x t)) n).mp
    (Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) = z + R z + r * n)
      front.1.1.symm most)

/-- **Exactly the optima valuing what is left.** Under the same conditions, the optima of the order by
what is drawn and left alike are exactly the open courses standing at a level of greatest renewal at
every step from the first to the `n`-th. -/
theorem frontier_left_iff (renews : ∀ z, R z ≤ r) (greatest : R y = r) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : r ≤ k) {x : Nat → Nat} :
    Frontier (OpenCourse R k s) (byDrawnLeft R n) x ↔
      OpenCourse R k s x ∧ ∀ t, t < n → R (x (t + 1)) = r :=
  ⟨fun front => ⟨front.1,
     frontier_holds_left renews (fun _ _ more => more) greatest reach drawsDown holds front⟩,
   fun ⟨opens, renewed⟩ => ⟨opens, fun _ opens' more => Nat.not_le_of_gt more
     (Nat.le_trans (open_left_le_most renews opens' n) (Nat.le_of_eq
       (Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) = z + R z + r * n) opens.1
         ((most_left_iff (fun t => (opens.2 t).1) (fun t => renews (x t)) n).mpr renewed)).symm))⟩⟩

end Optimum

namespace Flow

open Optimum

variable {L L' : Flow F C} {W W' : Web F C} {c : C} {r : Nat}

/-- **Under balance, what is drawn is what is taken.** -/
theorem Balances.drawnAt_eq (balances : L.Balances W) (c : C) (t : Nat) :
    drawnAt (fun t => W.level t c) (fun t => L.given t c) t = L.taken t c :=
  (congrArg (· - W.level (t + 1) c) (balances t c).symm).trans
    ((congrArg (· - W.level (t + 1) c) (Nat.add_comm _ _)).trans (Naturals.add_sub_cancel _ _))

/-- Under balance, each step leaves at most the level with what is given. -/
theorem Balances.within (balances : L.Balances W) (c : C) (t : Nat) :
    W.level (t + 1) c ≤ W.level t c + L.given t c :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (balances t c))

/-- Under balance, everything taken from a condition across `n` steps is what is drawn there. -/
theorem Balances.sum_taken (balances : L.Balances W) (c : C) (n : Nat) :
    Amounts.whole.sum (fun t => L.taken t c) 0 n =
      Amounts.whole.sum (drawnAt (fun t => W.level t c) fun t => L.given t c) 0 n :=
  sum_eq_of_eq fun t _ => (balances.drawnAt_eq c t).symm

/-- **What a balanced course takes, leaves and forgoes.** Where the formations taking part give a
condition at most `r` a step, what they take from it across `n` steps, with its level after them and
everything given there falls short of `r`, is its starting level with `r` for each step. -/
theorem Balances.taken_add_shortfall (balances : L.Balances W) (renews : ∀ t, L.given t c ≤ r)
    (n : Nat) :
    Amounts.whole.sum (fun t => L.taken t c) 0 n + W.level n c +
        Amounts.whole.sum (fun t => r - L.given t c) 0 n = W.level 0 c + r * n := by
  rw [balances.sum_taken c n]
  exact drawn_add_shortfall (balances.within c) renews n

/-- **Balanced courses ranked by what they forgo and leave.** Of two balanced courses from one
level at a condition, each given at most `r` there a step, the first takes from it across `n` steps
at most what the second takes exactly where what the second leaves with everything given to it
falls short of `r` is at most the first's: what is taken registers the levels a course passes
through only through what is given at them. -/
theorem Balances.taken_le_iff (balances : L.Balances W) (balances' : L'.Balances W')
    (renews : ∀ t, L.given t c ≤ r) (renews' : ∀ t, L'.given t c ≤ r)
    (same : W'.level 0 c = W.level 0 c) (n : Nat) :
    Amounts.whole.sum (fun t => L.taken t c) 0 n ≤
        Amounts.whole.sum (fun t => L'.taken t c) 0 n ↔
      W'.level n c + Amounts.whole.sum (fun t => r - L'.given t c) 0 n ≤
        W.level n c + Amounts.whole.sum (fun t => r - L.given t c) 0 n :=
  le_iff_of_add_eq (by
    rw [← Nat.add_assoc, ← Nat.add_assoc, balances.taken_add_shortfall renews n,
      balances'.taken_add_shortfall renews' n, same])

/-- **Alike in what is given and left, alike in what is taken.** Two balanced courses from one
level at a condition, given the same there at each of `n` steps and leaving the same after them,
take the same from it across them, whatever levels they pass through. -/
theorem Balances.taken_eq_of_alike (balances : L.Balances W) (balances' : L'.Balances W')
    (same : W'.level 0 c = W.level 0 c) {n : Nat}
    (given : ∀ t, t < n → L'.given t c = L.given t c)
    (left : W'.level n c = W.level n c) :
    Amounts.whole.sum (fun t => L'.taken t c) 0 n = Amounts.whole.sum (fun t => L.taken t c) 0 n :=
  Naturals.add_left_cancel (k := W.level n c)
    (calc W.level n c + Amounts.whole.sum (fun t => L'.taken t c) 0 n
        = W'.level n c + Amounts.whole.sum (drawnAt (fun t => W'.level t c)
            fun t => L'.given t c) 0 n := by rw [left, balances'.sum_taken c n]
      _ = W'.level 0 c + Amounts.whole.sum (fun t => L'.given t c) 0 n :=
          level_add_drawn_of_within (x := fun t => W'.level t c) (g := fun t => L'.given t c)
            (balances'.within c) n
      _ = W.level 0 c + Amounts.whole.sum (fun t => L.given t c) 0 n := by
          rw [same, sum_eq_of_eq given]
      _ = W.level n c + Amounts.whole.sum (drawnAt (fun t => W.level t c)
            fun t => L.given t c) 0 n :=
          (level_add_drawn_of_within (x := fun t => W.level t c) (g := fun t => L.given t c)
            (balances.within c) n).symm
      _ = W.level n c + Amounts.whole.sum (fun t => L.taken t c) 0 n := by
          rw [balances.sum_taken c n])

/-- **A balanced course is open.** Where what is given to a condition is a law `R` of its level and
what is taken there is at most `k` a step, the course of its levels is open from its start. -/
theorem Balances.open_course {R : Nat → Nat} {k : Nat} (balances : L.Balances W)
    (renewal : ∀ t, L.given t c = R (W.level t c)) (within : ∀ t, L.taken t c ≤ k) :
    OpenCourse R k (W.level 0 c) fun t => W.level t c :=
  ⟨rfl, fun t => ⟨Nat.le_trans (balances.within c t) (Nat.le_of_eq
      (congrArg (W.level t c + ·) (renewal t))),
    Nat.le_trans (Nat.le_of_eq ((congrArg (fun z => W.level t c + z - W.level (t + 1) c)
      (renewal t)).symm.trans (balances.drawnAt_eq c t))) (within t)⟩⟩

end Flow

namespace Web

open Optimum

variable {W : Web F C} {c : C} {f : F} {R : Nat → Nat} {k r y m n : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop}

/-- **Far-sight breaks at the first step a dependence above every level of greatest renewal.** Where
what is given to a condition is a law `R` of its level, at most `r` at every level and `r` at some
`y` within the start with what is given there, over a horizon of at least two steps, with a capacity
covering what the first step draws down to `y` and `y` with `r`, and every level where `R` gives `r`
lies below a formation's need on the condition, met at the start: every optimum, among the courses
open from the start, of every order rising with what is drawn across `n + 1` steps breaks the
dependence at the first step and leaves it unmet through the horizon. -/
theorem frontier_broken (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = r) (reach : y ≤ W.level 0 c + R (W.level 0 c))
    (drawsDown : W.level 0 c + R (W.level 0 c) ≤ y + k) (holds : y + r ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k (W.level 0 c)) better fun t => W.level t c)
    (above : ∀ z, R z = r → z < m) (depends : W.requires 0 f c) (need : W.need 0 f c = m)
    (start : m ≤ W.level 0 c) :
    W.Broken 0 f c ∧ ∀ t, t < n + 1 → W.level (t + 1) c < m :=
  have held := frontier_holds renews rising greatest reach drawsDown holds long front
  have unmet : ∀ t, t < n + 1 → W.level (t + 1) c < m := fun t lt =>
    match Nat.lt_or_ge t n with
    | .inl before => above _ (held.2 t before)
    | .inr after => Eq.subst (motive := fun z => W.level (z + 1) c < m)
        (Nat.le_antisymm after (Nat.le_of_lt_succ lt))
        (Nat.lt_of_le_of_lt (Nat.le_of_eq held.1)
          (Nat.lt_of_le_of_lt (Nat.zero_le y) (above y greatest)))
  ⟨⟨depends, Nat.le_trans (Nat.le_of_eq need) start,
    Nat.lt_of_lt_of_le (unmet 0 (Nat.succ_pos n)) (Nat.le_of_eq need.symm)⟩, unmet⟩

/-- **Far-sight keeps a dependence every level of greatest renewal meets through the horizon, and
breaks it at its end.** Where what is given to a condition is a law `R` of its level, at most `r` at
every level and `r` at some `y` within the start with what is given there, over a horizon of at
least two steps, with a capacity covering what the first step draws down to `y` and `y` with `r`,
and every level where `R` gives `r` meets a formation's positive need on the condition, met at the
start: under every optimum, among the
courses open from the start, of every order rising with what is drawn across `n + 1` steps, the
dependence stands at every step to the `n`-th and is broken at the last. -/
theorem frontier_kept (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = r) (reach : y ≤ W.level 0 c + R (W.level 0 c))
    (drawsDown : W.level 0 c + R (W.level 0 c) ≤ y + k) (holds : y + r ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k (W.level 0 c)) better fun t => W.level t c)
    (meets : ∀ z, R z = r → m ≤ z) (needs : 0 < m) (depends : W.requires n f c)
    (need : W.need n f c = m) (start : m ≤ W.level 0 c) :
    (∀ t, t ≤ n → m ≤ W.level t c) ∧ W.Broken n f c :=
  have held := frontier_holds renews rising greatest reach drawsDown holds long front
  have stands : ∀ t, t ≤ n → m ≤ W.level t c := fun t le => match t, le with
    | 0, _ => start
    | t + 1, le => meets _ (held.2 t (Nat.lt_of_succ_le le))
  ⟨stands, depends, Nat.le_trans (Nat.le_of_eq need) (stands n (Nat.le_refl n)),
    Nat.lt_of_le_of_lt (Nat.le_of_eq held.1) (Nat.lt_of_lt_of_le needs (Nat.le_of_eq need.symm))⟩

/-- **Valuing what is left, far-sight keeps a dependence every level of greatest renewal meets through
the horizon.** Where what is given to a condition is a law `R` of its level, at most `r` at every level
and `r` at some `y` within the start `s` with what is given there, with a capacity covering what the
first step draws down to `y` and `r`, over any horizon, and every level where `R` gives `r` meets a
need `m` met at the start: under every optimum, among the courses open from the start, of every order
rising with what is drawn across `n + 1` steps and what is left after them, valued alike, the
condition stands at `m` or above at every step to the `n`-th. The course standing at `y` at every step
after the start is such an optimum (`Optimum.keeping_frontier_left`, `Optimum.holdingTo_same`),
keeping the need met past the horizon, where under the order by what is drawn alone every optimum
leaves nothing at the last step (`frontier_kept`; witness `Optimum.Holding.gated_left`). -/
theorem frontier_kept_left {s : Nat} (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) + a (n + 1) < drawnOver R b (n + 1) + b (n + 1) →
      better b a)
    (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : r ≤ k)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (meets : ∀ z, R z = r → m ≤ z) (start : m ≤ s) :
    ∀ t, t ≤ n → m ≤ W.level t c := fun t le => match t, le with
  | 0, _ => Eq.subst (motive := fun z => m ≤ z) front.1.1.symm start
  | t + 1, le => meets _ (frontier_holds_left renews rising greatest reach drawsDown holds front t
      (Nat.lt_of_succ_le le))

/-- **Valuing what is left does not reach a dependence above every level of greatest renewal.** Where
what is given to a condition is a law `R` of its level, at most `r` at every level and `r` at some `y`
within the start `s` with what is given there, over a horizon of at least two steps, with a capacity
covering what the first step draws down to `y` and `r`, and every level where `R` gives `r` lies below
a formation's need on the condition, met at the start: every optimum, among the courses open from the
start, of every order rising with what is drawn and what is left alike breaks the dependence at the
first step and leaves it unmet to the `n`-th (witness `Optimum.Holding.logistic_left`). -/
theorem frontier_broken_left {s : Nat} (renews : ∀ z, R z ≤ r)
    (rising : ∀ a b, drawnOver R a (n + 1) + a (n + 1) < drawnOver R b (n + 1) + b (n + 1) →
      better b a)
    (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (holds : r ≤ k)
    (long : 0 < n) (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (above : ∀ z, R z = r → z < m) (depends : W.requires 0 f c) (need : W.need 0 f c = m)
    (start : m ≤ s) :
    W.Broken 0 f c ∧ ∀ t, t < n → W.level (t + 1) c < m :=
  have unmet : ∀ t, t < n → W.level (t + 1) c < m := fun t before =>
    above _ (frontier_holds_left renews rising greatest reach drawsDown holds front t before)
  ⟨⟨depends, Nat.le_trans (Nat.le_of_eq need) (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm start),
    Nat.lt_of_lt_of_le (unmet 0 long) (Nat.le_of_eq need.symm)⟩, unmet⟩

end Web

namespace Optimum

namespace Holding

open Diversion DrawnBeyond Drain

/-- What the taker draws from the source at each step of the holding course. -/
def draw (R : Nat → Nat) (s y n : Nat) : Nat → Nat :=
  drawnAt (holding s y n) fun t => R (holding s y n t)

/-- The store along the holding course: everything the taker has drawn. -/
def store (R : Nat → Nat) (s y n : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => store R s y n t + draw R s y n t

/-- The levels along the holding course. -/
def level (R : Nat → Nat) (s y n : Nat) (t : Nat) : Place → Nat
  | .source => holding s y n t
  | .store => store R s y n t

/-- At each step the taker takes what the holding course draws from the source and gives it to the
store; the dweller gives the source what `R` gives at its level. -/
def course (R : Nat → Nat) (s y n : Nat) : Flow Formation Place where
  present _ := [.taker, .dweller]
  take t f c := match f, c with
    | .taker, .source => draw R s y n t
    | .taker, .store => 0
    | .dweller, _ => 0
  give t f c := match f, c with
    | .taker, .store => draw R s y n t
    | .taker, .source => 0
    | .dweller, .source => R (holding s y n t)
    | .dweller, .store => 0

variable {R : Nat → Nat} {s y n : Nat}

/-- The holding course balances: the source loses what the taker draws and gains what `R` gives;
the store gains what the taker draws. -/
theorem course_balances (reach : y ≤ s + R s) : (course R s y n).Balances (web (level R s y n)) :=
  fun t c => match c with
  | .source => show holding s y n (t + 1) + (draw R s y n t + 0) =
      holding s y n t + (0 + (R (holding s y n t) + 0)) by
    rw [Nat.add_zero, Nat.add_zero, Nat.zero_add]
    exact Naturals.add_sub_of_le (holding_within reach n t)
  | .store => show store R s y n (t + 1) + (0 + 0) = store R s y n t + (draw R s y n t + 0) from
    rfl

/-- The logistic law with room for two, `s (2 - s)`: one unit renewed at level one, nothing at
none or at two or more. -/
def logistic (s : Nat) : Nat := s * (2 - s)

/-- The logistic law gives one unit at one and nothing from two on. -/
theorem logistic_beyond (s : Nat) : logistic (s + 2) = 0 :=
  (congrArg ((s + 2) * ·) (sub_eq_zero_of_le (Nat.le_add_left 2 s))).trans (Nat.mul_zero _)

/-- The logistic law gives at most one. -/
theorem logistic_le : ∀ s, logistic s ≤ 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | s + 2 => Nat.le_trans (Nat.le_of_eq (logistic_beyond s)) (Nat.zero_le 1)

/-- The logistic law gives one only at one, below the dweller's need. -/
theorem logistic_greatest : ∀ z, logistic z = 1 → z < 2
  | 0, zero => absurd zero (Naturals.succ_ne_zero 0).symm
  | 1, _ => Nat.lt_succ_self 1
  | s + 2, one => absurd ((logistic_beyond s).symm.trans one) (Naturals.succ_ne_zero 0).symm

/-- **The logistic witness: far-sight breaks the dweller.** From a source at two, the level the
dweller needs and where the logistic law renews nothing, the course holding the source at one, where
the law renews most, balances and is an optimum of the order by what the taker draws across
`n + 2` steps among the courses open to it with capacity two; it breaks the dweller's dependence at
the first step and leaves it unmet through the horizon, as every such optimum does
(`Web.frontier_broken`). -/
theorem logistic_broken (n : Nat) :
    (course logistic 2 1 (n + 1)).Balances (web (level logistic 2 1 (n + 1))) ∧
      Frontier (OpenCourse logistic 2 2) (byDrawn logistic (n + 1)) (holding 2 1 (n + 1)) ∧
      (web (level logistic 2 1 (n + 1))).Broken 0 .dweller .source ∧
      ∀ t, t < n + 2 → (web (level logistic 2 1 (n + 1))).level (t + 1) .source < 2 :=
  have front :
      Frontier (OpenCourse logistic 2 2) (byDrawn logistic (n + 1)) (holding 2 1 (n + 1)) :=
    holding_frontier logistic_le rfl (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_refl 2)
      (Nat.succ_pos n)
  ⟨course_balances (Nat.le_succ 1), front,
   Web.frontier_broken (W := web (level logistic 2 1 (n + 1))) (c := Place.source)
     (f := Formation.dweller) (y := 1) logistic_le (fun _ _ more => more) rfl (Nat.le_succ 1)
     (Nat.le_succ 2) (Nat.le_refl 2) (Nat.succ_pos n) front logistic_greatest trivial rfl
     (Nat.le_refl 2)⟩

/-- A gate: one unit renewed at every level from one, nothing at none. -/
def gate : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- The gate gives at most one. -/
theorem gate_le : ∀ s, gate s ≤ 1
  | 0 => Nat.zero_le 1
  | _ + 1 => Nat.le_refl 1

/-- **The gated witness: the order registers nothing of a dependence above the gate.** From a source
at two, under a gate renewing one unit at every level from one, the course holding the source at two
and the course holding it at one are both optima of the order by what the taker draws across `n + 2`
steps among the courses open to it with capacity three, and the taker takes the same from the
source along both (`Flow.Balances.taken_eq_of_alike`); the first keeps the dweller's dependence at
every step to the `(n + 1)`-th, the second breaks it at the first step. -/
theorem gated_alike (n : Nat) :
    Frontier (OpenCourse gate 3 2) (byDrawn gate (n + 1)) (holding 2 2 (n + 1)) ∧
      Frontier (OpenCourse gate 3 2) (byDrawn gate (n + 1)) (holding 2 1 (n + 1)) ∧
      Amounts.whole.sum (fun t => (course gate 2 1 (n + 1)).taken t .source) 0 (n + 2) =
        Amounts.whole.sum (fun t => (course gate 2 2 (n + 1)).taken t .source) 0 (n + 2) ∧
      (∀ t, t ≤ n + 1 → 2 ≤ (web (level gate 2 2 (n + 1))).level t .source) ∧
      (web (level gate 2 1 (n + 1))).Broken 0 .dweller .source :=
  have alike : ∀ t, t < n + 2 →
      (course gate 2 1 (n + 1)).given t .source = (course gate 2 2 (n + 1)).given t .source :=
    fun t lt => congrArg (fun z => 0 + (z + 0)) (match t, lt with
      | 0, _ => rfl
      | _ + 1, lt =>
        have before := Nat.lt_of_succ_lt_succ lt
        (congrArg gate (holding_before (s := 2) (y := 1) before)).trans
          (congrArg gate (holding_before (s := 2) (y := 2) before)).symm)
  ⟨holding_frontier gate_le rfl (Nat.le_succ 2) (Nat.le_add_left 3 2) (Nat.le_refl 3)
     (Nat.succ_pos n),
   holding_frontier gate_le rfl (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)) (Nat.le_succ 3)
     (Nat.le_succ 2) (Nat.succ_pos n),
   Flow.Balances.taken_eq_of_alike (L := course gate 2 2 (n + 1))
     (W := web (level gate 2 2 (n + 1)))
     (L' := course gate 2 1 (n + 1)) (W' := web (level gate 2 1 (n + 1))) (c := Place.source)
     (n := n + 2) (course_balances (Nat.le_succ 2))
     (course_balances (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))) rfl alike
     ((holding_after (s := 2) (y := 1) (Nat.le_refl (n + 1))).trans
       (holding_after (s := 2) (y := 2) (Nat.le_refl (n + 1))).symm),
   fun t le => match t, le with
     | 0, _ => Nat.le_refl 2
     | _ + 1, le => Nat.le_of_eq (holding_before (s := 2) (y := 2) (Nat.lt_of_succ_le le)).symm,
   trivial, Nat.le_refl 2,
   Nat.lt_of_le_of_lt (Nat.le_of_eq (holding_before (s := 2) (y := 1) (Nat.succ_pos n)))
     (Nat.lt_succ_self 1)⟩

end Holding

end Optimum

/-! ## What keeping a dependence forgoes over a horizon

Above, every optimum of an order rising with what is drawn holds a level of greatest renewal. Here
a condition is kept at a need `m` or above through the `n + 1` steps of a horizon. Where what is
given at or above `m` is at most `q`, what a course keeping it draws, with what it leaves, is at
most the start with what is given there and `q` for each step after; among the courses keeping it,
the optima of every order rising with what is drawn hold a level where `q` is given and leave
exactly `m`. Against the course holding a level where `r` is given and leaving nothing, keeping
forgoes `(r - q) n + m`. So an order adding to what a keeping course draws a coupling below that
has only optima falling below the need within the horizon, and one adding more to a keeping course
and nothing to a course falling below the need has only optima keeping it; where the worth adds
exactly the coupling, both have optima, so neither holds vacuously. Where `q < r`, what
keeping forgoes grows with the horizon, and every coupling below the horizon with the need is
outweighed. The courses that attain these bounds draw nothing after the horizon, so nothing is
supposed about what lies beyond it; where the capacity cannot draw down to nothing or to the need,
the end `e` it can reach enters the thresholds. -/

namespace Optimum

/-- A course keeps its level at `m` or above through the `n + 1` steps of a horizon. -/
def Keeps (m n : Nat) (x : Nat → Nat) : Prop := ∀ t, t ≤ n + 1 → m ≤ x t

variable {R : Nat → Nat} {k q r s y m n : Nat}

/-- **What a course keeping a need draws and leaves.** Where each step leaves at most the level with
what `R` gives there, `R` gives at most `q` at every level at or above `m`, and a course keeps its
level at `m` or above through `n + 1` steps, what it draws across them with what it leaves is at
most its start with what is given there and `q` for each step after. -/
theorem keeping_le_most (above : ∀ z, m ≤ z → R z ≤ q) {x : Nat → Nat}
    (within : ∀ t, x (t + 1) ≤ x t + R (x t)) (keeps : Keeps m n x) :
    drawnOver R x (n + 1) + x (n + 1) ≤ x 0 + R (x 0) + q * n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq
    (drawn_add_shortfall_after_up_to (x := x) (g := fun t => R (x t)) (r := q) (n := n) within
      fun t lt => above _ (keeps (t + 1) (Nat.succ_le_succ (Nat.le_of_lt lt)))))

/-- What a course keeping a need draws, with the need, is at most its start with what is given there
and `q` for each step after. -/
theorem keeping_drawn_le (above : ∀ z, m ≤ z → R z ≤ q) {x : Nat → Nat}
    (within : ∀ t, x (t + 1) ≤ x t + R (x t)) (keeps : Keeps m n x) :
    drawnOver R x (n + 1) + m ≤ x 0 + R (x 0) + q * n :=
  Nat.le_trans (Nat.add_le_add_left (keeps (n + 1) (Nat.le_refl _)) _)
    (keeping_le_most above within keeps)

/-- **What the course holding a level draws.** Where `R` gives `r` at `y`, within the start with
what is given there, the course holding `y` to the `n`-th step and ending at `e` at most `y` draws
across `n + 1` steps, with `e`, the start with what is given there and `r` for each step after. -/
theorem holdingTo_most {e : Nat} (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y)
    (n : Nat) : drawnOver R (holdingTo s y e n) (n + 1) + e = s + R s + r * n := by
  have whole := drawn_add_shortfall_after_up_to (x := holdingTo s y e n)
    (g := fun t => R (holdingTo s y e n t)) (r := r) (n := n) (holdingTo_within reach settles)
    fun t lt => Nat.le_of_eq ((congrArg R (holdingTo_before lt)).trans greatest)
  have none : Amounts.whole.sum (fun t => r - R (holdingTo s y e n (t + 1))) 0 n = 0 :=
    sum_eq_zero_iff.mpr fun t lt =>
      (congrArg (fun z => r - R z) (holdingTo_before lt)).trans
        ((congrArg (r - ·) greatest).trans (Nat.sub_self r))
  rw [holdingTo_after (Nat.le_refl n), none, Nat.add_zero] at whole
  exact whole

/-- The course holding `y` at or above `m`, from a start at or above `m` and ending at `e` at or
above `m`, keeps its level at `m` or above. -/
theorem holdingTo_keeps {e : Nat} (meets : m ≤ s) (needs : m ≤ y) (ends : m ≤ e) :
    Keeps m n (holdingTo s y e n) :=
  fun t _ => match t with
  | 0 => meets
  | t + 1 => match Nat.lt_or_ge t n with
    | .inl before => Nat.le_trans needs (Nat.le_of_eq (holdingTo_before before).symm)
    | .inr after => Nat.le_trans ends (Nat.le_of_eq (holdingTo_after after).symm)

/-- The course `x` through the `n + 1` steps of a horizon, drawing nothing after them. -/
def continued (R : Nat → Nat) (x : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => x 0
  | t + 1 => if t ≤ n then x (t + 1) else continued R x n t + R (continued R x n t)

/-- The continued course stands where the course does through the horizon. -/
theorem continued_le {x : Nat → Nat} : ∀ {t : Nat}, t ≤ n + 1 → continued R x n t = x t
  | 0, _ => rfl
  | _ + 1, le => if_pos (Nat.le_of_succ_le_succ le)

/-- After the horizon the continued course draws nothing. -/
theorem continued_after {x : Nat → Nat} {t : Nat} (after : n < t) :
    continued R x n (t + 1) = continued R x n t + R (continued R x n t) :=
  if_neg (Nat.not_le_of_gt after)

/-- **A course open through the horizon continues openly.** A course from `s` whose steps to the
`n`-th leave at most the level with what is given and draw at most `k`, continued by drawing
nothing after them, is open. -/
theorem continued_open {x : Nat → Nat} (start : x 0 = s)
    (steps : ∀ t, t ≤ n → x (t + 1) ≤ x t + R (x t) ∧ drawnAt x (fun t => R (x t)) t ≤ k) :
    OpenCourse R k s (continued R x n) :=
  ⟨start, fun t => match Nat.lt_or_ge n t with
    | .inr le => by
      show continued R x n (t + 1) ≤ continued R x n t + R (continued R x n t) ∧
        continued R x n t + R (continued R x n t) - continued R x n (t + 1) ≤ k
      rw [continued_le (Nat.le_succ_of_le le), continued_le (Nat.succ_le_succ le)]
      exact steps t le
    | .inl after => by
      show continued R x n (t + 1) ≤ continued R x n t + R (continued R x n t) ∧
        continued R x n t + R (continued R x n t) - continued R x n (t + 1) ≤ k
      rw [continued_after after, Nat.sub_self]
      exact ⟨Nat.le_refl _, Nat.zero_le k⟩⟩

/-- The continued course draws across the horizon what the course draws. -/
theorem continued_drawn {x : Nat → Nat} :
    drawnOver R (continued R x n) (n + 1) = drawnOver R x (n + 1) :=
  sum_eq_of_eq fun t lt => by
    show continued R x n t + R (continued R x n t) - continued R x n (t + 1) =
      x t + R (x t) - x (t + 1)
    rw [continued_le (Nat.le_succ_of_le (Nat.le_of_lt_succ lt)),
      continued_le (Nat.succ_le_succ (Nat.le_of_lt_succ lt))]

/-- The continued course keeps its level at `m` or above through the horizon where the course
does. -/
theorem continued_keeps {x : Nat → Nat} (keeps : Keeps m n x) : Keeps m n (continued R x n) :=
  fun t le => Nat.le_trans (keeps t le) (Nat.le_of_eq (continued_le le).symm)

/-- Comparing worths below what keeping forgoes. -/
theorem lt_of_forgone_below {A D Wa Da S w q' r' e : Nat} (coupled : A ≤ D + w)
    (kept : D + m ≤ S + q') (most : Da + e = S + r') (draws : Da ≤ Wa)
    (below : w + q' + e < r' + m) : A < Wa := by
  have less : A + (m + e) < Wa + (m + e) :=
    calc A + (m + e) ≤ D + w + (m + e) := Nat.add_le_add_right coupled _
      _ = D + m + (w + e) := by
        rw [Nat.add_assoc D w, Nat.add_assoc D m, Nat.add_left_comm w m e]
      _ ≤ S + q' + (w + e) := Nat.add_le_add_right kept _
      _ = S + (w + q' + e) := by
        rw [Nat.add_assoc S q' (w + e), Nat.add_left_comm q' w e, Nat.add_assoc w q' e]
      _ < S + (r' + m) := Nat.add_lt_add_left below _
      _ = Da + e + m := by rw [← Nat.add_assoc, ← most]
      _ ≤ Wa + e + m := Nat.add_le_add_right (Nat.add_le_add_right draws e) m
      _ = Wa + (m + e) := by rw [Nat.add_assoc, Nat.add_comm e m]
  exact Nat.lt_of_add_lt_add_right less

/-- Comparing worths beyond what keeping forgoes. -/
theorem lt_of_forgone_beyond {A D Wa Da S w q' r' e : Nat} (uncoupled : A ≤ D)
    (bound : D ≤ S + r') (most : Da + e = S + q') (coupled : Da + w ≤ Wa)
    (beyond : r' + e < w + q') : A < Wa := by
  have less : A + e < Wa + e :=
    calc A + e ≤ S + r' + e := Nat.add_le_add_right (Nat.le_trans uncoupled bound) e
      _ = S + (r' + e) := Nat.add_assoc _ _ _
      _ < S + (w + q') := Nat.add_lt_add_left beyond _
      _ = Da + e + w := by rw [Nat.add_comm w q', ← Nat.add_assoc, ← most]
      _ = Da + w + e := Nat.add_right_comm _ _ _
      _ ≤ Wa + e := Nat.add_le_add_right coupled e
  exact Nat.lt_of_add_lt_add_right less

/-- **Among the courses keeping a need, the optima hold its greatest renewal and leave the need.**
Where `R` gives at most `q` at every level at or above `m` and `q` at some `y` at or above `m`
within the start with what is given there, from a start meeting `m`, over a horizon of at least two
steps, with a capacity covering what the first step draws down to `y` and `y` with `q` down to
`m`: every optimum, among the open courses keeping their level at `m` or above through the horizon,
of every order rising with what is drawn across `n + 1` steps stands where `R` gives `q` at every
step to the `n`-th and at `m` after the last. -/
theorem frontier_keeps {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (above : ∀ z, m ≤ z → R z ≤ q)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (fun a => OpenCourse R k s a ∧ Keeps m n a) better x) :
    x (n + 1) = m ∧ ∀ t, t < n → R (x (t + 1)) = q := by
  have opens : OpenCourse R k s (continued R (holdingTo s y m n) n) :=
    continued_open (x := holdingTo s y m n) rfl
      (holdingTo_steps greatest reach needs drawsDown holds long)
  have most := holdingTo_most (n := n) greatest reach needs
  have atLeast : drawnOver R (holdingTo s y m n) (n + 1) ≤ drawnOver R x (n + 1) :=
    Nat.ge_of_not_lt fun less =>
      front.2 _ ⟨opens, continued_keeps (holdingTo_keeps meets needs (Nat.le_refl m))⟩
        (rising x _ (Nat.lt_of_lt_of_le less (Nat.le_of_eq continued_drawn.symm)))
  have whole : drawnOver R x (n + 1) + x (n + 1) +
      Amounts.whole.sum (fun t => q - R (x (t + 1))) 0 n = x 0 + R (x 0) + q * n :=
    drawn_add_shortfall_after_up_to (x := x) (g := fun t => R (x t)) (r := q) (n := n)
      (fun t => (front.1.1.2 t).1)
      fun t lt => above _ (front.1.2 (t + 1) (Nat.succ_le_succ (Nat.le_of_lt lt)))
  rw [front.1.1.1, ← most, Nat.add_assoc] at whole
  have rest : x (n + 1) + Amounts.whole.sum (fun t => q - R (x (t + 1))) 0 n ≤ m :=
    Naturals.le_of_add_le_add_left (k := drawnOver R x (n + 1))
      (Nat.le_trans (Nat.le_of_eq whole) (Nat.add_le_add_right atLeast m))
  have stands : m ≤ x (n + 1) := front.1.2 (n + 1) (Nat.le_refl _)
  have none : Amounts.whole.sum (fun t => q - R (x (t + 1))) 0 n = 0 :=
    Nat.le_antisymm (Naturals.le_of_add_le_add_left (k := x (n + 1))
      (Nat.le_trans rest (Nat.le_trans stands (Nat.le_of_eq (Nat.add_zero _).symm))))
      (Nat.zero_le _)
  exact ⟨Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) rest) stands, fun t lt =>
    Nat.le_antisymm (above _ (front.1.2 (t + 1) (Nat.succ_le_succ (Nat.le_of_lt lt))))
      (le_of_sub_eq_zero (sum_eq_zero_iff.mp none t lt))⟩

/-- **A course keeps a need or falls after meeting it.** A course from a start meeting `m` either
keeps its level at `m` or above through the `n + 1` steps of a horizon or falls below `m`, at some
step to the `n`-th, after standing at `m` or above at every step to it. -/
theorem keeps_or_falls {x : Nat → Nat} (start : m ≤ x 0) :
    ∀ n, Keeps m n x ∨ ∃ t, t ≤ n ∧ (∀ u, u ≤ t → m ≤ x u) ∧ x (t + 1) < m
  | 0 => match Nat.lt_or_ge (x 1) m with
    | .inl lt => .inr ⟨0, Nat.le_refl 0, fun u le => Eq.subst (motive := fun z => m ≤ x z)
        (Nat.le_antisymm le (Nat.zero_le u)).symm start, lt⟩
    | .inr ge => .inl fun t le => match le_succ_cases le with
      | .inl first => Eq.subst (motive := fun z => m ≤ x z)
          (Nat.le_antisymm first (Nat.zero_le t)).symm start
      | .inr second => Eq.subst (motive := fun z => m ≤ x z) second.symm ge
  | n + 1 => match keeps_or_falls start n with
    | .inr ⟨t, le, met, lt⟩ => .inr ⟨t, Nat.le_succ_of_le le, met, lt⟩
    | .inl keeps => match Nat.lt_or_ge (x (n + 1 + 1)) m with
      | .inl lt => .inr ⟨n + 1, Nat.le_refl _, keeps, lt⟩
      | .inr ge => .inl fun t le => match le_succ_cases le with
        | .inl earlier => keeps t earlier
        | .inr last => Eq.subst (motive := fun z => m ≤ x z) last.symm ge

/-- A course from a start meeting `m` either keeps its level at `m` or above through the `n + 1`
steps of a horizon or falls below `m`, at some step to the `n`-th, from a level meeting it: the
case of `keeps_or_falls`. -/
theorem keeps_or_drops {x : Nat → Nat} (start : m ≤ x 0) (n : Nat) :
    Keeps m n x ∨ ∃ t, t ≤ n ∧ m ≤ x t ∧ x (t + 1) < m :=
  (keeps_or_falls start n).imp id fun ⟨t, le, met, lt⟩ => ⟨t, le, met t (Nat.le_refl t), lt⟩

/-- A course from a start meeting `m` that does not keep its level at `m` or above through the
horizon falls below `m`, at some step to the `n`-th, from a level meeting it. -/
theorem drops_of_not_keeps {x : Nat → Nat} (start : m ≤ x 0) (fails : ¬ Keeps m n x) :
    ∃ t, t ≤ n ∧ m ≤ x t ∧ x (t + 1) < m :=
  match keeps_or_drops start n with
  | .inl keeps => absurd keeps fails
  | .inr drops => drops

/-- A course either keeps its level at `m` or above through the `n + 1` steps of a horizon or stands
below `m` at some step through them. -/
theorem keeps_or_below {x : Nat → Nat} : Keeps m n x ∨ ∃ t, t ≤ n + 1 ∧ x t < m :=
  match Nat.lt_or_ge (x 0) m with
  | .inl lt => .inr ⟨0, Nat.zero_le _, lt⟩
  | .inr start => match keeps_or_drops start n with
    | .inl keeps => .inl keeps
    | .inr ⟨t, le, _, lt⟩ => .inr ⟨t + 1, Nat.succ_le_succ le, lt⟩

/-- **The optimum among the courses keeping a need.** Under the premises of `frontier_keeps`, the
course holding `y` to the `n`-th step, standing at `m` after the last and drawing nothing after it,
is an optimum, among the open courses keeping their level at `m` or above through the horizon, of
the order by what is drawn. -/
theorem continued_keeping_frontier (above : ∀ z, m ≤ z → R z ≤ q)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n) :
    Frontier (fun a => OpenCourse R k s a ∧ Keeps m n a) (byDrawn R n)
      (continued R (holdingTo s y m n) n) :=
  have most : drawnOver R (continued R (holdingTo s y m n) n) (n + 1) + m = s + R s + q * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach needs n
  ⟨⟨continued_open (x := holdingTo s y m n) rfl
      (holdingTo_steps greatest reach needs drawsDown holds long),
    continued_keeps (holdingTo_keeps meets needs (Nat.le_refl m))⟩,
   fun b ⟨opens, keeps⟩ more => by
    have kept := keeping_drawn_le above (fun t => (opens.2 t).1) keeps
    rw [opens.1] at kept
    exact Nat.not_le_of_gt more
      (le_of_add_le_add_right _ (Nat.le_trans kept (Nat.le_of_eq most.symm)))⟩

/-- **What keeping forgoes grows with the horizon.** Where `q < r`, every coupling `w` that with an
end `e` is below the horizon with the need is below what keeping forgoes against the course leaving
`e`, `(r - q) n + m - e`, stated as `w + q n + e < r n + m`. -/
theorem forgone_grows {w e : Nat} (less : q < r) (short : w + e < n + m) :
    w + q * n + e < r * n + m :=
  have grows : q * n + n ≤ r * n :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_mul q n).symm)
      (Nat.mul_le_mul_right n (Nat.succ_le_of_lt less))
  calc w + q * n + e = q * n + (w + e) := by rw [Nat.add_right_comm, Nat.add_comm (w + e)]
    _ < q * n + (n + m) := Nat.add_lt_add_left short _
    _ = q * n + n + m := (Nat.add_assoc _ _ _).symm
    _ ≤ r * n + m := Nat.add_le_add_right grows m

/-- **A coupling below what keeping forgoes leaves no optimum keeping the need.** Where `R` gives
`r` at `y`, within the start with what is given there, over a horizon of at least two steps, with a
capacity covering what the first step draws down to `y` and `y` with `r` down to some `e` at most
`y`, and `R` gives at most `q` at every level at or above `m`: every optimum, among the open
courses, of every order rising with a worth at least what a course draws and at most `w` more for a
course keeping its level at `m` or above falls below `m` within the horizon, where
`w + q n + e < r n + m`. -/
theorem frontier_breaks_below {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {w e : Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + w)
    (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n + e < r * n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ e + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : ¬ Keeps m n x := by
  intro keeps
  have opens : OpenCourse R k s (continued R (holdingTo s y e n) n) :=
    continued_open (x := holdingTo s y e n) rfl
      (holdingTo_steps greatest reach settles drawsDown holds long)
  have most : drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + e = s + R s + r * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach settles n
  have kept := keeping_drawn_le above (fun t => (front.1.2 t).1) keeps
  rw [front.1.1] at kept
  exact front.2 _ opens
    (rising x _ (lt_of_forgone_below (coupled x front.1 keeps) kept most (draws _) below))

/-- **An optimum falling below the need.** Where `R` gives at most `r` at every level, under the
premises of `frontier_breaks_below` with the course ending at nothing, and for a worth adding
nothing to what a course standing below `m` within the horizon draws: the course holding `y` to the
`n`-th step, at nothing after the last and drawing nothing after it, is an optimum, among the open
courses, of the order by the worth. -/
theorem continued_breaking_frontier {worth : (Nat → Nat) → Nat} {w : Nat}
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + w)
    (uncoupled : ∀ a t, OpenCourse R k s a → t ≤ n + 1 → a t < m →
      worth a ≤ drawnOver R a (n + 1))
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n < r * n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b) (continued R (holding s y n) n) :=
  have most : drawnOver R (continued R (holding s y n) n) (n + 1) = s + R s + r * n :=
    continued_drawn.trans (holding_most renews greatest reach n)
  ⟨continued_open (x := holding s y n) rfl (holdingTo_steps greatest reach (Nat.zero_le y)
      drawsDown (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm)) long),
   fun b opens more => Nat.not_le_of_gt more (match keeps_or_below (x := b) with
    | .inl keeps => by
      have kept := keeping_drawn_le above (fun t => (opens.2 t).1) keeps
      rw [opens.1] at kept
      exact Nat.le_of_lt (lt_of_forgone_below (e := 0) (coupled b opens keeps) kept
        ((Nat.add_zero _).trans most) (draws _) below)
    | .inr ⟨t, le, lt⟩ => Nat.le_trans (uncoupled b t opens le lt)
        (Nat.le_trans (open_le_most renews opens n)
          (Nat.le_trans (Nat.le_of_eq most.symm) (draws _))))⟩

/-- **A coupling beyond what keeping forgoes leaves no optimum falling below the need.** Where `R`
gives at most `r` at every level and `q` at some `y` within the start with what is given there, from
a start meeting `m`, over a horizon of at least two steps, with a capacity covering what the first
step draws down to `y` and `y` with `q` down to some `e` between `m` and `y`: every optimum, among
the open courses, of every order rising with a worth adding at least `w` to what a course keeping
its level at `m` or above draws and nothing to what a course falling below `m` within the horizon
draws keeps its level at `m` or above through the horizon, where `r n + e < w + q n`. -/
theorem frontier_keeps_above {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {w e : Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + w ≤ worth a)
    (uncoupled : ∀ a t, OpenCourse R k s a → t ≤ n + 1 → a t < m →
      worth a ≤ drawnOver R a (n + 1))
    (renews : ∀ z, R z ≤ r) (beyond : r * n + e < w + q * n)
    (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : Keeps m n x :=
  fun t le => match Nat.lt_or_ge (x t) m with
  | .inr ge => ge
  | .inl lt => by
    have opens : OpenCourse R k s (continued R (holdingTo s y e n) n) :=
      continued_open (x := holdingTo s y e n) rfl
        (holdingTo_steps greatest reach settles drawsDown holds long)
    have most : drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + e =
        s + R s + q * n := by
      rw [continued_drawn]
      exact holdingTo_most greatest reach settles n
    exact absurd (rising x _ (lt_of_forgone_beyond (uncoupled x t front.1 le lt)
      (open_le_most renews front.1 n) most
      (coupled _ opens (continued_keeps (holdingTo_keeps meets (Nat.le_trans ends settles) ends)))
      beyond)) (front.2 _ opens)

/-- **An optimum keeping the need.** Where `R` gives at most `r` at every level, at most `q` at
every level at or above `m`, and `q` at some `y` at or above `m` within the start with what is given
there, from a start meeting `m`, over a horizon of at least two steps, with a capacity covering what
the first step draws down to `y` and `y` with `q` down to `m`, and for a worth adding exactly `w` to
what a course keeping its level at `m` or above draws and nothing to what a course standing below
`m` within the horizon draws, where `r n + m < w + q n`: the course holding `y` to the `n`-th step,
at `m` after the last and drawing nothing after it, is an optimum, among the open courses, of the
order by the worth. -/
theorem continued_kept_frontier {worth : (Nat → Nat) → Nat} {w : Nat}
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + w ≤ worth a)
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + w)
    (uncoupled : ∀ a t, OpenCourse R k s a → t ≤ n + 1 → a t < m →
      worth a ≤ drawnOver R a (n + 1))
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (beyond : r * n + m < w + q * n)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b)
      (continued R (holdingTo s y m n) n) :=
  have optimum := continued_keeping_frontier above greatest needs meets reach drawsDown holds long
  have most : drawnOver R (continued R (holdingTo s y m n) n) (n + 1) + m = s + R s + q * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach needs n
  have least := coupled _ optimum.1.1 optimum.1.2
  ⟨optimum.1.1, fun b opens more => Nat.not_le_of_gt more (match keeps_or_below (x := b) with
    | .inl keeps => Nat.le_trans (bounded b opens keeps) (Nat.le_trans (Nat.add_le_add_right
        (Nat.ge_of_not_lt (optimum.2 b ⟨opens, keeps⟩)) w) least)
    | .inr ⟨t, le, lt⟩ => Nat.le_of_lt (lt_of_forgone_beyond (uncoupled b t opens le lt)
        (open_le_most renews opens n) most least beyond))⟩

/-! ### Valuing what is left at any worth

With `v` for each unit a course leaves after the horizon, the course holding a level of greatest
renewal and regrowing at the last step to the most any course can leave draws and leaves the most; at
a worth above one every optimum does so, and a coupling of keeping a need is outweighed as without the
value. -/

/-- The order of courses by what they draw across `n + 1` steps with `v` for each unit they leave
after them: more is better. -/
def byDrawnLeftAt (R : Nat → Nat) (v n : Nat) (b a : Nat → Nat) : Prop :=
  drawnOver R a (n + 1) + v * a (n + 1) < drawnOver R b (n + 1) + v * b (n + 1)

/-- At a worth of at least one, what is drawn with `v` for each unit left is what is drawn with what
is left and `v - 1` for each unit left. -/
theorem valued_eq {d l : Nat} : ∀ {v : Nat}, 0 < v → d + v * l = d + l + (v - 1) * l
  | 0, pos => absurd pos (Nat.lt_irrefl 0)
  | j + 1, _ => by
    show d + (j + 1) * l = d + l + j * l
    rw [Nat.succ_mul, Nat.add_comm (j * l) l, Nat.add_assoc]

/-- Two sums each at most another, the sums equal, are each equal. -/
theorem eq_of_add_eq_of_le {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d) (same : a + c = b + d) :
    a = b ∧ c = d :=
  have first : a = b := Nat.le_antisymm ab (le_of_add_le_add_right _
    (Nat.le_trans (Nat.le_of_eq same.symm) (Nat.add_le_add_left cd a)))
  ⟨first, Naturals.add_left_cancel (same.trans (congrArg (· + d) first.symm))⟩

/-- Multiplying by a positive number cancels. -/
theorem mul_left_cancel_of_pos {k : Nat} (pos : 0 < k) : ∀ {a b : Nat}, k * a = k * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, same => absurd same (Nat.ne_of_lt (Nat.lt_of_lt_of_le pos (Nat.le_add_left k (k * b))))
  | a + 1, 0, same => absurd same.symm
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le pos (Nat.le_add_left k (k * a))))
  | _ + 1, _ + 1, same => congrArg Nat.succ (mul_left_cancel_of_pos pos (add_right_cancel _ same))

/-- **What a course draws with `v` for each unit it leaves, at most.** Where `R` gives at most `r`,
an open course leaving at most `e` after `n + 1` steps draws across them, with `v` of at least one
for each unit it leaves, at most the start with what is given there, `r` for each step after and
`v - 1` for each unit of `e`. -/
theorem open_valued_le_most (renews : ∀ z, R z ≤ r) {v e : Nat} (pos : 0 < v) {x : Nat → Nat}
    (opens : OpenCourse R k s x) (bounded : x (n + 1) ≤ e) :
    drawnOver R x (n + 1) + v * x (n + 1) ≤ s + R s + r * n + (v - 1) * e :=
  Nat.le_trans (Nat.le_of_eq (valued_eq pos))
    (Nat.add_le_add (open_left_le_most renews opens n) (Nat.mul_le_mul_left (v - 1) bounded))

/-- A course drawing and leaving the most, leaving `e`, draws with `v` for each unit it leaves the
start with what is given there, `r` for each step after and `v - 1` for each unit of `e`. -/
theorem valued_of_most {v e : Nat} (pos : 0 < v) {x : Nat → Nat}
    (most : drawnOver R x (n + 1) + x (n + 1) = s + R s + r * n) (left : x (n + 1) = e) :
    drawnOver R x (n + 1) + v * x (n + 1) = s + R s + r * n + (v - 1) * e :=
  (valued_eq pos).trans (Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) +
    (v - 1) * z = s + R s + r * n + (v - 1) * e) left.symm (congrArg (· + (v - 1) * e) most))

/-- **Exactly which courses draw and leave the most at a worth above one.** Where `R` gives at most
`r` and `v` exceeds one, an open course leaving at most `e` after `n + 1` steps draws across them,
with `v` for each unit it leaves, the start with what is given there, `r` for each step after and
`v - 1` for each unit of `e` exactly where it stands at a level of greatest renewal at every step
from the first to the `n`-th and leaves `e`. -/
theorem valued_most_iff (renews : ∀ z, R z ≤ r) {v e : Nat} (more : 1 < v) {x : Nat → Nat}
    (opens : OpenCourse R k s x) (bounded : x (n + 1) ≤ e) :
    drawnOver R x (n + 1) + v * x (n + 1) = s + R s + r * n + (v - 1) * e ↔
      (∀ t, t < n → R (x (t + 1)) = r) ∧ x (n + 1) = e :=
  have pos : 0 < v := Nat.lt_trans (Nat.zero_lt_one) more
  have identity := most_left_iff (x := x) (g := fun t => R (x t)) (fun t => (opens.2 t).1)
    (fun t => renews (x t)) n
  have start : x 0 + R (x 0) + r * n = s + R s + r * n :=
    congrArg (fun z => z + R z + r * n) opens.1
  ⟨fun most =>
    have parts := eq_of_add_eq_of_le (open_left_le_most renews opens n)
      (Nat.mul_le_mul_left (v - 1) bounded) ((valued_eq pos).symm.trans most)
    ⟨identity.mp (parts.1.trans start.symm),
     mul_left_cancel_of_pos (Naturals.sub_pos_of_lt more) parts.2⟩,
   fun ⟨renewed, left⟩ => valued_of_most pos ((identity.mpr renewed).trans start) left⟩

/-- **The course regrowing at the end draws and leaves the most.** Where `R` gives at most `r` and
`r` at `y`, within the start with what is given there, over a horizon of at least two steps, with a
capacity covering what the first step draws down to `y` and `r`, the course holding `y` to the
`n`-th step, regrowing to `y` with `r` at the last and drawing nothing after it, is open, and draws
across `n + 1` steps, with `v` of at least one for each unit it leaves, the start with what is given
there, `r` for each step after and `v - 1` for each unit of `y` with `r`. -/
theorem regrowing_valued (renews : ∀ z, R z ≤ r) {v : Nat} (pos : 0 < v) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n) :
    OpenCourse R k s (continued R (holdingTo s y (y + r) n) n) ∧
      drawnOver R (continued R (holdingTo s y (y + r) n) n) (n + 1) +
        v * continued R (holdingTo s y (y + r) n) n (n + 1) =
          s + R s + r * n + (v - 1) * (y + r) :=
  have opens : OpenCourse R k s (continued R (holdingTo s y (y + r) n) n) :=
    continued_open (x := holdingTo s y (y + r) n) rfl
      (holdingTo_steps_of greatest reach (Nat.le_refl _) drawsDown middle (Nat.le_add_right _ k) long)
  have left : continued R (holdingTo s y (y + r) n) n (n + 1) = y + r :=
    (continued_le (Nat.le_refl _)).trans (holdingTo_after (Nat.le_refl n))
  have most := (most_left_iff (x := continued R (holdingTo s y (y + r) n) n)
    (g := fun t => R (continued R (holdingTo s y (y + r) n) n t)) (fun t => (opens.2 t).1)
    (fun _ => renews _) n).mpr fun _ lt =>
      (congrArg R ((continued_le (Nat.succ_le_succ (Nat.le_of_lt lt))).trans
        (holdingTo_before lt))).trans greatest
  ⟨opens, valued_of_most pos most left⟩

/-- **The course regrowing at the end is an optimum at every worth of at least one.** Under the
conditions of `regrowing_valued`, where no open course leaves after `n + 1` steps more than `y` with
`r`, the course holding `y` and regrowing at the last step is an optimum of the order by what is drawn
with `v` for each unit left. -/
theorem regrowing_frontier (renews : ∀ z, R z ≤ r) {v : Nat} (pos : 0 < v)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (byDrawnLeftAt R v n) (continued R (holdingTo s y (y + r) n) n) :=
  have witness := regrowing_valued renews pos greatest reach drawsDown middle long
  ⟨witness.1, fun a opens more => Nat.not_le_of_gt more (Nat.le_trans
    (open_valued_le_most renews pos opens (bounded a opens)) (Nat.le_of_eq witness.2.symm))⟩

/-- **At a worth above one, every optimum holds a level of greatest renewal and leaves the most.**
Where `R` gives at most `r` at every level and `r` at some `y` within the start with what is given
there, over a horizon of at least two steps, with a capacity covering what the first step draws down
to `y` and `r`, and no open course leaves after `n + 1` steps more than `y` with `r`: every optimum
of every order on the open courses rising with what is drawn across them with `v` above one for each
unit left stands at a level of greatest renewal at every step from the first to the `n`-th and leaves
`y` with `r`, regrown at the last step. -/
theorem frontier_holds_valued {better : (Nat → Nat) → (Nat → Nat) → Prop}
    (renews : ∀ z, R z ≤ r) {v : Nat} (more : 1 < v)
    (rising : ∀ a b, drawnOver R a (n + 1) + v * a (n + 1) < drawnOver R b (n + 1) + v * b (n + 1) →
      better b a)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) :
    (∀ t, t < n → R (x (t + 1)) = r) ∧ x (n + 1) = y + r :=
  have pos : 0 < v := Nat.lt_trans (Nat.zero_lt_one) more
  have witness := regrowing_valued renews pos greatest reach drawsDown middle long
  (valued_most_iff renews more front.1 (bounded x front.1)).mp
    (Nat.le_antisymm (open_valued_le_most renews pos front.1 (bounded x front.1))
      (Nat.ge_of_not_lt fun less => front.2 _ witness.1
        (rising x _ (Nat.lt_of_lt_of_le less (Nat.le_of_eq witness.2.symm)))))

/-- **Exactly the optima at a worth above one.** Under the conditions of `frontier_holds_valued`, the
optima of the order by what is drawn with `v` above one for each unit left are exactly the open
courses standing at a level of greatest renewal at every step from the first to the `n`-th and
leaving `y` with `r`. -/
theorem frontier_valued_iff (renews : ∀ z, R z ≤ r) {v : Nat} (more : 1 < v)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n)
    {x : Nat → Nat} :
    Frontier (OpenCourse R k s) (byDrawnLeftAt R v n) x ↔
      OpenCourse R k s x ∧ (∀ t, t < n → R (x (t + 1)) = r) ∧ x (n + 1) = y + r :=
  ⟨fun front => ⟨front.1, frontier_holds_valued renews more (fun _ _ less => less) bounded greatest
     reach drawsDown middle long front⟩,
   fun ⟨opens, held⟩ => ⟨opens, fun a opens' less => Nat.not_le_of_gt less (Nat.le_trans
     (open_valued_le_most renews (Nat.lt_trans (Nat.zero_lt_one) more) opens' (bounded a opens'))
     (Nat.le_of_eq ((valued_most_iff renews more opens (bounded x opens)).mpr held).symm))⟩⟩

/-- Comparing a keeping course's worth with the regrowing course's, at any worth. -/
theorem lt_of_valued_below {A D L S w q' r' u : Nat} (coupled : A ≤ D + L + u + w)
    (kept : D + L ≤ S + q') (left : u ≤ u') (below : w + q' < r') : A < S + r' + u' :=
  calc A ≤ D + L + u + w := coupled
    _ ≤ S + q' + u' + w := Nat.add_le_add_right (Nat.add_le_add kept left) w
    _ = S + u' + (w + q') := by
      rw [Nat.add_assoc S q' u', Nat.add_comm q' u', ← Nat.add_assoc, Nat.add_assoc, Nat.add_comm q' w]
    _ < S + u' + r' := Nat.add_lt_add_left below _
    _ = S + r' + u' := Nat.add_right_comm _ _ _

/-- **A value on what is left does not change what keeping forgoes.** Where `R` gives at most `r` at
every level, `r` at some `y` within the start with what is given there and at most `q` at every level
at or above `m`, over a horizon of at least two steps, with a capacity covering what the first step
draws down to `y` and `r`, and no open course leaves after `n + 1` steps more than `y` with `r`:
every optimum, among the open courses, of every order rising with a worth at least what a course
draws with `v` of at least one for each unit it leaves, and at most `w` more for a course keeping its
level at `m` or above, falls below `m` within the horizon, where `w + q n < r n`, whatever `v`: the
value on what is left is had by the course that draws down and regrows at the end. -/
theorem frontier_breaks_valued {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {v w : Nat}
    (rising : ∀ a b, worth a < worth b → better b a) (pos : 0 < v)
    (values : ∀ a, drawnOver R a (n + 1) + v * a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + v * a (n + 1) + w)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n < r * n)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : ¬ Keeps m n x := fun keeps =>
  have witness := regrowing_valued renews pos greatest reach drawsDown middle long
  have kept : drawnOver R x (n + 1) + x (n + 1) ≤ s + R s + q * n :=
    Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) ≤ z + R z + q * n) front.1.1
      (keeping_le_most above (fun t => (front.1.2 t).1) keeps)
  front.2 _ witness.1 (rising x _ (Nat.lt_of_lt_of_le
    (lt_of_valued_below
      (Nat.le_trans (coupled x front.1 keeps) (Nat.le_of_eq (congrArg (· + w) (valued_eq pos))))
      kept (Nat.mul_le_mul_left (v - 1) (bounded x front.1)) below)
    (Nat.le_trans (Nat.le_of_eq witness.2.symm) (values _))))

end Optimum

namespace Flow

open Optimum

variable {L : Flow F C} {W : Web F C} {c : C}

/-- **What a balanced course keeping a need takes.** Where what is given to a condition is a law
`R` of its level, at most `q` at every level at or above `m`, and the course of its levels keeps
them at `m` or above through `n + 1` steps, what is taken there across them, with `m`, is at most
the starting level with what is given there and `q` for each step after. -/
theorem Balances.keeping_taken_le {R : Nat → Nat} {q m n : Nat} (balances : L.Balances W)
    (renewal : ∀ t, L.given t c = R (W.level t c)) (above : ∀ z, m ≤ z → R z ≤ q)
    (keeps : Optimum.Keeps m n fun t => W.level t c) :
    Amounts.whole.sum (fun t => L.taken t c) 0 (n + 1) + m ≤
      W.level 0 c + R (W.level 0 c) + q * n :=
  Nat.le_trans (Nat.le_of_eq (congrArg (· + m) (sum_eq_of_eq fun t _ =>
      ((congrArg (fun z => W.level t c + z - W.level (t + 1) c) (renewal t)).symm.trans
        (balances.drawnAt_eq c t)).symm)))
    (keeping_drawn_le above (fun t => Nat.le_trans (balances.within c t)
      (Nat.le_of_eq (congrArg (W.level t c + ·) (renewal t)))) keeps)

end Flow

namespace Web

open Optimum

variable {W : Web F C} {c : C} {f : F} {R : Nat → Nat} {k q r s y m n w e : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop} {worth : (Nat → Nat) → Nat}

/-- **Among the courses keeping a dependence, the optima leave exactly its need.** Under the
premises of `Optimum.frontier_keeps`, with a formation's need on the condition `m` at the horizon's
last step: every optimum, among the open courses keeping the condition at `m` or above through the
horizon, of every order rising with what is drawn stands at exactly the need after the last step,
and where `R` gives `q` at every step to the `n`-th. -/
theorem frontier_keeps (above : ∀ z, m ≤ z → R z ≤ q)
    (rising : ∀ a b, drawnOver R a (n + 1) < drawnOver R b (n + 1) → better b a)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n)
    (front : Frontier (fun a => OpenCourse R k s a ∧ Optimum.Keeps m n a) better
      fun t => W.level t c)
    (need : W.need (n + 1) f c = m) :
    W.level (n + 1) c = W.need (n + 1) f c ∧ ∀ t, t < n → R (W.level (t + 1) c) = q :=
  have held := Optimum.frontier_keeps above rising greatest needs meets reach drawsDown holds long
    front
  ⟨held.1.trans need.symm, held.2⟩

/-- **A coupling below what keeping forgoes breaks the dependence within the horizon.** Under the
premises of `Optimum.frontier_breaks_below`, with a formation depending on the condition at the need
`m` at every step, met at the start: every optimum, among the open courses, of every order rising
with a worth at least what a course draws and at most `w` more for a course keeping the condition at
`m` or above breaks the dependence at some step to the `n`-th, where `w + q n + e < r n + m`. -/
theorem frontier_breaks_below
    (rising : ∀ a b, worth a < worth b → better b a)
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + w)
    (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n + e < r * n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) (start : m ≤ s) :
    ∃ t, t ≤ n ∧ W.Broken t f c :=
  match drops_of_not_keeps (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm start)
      (Optimum.frontier_breaks_below rising draws coupled above below greatest reach settles
        drawsDown holds long front) with
  | ⟨t, le, met, lt⟩ => ⟨t, le, depends t, Nat.le_trans (Nat.le_of_eq (need t)) met,
      Nat.lt_of_lt_of_le lt (Nat.le_of_eq (need t).symm)⟩

/-- **Far-sight breaks a dependence above every level of greatest renewal against every coupling
short of the horizon.** Under the premises of `Web.frontier_breaks_below`, where the renewal at or
above the need is below the greatest, `q < r`, and the coupling with the end `e` is below the
horizon with the need: every optimum breaks the dependence within the horizon. -/
theorem frontier_breaks_long
    (rising : ∀ a b, worth a < worth b → better b a)
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + w)
    (above : ∀ z, m ≤ z → R z ≤ q) (less : q < r) (short : w + e < n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) (start : m ≤ s) :
    ∃ t, t ≤ n ∧ W.Broken t f c :=
  Web.frontier_breaks_below rising draws coupled above (forgone_grows less short) greatest reach
    settles drawsDown holds long front depends need start

/-- **A coupling beyond what keeping forgoes keeps the dependence through the horizon.** Under the
premises of `Optimum.frontier_keeps_above`, with a formation's need on the condition `m` at every
step: every optimum, among the open courses, of every order rising with a worth adding at least `w`
to what a course keeping the condition at `m` or above draws and nothing to what a course falling
below `m` within the horizon draws meets the need at every step through the horizon, where
`r n + e < w + q n`. -/
theorem frontier_keeps_above
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      drawnOver R a (n + 1) + w ≤ worth a)
    (uncoupled : ∀ a t, OpenCourse R k s a → t ≤ n + 1 → a t < m →
      worth a ≤ drawnOver R a (n + 1))
    (renews : ∀ z, R z ≤ r) (beyond : r * n + e < w + q * n)
    (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (need : ∀ t, W.need t f c = m) :
    ∀ t, t ≤ n + 1 → W.need t f c ≤ W.level t c :=
  fun t le => Nat.le_trans (Nat.le_of_eq (need t))
    (Optimum.frontier_keeps_above rising coupled uncoupled renews beyond greatest meets ends reach
      settles drawsDown holds long front t le)

/-- **At a worth above one, far-sight draws a dependence above every level of greatest renewal down at
the first step and rebuilds only at the end.** Under the conditions of
`Optimum.frontier_holds_valued`, where every level where `R` gives `r` lies below a formation's need
on the condition, met at the start: every optimum, among the open courses, of every order rising
with what is drawn across `n + 1` steps with `v` above one for each unit left breaks the dependence at
the first step, leaves it unmet at every step to the `n`-th and stands at `y` with `r` after the last,
regrown there. -/
theorem frontier_rebuilt_valued (renews : ∀ z, R z ≤ r) {v : Nat} (more : 1 < v)
    (rising : ∀ a b, drawnOver R a (n + 1) + v * a (n + 1) < drawnOver R b (n + 1) + v * b (n + 1) →
      better b a)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (above : ∀ z, R z = r → z < m) (depends : W.requires 0 f c) (need : W.need 0 f c = m)
    (start : m ≤ s) :
    W.Broken 0 f c ∧ (∀ t, t < n → W.level (t + 1) c < m) ∧ W.level (n + 1) c = y + r :=
  have held := Optimum.frontier_holds_valued renews more rising bounded greatest reach drawsDown
    middle long front
  have unmet : ∀ t, t < n → W.level (t + 1) c < m := fun t before => above _ (held.1 t before)
  ⟨⟨depends, Nat.le_trans (Nat.le_of_eq need) (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm start),
    Nat.lt_of_lt_of_le (unmet 0 long) (Nat.le_of_eq need.symm)⟩, unmet, held.2⟩

/-- **A value on what is left breaks the dependence within the horizon as without it.** Under the
premises of `Optimum.frontier_breaks_valued`, with a formation depending on the condition at the need
`m` at every step, met at the start: every optimum, among the open courses, of every order rising
with a worth at least what a course draws with `v` of at least one for each unit left and at most `w`
more for a course keeping the condition at `m` or above breaks the dependence at some step to the
`n`-th, where `w + q n < r n`, whatever `v`. -/
theorem frontier_breaks_valued {v : Nat}
    (rising : ∀ a b, worth a < worth b → better b a) (pos : 0 < v)
    (values : ∀ a, drawnOver R a (n + 1) + v * a (n + 1) ≤ worth a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + v * a (n + 1) + w)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (below : w + q * n < r * n)
    (bounded : ∀ a, OpenCourse R k s a → a (n + 1) ≤ y + r) (greatest : R y = r)
    (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k) (middle : r ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) (start : m ≤ s) :
    ∃ t, t ≤ n ∧ W.Broken t f c :=
  match drops_of_not_keeps (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm start)
      (Optimum.frontier_breaks_valued rising pos values coupled renews above below bounded greatest
        reach drawsDown middle long front) with
  | ⟨t, le, met, lt⟩ => ⟨t, le, depends t, Nat.le_trans (Nat.le_of_eq (need t)) met,
      Nat.lt_of_lt_of_le lt (Nat.le_of_eq (need t).symm)⟩

end Web

namespace Optimum

namespace Holding

open Diversion

/-- One where a course stands at `m` or above at every step to the `T`-th, nothing otherwise. -/
def metThrough (m : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => if m ≤ x 0 then 1 else 0
  | t + 1 => if m ≤ x (t + 1) then metThrough m x t else 0

/-- A course standing at `m` or above at every step to the `T`-th is met through it. -/
theorem metThrough_of_keeps {m : Nat} {x : Nat → Nat} :
    ∀ {T : Nat}, (∀ t, t ≤ T → m ≤ x t) → metThrough m x T = 1
  | 0, keeps => show (if m ≤ x 0 then 1 else 0) = 1 from if_pos (keeps 0 (Nat.le_refl 0))
  | T + 1, keeps => show (if m ≤ x (T + 1) then metThrough m x T else 0) = 1 from
      (if_pos (keeps (T + 1) (Nat.le_refl _))).trans
        (metThrough_of_keeps fun t le => keeps t (Nat.le_succ_of_le le))

/-- A course below `m` at some step to the `T`-th is not met through it. -/
theorem metThrough_of_below {m : Nat} {x : Nat → Nat} :
    ∀ {T t : Nat}, t ≤ T → x t < m → metThrough m x T = 0
  | 0, t, le, lt => show (if m ≤ x 0 then 1 else 0) = 0 from
      if_neg (Nat.not_le_of_gt (Eq.subst (motive := fun z => x z < m)
        (Nat.le_antisymm le (Nat.zero_le t)) lt))
  | T + 1, _, le, lt => show (if m ≤ x (T + 1) then metThrough m x T else 0) = 0 from
    match le_succ_cases le with
    | .inl earlier => match Nat.lt_or_ge (x (T + 1)) m with
      | .inl below => if_neg (Nat.not_le_of_gt below)
      | .inr meets => (if_pos meets).trans (metThrough_of_below earlier lt)
    | .inr last => if_neg (Nat.not_le_of_gt (Eq.subst (motive := fun z => x z < m) last lt))

/-- What a course draws across `n + 1` steps under `R`, with `w` where it stands at `m` or above at
every step through them. -/
def coupledDraw (R : Nat → Nat) (m w n : Nat) (x : Nat → Nat) : Nat :=
  drawnOver R x (n + 1) + w * metThrough m x (n + 1)

/-- A course keeping its level at `m` or above through the horizon adds `w` to what it draws. -/
theorem coupledDraw_of_keeps {R : Nat → Nat} {m w n : Nat} {x : Nat → Nat} (keeps : Keeps m n x) :
    coupledDraw R m w n x = drawnOver R x (n + 1) + w :=
  congrArg (drawnOver R x (n + 1) + ·)
    ((congrArg (w * ·) (metThrough_of_keeps keeps)).trans (Nat.mul_one w))

/-- A course standing below `m` at some step through the horizon adds nothing to what it draws. -/
theorem coupledDraw_of_below {R : Nat → Nat} {m w n t : Nat} {x : Nat → Nat} (le : t ≤ n + 1)
    (below : x t < m) : coupledDraw R m w n x = drawnOver R x (n + 1) :=
  (congrArg (drawnOver R x (n + 1) + ·)
    ((congrArg (w * ·) (metThrough_of_below le below)).trans (Nat.mul_zero w))).trans
      (Nat.add_zero _)

/-- The levels with the source along a course and the store empty. -/
def onSource (x : Nat → Nat) (t : Nat) : Place → Nat
  | .source => x t
  | .store => 0

/-- Under the logistic law nothing is renewed at two or above. -/
theorem logistic_above : ∀ z, 2 ≤ z → logistic z ≤ 0 := fun _ le =>
  match le_dest le with
  | ⟨j, same⟩ => Nat.le_of_eq ((congrArg logistic (same.trans (Nat.add_comm 2 j))).trans
      (logistic_beyond j))

/-- **The gate witness: valuing what is left keeps the dweller past the horizon.** From a source at
two, the level the dweller needs, under a gate renewing one unit at every level from one, with
capacity three: the course holding the source at two through the horizon and after it is an optimum
of the order by what the taker draws across `n + 2` steps and leaves after them, and keeps the
dweller's need met at every step; the course drawing the source to nothing at the last step is an
optimum of that order too; the optima of that order are exactly the open courses standing where the
gate renews at every step to the horizon; and the course keeping the dweller is no optimum of the
order by what is drawn alone (`keeping_not_frontier`), whose every optimum leaves nothing at the last
step (`frontier_holds`). -/
theorem gated_left (n : Nat) :
    Frontier (OpenCourse gate 3 2) (byDrawnLeft gate (n + 1)) (holdingTo 2 2 2 (n + 1)) ∧
      (∀ t, (web (onSource (holdingTo 2 2 2 (n + 1)))).need t .dweller .source ≤
        (web (onSource (holdingTo 2 2 2 (n + 1)))).level t .source) ∧
      Frontier (OpenCourse gate 3 2) (byDrawnLeft gate (n + 1)) (holding 2 2 (n + 1)) ∧
      (∀ x, Frontier (OpenCourse gate 3 2) (byDrawnLeft gate (n + 1)) x ↔
        OpenCourse gate 3 2 x ∧ ∀ t, t < n + 1 → gate (x (t + 1)) = 1) ∧
      ¬ Frontier (OpenCourse gate 3 2) (byDrawn gate (n + 1)) (holdingTo 2 2 2 (n + 1)) :=
  ⟨keeping_frontier_left gate_le rfl (Nat.le_succ 2) (Nat.le_add_left 3 2) (Nat.le_add_left 1 2),
   fun t => match t with
    | 0 => Nat.le_refl 2
    | t + 1 => Nat.le_of_eq (holdingTo_same (s := 2) (y := 2) (n := n + 1) t).symm,
   holding_frontier_left gate_le rfl (Nat.le_succ 2) (Nat.le_add_left 3 2) (Nat.le_refl 3)
     (Nat.succ_pos n),
   fun _ => frontier_left_iff gate_le rfl (Nat.le_succ 2) (Nat.le_add_left 3 2) (Nat.le_add_left 1 2),
   keeping_not_frontier gate_le rfl (Nat.le_succ 2) (Nat.le_add_left 3 2) (Nat.le_refl 3)
     (Nat.succ_pos n) (Nat.succ_pos 1)⟩

/-- **The logistic witness: valuing what is left does not keep the dweller.** From a source at two,
the level the dweller needs, under the logistic law with capacity two, the course holding the source
at one through the horizon and after it is an optimum of the order by what the taker draws across
`n + 2` steps and leaves after them, and every optimum of that order breaks the dweller's dependence
at the first step and leaves it unmet to the horizon (`Web.frontier_broken_left`). -/
theorem logistic_left (n : Nat) :
    Frontier (OpenCourse logistic 2 2) (byDrawnLeft logistic (n + 1)) (holdingTo 2 1 1 (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2) (byDrawnLeft logistic (n + 1)) x →
        (web (onSource x)).Broken 0 .dweller .source ∧
        ∀ t, t < n + 1 → (web (onSource x)).level (t + 1) .source < 2 :=
  ⟨keeping_frontier_left logistic_le rfl (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 1),
   fun x front => Web.frontier_broken_left (W := web (onSource x)) (c := Place.source)
     (f := Formation.dweller) (y := 1) (s := 2) logistic_le (fun _ _ more => more) rfl
     (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 1) (Nat.succ_pos n) front logistic_greatest trivial
     rfl (Nat.le_refl 2)⟩

/-- **The logistic witness: what keeping the dweller forgoes.** From a source at two, the level the
dweller needs, under the logistic law with capacity two, keeping the dweller through `n + 2` steps
forgoes `n + 3`. Under the order by what the taker draws with `w` added where the source stays at
two or above through the horizon: where `w < n + 3`, the course drawing the source to one and then
holding it there has the greatest worth (`continued_breaking_frontier`) and every optimum breaks
the dweller's dependence within the horizon (`Web.frontier_breaks_below`); where `n + 3 < w`, the
course staying at two has the greatest worth (`continued_kept_frontier`) and every optimum keeps the
dependence met through the horizon (`Web.frontier_keeps_above`). -/
theorem logistic_coupled (n w : Nat) :
    (w < n + 3 →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => coupledDraw logistic 2 w (n + 1) a < coupledDraw logistic 2 w (n + 1) b)
        (continued logistic (holding 2 1 (n + 1)) (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => coupledDraw logistic 2 w (n + 1) a < coupledDraw logistic 2 w (n + 1) b) x →
      ∃ t, t ≤ n + 1 ∧ (web (onSource x)).Broken t .dweller .source) ∧
    (n + 3 < w →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => coupledDraw logistic 2 w (n + 1) a < coupledDraw logistic 2 w (n + 1) b)
        (continued logistic (holdingTo 2 2 2 (n + 1)) (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => coupledDraw logistic 2 w (n + 1) a < coupledDraw logistic 2 w (n + 1) b) x →
      ∀ t, t ≤ n + 2 → (web (onSource x)).need t .dweller .source ≤
        (web (onSource x)).level t .source) :=
  have draws : ∀ a, drawnOver logistic a (n + 1 + 1) ≤ coupledDraw logistic 2 w (n + 1) a :=
    fun _ => Nat.le_add_right _ _
  have bounded : ∀ a, OpenCourse logistic 2 2 a → Keeps 2 (n + 1) a →
      coupledDraw logistic 2 w (n + 1) a ≤ drawnOver logistic a (n + 1 + 1) + w :=
    fun _ _ keeps => Nat.le_of_eq (coupledDraw_of_keeps keeps)
  have coupled : ∀ a, OpenCourse logistic 2 2 a → Keeps 2 (n + 1) a →
      drawnOver logistic a (n + 1 + 1) + w ≤ coupledDraw logistic 2 w (n + 1) a :=
    fun _ _ keeps => Nat.le_of_eq (coupledDraw_of_keeps keeps).symm
  have uncoupled : ∀ a t, OpenCourse logistic 2 2 a → t ≤ n + 1 + 1 → a t < 2 →
      coupledDraw logistic 2 w (n + 1) a ≤ drawnOver logistic a (n + 1 + 1) :=
    fun _ _ _ le below => Nat.le_of_eq (coupledDraw_of_below le below)
  ⟨fun short =>
    have below : w + 0 * (n + 1) < 1 * (n + 1) + 2 := by
      rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; exact short
    ⟨continued_breaking_frontier (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1)
      (y := 1) (q := 0) (r := 1) draws bounded uncoupled logistic_le logistic_above below rfl
      (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_refl 2) (Nat.succ_pos n),
    fun x front =>
      Web.frontier_breaks_below (W := web (onSource x)) (c := Place.source)
        (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1) (w := w)
        (worth := coupledDraw logistic 2 w (n + 1)) (y := 1) (q := 0) (r := 1) (e := 0)
        (fun _ _ less => less) draws bounded logistic_above below rfl (Nat.le_succ 1)
        (Nat.zero_le 1) (Nat.le_succ 2) (Nat.le_refl 2) (Nat.succ_pos n) front
        (fun _ => trivial) (fun _ => rfl) (Nat.le_refl 2)⟩,
   fun beyond' =>
    have beyond : 1 * (n + 1) + 2 < w + 0 * (n + 1) := by
      rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; exact beyond'
    ⟨continued_kept_frontier (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1)
      (y := 2) (q := 0) (r := 1) coupled bounded uncoupled logistic_le logistic_above beyond rfl
      (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2)
      (Nat.le_add_right 2 2) (Nat.succ_pos n),
    fun x front =>
      Web.frontier_keeps_above (W := web (onSource x)) (c := Place.source)
        (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1) (w := w)
        (worth := coupledDraw logistic 2 w (n + 1)) (y := 2) (q := 0) (r := 1) (e := 2)
        (fun _ _ less => less) coupled uncoupled logistic_le
        (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) beyond) rfl (Nat.le_refl 2)
        (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2)
        (Nat.le_add_right 2 2) (Nat.succ_pos n) front (fun _ => rfl)⟩⟩

/-- Under the logistic law a level at most two with what is given there is at most two. -/
theorem logistic_within : ∀ z, z ≤ 2 → z + logistic z ≤ 2
  | 0, _ => Nat.zero_le 2
  | 1, _ => Nat.le_refl 2
  | 2, _ => Nat.le_refl 2
  | z + 3, le => absurd le (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2)
      (Nat.le_add_left 3 z)))

/-- Every course open from two under the logistic law stands at two or below. -/
theorem logistic_open_le {k : Nat} {x : Nat → Nat} (opens : OpenCourse logistic k 2 x) :
    ∀ t, x t ≤ 2
  | 0 => Nat.le_of_eq opens.1
  | t + 1 => Nat.le_trans (opens.2 t).1 (logistic_within _ (logistic_open_le opens t))

/-- **The logistic witness at any worth: drawn down, and regrown at the end.** From a source at two,
the level the dweller needs, under the logistic law with capacity two: at every worth `v` of at least
one for each unit the source is left with after `n + 2` steps, the course holding the source at one
through the horizon and regrowing it to two at the last step, drawing nothing after, is an optimum of
the order by what the taker draws with `v` for each unit left (`regrowing_frontier`); at every worth
above one, the optima of that order are exactly the open courses standing at one through the horizon
and at two after it (`frontier_valued_iff`), and every optimum of that order breaks the dweller at the first step, leaves it unmet through
the horizon and stands at two, the dweller's need, after its last step
(`Web.frontier_rebuilt_valued`); and with a coupling `w` of the dweller below `n + 1`, every optimum
of the order by what the taker draws with `w` where the dweller stays met and `v` for each unit left
breaks the dweller within the horizon, whatever `v` (`Web.frontier_breaks_valued`). -/
theorem logistic_valued (n v w : Nat) (pos : 0 < v) :
    Frontier (OpenCourse logistic 2 2) (byDrawnLeftAt logistic v (n + 1))
        (continued logistic (holdingTo 2 1 2 (n + 1)) (n + 1)) ∧
      (1 < v → ∀ x, (Frontier (OpenCourse logistic 2 2) (byDrawnLeftAt logistic v (n + 1)) x ↔
        OpenCourse logistic 2 2 x ∧ (∀ t, t < n + 1 → logistic (x (t + 1)) = 1) ∧
          x (n + 1 + 1) = 1 + 1)) ∧
      (1 < v → ∀ x, Frontier (OpenCourse logistic 2 2) (byDrawnLeftAt logistic v (n + 1)) x →
        (web (onSource x)).Broken 0 .dweller .source ∧
        (∀ t, t < n + 1 → (web (onSource x)).level (t + 1) .source < 2) ∧
        (web (onSource x)).level (n + 1 + 1) .source = 2) ∧
      (w < n + 1 → ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => coupledDraw logistic 2 w (n + 1) a + v * a (n + 1 + 1) <
          coupledDraw logistic 2 w (n + 1) b + v * b (n + 1 + 1)) x →
        ∃ t, t ≤ n + 1 ∧ (web (onSource x)).Broken t .dweller .source) :=
  have bounded : ∀ a, OpenCourse logistic 2 2 a → a (n + 1 + 1) ≤ 1 + 1 :=
    fun _ opens => logistic_open_le opens _
  ⟨regrowing_frontier (R := logistic) (k := 2) (s := 2) (y := 1) (r := 1) (n := n + 1) logistic_le
      pos bounded rfl (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 1) (Nat.succ_pos n),
   fun more _ => frontier_valued_iff (R := logistic) (k := 2) (s := 2) (y := 1) (r := 1) (n := n + 1)
     logistic_le more bounded rfl (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 1) (Nat.succ_pos n),
   fun more x front => Web.frontier_rebuilt_valued (W := web (onSource x)) (c := Place.source)
     (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (y := 1) (r := 1) (m := 2)
     (n := n + 1) logistic_le more (fun _ _ less => less) bounded rfl (Nat.le_succ 1)
     (Nat.le_succ 2) (Nat.le_succ 1) (Nat.succ_pos n) front logistic_greatest trivial rfl
     (Nat.le_refl 2),
   fun short x front =>
    have below : w + 0 * (n + 1) < 1 * (n + 1) := by
      rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; exact short
    Web.frontier_breaks_valued (W := web (onSource x)) (c := Place.source)
      (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (y := 1) (r := 1) (q := 0)
      (m := 2) (n := n + 1) (w := w)
      (worth := fun a => coupledDraw logistic 2 w (n + 1) a + v * a (n + 1 + 1))
      (fun _ _ less => less) pos
      (fun _ => Nat.add_le_add_right (Nat.le_add_right _ _) _)
      (fun _ _ keeps => Nat.le_of_eq (by
        show coupledDraw logistic 2 w (n + 1) _ + _ = _
        rw [coupledDraw_of_keeps keeps, Nat.add_right_comm]))
      logistic_le logistic_above below bounded rfl (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 1)
      (Nat.succ_pos n) front (fun _ => trivial) (fun _ => rfl) (Nat.le_refl 2)⟩

end Holding

end Optimum

/-! ## A coupling added for each step a dependence is kept

Above, a coupling of keeping a need through the whole horizon must exceed what keeping forgoes,
which grows with the horizon where the need lies above every level of greatest renewal. Here the
worth adds `c` for each step a course stays at the need from the start. A course met through `j`
steps of the horizon draws, with `r` for each of them, at most the start with what is given there,
`r` a step and `q` for each of them: each met step forgoes at least `r - q`. So every optimum keeps
the need through every horizon where `c` covers the renewal forgone a step, `r ≤ q + c`, and
exceeds the end the keeping course can reach, at least the need; where `c` with the end the
capacity reaches is below the need, every optimum falls below it within the horizon, and where `c`
also exceeds the renewal forgone a step it falls at the horizon's last step alone, drawing the need
itself there: the end does not reach back; and where `q + c < r` the coupling is at most `c` a step
and a long horizon outweighs it. Optima exist on both sides. Where the worth adds `c` for every step
the need is met, wherever, each met step still forgoes at least `r - q`, but a fall met again loses
the coupling only at the steps below, so every optimum keeps the need where `r + e < q + c + m` and
`e < c`, a strict threshold above the count from the start. -/

namespace Optimum

variable {R : Nat → Nat} {k q r s y m n c : Nat}

/-- What falls short of `r` from at most `q`, with `q`, is at least `r`. -/
theorem le_sub_add_of_le {g : Nat} (le : g ≤ q) : r ≤ r - g + q :=
  match Nat.le_total g r with
  | .inl within => Nat.le_trans (Nat.le_of_eq (Naturals.sub_add_cancel within).symm)
      (Nat.add_le_add_left le _)
  | .inr beyond => Nat.le_trans (Nat.le_trans beyond le) (Nat.le_add_left q _)

/-- The steps among the first `n` at which `p` holds, counted. -/
def countUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo p n + if p n then 1 else 0

/-- At most one is counted at a step. -/
theorem counted_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> decide

/-- At most every step is counted. -/
theorem countUpTo_le (p : Nat → Bool) : ∀ n, countUpTo p n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (countUpTo_le p n) (counted_le_one (p n))

/-- Every step is counted where `p` holds at every step. -/
theorem countUpTo_all {p : Nat → Bool} :
    ∀ {n : Nat}, (∀ t, t < n → p t = true) → countUpTo p n = n
  | 0, _ => rfl
  | n + 1, all => by
    show countUpTo p n + (if p n = true then 1 else 0) = n + 1
    rw [countUpTo_all fun t lt => all t (Nat.lt_succ_of_lt lt), if_pos (all n (Nat.lt_succ_self n))]

/-- A step at which `p` fails leaves the count below the steps. -/
theorem countUpTo_lt {p : Nat → Bool} {t : Nat} (fails : p t = false) :
    ∀ {n : Nat}, t < n → countUpTo p n < n
  | 0, lt => absurd lt (Nat.not_lt_zero t)
  | n + 1, lt => match Nat.lt_or_ge t n with
    | .inl before => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (counted_le_one _) _)
        (countUpTo_lt fails before)) (Nat.lt_succ_self n)
    | .inr after =>
      have none : (if p n = true then 1 else 0) = 0 := if_neg fun holds => Bool.noConfusion
        ((Eq.subst (motive := fun z => p z = false)
          (Nat.le_antisymm (Nat.le_of_lt_succ lt) after) fails).symm.trans holds)
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (congrArg (countUpTo p n + ·) none))
        (countUpTo_le p n)) (Nat.lt_succ_self n)

/-- The steps before `j` among the first `n`, `j ≤ n`, number `j`. -/
theorem countUpTo_below {j : Nat} : ∀ {n : Nat}, j ≤ n → countUpTo (fun t => decide (t < j)) n = j
  | 0, le => (Nat.le_antisymm le (Nat.zero_le j)).symm
  | n + 1, le => match le_succ_cases le with
    | .inl earlier => by
      show countUpTo (fun t => decide (t < j)) n + (if decide (n < j) = true then 1 else 0) = j
      rw [countUpTo_below earlier, if_neg fun holds =>
        Nat.lt_irrefl n (Nat.lt_of_lt_of_le (of_decide_eq_true holds) earlier)]
      exact Nat.add_zero j
    | .inr last => by
      show countUpTo (fun t => decide (t < j)) n + (if decide (n < j) = true then 1 else 0) = j
      rw [countUpTo_all fun t lt => decide_eq_true
          (Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_succ n) (Nat.le_of_eq last.symm))),
        if_pos (decide_eq_true (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_of_eq last.symm)))]
      exact last.symm

/-- One more step, counted where `b` holds: what is forgone there with `q` covers `r`. -/
theorem counted_step (b : Bool) {J S δ : Nat} (earlier : J * r ≤ S + J * q)
    (met : b = true → r ≤ δ + q) :
    (J + if b then 1 else 0) * r ≤ S + δ + (J + if b then 1 else 0) * q :=
  match b, met with
  | true, met => Nat.le_trans (Nat.le_of_eq (Nat.succ_mul J r))
      (Nat.le_trans (Nat.add_le_add earlier (met rfl))
        (Nat.le_of_eq ((Nat.add_add_add_comm S (J * q) δ q).trans
          (congrArg (S + δ + ·) (Nat.succ_mul J q).symm))))
  | false, _ => Nat.le_trans earlier (Nat.add_le_add_right (Nat.le_add_right S δ) _)

/-- **What counted steps forgo.** Where what is given at each counted step among the first `n` is at
most `q`, `r` for each counted step is at most everything given falls short of `r` across the `n`
steps, with `q` for each counted step: the steps may fall anywhere. -/
theorem shortfall_count_ge {g : Nat → Nat} (p : Nat → Bool) :
    ∀ {n : Nat}, (∀ t, t < n → p t = true → g t ≤ q) →
      countUpTo p n * r ≤ Amounts.whole.sum (fun t => r - g t) 0 n + countUpTo p n * q
  | 0, _ => Nat.le_of_eq ((Nat.zero_mul r).trans
      ((Nat.zero_add 0).symm.trans (congrArg (0 + ·) (Nat.zero_mul q).symm)))
  | n + 1, met => counted_step (p n) (S := Amounts.whole.sum (fun t => r - g t) 0 n)
      (δ := r - g (0 + n)) (shortfall_count_ge p fun t lt => met t (Nat.lt_succ_of_lt lt))
      fun holds => Eq.subst (motive := fun z => r ≤ r - g z + q) (Nat.zero_add n).symm
        (le_sub_add_of_le (met n (Nat.lt_succ_self n) holds))

/-- **What met steps forgo.** Where what is given at each of the first `j` of `n` steps is at most
`q`, `r` for each of those steps is at most everything given falls short of `r` across the `n`
steps, with `q` for each of those steps: the case of `shortfall_count_ge` counting the steps before
`j`. -/
theorem shortfall_ge {g : Nat → Nat} {n j : Nat} (le : j ≤ n) (met : ∀ t, t < j → g t ≤ q) :
    j * r ≤ Amounts.whole.sum (fun t => r - g t) 0 n + j * q :=
  Eq.subst (motive := fun z => z * r ≤ Amounts.whole.sum (fun t => r - g t) 0 n + z * q)
    (countUpTo_below le)
    (shortfall_count_ge (fun t => decide (t < j)) fun t _ holds => met t (of_decide_eq_true holds))

/-- **What a course met through `j` steps draws.** Where each step leaves at most the level with
what is given, `R` gives at most `r` at every level and at most `q` at every level at or above `m`,
and a course stands at `m` or above at every step to the `j`-th, `j ≤ n`: what it draws across
`n + 1` steps, with `r` for each of those `j` steps, is at most its start with what is given there,
`r` for each step after the first and `q` for each of those `j` steps. -/
theorem met_drawn_le (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) {x : Nat → Nat}
    (within : ∀ t, x (t + 1) ≤ x t + R (x t)) {j : Nat} (met : ∀ t, t ≤ j → m ≤ x t)
    (le : j ≤ n) : drawnOver R x (n + 1) + j * r ≤ x 0 + R (x 0) + r * n + j * q := by
  have whole : drawnOver R x (n + 1) + x (n + 1) +
      Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n = x 0 + R (x 0) + r * n :=
    drawn_add_shortfall_after (x := x) (g := fun t => R (x t)) within (fun t => renews (x t)) n
  have short : j * r ≤ Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n + j * q :=
    shortfall_ge (g := fun t => R (x (t + 1))) le fun t lt => above _ (met (t + 1) lt)
  calc drawnOver R x (n + 1) + j * r
      ≤ drawnOver R x (n + 1) + (Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n + j * q) :=
        Nat.add_le_add_left short _
    _ = drawnOver R x (n + 1) + Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n + j * q :=
        (Nat.add_assoc _ _ _).symm
    _ ≤ drawnOver R x (n + 1) + x (n + 1) +
          Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n + j * q :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _
    _ = x 0 + R (x 0) + r * n + j * q := by rw [whole]

/-- The course holding `y` at or above `m`, from a start at or above `m`, stands at `m` or above at
every step to the `n`-th, whatever its end. -/
theorem holdingTo_met {e : Nat} (meets : m ≤ s) (needs : m ≤ y) :
    ∀ t, t ≤ n → m ≤ holdingTo s y e n t
  | 0, _ => meets
  | _ + 1, le => Nat.le_trans needs (Nat.le_of_eq (holdingTo_before le).symm)

/-- What a step coupling adds over the renewal forgone, step by step. -/
theorem stepwise_arith {e j i : Nat} (rate : r ≤ q + c) (exceeds : e < c) :
    r * (j + i) + j * q + c * j + e < q * (j + i) + c * (j + i + 1) + j * r :=
  have key : r * i + e < q * i + c * i + c :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm r i))
        (Nat.le_trans (Nat.mul_le_mul_left i rate)
          (Nat.le_of_eq ((Nat.mul_add i q c).trans (by rw [Nat.mul_comm i q, Nat.mul_comm i c])))))
        e)
      (Nat.add_lt_add_left exceeds _)
  calc r * (j + i) + j * q + c * j + e
      = j * r + j * q + c * j + (r * i + e) := by
        rw [Nat.mul_add, Nat.mul_comm r j, Nat.add_right_comm (j * r) (r * i) (j * q),
          Nat.add_right_comm (j * r + j * q) (r * i) (c * j), Nat.add_assoc (j * r + j * q + c * j)]
    _ < j * r + j * q + c * j + (q * i + c * i + c) := Nat.add_lt_add_left key _
    _ = j * r + (q * j + (c * j + (q * i + (c * i + c)))) := by
        rw [Nat.mul_comm j q, Nat.add_assoc (j * r), Nat.add_assoc (j * r), Nat.add_assoc (q * i),
          Nat.add_assoc (q * j)]
    _ = j * r + (q * j + (q * i + (c * j + (c * i + c)))) := by
        rw [Nat.add_left_comm (c * j) (q * i)]
    _ = q * (j + i) + c * (j + i + 1) + j * r := by
        rw [Nat.mul_add q j i, Nat.mul_add c (j + i) 1, Nat.mul_add c j i, Nat.mul_one,
          Nat.add_comm _ (j * r), Nat.add_assoc (q * j), Nat.add_assoc (c * j)]

/-- Comparing a course met through `j` steps with a keeping course, under a step coupling. -/
theorem lt_of_stepwise {A D Da Wa S e j : Nat} (coupledAt : A ≤ D + c * j)
    (met : D + j * r ≤ S + r * n + j * q) (le : j ≤ n) (most : Da + e = S + q * n)
    (coupled : Da + c * (n + 1) ≤ Wa) (rate : r ≤ q + c) (exceeds : e < c) : A < Wa :=
  match le_dest le with
  | ⟨i, split⟩ => by
    subst split
    have less : A + j * r + e < Wa + j * r + e :=
      calc A + j * r + e ≤ D + c * j + j * r + e :=
            Nat.add_le_add_right (Nat.add_le_add_right coupledAt _) _
        _ = D + j * r + c * j + e := by rw [Nat.add_right_comm D (c * j) (j * r)]
        _ ≤ S + r * (j + i) + j * q + c * j + e :=
            Nat.add_le_add_right (Nat.add_le_add_right met _) _
        _ = S + (r * (j + i) + j * q + c * j + e) := by
            rw [Nat.add_assoc S, Nat.add_assoc S, Nat.add_assoc S]
        _ < S + (q * (j + i) + c * (j + i + 1) + j * r) :=
            Nat.add_lt_add_left (stepwise_arith rate exceeds) _
        _ = Da + e + c * (j + i + 1) + j * r := by
            rw [most, Nat.add_assoc S, Nat.add_assoc S]
        _ = Da + c * (j + i + 1) + j * r + e := by
            rw [Nat.add_right_comm Da e, Nat.add_right_comm (Da + c * (j + i + 1)) e]
        _ ≤ Wa + j * r + e := Nat.add_le_add_right (Nat.add_le_add_right coupled _) _
    exact Nat.lt_of_add_lt_add_right (Nat.lt_of_add_lt_add_right less)

/-- **A coupling a step covering the renewal forgone and exceeding the end keeps the need at every
horizon.** Where `R` gives at most `r` at every level, at most `q` at every level at or above `m`,
and `q` at some `y` within the start with what is given there, from a start meeting `m`, over a
horizon of at least two steps, with a capacity covering what the first step draws down to `y` and
`y` with `q` down to some `e` between `m` and `y`; for a worth adding at least `c` for each step to
what a keeping course draws, and at most `c` for each step met to what a course falling below `m`
within the horizon draws: where `r ≤ q + c` and `e < c`, every optimum, among the open courses, of
every order rising with the worth keeps its level at `m` or above through the horizon. -/
theorem frontier_keeps_stepwise {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {e : Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + c * (n + 1) ≤ worth a)
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + c * j)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + c) (exceeds : e < c)
    (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : Keeps m n x :=
  match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm meets) n with
  | .inl keeps => keeps
  | .inr ⟨j, le, met, lt⟩ => by
    have opens : OpenCourse R k s (continued R (holdingTo s y e n) n) :=
      continued_open (x := holdingTo s y e n) rfl
        (holdingTo_steps greatest reach settles drawsDown holds long)
    have most : drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + e = s + R s + q * n := by
      rw [continued_drawn]
      exact holdingTo_most greatest reach settles n
    have drawn := met_drawn_le renews above (fun t => (front.1.2 t).1) met le
    rw [front.1.1] at drawn
    exact absurd (rising x _ (lt_of_stepwise (coupledAt x j front.1 met lt le) drawn le most
      (coupled _ opens (continued_keeps (holdingTo_keeps meets (Nat.le_trans ends settles) ends)))
      rate exceeds)) (front.2 _ opens)

/-- **The optimum keeping the need under a step coupling.** Under the premises of
`frontier_keeps_stepwise` with the keeping course ending at `m`, for a worth adding exactly `c` for
each step to what a keeping course draws: the course holding `y` to the `n`-th step, at `m` after
the last and drawing nothing after it, is an optimum, among the open courses, of the order by the
worth. -/
theorem continued_stepwise_frontier {worth : (Nat → Nat) → Nat}
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + c * (n + 1) ≤ worth a)
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + c * (n + 1))
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + c * j)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + c) (exceeds : m < c)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b)
      (continued R (holdingTo s y m n) n) :=
  have optimum := continued_keeping_frontier above greatest needs meets reach drawsDown holds long
  have most : drawnOver R (continued R (holdingTo s y m n) n) (n + 1) + m = s + R s + q * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach needs n
  have least := coupled _ optimum.1.1 optimum.1.2
  ⟨optimum.1.1, fun b opens more => Nat.not_le_of_gt more
    (match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) opens.1.symm meets) n with
    | .inl keeps => Nat.le_trans (bounded b opens keeps) (Nat.le_trans (Nat.add_le_add_right
        (Nat.ge_of_not_lt (optimum.2 b ⟨opens, keeps⟩)) _) least)
    | .inr ⟨j, le, met, lt⟩ => by
      have drawn := met_drawn_le renews above (fun t => (opens.2 t).1) met le
      rw [opens.1] at drawn
      exact Nat.le_of_lt (lt_of_stepwise (coupledAt b j opens met lt le) drawn le most least rate
        exceeds))⟩

/-- **Below the need, the horizon's end breaks it.** Where `R` gives at most `q` at every level at
or above `m` and `q` at some `y` at or above `m` within the start with what is given there, from a
start meeting `m`, over a horizon of at least two steps, with a capacity covering what the first
step draws down to `y` and `y` with `q` down to some `e` at most `y`; for a worth adding at most `c`
for each step to what a keeping course draws, and at least `c` for each of the first `n` steps to
what a course meeting `m` at each of them draws: where `c + e < m`, no optimum, among the open
courses, of any order rising with the worth keeps its level at `m` or above through the horizon. -/
theorem frontier_breaks_at_end {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {e : Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + c * (n + 1))
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + c * n ≤ worth a)
    (above : ∀ z, m ≤ z → R z ≤ q) (short : c + e < m)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : ¬ Keeps m n x := by
  intro keeps
  have opens : OpenCourse R k s (continued R (holdingTo s y e n) n) :=
    continued_open (x := holdingTo s y e n) rfl
      (holdingTo_steps greatest reach settles drawsDown holds long)
  have most : drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + e = s + R s + q * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach settles n
  have least := coupledTo _ opens fun t le => Nat.le_trans (holdingTo_met meets needs t le)
    (Nat.le_of_eq (continued_le (Nat.le_succ_of_le le)).symm)
  have kept := keeping_drawn_le above (fun t => (front.1.2 t).1) keeps
  rw [front.1.1] at kept
  have less : worth x + m < worth (continued R (holdingTo s y e n) n) + m :=
    calc worth x + m ≤ drawnOver R x (n + 1) + c * (n + 1) + m :=
          Nat.add_le_add_right (bounded x front.1 keeps) m
      _ = drawnOver R x (n + 1) + m + c * (n + 1) := Nat.add_right_comm _ _ _
      _ ≤ s + R s + q * n + c * (n + 1) := Nat.add_le_add_right kept _
      _ = drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + c * n + (c + e) := by
          rw [← most, Nat.mul_succ c n,
            Nat.add_add_add_comm (drawnOver R (continued R (holdingTo s y e n) n) (n + 1)) e (c * n) c,
            Nat.add_comm e c]
      _ ≤ worth (continued R (holdingTo s y e n) n) + (c + e) := Nat.add_le_add_right least _
      _ < worth (continued R (holdingTo s y e n) n) + m := Nat.add_lt_add_left short _
  exact front.2 _ opens (rising x _ (Nat.lt_of_add_lt_add_right less))

/-- What a step coupling covering the renewal forgone adds, step by step. -/
theorem stepwise_arith_le {j i : Nat} (rate : r ≤ q + c) :
    r * (j + i) + j * q + c * j ≤ q * (j + i) + c * (j + i) + j * r :=
  have key : r * i ≤ q * i + c * i :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_comm r i))
      (Nat.le_trans (Nat.mul_le_mul_left i rate)
        (Nat.le_of_eq ((Nat.mul_add i q c).trans (by rw [Nat.mul_comm i q, Nat.mul_comm i c]))))
  calc r * (j + i) + j * q + c * j
      = j * r + j * q + c * j + r * i := by
        rw [Nat.mul_add, Nat.mul_comm r j, Nat.add_right_comm (j * r) (r * i) (j * q),
          Nat.add_right_comm (j * r + j * q) (r * i) (c * j)]
    _ ≤ j * r + j * q + c * j + (q * i + c * i) := Nat.add_le_add_left key _
    _ = j * r + (q * j + (c * j + (q * i + c * i))) := by
        rw [Nat.mul_comm j q, Nat.add_assoc (j * r), Nat.add_assoc (j * r), Nat.add_assoc (q * j)]
    _ = j * r + (q * j + (q * i + (c * j + c * i))) := by
        rw [Nat.add_left_comm (c * j) (q * i)]
    _ = q * (j + i) + c * (j + i) + j * r := by
        rw [Nat.mul_add q j i, Nat.mul_add c j i, Nat.add_comm _ (j * r), Nat.add_assoc (q * j)]

/-- Comparing a course met through `j` steps with one met through every step but the last and
ending at nothing, under a step coupling. -/
theorem le_of_stepwise_end {A D Da Wa S j : Nat} (coupledAt : A ≤ D + c * j)
    (met : D + j * r ≤ S + r * n + j * q) (le : j ≤ n) (most : Da = S + q * n)
    (coupledTo : Da + c * n ≤ Wa) (rate : r ≤ q + c) : A ≤ Wa :=
  match le_dest le with
  | ⟨i, split⟩ => by
    subst split
    have sum : A + j * r ≤ Wa + j * r :=
      calc A + j * r ≤ D + c * j + j * r := Nat.add_le_add_right coupledAt _
        _ = D + j * r + c * j := by rw [Nat.add_right_comm D (c * j) (j * r)]
        _ ≤ S + r * (j + i) + j * q + c * j := Nat.add_le_add_right met _
        _ = S + (r * (j + i) + j * q + c * j) := by rw [Nat.add_assoc S, Nat.add_assoc S]
        _ ≤ S + (q * (j + i) + c * (j + i) + j * r) := Nat.add_le_add_left (stepwise_arith_le rate) _
        _ = Da + c * (j + i) + j * r := by rw [most, Nat.add_assoc S, Nat.add_assoc S]
        _ ≤ Wa + j * r := Nat.add_le_add_right coupledTo _
    exact le_of_add_le_add_right _ sum

/-- **Between the renewal forgone and the need, the optimum keeps the need to the horizon's last step
and draws everything there.** Where `R` gives at most `r` at every level, at most `q` at every level
at or above `m`, and `q` at some `y` at or above `m` within the start with what is given there, from
a start meeting `m`, over a horizon of at least two steps, with a capacity covering what the first
step draws down to `y` and `y` with `q`; for a worth adding exactly `c` for each step a keeping
course or a course falling below `m` within the horizon stays met, and at least `c` for each of the
first `n` steps to a course meeting `m` at each of them: where `r ≤ q + c` and `c ≤ m`, the course
holding `y` to the `n`-th step, at nothing after the last and drawing nothing after it, is an
optimum, among the open courses, of the order by the worth. -/
theorem continued_ending_stepwise_frontier {worth : (Nat → Nat) → Nat}
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + c * (n + 1))
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + c * j)
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + c * n ≤ worth a)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + c) (low : c ≤ m)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b)
      (continued R (holdingTo s y 0 n) n) :=
  have opens : OpenCourse R k s (continued R (holdingTo s y 0 n) n) :=
    continued_open (x := holdingTo s y 0 n) rfl (holdingTo_steps greatest reach (Nat.zero_le y)
      drawsDown (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm)) long)
  have most : drawnOver R (continued R (holdingTo s y 0 n) n) (n + 1) = s + R s + q * n := by
    rw [continued_drawn]
    exact holdingTo_most greatest reach (Nat.zero_le y) n
  have least := coupledTo _ opens fun t le => Nat.le_trans (holdingTo_met meets needs t le)
    (Nat.le_of_eq (continued_le (Nat.le_succ_of_le le)).symm)
  ⟨opens, fun b openB more => Nat.not_le_of_gt more
    (match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) openB.1.symm meets) n with
    | .inl keeps => by
      have kept := keeping_drawn_le above (fun t => (openB.2 t).1) keeps
      rw [openB.1] at kept
      have sum : worth b + m ≤ worth (continued R (holdingTo s y 0 n) n) + m :=
        calc worth b + m ≤ drawnOver R b (n + 1) + c * (n + 1) + m :=
              Nat.add_le_add_right (bounded b openB keeps) m
          _ = drawnOver R b (n + 1) + m + c * (n + 1) := Nat.add_right_comm _ _ _
          _ ≤ s + R s + q * n + c * (n + 1) := Nat.add_le_add_right kept _
          _ = drawnOver R (continued R (holdingTo s y 0 n) n) (n + 1) + c * n + c := by
              rw [most, Nat.mul_succ c n, Nat.add_assoc (s + R s + q * n) (c * n) c]
          _ ≤ worth (continued R (holdingTo s y 0 n) n) + m := Nat.add_le_add least low
      exact le_of_add_le_add_right _ sum
    | .inr ⟨j, le, met, lt⟩ => by
      have drawn := met_drawn_le renews above (fun t => (openB.2 t).1) met le
      rw [openB.1] at drawn
      exact le_of_stepwise_end (coupledAt b j openB met lt le) drawn le most least rate)⟩

/-- What a step coupling above the renewal forgone adds over the steps before the last. -/
theorem stepwise_arith_lt {j i : Nat} (rate : r < q + c) :
    r * (j + 1 + i) + j * q + c * j < q * (j + 1 + i) + c * (j + 1 + i) + j * r :=
  calc r * (j + 1 + i) + j * q + c * j
      = r * (j + i) + j * q + c * j + r := by
        rw [Nat.add_right_comm j 1 i, Nat.mul_succ r (j + i),
          Nat.add_right_comm (r * (j + i)) r (j * q),
          Nat.add_right_comm (r * (j + i) + j * q) r (c * j)]
    _ < q * (j + i) + c * (j + i) + j * r + (q + c) :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (stepwise_arith_le (Nat.le_of_lt rate)) r)
          (Nat.add_lt_add_left rate _)
    _ = q * (j + 1 + i) + c * (j + 1 + i) + j * r := by
        rw [Nat.add_right_comm j 1 i, Nat.mul_succ q (j + i), Nat.mul_succ c (j + i),
          Nat.add_right_comm (q * (j + i) + c * (j + i)) (j * r) (q + c),
          Nat.add_add_add_comm (q * (j + i)) (c * (j + i)) q c]

/-- Comparing a course falling below the need before the horizon's last step with one met through
every step but the last and ending at nothing, under a step coupling above the renewal forgone. -/
theorem lt_of_stepwise_end {A D Da Wa S j : Nat} (coupledAt : A ≤ D + c * j)
    (met : D + j * r ≤ S + r * n + j * q) (before : j < n) (most : Da = S + q * n)
    (coupledTo : Da + c * n ≤ Wa) (rate : r < q + c) : A < Wa :=
  have succ : j + 1 ≤ n := before
  match le_dest succ with
  | ⟨i, split⟩ => by
    subst split
    have less : A + j * r < Wa + j * r :=
      calc A + j * r ≤ D + c * j + j * r := Nat.add_le_add_right coupledAt _
        _ = D + j * r + c * j := by rw [Nat.add_right_comm D (c * j) (j * r)]
        _ ≤ S + r * (j + 1 + i) + j * q + c * j := Nat.add_le_add_right met _
        _ = S + (r * (j + 1 + i) + j * q + c * j) := by rw [Nat.add_assoc S, Nat.add_assoc S]
        _ < S + (q * (j + 1 + i) + c * (j + 1 + i) + j * r) :=
            Nat.add_lt_add_left (stepwise_arith_lt rate) _
        _ = Da + c * (j + 1 + i) + j * r := by rw [most, Nat.add_assoc S, Nat.add_assoc S]
        _ ≤ Wa + j * r := Nat.add_le_add_right coupledTo _
    exact Nat.lt_of_add_lt_add_right less

/-- **A coupling a step above the renewal forgone keeps the need to the horizon's last step.** Where
`R` gives at most `r` at every level, at most `q` at every level at or above `m`, and `q` at some `y`
at or above `m` within the start with what is given there, from a start meeting `m`, over a horizon
of at least two steps, with a capacity covering what the first step draws down to `y` and `y` with
`q`; for a worth adding at most `c` for each step met to what a course falling below `m` within the
horizon draws, and at least `c` for each of the first `n` steps to what a course meeting `m` at each
of them draws: where `r < q + c`, every optimum, among the open courses, of every order rising with
the worth stands at `m` or above at every step to the `n`-th. -/
theorem frontier_met_before_end {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + c * j)
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + c * n ≤ worth a)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r < q + c)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : ∀ t, t ≤ n → m ≤ x t :=
  match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm meets) n with
  | .inl keeps => fun t le => keeps t (Nat.le_succ_of_le le)
  | .inr ⟨j, le, met, lt⟩ =>
    match Nat.lt_or_ge j n with
    | .inr ge => fun t within => met t (Nat.le_trans within ge)
    | .inl before => by
      have opens : OpenCourse R k s (continued R (holdingTo s y 0 n) n) :=
        continued_open (x := holdingTo s y 0 n) rfl (holdingTo_steps greatest reach (Nat.zero_le y)
          drawsDown (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm)) long)
      have most : drawnOver R (continued R (holdingTo s y 0 n) n) (n + 1) = s + R s + q * n := by
        rw [continued_drawn]
        exact holdingTo_most greatest reach (Nat.zero_le y) n
      have least := coupledTo _ opens fun t le => Nat.le_trans (holdingTo_met meets needs t le)
        (Nat.le_of_eq (continued_le (Nat.le_succ_of_le le)).symm)
      have drawn := met_drawn_le renews above (fun t => (front.1.2 t).1) met le
      rw [front.1.1] at drawn
      exact absurd (rising x _ (lt_of_stepwise_end (coupledAt x j front.1 met lt le) drawn before
        most least rate)) (front.2 _ opens)

/-- **An optimum falling below the need under a step coupling.** Where `R` gives at most `r` at every
level, at most `q` at every level at or above `m`, and `r` at some `y` within the start with what is
given there, from a start meeting `m`, over a horizon of at least two steps, with a capacity covering
what the first step draws down to `y` and `y` with `r`; for a worth at least what a course draws,
at most `c` more for each step a keeping course or a course falling below `m` within the horizon
stays met: where `q + c ≤ r` and `c ≤ m`, the course holding `y` to the `n`-th step, at nothing after
the last and drawing nothing after it, is an optimum, among the open courses, of the order by the
worth. -/
theorem continued_holding_stepwise_frontier {worth : (Nat → Nat) → Nat}
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + c * (n + 1))
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + c * j)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : q + c ≤ r) (low : c ≤ m)
    (greatest : R y = r) (meets : m ≤ s) (reach : y ≤ s + R s) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b) (continued R (holding s y n) n) :=
  have most : drawnOver R (continued R (holding s y n) n) (n + 1) = s + R s + r * n :=
    continued_drawn.trans (holding_most renews greatest reach n)
  have least : s + R s + r * n ≤ worth (continued R (holding s y n) n) :=
    Nat.le_trans (Nat.le_of_eq most.symm) (draws _)
  have per : q * n + c * n ≤ r * n :=
    Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_comm q, Nat.mul_comm c, ← Nat.mul_add,
      Nat.mul_comm])) (Nat.mul_le_mul_right n rate)
  ⟨continued_open (x := holding s y n) rfl (holdingTo_steps greatest reach (Nat.zero_le y)
      drawsDown (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm)) long),
   fun b opens more => Nat.not_le_of_gt more (Nat.le_trans (match keeps_or_falls
      (Eq.subst (motive := fun z => m ≤ z) opens.1.symm meets) n with
    | .inl keeps => by
      have kept := keeping_drawn_le above (fun t => (opens.2 t).1) keeps
      rw [opens.1] at kept
      have sum : worth b + m ≤ s + R s + r * n + m :=
        calc worth b + m ≤ drawnOver R b (n + 1) + c * (n + 1) + m :=
              Nat.add_le_add_right (bounded b opens keeps) m
          _ = drawnOver R b (n + 1) + m + c * (n + 1) := Nat.add_right_comm _ _ _
          _ ≤ s + R s + q * n + c * (n + 1) := Nat.add_le_add_right kept _
          _ = s + R s + (q * n + c * n) + c := by
              rw [Nat.mul_succ c n, ← Nat.add_assoc (s + R s + q * n) (c * n) c,
                Nat.add_assoc (s + R s) (q * n) (c * n)]
          _ ≤ s + R s + r * n + m := Nat.add_le_add (Nat.add_le_add_left per _) low
      exact le_of_add_le_add_right _ sum
    | .inr ⟨j, le, met, lt⟩ => by
      have drawn := met_drawn_le renews above (fun t => (opens.2 t).1) met le
      rw [opens.1] at drawn
      have perStep : j * q + c * j ≤ j * r :=
        Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_comm c j, ← Nat.mul_add]))
          (Nat.mul_le_mul_left j rate)
      have sum : worth b + j * r ≤ s + R s + r * n + j * r :=
        calc worth b + j * r ≤ drawnOver R b (n + 1) + c * j + j * r :=
              Nat.add_le_add_right (coupledAt b j opens met lt le) _
          _ = drawnOver R b (n + 1) + j * r + c * j := Nat.add_right_comm _ _ _
          _ ≤ s + R s + r * n + j * q + c * j := Nat.add_le_add_right drawn _
          _ = s + R s + r * n + (j * q + c * j) := Nat.add_assoc _ _ _
          _ ≤ s + R s + r * n + j * r := Nat.add_le_add_left perStep _
      exact le_of_add_le_add_right _ sum) least)⟩

/-- **A coupling a step below the renewal forgone is outweighed by a long horizon.** Where
`q + c < r`, every end `e` with `c + e < n + m` has `c (n + 1) + q n + e < r n + m`: a coupling of at
most `c` a step falls below what keeping forgoes. -/
theorem outweighed_stepwise {e : Nat} (less : q + c < r) (short : c + e < n + m) :
    c * (n + 1) + q * n + e < r * n + m :=
  have grows : q * n + c * n + n ≤ r * n :=
    Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_comm q, Nat.mul_comm c, ← Nat.mul_add,
      ← Nat.mul_succ, Nat.mul_comm]))
      (Nat.mul_le_mul_right n (Nat.succ_le_of_lt less))
  calc c * (n + 1) + q * n + e = q * n + c * n + (c + e) := by
        rw [Nat.mul_succ c n, Nat.add_comm (c * n + c) (q * n), Nat.add_assoc (q * n) (c * n + c) e,
          Nat.add_assoc (c * n) c e, ← Nat.add_assoc (q * n) (c * n) (c + e)]
    _ < q * n + c * n + (n + m) := Nat.add_lt_add_left short _
    _ = q * n + c * n + n + m := (Nat.add_assoc _ _ _).symm
    _ ≤ r * n + m := Nat.add_le_add_right grows m


/-! ### Steps met again after a fall -/

/-- The steps from the first to the `n`-th at which a course stands at `m` or above, counted,
wherever they fall. -/
def metCount (m : Nat) (x : Nat → Nat) (n : Nat) : Nat :=
  countUpTo (fun t => decide (m ≤ x (t + 1))) n

/-- A course standing at `m` or above at every step from the first to the `n`-th is met at each. -/
theorem metCount_of_met {x : Nat → Nat} {n : Nat} (met : ∀ t, 0 < t → t ≤ n → m ≤ x t) :
    metCount m x n = n :=
  countUpTo_all fun t lt => decide_eq_true (met (t + 1) (Nat.succ_pos t) lt)

/-- **What a course met at any steps draws and leaves.** Where each step leaves at most the level with
what is given, `R` gives at most `r` at every level and at most `q` at every level at or above `m`:
what a course draws across `n + 1` steps, with what it leaves and `r` for each step from the first
to the `n`-th at which it stands at `m` or above, is at most its start with what is given there,
`r` for each step after the first and `q` for each of those steps, wherever they fall. -/
theorem met_count_drawn_le (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) {x : Nat → Nat}
    (within : ∀ t, x (t + 1) ≤ x t + R (x t)) (n : Nat) :
    drawnOver R x (n + 1) + x (n + 1) + metCount m x n * r ≤
      x 0 + R (x 0) + r * n + metCount m x n * q :=
  have whole : drawnOver R x (n + 1) + x (n + 1) +
      Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n = x 0 + R (x 0) + r * n :=
    drawn_add_shortfall_after (x := x) (g := fun t => R (x t)) within (fun t => renews (x t)) n
  have short : metCount m x n * r ≤
      Amounts.whole.sum (fun t => r - R (x (t + 1))) 0 n + metCount m x n * q :=
    shortfall_count_ge (g := fun t => R (x (t + 1))) (fun t => decide (m ≤ x (t + 1)))
      fun _ _ holds => above _ (of_decide_eq_true holds)
  Nat.le_trans (Nat.add_le_add_left short _) (Nat.le_of_eq
    ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + metCount m x n * q) whole)))

/-- Comparing a course met at counted steps with a keeping course, under a coupling for every step
met: `J` steps met to the `n`-th, `M` after the last, leaving at least `l`. -/
theorem le_of_met_count {A D Da Wa S e J u M l d : Nat} (split : n = J + u)
    (coupledAt : A ≤ D + c * (J + M)) (drawn : D + l + J * r ≤ S + r * n + J * q)
    (most : Da + e = S + q * n) (coupled : Da + c * (n + 1) ≤ Wa)
    (key : r * u + (c * M + (d + e)) ≤ q * u + (c * u + c) + l) : A + d ≤ Wa := by
  subst split
  rw [Nat.mul_add c J M] at coupledAt
  rw [Nat.mul_add r J u, Nat.mul_comm J r, Nat.mul_comm J q] at drawn
  rw [Nat.mul_add q J u] at most
  rw [Nat.mul_add c (J + u) 1, Nat.mul_add c J u, Nat.mul_one] at coupled
  have short : D + l ≤ S + r * u + q * J := by
    rw [Nat.add_comm (r * J) (r * u), ← Nat.add_assoc S (r * u) (r * J),
      Nat.add_right_comm (S + r * u) (r * J) (q * J)] at drawn
    exact le_of_add_le_add_right _ drawn
  have kept : Da + (c * J + c * u + c) + (l + e) =
      S + q * J + c * J + (q * u + (c * u + c) + l) :=
    calc Da + (c * J + c * u + c) + (l + e) = Da + e + (c * J + c * u + c) + l := by
          rw [Nat.add_comm l e, ← Nat.add_assoc (Da + (c * J + c * u + c)) e l,
            Nat.add_right_comm Da (c * J + c * u + c) e]
      _ = S + (q * J + q * u) + (c * J + c * u + c) + l := by rw [most]
      _ = S + q * J + c * J + (q * u + (c * u + c) + l) := by
          rw [← Nat.add_assoc S (q * J) (q * u), Nat.add_assoc (c * J) (c * u) c,
            Nat.add_add_add_comm (S + q * J) (q * u) (c * J) (c * u + c),
            Nat.add_assoc (S + q * J + c * J) (q * u + (c * u + c)) l]
  apply le_of_add_le_add_right (l + e)
  calc A + d + (l + e) ≤ D + (c * J + c * M) + d + (l + e) :=
        Nat.add_le_add_right (Nat.add_le_add_right coupledAt d) _
    _ = D + l + (c * J + c * M + (d + e)) := by
        rw [Nat.add_add_add_comm (D + (c * J + c * M)) d l e, Nat.add_right_comm D (c * J + c * M) l,
          Nat.add_assoc (D + l) (c * J + c * M) (d + e)]
    _ ≤ S + r * u + q * J + (c * J + c * M + (d + e)) := Nat.add_le_add_right short _
    _ = S + q * J + c * J + (r * u + (c * M + (d + e))) := by
        rw [Nat.add_right_comm S (r * u) (q * J), Nat.add_assoc (c * J) (c * M) (d + e),
          Nat.add_add_add_comm (S + q * J) (r * u) (c * J) (c * M + (d + e))]
    _ ≤ S + q * J + c * J + (q * u + (c * u + c) + l) := Nat.add_le_add_left key _
    _ = Da + (c * J + c * u + c) + (l + e) := kept.symm
    _ ≤ Wa + (l + e) := Nat.add_le_add_right coupled _

/-- What `r` gives over `v` steps is at most what `q` and `c` give, where `r ≤ q + c`. -/
theorem mul_le_of_rate (rate : r ≤ q + c) (v : Nat) : r * v ≤ q * v + c * v :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_comm r v)) (Nat.le_trans (Nat.mul_le_mul_left v rate)
    (Nat.le_of_eq ((Nat.mul_add v q c).trans (by rw [Nat.mul_comm v q, Nat.mul_comm v c]))))

/-- The renewal forgone at steps met short of the horizon, against a fall that is met again at its
end. -/
theorem met_key_end {v e d : Nat} (rate : r ≤ q + c) (atEnd : r + e + d ≤ q + c + m) :
    r * (v + 1) + (c * 1 + (d + e)) ≤ q * (v + 1) + (c * (v + 1) + c) + m :=
  have hv : r * v ≤ q * v + c * v := mul_le_of_rate rate v
  calc r * (v + 1) + (c * 1 + (d + e)) = r * v + (r + e + d) + c := by
        rw [Nat.mul_add r v 1, Nat.mul_one r, Nat.mul_one c, Nat.add_assoc (r * v) r (c + (d + e)),
          Nat.add_assoc (r * v) (r + e + d) c, Nat.add_comm d e, Nat.add_comm c (e + d),
          ← Nat.add_assoc r (e + d) c, ← Nat.add_assoc r e d]
    _ ≤ q * v + c * v + (q + c + m) + c := Nat.add_le_add_right (Nat.add_le_add hv atEnd) c
    _ = q * (v + 1) + (c * (v + 1) + c) + m := by
        rw [Nat.mul_add q v 1, Nat.mul_one q, Nat.mul_add c v 1, Nat.mul_one c,
          Nat.add_assoc (q * v + c * v) (q + c + m) c, Nat.add_right_comm (q + c) m c,
          Nat.add_assoc q c c, Nat.add_assoc (c * v) c c, Nat.add_add_add_comm (q * v) q (c * v) (c + c),
          Nat.add_assoc (q * v + c * v) (q + (c + c)) m]

/-- The renewal forgone at steps met short of the horizon, against a course below the need at its
end. -/
theorem met_key_drop {u e d : Nat} (rate : r ≤ q + c) (drop : e + d ≤ c) :
    r * u + (c * 0 + (d + e)) ≤ q * u + (c * u + c) + 0 :=
  have hu : r * u ≤ q * u + c * u := mul_le_of_rate rate u
  calc r * u + (c * 0 + (d + e)) = r * u + (e + d) := by
        rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm d e]
    _ ≤ q * u + c * u + c := Nat.add_le_add hu drop
    _ = q * u + (c * u + c) + 0 := by rw [Nat.add_zero, Nat.add_assoc]

/-- **A course falling below the need is worth no more than one keeping it, wherever it is met
again.** Where `R` gives at most `r` at every level and at most `q` at every level at or above `m`,
for a worth at most what a course draws with `c` for each step from the first to the horizon's last
at which it stands at `m` or above, and a keeping course drawing with what it leaves `e` the start
with what is given there and `q` for each step after, worth at least what it draws with `c` for each
step: an open course below `m` at some step from the first to the last is worth at most the keeping
course, less `d`, where `r ≤ q + c`, `r + e + d ≤ q + c + m` and `e + d ≤ c`. -/
theorem falls_met_le {worth : (Nat → Nat) → Nat} {e d : Nat} {x K : Nat → Nat}
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (opens : OpenCourse R k s x)
    (counted : worth x ≤ drawnOver R x (n + 1) + c * metCount m x (n + 1))
    (most : drawnOver R K (n + 1) + e = s + R s + q * n)
    (coupled : drawnOver R K (n + 1) + c * (n + 1) ≤ worth K)
    (rate : r ≤ q + c) (atEnd : r + e + d ≤ q + c + m) (drop : e + d ≤ c)
    {t : Nat} (le : t ≤ n) (below : x (t + 1) < m) : worth x + d ≤ worth K := by
  have drawn : drawnOver R x (n + 1) + x (n + 1) + metCount m x n * r ≤
      s + R s + r * n + metCount m x n * q :=
    Eq.subst (motive := fun z => drawnOver R x (n + 1) + x (n + 1) + metCount m x n * r ≤
      z + R z + r * n + metCount m x n * q) opens.1
      (met_count_drawn_le renews above (fun t => (opens.2 t).1) n)
  have unmet : decide (m ≤ x (t + 1)) = false := decide_eq_false (Nat.not_le_of_gt below)
  cases holds : decide (m ≤ x (n + 1)) with
  | true =>
    have met : m ≤ x (n + 1) := of_decide_eq_true holds
    have count : metCount m x (n + 1) = metCount m x n + 1 := by
      show countUpTo (fun t => decide (m ≤ x (t + 1))) n +
        (if decide (m ≤ x (n + 1)) = true then 1 else 0) = _
      rw [holds]
      rfl
    have short : t < n := match Nat.lt_or_ge t n with
      | .inl lt => lt
      | .inr ge => absurd met (Nat.not_le_of_gt (Eq.subst (motive := fun z => x (z + 1) < m)
          (Nat.le_antisymm le ge) below))
    match le_dest (countUpTo_lt (p := fun t => decide (m ≤ x (t + 1))) unmet short) with
    | ⟨v, split⟩ =>
      exact le_of_met_count (J := metCount m x n) (u := v + 1) (M := 1) (l := m)
        (split.trans ((Nat.add_right_comm _ 1 v).trans (Nat.add_assoc _ v 1)))
        (Nat.le_trans counted (Nat.le_of_eq
          (congrArg (fun z => drawnOver R x (n + 1) + c * z) count)))
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left met _) _) drawn) most coupled
        (met_key_end rate atEnd)
  | false =>
    have count : metCount m x (n + 1) = metCount m x n + 0 := by
      show countUpTo (fun t => decide (m ≤ x (t + 1))) n +
        (if decide (m ≤ x (n + 1)) = true then 1 else 0) = _
      rw [holds]
      rfl
    match le_dest (countUpTo_le (fun t => decide (m ≤ x (t + 1))) n) with
    | ⟨u, split⟩ =>
      exact le_of_met_count (J := metCount m x n) (u := u) (M := 0) (l := 0) split
        (Nat.le_trans counted (Nat.le_of_eq
          (congrArg (fun z => drawnOver R x (n + 1) + c * z) count)))
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _) drawn) most
        coupled (met_key_drop rate drop)

/-- **A coupling for every step met keeps the need, wherever those steps fall.** Where `R` gives at
most `r` at every level, at most `q` at every level at or above `m`, and `q` at some `y` within the
start with what is given there, from a start meeting `m`, over a horizon of at least two steps, with
a capacity covering what the first step draws down to `y` and `y` with `q` down to some `e` between
`m` and `y`; for a worth adding at least `c` for each step to what a keeping course draws, and at
most `c` for each step at which a course stands at `m` or above, wherever: where
`r + e < q + c + m` and `e < c`, every optimum, among the open courses, of every order rising with
the worth keeps its level at `m` or above through the horizon. A fall met again forgoes `c` for each
step below and gains at most the renewal forgone there and the end's excess over the need, so the
threshold is above the one counting from the start, `r ≤ q + c` (`frontier_keeps_stepwise`). -/
theorem frontier_keeps_met {better : (Nat → Nat) → (Nat → Nat) → Prop}
    {worth : (Nat → Nat) → Nat} {e : Nat}
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + c * (n + 1) ≤ worth a)
    (counted : ∀ a, OpenCourse R k s a →
      worth a ≤ drawnOver R a (n + 1) + c * metCount m a (n + 1))
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (atEnd : r + e < q + c + m)
    (exceeds : e < c) (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s)
    (settles : e ≤ y) (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    {x : Nat → Nat} (front : Frontier (OpenCourse R k s) better x) : Keeps m n x :=
  match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm meets) n with
  | .inl keeps => keeps
  | .inr ⟨_, le, _, below⟩ =>
    have opens : OpenCourse R k s (continued R (holdingTo s y e n) n) :=
      continued_open (x := holdingTo s y e n) rfl
        (holdingTo_steps greatest reach settles drawsDown holds long)
    have most : drawnOver R (continued R (holdingTo s y e n) n) (n + 1) + e = s + R s + q * n :=
      (congrArg (· + e) continued_drawn).trans (holdingTo_most greatest reach settles n)
    have rate : r ≤ q + c := Nat.le_of_lt (le_of_add_le_add_right (m)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm r 1 m))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left ends r) atEnd)))
    absurd (rising x _ (falls_met_le (d := 1) renews above front.1 (counted x front.1) most
      (coupled _ opens (continued_keeps (holdingTo_keeps meets (Nat.le_trans ends settles) ends)))
      rate atEnd exceeds le below)) (front.2 _ opens)

/-- **The optimum keeping the need under a coupling for every step met.** Under the premises of
`frontier_keeps_met` with the keeping course ending at `m`, for a worth adding exactly `c` for each
step to what a keeping course draws, where `r ≤ q + c` and `m ≤ c`: the course holding `y` to the
`n`-th step, at `m` after the last and drawing nothing after it, is an optimum, among the open
courses, of the order by the worth. -/
theorem continued_met_frontier {worth : (Nat → Nat) → Nat}
    (coupled : ∀ a, OpenCourse R k s a → Keeps m n a → drawnOver R a (n + 1) + c * (n + 1) ≤ worth a)
    (bounded : ∀ a, OpenCourse R k s a → Keeps m n a → worth a ≤ drawnOver R a (n + 1) + c * (n + 1))
    (counted : ∀ a, OpenCourse R k s a →
      worth a ≤ drawnOver R a (n + 1) + c * metCount m a (n + 1))
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + c) (exceeds : m ≤ c)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ m + k) (long : 0 < n) :
    Frontier (OpenCourse R k s) (fun b a => worth a < worth b)
      (continued R (holdingTo s y m n) n) :=
  have optimum := continued_keeping_frontier above greatest needs meets reach drawsDown holds long
  have most : drawnOver R (continued R (holdingTo s y m n) n) (n + 1) + m = s + R s + q * n :=
    (congrArg (· + m) continued_drawn).trans (holdingTo_most greatest reach needs n)
  have least := coupled _ optimum.1.1 optimum.1.2
  have atEnd : r + m + 0 ≤ q + c + m := Nat.add_le_add_right rate m
  ⟨optimum.1.1, fun b opens more => Nat.not_le_of_gt more
    (match keeps_or_falls (Eq.subst (motive := fun z => m ≤ z) opens.1.symm meets) n with
    | .inl keeps => Nat.le_trans (bounded b opens keeps) (Nat.le_trans (Nat.add_le_add_right
        (Nat.ge_of_not_lt (optimum.2 b ⟨opens, keeps⟩)) _) least)
    | .inr ⟨_, le, _, below⟩ => falls_met_le (d := 0) renews above opens (counted b opens) most least
        rate atEnd exceeds le below)⟩

end Optimum

namespace Flow

open Optimum

variable {L : Flow F C} {W : Web F C} {c : C}

/-- **What a balanced course met through `j` steps takes.** Where what is given to a condition is a
law `R` of its level, at most `r` at every level and at most `q` at every level at or above `m`, and
the course of its levels stands at `m` or above at every step to the `j`-th, `j ≤ n`: what is taken
there across `n + 1` steps, with `r` for each of those `j` steps, is at most the starting level with
what is given there, `r` for each step after the first and `q` for each of those `j` steps. -/
theorem Balances.met_taken_le {R : Nat → Nat} {q r m n j : Nat} (balances : L.Balances W)
    (renewal : ∀ t, L.given t c = R (W.level t c)) (renews : ∀ z, R z ≤ r)
    (above : ∀ z, m ≤ z → R z ≤ q) (met : ∀ t, t ≤ j → m ≤ W.level t c) (le : j ≤ n) :
    Amounts.whole.sum (fun t => L.taken t c) 0 (n + 1) + j * r ≤
      W.level 0 c + R (W.level 0 c) + r * n + j * q :=
  Nat.le_trans (Nat.le_of_eq (congrArg (· + j * r) (sum_eq_of_eq fun t _ =>
      ((congrArg (fun z => W.level t c + z - W.level (t + 1) c) (renewal t)).symm.trans
        (balances.drawnAt_eq c t)).symm)))
    (met_drawn_le (x := fun t => W.level t c) renews above (fun t => Nat.le_trans (balances.within c t)
      (Nat.le_of_eq (congrArg (W.level t c + ·) (renewal t)))) met le)

end Flow

namespace Web

open Optimum

variable {W : Web F C} {c : C} {f : F} {R : Nat → Nat} {k q r s y m n e w : Nat}
  {better : (Nat → Nat) → (Nat → Nat) → Prop} {worth : (Nat → Nat) → Nat}

/-- **A coupling a step covering the renewal forgone and exceeding the end keeps a dependence at
every horizon.** Under the premises of `Optimum.frontier_keeps_stepwise`, with a formation's need on
the condition `m` at every step: every optimum, among the open courses, of every order rising with a
worth adding at least `w` for each step to what a keeping course draws and at most `w` for each step
met to what a course falling below the need draws meets the need at every step through the horizon,
where `r ≤ q + w` and `e < w`. -/
theorem frontier_keeps_stepwise
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      drawnOver R a (n + 1) + w * (n + 1) ≤ worth a)
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + w * j)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r ≤ q + w) (exceeds : e < w)
    (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (need : ∀ t, W.need t f c = m) :
    ∀ t, t ≤ n + 1 → W.need t f c ≤ W.level t c :=
  fun t le => Nat.le_trans (Nat.le_of_eq (need t))
    (Optimum.frontier_keeps_stepwise rising coupled coupledAt renews above rate exceeds greatest
      meets ends reach settles drawsDown holds long front t le)

/-- **Below the need, the horizon's end breaks a dependence.** Under the premises of
`Optimum.frontier_breaks_at_end`, with a formation depending on the condition at the need `m` at
every step, met at the start: every optimum, among the open courses, of every order rising with a
worth adding at most `w` for each step to what a keeping course draws and at least `w` for each of
the first `n` steps to a course meeting the need at each of them breaks the dependence at some step
to the `n`-th, where `w + e < m`. -/
theorem frontier_breaks_at_end
    (rising : ∀ a b, worth a < worth b → better b a)
    (bounded : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + w * (n + 1))
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + w * n ≤ worth a)
    (above : ∀ z, m ≤ z → R z ≤ q) (short : w + e < m)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s) (settles : e ≤ y)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) :
    ∃ t, t ≤ n ∧ W.Broken t f c :=
  match drops_of_not_keeps (Eq.subst (motive := fun z => m ≤ z) front.1.1.symm meets)
      (Optimum.frontier_breaks_at_end rising bounded coupledTo above short greatest needs meets
        reach settles drawsDown holds long front) with
  | ⟨t, le, met, lt⟩ => ⟨t, le, depends t, Nat.le_trans (Nat.le_of_eq (need t)) met,
      Nat.lt_of_lt_of_le lt (Nat.le_of_eq (need t).symm)⟩

/-- **A coupling a step above the renewal forgone keeps a dependence to the horizon's last step.**
Under the premises of `Optimum.frontier_met_before_end`, with a formation's need on the condition
`m` at every step: every optimum, among the open courses, of every order rising with a worth adding
at most `w` for each step met to what a course falling below the need draws and at least `w` for
each of the first `n` steps to a course meeting the need at each of them meets the need at every
step to the `n`-th, where `r < q + w`. -/
theorem frontier_met_before_end
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + w * j)
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + w * n ≤ worth a)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r < q + w)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (need : ∀ t, W.need t f c = m) :
    ∀ t, t ≤ n → W.need t f c ≤ W.level t c :=
  fun t le => Nat.le_trans (Nat.le_of_eq (need t))
    (Optimum.frontier_met_before_end rising coupledAt coupledTo renews above rate greatest needs
      meets reach drawsDown holds long front t le)

/-- **Between the renewal forgone and the need, the horizon's end breaks a dependence at its last
step alone.** Under the premises of `Web.frontier_met_before_end` and of `Web.frontier_breaks_at_end`
with the end at nothing, for a dependence at the need `m` at every step: every optimum, among the
open courses, of every order rising with a worth adding at most `w` for each step met to what a
course falling below the need or keeping it draws and at least `w` for each of the first `n` steps
to a course meeting the need at each of them, where `r < q + w` and `w < m`, meets the need at every
step to the `n`-th and breaks the dependence at the `n`-th. -/
theorem frontier_breaks_last
    (rising : ∀ a b, worth a < worth b → better b a)
    (bounded : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + w * (n + 1))
    (coupledAt : ∀ a j, OpenCourse R k s a → (∀ t, t ≤ j → m ≤ a t) → a (j + 1) < m → j ≤ n →
      worth a ≤ drawnOver R a (n + 1) + w * j)
    (coupledTo : ∀ a, OpenCourse R k s a → (∀ t, t ≤ n → m ≤ a t) →
      drawnOver R a (n + 1) + w * n ≤ worth a)
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (rate : r < q + w) (short : w < m)
    (greatest : R y = q) (needs : m ≤ y) (meets : m ≤ s) (reach : y ≤ s + R s)
    (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) :
    (∀ t, t ≤ n → W.need t f c ≤ W.level t c) ∧ W.Broken n f c :=
  have met := Web.frontier_met_before_end rising coupledAt coupledTo renews above rate greatest
    needs meets reach drawsDown holds long front need
  match Web.frontier_breaks_at_end (e := 0) rising bounded coupledTo above short greatest needs
      meets reach (Nat.zero_le y) drawsDown (Nat.le_trans holds (Nat.le_of_eq (Nat.zero_add k).symm))
      long front depends need with
  | ⟨t, le, broken⟩ =>
    match Nat.lt_or_ge t n with
    | .inl before => (Nat.lt_irrefl (W.level (t + 1) c) (Nat.lt_of_lt_of_le broken.2.2
        (Nat.le_trans (Nat.le_of_eq ((need t).trans (need (t + 1)).symm)) (met (t + 1) before)))).elim
    | .inr ge => ⟨met, Nat.le_antisymm le ge ▸ broken⟩

/-- **A coupling a step below the renewal forgone breaks a dependence over a long horizon.** Under
the premises of `Web.frontier_breaks_below`, for a worth adding at most `w (n + 1)` to what a keeping
course draws, where `q + w < r` and `w + e < n + m`: every optimum breaks the dependence within the
horizon. -/
theorem frontier_breaks_stepwise_long
    (rising : ∀ a b, worth a < worth b → better b a)
    (draws : ∀ a, drawnOver R a (n + 1) ≤ worth a)
    (bounded : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      worth a ≤ drawnOver R a (n + 1) + w * (n + 1))
    (above : ∀ z, m ≤ z → R z ≤ q) (less : q + w < r) (short : w + e < n + m)
    (greatest : R y = r) (reach : y ≤ s + R s) (settles : e ≤ y) (drawsDown : s + R s ≤ y + k)
    (holds : y + r ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (depends : ∀ t, W.requires t f c) (need : ∀ t, W.need t f c = m) (start : m ≤ s) :
    ∃ t, t ≤ n ∧ W.Broken t f c :=
  Web.frontier_breaks_below rising draws bounded above (outweighed_stepwise less short) greatest
    reach settles drawsDown holds long front depends need start


/-- **A coupling for every step met keeps the dependence, wherever those steps fall.** Under the
premises of `Optimum.frontier_keeps_met`, with a formation's need on the condition `m` at every step:
every optimum, among the open courses, of every order rising with a worth adding at least `w` for each
step to what a course keeping the condition at `m` or above draws, and at most `w` for each step at
which a course stands at `m` or above, wherever, meets the need at every step through the horizon,
where `r + e < q + w + m` and `e < w`. -/
theorem frontier_met_kept
    (rising : ∀ a b, worth a < worth b → better b a)
    (coupled : ∀ a, OpenCourse R k s a → Optimum.Keeps m n a →
      drawnOver R a (n + 1) + w * (n + 1) ≤ worth a)
    (counted : ∀ a, OpenCourse R k s a →
      worth a ≤ drawnOver R a (n + 1) + w * Optimum.metCount m a (n + 1))
    (renews : ∀ z, R z ≤ r) (above : ∀ z, m ≤ z → R z ≤ q) (atEnd : r + e < q + w + m)
    (exceeds : e < w) (greatest : R y = q) (meets : m ≤ s) (ends : m ≤ e) (reach : y ≤ s + R s)
    (settles : e ≤ y) (drawsDown : s + R s ≤ y + k) (holds : y + q ≤ e + k) (long : 0 < n)
    (front : Frontier (OpenCourse R k s) better fun t => W.level t c)
    (need : ∀ t, W.need t f c = m) :
    ∀ t, t ≤ n + 1 → W.need t f c ≤ W.level t c :=
  fun t le => Nat.le_trans (Nat.le_of_eq (need t))
    (Optimum.frontier_keeps_met rising coupled counted renews above atEnd exceeds greatest meets ends
      reach settles drawsDown holds long front t le)

end Web

namespace Optimum

namespace Holding

open Diversion

/-- How many of the steps to the `T`-th a course stands at `m` or above from the start through. -/
def metRun (m : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => metRun m x t + metThrough m x (t + 1)

/-- A course standing at `m` or above at every step to the `T`-th is met for all `T` of them. -/
theorem metRun_of_met {m : Nat} {x : Nat → Nat} :
    ∀ {T : Nat}, (∀ t, t ≤ T → m ≤ x t) → metRun m x T = T
  | 0, _ => rfl
  | T + 1, met => show metRun m x T + metThrough m x (T + 1) = T + 1 from
      (congrArg (· + metThrough m x (T + 1))
        (metRun_of_met fun t le => met t (Nat.le_succ_of_le le))).trans
        (congrArg (T + ·) (metThrough_of_keeps met))

/-- A course met through `j` steps and below `m` at the next is met for `j` steps, whatever later. -/
theorem metRun_of_falls {m j : Nat} {x : Nat → Nat} (met : ∀ t, t ≤ j → m ≤ x t)
    (below : x (j + 1) < m) : ∀ i, metRun m x (j + i) = j
  | 0 => metRun_of_met met
  | i + 1 => show metRun m x (j + i) + metThrough m x (j + i + 1) = j from
      (congrArg (· + metThrough m x (j + i + 1)) (metRun_of_falls met below i)).trans
        (congrArg (j + ·) (metThrough_of_below (Nat.succ_le_succ (Nat.le_add_right j i)) below))

/-- A course met through `j` steps is met for at least `j` of any `j + i` steps. -/
theorem metRun_ge {m j : Nat} {x : Nat → Nat} (met : ∀ t, t ≤ j → m ≤ x t) :
    ∀ i, j ≤ metRun m x (j + i)
  | 0 => Nat.le_of_eq (metRun_of_met met).symm
  | i + 1 => Nat.le_trans (metRun_ge met i) (Nat.le_add_right _ _)

/-- What a course draws across `n + 1` steps under `R`, with `c` for each of them it stays at `m` or
above from the start through. -/
def stepwiseDraw (R : Nat → Nat) (m c n : Nat) (x : Nat → Nat) : Nat :=
  drawnOver R x (n + 1) + c * metRun m x (n + 1)

/-- A course keeping `m` through the horizon adds `c` for each of its steps. -/
theorem stepwiseDraw_of_keeps {R : Nat → Nat} {m c n : Nat} {x : Nat → Nat} (keeps : Keeps m n x) :
    stepwiseDraw R m c n x = drawnOver R x (n + 1) + c * (n + 1) :=
  congrArg (fun z => drawnOver R x (n + 1) + c * z) (metRun_of_met keeps)

/-- A course met through `j` steps of the horizon and below `m` at the next adds `c` for each of the
`j`. -/
theorem stepwiseDraw_of_falls {R : Nat → Nat} {m c n j : Nat} {x : Nat → Nat}
    (met : ∀ t, t ≤ j → m ≤ x t) (below : x (j + 1) < m) (le : j ≤ n) :
    stepwiseDraw R m c n x = drawnOver R x (n + 1) + c * j :=
  match le_dest (Nat.le_succ_of_le le) with
  | ⟨i, split⟩ => congrArg (fun z => drawnOver R x (n + 1) + c * z)
      ((congrArg (metRun m x) split).trans (metRun_of_falls met below i))

/-- A course met through the first `n` steps adds at least `c` for each. -/
theorem stepwiseDraw_ge {R : Nat → Nat} {m c n : Nat} {x : Nat → Nat}
    (met : ∀ t, t ≤ n → m ≤ x t) : drawnOver R x (n + 1) + c * n ≤ stepwiseDraw R m c n x :=
  Nat.add_le_add_left (Nat.mul_le_mul_left c (metRun_ge met 1)) _

/-- **The logistic witness: a coupling a step.** From a source at two, the level the dweller needs,
under the logistic law with capacity two, under the order by what the taker draws with `c` added for
each step the source stays at two or above from the start through the horizon of `n + 2` steps:
where `3 ≤ c`, the course staying at two is an optimum and every optimum keeps the dweller met
through the horizon, whatever `n` (`continued_stepwise_frontier`, `Web.frontier_keeps_stepwise`);
where `2 ≤ c`, every optimum meets the dweller at every step but the horizon's last
(`Web.frontier_met_before_end`); where `1 ≤ c ≤ 2`, the course keeping the dweller met to the last
step and drawing the source to nothing there is an optimum
(`continued_ending_stepwise_frontier`); where `c ≤ 1`, the course drawing the source to one and holding it there is an optimum and every
optimum breaks the dweller within the horizon (`continued_holding_stepwise_frontier`,
`Web.frontier_breaks_at_end`). A coupling of the whole keeping must exceed `n + 3`
(`logistic_coupled`). -/
theorem logistic_stepwise (n c : Nat) :
    (3 ≤ c →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b)
        (continued logistic (holdingTo 2 2 2 (n + 1)) (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b) x →
      ∀ t, t ≤ n + 2 → (web (onSource x)).need t .dweller .source ≤
        (web (onSource x)).level t .source) ∧
    (2 ≤ c → ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b) x →
      ∀ t, t ≤ n + 1 → (web (onSource x)).need t .dweller .source ≤
        (web (onSource x)).level t .source) ∧
    (1 ≤ c → c ≤ 2 →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b)
        (continued logistic (holdingTo 2 2 0 (n + 1)) (n + 1))) ∧
    (c ≤ 1 →
      Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b)
        (continued logistic (holding 2 1 (n + 1)) (n + 1)) ∧
      ∀ x, Frontier (OpenCourse logistic 2 2)
        (fun b a => stepwiseDraw logistic 2 c (n + 1) a < stepwiseDraw logistic 2 c (n + 1) b) x →
      ∃ t, t ≤ n + 1 ∧ (web (onSource x)).Broken t .dweller .source) :=
  have coupled : ∀ a, OpenCourse logistic 2 2 a → Keeps 2 (n + 1) a →
      drawnOver logistic a (n + 1 + 1) + c * (n + 1 + 1) ≤ stepwiseDraw logistic 2 c (n + 1) a :=
    fun _ _ keeps => Nat.le_of_eq (stepwiseDraw_of_keeps keeps).symm
  have bounded : ∀ a, OpenCourse logistic 2 2 a → Keeps 2 (n + 1) a →
      stepwiseDraw logistic 2 c (n + 1) a ≤ drawnOver logistic a (n + 1 + 1) + c * (n + 1 + 1) :=
    fun _ _ keeps => Nat.le_of_eq (stepwiseDraw_of_keeps keeps)
  have coupledAt : ∀ a j, OpenCourse logistic 2 2 a → (∀ t, t ≤ j → 2 ≤ a t) → a (j + 1) < 2 →
      j ≤ n + 1 → stepwiseDraw logistic 2 c (n + 1) a ≤ drawnOver logistic a (n + 1 + 1) + c * j :=
    fun _ _ _ met below le => Nat.le_of_eq (stepwiseDraw_of_falls met below le)
  ⟨fun three =>
    have rate : 1 ≤ 0 + c :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 2) three) (Nat.le_of_eq (Nat.zero_add c).symm)
    ⟨continued_stepwise_frontier (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1)
      (y := 2) (q := 0) (r := 1) coupled bounded coupledAt logistic_le logistic_above rate three rfl
      (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2) (Nat.le_add_right 2 2)
      (Nat.succ_pos n),
    fun x front =>
      Web.frontier_keeps_stepwise (W := web (onSource x)) (c := Place.source)
        (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1) (w := c)
        (worth := stepwiseDraw logistic 2 c (n + 1)) (y := 2) (q := 0) (r := 1) (e := 2)
        (fun _ _ less => less) coupled coupledAt logistic_le logistic_above rate three rfl
        (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2)
        (Nat.le_add_right 2 2) (Nat.succ_pos n) front (fun _ => rfl)⟩,
   fun two x front =>
    Web.frontier_met_before_end (W := web (onSource x)) (c := Place.source)
      (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1) (w := c)
      (worth := stepwiseDraw logistic 2 c (n + 1)) (y := 2) (q := 0) (r := 1)
      (fun _ _ less => less) coupledAt (fun _ _ met => stepwiseDraw_ge met) logistic_le
      logistic_above (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
        (Nat.le_trans two (Nat.le_of_eq (Nat.zero_add c).symm)))
      rfl (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2) (Nat.le_refl 2)
      (Nat.succ_pos n) front (fun _ => rfl),
   fun one two =>
    continued_ending_stepwise_frontier (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1)
      (y := 2) (q := 0) (r := 1) bounded coupledAt (fun _ _ met => stepwiseDraw_ge met) logistic_le
      logistic_above (Nat.le_trans one (Nat.le_of_eq (Nat.zero_add c).symm)) two rfl
      (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 2) (Nat.le_refl 2)
      (Nat.succ_pos n),
   fun one =>
    have rate : 0 + c ≤ 1 := Nat.le_trans (Nat.le_of_eq (Nat.zero_add c)) one
    ⟨continued_holding_stepwise_frontier (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1)
      (y := 1) (q := 0) (r := 1) (fun _ => Nat.le_add_right _ _) bounded coupledAt logistic_le
      logistic_above rate (Nat.le_trans one (Nat.le_succ 1)) rfl (Nat.le_refl 2) (Nat.le_succ 1)
      (Nat.le_succ 2) (Nat.le_refl 2) (Nat.succ_pos n),
    fun x front =>
      Web.frontier_breaks_at_end (W := web (onSource x)) (c := Place.source)
        (f := Formation.dweller) (R := logistic) (k := 2) (s := 2) (m := 2) (n := n + 1) (w := c)
        (worth := stepwiseDraw logistic 2 c (n + 1)) (y := 2) (q := 0) (e := 0)
        (fun _ _ less => less) bounded (fun _ _ met => stepwiseDraw_ge met) logistic_above
        (Nat.lt_succ_of_le one) rfl (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.zero_le 2)
        (Nat.le_add_right 2 2) (Nat.le_refl 2) (Nat.succ_pos n) front (fun _ => trivial)
        (fun _ => rfl)⟩⟩


/-- A burst: four units renewed at one, nothing at any other level. -/
def burst : Nat → Nat
  | 1 => 4
  | _ => 0

/-- The burst gives at most four. -/
theorem burst_le : ∀ z, burst z ≤ 4
  | 0 => Nat.zero_le 4
  | 1 => Nat.le_refl 4
  | _ + 2 => Nat.zero_le 4

/-- The burst gives nothing at two or above. -/
theorem burst_above : ∀ z, 2 ≤ z → burst z ≤ 0
  | 0, le => absurd le (by decide)
  | 1, le => absurd le (by decide)
  | _ + 2, _ => Nat.le_refl 0

/-- From two, the course falling to one at the first step and regrown to two at the next, standing
there after. -/
def fallOnce : Nat → Nat
  | 1 => 1
  | _ => 2

/-- The course falling once is open from two under the burst with capacity three. -/
theorem fallOnce_open : OpenCourse burst 3 2 fallOnce :=
  ⟨rfl, fun t => match t with
    | 0 => ⟨by decide, by decide⟩
    | 1 => ⟨by decide, by decide⟩
    | _ + 2 => ⟨Nat.le_refl 2, Nat.zero_le 3⟩⟩

/-- The course falling once draws four across every horizon of at least two steps. -/
theorem fallOnce_drawn : ∀ n, drawnOver burst fallOnce (n + 2) = 4
  | 0 => rfl
  | n + 1 => show drawnOver burst fallOnce (n + 2) + drawnAt fallOnce (fun t => burst (fallOnce t))
      (0 + (n + 2)) = 4 by rw [fallOnce_drawn n, Nat.zero_add]; rfl

/-- The course falling once is met at every step from the second on. -/
theorem fallOnce_met : ∀ n, metCount 2 fallOnce (n + 2) = n + 1
  | 0 => rfl
  | n + 1 => show metCount 2 fallOnce (n + 2) + (if decide (2 ≤ fallOnce (n + 2 + 1)) = true then 1
      else 0) = n + 2 by rw [fallOnce_met n]; rfl

/-- What a course draws across `n + 1` steps under `R`, with `c` for each step from the first to the
last at which it stands at `m` or above, wherever. -/
def metDraw (R : Nat → Nat) (m c n : Nat) (x : Nat → Nat) : Nat :=
  drawnOver R x (n + 1) + c * metCount m x (n + 1)

/-- A course keeping `m` through the horizon adds `c` for each of its steps. -/
theorem metDraw_of_keeps {R : Nat → Nat} {m c n : Nat} {x : Nat → Nat} (keeps : Keeps m n x) :
    metDraw R m c n x = drawnOver R x (n + 1) + c * (n + 1) :=
  congrArg (fun z => drawnOver R x (n + 1) + c * z)
    (metCount_of_met fun t _ le => keeps t le)

/-- **The burst witness: steps met again after a fall.** From a source at two, the level the dweller
needs, under a burst renewing four units at one and nothing elsewhere, with capacity three, and a
coupling of four a step, the renewal forgone a step at the need: under the order by what the taker
draws with four for each step the source stays at two or above from the start, every optimum keeps
the dweller met through the horizon of `n + 2` steps (`Web.frontier_keeps_stepwise`); under the order
adding four for every step the source stands at two or above, wherever, the course staying at two is
an optimum (`continued_met_frontier`) and so is the course falling to one at the first step and
regrown to two at the next, which breaks the dweller and meets it again; with five a step every
optimum of that order keeps the dweller met (`Web.frontier_met_kept`). -/
theorem burst_met (n : Nat) :
    (∀ x, Frontier (OpenCourse burst 3 2)
        (fun b a => stepwiseDraw burst 2 4 (n + 1) a < stepwiseDraw burst 2 4 (n + 1) b) x →
      ∀ t, t ≤ n + 2 → (web (onSource x)).need t .dweller .source ≤
        (web (onSource x)).level t .source) ∧
    Frontier (OpenCourse burst 3 2)
        (fun b a => metDraw burst 2 4 (n + 1) a < metDraw burst 2 4 (n + 1) b)
        (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) ∧
    Frontier (OpenCourse burst 3 2)
        (fun b a => metDraw burst 2 4 (n + 1) a < metDraw burst 2 4 (n + 1) b) fallOnce ∧
    (web (onSource fallOnce)).Broken 0 .dweller .source ∧
    (web (onSource fallOnce)).need 2 .dweller .source ≤ (web (onSource fallOnce)).level 2 .source ∧
    (∀ x, Frontier (OpenCourse burst 3 2)
        (fun b a => metDraw burst 2 5 (n + 1) a < metDraw burst 2 5 (n + 1) b) x →
      ∀ t, t ≤ n + 2 → (web (onSource x)).need t .dweller .source ≤
        (web (onSource x)).level t .source) :=
  have keepK : Keeps 2 (n + 1) (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) :=
    continued_keeps (holdingTo_keeps (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2))
  have optimum : Frontier (OpenCourse burst 3 2)
      (fun b a => metDraw burst 2 4 (n + 1) a < metDraw burst 2 4 (n + 1) b)
      (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) :=
    continued_met_frontier (R := burst) (k := 3) (s := 2) (m := 2) (n := n + 1) (y := 2) (q := 0)
      (r := 4) (c := 4) (fun _ _ keeps => Nat.le_of_eq (metDraw_of_keeps keeps).symm)
      (fun _ _ keeps => Nat.le_of_eq (metDraw_of_keeps keeps)) (fun _ _ => Nat.le_refl _) burst_le
      burst_above (Nat.le_refl 4) (by decide) rfl (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2)
      (Nat.le_add_right 2 3) (Nat.le_add_right 2 3) (Nat.succ_pos n)
  have twice : drawnOver burst (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) (n + 1 + 1) + 2 =
      0 + 2 :=
    (congrArg (· + 2) continued_drawn).trans
      ((holdingTo_most (R := burst) (r := 0) (s := 2) (y := 2) rfl (Nat.le_refl 2) (Nat.le_refl 2)
        (n + 1)).trans (congrArg (2 + burst 2 + ·) (Nat.zero_mul (n + 1))))
  have drawnK : drawnOver burst (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) (n + 1 + 1) = 0 :=
    add_right_cancel _ twice
  have alike : metDraw burst 2 4 (n + 1) (continued burst (holdingTo 2 2 2 (n + 1)) (n + 1)) =
      metDraw burst 2 4 (n + 1) fallOnce :=
    (metDraw_of_keeps keepK).trans (by
      show _ = drawnOver burst fallOnce (n + 2) + 4 * metCount 2 fallOnce (n + 2)
      rw [drawnK, fallOnce_drawn, fallOnce_met, Nat.zero_add, Nat.mul_succ 4 (n + 1), Nat.add_comm])
  have coupledS : ∀ a, OpenCourse burst 3 2 a → Keeps 2 (n + 1) a →
      drawnOver burst a (n + 1 + 1) + 4 * (n + 1 + 1) ≤ stepwiseDraw burst 2 4 (n + 1) a :=
    fun _ _ keeps => Nat.le_of_eq (stepwiseDraw_of_keeps keeps).symm
  have coupledAt : ∀ a j, OpenCourse burst 3 2 a → (∀ t, t ≤ j → 2 ≤ a t) → a (j + 1) < 2 →
      j ≤ n + 1 → stepwiseDraw burst 2 4 (n + 1) a ≤ drawnOver burst a (n + 1 + 1) + 4 * j :=
    fun _ _ _ met below le => Nat.le_of_eq (stepwiseDraw_of_falls met below le)
  ⟨fun x front =>
    Web.frontier_keeps_stepwise (W := web (onSource x)) (c := Place.source)
      (f := Formation.dweller) (R := burst) (k := 3) (s := 2) (m := 2) (n := n + 1) (w := 4)
      (worth := stepwiseDraw burst 2 4 (n + 1)) (y := 2) (q := 0) (r := 4) (e := 2)
      (fun _ _ less => less) coupledS coupledAt burst_le burst_above (Nat.le_refl 4) (by decide) rfl
      (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 3)
      (Nat.le_add_right 2 3) (Nat.succ_pos n) front (fun _ => rfl),
   optimum,
   ⟨fallOnce_open, fun b opens more => optimum.2 b opens (Nat.lt_of_le_of_lt (Nat.le_of_eq alike) more)⟩,
   ⟨trivial, Nat.le_refl 2, by decide⟩,
   Nat.le_refl 2,
   fun x front =>
    Web.frontier_met_kept (W := web (onSource x)) (c := Place.source)
      (f := Formation.dweller) (R := burst) (k := 3) (s := 2) (m := 2) (n := n + 1) (w := 5)
      (worth := metDraw burst 2 5 (n + 1)) (y := 2) (q := 0) (r := 4) (e := 2)
      (fun _ _ less => less) (fun _ _ keeps => Nat.le_of_eq (metDraw_of_keeps keeps).symm)
      (fun _ _ => Nat.le_refl _) burst_le burst_above (by decide) (by decide) rfl (Nat.le_refl 2)
      (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_add_right 2 3) (Nat.le_add_right 2 3)
      (Nat.succ_pos n) front (fun _ => rfl)⟩

end Holding

end Optimum

end Becoming
