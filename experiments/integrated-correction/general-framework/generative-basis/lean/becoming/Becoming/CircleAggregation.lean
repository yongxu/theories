import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Integers
import Becoming.Kernel.FiniteCounting

/-!
# Two parties, one place on a cycle (`Becoming.CircleAggregation`)

Two parties each name one of `n` places on a cycle (`0, …, n - 1`, with `0` after `n - 1`): a
heading, an hour, a season. A rule gives one place for every pair of named places. Chichilnisky
(1980) proved that no continuous rule on the circle treats the parties alike (anonymity) and keeps
what they agree on (unanimity). This module proves a finite, two-party analogue in the core, with
the walls and the escape around it. The continuous theorem is not proved here, and nothing is said
about more than two parties.

"Continuous" is read as one step. A rule is *near* (`NearGrid`) when moving one party one place
moves the outcome at most one place (`Near`). The grid of pairs is `0, …, N` in each argument; a
`NearRule` also reads place `N` as place `0` in either argument (`wrapFirst`, `wrapSecond`), so its
grid is the discrete torus.

* **Turns of a walk.** A walk on the cycle whose steps are near has turns (forward, backward), an
  integer in the core's difference pairs (`Becoming.Integers.Same`, `plus`, `swap`). Lifted to the
  line, it keeps the balance start + forward + `n·b` = place + backward + `n·a` (`turns_track`, the
  discrete lifting lemma). So a closed walk goes round a whole number of times
  (`closed_turns_whole`), and, when its first and last places are below `n`, a walk is closed
  exactly when it goes round a whole number of times (`closed_iff_turns_whole`). A closed walk with fewer steps than
  the cycle has places goes round zero times (`short_closed_turns_zero`). On at least three places
  a step back is the swapped turn (`move_reverse`); at two it is not (`move_reverse_fails_two`).
* **Flat cells and a potential, for any labels.** For arbitrary difference-pair edge labels
  on a rectangle, `green_identity` says bottom then right is alike left then top plus the sum
  of the cell turns. For edge labels `h`, `v` on the grid, valued in difference pairs, every cell
  is flat (`Flat`: right-then-up is alike up-then-right) exactly when the labels are the
  differences of a potential on the grid (`flat_iff_potential`); the lemma under the potential,
  `strip_same`, is the flat case of `green_identity` on a strip one column wide. Then, along
  any up-and-right lattice path inside the grid, the potential at the start plus the sum along the
  path is alike the potential at the end (`path_potential`), so two such paths with the same ends
  have alike sums (`path_independent`). The staircase sum is alike the row sum plus the column sum
  (`stair_same_row_then_column`), the case of `path_potential` at the staircase path. This
  discrete Stokes step is stated over labels, and other grids are its cases: a game of two
  choosers on `0, …, N` with natural payoffs whose unit gains are flat on every cell has an exact
  potential (`Equilibria.exact_of_flat`, through `flat_iff_potential`), and on a near grid into a
  cycle of at least three places the walk round the boundary is alike the sum of the cell turns
  (`GridSperner.boundary_cell_sum`, through `rectangle_turns`). The flat square's rim law is
  proved twice, neither proof calling the other: `flat_square_sides` here is
  `flat_rectangle_sides` on the square, and `GridFixedPoint.boundary_same_of_flat` goes through
  `path_potential`, which reaches `flat_rectangle_sides` through `strip_same`.
* **Turns add, without anonymity.** For a near rule on the torus whose cells are flat, the
  outcome's turns along the staircase are alike the first party's turns plus the second's
  (`stair_turns_same_row_add_column_of_flat`). Cells are flat on a cycle of at least five places
  (`cells_flat_of_five`: a cell is a closed walk of four steps), and on at least four when moving
  both parties one place also moves the outcome at most one place (`cells_flat_of_diagonal`).
* **Two flatness conditions.** The staircase reaches the walk of agreed outcomes (the diagonal)
  when each stair is flat against the diagonal step it spans (`StairFlat`;
  `stair_turns_same_diagonal_turns_of_stairFlat`). On at least four places this holds wherever the
  agreed outcomes form a near walk (`stairFlat_of_four`: a stair and its diagonal step close a
  triangle of three steps).
* **The obstruction.** With flat cells, under anonymity the staircase goes round an even number of
  times (`anonymous_stair_turns_even_of_flat`). Without flat cells, the anonymous `fourRule` has a
  staircase whose turns are `(4, 0)`, once round (`four_stair_turns_once`); that this is not of the
  even form is argued by hand, not stated. With flat stairs, so does the walk of agreed outcomes
  (`anonymous_diagonal_turns_even_of_flat`), and it therefore goes round no odd number of times
  (`anonymous_diagonal_not_odd_of_flat`, ending in the kernel's parity atom
  `Kernel.FiniteCounting.two_ne_odd`). Under unanimity on at least two places the agreed outcomes
  go round exactly once (`unanimous_diagonal_turns_once`), the odd case. Hence, on at least two
  places, no near rule whose cells and stairs are flat is both anonymous and unanimous
  (`no_anonymous_unanimous_of_flat_and_stair`). Its cases: on at least four places with flat cells
  (`no_anonymous_unanimous_of_flat`), on at least five places for every near rule
  (`no_anonymous_unanimous_near_rule`), and on at least four places with diagonal nearness
  (`no_anonymous_unanimous_near_rule_of_diagonal`).
* **Walls.** Each premise of the two-condition law is needed (`flat_and_stair_each_needed`). At
  four places an anonymous, unanimous near rule has flat stairs and an unflat cell
  (`four_places_admit`, the frozen table), so the five places of `no_anonymous_unanimous_near_rule`
  (one more than the four steps round a cell) cannot be lowered. At three places one has flat cells and an unflat stair (`three_places_admit_flat`), so
  flat cells alone do not suffice and the four places of `no_anonymous_unanimous_of_flat` cannot be
  lowered. At one place the fixed place has both flat, so the two places are needed. At three
  places every two places are near
  (`near_three`), so every symmetric, unanimous table is near even with diagonal moves; one such
  rule has an unflat cell (`three_places_admit_diagonal`), so the diagonal threshold of four is
  sharp. Exactly: an anonymous, unanimous near rule on the torus exists if and only if
  `1 ≤ n ≤ 4` (`anonymous_unanimous_near_exists_iff`), and one that is also near under diagonal
  moves if and only if `1 ≤ n ≤ 3` (`anonymous_unanimous_diagonal_near_exists_iff`). These use
  `NearGrid`'s `within`: with no place to name, no rule exists.
* **Each condition is needed** on at least five places (`each_condition_needed`). A chair (the
  first party decides) is near and unanimous. A fixed place is near and anonymous. Cutting the
  cycle open at one seam (dropping the wraps) admits an anonymous, unanimous, near rule, the lower
  of the two places (`cutGrid`). An anonymous, unanimous rule with the wraps exists, the lower of
  the two places with place `n` read as `0`; by the main theorem every such rule jumps, and this
  one is shown to jump at one profile.

Not claimed. "Near" is one-step graph continuity, and the threshold depends on it (five places for
one-party moves; at four places such rules exist). More than two parties are not covered. The join
with the kernel's `two_ne_odd` is thin, a parity atom; the substantive joins are the core's
difference-pair integers and the grid potential law. A fifth
escape, restricting the profiles or abstaining (the circular mean is continuous, anonymous and
unanimous off the antipodal pairs, where it has no answer), is a reading here, not a theorem. Prior
discrete analogues in the social-choice literature (the brief's critic named, from memory,
Baigent's proximity preservation and Baryshnikov's discrete account) were not checked, and no
novelty is claimed for the combinatorics.

Related, not joined by proof term: `PracticalPriorityIdentification.symmetric_assignment_not_unique`
(a swap-symmetric choice of one of two roles singles out none; Std periphery),
`Becoming.ArrowAggregation.arrow` with its walls, and `Gluing.Cycle.telescope` (the parity holonomy
of a cycle of constraints, a gluing obstruction rather than a turning number).

No premise beyond those stated; every declaration has an empty axiom report.
-/

namespace Becoming

namespace CircleAggregation

open Becoming.Integers (Same plus swap)

/-- Whether two difference pairs are alike is decided by one equation of naturals. Local to this
module, so importers do not acquire it; its home is `Becoming.Integers`, where `Same` is defined. -/
local instance decidableSame (x y : Nat × Nat) : Decidable (Same x y) :=
  inferInstanceAs (Decidable (x.1 + y.2 = y.1 + x.2))

/-! ## Places, steps and turns -/

/-- The place after `u` on a cycle of `n` places: `0` after `n - 1`, else `u + 1`. -/
def next (n u : Nat) : Nat := if u + 1 = n then 0 else u + 1

/-- `u` and `v` are at most one step apart on the cycle of `n` places. -/
def Near (n u v : Nat) : Prop := v = u ∨ v = next n u ∨ u = next n v

instance decidableNear (n u v : Nat) : Decidable (Near n u v) :=
  inferInstanceAs (Decidable (v = u ∨ v = next n u ∨ u = next n v))

/-- The turn of one step from `u` to `v`, as (forward, backward): `(0, 0)` for staying, `(1, 0)`
for a step to the next place, `(0, 1)` otherwise (a step back, when the two are near). -/
def move (n u v : Nat) : Nat × Nat :=
  if v = u then (0, 0) else if v = next n u then (1, 0) else (0, 1)

/-- The turns of the first `m` steps of a walk `w`. -/
def turns (n : Nat) (w : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => plus (turns n w m) (move n (w m) (w (m + 1)))

theorem next_last {n u : Nat} (last : u + 1 = n) : next n u = 0 := if_pos last

theorem next_succ {n u : Nat} (notLast : ¬ u + 1 = n) : next n u = u + 1 := if_neg notLast

theorem move_self (n u : Nat) : move n u u = (0, 0) := if_pos rfl

theorem move_forward {n u v : Nat} (moved : ¬ v = u) (ahead : v = next n u) :
    move n u v = (1, 0) :=
  (if_neg moved).trans (if_pos ahead)

theorem move_backward {n u v : Nat} (moved : ¬ v = u) (notAhead : ¬ v = next n u) :
    move n u v = (0, 1) :=
  (if_neg moved).trans (if_neg notAhead)

/-- Nearness is symmetric. -/
theorem Near.symm {n u v : Nat} (near : Near n u v) : Near n v u :=
  match (near : v = u ∨ v = next n u ∨ u = next n v) with
  | Or.inl same => Or.inl same.symm
  | Or.inr (Or.inl ahead) => Or.inr (Or.inr ahead)
  | Or.inr (Or.inr behind) => Or.inr (Or.inl behind)

theorem ne_add_two (u : Nat) : ¬ u = u + 1 + 1 := fun e =>
  Nat.lt_irrefl u (Nat.lt_of_lt_of_le (Nat.lt_succ_self u)
    (Nat.le_trans (Nat.le_succ (u + 1)) (Nat.le_of_eq e.symm)))

/-- On a cycle of at least two places, the place after `u` is not `u`. -/
theorem next_ne {n : Nat} (two : 2 ≤ n) (u : Nat) : ¬ next n u = u :=
  match Nat.decEq (u + 1) n with
  | isTrue last => fun same =>
      have zero : u = 0 := ((next_last last).symm.trans same).symm
      have one : n = 0 + 1 := last.symm.trans (congrArg (· + 1) zero)
      absurd (Nat.le_trans two (Nat.le_of_eq one)) (by decide)
  | isFalse notLast => fun same => Nat.succ_ne_self u ((next_succ notLast).symm.trans same)

/-- On a cycle of at least three places, two places are not each the place after the other. -/
theorem not_both_ahead {n u v : Nat} (three : 3 ≤ n) (ahead : v = next n u) :
    ¬ u = next n v :=
  match Nat.decEq (u + 1) n with
  | isTrue last => fun back =>
      have v0 : v = 0 := ahead.trans (next_last last)
      have notOne : ¬ 0 + 1 = n := fun e =>
        absurd (Nat.le_trans three (Nat.le_of_eq e.symm)) (by decide)
      have u1 : u = 0 + 1 := back.trans ((congrArg (next n) v0).trans (next_succ notOne))
      absurd (Nat.le_trans three (Nat.le_of_eq (last.symm.trans (congrArg (· + 1) u1))))
        (by decide)
  | isFalse notLast =>
      have v1 : v = u + 1 := ahead.trans (next_succ notLast)
      fun back => match Nat.decEq (u + 1 + 1) n with
        | isTrue last2 =>
          have u0 : u = 0 := back.trans ((congrArg (next n) v1).trans (next_last last2))
          absurd (Nat.le_trans three
              (Nat.le_of_eq (last2.symm.trans (congrArg (· + 1 + 1) u0)))) (by decide)
        | isFalse notLast2 =>
          ne_add_two u (back.trans ((congrArg (next n) v1).trans (next_succ notLast2)))

/-- **A step back is the swapped turn.** On a cycle of at least three places, the turn of a near
step taken backwards is the swap of its turn. At two places it fails (`move_reverse_fails_two`). -/
theorem move_reverse {n u v : Nat} (three : 3 ≤ n) (near : Near n u v) :
    move n v u = swap (move n u v) :=
  match Nat.decEq v u with
  | isTrue same => by
      subst same
      exact (move_self n _).trans (congrArg swap (move_self n _)).symm
  | isFalse moved =>
    have moved' : ¬ u = v := fun e => moved e.symm
    match Nat.decEq v (next n u) with
    | isTrue ahead =>
        (move_backward moved' (not_both_ahead three ahead)).trans
          (congrArg swap (move_forward moved ahead)).symm
    | isFalse notAhead =>
        have behind : u = next n v :=
          match (near : v = u ∨ v = next n u ∨ u = next n v) with
          | Or.inl e => absurd e moved
          | Or.inr (Or.inl e) => absurd e notAhead
          | Or.inr (Or.inr e) => e
        (move_forward moved' behind).trans (congrArg swap (move_backward moved notAhead)).symm

/-- **At two places a step back is not the swapped turn.** Places `0` and `1` are near on the
cycle of two places, and each is the place after the other, so the step back from `1` to `0` turns
forward again. The premise of three places in `move_reverse` cannot be lowered. -/
theorem move_reverse_fails_two : Near 2 0 1 ∧ ¬ move 2 1 0 = swap (move 2 0 1) :=
  ⟨by decide, by decide⟩

/-! ## The lifting lemma -/

theorem step_ahead {s U D u a b n : Nat} (h : s + U + n * b = u + D + n * a) :
    s + (U + 1) + n * b = u + 1 + (D + 0) + n * a :=
  calc s + (U + 1) + n * b = s + U + n * b + 1 := Nat.add_right_comm (s + U) 1 (n * b)
    _ = u + D + n * a + 1 := congrArg (· + 1) h
    _ = u + D + 1 + n * a := Nat.add_right_comm (u + D) (n * a) 1
    _ = u + 1 + D + n * a := congrArg (· + n * a) (Nat.add_right_comm u D 1)

theorem wrap_ahead {s U D u a b n : Nat} (last : u + 1 = n)
    (h : s + U + n * b = u + D + n * a) :
    s + (U + 1) + n * b = 0 + (D + 0) + n * (a + 1) :=
  calc s + (U + 1) + n * b = u + 1 + D + n * a := step_ahead h
    _ = n + D + n * a := by rw [last]
    _ = D + n + n * a := congrArg (· + n * a) (Nat.add_comm n D)
    _ = D + (n + n * a) := Nat.add_assoc D n (n * a)
    _ = D + (n * a + n) := congrArg (D + ·) (Nat.add_comm n (n * a))
    _ = 0 + D + (n * a + n) := congrArg (· + (n * a + n)) (Nat.zero_add D).symm

theorem step_behind {s U D v a b n : Nat} (h : s + U + n * b = v + 1 + D + n * a) :
    s + (U + 0) + n * b = v + (D + 1) + n * a :=
  h.trans (congrArg (· + n * a) (Nat.add_right_comm v 1 D))

theorem wrap_behind {s U D v a b n : Nat} (last : v + 1 = n)
    (h : s + U + n * b = 0 + D + n * a) :
    s + (U + 0) + n * (b + 1) = v + (D + 1) + n * a :=
  calc s + (U + 0) + n * (b + 1) = s + U + n * b + n := (Nat.add_assoc (s + U) (n * b) n).symm
    _ = 0 + D + n * a + n := congrArg (· + n) h
    _ = D + n * a + n := congrArg (fun z => z + n * a + n) (Nat.zero_add D)
    _ = D + (n * a + n) := Nat.add_assoc D (n * a) n
    _ = D + (n + n * a) := congrArg (D + ·) (Nat.add_comm (n * a) n)
    _ = D + n + n * a := (Nat.add_assoc D n (n * a)).symm
    _ = n + D + n * a := congrArg (· + n * a) (Nat.add_comm D n)
    _ = v + 1 + D + n * a := by rw [last]
    _ = v + (D + 1) + n * a := congrArg (· + n * a) (Nat.add_right_comm v 1 D)

/-- One near step keeps the balance `start + forward + n·b = place + backward + n·a`, for some
`a` and `b`. -/
theorem step_track {n u v s a b : Nat} {x : Nat × Nat} (near : Near n u v)
    (h : s + x.1 + n * b = u + x.2 + n * a) :
    ∃ a' b', s + (plus x (move n u v)).1 + n * b' = v + (plus x (move n u v)).2 + n * a' :=
  match Nat.decEq v u with
  | isTrue same => ⟨a, b, by rw [same, move_self]; exact h⟩
  | isFalse moved =>
    match Nat.decEq v (next n u) with
    | isTrue ahead =>
      match Nat.decEq (u + 1) n with
      | isTrue last => ⟨a + 1, b, by
          rw [move_forward moved ahead, ahead, next_last last]
          exact wrap_ahead last h⟩
      | isFalse notLast => ⟨a, b, by
          rw [move_forward moved ahead, ahead, next_succ notLast]
          exact step_ahead h⟩
    | isFalse notAhead =>
      have behind : u = next n v :=
        match (near : v = u ∨ v = next n u ∨ u = next n v) with
        | Or.inl e => absurd e moved
        | Or.inr (Or.inl e) => absurd e notAhead
        | Or.inr (Or.inr e) => e
      match Nat.decEq (v + 1) n with
      | isTrue last => ⟨a, b + 1, by
          rw [move_backward moved notAhead]
          rw [behind.trans (next_last last)] at h
          exact wrap_behind last h⟩
      | isFalse notLast => ⟨a, b, by
          rw [move_backward moved notAhead]
          rw [behind.trans (next_succ notLast)] at h
          exact step_behind h⟩

/-- **The lifting lemma.** Along a walk on the cycle of `n` places whose first `m` steps are near,
at every step `t ≤ m` the start plus the forward turns plus `n · b` equals the place reached plus
the backward turns plus `n · a`, for some `a` and `b` (`a` counts forward passes of the seam from
`n - 1` to `0`, `b` backward ones). The walk lifted to the line ends at the place reached plus a
whole number of rounds. No premise bounds the walk's values. -/
theorem turns_track {n m : Nat} {w : Nat → Nat}
    (near : ∀ t, t < m → Near n (w t) (w (t + 1))) :
    ∀ t, t ≤ m → ∃ a b, w 0 + (turns n w t).1 + n * b = w t + (turns n w t).2 + n * a
  | 0, _ => ⟨0, 0, rfl⟩
  | t + 1, le =>
    match turns_track near t (Nat.le_of_succ_le le) with
    | ⟨_, _, h⟩ => step_track (near t le) h

/-- **A closed near walk goes round a whole number of times.** If every step of a walk `w` on the
cycle of `n` places is near and the walk ends where it began (`w m = w 0`), its turns are alike
`(n · a, n · b)` for some `a` and `b`: the forward and backward counts differ by a multiple of `n`.
The closed case of the lifting lemma `turns_track`; the values of `w` need not be below `n`. The
converse, for a walk whose first and last places are below `n`, is `closed_iff_turns_whole`. -/
theorem closed_turns_whole {n m : Nat} {w : Nat → Nat}
    (near : ∀ t, t < m → Near n (w t) (w (t + 1))) (closed : w m = w 0) :
    ∃ a b, Same (turns n w m) (n * a, n * b) :=
  match turns_track near m (Nat.le_refl m) with
  | ⟨a, b, h⟩ =>
    have balance : (turns n w m).1 + n * b = (turns n w m).2 + n * a :=
      Naturals.add_left_cancel ((Nat.add_assoc (w 0) _ _).symm.trans (h.trans
        ((congrArg (fun z => z + (turns n w m).2 + n * a) closed).trans
          (Nat.add_assoc (w 0) _ _))))
    ⟨a, b, show (turns n w m).1 + n * b = n * a + (turns n w m).2 from
      balance.trans (Nat.add_comm _ _)⟩

theorem move_le (n u v : Nat) : (move n u v).1 + (move n u v).2 ≤ 1 :=
  match Nat.decEq v u with
  | isTrue same => by rw [same, move_self]; exact Nat.zero_le 1
  | isFalse moved => match Nat.decEq v (next n u) with
    | isTrue ahead => by rw [move_forward moved ahead]; exact Nat.le_refl 1
    | isFalse notAhead => by rw [move_backward moved notAhead]; exact Nat.le_refl 1

/-- A walk of `t` steps turns at most `t` times in all. -/
theorem turns_le (n : Nat) (w : Nat → Nat) : ∀ t, (turns n w t).1 + (turns n w t).2 ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 =>
    calc (turns n w (t + 1)).1 + (turns n w (t + 1)).2
        = (turns n w t).1 + (turns n w t).2 +
            ((move n (w t) (w (t + 1))).1 + (move n (w t) (w (t + 1))).2) :=
          Nat.add_add_add_comm (turns n w t).1 (move n (w t) (w (t + 1))).1
            (turns n w t).2 (move n (w t) (w (t + 1))).2
      _ ≤ t + 1 := Nat.add_le_add (turns_le n w t) (move_le n _ _)

/-- Two counts below `n` that differ by a multiple of `n` are equal. -/
theorem eq_of_wrap {n U D : Nat} (hU : U < n) (hD : D < n) :
    ∀ a b : Nat, U + n * b = D + n * a → U = D
  | 0, 0, h => h
  | 0, b + 1, h =>
    absurd hD (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left n (U + n * b))
      (Nat.le_of_eq ((Nat.add_assoc U (n * b) n).trans h))))
  | a + 1, 0, h =>
    absurd hU (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left n (D + n * a))
      (Nat.le_of_eq ((Nat.add_assoc D (n * a) n).trans h.symm))))
  | a + 1, b + 1, h =>
    eq_of_wrap hU hD a b (add_right_cancel n
      ((Nat.add_assoc U (n * b) n).trans (h.trans (Nat.add_assoc D (n * a) n).symm)))

/-- **A short closed near walk does not go round.** A closed near walk with fewer steps than the
cycle has places has turns alike `(0, 0)`. Calls `closed_turns_whole`. -/
theorem short_closed_turns_zero {n m : Nat} {w : Nat → Nat}
    (near : ∀ t, t < m → Near n (w t) (w (t + 1))) (closed : w m = w 0) (short : m < n) :
    Same (turns n w m) (0, 0) :=
  match closed_turns_whole near closed with
  | ⟨a, b, whole⟩ =>
    have bound := turns_le n w m
    have hU : (turns n w m).1 < n :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) bound) short
    have hD : (turns n w m).2 < n :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound) short
    have balance : (turns n w m).1 + n * b = (turns n w m).2 + n * a :=
      Eq.trans (whole : (turns n w m).1 + n * b = n * a + (turns n w m).2) (Nat.add_comm _ _)
    show (turns n w m).1 + 0 = 0 + (turns n w m).2 from
      (eq_of_wrap hU hD a b balance).trans (Nat.zero_add _).symm

/-- **A near walk on the places of the cycle is closed exactly when it goes round a whole number of
times.** For a walk whose first `m` steps are near and whose first and last places (`w 0` and
`w m`) are below `n`, it ends where it began if and only if its turns are alike `(n · a, n · b)`
for some `a` and `b`. The places between need no bound. One way is `closed_turns_whole`; the other
reads the end off the lifting lemma `turns_track`, where two places below `n` that differ by whole
rounds are equal (`eq_of_wrap`). -/
theorem closed_iff_turns_whole {n m : Nat} {w : Nat → Nat}
    (first : w 0 < n) (last : w m < n) (near : ∀ t, t < m → Near n (w t) (w (t + 1))) :
    w m = w 0 ↔ ∃ a b, Same (turns n w m) (n * a, n * b) :=
  ⟨closed_turns_whole near, fun ⟨a, b, whole⟩ =>
    match turns_track near m (Nat.le_refl m) with
    | ⟨a', b', h⟩ =>
      have lifted : Same (w 0 + n * b', w m + n * a') (swap (turns n w m)) :=
        show w 0 + n * b' + (turns n w m).1 = (turns n w m).2 + (w m + n * a') by
          rw [Nat.add_right_comm, h, Nat.add_comm (turns n w m).2, Nat.add_right_comm (w m)]
      have both : Same (w 0 + n * b', w m + n * a') (n * b, n * a) := lifted.trans whole.swap
      have rounds : w 0 + n * (b' + a) = w m + n * (a' + b) :=
        calc w 0 + n * (b' + a) = w 0 + (n * b' + n * a) :=
              congrArg (w 0 + ·) (CoreHelpers.mul_add_nat n b' a)
          _ = w 0 + n * b' + n * a := (Nat.add_assoc _ _ _).symm
          _ = n * b + (w m + n * a') := both
          _ = w m + n * a' + n * b := Nat.add_comm _ _
          _ = w m + (n * a' + n * b) := Nat.add_assoc _ _ _
          _ = w m + n * (a' + b) := congrArg (w m + ·) (CoreHelpers.mul_add_nat n a' b).symm
      (eq_of_wrap first last (a' + b) (b' + a) rounds).symm⟩

/-- The turns of a walk depend only on its first `m + 1` places. -/
theorem turns_congr {n : Nat} {w w' : Nat → Nat} :
    ∀ {m : Nat}, (∀ t, t ≤ m → w t = w' t) → turns n w m = turns n w' m
  | 0, _ => rfl
  | m + 1, agree => by
    have ih : turns n w m = turns n w' m :=
      turns_congr (fun t le => agree t (Nat.le_succ_of_le le))
    show plus (turns n w m) (move n (w m) (w (m + 1))) =
      plus (turns n w' m) (move n (w' m) (w' (m + 1)))
    rw [ih, agree m (Nat.le_succ m), agree (m + 1) (Nat.le_refl _)]

/-! ## Difference-pair bookkeeping -/

theorem plus_zero_left (x : Nat × Nat) : plus (0, 0) x = x := by
  show (0 + x.1, 0 + x.2) = (x.1, x.2)
  rw [Nat.zero_add, Nat.zero_add]

theorem plus_zero_right : ∀ x : Nat × Nat, plus x (0, 0) = x
  | (_, _) => rfl

theorem plus_assoc (x y z : Nat × Nat) : plus (plus x y) z = plus x (plus y z) := by
  show (x.1 + y.1 + z.1, x.2 + y.2 + z.2) = (x.1 + (y.1 + z.1), x.2 + (y.2 + z.2))
  rw [Nat.add_assoc, Nat.add_assoc]

theorem plus_comm (x y : Nat × Nat) : plus x y = plus y x := by
  show (x.1 + y.1, x.2 + y.2) = (y.1 + x.1, y.2 + x.2)
  rw [Nat.add_comm x.1, Nat.add_comm x.2]

theorem swap_plus (x y : Nat × Nat) : plus (swap x) (swap y) = swap (plus x y) := rfl

/-- A loop `x` then `y` backwards with no net turn says `x` is alike `y`. -/
theorem same_of_loop {x y : Nat × Nat} (loop : Same (plus x (swap y)) (0, 0)) : Same x y := by
  have h : x.1 + y.2 = 0 + (x.2 + y.1) := loop
  rw [Nat.zero_add, Nat.add_comm x.2] at h
  exact h

/-- Alike after the same pair is added first: alike. -/
theorem same_cancel_left {p x y : Nat × Nat} (same : Same (plus p x) (plus p y)) : Same x y :=
  Naturals.add_left_cancel ((Nat.add_add_add_comm p.1 x.1 p.2 y.2).symm.trans
    (Eq.trans (same : p.1 + x.1 + (p.2 + y.2) = p.1 + y.1 + (p.2 + x.2))
      (Nat.add_add_add_comm p.1 y.1 p.2 x.2)))

/-! ## Flat cells and a potential, for any edge labels -/

/-- The sum of the labels `h` along row `y`, from column `0` to column `x`. -/
def rowSum (h : Nat → Nat → Nat × Nat) (y : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | x + 1 => plus (rowSum h y x) (h x y)

/-- The sum of the labels `v` up column `x`, from row `0` to row `y`. -/
def colSum (v : Nat → Nat → Nat × Nat) (x : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | y + 1 => plus (colSum v x y) (v x y)

/-- The sum along the staircase `(0,0) → (1,0) → (1,1) → (2,1) → …`, `k` stairs. -/
def stairSum (h v : Nat → Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => plus (stairSum h v k) (plus (h k k) (v (k + 1) k))

/-- Every cell of the grid `0, …, N` is flat: right then up is alike up then right. -/
def Flat (N : Nat) (h v : Nat → Nat → Nat × Nat) : Prop :=
  ∀ x y, x < N → y < N → Same (plus (h x y) (v (x + 1) y)) (plus (v x y) (h x (y + 1)))

/-- The sum along row `0` to column `x`, then up column `x` to row `y`. -/
def gridPotential (h v : Nat → Nat → Nat × Nat) (x y : Nat) : Nat × Nat :=
  plus (rowSum h 0 x) (colSum v x y)

/-! ## Green’s identity on rectangular grids -/

/-- Natural-number difference pairs used to label directed edges. -/
abbrev Diff := Nat × Nat
/-- Readings indexed by the two natural coordinates of the grid. -/
abbrev GridLabels (α : Type) := Nat → Nat → α

/-- Bottom then right, less left then top. -/
def rim (b r l t : Diff) := plus (plus b r) (swap (plus l t))

/-- The right-then-up sum less the up-then-right sum at the cell with lower-left corner (x, y). -/
def cellTurn (h v : GridLabels Diff) (x y : Nat) :=
  rim (h x y) (v (x + 1) y) (v x y) (h x (y + 1))

/-- Following one difference pair and reversing an alike pair gives zero net turn. -/
theorem loop_zero_of_same {p q : Diff} (h : Same p q) : Same (plus p (swap q)) (0, 0) := by
  change p.1 + q.2 + 0 = 0 + (p.2 + q.1)
  rw [Nat.zero_add, Nat.add_comm p.2 q.1]
  exact h

/-- A square grid with arbitrary edge labels is flat iff every in-bounds cell turn is alike zero. -/
theorem flat_iff_zero {N : Nat} {h v : GridLabels Diff} :
    Flat N h v ↔ ∀ x y, x < N → y < N → Same (cellTurn h v x y) (0, 0) :=
  ⟨fun f x y hx hy => loop_zero_of_same (f x y hx hy),
    fun f x y hx hy => same_of_loop (f x y hx hy)⟩

/-- The core's natural-number total over indices strictly below the bound. -/
def sumBelow (n : Nat) (f : Nat → Nat) := total (steps 0 n) f

/-- Increasing the upper bound by one adds the natural-valued summand at the old bound. -/
theorem sumBelow_succ (n : Nat) (f : Nat → Nat) :
    sumBelow (n + 1) f = sumBelow n f + f n := by
  unfold sumBelow
  rw [total_steps_add f 0 n 1, Nat.zero_add]
  rfl

/-- The componentwise sum of the pairs at indices below n. -/
def pairSum (n : Nat) (f : Nat → Diff) : Diff :=
  (sumBelow n (fun i => (f i).1), sumBelow n (fun i => (f i).2))

/-- Increasing the upper bound by one adds the difference pair at the old bound. -/
theorem pairSum_succ (n : Nat) (f : Nat → Diff) :
    pairSum (n + 1) f = plus (pairSum n f) (f n) :=
  Prod.ext (sumBelow_succ n (fun i => (f i).1)) (sumBelow_succ n (fun i => (f i).2))

/-- The sum over w columns in each of k rows, starting at the origin. -/
def cellSum (w k : Nat) (f : GridLabels Diff) := pairSum k fun y => pairSum w fun x => f x y

/-- The first two difference pairs in a right-associated sum may be exchanged. -/
theorem plus_left_comm (a b c : Diff) : plus a (plus b c) = plus b (plus a c) :=
  Prod.ext (Nat.add_left_comm _ _ _) (Nat.add_left_comm _ _ _)

/-- A shared edge traversed in opposite directions contributes zero. -/
theorem erase_edge (p e : Diff) : Same (plus p (plus e (swap e))) p := by
  change p.1 + (e.1 + e.2) + p.2 = p.1 + (p.2 + (e.2 + e.1))
  repeat rw [Nat.add_assoc]
  rw [Nat.add_comm e.2 p.2, Nat.add_left_comm e.1 p.2, Nat.add_comm e.1 e.2]

/-- Two side-by-side rims with the same vertical label on their shared edge sum to the outer rim. -/
theorem glue_horizontal (a b c d e u v : Diff) :
    Same (plus (rim a e c u) (rim b d e v)) (rim (plus a b) d c (plus u v)) := by
  refine Integers.Same.trans ?_ (erase_edge _ e)
  apply Integers.Same.of_eq
  unfold rim
  repeat rw [← swap_plus]
  repeat rw [plus_assoc]
  rw [plus_left_comm (swap u) b _,
      plus_left_comm (swap c) b _,
      plus_left_comm e b _,
      plus_left_comm (swap u) d _,
      plus_left_comm (swap c) d _,
      plus_left_comm e d _,
      plus_left_comm e (swap c) _,
      plus_left_comm e (swap u) _,
      plus_comm (swap e) (swap v),
      plus_left_comm e (swap v) _]

/-- Two stacked rims with the same horizontal label on their shared edge sum to the outer rim. -/
theorem glue_vertical (a b c d e u v : Diff) :
    Same (plus (rim a b c e) (rim e v u d)) (rim a (plus b v) (plus c u) d) := by
  refine Integers.Same.trans ?_ (erase_edge _ e)
  apply Integers.Same.of_eq
  unfold rim
  repeat rw [← swap_plus]
  repeat rw [plus_assoc]
  rw [plus_left_comm e v _,
      plus_left_comm (swap e) v _,
      plus_left_comm (swap c) v _,
      plus_left_comm e (swap u) _,
      plus_left_comm (swap e) (swap u) _,
      plus_comm e (swap d),
      plus_left_comm (swap e) (swap d) _,
      plus_comm (swap e) e]

/-- For arbitrary edge labels, the turns of the first w cells in row y sum to the rim of that strip. -/
theorem strip_turns (h v : GridLabels Diff) (y : Nat) : ∀ w,
    Same (pairSum w fun x => cellTurn h v x y)
      (rim (rowSum h y w) (v w y) (v 0 y) (rowSum h (y + 1) w))
  | 0 => by
    change 0 + ((0 + (v 0 y).2) + ((v 0 y).1 + 0)) =
      ((0 + (v 0 y).1) + ((v 0 y).2 + 0)) + 0
    repeat rw [Nat.zero_add]
    exact Nat.add_comm _ _
  | w + 1 => by
    rw [pairSum_succ]
    exact ((strip_turns h v y w).add (Integers.Same.refl _)).trans (glue_horizontal _ _ _ _ _ _ _)

/-- The sum of all cell turns is the oriented boundary of any rectangle. -/
theorem rectangle_turns (h v : GridLabels Diff) (w : Nat) : ∀ k,
    Same (cellSum w k (cellTurn h v))
      (rim (rowSum h 0 w) (colSum v w k) (colSum v 0 k) (rowSum h k w))
  | 0 => by
    change 0 + (((rowSum h 0 w).2 + 0) + (0 + (rowSum h 0 w).1)) =
      (((rowSum h 0 w).1 + 0) + (0 + (rowSum h 0 w).2)) + 0
    repeat rw [Nat.zero_add]
    exact Nat.add_comm _ _
  | k + 1 => by
    unfold cellSum
    rw [pairSum_succ]
    exact ((rectangle_turns h v w k).add (strip_turns h v k w)).trans (glue_vertical _ _ _ _ _ _ _)

/-- For any rectangular grid with difference-pair edge labels, bottom then right represents
the same difference as left then top plus all cell turns. -/
theorem green_identity (h v : GridLabels Diff) (w k : Nat) :
    Same (plus (rowSum h 0 w) (colSum v w k))
      (plus (plus (colSum v 0 k) (rowSum h k w)) (cellSum w k (cellTurn h v))) := by
  let p := plus (rowSum h 0 w) (colSum v w k)
  let q := plus (colSum v 0 k) (rowSum h k w)
  have reorder := plus_left_comm p q (swap q)
  exact ((erase_edge p q).symm.trans (Integers.Same.of_eq reorder)).trans
    ((Integers.Same.refl q).add (rectangle_turns h v w k).symm)

/-- If every pair below n is alike zero, the sum below n is alike zero. -/
theorem pairSum_zero {f : Nat → Diff} : ∀ n, (∀ i, i < n → Same (f i) (0, 0)) →
    Same (pairSum n f) (0, 0)
  | 0, _ => rfl
  | n + 1, hz => by
    rw [pairSum_succ]
    exact (pairSum_zero n (fun i hi => hz i (Nat.lt_succ_of_lt hi))).add
      (hz n (Nat.lt_succ_self _))

/-- If right then up is alike up then right on every cell of a rectangle, its bottom and
right sides sum to the same difference as its left and top sides. -/
theorem flat_rectangle_sides {w k : Nat} {h v : GridLabels Diff}
    (flat : ∀ i j, i < w → j < k →
      Same (plus (h i j) (v (i + 1) j)) (plus (v i j) (h i (j + 1)))) :
    Same (plus (rowSum h 0 w) (colSum v w k)) (plus (colSum v 0 k) (rowSum h k w)) :=
  (green_identity h v w k).trans ((Integers.Same.refl _).add
    (pairSum_zero k fun j hj => pairSum_zero w fun i hi => loop_zero_of_same (flat i j hi hj)))

/-- If every cell of a square grid is flat for the given edge labels, bottom then right
and left then top have alike sums. -/
theorem flat_square_sides {N : Nat} {h v : GridLabels Diff} (flat : Flat N h v) :
    Same (plus (rowSum h 0 N) (colSum v N N)) (plus (colSum v 0 N) (rowSum h N N)) :=
  flat_rectangle_sides flat

/-- Shifting the horizontal origin by x reads column i as column x + i at every height. -/
theorem colSum_shift (v : GridLabels Diff) (x i : Nat) : ∀ k,
    colSum (fun j => v (x + j)) i k = colSum v (x + i) k
  | 0 => rfl
  | k + 1 => congrArg (fun s => plus s (v (x + i) k)) (colSum_shift v x i k)

theorem strip_same {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) {x : Nat}
    (hx : x < N) :
    ∀ y, y ≤ N → Same (plus (colSum v x y) (h x y)) (plus (h x 0) (colSum v (x + 1) y))
  | y, hy => by
    have sides := flat_rectangle_sides (w := 1) (k := y)
      (h := fun i => h (x + i)) (v := fun i => v (x + i)) (fun i j hi hj => by
        have ei : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        subst i
        exact flat x j hx (Nat.lt_of_lt_of_le hj hy))
    change Same (plus (plus (0, 0) (h x 0)) _) (plus _ (plus (0, 0) (h x y))) at sides
    rw [plus_zero_left, plus_zero_left, colSum_shift, colSum_shift] at sides
    exact sides.symm

/-- **Flat cells give a potential: its first differences.** On flat cells, the potential at
`(x, y)` plus the label `h x y` is alike the potential at `(x + 1, y)`. -/
theorem potential_first {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) {x y : Nat}
    (hx : x < N) (hy : y ≤ N) :
    Same (plus (gridPotential h v x y) (h x y)) (gridPotential h v (x + 1) y) :=
  (Integers.Same.of_eq (plus_assoc (rowSum h 0 x) (colSum v x y) (h x y))).trans
    (((Integers.Same.refl (rowSum h 0 x)).add (strip_same flat hx y hy)).trans
      (Integers.Same.of_eq (plus_assoc (rowSum h 0 x) (h x 0) (colSum v (x + 1) y)).symm))

/-- The potential's second differences are the labels `v`, on any grid. -/
theorem potential_second (h v : Nat → Nat → Nat × Nat) (x y : Nat) :
    gridPotential h v x (y + 1) = plus (gridPotential h v x y) (v x y) :=
  (plus_assoc (rowSum h 0 x) (colSum v x y) (v x y)).symm

/-- **Flat cells exactly when the labels are differences of a potential.** On the grid
`0, …, N`, every cell is flat if and only if some `P` has `P x y` plus `h x y` alike `P (x + 1) y`
and `P x y` plus `v x y` alike `P x (y + 1)`, at every edge of the grid. The potential built is
`gridPotential`. -/
theorem flat_iff_potential {N : Nat} {h v : Nat → Nat → Nat × Nat} :
    Flat N h v ↔ ∃ P : Nat → Nat → Nat × Nat,
      (∀ x y, x < N → y ≤ N → Same (plus (P x y) (h x y)) (P (x + 1) y)) ∧
      (∀ x y, x ≤ N → y < N → Same (plus (P x y) (v x y)) (P x (y + 1))) :=
  ⟨fun flat => ⟨gridPotential h v, fun _ _ hx hy => potential_first flat hx hy,
      fun x y _ _ => Integers.Same.of_eq (potential_second h v x y).symm⟩,
    fun ⟨P, hDiff, vDiff⟩ x y hx hy =>
      same_cancel_left (p := P x y)
        ((Integers.Same.of_eq (plus_assoc (P x y) (h x y) (v (x + 1) y)).symm).trans
          ((((hDiff x y hx (Nat.le_of_lt hy)).add (Integers.Same.refl (v (x + 1) y))).trans
              (vDiff (x + 1) y hx hy)).trans
            ((((vDiff x y (Nat.le_of_lt hx) hy).add (Integers.Same.refl (h x (y + 1)))).trans
                (hDiff x (y + 1) hx hy)).symm.trans
              (Integers.Same.of_eq (plus_assoc (P x y) (v x y) (h x (y + 1)))))))⟩

/-! ## Lattice paths on flat cells -/

/-- The sum of the labels along an up-and-right lattice path from `(x, y)`: `true` is a step right
(label `h`), `false` a step up (label `v`). -/
def pathSum (h v : Nat → Nat → Nat × Nat) : Nat → Nat → List Bool → Nat × Nat
  | _, _, [] => (0, 0)
  | x, y, true :: p => plus (h x y) (pathSum h v (x + 1) y p)
  | x, y, false :: p => plus (v x y) (pathSum h v x (y + 1) p)

/-- Where the lattice path from `(x, y)` ends. -/
def pathEnd : Nat → Nat → List Bool → Nat × Nat
  | x, y, [] => (x, y)
  | x, y, true :: p => pathEnd (x + 1) y p
  | x, y, false :: p => pathEnd x (y + 1) p

theorem pathEnd_ge : ∀ (p : List Bool) (x y : Nat), x ≤ (pathEnd x y p).1 ∧ y ≤ (pathEnd x y p).2
  | [], _, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true :: p, x, y => match pathEnd_ge p (x + 1) y with
    | ⟨a, b⟩ => ⟨Nat.le_of_succ_le a, b⟩
  | false :: p, x, y => match pathEnd_ge p x (y + 1) with
    | ⟨a, b⟩ => ⟨a, Nat.le_of_succ_le b⟩

/-- **Path independence on flat cells.** If every cell of the grid `0, …, N` is flat for the labels
`h`, `v`, then for every up-and-right lattice path from `(x, y)` ending at `(x', y')` inside the
grid, the potential at `(x, y)` plus the sum along the path is alike the potential at `(x', y')`.
Each step right is `potential_first`, each step up `potential_second`. -/
theorem path_potential {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) :
    ∀ (p : List Bool) (x y x' y' : Nat), pathEnd x y p = (x', y') → x' ≤ N → y' ≤ N →
      Same (plus (gridPotential h v x y) (pathSum h v x y p)) (gridPotential h v x' y')
  | [], x, y, x', y', e, _, _ => by
    have ex : x = x' := congrArg Prod.fst e
    have ey : y = y' := congrArg Prod.snd e
    subst ex
    subst ey
    exact Integers.Same.of_eq (plus_zero_right _)
  | true :: p, x, y, x', y', e, hx, hy =>
    have e' : pathEnd (x + 1) y p = (x', y') := e
    have lx : x + 1 ≤ x' := by
      have g := (pathEnd_ge p (x + 1) y).1
      rw [e'] at g
      exact g
    have ly : y ≤ y' := by
      have g := (pathEnd_ge p (x + 1) y).2
      rw [e'] at g
      exact g
    (Integers.Same.of_eq
        (plus_assoc (gridPotential h v x y) (h x y) (pathSum h v (x + 1) y p)).symm).trans
      (((potential_first flat (Nat.le_trans lx hx) (Nat.le_trans ly hy)).add
          (Integers.Same.refl _)).trans
        (path_potential flat p (x + 1) y x' y' e' hx hy))
  | false :: p, x, y, x', y', e, hx, hy =>
    (Integers.Same.of_eq
        (plus_assoc (gridPotential h v x y) (v x y) (pathSum h v x (y + 1) p)).symm).trans
      ((Integers.Same.of_eq (congrArg (fun s => plus s (pathSum h v x (y + 1) p))
          (potential_second h v x y).symm)).trans
        (path_potential flat p x (y + 1) x' y' e hx hy))

/-- **Two paths with the same ends have alike sums, on flat cells.** -/
theorem path_independent {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v)
    {p q : List Bool} {x y x' y' : Nat} (ep : pathEnd x y p = (x', y'))
    (eq' : pathEnd x y q = (x', y')) (hx : x' ≤ N) (hy : y' ≤ N) :
    Same (pathSum h v x y p) (pathSum h v x y q) :=
  same_cancel_left ((path_potential flat p x y x' y' ep hx hy).trans
    (path_potential flat q x y x' y' eq' hx hy).symm)

/-- `k` steps right. -/
def rights (k : Nat) : List Bool := List.replicate k true

/-- `k` steps up. -/
def ups (k : Nat) : List Bool := List.replicate k false

/-- `k` stairs: right, then up, `k` times. -/
def stairs : Nat → List Bool
  | 0 => []
  | k + 1 => true :: false :: stairs k

theorem pathEnd_append : ∀ (p : List Bool) (x y : Nat) (q : List Bool),
    pathEnd x y (p ++ q) = pathEnd (pathEnd x y p).1 (pathEnd x y p).2 q
  | [], _, _, _ => rfl
  | true :: p, x, y, q => pathEnd_append p (x + 1) y q
  | false :: p, x, y, q => pathEnd_append p x (y + 1) q

theorem pathSum_append (h v : Nat → Nat → Nat × Nat) : ∀ (p : List Bool) (x y : Nat)
    (q : List Bool), pathSum h v x y (p ++ q) =
      plus (pathSum h v x y p) (pathSum h v (pathEnd x y p).1 (pathEnd x y p).2 q)
  | [], _, _, _ => (plus_zero_left _).symm
  | true :: p, x, y, q =>
    (congrArg (plus (h x y)) (pathSum_append h v p (x + 1) y q)).trans (plus_assoc _ _ _).symm
  | false :: p, x, y, q =>
    (congrArg (plus (v x y)) (pathSum_append h v p x (y + 1) q)).trans (plus_assoc _ _ _).symm

theorem pathEnd_rights : ∀ (k x y : Nat), pathEnd x y (rights k) = (x + k, y)
  | 0, _, _ => rfl
  | k + 1, x, y =>
    (pathEnd_rights k (x + 1) y).trans (congrArg (fun z => (z, y)) (Nat.add_right_comm x 1 k))

theorem pathEnd_ups : ∀ (k x y : Nat), pathEnd x y (ups k) = (x, y + k)
  | 0, _, _ => rfl
  | k + 1, x, y =>
    (pathEnd_ups k x (y + 1)).trans (congrArg (fun z => (x, z)) (Nat.add_right_comm y 1 k))

theorem pathEnd_stairs : ∀ (k x : Nat), pathEnd x x (stairs k) = (x + k, x + k)
  | 0, _ => rfl
  | k + 1, x =>
    (pathEnd_stairs k (x + 1)).trans (congrArg (fun z => (z, z)) (Nat.add_right_comm x 1 k))

theorem rights_sum (h v : Nat → Nat → Nat × Nat) (y : Nat) :
    ∀ k x, plus (rowSum h y x) (pathSum h v x y (rights k)) = rowSum h y (x + k)
  | 0, _ => plus_zero_right _
  | k + 1, x =>
    (plus_assoc (rowSum h y x) (h x y) (pathSum h v (x + 1) y (rights k))).symm.trans
      ((rights_sum h v y k (x + 1)).trans (congrArg (rowSum h y) (Nat.add_right_comm x 1 k)))

theorem ups_sum (h v : Nat → Nat → Nat × Nat) (x : Nat) :
    ∀ k y, plus (colSum v x y) (pathSum h v x y (ups k)) = colSum v x (y + k)
  | 0, _ => plus_zero_right _
  | k + 1, y =>
    (plus_assoc (colSum v x y) (v x y) (pathSum h v x (y + 1) (ups k))).symm.trans
      ((ups_sum h v x k (y + 1)).trans (congrArg (colSum v x) (Nat.add_right_comm y 1 k)))

theorem stairs_sum (h v : Nat → Nat → Nat × Nat) :
    ∀ k x, plus (stairSum h v x) (pathSum h v x x (stairs k)) = stairSum h v (x + k)
  | 0, _ => plus_zero_right _
  | k + 1, x =>
    (congrArg (plus (stairSum h v x))
        (plus_assoc (h x x) (v (x + 1) x) (pathSum h v (x + 1) (x + 1) (stairs k))).symm).trans
      ((plus_assoc (stairSum h v x) (plus (h x x) (v (x + 1) x))
          (pathSum h v (x + 1) (x + 1) (stairs k))).symm.trans
        ((stairs_sum h v k (x + 1)).trans (congrArg (stairSum h v) (Nat.add_right_comm x 1 k))))

theorem stair_same_upto {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) :
    ∀ k, k ≤ N → Same (stairSum h v k) (gridPotential h v k k) :=
  fun k le =>
    (Integers.Same.of_eq
        ((stairs_sum h v k 0).trans (congrArg (stairSum h v) (Nat.zero_add k))).symm).trans
      (path_potential flat (stairs k) 0 0 k k
        ((pathEnd_stairs k 0).trans (congrArg (fun z => (z, z)) (Nat.zero_add k))) le le)

/-- **The staircase sum is the row sum plus the column sum, on flat cells.** For any edge labels
`h`, `v` with every cell of the grid `0, …, N` flat, the sum along the staircase from `(0, 0)` to
`(N, N)` is alike the sum along row `0` to column `N` plus the sum up column `N`. It is the case of
`path_potential` at the staircase path, through `stair_same_upto`. -/
theorem stair_same_row_then_column {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) :
    Same (stairSum h v N) (plus (rowSum h 0 N) (colSum v N N)) :=
  stair_same_upto flat N (Nat.le_refl N)

/-! ## Near rules -/

/-- A rule on the grid `0, …, N` in each argument, valued in the cycle of `n` places, that moves
at most one place when one party moves one place. -/
structure NearGrid (N n : Nat) where
  rule : Nat → Nat → Nat
  within : ∀ x y, x ≤ N → y ≤ N → rule x y < n
  nearFirst : ∀ x y, x < N → y ≤ N → Near n (rule x y) (rule (x + 1) y)
  nearSecond : ∀ x y, x ≤ N → y < N → Near n (rule x y) (rule x (y + 1))

/-- A near rule on the torus: place `N` is read as place `0` in either argument. -/
structure NearRule (N n : Nat) extends NearGrid N n where
  wrapFirst : ∀ y, y ≤ N → rule N y = rule 0 y
  wrapSecond : ∀ x, x ≤ N → rule x N = rule x 0

/-- The turn of the outcome when the first party moves one place, at `(x, y)`. -/
def hMove {N n : Nat} (F : NearGrid N n) (x y : Nat) : Nat × Nat :=
  move n (F.rule x y) (F.rule (x + 1) y)

/-- The turn of the outcome when the second party moves one place, at `(x, y)`. -/
def vMove {N n : Nat} (F : NearGrid N n) (x y : Nat) : Nat × Nat :=
  move n (F.rule x y) (F.rule x (y + 1))

/-- The outcome's turns as the first party goes round once with the second at place `0`. -/
def rowTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule t 0) N

/-- The outcome's turns as the second party goes round once with the first at place `0`. -/
def columnTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule 0 t) N

/-- The outcome's turns along the staircase: first party, then second, `k` times. -/
def stairTurns {N n : Nat} (F : NearGrid N n) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => plus (stairTurns F k)
      (plus (move n (F.rule k k) (F.rule (k + 1) k)) (move n (F.rule (k + 1) k) (F.rule (k + 1) (k + 1))))

/-- Every cell of the rule's grid is flat for the outcome's turns. -/
def CellsFlat {N n : Nat} (F : NearGrid N n) : Prop := Flat N (hMove F) (vMove F)

/-- Every stair of the rule's grid is flat against the diagonal step it spans: the outcome's turn
from `(k, k)` to `(k + 1, k)` and on to `(k + 1, k + 1)` is alike its turn straight from `(k, k)`
to `(k + 1, k + 1)`, for each `k < N`. -/
def StairFlat {N n : Nat} (F : NearGrid N n) : Prop :=
  ∀ k, k < N →
    Same (plus (hMove F k k) (vMove F (k + 1) k)) (move n (F.rule k k) (F.rule (k + 1) (k + 1)))

/-- The rule treats the two parties alike. -/
def Anonymous {N n : Nat} (F : NearGrid N n) : Prop :=
  ∀ x y, x ≤ N → y ≤ N → F.rule x y = F.rule y x

/-- The rule keeps what the two parties agree on. -/
def Unanimous {n : Nat} (F : NearGrid n n) : Prop := ∀ x, x < n → F.rule x x = x

theorem stairTurns_eq {N n : Nat} (F : NearGrid N n) :
    ∀ k, stairTurns F k = stairSum (hMove F) (vMove F) k
  | 0 => rfl
  | k + 1 => congrArg (fun s => plus s (plus (hMove F k k) (vMove F (k + 1) k))) (stairTurns_eq F k)

theorem rowSum_eq {N n : Nat} (F : NearGrid N n) :
    ∀ m, rowSum (hMove F) 0 m = turns n (fun t => F.rule t 0) m
  | 0 => rfl
  | m + 1 => congrArg (fun s => plus s (hMove F m 0)) (rowSum_eq F m)

theorem colSum_eq {N n : Nat} (F : NearGrid N n) (x : Nat) :
    ∀ m, colSum (vMove F) x m = turns n (fun t => F.rule x t) m
  | 0 => rfl
  | m + 1 => congrArg (fun s => plus s (vMove F x m)) (colSum_eq F x m)

/-- **Turns add, on flat cells, with no condition of fairness.** For a near rule on the torus whose
cells are flat, the outcome's turns along the staircase are alike its turns as the first party goes
round plus its turns as the second party goes round. No anonymity or unanimity is assumed. The
proof is the label law `stair_same_row_then_column` at the outcome's turns, with the last column
read as the first through `turns_congr` and `wrapFirst`. -/
theorem stair_turns_same_row_add_column_of_flat {N n : Nat} (F : NearRule N n)
    (flat : CellsFlat F.toNearGrid) :
    Same (stairTurns F.toNearGrid N) (plus (rowTurns F.toNearGrid) (columnTurns F.toNearGrid)) := by
  have s := stair_same_row_then_column flat
  rw [← stairTurns_eq, rowSum_eq, colSum_eq,
    turns_congr (n := n) (m := N) (w := fun t => F.rule N t) (w' := fun t => F.rule 0 t)
      (fun t ht => F.wrapFirst t ht)] at s
  exact s

/-- Four places walked round a cell: `a, b, c, d, a`. -/
def loop4 (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => a

/-- Three places walked round a triangle: `a, b, c, a`. -/
def loop3 (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => a

theorem loop4_near {n a b c d : Nat} (ab : Near n a b) (bc : Near n b c) (cd : Near n c d)
    (da : Near n d a) : ∀ t, t < 4 → Near n (loop4 a b c d t) (loop4 a b c d (t + 1))
  | 0, _ => ab
  | 1, _ => bc
  | 2, _ => cd
  | 3, _ => da
  | t + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 t))

theorem loop3_near {n a b c : Nat} (ab : Near n a b) (bc : Near n b c) (ca : Near n c a) :
    ∀ t, t < 3 → Near n (loop3 a b c t) (loop3 a b c (t + 1))
  | 0, _ => ab
  | 1, _ => bc
  | 2, _ => ca
  | t + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 t))

theorem loop4_turns (n a b c d : Nat) :
    turns n (loop4 a b c d) 4 =
      plus (plus (plus (plus (0, 0) (move n a b)) (move n b c)) (move n c d)) (move n d a) := rfl

theorem loop3_turns (n a b c : Nat) :
    turns n (loop3 a b c) 3 = plus (plus (plus (0, 0) (move n a b)) (move n b c)) (move n c a) :=
  rfl

/-- **Cells are flat on at least five places.** For any near grid into a cycle of at least five
places, every cell is flat: walked round, a cell is a closed near walk of four steps, shorter than
the cycle (`short_closed_turns_zero`), and its two back steps are swapped turns (`move_reverse`). -/
theorem cells_flat_of_five {N n : Nat} (five : 5 ≤ n) (F : NearGrid N n) : CellsFlat F := by
  intro x y hx hy
  have three : 3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4)) five
  have ab := F.nearFirst x y hx (Nat.le_of_lt hy)
  have bc := F.nearSecond (x + 1) y hx hy
  have dc := F.nearFirst x (y + 1) hx hy
  have ad := F.nearSecond x y (Nat.le_of_lt hx) hy
  have loop := short_closed_turns_zero (loop4_near ab bc dc.symm ad.symm) rfl five
  rw [loop4_turns, move_reverse three dc, move_reverse three ad, plus_zero_left,
    plus_assoc (plus _ _) (swap _) (swap _), swap_plus] at loop
  exact (same_of_loop loop).trans (Integers.Same.of_eq (plus_comm _ _))

/-- **A triangle of near steps on at least four places has no net turn.** For three places pairwise
near on a cycle of at least four, the turn from `a` to `b` plus the turn from `b` to `c` is alike
the turn from `a` to `c`. -/
theorem triangle_same {n a b c : Nat} (four : 4 ≤ n) (ab : Near n a b) (bc : Near n b c)
    (ac : Near n a c) : Same (plus (move n a b) (move n b c)) (move n a c) := by
  have three : 3 ≤ n := Nat.le_trans (Nat.le_succ 3) four
  have loop := short_closed_turns_zero (loop3_near ab bc ac.symm) rfl four
  rw [loop3_turns, move_reverse three ac, plus_zero_left] at loop
  exact same_of_loop loop

/-- **Cells are flat on at least four places, with diagonal nearness.** If moving both parties one
place also moves the outcome at most one place, every cell is flat on a cycle of at least four:
each cell is two triangles (`triangle_same`). -/
theorem cells_flat_of_diagonal {N n : Nat} (four : 4 ≤ n) (F : NearGrid N n)
    (diag : ∀ x y, x < N → y < N → Near n (F.rule x y) (F.rule (x + 1) (y + 1))) :
    CellsFlat F := fun x y hx hy =>
  (triangle_same four (F.nearFirst x y hx (Nat.le_of_lt hy)) (F.nearSecond (x + 1) y hx hy)
      (diag x y hx hy)).trans
    (triangle_same four (F.nearSecond x y (Nat.le_of_lt hx) hy) (F.nearFirst x (y + 1) hx hy)
      (diag x y hx hy)).symm

/-- On at least five places, turns add along the staircase (`stair_turns_same_row_add_column_of_flat`
at `cells_flat_of_five`). -/
theorem stair_turns_same_row_add_column {N n : Nat} (five : 5 ≤ n) (F : NearRule N n) :
    Same (stairTurns F.toNearGrid N) (plus (rowTurns F.toNearGrid) (columnTurns F.toNearGrid)) :=
  stair_turns_same_row_add_column_of_flat F (cells_flat_of_five five F.toNearGrid)

/-! ## The obstruction -/

/-- **Under anonymity, with flat cells, the staircase goes round an even number of times.** For a near rule on the
torus with flat cells that treats the two parties alike, the outcome's turns along the staircase
are alike `(n · (a + a), n · (b + b))`. The column walk is the row walk (`turns_congr`), the row
walk is closed (`closed_turns_whole`), and the turns add (`stair_turns_same_row_add_column_of_flat`).
-/
theorem anonymous_stair_turns_even_of_flat {N n : Nat} (F : NearRule N n)
    (flat : CellsFlat F.toNearGrid) (anon : Anonymous F.toNearGrid) :
    ∃ a b, Same (stairTurns F.toNearGrid N) (n * (a + a), n * (b + b)) := by
  have s := stair_turns_same_row_add_column_of_flat F flat
  have colRow : columnTurns F.toNearGrid = rowTurns F.toNearGrid :=
    turns_congr (fun t ht => anon 0 t (Nat.zero_le N) ht)
  obtain ⟨a, b, row⟩ := closed_turns_whole (n := n) (m := N) (w := fun t => F.rule t 0)
    (fun t ht => F.nearFirst t 0 ht (Nat.zero_le N)) (F.wrapFirst 0 (Nat.zero_le N))
  refine ⟨a, b, ?_⟩
  rw [colRow] at s
  refine s.trans ((row.add row).trans (Integers.Same.of_eq ?_))
  show (n * a + n * a, n * b + n * b) = (n * (a + a), n * (b + b))
  rw [CoreHelpers.mul_add_nat, CoreHelpers.mul_add_nat]

/-- On at least five places, the staircase of an anonymous near rule goes round an even number of
times (`anonymous_stair_turns_even_of_flat` at `cells_flat_of_five`). -/
theorem anonymous_stair_turns_even {N n : Nat} (five : 5 ≤ n) (F : NearRule N n)
    (anon : Anonymous F.toNearGrid) :
    ∃ a b, Same (stairTurns F.toNearGrid N) (n * (a + a), n * (b + b)) :=
  anonymous_stair_turns_even_of_flat F (cells_flat_of_five five F.toNearGrid) anon

theorem stair_same_diagonal_upto {N n : Nat} (F : NearGrid N n) (stair : StairFlat F) :
    ∀ k, k ≤ N → Same (stairTurns F k) (turns n (fun k => F.rule k k) k)
  | 0, _ => Integers.Same.refl _
  | k + 1, le => (stair_same_diagonal_upto F stair k (Nat.le_of_succ_le le)).add (stair k le)

/-- **With flat stairs the staircase turns as the agreed outcomes do.** For any rule on the grid
`0, …, N` whose stairs are flat against the diagonal, the staircase's turns are alike the turns of
the walk of outcomes at agreed pairs `(0, 0), (1, 1), …, (N, N)`. The proof uses no nearness,
although `F`, a `NearGrid`, carries it: it adds the stairs one at a time (`stair_same_diagonal_upto`).
-/
theorem stair_turns_same_diagonal_turns_of_stairFlat {N n : Nat} (F : NearGrid N n)
    (stair : StairFlat F) : Same (stairTurns F N) (turns n (fun k => F.rule k k) N) :=
  stair_same_diagonal_upto F stair N (Nat.le_refl N)

/-- **Stairs are flat on at least four places, where the agreed outcomes form a near walk.** For a
near grid into a cycle of at least four places, if the outcomes at `(k, k)` and `(k + 1, k + 1)` are
near for each `k < N`, each stair and its diagonal step close a triangle of three near steps, which
has no net turn (`triangle_same`). -/
theorem stairFlat_of_four {N n : Nat} (four : 4 ≤ n) (F : NearGrid N n)
    (diag : ∀ k, k < N → Near n (F.rule k k) (F.rule (k + 1) (k + 1))) : StairFlat F :=
  fun k hk => triangle_same four (F.nearFirst k k hk (Nat.le_of_lt hk))
    (F.nearSecond (k + 1) k hk hk) (diag k hk)

/-- **The staircase turns as the agreed outcomes do, on at least four places.** Wherever the
outcomes at agreed pairs form a near walk: `stair_turns_same_diagonal_turns_of_stairFlat` at
`stairFlat_of_four`. -/
theorem stair_turns_same_diagonal_turns {N n : Nat} (four : 4 ≤ n) (F : NearGrid N n)
    (diag : ∀ k, k < N → Near n (F.rule k k) (F.rule (k + 1) (k + 1))) :
    Same (stairTurns F N) (turns n (fun k => F.rule k k) N) :=
  stair_turns_same_diagonal_turns_of_stairFlat F (stairFlat_of_four four F diag)

/-- **Under anonymity, with flat cells and flat stairs, the agreed outcomes go round an even number
of times.** For an anonymous near rule on the torus whose cells and stairs are flat, the walk of
outcomes at agreed pairs has turns alike `(n · (a + a), n · (b + b))`: the even law of
`anonymous_stair_turns_even_of_flat`, carried to the diagonal by
`stair_turns_same_diagonal_turns_of_stairFlat`. On at least four places, where the agreed outcomes
form a near walk, the stairs are flat by `stairFlat_of_four`. Its odd-count form is
`anonymous_diagonal_not_odd_of_flat`. -/
theorem anonymous_diagonal_turns_even_of_flat {N n : Nat} (F : NearRule N n)
    (flat : CellsFlat F.toNearGrid) (stair : StairFlat F.toNearGrid)
    (anon : Anonymous F.toNearGrid) :
    ∃ a b, Same (turns n (fun k => F.rule k k) N) (n * (a + a), n * (b + b)) :=
  match anonymous_stair_turns_even_of_flat F flat anon with
  | ⟨a, b, even⟩ =>
    ⟨a, b, (stair_turns_same_diagonal_turns_of_stairFlat F.toNearGrid stair).symm.trans even⟩

/-- Under unanimity, the outcome where both parties name place `t + 1` is the place after `t`
(read as `0` at the wrap). -/
theorem unanimous_diagonal_next {n : Nat} (F : NearRule n n) (unan : Unanimous F.toNearGrid)
    {t : Nat} (ht : t < n) : F.rule (t + 1) (t + 1) = next n t :=
  match Nat.decEq (t + 1) n with
  | isTrue last =>
    (congrArg (fun z => F.rule z z) last).trans ((F.wrapFirst n (Nat.le_refl n)).trans
      ((F.wrapSecond 0 (Nat.zero_le n)).trans
        ((unan 0 (Nat.lt_of_le_of_lt (Nat.zero_le t) ht)).trans (next_last last).symm)))
  | isFalse notLast =>
    (unan (t + 1) (Nat.lt_of_le_of_ne ht notLast)).trans (next_succ notLast).symm

theorem unanimous_diagonal_upto {n : Nat} (two : 2 ≤ n) (F : NearRule n n)
    (unan : Unanimous F.toNearGrid) :
    ∀ t, t ≤ n → turns n (fun k => F.rule k k) t = (t, 0)
  | 0, _ => rfl
  | t + 1, le => by
    show plus (turns n (fun k => F.rule k k) t) (move n (F.rule t t) (F.rule (t + 1) (t + 1))) =
      (t + 1, 0)
    rw [unanimous_diagonal_upto two F unan t (Nat.le_of_succ_le le), unan t le,
      unanimous_diagonal_next F unan le, move_forward (next_ne two t) rfl]
    rfl

/-- **Under unanimity the agreed outcomes go round exactly once.** For a unanimous near rule on the
torus of a cycle of at least two places, the outcomes at agreed pairs `0, 1, …, n` (place `n` read
as `0`) walk once round: turns `(n, 0)`. -/
theorem unanimous_diagonal_turns_once {n : Nat} (two : 2 ≤ n) (F : NearRule n n)
    (unan : Unanimous F.toNearGrid) : Same (turns n (fun k => F.rule k k) n) (n, 0) :=
  Integers.Same.of_eq (unanimous_diagonal_upto two F unan n (Nat.le_refl n))

/-- Under unanimity the outcomes at agreed pairs form a near walk: each is the place after the
last. -/
theorem unanimous_diagonal_near {n : Nat} (F : NearRule n n) (unan : Unanimous F.toNearGrid) :
    ∀ k, k < n → Near n (F.rule k k) (F.rule (k + 1) (k + 1)) := fun k hk => by
  rw [unan k hk, unanimous_diagonal_next F unan hk]
  exact Or.inr (Or.inl rfl)

/-- **Under anonymity, with flat cells and flat stairs, the agreed outcomes cannot go round an odd
number of times.** For an anonymous near rule on the torus whose cells and stairs are flat, the walk
of outcomes at agreed pairs has turns alike no `(n · j, n · l)` with `j + l` odd. The even law
`anonymous_diagonal_turns_even_of_flat` meets the odd count in the kernel's parity atom
`Kernel.FiniteCounting.two_ne_odd`, after `n` is cancelled by Init's
`Nat.eq_of_mul_eq_mul_left` (its stock copy is `Optimum.mul_left_cancel_of_pos`); `n` is positive
because the rule names a place. Unanimity is the case `j = 1`, `l = 0`
(`no_anonymous_unanimous_of_flat_and_stair`). Keeping agreement up to a rotation or a reflection of
the cycle would be further cases; they are not stated here. -/
theorem anonymous_diagonal_not_odd_of_flat {N n : Nat} (F : NearRule N n)
    (flat : CellsFlat F.toNearGrid) (stair : StairFlat F.toNearGrid)
    (anon : Anonymous F.toNearGrid) {j l c : Nat}
    (odd : j + l = c + c + 1) : ¬ Same (turns n (fun k => F.rule k k) N) (n * j, n * l) :=
  fun goesRound =>
    have pos : 0 < n :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (F.within 0 0 (Nat.zero_le N) (Nat.zero_le N))
    match anonymous_diagonal_turns_even_of_flat F flat stair anon with
    | ⟨a, b, even⟩ =>
      have both : n * j + n * (b + b) = n * (a + a) + n * l := goesRound.symm.trans even
      have balance : j + (b + b) = a + a + l :=
        Nat.eq_of_mul_eq_mul_left pos ((CoreHelpers.mul_add_nat n j (b + b)).trans
          (both.trans (CoreHelpers.mul_add_nat n (a + a) l).symm))
      Kernel.FiniteCounting.two_ne_odd (a + l) (c + b)
        (calc a + l + (a + l) = a + a + (l + l) := Nat.add_add_add_comm a l a l
          _ = a + a + l + l := (Nat.add_assoc (a + a) l l).symm
          _ = j + (b + b) + l := congrArg (· + l) balance.symm
          _ = j + l + (b + b) := Nat.add_right_comm j (b + b) l
          _ = c + c + 1 + (b + b) := congrArg (· + (b + b)) odd
          _ = c + c + (b + b) + 1 := Nat.add_right_comm (c + c) 1 (b + b)
          _ = c + b + (c + b) + 1 := congrArg (· + 1) (Nat.add_add_add_comm c c b b))

/-- **No near rule with flat cells and flat stairs is anonymous and unanimous.** On a cycle of at
least two places, a near rule on the torus whose cells are flat and whose stairs are flat against
the diagonal does not both treat the two parties alike and keep their agreement. Unanimity makes
the agreed outcomes go round once (`unanimous_diagonal_turns_once`), and once is odd
(`anonymous_diagonal_not_odd_of_flat`). Each premise is needed (`flat_and_stair_each_needed`). -/
theorem no_anonymous_unanimous_of_flat_and_stair {n : Nat} (two : 2 ≤ n) (F : NearRule n n)
    (flat : CellsFlat F.toNearGrid) (stair : StairFlat F.toNearGrid) :
    ¬ (Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid) :=
  fun ⟨anon, unan⟩ =>
    have once : Same (turns n (fun k => F.rule k k) n) (n * 1, n * 0) :=
      (unanimous_diagonal_turns_once two F unan).trans
        (Integers.Same.of_eq (congrArg (fun z => (z, 0)) (Nat.mul_one n).symm))
    anonymous_diagonal_not_odd_of_flat F flat stair anon (j := 1) (l := 0) (c := 0) rfl once

/-- **No near rule with flat cells is anonymous and unanimous, on at least four places.** On a
cycle of at least four places, a near rule on the torus whose cells are flat does not both treat the
two parties alike and keep their agreement. Under unanimity the agreed outcomes form a near walk
(`unanimous_diagonal_near`), so the stairs are flat (`stairFlat_of_four`): a case of
`no_anonymous_unanimous_of_flat_and_stair`. Four cannot be lowered to three: there flat cells do
not suffice (`three_places_admit_flat`). -/
theorem no_anonymous_unanimous_of_flat {n : Nat} (four : 4 ≤ n) (F : NearRule n n)
    (flat : CellsFlat F.toNearGrid) : ¬ (Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid) :=
  fun both =>
    no_anonymous_unanimous_of_flat_and_stair (Nat.le_trans (by decide) four) F flat
      (stairFlat_of_four four F.toNearGrid (unanimous_diagonal_near F both.2)) both

/-- **No anonymous, unanimous near rule on at least five places.** On a cycle of at least five
places, no rule on the torus of pairs of places that moves at most one place when one party moves
one place treats the two parties alike and keeps their agreement. A finite, two-party analogue of
Chichilnisky (1980): it is not the continuous theorem, and five is sharp (`four_places_admit`). -/
theorem no_anonymous_unanimous_near_rule {n : Nat} (five : 5 ≤ n) (F : NearRule n n) :
    ¬ (Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid) :=
  no_anonymous_unanimous_of_flat (Nat.le_trans (Nat.le_succ 4) five) F
    (cells_flat_of_five five F.toNearGrid)

/-- **With diagonal nearness, four places suffice.** On a cycle of at least four places, no near
rule on the torus for which moving both parties one place also moves the outcome at most one place
is anonymous and unanimous. A case of `no_anonymous_unanimous_of_flat` through
`cells_flat_of_diagonal`. -/
theorem no_anonymous_unanimous_near_rule_of_diagonal {n : Nat} (four : 4 ≤ n) (F : NearRule n n)
    (diag : ∀ x y, x < n → y < n → Near n (F.rule x y) (F.rule (x + 1) (y + 1))) :
    ¬ (Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid) :=
  no_anonymous_unanimous_of_flat four F (cells_flat_of_diagonal four F.toNearGrid diag)

/-! ## The wall at four places -/

/-- The frozen witness at four places: symmetric, `x` at `(x, x)`, place `4` read as `0`. -/
def fourTable : Nat → Nat → Nat
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 3
  | 3, 2 => 3
  | 3, 3 => 3
  | _, _ => 0

theorem upto_four {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) :
    ∀ x, x ≤ 4 → P x
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | 3, _ => p3
  | 4, _ => p4
  | x + 5, h => absurd h
      (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 x)))

theorem below_four {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) :
    ∀ x, x < 4 → P x
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | 3, _ => p3
  | x + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 x))

theorem four_within : ∀ x, x ≤ 4 → ∀ y, y ≤ 4 → fourTable x y < 4 := by
  apply upto_four <;> apply upto_four <;> decide

theorem four_nearFirst :
    ∀ x, x < 4 → ∀ y, y ≤ 4 → Near 4 (fourTable x y) (fourTable (x + 1) y) := by
  apply below_four <;> apply upto_four <;> decide

theorem four_nearSecond :
    ∀ x, x ≤ 4 → ∀ y, y < 4 → Near 4 (fourTable x y) (fourTable x (y + 1)) := by
  apply upto_four <;> apply below_four <;> decide

theorem four_anon : ∀ x, x ≤ 4 → ∀ y, y ≤ 4 → fourTable x y = fourTable y x := by
  apply upto_four <;> apply upto_four <;> decide

/-- The frozen four-place witness as a near rule on the torus. -/
def fourRule : NearRule 4 4 where
  rule := fourTable
  within x y hx hy := four_within x hx y hy
  nearFirst x y hx hy := four_nearFirst x hx y hy
  nearSecond x y hx hy := four_nearSecond x hx y hy
  wrapFirst y hy := by revert y; apply upto_four <;> decide
  wrapSecond x hx := by revert x; apply upto_four <;> decide

theorem not_same_of_ne {x y : Nat × Nat} (apart : ¬ x.1 + y.2 = y.1 + x.2) : ¬ Same x y := apart

/-- **At four places an anonymous, unanimous near rule exists, with a cell that is not flat.** The
frozen table is a near rule on the torus of the cycle of four places, symmetric and unanimous; its
cell at `(1, 2)` goes once round (right then up `(2, 0)`, up then right `(0, 2)`). So the premise
of five places in `no_anonymous_unanimous_near_rule` and `cells_flat_of_five` cannot be lowered.
Its stairs are flat (`flat_and_stair_each_needed`), so it is the cell premise that fails. -/
theorem four_places_admit :
    ∃ F : NearRule 4 4, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧ ¬ CellsFlat F.toNearGrid :=
  ⟨fourRule, fun x y hx hy => four_anon x hx y hy, by apply below_four <;> decide,
    fun flat => not_same_of_ne (by decide) (flat 1 2 (by decide) (by decide))⟩

/-- The lower of two places on the cycle of three, place `3` read as `0`. -/
def threeTable : Nat → Nat → Nat
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 2, 2 => 2
  | _, _ => 0

theorem upto_three {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) :
    ∀ x, x ≤ 3 → P x
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | 3, _ => p3
  | x + 4, h => absurd h
      (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 x)))

theorem below_three {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) : ∀ x, x < 3 → P x
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | x + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 x))

/-- On the cycle of three places every two places are near. -/
theorem near_three : ∀ u, u < 3 → ∀ v, v < 3 → Near 3 u v := by
  apply below_three <;> apply below_three <;> decide

theorem three_within : ∀ x, x ≤ 3 → ∀ y, y ≤ 3 → threeTable x y < 3 := by
  apply upto_three <;> apply upto_three <;> decide

theorem three_nearFirst :
    ∀ x, x < 3 → ∀ y, y ≤ 3 → Near 3 (threeTable x y) (threeTable (x + 1) y) :=
  fun x hx y hy =>
    near_three _ (three_within x (Nat.le_of_lt hx) y hy) _ (three_within (x + 1) hx y hy)

theorem three_nearSecond :
    ∀ x, x ≤ 3 → ∀ y, y < 3 → Near 3 (threeTable x y) (threeTable x (y + 1)) :=
  fun x hx y hy =>
    near_three _ (three_within x hx y (Nat.le_of_lt hy)) _ (three_within x hx (y + 1) hy)

theorem three_nearBoth :
    ∀ x, x < 3 → ∀ y, y < 3 → Near 3 (threeTable x y) (threeTable (x + 1) (y + 1)) :=
  fun x hx y hy => near_three _ (three_within x (Nat.le_of_lt hx) y (Nat.le_of_lt hy)) _
    (three_within (x + 1) hx (y + 1) hy)

theorem three_anon : ∀ x, x ≤ 3 → ∀ y, y ≤ 3 → threeTable x y = threeTable y x := by
  apply upto_three <;> apply upto_three <;> decide

/-- The lower of two places on three places as a near rule on the torus. -/
def threeRule : NearRule 3 3 where
  rule := threeTable
  within x y hx hy := three_within x hx y hy
  nearFirst x y hx hy := three_nearFirst x hx y hy
  nearSecond x y hx hy := three_nearSecond x hx y hy
  wrapFirst y hy := by revert y; apply upto_three <;> decide
  wrapSecond x hx := by revert x; apply upto_three <;> decide

/-- **At three places an anonymous, unanimous rule is near even with diagonal moves, with a cell
that is not flat.** On the cycle of three places, the lower of the two places (place `3` read as
`0`) is a near rule on the torus, symmetric and unanimous, and moving both parties one place moves
it at most one place; its cell at `(1, 2)` is not flat (right then up `(2, 0)`, up then right
`(0, 1)`). So the premise of four places in `no_anonymous_unanimous_near_rule_of_diagonal` and in
`cells_flat_of_diagonal` cannot be lowered. The wall rests on the cycle of three being complete:
every two of its places are near (`near_three`), so every symmetric, unanimous table on three
places is near in all three directions. -/
theorem three_places_admit_diagonal :
    ∃ F : NearRule 3 3, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      (∀ x y, x < 3 → y < 3 → Near 3 (F.rule x y) (F.rule (x + 1) (y + 1))) ∧
      ¬ CellsFlat F.toNearGrid :=
  ⟨threeRule, fun x y hx hy => three_anon x hx y hy, by apply below_three <;> decide,
    fun x y hx hy => three_nearBoth x hx y hy,
    fun flat => not_same_of_ne (by decide) (flat 1 2 (by decide) (by decide))⟩

/-! ## Each condition is needed -/

theorem natMin_comm (a b : Nat) : CoreHelpers.natMin a b = CoreHelpers.natMin b a :=
  match Nat.le_total a b with
  | .inl ab => (CoreHelpers.natMin_eq_left ab).trans (CoreHelpers.natMin_eq_right ab).symm
  | .inr ba => (CoreHelpers.natMin_eq_right ba).trans (CoreHelpers.natMin_eq_left ba).symm

theorem natMin_step (x y : Nat) :
    CoreHelpers.natMin (x + 1) y = CoreHelpers.natMin x y ∨
      CoreHelpers.natMin (x + 1) y = CoreHelpers.natMin x y + 1 :=
  match Nat.lt_or_ge x y with
  | .inl xy => Or.inr ((CoreHelpers.natMin_eq_left xy).trans
      (congrArg (· + 1) (CoreHelpers.natMin_eq_left (Nat.le_of_lt xy))).symm)
  | .inr yx => Or.inl ((CoreHelpers.natMin_eq_right (Nat.le_succ_of_le yx)).trans
      (CoreHelpers.natMin_eq_right yx).symm)

theorem natMin_step_right (x y : Nat) :
    CoreHelpers.natMin x (y + 1) = CoreHelpers.natMin x y ∨
      CoreHelpers.natMin x (y + 1) = CoreHelpers.natMin x y + 1 := by
  rw [natMin_comm x (y + 1), natMin_comm x y]
  exact natMin_step y x

/-- Clipping at `m` keeps one step near, on the cycle of `m + 1` places. -/
theorem near_natMin {m t t' : Nat} (step : t' = t ∨ t' = t + 1) :
    Near (m + 1) (CoreHelpers.natMin t m) (CoreHelpers.natMin t' m) :=
  match step with
  | .inl e => Or.inl (congrArg (fun z => CoreHelpers.natMin z m) e)
  | .inr e => match natMin_step t m with
    | .inl same => Or.inl ((congrArg (fun z => CoreHelpers.natMin z m) e).trans same)
    | .inr up =>
      have le : CoreHelpers.natMin t m + 1 ≤ m :=
        Nat.le_trans (Nat.le_of_eq up.symm) (CoreHelpers.natMin_le_right (t + 1) m)
      have notLast : ¬ CoreHelpers.natMin t m + 1 = m + 1 := fun e' =>
        Nat.not_succ_le_self m (Eq.subst (motive := fun z => z ≤ m) e' le)
      Or.inr (Or.inl ((congrArg (fun z => CoreHelpers.natMin z m) e).trans
        (up.trans (next_succ notLast).symm)))

/-- The cycle of `m + 1` places cut open at the seam between `m` and `0`: the lower of the two
places, clipped at `m`, with no wraps. -/
def cutGrid (m : Nat) : NearGrid (m + 1) (m + 1) where
  rule x y := CoreHelpers.natMin (CoreHelpers.natMin x y) m
  within _ _ _ _ := Nat.lt_succ_of_le (CoreHelpers.natMin_le_right _ m)
  nearFirst x y _ _ := near_natMin (natMin_step x y)
  nearSecond x y _ _ := near_natMin (natMin_step_right x y)

/-- **Cut open, the cycle admits a fair aggregation.** On `m + 1` places with `1 ≤ m`, the lower of
the two places (clipped at `m`) is an anonymous, unanimous near rule on the grid, and it does not
read place `m + 1` as place `0` (at the second party's place `1`). -/
theorem cut_wall {m : Nat} (one : 1 ≤ m) :
    ∃ G : NearGrid (m + 1) (m + 1), Anonymous G ∧ Unanimous G ∧
      ¬ ∀ y, y ≤ m + 1 → G.rule (m + 1) y = G.rule 0 y :=
  ⟨cutGrid m,
    fun x y _ _ => congrArg (fun z => CoreHelpers.natMin z m) (natMin_comm x y),
    fun x hx => (congrArg (fun z => CoreHelpers.natMin z m)
        (CoreHelpers.natMin_eq_left (Nat.le_refl x))).trans
      (CoreHelpers.natMin_eq_left (Nat.le_of_lt_succ hx)),
    fun wrap =>
      have e := wrap 1 (Nat.succ_le_succ (Nat.zero_le m))
      have l : CoreHelpers.natMin (CoreHelpers.natMin (m + 1) 1) m = 1 :=
        (congrArg (fun z => CoreHelpers.natMin z m)
            (CoreHelpers.natMin_eq_right (Nat.succ_le_succ (Nat.zero_le m)))).trans
          (CoreHelpers.natMin_eq_left one)
      have r : CoreHelpers.natMin (CoreHelpers.natMin 0 1) m = 0 :=
        (congrArg (fun z => CoreHelpers.natMin z m) (CoreHelpers.natMin_eq_left (Nat.zero_le 1))).trans
          (CoreHelpers.natMin_eq_left (Nat.zero_le m))
      absurd (l.symm.trans (e.trans r)) (by decide)⟩

/-- The first party decides (place `n` read as `0`). -/
def chairRule {n : Nat} (pos : 0 < n) : NearRule n n where
  rule x _ := if x = n then 0 else x
  within x _ hx _ := by
    show (if x = n then 0 else x) < n
    match Nat.decEq x n with
    | isTrue e => rw [if_pos e]; exact pos
    | isFalse ne => rw [if_neg ne]; exact Nat.lt_of_le_of_ne hx ne
  nearFirst x _ hx _ := by
    show Near n (if x = n then 0 else x) (if x + 1 = n then 0 else x + 1)
    rw [if_neg (Nat.ne_of_lt hx)]
    exact Or.inr (Or.inl rfl)
  nearSecond _ _ _ _ := Or.inl rfl
  wrapFirst _ _ := by
    show (if n = n then 0 else n) = (if 0 = n then 0 else 0)
    rw [if_pos rfl, if_neg (Nat.ne_of_lt pos)]
  wrapSecond _ _ := rfl

/-- **A chair is near and unanimous, not anonymous.** -/
theorem chair_wall {n : Nat} (one : 1 < n) :
    ∃ F : NearRule n n, Unanimous F.toNearGrid ∧ ¬ Anonymous F.toNearGrid := by
  have pos : 0 < n := Nat.lt_trans Nat.zero_lt_one one
  refine ⟨chairRule pos, fun x hx => ?_, fun anon => ?_⟩
  · show (if x = n then 0 else x) = x
    rw [if_neg (Nat.ne_of_lt hx)]
  · have e : (if 0 = n then 0 else 0) = (if 1 = n then 0 else 1) :=
      anon 0 1 (Nat.zero_le n) (Nat.le_of_lt one)
    rw [if_neg (Nat.ne_of_lt pos), if_neg (Nat.ne_of_lt one)] at e
    exact absurd e (by decide)

/-- A fixed place: always `0`. -/
def fixedRule {n : Nat} (pos : 0 < n) : NearRule n n where
  rule _ _ := 0
  within _ _ _ _ := pos
  nearFirst _ _ _ _ := Or.inl rfl
  nearSecond _ _ _ _ := Or.inl rfl
  wrapFirst _ _ := rfl
  wrapSecond _ _ := rfl

/-- **A fixed place is near and anonymous, not unanimous.** -/
theorem fixed_wall {n : Nat} (one : 1 < n) :
    ∃ F : NearRule n n, Anonymous F.toNearGrid ∧ ¬ Unanimous F.toNearGrid :=
  ⟨fixedRule (Nat.lt_trans Nat.zero_lt_one one), fun _ _ _ _ => rfl,
    fun unan => absurd (unan 1 one) (by decide : ¬ (0 : Nat) = 1)⟩

/-- The lower of the two places, place `n` read as `0` in either argument. -/
def jumpRule (n x y : Nat) : Nat :=
  CoreHelpers.natMin (if x = n then 0 else x) (if y = n then 0 else y)

theorem not_near_two_zero (k : Nat) : ¬ Near (k + 5) 2 0 := fun near =>
  have three : ¬ 2 + 1 = k + 5 :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 5 k))
  have one : ¬ 0 + 1 = k + 5 :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 5 k))
  match (near : 0 = 2 ∨ 0 = next (k + 5) 2 ∨ 2 = next (k + 5) 0) with
  | Or.inl e => absurd e (by decide)
  | Or.inr (Or.inl e) => absurd (e.trans (next_succ three)) (by decide)
  | Or.inr (Or.inr e) => absurd (e.trans (next_succ one)) (by decide)

/-- **With the wraps, an anonymous unanimous rule exists, and it jumps.** On `k + 5` places, the
lower of the two places with place `n` read as `0` is symmetric, unanimous, below `n` and reads
place `n` as `0`; it is not near: from `(2, n - 1)` to `(2, n)` it goes from `2` to `0`. By
`no_anonymous_unanimous_near_rule`, every such rule jumps somewhere. -/
theorem jump_wall (k : Nat) :
    ∃ rule : Nat → Nat → Nat, (∀ x y, rule x y = rule y x) ∧
      (∀ x, x < k + 5 → rule x x = x) ∧
      (∀ x y, x ≤ k + 5 → y ≤ k + 5 → rule x y < k + 5) ∧
      (∀ y, rule (k + 5) y = rule 0 y) ∧ (∀ x, rule x (k + 5) = rule x 0) ∧
      ¬ ∀ x y, x ≤ k + 5 → y < k + 5 → Near (k + 5) (rule x y) (rule x (y + 1)) :=
  have zero : ¬ 0 = k + 5 := Nat.ne_of_lt (Nat.zero_lt_succ _)
  have two : ¬ 2 = k + 5 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 5 k))
  have below : ∀ y, y ≤ k + 5 → (if y = k + 5 then 0 else y) < k + 5 := fun y hy => by
    match Nat.decEq y (k + 5) with
    | isTrue e => rw [if_pos e]; exact Nat.zero_lt_succ _
    | isFalse ne => rw [if_neg ne]; exact Nat.lt_of_le_of_ne hy ne
  ⟨jumpRule (k + 5), fun _ _ => natMin_comm _ _,
    fun x hx => by
      show CoreHelpers.natMin (if x = k + 5 then 0 else x) (if x = k + 5 then 0 else x) = x
      rw [if_neg (Nat.ne_of_lt hx)]
      exact CoreHelpers.natMin_eq_left (Nat.le_refl x),
    fun _ y _ hy => Nat.lt_of_le_of_lt (CoreHelpers.natMin_le_right _ _) (below y hy),
    fun y => by
      show CoreHelpers.natMin (if k + 5 = k + 5 then 0 else k + 5) _ =
        CoreHelpers.natMin (if 0 = k + 5 then 0 else 0) _
      rw [if_pos rfl, if_neg zero],
    fun x => by
      show CoreHelpers.natMin _ (if k + 5 = k + 5 then 0 else k + 5) =
        CoreHelpers.natMin _ (if 0 = k + 5 then 0 else 0)
      rw [if_pos rfl, if_neg zero],
    fun nearAll =>
      have e := nearAll 2 (k + 4) (Nat.le_trans (by decide) (Nat.le_add_left 5 k))
        (Nat.lt_succ_self (k + 4))
      have v1 : jumpRule (k + 5) 2 (k + 4) = 2 := by
        show CoreHelpers.natMin (if 2 = k + 5 then 0 else 2)
          (if k + 4 = k + 5 then 0 else k + 4) = 2
        rw [if_neg two, if_neg (Nat.ne_of_lt (Nat.lt_succ_self (k + 4)))]
        exact CoreHelpers.natMin_eq_left (Nat.le_trans (by decide) (Nat.le_add_left 4 k))
      have v2 : jumpRule (k + 5) 2 (k + 4 + 1) = 0 := by
        show CoreHelpers.natMin (if 2 = k + 5 then 0 else 2) (if k + 5 = k + 5 then 0 else k + 5) = 0
        rw [if_neg two, if_pos rfl]
        exact CoreHelpers.natMin_eq_right (Nat.zero_le 2)
      not_near_two_zero k
        (Eq.subst (motive := fun z => Near (k + 5) z 0) v1
          (Eq.subst (motive := fun z => Near (k + 5) (jumpRule (k + 5) 2 (k + 4)) z) v2 e))⟩

/-- **Each condition is needed.** On a cycle of at least five places: a near rule on the torus that
is unanimous but not anonymous (a chair); one that is anonymous but not unanimous (a fixed place);
a near rule on the grid, anonymous and unanimous, that does not read place `n` as place `0` (the
cycle cut open at one seam); and a rule that is symmetric, unanimous, below `n` and wrapped but not
near. The last only shows that such rules exist: by `no_anonymous_unanimous_near_rule` every one of
them fails nearness. -/
theorem each_condition_needed {n : Nat} (five : 5 ≤ n) :
    (∃ F : NearRule n n, Unanimous F.toNearGrid ∧ ¬ Anonymous F.toNearGrid) ∧
    (∃ F : NearRule n n, Anonymous F.toNearGrid ∧ ¬ Unanimous F.toNearGrid) ∧
    (∃ G : NearGrid n n, Anonymous G ∧ Unanimous G ∧ ¬ ∀ y, y ≤ n → G.rule n y = G.rule 0 y) ∧
    (∃ rule : Nat → Nat → Nat, (∀ x y, rule x y = rule y x) ∧ (∀ x, x < n → rule x x = x) ∧
      (∀ x y, x ≤ n → y ≤ n → rule x y < n) ∧ (∀ y, rule n y = rule 0 y) ∧
      (∀ x, rule x n = rule x 0) ∧
      ¬ ∀ x y, x ≤ n → y < n → Near n (rule x y) (rule x (y + 1))) :=
  match exists_add_of_le five with
  | ⟨k, e⟩ => by
    subst e
    have one : 1 < k + 5 := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 5 k)
    exact ⟨chair_wall one, fixed_wall one,
      cut_wall (m := k + 4) (Nat.le_trans (by decide) (Nat.le_add_left 4 k)), jump_wall k⟩

/-! ## Exactly where such rules exist -/

/-- `x` where both parties name `x` on the cycle of three places, `0` elsewhere (place `3` read as
`0`). -/
def flatThreeTable : Nat → Nat → Nat
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 0

theorem flatThree_within : ∀ x, x ≤ 3 → ∀ y, y ≤ 3 → flatThreeTable x y < 3 := by
  apply upto_three <;> apply upto_three <;> decide

/-- The agreed place where the parties agree, else place `0`, as a near rule on the torus of the
cycle of three places (near because every two of its places are near, `near_three`). -/
def flatThreeRule : NearRule 3 3 where
  rule := flatThreeTable
  within x y hx hy := flatThree_within x hx y hy
  nearFirst x y hx hy :=
    near_three _ (flatThree_within x (Nat.le_of_lt hx) y hy) _ (flatThree_within (x + 1) hx y hy)
  nearSecond x y hx hy :=
    near_three _ (flatThree_within x hx y (Nat.le_of_lt hy)) _ (flatThree_within x hx (y + 1) hy)
  wrapFirst y hy := by revert y; apply upto_three <;> decide
  wrapSecond x hx := by revert x; apply upto_three <;> decide

theorem flatThree_cells : ∀ x, x < 3 → ∀ y, y < 3 →
    Same (plus (hMove flatThreeRule.toNearGrid x y) (vMove flatThreeRule.toNearGrid (x + 1) y))
      (plus (vMove flatThreeRule.toNearGrid x y) (hMove flatThreeRule.toNearGrid x (y + 1))) := by
  apply below_three <;> apply below_three <;> decide

theorem flatThree_anon : ∀ x, x ≤ 3 → ∀ y, y ≤ 3 → flatThreeTable x y = flatThreeTable y x := by
  apply upto_three <;> apply upto_three <;> decide

/-- **At three places flat cells do not suffice.** On the cycle of three places, the agreed place
where the parties agree and place `0` elsewhere is an anonymous, unanimous near rule on the torus
whose every cell is flat; its stair at `1` is not flat against the diagonal (the stair turns
`(0, 2)`, the diagonal step `(1, 0)`). Its staircase turns `(2, 2)`, no net turn, while its agreed
outcomes go once round. So the premise of four places in `no_anonymous_unanimous_of_flat`
cannot be lowered to three, and flat stairs are a condition beside flat cells. -/
theorem three_places_admit_flat :
    ∃ F : NearRule 3 3, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      CellsFlat F.toNearGrid ∧ ¬ StairFlat F.toNearGrid :=
  ⟨flatThreeRule, fun x y hx hy => flatThree_anon x hx y hy, by apply below_three <;> decide,
    fun x y hx hy => flatThree_cells x hx y hy,
    fun stair => not_same_of_ne (by decide) (stair 1 (by decide))⟩

/-- The fixed place on the cycle of one place. -/
def oneRule : NearRule 1 1 := fixedRule Nat.zero_lt_one

theorem one_anon : Anonymous oneRule.toNearGrid := fun _ _ _ _ => rfl

theorem one_unan : Unanimous oneRule.toNearGrid := fun x hx =>
  match x, hx with
  | 0, _ => rfl
  | k + 1, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 k))

theorem one_flat : CellsFlat oneRule.toNearGrid := fun _ _ _ _ => Integers.Same.refl _

theorem one_stair : StairFlat oneRule.toNearGrid := fun _ _ =>
  show Same (plus (move 1 0 0) (move 1 0 0)) (move 1 0 0) by decide

/-- **Each premise of `no_anonymous_unanimous_of_flat_and_stair` is needed.** An anonymous,
unanimous near rule on the torus exists with flat stairs and a cell that is not flat (four places,
the frozen table of `four_places_admit`, whose stairs are flat by `stairFlat_of_four`), with flat
cells and a stair that is not flat (three places, `three_places_admit_flat`), and with both flat
(one place, the fixed place). -/
theorem flat_and_stair_each_needed :
    (∃ F : NearRule 4 4, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      StairFlat F.toNearGrid ∧ ¬ CellsFlat F.toNearGrid) ∧
    (∃ F : NearRule 3 3, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      CellsFlat F.toNearGrid ∧ ¬ StairFlat F.toNearGrid) ∧
    (∃ F : NearRule 1 1, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      CellsFlat F.toNearGrid ∧ StairFlat F.toNearGrid) :=
  ⟨(match four_places_admit with
    | ⟨F, anon, unan, unflat⟩ =>
      ⟨F, anon, unan,
        stairFlat_of_four (Nat.le_refl 4) F.toNearGrid (unanimous_diagonal_near F unan), unflat⟩),
    three_places_admit_flat, ⟨oneRule, one_anon, one_unan, one_flat, one_stair⟩⟩

/-- **Without flat cells an anonymous staircase can go round once.** The four-place table of
`four_places_admit` is anonymous, and its staircase has turns alike `(4, 0)`, once round. That
`(4, 0)` is not of the form `(4 · (a + a), 4 · (b + b))`, so that `anonymous_stair_turns_even_of_flat`
needs its flat-cells premise, is argued by hand and not stated here. Its stairs are flat
(`stairFlat_of_four`), so the staircase turns as the agreed outcomes do
(`stair_turns_same_diagonal_turns_of_stairFlat`), and these go round once under unanimity
(`unanimous_diagonal_turns_once`). -/
theorem four_stair_turns_once :
    Anonymous fourRule.toNearGrid ∧ Same (stairTurns fourRule.toNearGrid 4) (4, 0) :=
  have unan : Unanimous fourRule.toNearGrid := by apply below_four <;> decide
  ⟨fun x y hx hy => four_anon x hx y hy,
    (stair_turns_same_diagonal_turns_of_stairFlat fourRule.toNearGrid
      (stairFlat_of_four (Nat.le_refl 4) fourRule.toNearGrid
        (unanimous_diagonal_near fourRule unan))).trans
      (unanimous_diagonal_turns_once (by decide) fourRule unan)⟩

/-- The agreed place where the parties agree on place `1`, else place `0`, on the cycle of two
places (place `2` read as `0`). -/
def twoTable : Nat → Nat → Nat
  | 1, 1 => 1
  | _, _ => 0

theorem upto_two {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) : ∀ x, x ≤ 2 → P x
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | x + 3, h => absurd h
      (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 x)))

theorem below_two {P : Nat → Prop} (p0 : P 0) (p1 : P 1) : ∀ x, x < 2 → P x
  | 0, _ => p0
  | 1, _ => p1
  | x + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 x))

/-- On the cycle of two places the two places are near. -/
theorem near_two : ∀ u, u < 2 → ∀ v, v < 2 → Near 2 u v := by
  apply below_two <;> apply below_two <;> decide

theorem two_within : ∀ x, x ≤ 2 → ∀ y, y ≤ 2 → twoTable x y < 2 := by
  apply upto_two <;> apply upto_two <;> decide

theorem two_anon : ∀ x, x ≤ 2 → ∀ y, y ≤ 2 → twoTable x y = twoTable y x := by
  apply upto_two <;> apply upto_two <;> decide

/-- `twoTable` as a near rule on the torus of the cycle of two places. -/
def twoRule : NearRule 2 2 where
  rule := twoTable
  within x y hx hy := two_within x hx y hy
  nearFirst x y hx hy :=
    near_two _ (two_within x (Nat.le_of_lt hx) y hy) _ (two_within (x + 1) hx y hy)
  nearSecond x y hx hy :=
    near_two _ (two_within x hx y (Nat.le_of_lt hy)) _ (two_within x hx (y + 1) hy)
  wrapFirst y hy := by revert y; apply upto_two <;> decide
  wrapSecond x hx := by revert x; apply upto_two <;> decide

theorem two_diag :
    ∀ x y, x < 2 → y < 2 → Near 2 (twoRule.rule x y) (twoRule.rule (x + 1) (y + 1)) :=
  fun x y hx hy => near_two _ (two_within x (Nat.le_of_lt hx) y (Nat.le_of_lt hy)) _
    (two_within (x + 1) hx (y + 1) hy)

/-- **An anonymous, unanimous near rule exists exactly on one to four places.** On the torus of the
cycle of `n` places, a near rule that treats the two parties alike and keeps their agreement exists
if and only if `1 ≤ n` and `n ≤ 4`. At `0` no rule exists at all (`NearGrid`'s `within` asks for a
place below `0`); from five places, none by `no_anonymous_unanimous_near_rule`; at one place the
fixed place, at two `twoRule`, at three and four the rules of `three_places_admit_diagonal` and
`four_places_admit`. -/
theorem anonymous_unanimous_near_exists_iff {n : Nat} :
    (∃ F : NearRule n n, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid) ↔ 1 ≤ n ∧ n ≤ 4 :=
  ⟨fun ⟨F, anon, unan⟩ =>
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (F.within 0 0 (Nat.zero_le n) (Nat.zero_le n)),
      match Nat.lt_or_ge 4 n with
      | .inl five => False.elim (no_anonymous_unanimous_near_rule five F ⟨anon, unan⟩)
      | .inr le => le⟩,
    fun ⟨one, le⟩ => match n, one, le with
      | 0, one, _ => absurd one (by decide)
      | 1, _, _ => ⟨oneRule, one_anon, one_unan⟩
      | 2, _, _ => ⟨twoRule, fun x y hx hy => two_anon x hx y hy, by apply below_two <;> decide⟩
      | 3, _, _ => (match three_places_admit_diagonal with
        | ⟨F, anon, unan, _, _⟩ => ⟨F, anon, unan⟩)
      | 4, _, _ => (match four_places_admit with
        | ⟨F, anon, unan, _⟩ => ⟨F, anon, unan⟩)
      | k + 5, _, le => absurd le
          (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 k)))⟩

/-- **With diagonal nearness, such a rule exists exactly on one to three places.** On the torus of
the cycle of `n` places, a near rule that treats the two parties alike, keeps their agreement and
moves at most one place when both parties move one place exists if and only if `1 ≤ n` and
`n ≤ 3`. From four places none, by `no_anonymous_unanimous_near_rule_of_diagonal`; at one, two and
three places the fixed place, `twoRule` and the rule of `three_places_admit_diagonal`. -/
theorem anonymous_unanimous_diagonal_near_exists_iff {n : Nat} :
    (∃ F : NearRule n n, Anonymous F.toNearGrid ∧ Unanimous F.toNearGrid ∧
      ∀ x y, x < n → y < n → Near n (F.rule x y) (F.rule (x + 1) (y + 1))) ↔ 1 ≤ n ∧ n ≤ 3 :=
  ⟨fun ⟨F, anon, unan, diag⟩ =>
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (F.within 0 0 (Nat.zero_le n) (Nat.zero_le n)),
      match Nat.lt_or_ge 3 n with
      | .inl four =>
        False.elim (no_anonymous_unanimous_near_rule_of_diagonal four F diag ⟨anon, unan⟩)
      | .inr le => le⟩,
    fun ⟨one, le⟩ => match n, one, le with
      | 0, one, _ => absurd one (by decide)
      | 1, _, _ => ⟨oneRule, one_anon, one_unan, fun _ _ _ _ => Or.inl rfl⟩
      | 2, _, _ =>
        ⟨twoRule, fun x y hx hy => two_anon x hx y hy, by apply below_two <;> decide, two_diag⟩
      | 3, _, _ => (match three_places_admit_diagonal with
        | ⟨F, anon, unan, diag, _⟩ => ⟨F, anon, unan, diag⟩)
      | k + 4, _, le => absurd le
          (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 k)))⟩

end CircleAggregation

end Becoming
