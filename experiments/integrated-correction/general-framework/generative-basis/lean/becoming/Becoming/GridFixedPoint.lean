import Becoming.CircleAggregation
import Becoming.Population
import Becoming.CausalGrowth

/-!
# A nearly fixed cell in two dimensions (`Becoming.GridFixedPoint`)

A map of the grid square `{0, …, N}²` to itself, in which one step along an axis changes each
coordinate of the image by at most one (so the image of an axis neighbour may be a diagonal
neighbour), has a point that it moves by at most one in each coordinate (`nearly_fixed_point`).
One is the least bound for every `N ≥ 1`: a map of this kind with no fixed point exists exactly
when `1 ≤ N` (`fixed_free_iff`, the shift `shiftMap`; `one_is_least`); at `N = 0` the one point is
fixed. The proof is the circle lane's
degree argument, run on the grid of quadrant labels, through statements that each stand alone.

* **Green's identity under the two sides law.** For any edge labels on a rectangle of the grid
  with its corner at the origin (any other by shifting the labels), bottom then right is alike
  left then top plus the sum of the cell turns (`CircleAggregation.green_identity`). This module's two sides law `boundary_same_of_flat` (on
  flat cells, bottom then right is alike left then top) is its flat case on the square, a call of
  `CircleAggregation.flat_square_sides`. The same flat case, on a strip one column wide, is the
  lemma under the circle lane's path law: on flat cells the sum along any up-and-right lattice
  path from `(x, y)` to a point `(x', y')` inside the grid, added to the potential at `(x, y)`, is
  alike the potential at `(x', y')` (`CircleAggregation.path_potential`,
  `CircleAggregation.path_independent`). The circle lane's staircase law
  `stair_same_row_then_column`, the lemma under its two-party obstruction
  (`anonymous_stair_turns_even_of_flat`), is a call of the path law at the staircase path. So the
  two sides law and the obstruction rest on one law, `CircleAggregation.flat_rectangle_sides`.
* **The degree law of a grid square.** For a near grid on a cycle of at least three places, flat
  or not, the walk once round the boundary, top and left sides walked backwards (`turns_reverse`,
  from `move_reverse`), is alike the sum of the cell turns (`boundary_cell_sum`, from
  `CircleAggregation.rectangle_turns`). With flat cells every cell turn is alike zero, so the
  walk turns zero times (`boundary_turns_zero_of_flat`). So a
  boundary walk that turns has a cell that is not flat, found by a bounded search
  (`unflat_cell_of_boundary_turns`, and `unflat_cell_of_sides` in the two-sides form). At two places
  the walk form fails (`boundary_needs_three_places`; the step back is not the swapped turn,
  `move_reverse_fails_two`).
* **A cell that is not flat, on four places.** A closed near walk of `n` steps on the cycle of `n`
  places that is not alike zero goes round exactly once (`closed_turns_once`, from
  `closed_turns_whole`); a cell on four places is such a walk (`unflat_cell_once`, beside the main
  chain). Its corners carry all four places (`unflat_cell_all_places`, a finite check).
* **A sign-change cell (a grid form of Poincaré–Miranda).** Two integer readings `u`, `v` on the
  grid, as difference pairs, with `u` not above zero on the left side and not below on the right,
  `v` not above zero on the bottom and not below on the top, and quadrant labels near at
  neighbours: some point of the left side is a common zero, or some cell is not flat and carries all
  four quadrants (`zero_or_sign_change_cell`). Without a common zero on the left side, the second
  holds (`sign_change_cell`). The boundary walk goes round once (`side_turns`, `winding_once`).
  Walls: without nearness it fails (`near_labels_needed`); with both readings zero everywhere every
  cell is flat (`common_zero_needed`).
* **A point where both readings are small.** If the readings satisfy the side conditions and along
  a step in `x` the reading `u` rises by zero to two and `v` changes by at most one, and along a step
  in `y` `v` rises by zero to two and `u` changes by at most one, then some point has both readings
  within one of zero (`small_readings_point`). If none had, the quadrant labels would be near and
  every cell flat (`nearX_of_bands`, `nearY_of_bands`, `cellFlat_of_bands`: finite checks over the
  readings clamped to `-2, …, 2`, evaluated by the kernel), against `sign_change_cell`. The nearly
  fixed point is its case at `u = x - first`, `v = y - second` (`nearly_fixed_point`).
* **One dimension.** A map of `{0, …, N}` to itself that changes by at most one per step moves some
  point by at most one (`nearly_fixed_on_line`, by the core's `rises_between` at the mark of
  `F x < x`); it is also the case of the grid theorem with the second coordinate kept
  (`nearly_fixed_on_line_of_grid`). The one-dimensional Sperner parity (`Equilibria.sperner_one`)
  is the neighbour, cited and not called.

A reading, marked as one: a regulator whose response moves at most one step when its situation
moves one step along an axis, and which keeps the situation inside the square, has some situation
it leaves nearly as it found it. Whether an actual regulator meets the premises is not claimed.

Not proved here. Dimensions above two (a longer induction on the cube's faces); exact fixed points
of continuous maps over the reals, which is not provable without a classical principle (already the
one-dimensional intermediate value theorem is equivalent to LLPO; cited, not proved here); the
limit passage from grids to continuous maps; Kakutani's theorem; Nash equilibria beyond the stock's
two-by-two games.

Since proved elsewhere. Outside the core, `PlaneFixedPoint` takes the passage for the unit square,
with the three standard axioms: two continuous real readings with the four side conditions have a
common zero, and every continuous map of the square to itself has a fixed point
(`poincare_miranda_square`, `brouwer_square`, through `zero_or_sign_change_cell`).
`Becoming.GridSperner` reads Sperner's lemma off the same boundary walk for one triangulation: on
the standard triangulation of the right triangle `x + y ≤ N`, with labels in three values, the three
corners labelled differently and each side carrying only its two corners' labels, the number of
small triangles carrying all three labels is odd (`triangle_sperner`).

No premise beyond those stated; every declaration has an empty axiom report.
-/

namespace Becoming

namespace GridFixedPoint

open Becoming.Integers (Same plus swap)
open Becoming.CircleAggregation

/-- Whether two difference pairs are alike is decided by one equation of naturals. Local, as in the
circle lane. -/
local instance decidableSame (x y : Nat × Nat) : Decidable (Same x y) :=
  inferInstanceAs (Decidable (x.1 + y.2 = y.1 + x.2))

/-! ## Walks: the first step, and a walk taken backwards -/

/-- The turns of a walk are its first step followed by the turns of the rest. -/
theorem turns_cons (n : Nat) (w : Nat → Nat) :
    ∀ m, turns n w (m + 1) = plus (move n (w 0) (w 1)) (turns n (fun t => w (t + 1)) m)
  | 0 => plus_comm (0, 0) (move n (w 0) (w 1))
  | m + 1 =>
    (congrArg (fun s => plus s (move n (w (m + 1)) (w (m + 1 + 1)))) (turns_cons n w m)).trans
      (plus_assoc _ _ _)

/-- **A near walk taken backwards turns the swapped way.** On a cycle of at least three places, the
walk `w m, w (m - 1), …, w 0` has turns alike the swap of the turns of `w 0, …, w m`. Each step is
`move_reverse`. -/
theorem turns_reverse {n : Nat} (three : 3 ≤ n) :
    ∀ {m : Nat} {w : Nat → Nat}, (∀ t, t < m → Near n (w t) (w (t + 1))) →
      Same (turns n (fun t => w (m - t)) m) (swap (turns n w m))
  | 0, _, _ => show Same (0, 0) (0, 0) from Integers.Same.refl _
  | m + 1, w, near => by
    have ih := @turns_reverse n three m w (fun t ht => near t (Nat.lt_succ_of_lt ht))
    have back : move n (w (m + 1)) (w m) = swap (move n (w m) (w (m + 1))) :=
      move_reverse three (near m (Nat.lt_succ_self m))
    have shift : turns n (fun t => w (m + 1 - (t + 1))) m = turns n (fun t => w (m - t)) m :=
      turns_congr (fun t _ => congrArg w (Naturals.succ_sub_succ m t))
    have r1 : w (m + 1 - 1) = w m := congrArg w (Naturals.add_sub_cancel m 1)
    have cons := turns_cons n (fun t => w (m + 1 - t)) m
    rw [r1, shift] at cons
    rw [cons]
    show Same (plus (move n (w (m + 1)) (w m)) (turns n (fun t => w (m - t)) m))
      (swap (plus (turns n w m) (move n (w m) (w (m + 1)))))
    rw [back, plus_comm (turns n w m), ← swap_plus]
    exact (Integers.Same.refl _).add ih


/-! ## The two sides of a grid square, from Green's identity -/

/-- **The degree law of a grid square, for any edge labels.** If every cell of the grid
`0, …, N` is flat for the labels `h` (rightward) and `v` (upward), the sum along the bottom row
and then up the last column is alike the sum up the first column and then along the top row.
A call of `CircleAggregation.flat_square_sides`, the flat case of Green's identity on the
square. -/
theorem boundary_same_of_flat {N : Nat} {h v : Nat → Nat → Nat × Nat} (flat : Flat N h v) :
    Same (plus (rowSum h 0 N) (colSum v N N)) (plus (colSum v 0 N) (rowSum h N N)) :=
  flat_square_sides flat

/-! ## The degree law of a near grid -/
/-- Row sums along row `y` of a near grid are the outcome's turns along that row. -/
theorem rowSum_eq_at {N n : Nat} (F : NearGrid N n) (y : Nat) :
    ∀ m, rowSum (hMove F) y m = turns n (fun t => F.rule t y) m
  | 0 => rfl
  | m + 1 => congrArg (fun s => plus s (hMove F m y)) (rowSum_eq_at F y m)

/-- The turns along the bottom side, from `(0, 0)` to `(N, 0)`. -/
def bottomTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule t 0) N

/-- The turns up the right side, from `(N, 0)` to `(N, N)`. -/
def rightTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule N t) N

/-- The turns up the left side, from `(0, 0)` to `(0, N)`. -/
def leftTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule 0 t) N

/-- The turns along the top side, from `(0, N)` to `(N, N)`. -/
def topTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat := turns n (fun t => F.rule t N) N

/-- The turns of the walk once round the boundary, counterclockwise: along the bottom, up the
right side, back along the top from `(N, N)` to `(0, N)`, and down the left side to `(0, 0)`. -/
def boundaryTurns {N n : Nat} (F : NearGrid N n) : Nat × Nat :=
  plus (plus (bottomTurns F) (rightTurns F))
    (plus (turns n (fun t => F.rule (N - t) N) N) (turns n (fun t => F.rule 0 (N - t)) N))

/-- The cell at `(x, y)` is flat: right then up is alike up then right. -/
def CellFlatAt {N n : Nat} (F : NearGrid N n) (x y : Nat) : Prop :=
  Same (plus (hMove F x y) (vMove F (x + 1) y)) (plus (vMove F x y) (hMove F x (y + 1)))

instance decidableCellFlatAt {N n : Nat} (F : NearGrid N n) (x y : Nat) :
    Decidable (CellFlatAt F x y) :=
  inferInstanceAs (Decidable (Same _ _))

/-- **Two ways round a near grid with flat cells turn alike.** For a near grid whose cells are all
flat, the outcome's turns along the bottom and up the right side are alike its turns up the left
side and along the top. `boundary_same_of_flat` at the outcome's turns. -/
theorem sides_same_of_flat {N n : Nat} (F : NearGrid N n) (flat : CellsFlat F) :
    Same (plus (bottomTurns F) (rightTurns F)) (plus (leftTurns F) (topTurns F)) := by
  have s := boundary_same_of_flat flat
  rw [rowSum_eq_at, rowSum_eq_at, colSum_eq, colSum_eq] at s
  exact s

theorem loop_shift {X Y k : Nat × Nat} (h : Same X (plus Y k)) : Same (plus X (swap Y)) k :=
  show X.1 + Y.2 + k.2 = k.1 + (X.2 + Y.1) from
  calc X.1 + Y.2 + k.2 = X.1 + (Y.2 + k.2) := Nat.add_assoc _ _ _
    _ = Y.1 + k.1 + X.2 := h
    _ = k.1 + (X.2 + Y.1) := by rw [Nat.add_comm Y.1 k.1, Nat.add_assoc, Nat.add_comm Y.1 X.2]

/-- For a near grid on at least three places, the boundary walk is alike the rim formed from the
four forward side sums. The two backward sides are `turns_reverse`. -/
theorem boundary_rim {N n : Nat} (hn : 3 ≤ n) (F : NearGrid N n) :
    Same (boundaryTurns F) (rim (bottomTurns F) (rightTurns F) (leftTurns F) (topTurns F)) := by
  have topBack := @turns_reverse n hn N (fun t => F.rule t N)
    (fun t ht => F.nearFirst t N ht (Nat.le_refl _))
  have leftBack := @turns_reverse n hn N (fun t => F.rule 0 t)
    (fun t ht => F.nearSecond 0 t (Nat.zero_le _) ht)
  exact (Integers.Same.refl _).add ((topBack.add leftBack).trans
    (Integers.Same.of_eq (congrArg swap (plus_comm _ _))))

/-- **The boundary walk is the sum of the cell turns.** For a near grid on at least three places,
flat or not, the walk once round the boundary is alike the sum of all cell turns of its edge
labels: `CircleAggregation.rectangle_turns` at the outcome's turns. -/
theorem boundary_cell_sum {N n : Nat} (hn : 3 ≤ n) (F : NearGrid N n) :
    Same (boundaryTurns F) (cellSum N N (cellTurn (hMove F) (vMove F))) := by
  have rect := rectangle_turns (hMove F) (vMove F) N N
  rw [rowSum_eq_at, rowSum_eq_at, colSum_eq, colSum_eq] at rect
  exact (boundary_rim hn F).trans rect.symm

/-- **The degree law: the boundary of flat cells turns zero times.** For a near grid into a cycle
of at least three places whose cells are all flat, the walk once round the boundary turns zero
times. The flat case of `boundary_cell_sum`: every cell turn is alike zero. -/
theorem boundary_turns_zero_of_flat {N n : Nat} (three : 3 ≤ n) (F : NearGrid N n)
    (flat : CellsFlat F) : Same (boundaryTurns F) (0, 0) :=
  (boundary_cell_sum three F).trans (pairSum_zero N fun y hy =>
    pairSum_zero N fun x hx => flat_iff_zero.mp flat x y hx hy)

/-- **Every cell flat, or one found that is not.** For any near grid, a bounded search
(`CausalGrowth.searchBelow`) gives either that every cell is flat or a cell that is not. -/
theorem flat_or_unflat {N n : Nat} (F : NearGrid N n) :
    CellsFlat F ∨ ∃ x y, x < N ∧ y < N ∧ ¬ CellFlatAt F x y :=
  match @CausalGrowth.searchBelow (fun x => ∃ y, y < N ∧ ¬ CellFlatAt F x y)
      (fun x => CausalGrowth.searchBelow (fun y => ¬ CellFlatAt F x y) N) N with
  | isTrue found => Or.inr (match found with | ⟨x, hx, y, hy, h⟩ => ⟨x, y, hx, hy, h⟩)
  | isFalse absent => Or.inl fun x y hx hy =>
      match decidableCellFlatAt F x y with
      | isTrue flat => flat
      | isFalse unflat => absurd ⟨x, hx, y, hy, unflat⟩ absent

/-- **Where the two ways round differ, a cell is not flat, found by search.** For any near grid,
if the turns along the bottom and up the right side are not alike the turns up the left side and
along the top, some cell is not flat. The contrapositive of `sides_same_of_flat`, without a
classical step. -/
theorem unflat_cell_of_sides {N n : Nat} (F : NearGrid N n)
    (apart : ¬ Same (plus (bottomTurns F) (rightTurns F)) (plus (leftTurns F) (topTurns F))) :
    ∃ x y, x < N ∧ y < N ∧ ¬ CellFlatAt F x y :=
  (flat_or_unflat F).resolve_left fun flat => apart (sides_same_of_flat F flat)

/-- **A boundary walk that turns has a cell that is not flat.** For a near grid into a cycle of at
least three places, if the walk once round the boundary turns a number of times not alike zero,
some cell is not flat, found by search. The contrapositive of `boundary_turns_zero_of_flat`. -/
theorem unflat_cell_of_boundary_turns {N n : Nat} (three : 3 ≤ n) (F : NearGrid N n)
    (turning : ¬ Same (boundaryTurns F) (0, 0)) : ∃ x y, x < N ∧ y < N ∧ ¬ CellFlatAt F x y :=
  (flat_or_unflat F).resolve_left fun flat => turning (boundary_turns_zero_of_flat three F flat)

/-- The corners `0, 1, 1, 1` on the grid with `N = 1`: `0` at `(0, 0)`, `1` elsewhere. -/
def twoCorner : Nat → Nat → Nat
  | 0, 0 => 0
  | _, _ => 1

theorem twoCorner_lt : ∀ x y, twoCorner x y < 2
  | 0, 0 => (by decide : 0 < 2)
  | 0, _ + 1 => (by decide : 1 < 2)
  | _ + 1, _ => (by decide : 1 < 2)

/-- The corners `0, 1, 1, 1` as a near grid into the cycle of two places. -/
def twoGrid : NearGrid 1 2 where
  rule := twoCorner
  within x y _ _ := twoCorner_lt x y
  nearFirst _ _ _ _ := near_two _ (twoCorner_lt _ _) _ (twoCorner_lt _ _)
  nearSecond _ _ _ _ := near_two _ (twoCorner_lt _ _) _ (twoCorner_lt _ _)

/-- **The walk form of the degree law needs three places.** On the cycle of two places, the grid
with `N = 1` and corners `0, 1, 1, 1` has its one cell flat, while the walk round its boundary
turns `(2, 0)`: the step back down the left side from `1` to `0` turns forward, as in
`move_reverse_fails_two`. -/
theorem boundary_needs_three_places :
    CellsFlat twoGrid ∧ ¬ Same (boundaryTurns twoGrid) (0, 0) :=
  ⟨fun x y hx hy => by
    have x0 : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
    have y0 : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
    subst x0
    subst y0
    decide, by decide⟩
/-! ## A cell that is not flat, on four places -/

/-- **A closed near walk of `n` steps that moves goes round exactly once.** If the turns `T` of a
walk on the cycle of `n` places have at most `n` steps in all (`turns_le`), are a whole number of
rounds (`closed_turns_whole`), and are not alike zero, then they are `n` forward and none back, or
none forward and `n` back. -/
theorem closed_turns_once {n : Nat} {T : Nat × Nat} (bound : T.1 + T.2 ≤ n)
    (whole : ∃ a b, Same T (n * a, n * b)) (moves : ¬ Same T (0, 0)) :
    (T.1 = n ∧ T.2 = 0) ∨ (T.1 = 0 ∧ T.2 = n) :=
  match whole with
  | ⟨a, b, w⟩ =>
    have balance : T.1 + n * b = T.2 + n * a :=
      Eq.trans (w : T.1 + n * b = n * a + T.2) (Nat.add_comm _ _)
    match Nat.decLt T.1 n, Nat.decLt T.2 n with
    | isTrue hU, isTrue hD =>
      absurd (show T.1 + 0 = 0 + T.2 from
        (eq_of_wrap hU hD a b balance).trans (Nat.zero_add _).symm) moves
    | isFalse notU, _ =>
      have up : n ≤ T.1 := Nat.ge_of_not_lt notU
      have le1 : T.1 ≤ n := Nat.le_trans (Nat.le_add_right _ _) bound
      Or.inl ⟨Nat.le_antisymm le1 up, Nat.eq_zero_of_le_zero
        (Naturals.le_of_add_le_add_left (k := n)
          (Nat.le_trans (Nat.add_le_add_right up T.2) bound))⟩
    | isTrue _, isFalse notD =>
      have up : n ≤ T.2 := Nat.ge_of_not_lt notD
      have le2 : T.2 ≤ n := Nat.le_trans (Nat.le_add_left _ _) bound
      Or.inr ⟨Nat.eq_zero_of_le_zero (Becoming.le_of_add_le_add_right n
          (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left up T.1) bound)
            (Nat.le_of_eq (Nat.zero_add n).symm))),
        Nat.le_antisymm le2 up⟩

/-- The turns of the walk round the cell at `(x, y)`: `(x, y)`, `(x + 1, y)`, `(x + 1, y + 1)`,
`(x, y + 1)`, and back. -/
def cellTurns {N n : Nat} (F : NearGrid N n) (x y : Nat) : Nat × Nat :=
  turns n (loop4 (F.rule x y) (F.rule (x + 1) y) (F.rule (x + 1) (y + 1)) (F.rule x (y + 1))) 4

/-- The cell with corners `a = (x, y)`, `b = (x + 1, y)`, `c = (x + 1, y + 1)`, `d = (x, y + 1)`
is flat on the cycle of four places. -/
def CellFlat4 (a b c d : Nat) : Prop :=
  Same (plus (move 4 a b) (move 4 b c)) (plus (move 4 a d) (move 4 d c))

instance decidableCellFlat4 (a b c d : Nat) : Decidable (CellFlat4 a b c d) :=
  inferInstanceAs (Decidable (Same _ _))

/-- **On four places, a cell that is not flat goes round exactly once.** For a near grid into the
cycle of four places, the walk round a cell that is not flat turns four forward and none back, or
none forward and four back. `closed_turns_once` at `closed_turns_whole`; that a walk round a flat
cell is alike zero is the circle lane's reading of a cell as a loop (`move_reverse`,
`same_of_loop`). It stands beside the main chain: `unflat_cell_all_places` is a finite check and
does not call it. -/
theorem unflat_cell_once {N : Nat} (F : NearGrid N 4) {x y : Nat} (hx : x < N) (hy : y < N)
    (unflat : ¬ CellFlat4 (F.rule x y) (F.rule (x + 1) y) (F.rule (x + 1) (y + 1))
      (F.rule x (y + 1))) :
    ((cellTurns F x y).1 = 4 ∧ (cellTurns F x y).2 = 0) ∨
      ((cellTurns F x y).1 = 0 ∧ (cellTurns F x y).2 = 4) :=
  have ab := F.nearFirst x y hx (Nat.le_of_lt hy)
  have bc := F.nearSecond (x + 1) y hx hy
  have dc := F.nearFirst x (y + 1) hx hy
  have ad := F.nearSecond x y (Nat.le_of_lt hx) hy
  closed_turns_once (turns_le 4 _ 4) (closed_turns_whole (loop4_near ab bc dc.symm ad.symm) rfl)
    fun loop => unflat (by
      have three : 3 ≤ 4 := by decide
      unfold cellTurns at loop
      rw [loop4_turns, move_reverse three dc, move_reverse three ad, plus_zero_left,
        plus_assoc (plus _ _) (swap _) (swap _), swap_plus] at loop
      exact (same_of_loop loop).trans (Integers.Same.of_eq (plus_comm _ _)))

/-- All four places of the cycle of four are among `a`, `b`, `c`, `d`. -/
def AllPlaces (a b c d : Nat) : Prop :=
  (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) ∧ (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) ∧
    (a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2) ∧ (a = 3 ∨ b = 3 ∨ c = 3 ∨ d = 3)

instance decidableAllPlaces (a b c d : Nat) : Decidable (AllPlaces a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **Four labels at a cell that is not flat.** On the cycle of four places, a cell whose four
sides are near steps and which is not flat has all four places at its corners. Checked over the
256 labellings. -/
theorem unflat_all_places : ∀ a, a < 4 → ∀ b, b < 4 → ∀ c, c < 4 → ∀ d, d < 4 →
    Near 4 a b → Near 4 b c → Near 4 a d → Near 4 d c → ¬ CellFlat4 a b c d →
      AllPlaces a b c d := by
  apply below_four <;> apply below_four <;> apply below_four <;> apply below_four <;> decide

/-- **On four places, a cell that is not flat carries all four places.** For a near grid into the
cycle of four places, the corners of a cell that is not flat are labelled `0`, `1`, `2` and `3` in
some order. -/
theorem unflat_cell_all_places {N : Nat} (F : NearGrid N 4) {x y : Nat} (hx : x < N) (hy : y < N)
    (unflat : ¬ CellFlat4 (F.rule x y) (F.rule (x + 1) y) (F.rule (x + 1) (y + 1))
      (F.rule x (y + 1))) :
    AllPlaces (F.rule x y) (F.rule (x + 1) y) (F.rule (x + 1) (y + 1)) (F.rule x (y + 1)) :=
  unflat_all_places _ (F.within x y (Nat.le_of_lt hx) (Nat.le_of_lt hy))
    _ (F.within (x + 1) y hx (Nat.le_of_lt hy)) _ (F.within (x + 1) (y + 1) hx hy)
    _ (F.within x (y + 1) (Nat.le_of_lt hx) hy)
    (F.nearFirst x y hx (Nat.le_of_lt hy)) (F.nearSecond (x + 1) y hx hy)
    (F.nearSecond x y (Nat.le_of_lt hx) hy) (F.nearFirst x (y + 1) hx hy) unflat

/-! ## Signs, quadrants, and a sign-change cell -/

/-- The sign of the difference pair `(a, b)`, read as `a - b`: `0` below zero, `1` at zero, `2`
above zero. -/
def signOf : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 2
  | a + 1, b + 1 => signOf a b

/-- The quadrant of a pair of signs, as a place on the cycle of four: `0` for first above zero and
second not below, `1` for first not above and second above, `2` for first below and second not
above, `3` for first not below and second below. Both at zero reads `0`. -/
def quadS : Nat → Nat → Nat
  | 0, 0 => 2
  | 0, 1 => 2
  | 0, _ => 1
  | 1, 0 => 3
  | 1, 1 => 0
  | 1, _ => 1
  | _, 0 => 3
  | _, 1 => 0
  | _, _ => 0

/-- The quadrant label at `(x, y)` of two readings valued in difference pairs. -/
def quadrant (u v : Nat → Nat → Nat × Nat) (x y : Nat) : Nat :=
  quadS (signOf (u x y).1 (u x y).2) (signOf (v x y).1 (v x y).2)

theorem signOf_lt : ∀ a b, signOf a b < 3
  | 0, 0 => (by decide : 1 < 3)
  | 0, _ + 1 => (by decide : 0 < 3)
  | _ + 1, 0 => (by decide : 2 < 3)
  | a + 1, b + 1 => signOf_lt a b

theorem signOf_le_one : ∀ a b, a ≤ b → signOf a b ≤ 1
  | 0, 0, _ => (by decide : 1 ≤ 1)
  | 0, _ + 1, _ => (by decide : 0 ≤ 1)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => signOf_le_one a b (Nat.le_of_succ_le_succ h)

theorem one_le_signOf : ∀ a b, b ≤ a → 1 ≤ signOf a b
  | 0, 0, _ => (by decide : 1 ≤ 1)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => (by decide : 1 ≤ 2)
  | a + 1, b + 1, h => one_le_signOf a b (Nat.le_of_succ_le_succ h)

theorem eq_of_signOf_one : ∀ a b, signOf a b = 1 → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (by decide : ¬ (0 : Nat) = 1)
  | _ + 1, 0, h => absurd h (by decide : ¬ (2 : Nat) = 1)
  | a + 1, b + 1, h => congrArg (· + 1) (eq_of_signOf_one a b h)

theorem quadS_lt : ∀ s, s < 3 → ∀ t, t < 3 → quadS s t < 4 := by
  apply below_three <;> apply below_three <;> decide

/-- Where the second reading is not above zero, the quadrant is not `1`. -/
theorem bottom_avoids : ∀ s, s < 3 → ∀ t, t < 3 → t ≤ 1 → ¬ quadS s t = 1 := by
  apply below_three <;> apply below_three <;> decide

/-- Where the first reading is not below zero, the quadrant is not `2`. -/
theorem right_avoids : ∀ s, s < 3 → ∀ t, t < 3 → 1 ≤ s → ¬ quadS s t = 2 := by
  apply below_three <;> apply below_three <;> decide

/-- Where the second reading is not below zero, the quadrant is not `3`. -/
theorem top_avoids : ∀ s, s < 3 → ∀ t, t < 3 → 1 ≤ t → ¬ quadS s t = 3 := by
  apply below_three <;> apply below_three <;> decide

/-- Where the first reading is not above zero and the two are not both zero, the quadrant is not
`0`. -/
theorem left_avoids : ∀ s, s < 3 → ∀ t, t < 3 → s ≤ 1 → ¬ (s = 1 ∧ t = 1) → ¬ quadS s t = 0 := by
  apply below_three <;> apply below_three <;> decide

/-- A place on the cycle of four, lifted to the line by cutting the cycle open just after `c`:
places after `c` keep their number, the others are moved one round on. -/
def cutLift (c u : Nat) : Nat := if c < u then u else u + 4

/-- A near step between places other than `c` moves the lift by its turn. -/
theorem lift_step : ∀ c, c < 4 → ∀ u, u < 4 → ∀ v, v < 4 → Near 4 u v → ¬ u = c → ¬ v = c →
    cutLift c u + (move 4 u v).1 = cutLift c v + (move 4 u v).2 := by
  apply below_four <;> apply below_four <;> apply below_four <;> decide

/-- **A side that misses one place turns by the difference of its lifted ends.** A near walk on the
cycle of four places that never visits `c` has turns alike the lift of its end less the lift of
its start, the cycle cut open at `c`. -/
theorem side_turns {c : Nat} (hc : c < 4) {w : Nat → Nat} : ∀ m,
    (∀ t, t ≤ m → w t < 4) → (∀ t, t ≤ m → ¬ w t = c) →
    (∀ t, t < m → Near 4 (w t) (w (t + 1))) →
      Same (turns 4 w m) (cutLift c (w m), cutLift c (w 0))
  | 0, _, _, _ => Nat.add_comm 0 (cutLift c (w 0))
  | m + 1, within, avoid, near =>
    have ih := side_turns hc m (fun t ht => within t (Nat.le_succ_of_le ht))
      (fun t ht => avoid t (Nat.le_succ_of_le ht)) (fun t ht => near t (Nat.lt_succ_of_lt ht))
    have st := lift_step c hc (w m) (within m (Nat.le_succ m)) (w (m + 1))
      (within (m + 1) (Nat.le_refl _)) (near m (Nat.lt_succ_self m)) (avoid m (Nat.le_succ m))
      (avoid (m + 1) (Nat.le_refl _))
    show (turns 4 w m).1 + (move 4 (w m) (w (m + 1))).1 + cutLift c (w 0) =
      cutLift c (w (m + 1)) + ((turns 4 w m).2 + (move 4 (w m) (w (m + 1))).2) from
    calc (turns 4 w m).1 + (move 4 (w m) (w (m + 1))).1 + cutLift c (w 0)
        = (turns 4 w m).1 + cutLift c (w 0) + (move 4 (w m) (w (m + 1))).1 :=
          Nat.add_right_comm _ _ _
      _ = cutLift c (w m) + (turns 4 w m).2 + (move 4 (w m) (w (m + 1))).1 :=
          congrArg (· + (move 4 (w m) (w (m + 1))).1) ih
      _ = cutLift c (w m) + (move 4 (w m) (w (m + 1))).1 + (turns 4 w m).2 :=
          Nat.add_right_comm _ _ _
      _ = cutLift c (w (m + 1)) + (move 4 (w m) (w (m + 1))).2 + (turns 4 w m).2 :=
          congrArg (· + (turns 4 w m).2) st
      _ = cutLift c (w (m + 1)) + ((move 4 (w m) (w (m + 1))).2 + (turns 4 w m).2) :=
          Nat.add_assoc _ _ _
      _ = cutLift c (w (m + 1)) + ((turns 4 w m).2 + (move 4 (w m) (w (m + 1))).2) :=
          congrArg (cutLift c (w (m + 1)) + ·) (Nat.add_comm _ _)

theorem corner_lower_left : ∀ u, u < 4 → ¬ u = 0 → ¬ u = 1 → cutLift 1 u = cutLift 0 u := by
  apply below_four <;> decide

theorem corner_lower_right : ∀ u, u < 4 → ¬ u = 1 → ¬ u = 2 → cutLift 1 u = cutLift 2 u := by
  apply below_four <;> decide

theorem corner_upper_right : ∀ u, u < 4 → ¬ u = 2 → ¬ u = 3 → cutLift 2 u = cutLift 3 u := by
  apply below_four <;> decide

theorem corner_upper_left : ∀ u, u < 4 → ¬ u = 3 → ¬ u = 0 → cutLift 3 u = cutLift 0 u + 4 := by
  apply below_four <;> decide

/-- **The four sides add to one round.** If the bottom turns from `α` to `β`, the right side from
`β` to `γ`, the left side from `α` to `δ` and the top from `δ + 4` to `γ` (each as end less start),
then bottom and right are alike left and top plus one round forward. -/
theorem winding_once {B R L T : Nat × Nat} {α β γ δ : Nat} (hB : Same B (β, α))
    (hR : Same R (γ, β)) (hL : Same L (δ, α)) (hT : Same T (γ, δ + 4)) :
    Same (plus B R) (plus (plus L T) (4, 0)) :=
  have tele : Same (plus (β, α) (γ, β)) (γ, α) :=
    show β + γ + α = γ + (α + β) by
      rw [Nat.add_comm β γ, Nat.add_assoc, Nat.add_comm β α]
  have tele2 : Same (plus (plus (δ, α) (γ, δ + 4)) (4, 0)) (γ, α) :=
    show δ + γ + 4 + α = γ + (α + (δ + 4)) by
      rw [Nat.add_comm δ γ, Nat.add_assoc γ δ 4, Nat.add_assoc γ (δ + 4) α,
        Nat.add_comm (δ + 4) α]
  ((hB.add hR).trans tele).trans
    (((hL.add hT).add (Integers.Same.refl (4, 0))).trans tele2).symm

theorem not_same_shift (X : Nat × Nat) : ¬ Same X (plus X (4, 0)) := fun h =>
  have h' : X.1 + X.2 + 0 = X.1 + X.2 + 4 :=
    Eq.trans (h : X.1 + (X.2 + 0) = X.1 + 4 + X.2) (Nat.add_right_comm X.1 4 X.2)
  absurd (Naturals.add_left_cancel h') (by decide)

/-- The quadrant labels of two readings as a near grid into the cycle of four places. -/
def quadrantGrid {N : Nat} (u v : Nat → Nat → Nat × Nat)
    (nearFirst : ∀ x y, x < N → y ≤ N → Near 4 (quadrant u v x y) (quadrant u v (x + 1) y))
    (nearSecond : ∀ x y, x ≤ N → y < N → Near 4 (quadrant u v x y) (quadrant u v x (y + 1))) :
    NearGrid N 4 where
  rule := quadrant u v
  within _ _ _ _ := quadS_lt _ (signOf_lt _ _) _ (signOf_lt _ _)
  nearFirst := nearFirst
  nearSecond := nearSecond

/-- **A sign-change cell (Poincaré–Miranda on the grid).** Let `u` and `v` be integer readings on
the grid `0, …, N`, as difference pairs (`(a, b)` reads `a - b`), with `u` not above zero on the
left side and not below zero on the right side, `v` not above zero on the bottom and not below zero
on the top, and `u`, `v` not both zero at any point of the left side. If the quadrant labels of
neighbouring points are near on the cycle of four places, some cell is not flat, and its corners
carry all four quadrants. The boundary walk goes round once (`side_turns`, `winding_once`), so the
two ways round differ and `unflat_cell_of_sides` finds the cell; `unflat_cell_all_places` reads its
corners. Without nearness it fails (`near_labels_needed`). -/
theorem sign_change_cell {N : Nat} (u v : Nat → Nat → Nat × Nat)
    (left : ∀ y, y ≤ N → (u 0 y).1 ≤ (u 0 y).2)
    (right : ∀ y, y ≤ N → (u N y).2 ≤ (u N y).1)
    (bottom : ∀ x, x ≤ N → (v x 0).1 ≤ (v x 0).2)
    (top : ∀ x, x ≤ N → (v x N).2 ≤ (v x N).1)
    (apartLeft : ∀ y, y ≤ N → ¬ ((u 0 y).1 = (u 0 y).2 ∧ (v 0 y).1 = (v 0 y).2))
    (nearFirst : ∀ x y, x < N → y ≤ N → Near 4 (quadrant u v x y) (quadrant u v (x + 1) y))
    (nearSecond : ∀ x y, x ≤ N → y < N → Near 4 (quadrant u v x y) (quadrant u v x (y + 1))) :
    ∃ x y, x < N ∧ y < N ∧
      ¬ CellFlat4 (quadrant u v x y) (quadrant u v (x + 1) y) (quadrant u v (x + 1) (y + 1))
        (quadrant u v x (y + 1)) ∧
      AllPlaces (quadrant u v x y) (quadrant u v (x + 1) y) (quadrant u v (x + 1) (y + 1))
        (quadrant u v x (y + 1)) :=
  have lt4 : ∀ x y, quadrant u v x y < 4 := fun _ _ =>
    quadS_lt _ (signOf_lt _ _) _ (signOf_lt _ _)
  have avB : ∀ t, t ≤ N → ¬ quadrant u v t 0 = 1 := fun t ht =>
    bottom_avoids _ (signOf_lt _ _) _ (signOf_lt _ _) (signOf_le_one _ _ (bottom t ht))
  have avR : ∀ t, t ≤ N → ¬ quadrant u v N t = 2 := fun t ht =>
    right_avoids _ (signOf_lt _ _) _ (signOf_lt _ _) (one_le_signOf _ _ (right t ht))
  have avT : ∀ t, t ≤ N → ¬ quadrant u v t N = 3 := fun t ht =>
    top_avoids _ (signOf_lt _ _) _ (signOf_lt _ _) (one_le_signOf _ _ (top t ht))
  have avL : ∀ t, t ≤ N → ¬ quadrant u v 0 t = 0 := fun t ht =>
    left_avoids _ (signOf_lt _ _) _ (signOf_lt _ _) (signOf_le_one _ _ (left t ht))
      (fun ⟨e1, e2⟩ => apartLeft t ht ⟨eq_of_signOf_one _ _ e1, eq_of_signOf_one _ _ e2⟩)
  have sB : Same (turns 4 (fun t => quadrant u v t 0) N)
      (cutLift 1 (quadrant u v N 0), cutLift 1 (quadrant u v 0 0)) :=
    side_turns (c := 1) (by decide) (w := fun t => quadrant u v t 0) N (fun t _ => lt4 t 0) avB
      (fun t ht => nearFirst t 0 ht (Nat.zero_le N))
  have sR : Same (turns 4 (fun t => quadrant u v N t) N)
      (cutLift 2 (quadrant u v N N), cutLift 2 (quadrant u v N 0)) :=
    side_turns (c := 2) (by decide) (w := fun t => quadrant u v N t) N (fun t _ => lt4 N t) avR
      (fun t ht => nearSecond N t (Nat.le_refl N) ht)
  have sL : Same (turns 4 (fun t => quadrant u v 0 t) N)
      (cutLift 0 (quadrant u v 0 N), cutLift 0 (quadrant u v 0 0)) :=
    side_turns (c := 0) (by decide) (w := fun t => quadrant u v 0 t) N (fun t _ => lt4 0 t) avL
      (fun t ht => nearSecond 0 t (Nat.zero_le N) ht)
  have sT : Same (turns 4 (fun t => quadrant u v t N) N)
      (cutLift 3 (quadrant u v N N), cutLift 3 (quadrant u v 0 N)) :=
    side_turns (c := 3) (by decide) (w := fun t => quadrant u v t N) N (fun t _ => lt4 t N) avT
      (fun t ht => nearFirst t N ht (Nat.le_refl N))
  have e00 := corner_lower_left _ (lt4 0 0) (avL 0 (Nat.zero_le N)) (avB 0 (Nat.zero_le N))
  have eN0 := corner_lower_right _ (lt4 N 0) (avB N (Nat.le_refl N)) (avR 0 (Nat.zero_le N))
  have eNN := corner_upper_right _ (lt4 N N) (avR N (Nat.le_refl N)) (avT N (Nat.le_refl N))
  have e0N := corner_upper_left _ (lt4 0 N) (avT 0 (Nat.zero_le N)) (avL N (Nat.le_refl N))
  have wind := winding_once sB (sR.trans (Integers.Same.of_eq (congrArg (Prod.mk _) eN0.symm)))
    (sL.trans (Integers.Same.of_eq (congrArg (Prod.mk _) e00.symm)))
    (sT.trans (Integers.Same.of_eq (congr (congrArg Prod.mk eNN.symm) e0N)))
  let G := quadrantGrid u v nearFirst nearSecond
  match unflat_cell_of_sides G (fun s => not_same_shift _ (s.symm.trans wind)) with
  | ⟨x, y, hx, hy, unflat⟩ => ⟨x, y, hx, hy, unflat, unflat_cell_all_places G hx hy unflat⟩


/-- **A common zero on the left side, or a sign-change cell.** The end form of `sign_change_cell`
without the premise that the readings are not both zero on the left side: under the four side
conditions and near quadrant labels, some point of the left side has both readings zero, or some
cell is not flat and carries all four quadrants. A bounded search (`CausalGrowth.searchBelow`)
looks for the common zero; if there is none, `sign_change_cell` applies. -/
theorem zero_or_sign_change_cell {N : Nat} (u v : Nat → Nat → Nat × Nat)
    (left : ∀ y, y ≤ N → (u 0 y).1 ≤ (u 0 y).2)
    (right : ∀ y, y ≤ N → (u N y).2 ≤ (u N y).1)
    (bottom : ∀ x, x ≤ N → (v x 0).1 ≤ (v x 0).2)
    (top : ∀ x, x ≤ N → (v x N).2 ≤ (v x N).1)
    (nearFirst : ∀ x y, x < N → y ≤ N → Near 4 (quadrant u v x y) (quadrant u v (x + 1) y))
    (nearSecond : ∀ x y, x ≤ N → y < N → Near 4 (quadrant u v x y) (quadrant u v x (y + 1))) :
    (∃ y, y ≤ N ∧ (u 0 y).1 = (u 0 y).2 ∧ (v 0 y).1 = (v 0 y).2) ∨
    ∃ x y, x < N ∧ y < N ∧
      ¬ CellFlat4 (quadrant u v x y) (quadrant u v (x + 1) y) (quadrant u v (x + 1) (y + 1))
        (quadrant u v x (y + 1)) ∧
      AllPlaces (quadrant u v x y) (quadrant u v (x + 1) y) (quadrant u v (x + 1) (y + 1))
        (quadrant u v x (y + 1)) :=
  match CausalGrowth.searchBelow (fun y => (u 0 y).1 = (u 0 y).2 ∧ (v 0 y).1 = (v 0 y).2)
      (N + 1) with
  | isTrue found => Or.inl (match found with | ⟨y, hy, z⟩ => ⟨y, Nat.le_of_lt_succ hy, z⟩)
  | isFalse absent => Or.inr (sign_change_cell u v left right bottom top
      (fun y hy z => absent ⟨y, Nat.lt_succ_of_le hy, z⟩) nearFirst nearSecond)

/-- `sign_change_cell` is the end form with its first case excluded: checked against the type of
`sign_change_cell`. -/
example : type_of% @sign_change_cell :=
  fun u v left right bottom top apartLeft nearFirst nearSecond =>
    (zero_or_sign_change_cell u v left right bottom top nearFirst nearSecond).resolve_left
      fun ⟨y, hy, z⟩ => apartLeft y hy z

/-- Both readings zero everywhere. -/
def zeroReading (_ _ : Nat) : Nat × Nat := (0, 0)

/-- **The premise "not both zero on the left side" is needed.** With both readings zero everywhere,
on every grid, the four side conditions and nearness hold, every label is `0`, and every cell is
flat; so `sign_change_cell` without that premise fails at every `N ≥ 1`, and the first case of
`zero_or_sign_change_cell` is the one that holds. -/
theorem common_zero_needed (N : Nat) :
    (∀ y, y ≤ N → (zeroReading 0 y).1 ≤ (zeroReading 0 y).2) ∧
    (∀ y, y ≤ N → (zeroReading N y).2 ≤ (zeroReading N y).1) ∧
    (∀ x, x ≤ N → (zeroReading x 0).1 ≤ (zeroReading x 0).2) ∧
    (∀ x, x ≤ N → (zeroReading x N).2 ≤ (zeroReading x N).1) ∧
    (∀ x y, x < N → y ≤ N → Near 4 (quadrant zeroReading zeroReading x y)
      (quadrant zeroReading zeroReading (x + 1) y)) ∧
    (∀ x y, x ≤ N → y < N → Near 4 (quadrant zeroReading zeroReading x y)
      (quadrant zeroReading zeroReading x (y + 1))) ∧
    (∀ x y, quadrant zeroReading zeroReading x y = 0) ∧
    ∀ x y, CellFlat4 (quadrant zeroReading zeroReading x y)
      (quadrant zeroReading zeroReading (x + 1) y)
      (quadrant zeroReading zeroReading (x + 1) (y + 1)) (quadrant zeroReading zeroReading x (y + 1)) :=
  ⟨fun _ _ => Nat.le_refl 0, fun _ _ => Nat.le_refl 0, fun _ _ => Nat.le_refl 0,
    fun _ _ => Nat.le_refl 0, fun _ _ _ _ => Or.inl rfl, fun _ _ _ _ => Or.inl rfl,
    fun _ _ => rfl, fun _ _ => (by decide : CellFlat4 0 0 0 0)⟩
/-! ## A nearly fixed point -/

/-- A coordinate moves by at most one. -/
def StepOne (a b : Nat) : Prop := b = a ∨ b = a + 1 ∨ a = b + 1

theorem step_le {a b : Nat} : StepOne a b → a ≤ b + 1
  | Or.inl e => by rw [e]; exact Nat.le_succ a
  | Or.inr (Or.inl e) => by rw [e]; exact Nat.le_succ_of_le (Nat.le_succ a)
  | Or.inr (Or.inr e) => Nat.le_of_eq e

/-- A map of the grid square `0, …, N` to itself, by its two coordinates, in which one step along
an axis changes each coordinate of the image by at most one (so the image of an axis neighbour may
be a diagonal neighbour). -/
structure GridMap (N : Nat) where
  first : Nat → Nat → Nat
  second : Nat → Nat → Nat
  firstWithin : ∀ x y, x ≤ N → y ≤ N → first x y ≤ N
  secondWithin : ∀ x y, x ≤ N → y ≤ N → second x y ≤ N
  firstAlongX : ∀ x y, x < N → y ≤ N → StepOne (first x y) (first (x + 1) y)
  firstAlongY : ∀ x y, x ≤ N → y < N → StepOne (first x y) (first x (y + 1))
  secondAlongX : ∀ x y, x < N → y ≤ N → StepOne (second x y) (second (x + 1) y)
  secondAlongY : ∀ x y, x ≤ N → y < N → StepOne (second x y) (second x (y + 1))

/-- The map moves `(x, y)` by at most `K` in each coordinate. -/
def NearlyFixed {N : Nat} (F : GridMap N) (K x y : Nat) : Prop :=
  F.first x y ≤ x + K ∧ x ≤ F.first x y + K ∧ F.second x y ≤ y + K ∧ y ≤ F.second x y + K

instance decidableNearlyFixed {N : Nat} (F : GridMap N) (K x y : Nat) :
    Decidable (NearlyFixed F K x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The displacement `x - f`, clamped to `-2, …, 2` and shifted to `0, …, 4`. -/
def band : Nat → Nat → Nat
  | 0, f => match f with
    | 0 => 2
    | 1 => 1
    | _ + 2 => 0
  | x + 1, f => match f with
    | 0 => match x with
      | 0 => 3
      | _ + 1 => 4
    | f + 1 => band x f

theorem band_lt : ∀ x f, band x f < 5
  | 0, 0 => (by decide : 2 < 5)
  | 0, 1 => (by decide : 1 < 5)
  | 0, _ + 2 => (by decide : 0 < 5)
  | 1, 0 => (by decide : 3 < 5)
  | _ + 2, 0 => (by decide : 4 < 5)
  | x + 1, f + 1 => band_lt x f

theorem band_le_succ : ∀ x f, band x f ≤ band (x + 1) f
  | 0, 0 => (by decide : 2 ≤ 3)
  | 0, 1 => (by decide : 1 ≤ 2)
  | 0, _ + 2 => Nat.zero_le _
  | 1, 0 => (by decide : 3 ≤ 4)
  | _ + 2, 0 => (by decide : 4 ≤ 4)
  | x + 1, f + 1 => band_le_succ x f

theorem band_succ_le : ∀ x f, band (x + 1) f ≤ band x f + 1
  | 0, 0 => (by decide : 3 ≤ 2 + 1)
  | 0, 1 => (by decide : 2 ≤ 1 + 1)
  | 0, 2 => (by decide : 1 ≤ 0 + 1)
  | 0, _ + 3 => (by decide : 0 ≤ 0 + 1)
  | 1, 0 => (by decide : 4 ≤ 3 + 1)
  | _ + 2, 0 => (by decide : 4 ≤ 4 + 1)
  | x + 1, f + 1 => band_succ_le x f


/-- The clamped displacement rises by zero to two. -/
def Up2 (c c' : Nat) : Prop := c ≤ c' ∧ c' ≤ c + 2

/-- The clamped displacement changes by at most one. -/
def Near1 (c c' : Nat) : Prop := c ≤ c' + 1 ∧ c' ≤ c + 1

instance decidableUp2 (c c' : Nat) : Decidable (Up2 c c') := inferInstanceAs (Decidable (_ ∧ _))

instance decidableNear1 (c c' : Nat) : Decidable (Near1 c c') :=
  inferInstanceAs (Decidable (_ ∧ _))


/-- The band depends only on the difference. -/
theorem band_shift : ∀ k a b, band (a + k) (b + k) = band a b
  | 0, _, _ => rfl
  | k + 1, a, b => band_shift k a b

theorem band_mono : ∀ d p c, band p c ≤ band (p + d) c
  | 0, _, _ => Nat.le_refl _
  | d + 1, p, c => Nat.le_trans (band_mono d p c) (band_le_succ (p + d) c)

theorem band_add_le : ∀ d p c, band (p + d) c ≤ band p c + d
  | 0, _, _ => Nat.le_refl _
  | d + 1, p, c => Nat.le_trans (band_succ_le (p + d) c) (Nat.succ_le_succ (band_add_le d p c))

/-- The band does not fall where the difference does not fall. -/
theorem band_le_of {a b a' b' : Nat} (h : a + b' ≤ a' + b) : band a b ≤ band a' b' :=
  match le_dest h with
  | ⟨d, hd⟩ =>
    calc band a b = band (a + b') (b + b') := (band_shift b' a b).symm
      _ ≤ band (a + b' + d) (b + b') := band_mono d _ _
      _ = band (a' + b) (b + b') := by rw [← hd]
      _ = band (a' + b) (b' + b) := by rw [Nat.add_comm b b']
      _ = band a' b' := band_shift b a' b'

/-- The band rises by at most what the difference rises. -/
theorem band_le_add_of {a b a' b' d : Nat} (h : a' + b ≤ a + b' + d) :
    band a' b' ≤ band a b + d :=
  match le_dest h with
  | ⟨e, he⟩ =>
    calc band a' b' = band (a' + b) (b' + b) := (band_shift b a' b').symm
      _ = band (a' + b) (b + b') := by rw [Nat.add_comm b' b]
      _ ≤ band (a' + b + e) (b + b') := band_mono e _ _
      _ = band (a + b' + d) (b + b') := by rw [← he]
      _ ≤ band (a + b') (b + b') + d := band_add_le d _ _
      _ = band a b + d := by rw [band_shift b' a b]

/-- The reading `q` (as a difference pair) is the reading `p` plus zero, one or two. -/
def RiseUpTo2 (p q : Nat × Nat) : Prop := p.1 + q.2 ≤ q.1 + p.2 ∧ q.1 + p.2 ≤ p.1 + q.2 + 2

/-- The readings `p` and `q` (as difference pairs) differ by at most one. -/
def MoveAtMostOne (p q : Nat × Nat) : Prop :=
  p.1 + q.2 ≤ q.1 + p.2 + 1 ∧ q.1 + p.2 ≤ p.1 + q.2 + 1

theorem band_up2_of {p q : Nat × Nat} (r : RiseUpTo2 p q) : Up2 (band p.1 p.2) (band q.1 q.2) :=
  ⟨band_le_of r.1, band_le_add_of r.2⟩

theorem band_near1_of {p q : Nat × Nat} (m : MoveAtMostOne p q) :
    Near1 (band p.1 p.2) (band q.1 q.2) :=
  ⟨band_le_add_of m.1, band_le_add_of m.2⟩

/-- One step on in `x` with the image coordinate moving by at most one: the reading `x - f` rises
by zero to two. -/
theorem stepOne_rise {x f f' : Nat} (s : StepOne f f') : RiseUpTo2 (x, f) (x + 1, f') := by
  rcases s with e | e | e
  · subst e
    exact ⟨Nat.add_le_add_right (Nat.le_succ x) _,
      Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm _ _ _)) (Nat.le_succ _)⟩
  · subst e
    exact ⟨Nat.le_of_eq (Nat.add_right_comm x 1 f).symm,
      Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm x 1 f)) (Nat.le_add_right _ 2)⟩
  · subst e
    have q : x + 1 + (f' + 1) = x + f' + 2 := Nat.add_right_comm x 1 (f' + 1)
    exact ⟨by rw [q]; exact Nat.le_add_right _ 2, by rw [q]; exact Nat.le_refl _⟩

/-- The point fixed in that coordinate, the image coordinate moving by at most one: the reading
moves by at most one. -/
theorem stepOne_within {y g g' : Nat} (s : StepOne g g') : MoveAtMostOne (y, g) (y, g') := by
  rcases s with e | e | e
  · subst e
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · subst e
    exact ⟨Nat.le_refl _, Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)⟩
  · subst e
    exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_succ _), Nat.le_refl _⟩
/-- The sign read off the band. -/
def signOfBand : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | _ => 2

theorem signOf_eq_band : ∀ x f, signOf x f = signOfBand (band x f)
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, _ + 2 => rfl
  | 1, 0 => rfl
  | _ + 2, 0 => rfl
  | x + 1, f + 1 => signOf_eq_band x f

/-- A band strictly inside `0, …, 4` is a displacement of at most one. -/
theorem near_of_band : ∀ x f, ¬ band x f = 0 → ¬ band x f = 4 → f ≤ x + 1 ∧ x ≤ f + 1
  | 0, 0, _, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | 0, 1, _, _ => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | 0, _ + 2, h, _ => (h rfl).elim
  | 1, 0, _, _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | _ + 2, 0, _, h => (h rfl).elim
  | x + 1, f + 1, h0, h4 => match near_of_band x f h0 h4 with
    | ⟨p, q⟩ => ⟨Nat.succ_le_succ p, Nat.succ_le_succ q⟩

/-- The quadrant read off two bands. -/
def quadC (a b : Nat) : Nat := quadS (signOfBand a) (signOfBand b)

/-- At least one coordinate is displaced by two or more. -/
def Far (a b : Nat) : Prop := a = 0 ∨ a = 4 ∨ b = 0 ∨ b = 4

instance decidableFar (a b : Nat) : Decidable (Far a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Bands across a step in `x`. -/
def EdgeX (a b a' b' : Nat) : Prop := Up2 a a' ∧ Near1 b b'

/-- Bands across a step in `y`. -/
def EdgeY (a b a' b' : Nat) : Prop := Near1 a a' ∧ Up2 b b'

instance decidableEdgeX (a b a' b' : Nat) : Decidable (EdgeX a b a' b') :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableEdgeY (a b a' b' : Nat) : Decidable (EdgeY a b a' b') :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem far_of_not_near {x f y g : Nat}
    (no : ¬ (f ≤ x + 1 ∧ x ≤ f + 1 ∧ g ≤ y + 1 ∧ y ≤ g + 1)) : Far (band x f) (band y g) :=
  match Nat.decEq (band x f) 0, Nat.decEq (band x f) 4, Nat.decEq (band y g) 0,
      Nat.decEq (band y g) 4 with
  | isTrue h, _, _, _ => Or.inl h
  | isFalse _, isTrue h, _, _ => Or.inr (Or.inl h)
  | isFalse _, isFalse _, isTrue h, _ => Or.inr (Or.inr (Or.inl h))
  | isFalse _, isFalse _, isFalse _, isTrue h => Or.inr (Or.inr (Or.inr h))
  | isFalse a0, isFalse a4, isFalse b0, isFalse b4 =>
    absurd (match near_of_band x f a0 a4, near_of_band y g b0 b4 with
      | ⟨p, q⟩, ⟨r, s⟩ => ⟨p, q, r, s⟩) no

/-- `p k` holds at every `k < n`, as a Boolean. -/
def forBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => forBelow k p && p k

theorem forBelow_sound : ∀ (n : Nat) (p : Nat → Bool), forBelow n p = true →
    ∀ k, k < n → p k = true
  | 0, _, _, k, lt => absurd lt (Nat.not_lt_zero k)
  | n + 1, p, h, k, lt =>
    have both := ListTests.and_true_iff.mp h
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | Or.inl below => forBelow_sound n p both.1 k below
    | Or.inr same => by rw [same]; exact both.2

theorem orNot_sound : ∀ {b c : Bool}, (!b || c) = true → b = true → c = true
  | true, _, h, _ => h
  | false, _, _, hb => nomatch hb

/-- The finite check that quadrant labels are near across a step in `x` where both points are far
from fixed. -/
def checkNearX : Bool :=
  forBelow 5 fun a => forBelow 5 fun b => forBelow 5 fun a' => forBelow 5 fun b' =>
    decide (EdgeX a b a' b' → Far a b → Far a' b' → Near 4 (quadC a b) (quadC a' b'))

/-- The finite check that quadrant labels are near across a step in `y` where both points are far
from fixed. -/
def checkNearY : Bool :=
  forBelow 5 fun a => forBelow 5 fun b => forBelow 5 fun a' => forBelow 5 fun b' =>
    decide (EdgeY a b a' b' → Far a b → Far a' b' → Near 4 (quadC a b) (quadC a' b'))

/-- The finite check that a cell whose four corners are far from fixed is flat for the quadrant
labels. -/
def checkCell : Bool :=
  forBelow 5 fun a00 => forBelow 5 fun b00 => forBelow 5 fun a10 => forBelow 5 fun b10 =>
    (!decide (EdgeX a00 b00 a10 b10 ∧ Far a00 b00 ∧ Far a10 b10) ||
      forBelow 5 fun a01 => forBelow 5 fun b01 =>
        (!decide (EdgeY a00 b00 a01 b01 ∧ Far a01 b01) ||
          forBelow 5 fun a11 => forBelow 5 fun b11 =>
            decide (EdgeX a01 b01 a11 b11 → EdgeY a10 b10 a11 b11 → Far a11 b11 →
              CellFlat4 (quadC a00 b00) (quadC a10 b10) (quadC a11 b11) (quadC a01 b01))))

theorem checkNearX_ok : checkNearX = true := by decide +kernel

theorem checkNearY_ok : checkNearY = true := by decide +kernel

theorem checkCell_ok : checkCell = true := by decide +kernel

/-- **Near labels across a step in `x`, away from fixed points.** If two points one step apart in
`x` each have a coordinate displaced by at least two, their quadrant labels are near. -/
theorem nearX_of_bands {a b a' b' : Nat} (ha : a < 5) (hb : b < 5) (ha' : a' < 5) (hb' : b' < 5)
    (e : EdgeX a b a' b') (fa : Far a b) (fa' : Far a' b') : Near 4 (quadC a b) (quadC a' b') :=
  of_decide_eq_true (forBelow_sound 5 _ (forBelow_sound 5 _ (forBelow_sound 5 _
    (forBelow_sound 5 _ checkNearX_ok a ha) b hb) a' ha') b' hb') e fa fa'

/-- **Near labels across a step in `y`, away from fixed points.** -/
theorem nearY_of_bands {a b a' b' : Nat} (ha : a < 5) (hb : b < 5) (ha' : a' < 5) (hb' : b' < 5)
    (e : EdgeY a b a' b') (fa : Far a b) (fa' : Far a' b') : Near 4 (quadC a b) (quadC a' b') :=
  of_decide_eq_true (forBelow_sound 5 _ (forBelow_sound 5 _ (forBelow_sound 5 _
    (forBelow_sound 5 _ checkNearY_ok a ha) b hb) a' ha') b' hb') e fa fa'

/-- **Flat cells, away from fixed points.** A cell whose four corners each have a coordinate
displaced by at least two is flat for the quadrant labels. -/
theorem cellFlat_of_bands {a00 b00 a10 b10 a01 b01 a11 b11 : Nat}
    (h1 : a00 < 5) (h2 : b00 < 5) (h3 : a10 < 5) (h4 : b10 < 5) (h5 : a01 < 5) (h6 : b01 < 5)
    (h7 : a11 < 5) (h8 : b11 < 5)
    (e1 : EdgeX a00 b00 a10 b10) (e2 : EdgeY a00 b00 a01 b01) (e3 : EdgeX a01 b01 a11 b11)
    (e4 : EdgeY a10 b10 a11 b11) (f00 : Far a00 b00) (f10 : Far a10 b10) (f01 : Far a01 b01)
    (f11 : Far a11 b11) :
    CellFlat4 (quadC a00 b00) (quadC a10 b10) (quadC a11 b11) (quadC a01 b01) :=
  have l4 := forBelow_sound 5 _ (forBelow_sound 5 _ (forBelow_sound 5 _
    (forBelow_sound 5 _ checkCell_ok a00 h1) b00 h2) a10 h3) b10 h4
  have l5 := orNot_sound l4 (decide_eq_true ⟨e1, f00, f10⟩)
  have l7 := forBelow_sound 5 _ (forBelow_sound 5 _ l5 a01 h5) b01 h6
  have l8 := orNot_sound l7 (decide_eq_true ⟨e2, f01⟩)
  have l10 := forBelow_sound 5 _ (forBelow_sound 5 _ l8 a11 h7) b11 h8
  of_decide_eq_true l10 e3 e4 f11


/-- Both components of the reading `p` (as a difference pair) are within one: the reading is within
one of zero. -/
def NearZero (p : Nat × Nat) : Prop := p.2 ≤ p.1 + 1 ∧ p.1 ≤ p.2 + 1

instance decidableNearZero (p : Nat × Nat) : Decidable (NearZero p) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem nearZero_of_eq {p : Nat × Nat} (e : p.1 = p.2) : NearZero p :=
  ⟨by rw [e]; exact Nat.le_succ _, by rw [e]; exact Nat.le_succ _⟩

theorem quadrant_eq_band (u v : Nat → Nat → Nat × Nat) (x y : Nat) :
    quadrant u v x y = quadC (band (u x y).1 (u x y).2) (band (v x y).1 (v x y).2) := by
  show quadS (signOf (u x y).1 (u x y).2) (signOf (v x y).1 (v x y).2) =
    quadS (signOfBand (band (u x y).1 (u x y).2)) (signOfBand (band (v x y).1 (v x y).2))
  rw [signOf_eq_band, signOf_eq_band]

/-- **Some point has both readings within one of zero.** Let `u` and `v` be integer readings on the
grid `0, …, N`, as difference pairs, with `u` not above zero on the left side and not below zero on
the right, `v` not above zero on the bottom and not below zero on the top. Along a step in `x`, let
`u` rise by zero, one or two and `v` change by at most one; along a step in `y`, let `v` rise by
zero, one or two and `u` change by at most one. Then some point has both readings within one of
zero. If none had, the quadrant labels would be near (`nearX_of_bands`, `nearY_of_bands`) and
every cell flat (`cellFlat_of_bands`), against `sign_change_cell`. -/
theorem small_readings_point {N : Nat} (u v : Nat → Nat → Nat × Nat)
    (left : ∀ y, y ≤ N → (u 0 y).1 ≤ (u 0 y).2)
    (right : ∀ y, y ≤ N → (u N y).2 ≤ (u N y).1)
    (bottom : ∀ x, x ≤ N → (v x 0).1 ≤ (v x 0).2)
    (top : ∀ x, x ≤ N → (v x N).2 ≤ (v x N).1)
    (uAlongX : ∀ x y, x < N → y ≤ N → RiseUpTo2 (u x y) (u (x + 1) y))
    (vAlongX : ∀ x y, x < N → y ≤ N → MoveAtMostOne (v x y) (v (x + 1) y))
    (uAlongY : ∀ x y, x ≤ N → y < N → MoveAtMostOne (u x y) (u x (y + 1)))
    (vAlongY : ∀ x y, x ≤ N → y < N → RiseUpTo2 (v x y) (v x (y + 1))) :
    ∃ x y, x ≤ N ∧ y ≤ N ∧ NearZero (u x y) ∧ NearZero (v x y) :=
  match @CausalGrowth.searchBelow (fun x => ∃ y, y < N + 1 ∧ NearZero (u x y) ∧ NearZero (v x y))
      (fun x => CausalGrowth.searchBelow (fun y => NearZero (u x y) ∧ NearZero (v x y)) (N + 1))
      (N + 1) with
  | isTrue found => match found with
    | ⟨x, hx, y, hy, nz⟩ => ⟨x, y, Nat.le_of_lt_succ hx, Nat.le_of_lt_succ hy, nz⟩
  | isFalse absent => False.elim <|
    have none : ∀ x y, x ≤ N → y ≤ N → ¬ (NearZero (u x y) ∧ NearZero (v x y)) :=
      fun x y hx hy nz => absent ⟨x, Nat.lt_succ_of_le hx, y, Nat.lt_succ_of_le hy, nz⟩
    have far : ∀ x y, x ≤ N → y ≤ N →
        Far (band (u x y).1 (u x y).2) (band (v x y).1 (v x y).2) :=
      fun x y hx hy => far_of_not_near fun ⟨a, b, c, d⟩ => none x y hx hy ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have nearX : ∀ x y, x < N → y ≤ N →
        Near 4 (quadrant u v x y) (quadrant u v (x + 1) y) := fun x y hx hy => by
      rw [quadrant_eq_band u v, quadrant_eq_band u v]
      exact nearX_of_bands (band_lt _ _) (band_lt _ _) (band_lt _ _) (band_lt _ _)
        ⟨band_up2_of (uAlongX x y hx hy), band_near1_of (vAlongX x y hx hy)⟩
        (far x y (Nat.le_of_lt hx) hy) (far (x + 1) y hx hy)
    have nearY : ∀ x y, x ≤ N → y < N →
        Near 4 (quadrant u v x y) (quadrant u v x (y + 1)) := fun x y hx hy => by
      rw [quadrant_eq_band u v, quadrant_eq_band u v]
      exact nearY_of_bands (band_lt _ _) (band_lt _ _) (band_lt _ _) (band_lt _ _)
        ⟨band_near1_of (uAlongY x y hx hy), band_up2_of (vAlongY x y hx hy)⟩
        (far x y hx (Nat.le_of_lt hy)) (far x (y + 1) hx hy)
    have apart : ∀ y, y ≤ N → ¬ ((u 0 y).1 = (u 0 y).2 ∧ (v 0 y).1 = (v 0 y).2) :=
      fun y hy ⟨e1, e2⟩ => none 0 y (Nat.zero_le N) hy ⟨nearZero_of_eq e1, nearZero_of_eq e2⟩
    match sign_change_cell u v left right bottom top apart nearX nearY with
    | ⟨x, y, hx, hy, unflat, _⟩ => unflat (by
        rw [quadrant_eq_band u v, quadrant_eq_band u v, quadrant_eq_band u v,
          quadrant_eq_band u v]
        exact cellFlat_of_bands (band_lt _ _) (band_lt _ _) (band_lt _ _) (band_lt _ _)
          (band_lt _ _) (band_lt _ _) (band_lt _ _) (band_lt _ _)
          ⟨band_up2_of (uAlongX x y hx (Nat.le_of_lt hy)),
            band_near1_of (vAlongX x y hx (Nat.le_of_lt hy))⟩
          ⟨band_near1_of (uAlongY x y (Nat.le_of_lt hx) hy),
            band_up2_of (vAlongY x y (Nat.le_of_lt hx) hy)⟩
          ⟨band_up2_of (uAlongX x (y + 1) hx hy), band_near1_of (vAlongX x (y + 1) hx hy)⟩
          ⟨band_near1_of (uAlongY (x + 1) y hx hy), band_up2_of (vAlongY (x + 1) y hx hy)⟩
          (far x y (Nat.le_of_lt hx) (Nat.le_of_lt hy)) (far (x + 1) y hx (Nat.le_of_lt hy))
          (far x (y + 1) (Nat.le_of_lt hx) hy) (far (x + 1) (y + 1) hx hy))

/-- The first reading of a map: `x - first x y`. -/
def readFirst {N : Nat} (F : GridMap N) (x y : Nat) : Nat × Nat := (x, F.first x y)

/-- The second reading of a map: `y - second x y`. -/
def readSecond {N : Nat} (F : GridMap N) (x y : Nat) : Nat × Nat := (y, F.second x y)

/-- **A nearly fixed point in two dimensions.** Every map of the grid square `0, …, N` to itself in
which one step along an axis changes each coordinate of the image by at most one has a point
`(x, y)` that it moves by at most one in each coordinate. The case of `small_readings_point` at
the readings `x - first x y` and `y - second x y` (`stepOne_rise`, `stepOne_within`). The bound one
cannot be lowered at any size (`fixed_free_iff`). -/
theorem nearly_fixed_point {N : Nat} (F : GridMap N) :
    ∃ x y, x ≤ N ∧ y ≤ N ∧ NearlyFixed F 1 x y :=
  match small_readings_point (readFirst F) (readSecond F) (fun _ _ => Nat.zero_le _)
      (fun y hy => F.firstWithin N y (Nat.le_refl N) hy) (fun _ _ => Nat.zero_le _)
      (fun x hx => F.secondWithin x N hx (Nat.le_refl N))
      (fun x y hx hy => stepOne_rise (F.firstAlongX x y hx hy))
      (fun x y hx hy => stepOne_within (F.secondAlongX x y hx hy))
      (fun x y hx hy => stepOne_within (F.firstAlongY x y hx hy))
      (fun x y hx hy => stepOne_rise (F.secondAlongY x y hx hy)) with
  | ⟨x, y, hx, hy, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨x, y, hx, hy, a, b, c, d⟩
/-! ## Walls -/

/-- The shift of the first coordinate: one column on, the last column back one. -/
def shiftFirst (N x _ : Nat) : Nat := if x < N then x + 1 else N - 1

theorem shift_lt {N x y : Nat} (h : x < N) : shiftFirst N x y = x + 1 := if_pos h

theorem shift_ge {N x y : Nat} (h : ¬ x < N) : shiftFirst N x y = N - 1 := if_neg h

/-- The shift as a map of the grid square: each column one on, the last column back one, the row
kept. -/
def shiftMap (N : Nat) : GridMap N where
  first := shiftFirst N
  second _ y := y
  firstWithin x _ _ _ := match Nat.decLt x N with
    | isTrue h => by rw [shift_lt h]; exact h
    | isFalse h => by rw [shift_ge h]; exact Nat.sub_le N 1
  secondWithin _ _ _ hy := hy
  firstAlongX x _ hx _ := by
    rw [shift_lt hx]
    exact match Nat.decLt (x + 1) N with
      | isTrue h' => by rw [shift_lt h']; exact Or.inr (Or.inl rfl)
      | isFalse h' =>
        have e : x + 1 = N := Nat.le_antisymm hx (Nat.ge_of_not_lt h')
        by rw [shift_ge h']; exact Or.inr (Or.inr (by rw [← e, Naturals.add_sub_cancel]))
  firstAlongY _ _ _ _ := Or.inl rfl
  secondAlongX _ _ _ _ := Or.inl rfl
  secondAlongY _ _ _ _ := Or.inr (Or.inl rfl)

/-- **The shift fixes no point.** For every `N ≥ 1`, the shift moves every point of the grid. -/
theorem shift_no_fixed {N : Nat} (one : 1 ≤ N) :
    ¬ ∃ x y, x ≤ N ∧ y ≤ N ∧ NearlyFixed (shiftMap N) 0 x y :=
  fun ⟨x, y, hx, _, h1, h2, _, _⟩ =>
    match Nat.decLt x N with
    | isTrue h => Nat.not_succ_le_self x (by
        have g : shiftFirst N x y ≤ x + 0 := h1
        rw [shift_lt h] at g
        exact g)
    | isFalse h =>
      have e : x = N := Nat.le_antisymm hx (Nat.ge_of_not_lt h)
      have g' : N ≤ N - 1 := by
        have g : x ≤ shiftFirst N x y + 0 := h2
        rw [shift_ge h, e] at g
        exact g
      Nat.lt_irrefl N (Nat.lt_of_le_of_lt g' (Nat.sub_lt one (by decide : 0 < 1)))

/-- **A map with no fixed point exists exactly when `1 ≤ N`.** On the grid with `N = 0` the one
point is fixed; for `N ≥ 1` the shift fixes none. So the bound one of `nearly_fixed_point` cannot
be lowered at any size. -/
theorem fixed_free_iff (N : Nat) :
    (∃ F : GridMap N, ¬ ∃ x y, x ≤ N ∧ y ≤ N ∧ NearlyFixed F 0 x y) ↔ 1 ≤ N :=
  ⟨fun ⟨F, free⟩ => match N, F, free with
    | 0, F, free => absurd ⟨0, 0, Nat.le_refl 0, Nat.le_refl 0,
        F.firstWithin 0 0 (Nat.le_refl 0) (Nat.le_refl 0), Nat.zero_le _,
        F.secondWithin 0 0 (Nat.le_refl 0) (Nat.le_refl 0), Nat.zero_le _⟩ free
    | k + 1, _, _ => Nat.succ_le_succ (Nat.zero_le k),
   fun one => ⟨shiftMap N, shift_no_fixed one⟩⟩

/-- **One is the least bound, for every `N ≥ 1`.** Every such map of every grid square moves some
point by at most one in each coordinate, and for every `N ≥ 1` some such map moves every point. -/
theorem one_is_least :
    (∀ (N : Nat) (F : GridMap N), ∃ x y, x ≤ N ∧ y ≤ N ∧ NearlyFixed F 1 x y) ∧
      ∀ N, 1 ≤ N → ∃ F : GridMap N, ¬ ∃ x y, x ≤ N ∧ y ≤ N ∧ NearlyFixed F 0 x y :=
  ⟨fun _ F => nearly_fixed_point F, fun N one => (fixed_free_iff N).mpr one⟩
theorem upto_one {P : Nat → Prop} (p0 : P 0) (p1 : P 1) : ∀ x, x ≤ 1 → P x
  | 0, _ => p0
  | 1, _ => p1
  | x + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero x)

/-- The first reading of the nearness wall. -/
def wallFirst : Nat → Nat → Nat × Nat
  | 1, _ => (1, 0)
  | _, _ => (0, 1)

/-- The second reading of the nearness wall. -/
def wallSecond : Nat → Nat → Nat × Nat
  | 0, 1 => (0, 0)
  | 1, 1 => (1, 0)
  | _, _ => (0, 1)

/-- **Nearness of the labels is needed in `sign_change_cell`.** On the grid with `N = 1`, these two
readings meet every side condition and are not both zero on the left side, but the labels at
`(0, 1)` and `(1, 1)` are opposite quadrants (`2` and `0`), and the one cell carries only three
quadrants (`2`, `3`, `0`, `2`). -/
theorem near_labels_needed :
    (∀ y, y ≤ 1 → (wallFirst 0 y).1 ≤ (wallFirst 0 y).2) ∧
    (∀ y, y ≤ 1 → (wallFirst 1 y).2 ≤ (wallFirst 1 y).1) ∧
    (∀ x, x ≤ 1 → (wallSecond x 0).1 ≤ (wallSecond x 0).2) ∧
    (∀ x, x ≤ 1 → (wallSecond x 1).2 ≤ (wallSecond x 1).1) ∧
    (∀ y, y ≤ 1 → ¬ ((wallFirst 0 y).1 = (wallFirst 0 y).2 ∧
      (wallSecond 0 y).1 = (wallSecond 0 y).2)) ∧
    ¬ Near 4 (quadrant wallFirst wallSecond 0 1) (quadrant wallFirst wallSecond 1 1) ∧
    ¬ ∃ x y, x < 1 ∧ y < 1 ∧
      AllPlaces (quadrant wallFirst wallSecond x y) (quadrant wallFirst wallSecond (x + 1) y)
        (quadrant wallFirst wallSecond (x + 1) (y + 1)) (quadrant wallFirst wallSecond x (y + 1)) :=
  ⟨by apply upto_one <;> decide, by apply upto_one <;> decide, by apply upto_one <;> decide,
    by apply upto_one <;> decide, by apply upto_one <;> decide, by decide,
    fun ⟨x, y, hx, hy, all⟩ => by
      have x0 : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
      have y0 : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
      subst x0
      subst y0
      exact absurd all (by decide)⟩

/-! ## One dimension -/

/-- **A nearly fixed point on a line.** A map of `0, …, N` to itself that moves neighbours to
neighbours moves some point by at most one. If the map is not below the diagonal at `N`, then `N`
is fixed. Otherwise the mark of `F x < x` is zero at `0` and one at `N`, so it rises across some
step (the core's `rises_between`), and the point before that step is moved by at most one. -/
theorem nearly_fixed_on_line {N : Nat} (F : Nat → Nat) (within : ∀ x, x ≤ N → F x ≤ N)
    (step : ∀ x, x < N → StepOne (F x) (F (x + 1))) :
    ∃ x, x ≤ N ∧ F x ≤ x + 1 ∧ x ≤ F x + 1 :=
  match Nat.decLt (F N) N with
  | isFalse notBelow =>
    ⟨N, Nat.le_refl N, Nat.le_succ_of_le (within N (Nat.le_refl N)),
      Nat.le_succ_of_le (Nat.ge_of_not_lt notBelow)⟩
  | isTrue under =>
    have rise : mark (F 0 < 0) < mark (F N < N) :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (mark_zero (Nat.not_lt_zero (F 0)))) (mark_pos.mpr under)
    match rises_between (q := fun x => mark (F x < x)) (Nat.zero_le N) rise with
    | ⟨i, _, lt, up⟩ =>
      have up' : mark (F i < i) < mark (F (i + 1) < i + 1) := up
      have below : i ≤ F i := Nat.ge_of_not_lt fun b =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le up' (Nat.le_trans (mark_le_one _) (mark_pos.mpr b)))
      have drop : F (i + 1) ≤ i :=
        Nat.le_of_lt_succ (mark_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) up'))
      ⟨i, Nat.le_of_lt lt, Nat.le_trans (step_le (step i lt)) (Nat.succ_le_succ drop),
        Nat.le_succ_of_le below⟩

/-- A map of the line as a map of the grid square that keeps the second coordinate. -/
def lineMap {N : Nat} (F : Nat → Nat) (within : ∀ x, x ≤ N → F x ≤ N)
    (step : ∀ x, x < N → StepOne (F x) (F (x + 1))) : GridMap N where
  first x _ := F x
  second _ y := y
  firstWithin x _ hx _ := within x hx
  secondWithin _ _ _ hy := hy
  firstAlongX x _ hx _ := step x hx
  firstAlongY _ _ _ _ := Or.inl rfl
  secondAlongX _ _ _ _ := Or.inl rfl
  secondAlongY _ _ _ _ := Or.inr (Or.inl rfl)

/-- **The line as a case of the grid.** `nearly_fixed_on_line` again, now from
`nearly_fixed_point` at the map that keeps the second coordinate. -/
theorem nearly_fixed_on_line_of_grid {N : Nat} (F : Nat → Nat) (within : ∀ x, x ≤ N → F x ≤ N)
    (step : ∀ x, x < N → StepOne (F x) (F (x + 1))) :
    ∃ x, x ≤ N ∧ F x ≤ x + 1 ∧ x ≤ F x + 1 :=
  match nearly_fixed_point (lineMap F within step) with
  | ⟨x, _, hx, _, h1, h2, _, _⟩ => ⟨x, hx, h1, h2⟩

end GridFixedPoint

end Becoming
