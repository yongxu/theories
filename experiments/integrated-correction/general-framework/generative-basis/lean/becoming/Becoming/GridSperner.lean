import Becoming.GridFixedPoint
import Becoming.Flow

/-!
# Winding and Sperner parity on the square and the right triangle

For a near grid on a cycle of at least three places, `boundary_cell_sum` identifies the
boundary walk with the sum of the cell turns. If the cells are flat, the boundary walk
is alike zero. For every cycle size, the stock equal-sides law for flat grids follows from
the edge-label identity without reversing a walk.

For a square grid on three places with w whole boundary rounds in either direction,
`square_winding` gives the signed cell excess in that direction and the parity of w for the
tricolored triangle count. `square_sperner` is its one-round case in either orientation.
Give the standard right triangle three available labels, distinct corner labels, and only
the two endpoint labels on each side. Then `triangle_sperner_signed` gives a signed cell
excess of one in one orientation and `triangle_sperner` gives odd parity.

Walls for the triangle. With one corner inequality dropped the count can be zero
(`repeated_corner_wall`, on the unit triangle); with the corners distinct and only the bottom
side condition dropped it can be two (`bottom_side_wall`, at `N = 2`). That the left and the
hypotenuse conditions are each needed is not shown. Not proved here: Sperner's lemma for an
arbitrary triangulation, or in a dimension above two.
-/

namespace Becoming
namespace GridSperner

open Integers (Same plus swap)
open CircleAggregation GridFixedPoint

/-- Equality of the represented differences is decided by natural-number equality. -/
local instance decidableSame (a b : Diff) : Decidable (Same a b) :=
  inferInstanceAs (Decidable (a.1 + b.2 = b.1 + a.2))

/-- Apply a four-corner quantity in counterclockwise order from the lower left. -/
def atCorners {α : Type} (f : GridLabels Nat) (q : Nat → Nat → Nat → Nat → α) (x y : Nat) :=
  q (f x y) (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1))

/-- Turns of the closed four-step walk through the given three-place cycle labels in order. -/
def walkTurn (a b c d : Nat) := turns 3 (loop4 a b c d) 4

/-- Indicator that three vertices have three distinct labels. -/
def rainbow (a b c : Nat) := mark (a ≠ b ∧ b ≠ c ∧ c ≠ a)

/-- The diagonal joins the lower-right and upper-left vertices. -/
def triangles (a b c d : Nat) := rainbow a b d + rainbow b c d

/-- Indicator that the four-corner walk turns one full round forward. -/
def forward (a b c d : Nat) := mark (Same (walkTurn a b c d) (3, 0))
/-- Indicator that the four-corner walk turns one full round backward. -/
def backward (a b c d : Nat) := mark (Same (walkTurn a b c d) (0, 3))
/-- Indicator that both small triangles of the cell have three distinct labels. -/
def doubleHit (a b c d : Nat) := mark (triangles a b c d = 2)

/-- Any predicate holding for all quadruples below three holds at each in-bounds cell of a three-place near grid. -/
theorem on_corners {P : Nat → Nat → Nat → Nat → Prop}
    (table : ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 → ∀ d, d < 3 → P a b c d)
    {N : Nat} (F : NearGrid N 3) {x y : Nat} (hx : x < N) (hy : y < N) :
    P (F.rule x y) (F.rule (x + 1) y) (F.rule (x + 1) (y + 1)) (F.rule x (y + 1)) :=
  table _ (F.within _ _ (Nat.le_of_lt hx) (Nat.le_of_lt hy))
    _ (F.within _ _ hx (Nat.le_of_lt hy)) _ (F.within _ _ hx hy)
    _ (F.within _ _ (Nat.le_of_lt hx) hy)

/-- At each cell inside a three-place near grid, a zero walk turn gives zero or two
tricolored triangles and a full turn in either direction gives one. -/
theorem three_place_cell {N : Nat} (F : NearGrid N 3) {x y : Nat} (hx : x < N) (hy : y < N) :
    let t := cellTurns F x y
    let k := atCorners F.rule triangles x y
    (Same t (0, 0) ∧ (k = 0 ∨ k = 2)) ∨ (Same t (3, 0) ∧ k = 1) ∨ (Same t (0, 3) ∧ k = 1) := by
  apply on_corners (P := fun a b c d =>
    (Same (walkTurn a b c d) (0, 0) ∧ (triangles a b c d = 0 ∨ triangles a b c d = 2)) ∨
    (Same (walkTurn a b c d) (3, 0) ∧ triangles a b c d = 1) ∨
    (Same (walkTurn a b c d) (0, 3) ∧ triangles a b c d = 1)) _ F hx hy
  apply below_three <;> apply below_three <;> apply below_three <;> apply below_three <;> decide

/-- At each cell inside a three-place near grid, the edge difference counts signed full turns.
The two triangles contribute one per turning cell and two per double hit. The walk and edge-label
turns agree because each reversed near step on three places is the swapped forward step
(`CircleAggregation.move_reverse`). The proof below checks the 81 possible corner labelings. -/
theorem cell_counts {N : Nat} (F : NearGrid N 3) {x y : Nat} (hx : x < N) (hy : y < N) :
    let q := fun f => atCorners F.rule f x y
    Same (cellTurn (hMove F) (vMove F) x y) (3 * q forward, 3 * q backward) ∧
    q triangles = q forward + q backward + (q doubleHit + q doubleHit) := by
  apply on_corners (P := fun a b c d =>
    Same (rim (move 3 a b) (move 3 b c) (move 3 a d) (move 3 d c))
      (3 * forward a b c d, 3 * backward a b c d) ∧
    triangles a b c d = forward a b c d + backward a b c d + (doubleHit a b c d + doubleHit a b c d))
    _ F hx hy
  apply below_three <;> apply below_three <;> apply below_three <;> apply below_three <;> decide

/-- For a near grid on at least three places, the boundary walk is alike the rim formed from the four forward side sums. -/
theorem boundary_rim {N n : Nat} (hn : 3 ≤ n) (F : NearGrid N n) :
    Same (boundaryTurns F) (rim (bottomTurns F) (rightTurns F) (leftTurns F) (topTurns F)) := by
  have topBack := @turns_reverse n hn N (fun t => F.rule t N)
    (fun t ht => F.nearFirst t N ht (Nat.le_refl _))
  have leftBack := @turns_reverse n hn N (fun t => F.rule 0 t)
    (fun t ht => F.nearSecond 0 t (Nat.zero_le _) ht)
  exact (Integers.Same.refl _).add ((topBack.add leftBack).trans
    (Integers.Same.of_eq (congrArg swap (plus_comm _ _))))

/-- For a near grid on at least three places, the boundary walk is alike the sum of all edge-label cell turns. -/
theorem boundary_cell_sum {N n : Nat} (hn : 3 ≤ n) (F : NearGrid N n) :
    Same (boundaryTurns F) (cellSum N N (cellTurn (hMove F) (vMove F))) := by
  have rect := rectangle_turns (hMove F) (vMove F) N N
  rw [rowSum_eq_at, rowSum_eq_at, colSum_eq, colSum_eq] at rect
  exact (boundary_rim hn F).trans rect.symm

/-- For a flat near grid on at least three places, summing the zero cell turns gives zero
boundary walk, with the stock zero-walk theorem's type. -/
theorem flat_boundary_walk {N n : Nat} (three : 3 ≤ n) (F : NearGrid N n)
    (flat : CellsFlat F) : Same (boundaryTurns F) (0, 0) :=
  (boundary_cell_sum three F).trans (pairSum_zero N fun y hy =>
    pairSum_zero N fun x hx => flat_iff_zero.mp flat x y hx hy)

/-- On a flat near grid of any cycle size, bottom then right and left then top have alike sums. -/
theorem flat_forward_sides {N n : Nat} (F : NearGrid N n) (flat : CellsFlat F) :
    Same (plus (bottomTurns F) (rightTurns F)) (plus (leftTurns F) (topTurns F)) := by
  have sides := flat_square_sides flat
  rw [rowSum_eq_at, rowSum_eq_at, colSum_eq, colSum_eq] at sides
  exact sides

/-- Sum a natural-valued reading over the cells of a rectangle of width w and height k. -/
def gridTotal (w k : Nat) (f : GridLabels Nat) := sumBelow k fun y => sumBelow w fun x => f x y

/-- Two natural-valued functions agreeing below n have equal sums below n. -/
theorem sumBelow_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumBelow n f = sumBelow n g :=
  total_congr_on fun i hi => h i ((Nat.zero_add n) ▸ steps_within hi)

/-- Two natural-valued readings agreeing on all cells of a rectangle have equal totals there. -/
theorem gridTotal_congr {w k : Nat} {f g : GridLabels Nat} (h : ∀ x y, x < w → y < k → f x y = g x y) :
    gridTotal w k f = gridTotal w k g :=
  sumBelow_congr fun y hy => sumBelow_congr fun x hx => h x y hx hy

/-- The total of a pointwise sum on a rectangle is the sum of the two totals. -/
theorem gridTotal_add (w k : Nat) (f g : GridLabels Nat) :
    gridTotal w k (fun x y => f x y + g x y) = gridTotal w k f + gridTotal w k g :=
  (sumBelow_congr (n := k) fun y _ => total_add (fun x => f x y) (fun x => g x y) (steps 0 w)).trans
    (total_add _ _ _)

/-- If every pair below n is alike the corresponding pair of s-scaled values, its sum is alike the pair of s-scaled totals. -/
theorem sum_scaled {n : Nat} {f : Nat → Diff} {p m : Nat → Nat} (s : Nat)
    (h : ∀ i, i < n → Same (f i) (s * p i, s * m i)) :
    Same (pairSum n f) (s * sumBelow n p, s * sumBelow n m) := by
  induction n with
  | zero => exact Integers.Same.refl (0, 0)
  | succ n ih =>
    rw [pairSum_succ, sumBelow_succ, sumBelow_succ, Nat.mul_add, Nat.mul_add]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self _))

/-- Sum a natural-valued four-corner statistic over the cells of the square. -/
def countCells (N : Nat) (f : GridLabels Nat) (q : Nat → Nat → Nat → Nat → Nat) :=
  gridTotal N N (atCorners f q)

/-- For every three-place near grid, the boundary counts signed full turns and the triangle
total counts single hits once and double hits twice. -/
theorem grid_counts {N : Nat} (F : NearGrid N 3) :
    let k := countCells N F.rule
    Same (boundaryTurns F) (3 * k forward, 3 * k backward) ∧
    k triangles = k forward + k backward + (k doubleHit + k doubleHit) := by
  constructor
  · exact (boundary_cell_sum (Nat.le_refl 3) F).trans (sum_scaled 3 fun y hy =>
      sum_scaled 3 fun x hx => (cell_counts F hx hy).1)
  · exact (gridTotal_congr (fun x y hx hy => (cell_counts F (x := x) (y := y) hx hy).2)).trans
      ((gridTotal_add N N _ _).trans (Naturals.add_congr (gridTotal_add N N _ _) (gridTotal_add N N _ _)))

/-- On a three-place near grid with w whole boundary rounds in either orientation, the cell
count in that direction equals the opposite count plus w and the triangle count has parity w. -/
theorem square_winding {N : Nat} (F : NearGrid N 3) (w : Nat) :
    let k := countCells N F.rule
    (Same (boundaryTurns F) (3 * w, 0) → k forward = k backward + w ∧
      ∃ j, k triangles = j + j + w % 2) ∧
    (Same (boundaryTurns F) (0, 3 * w) → k backward = k forward + w ∧
      ∃ j, k triangles = j + j + w % 2) := by
  let k := countCells N F.rule
  obtain ⟨signed, count⟩ := grid_counts F
  have parity (p m : Nat) (excess : p = m + w)
      (total : k triangles = p + m + (k doubleHit + k doubleHit)) :
      ∃ j, k triangles = j + j + w % 2 := by
    let u := m + k doubleHit
    let v := w / 2
    have split : w = (v + v) + w % 2 := by
      have h := (CoreHelpers.div_mod_decomp (y := 2) (Nat.succ_pos 1) w).1
      rw [Nat.mul_two] at h
      exact h
    refine ⟨u + v, total.trans ?_⟩
    calc p + m + (k doubleHit + k doubleHit) = u + u + w := by
           rw [excess, Nat.add_right_comm m w m, Nat.add_right_comm (m + m) w,
             Nat.add_add_add_comm m m]
         _ = u + u + (v + v + w % 2) := congrArg (u + u + ·) split
         _ = (u + v) + (u + v) + w % 2 := by
           rw [← Nat.add_assoc (u + u), Nat.add_add_add_comm u u]
  constructor
  · intro turns
    have e : 3 * k forward + 0 = 3 * w + 3 * k backward := signed.symm.trans turns
    have exc : k forward = k backward + w := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 2)
      (e.trans ((Nat.add_comm _ _).trans (Nat.mul_add _ _ _).symm))
    exact ⟨exc, parity _ _ exc count⟩
  · intro turns
    have e : 3 * k forward + 3 * w = 0 + 3 * k backward := signed.symm.trans turns
    rw [Nat.zero_add] at e
    have exc : k backward = k forward + w := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 2)
      (e.symm.trans (Nat.mul_add _ _ _).symm)
    have rev := count.trans (congrArg (· + (k doubleHit + k doubleHit))
      (Nat.add_comm (k forward) (k backward)))
    exact ⟨exc, parity _ _ exc rev⟩

/-- On a three-place near grid with zero boundary turn, equally many cells turn in each
direction and the tricolored triangle count is even. -/
theorem square_zero_rounds {N : Nat} (F : NearGrid N 3) (zero : Same (boundaryTurns F) (0, 0)) :
    let k := countCells N F.rule
    k forward = k backward ∧ ∃ j, k triangles = j + j :=
  (square_winding F 0).1 zero

/-- On a three-place near grid with one positive boundary round, the forward cell count exceeds
the backward cell count by one and the tricolored triangle count is odd. One negative round
on such a grid reverses the signed excess and also gives odd parity. -/
theorem square_sperner {N : Nat} (F : NearGrid N 3) :
    let k := countCells N F.rule
    (Same (boundaryTurns F) (3, 0) → k forward = k backward + 1 ∧
      ∃ j, k triangles = j + j + 1) ∧
    (Same (boundaryTurns F) (0, 3) → k backward = k forward + 1 ∧
      ∃ j, k triangles = j + j + 1) :=
  square_winding F 1

/-- On the three-place cycle, if the walk starts at a and stays in {a, b} through step n,
where both a and b are places, its turns represent the single move from a to its endpoint. -/
theorem two_label_side {a b : Nat} (ha : a < 3) (hb : b < 3) (w : Nat → Nat) (start : w 0 = a) :
    ∀ n, (∀ i, i ≤ n → w i = a ∨ w i = b) → Same (turns 3 w n) (move 3 a (w n))
  | 0, _ => by rw [start, move_self]; exact Integers.Same.refl _
  | n + 1, side => by
    have ih := two_label_side ha hb w start n fun i hi => side i (Nat.le_succ_of_le hi)
    refine (ih.add (Integers.Same.refl (move 3 (w n) (w (n + 1))))).trans ?_
    have step : ∀ i, i < 3 → ∀ j, j < 3 → ∀ u v : Nat,
        (u = i ∨ u = j) → (v = i ∨ v = j) →
        Same (plus (move 3 i u) (move 3 u v)) (move 3 i v) := by
      apply below_three <;> apply below_three <;> intro u v hu hv <;>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    exact step a ha b hb _ _ (side n (Nat.le_succ _)) (side (n + 1) (Nat.le_refl _))

/-- Copy each row's hypotenuse label to its right. Values of the input beyond the triangle
are unrestricted. -/
def fill (N : Nat) (f : GridLabels Nat) (x y : Nat) := f (CoreHelpers.natMin x (N - y)) y

/-- The row-copied labeling as a three-place near grid, given labels below three on the triangle. -/
def filledGrid (N : Nat) (f : GridLabels Nat)
    (within : ∀ x y, y ≤ N → x ≤ N - y → f x y < 3) : NearGrid N 3 where
  rule := fill N f
  within _ y _ hy := within _ y hy (CoreHelpers.natMin_le_right _ _)
  nearFirst _ y _ hy := near_three _ (within _ y hy (CoreHelpers.natMin_le_right _ _)) _
    (within _ y hy (CoreHelpers.natMin_le_right _ _))
  nearSecond _ y _ hy := near_three _ (within _ y (Nat.le_of_lt hy) (CoreHelpers.natMin_le_right _ _)) _
    (within _ (y + 1) hy (CoreHelpers.natMin_le_right _ _))

/-- Count the lower triangle when its upper-left vertex fits, and the upper triangle
when its upper-right vertex fits. The total runs over the rows and columns below N. -/
def triangleCount (N : Nat) (f : GridLabels Nat) := gridTotal N N fun x y =>
  (if x ≤ N - (y + 1) then rainbow (f x y) (f (x + 1) y) (f x (y + 1)) else 0) +
  (if x < N - (y + 1) then rainbow (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1)) else 0)

/-- Total of a cell statistic on the triangle. A full cell uses its four corners. At the
hypotenuse the remaining triangle uses its upper-left corner twice, a stationary fourth step. -/
def triangleCellTotal (N : Nat) (f : GridLabels Nat) (q : Nat → Nat → Nat → Nat → Nat) :=
  gridTotal N N fun x y =>
    let r := N - (y + 1)
    if x < r then atCorners f q x y
    else if x = r then q (f x y) (f (x + 1) y) (f x (y + 1)) (f x (y + 1))
    else 0

/-- If a cell statistic vanishes on the two repeated hypotenuse labels of each filler row,
its filled-square total is exactly its total over full and partial cells of the triangle. -/
theorem fill_cell_total (N : Nat) (f : GridLabels Nat) (q : Nat → Nat → Nat → Nat → Nat)
    (zero : ∀ y, y < N →
      let a := f (N - y) y
      let d := f (N - (y + 1)) (y + 1)
      q a a d d = 0) :
    countCells N (fill N f) q = triangleCellTotal N f q := by
  apply gridTotal_congr
  intro x y _ hy
  let r := N - (y + 1)
  change q (f (CoreHelpers.natMin x (N - y)) y) (f (CoreHelpers.natMin (x + 1) (N - y)) y)
    (f (CoreHelpers.natMin (x + 1) r) (y + 1)) (f (CoreHelpers.natMin x r) (y + 1)) =
    (if x < r then atCorners f q x y else if x = r then _ else 0)
  rw [show N - y = r + 1 from CoreHelpers.sub_eq_sub_succ_add_one hy]
  match Nat.lt_trichotomy x r with
  | .inl lt =>
    rw [if_pos lt,
      CoreHelpers.natMin_eq_left (Nat.le_succ_of_le (Nat.le_of_lt lt)),
      CoreHelpers.natMin_eq_left (Nat.succ_le_succ (Nat.le_of_lt lt)),
      CoreHelpers.natMin_eq_left lt, CoreHelpers.natMin_eq_left (Nat.le_of_lt lt)]
    rfl
  | .inr (.inl eqn) =>
    subst x
    rw [if_neg (Nat.lt_irrefl r), if_pos rfl,
      CoreHelpers.natMin_eq_left (Nat.le_succ r), CoreHelpers.natMin_eq_left (Nat.le_refl (r + 1)),
      CoreHelpers.natMin_eq_right (Nat.le_succ r), CoreHelpers.natMin_eq_left (Nat.le_refl r)]
  | .inr (.inr gt) =>
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt)), if_neg (Nat.ne_of_gt gt),
      CoreHelpers.natMin_eq_right gt, CoreHelpers.natMin_eq_right (Nat.le_succ_of_le gt),
      CoreHelpers.natMin_eq_right (Nat.le_succ_of_le (Nat.le_of_lt gt)),
      CoreHelpers.natMin_eq_right (Nat.le_of_lt gt)]
    have h := zero y hy
    change q (f (N - y) y) (f (N - y) y) (f r (y + 1)) (f r (y + 1)) = 0 at h
    rw [CoreHelpers.sub_eq_sub_succ_add_one hy] at h
    exact h

/-- Copying each hypotenuse label rightward along its row preserves the tricolored triangle
count exactly, for every labeling. Each added triangle has two equal vertices. -/
theorem fill_count (N : Nat) (f : GridLabels Nat) :
    countCells N (fill N f) triangles = triangleCount N f := by
  refine (fill_cell_total N f triangles (fun y _ =>
    Naturals.add_congr (mark_zero fun h => h.1 rfl) (mark_zero fun h => h.2.1 rfl))).trans ?_
  apply gridTotal_congr
  intro x y _ _
  let r := N - (y + 1)
  change (if x < r then atCorners f triangles x y else if x = r then _ else 0) =
    (if x ≤ r then _ else 0) + (if x < r then _ else 0)
  match Nat.lt_trichotomy x r with
  | .inl lt => rw [if_pos lt, if_pos (Nat.le_of_lt lt), if_pos lt]; rfl
  | .inr (.inl eqn) =>
    subst x
    rw [if_neg (Nat.lt_irrefl r), if_pos rfl, if_pos (Nat.le_refl r), if_neg (Nat.lt_irrefl r)]
    exact congrArg (_ + ·) (mark_zero fun h => h.2.1 rfl)
  | .inr (.inr gt) =>
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt)), if_neg (Nat.ne_of_gt gt),
      if_neg (Nat.not_le_of_gt gt), if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt))]

/-- Three distinct corners on the three-place cycle contribute one round in either orientation. -/
theorem corner_round : ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 →
    a ≠ b → b ≠ c → c ≠ a →
    let t := rim (move 3 a b) (move 3 b c) (move 3 a c) (move 3 c c)
    Same t (3, 0) ∨ Same t (0, 3) := by
  apply below_three <;> apply below_three <;> apply below_three <;> decide

/-- On the standard right triangle with labels below three, distinct corner labels and only
endpoint labels on each side, the corner orientation determines which directional cell count
exceeds the other by one. Full cells and the triangular cells along the hypotenuse are counted.
The total number of tricolored small triangles is odd. -/
theorem triangle_sperner_signed (N : Nat) (f : GridLabels Nat)
    (within : ∀ x y, y ≤ N → x ≤ N - y → f x y < 3)
    (ab : f 0 0 ≠ f N 0) (bc : f N 0 ≠ f 0 N) (ca : f 0 N ≠ f 0 0)
    (bottom : ∀ x, x ≤ N → f x 0 = f 0 0 ∨ f x 0 = f N 0)
    (hypotenuse : ∀ y, y ≤ N → f (N - y) y = f N 0 ∨ f (N - y) y = f 0 N)
    (left : ∀ y, y ≤ N → f 0 y = f 0 0 ∨ f 0 y = f 0 N) :
    let p := triangleCellTotal N f forward
    let m := triangleCellTotal N f backward
    let t := rim (move 3 (f 0 0) (f N 0)) (move 3 (f N 0) (f 0 N))
      (move 3 (f 0 0) (f 0 N)) (move 3 (f 0 N) (f 0 N))
    ((Same t (3, 0) ∧ p = m + 1) ∨ (Same t (0, 3) ∧ m = p + 1)) ∧
      ∃ j, triangleCount N f = j + j + 1 := by
  let F := filledGrid N f within
  let a := f 0 0
  let b := f N 0
  let c := f 0 N
  have ha : a < 3 := within 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have hb : b < 3 := within N 0 (Nat.zero_le _) (Nat.le_refl _)
  have hc : c < 3 := within 0 N (Nat.le_refl _) (Nat.zero_le _)
  have bot (t : Nat) (ht : t ≤ N) : F.rule t 0 = f t 0 :=
    congrArg (fun x => f x 0) (CoreHelpers.natMin_eq_left ht)
  have right (t : Nat) : F.rule N t = f (N - t) t :=
    congrArg (fun x => f x t) (CoreHelpers.natMin_eq_right (Nat.sub_le N t))
  have west (t : Nat) : F.rule 0 t = f 0 t :=
    congrArg (fun x => f x t) (CoreHelpers.natMin_eq_left (Nat.zero_le _))
  have top (t : Nat) : F.rule t N = c := by
    change f (CoreHelpers.natMin t (N - N)) N = f 0 N
    rw [Nat.sub_self, CoreHelpers.natMin_eq_right (Nat.zero_le t)]
  have B : Same (bottomTurns F) (move 3 a b) := by
    have e := two_label_side ha hb (fun t => F.rule t 0) (bot 0 (Nat.zero_le _)) N
      (fun i hi => (bottom i hi).imp ((bot i hi).trans ·) ((bot i hi).trans ·))
    exact e.trans (Integers.Same.of_eq (congrArg (move 3 a) (bot N (Nat.le_refl _))))
  have R : Same (rightTurns F) (move 3 b c) := by
    have e := two_label_side hb hc (fun t => F.rule N t) (right 0) N
      (fun i hi => (hypotenuse i hi).imp ((right i).trans ·) ((right i).trans ·))
    have last : F.rule N N = c := (right N).trans (congrArg (fun x => f x N) (Nat.sub_self N))
    exact e.trans (Integers.Same.of_eq (congrArg (move 3 b) last))
  have L : Same (leftTurns F) (move 3 a c) :=
    (two_label_side ha hc (fun t => F.rule 0 t) (west 0) N
      (fun i hi => (left i hi).imp ((west i).trans ·) ((west i).trans ·))).trans
      (Integers.Same.of_eq (congrArg (move 3 a) (west N)))
  have T : Same (topTurns F) (move 3 c c) :=
    (two_label_side hc hc (fun t => F.rule t N) (top 0) N (fun i _ => Or.inl (top i))).trans
      (Integers.Same.of_eq (congrArg (move 3 c) (top N)))
  have wind := (boundary_rim (Nat.le_refl 3) F).trans ((B.add R).add (L.add T).swap)
  have parity := square_sperner F
  have wall : ∀ u, u < 3 → ∀ v, v < 3 → forward u u v v = 0 ∧ backward u u v v = 0 := by
    apply below_three <;> apply below_three <;> decide
  have tip (y : Nat) (hy : y ≤ N) : f (N - y) y < 3 := within _ _ hy (Nat.le_refl _)
  have noTurn (y : Nat) (hy : y < N) := wall _ (tip y (Nat.le_of_lt hy)) _ (tip (y + 1) hy)
  have pf := fill_cell_total N f forward (fun y hy => (noTurn y hy).1)
  have mb := fill_cell_total N f backward (fun y hy => (noTurn y hy).2)
  change countCells N F.rule forward = _ at pf
  change countCells N F.rule backward = _ at mb
  have hit := fill_count N f
  change countCells N F.rule triangles = _ at hit
  rcases corner_round a ha b hb c hc ab bc ca with pos | neg
  · obtain ⟨excess, odd⟩ := parity.1 (wind.trans pos)
    rw [pf, mb] at excess
    exact ⟨Or.inl ⟨pos, excess⟩, hit ▸ odd⟩
  · obtain ⟨excess, odd⟩ := parity.2 (wind.trans neg)
    rw [pf, mb] at excess
    exact ⟨Or.inr ⟨neg, excess⟩, hit ▸ odd⟩

/-- With three available labels, distinct corners and only the two endpoint labels on each
side of the standard right triangle, the number of tricolored small triangles is odd. -/
theorem triangle_sperner (N : Nat) (f : GridLabels Nat)
    (within : ∀ x y, y ≤ N → x ≤ N - y → f x y < 3)
    (ab : f 0 0 ≠ f N 0) (bc : f N 0 ≠ f 0 N) (ca : f 0 N ≠ f 0 0)
    (bottom : ∀ x, x ≤ N → f x 0 = f 0 0 ∨ f x 0 = f N 0)
    (hypotenuse : ∀ y, y ≤ N → f (N - y) y = f N 0 ∨ f (N - y) y = f 0 N)
    (left : ∀ y, y ≤ N → f 0 y = f 0 0 ∨ f 0 y = f 0 N) :
    ∃ j, triangleCount N f = j + j + 1 :=
  (triangle_sperner_signed N f within ab bc ca bottom hypotenuse left).2

/-- On the unit triangle the two bottom corners may both carry 0 and the top corner 1.
All three sides use only endpoint labels, the other two corner inequalities hold,
and the tricolored triangle count is zero. -/
theorem repeated_corner_wall :
    ∃ f : GridLabels Nat,
      (∀ x y, y ≤ 1 → x ≤ 1 - y → f x y < 3) ∧
      f 0 0 = f 1 0 ∧ f 1 0 ≠ f 0 1 ∧ f 0 1 ≠ f 0 0 ∧
      (∀ x, x ≤ 1 → f x 0 = f 0 0 ∨ f x 0 = f 1 0) ∧
      (∀ y, y ≤ 1 → f (1 - y) y = f 1 0 ∨ f (1 - y) y = f 0 1) ∧
      (∀ y, y ≤ 1 → f 0 y = f 0 0 ∨ f 0 y = f 0 1) ∧ triangleCount 1 f = 0 := by
  refine ⟨fun _ y => y, fun _ _ hy _ => Nat.lt_of_le_of_lt hy (by decide), rfl, ?_, ?_,
    fun _ _ => Or.inl rfl, ?_, ?_, rfl⟩
  · decide
  · decide
  · apply upto_one <;> decide
  · apply upto_one <;> decide

/-- Six labels on the triangle of side two, with the third label at the bottom midpoint. -/
def bottomWallLabels : GridLabels Nat
  | 1, 0 | 0, 2 => 2
  | 2, 0 | 1, 1 => 1
  | _, _ => 0

/-- On the triangle of side two, the bottom midpoint carries neither endpoint label.
The corners are 0, 1, 2, every label is below three, the other two sides use only their
endpoint labels, and exactly two small triangles are tricolored. -/
theorem bottom_side_wall :
    let f := bottomWallLabels
    (∀ x y, y ≤ 2 → x ≤ 2 - y → f x y < 3) ∧
    (f 0 0 = 0 ∧ f 2 0 = 1 ∧ f 0 2 = 2) ∧
    (f 1 0 ≠ f 0 0 ∧ f 1 0 ≠ f 2 0) ∧
    (∀ y, y ≤ 2 → f (2 - y) y = f 2 0 ∨ f (2 - y) y = f 0 2) ∧
    (∀ y, y ≤ 2 → f 0 y = f 0 0 ∨ f 0 y = f 0 2) ∧ triangleCount 2 f = 2 := by
  have bounded : ∀ x, x ≤ 2 → ∀ y, y ≤ 2 → bottomWallLabels x y < 3 := by
    apply upto_two <;> apply upto_two <;> decide
  refine ⟨fun x y hy hx => bounded x (Nat.le_trans hx (Nat.sub_le 2 y)) y hy,
    ⟨rfl, rfl, rfl⟩, ⟨by decide, by decide⟩, ?_, ?_, rfl⟩
  · apply upto_two <;> decide
  · apply upto_two <;> decide

end GridSperner
end Becoming
