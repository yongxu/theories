import Becoming.ReadingAge
import Becoming.Typicality

/-!
# Squared error of weighted readings with independent noise

On a natural-valued ramp of slope `d`, each dated reading receives an independent,
equally likely sign of amplitude `e`. For natural weights `bᵢ` of positive total
`W`, the mean squared error is the squared lag from the weighted mean age plus
`e² · Σ bᵢ² / W²` (`ReadingNoiseCourse.weighted_ramp_error`). The ramp attains
the largest error whenever each step from a positive-weight date to the present
has size at most `d` (`ReadingNoiseCourse.weighted_error_le_ramp`).

`Typicality.spread` and `Typicality.square_gap` give the count over sign histories.
`ReadingNoiseWeight.loss_eq_countedError` identifies the unit-weight case with
that same count. `ReadingWeight.lag_eq_weighted_age` supplies the ramp's lag,
and `ReadingAge.newest_error_le` bounds the change since each observation.
Repeated dates are fresh observations. The identities compare natural-number
totals before division, including when every weight is zero.
-/

namespace Becoming.ReadingSpread

open Typicality

/-- For either ordering, the sum of squares equals twice the product plus the squared gap. -/
private theorem square_sides (a b : Nat) :
    a * a + b * b = 2 * (a * b) + gap a b * gap a b := by
  have ordered {x y : Nat} (h : x ≤ y) :
      x * x + y * y = 2 * (x * y) + gap x y * gap x y := by
    obtain ⟨k, rfl⟩ := le_dest h
    rw [gap_comm x (x + k), gap_add_self]
    exact Typicality.square_gap x k
  cases Nat.le_total a b with
  | inl h => exact ordered h
  | inr h =>
    rw [Nat.add_comm (a * a) _, Nat.mul_comm a b, gap_comm a b]
    exact ordered h

/-- The two signs occur equally often in total across all histories of a fixed length. -/
theorem balanced : ∀ n, total (Typicality.courses n) ones = total (Typicality.courses n) zeros
  | 0 => rfl
  | n + 1 => by
    rw [Typicality.courses, total_extend, total_extend]
    change total (Typicality.courses n) (fun s => (ones s + 1) + ones s) =
      total (Typicality.courses n) (fun s => zeros s + (zeros s + 1))
    rw [Typicality.total_add, Typicality.total_add zeros, Typicality.total_add,
      Typicality.total_add zeros, balanced n]
    exact Nat.add_comm _ _

/-- Giving each sign the same natural weight c multiplies the total of any
observable on w signs by c^w. -/
theorem equal_sign_multiplicity (c w : Nat) (f : List Bool → Nat) :
    total (Typicality.courses w) (fun s => weight c c s * f s) =
      c ^ w * total (Typicality.courses w) f := by
  rw [← Typicality.total_mul]
  apply Typicality.total_congr_mem
  intro s listed
  rw [weight_pow, ← Naturals.pow_add, ones_add_zeros, mem_courses_iff.mp listed]

/-- If the common sign weight is positive, the total history weight is positive and
the weighted and unit-weight means agree, with both denominators cleared. -/
theorem equal_sign_mean (c w : Nat) (positive : 0 < c) (f : List Bool → Nat) :
    0 < total (Typicality.courses w) (weight c c) ∧
      total (Typicality.courses w) (fun s => weight c c s * f s) * 2 ^ w =
        total (Typicality.courses w) f * total (Typicality.courses w) (weight c c) := by
  rw [total_weight, equal_sign_multiplicity]
  constructor
  · exact Nat.pow_pos (Nat.lt_of_lt_of_le positive (Nat.le_add_right c c))
  · rw [← Naturals.two_mul, Naturals.mul_pow_eq, mul_assoc_nat, mul_turn,
      Nat.mul_comm (c ^ w) (2 ^ w)]

/-- The squared error numerator of a sum of readings with noiseless sides x,y
and sign history s. Each true adds e to the read side, each false to the target side. -/
def loss (e x y : Nat) (s : List Bool) : Nat :=
  let z := gap (x + e * ones s) (y + e * zeros s)
  z * z

set_option maxHeartbeats 2000000 in
/-- Expanding the shifted square separates the unshifted square and its two linear terms. -/
private theorem shift_square (e x y : Nat) (s : List Bool) :
    loss e x y s + ((e*e) * cross 1 1 s + ((2*e*x) * zeros s + (2*e*y) * ones s)) =
    gap x y * gap x y + ((e*e) * square 1 1 s + ((2*e*x) * ones s + (2*e*y) * zeros s)) := by
  let a := ones s
  let b := zeros s
  let X := x + e*a
  let Y := y + e*b
  let L := (e*e) * cross 1 1 s + ((2*e*x)*b + (2*e*y)*a)
  let R := (e*e) * square 1 1 s + ((2*e*x)*a + (2*e*y)*b)
  change gap X Y * gap X Y + L = gap x y * gap x y + R
  apply Naturals.add_left_cancel (k := 2*(x*y) + 2*(X*Y))
  calc
    _ = 2*(x*y) + ((2*(X*Y) + gap X Y * gap X Y) + L) := by
      rw [Nat.add_assoc, Nat.add_assoc (2 * (X * Y))]
    _ = 2*(x*y) + ((X*X + Y*Y) + L) := by rw [← square_sides X Y]
    _ = 2*(X*Y) + ((x*x + y*y) + R) := by
      dsimp only [X, Y, L, R, cross, square, ahead, behind, a, b]
      simp only [Nat.one_mul, Naturals.two_mul, Nat.mul_add, add_mul_split]
      simp only [mul_assoc_nat, Nat.mul_comm, mul_turn]
      conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = _ := by
      rw [square_sides x y]
      conv => lhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      conv => rhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- For n independent unit-weight signs ±e and any fixed signed displacement x−y,
the sum of squared errors over Typicality's histories is 2ⁿ((x−y)² + n e²). -/
theorem shifted_spread (n e x y : Nat) :
    total (Typicality.courses n) (loss e x y) =
      2 ^ n * (gap x y * gap x y + n * (e*e)) := by
  have spread := Typicality.spread 1 1 n
  simp only [equal_sign_multiplicity, Nat.one_pow, Nat.one_mul] at spread
  have summed := Becoming.total_congr (shift_square e x y) (Typicality.courses n)
  simp only [Typicality.total_add, Typicality.total_mul] at summed
  rw [balanced n, spread, Becoming.total_const, Typicality.courses_length, Nat.mul_add] at summed
  apply add_right_cancel ((e*e) * total (Typicality.courses n) (cross 1 1) +
    ((2*e*x) * total (Typicality.courses n) zeros + (2*e*y) * total (Typicality.courses n) zeros))
  calc
    _ = _ := summed
    _ = _ := by
      change _ = 2 ^ n * (gap x y * gap x y + n * (e*e)) + _
      rw [Nat.mul_add (2 ^ n)]
      conv => lhs; simp only [mul_assoc_nat, mul_turn, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      conv => rhs; simp only [mul_assoc_nat, mul_turn, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end Becoming.ReadingSpread

namespace Becoming.ReadingNoiseWeight

/-- The sum of squared error numerators over all independent choices of sign.
The two arguments at the leaf encode the unperturbed signed error as a difference. -/
def countedError (e : Nat) : List Nat → Nat → Nat → Nat
  | [], x, y => gap x y * gap x y
  | w :: ws, x, y =>
    countedError e ws (x + e * w) y + countedError e ws x (y + e * w)

/-- Counting a run of n equally weighted readings branches over precisely the n-sign
histories. After that run the same remaining readings are counted from each offset. -/
theorem counted_block (e b : Nat) (ws : List Nat) : ∀ (n x y : Nat),
    countedError e (List.replicate n b ++ ws) x y =
      total (Typicality.courses n) (fun s => countedError e ws
        (x + (e * b) * Typicality.ones s) (y + (e * b) * Typicality.zeros s))
  | 0, _, _ => rfl
  | n + 1, x, y => by
    change countedError e (List.replicate n b ++ ws) (x + e * b) y +
      countedError e (List.replicate n b ++ ws) x (y + e * b) = _
    rw [counted_block e b ws n, counted_block e b ws n, ← Typicality.total_add,
      Typicality.courses, Typicality.total_extend]
    apply Becoming.total_congr
    intro s
    have step (z k : Nat) : (z + e * b) + (e * b) * k = z + (e * b) * (k + 1) := by
      rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm (e * b) ((e * b) * k)]
    rw [step, step]
    rfl

/-- At every length, the squared-error sum on sign histories equals the branching
count for the same readings with unit weight, before evaluating either sum. -/
theorem loss_eq_countedError (n e x y : Nat) :
    total (Typicality.courses n) (ReadingSpread.loss e x y) =
      countedError e (List.replicate n 1) x y := by
  have same := counted_block e 1 [] n x y
  rw [ListTests.append_nil, Nat.mul_one] at same
  exact same.symm

private abbrev Exact (e : Nat) (ws : List Nat) : Prop := ∀ x y,
  countedError e ws x y =
    2 ^ ws.length * (gap x y * gap x y + (e * e) * total ws (fun w => w * w))

/-- If the remaining readings satisfy the weighted identity at every offset,
a constant-weight run of any length preceding them satisfies it as well. -/
private theorem extend_exact (e b n : Nat) (ws : List Nat) (tail : Exact e ws) :
    Exact e (List.replicate n b ++ ws) := by
  intro x y
  rw [counted_block, Becoming.total_congr (fun s => tail
    (x + (e * b) * Typicality.ones s) (y + (e * b) * Typicality.zeros s))]
  change total (Typicality.courses n) (fun s => 2 ^ ws.length *
    (ReadingSpread.loss (e * b) x y s + (e * e) * total ws (fun w => w * w))) = _
  rw [Typicality.total_mul, Typicality.total_add, ReadingSpread.shifted_spread,
    total_const, Typicality.courses_length, ListTests.length_append, GrammarLaws.length_replicate,
    Naturals.pow_add, total_append, total_replicate, ← Nat.mul_add, ← mul_assoc_nat,
    Nat.mul_comm (2 ^ ws.length) (2 ^ n), Nat.mul_add (e * e),
    Naturals.mul_mul_mul_comm e b e b, mul_turn n (e * e), Nat.add_assoc]

/-- For natural reading weights and any signed starting error x−y, independent fair
noises ±e contribute e² times the sum of the squared weights to the mean squared
numerator. Each consecutive run of one weight uses the spread at its full length. -/
theorem weighted_error (e : Nat) (ws : List Nat) (x y : Nat) :
    countedError e ws x y =
      2 ^ ws.length * (gap x y * gap x y + (e * e) * total ws (fun w => w * w)) := by
  have empty : Exact e [] := by
    intro u v
    change gap u v * gap u v = 1 * (gap u v * gap u v + e * e * 0)
    rw [Nat.mul_zero, Nat.add_zero, Nat.one_mul]
  have runs : ∀ (rest : List Nat) (b n : Nat), Exact e (List.replicate n b ++ rest) := by
    intro rest
    induction rest with
    | nil => exact fun b n => extend_exact e b n [] empty
    | cons w rest ih =>
      intro b n
      if same : b = w then
        subst b
        have joined := ih w (n + 1)
        rw [GrammarLaws.replicate_succ_append, ListTests.append_assoc] at joined
        exact joined
      else
        exact extend_exact e b n (w :: rest) (ih w 1)
  cases ws with
  | nil => exact empty x y
  | cons w rest => exact runs rest w 1 x y

/-- On a ramp of step d, giving weight m to the newest reading and one to the
preceding reading improves on the newest alone exactly when d² < 2e²m.
The four sign courses are counted, and both sides use denominator (m+1)². -/
theorem previous_reading_helps_iff (e d m : Nat) :
    countedError e [m, 1] d 0 < 4 * ((e * e) * ((m + 1) * (m + 1))) ↔
      d * d < 2 * ((e * e) * m) := by
  rw [weighted_error, gap_zero]
  change 4 * (d * d + (e * e) * (m * m + 1)) < 4 * ((e * e) * ((m + 1) * (m + 1))) ↔ _
  have sq : (m + 1) * (m + 1) = 2 * m + (m * m + 1) := by
    rw [Nat.mul_succ, Nat.succ_mul, Naturals.two_mul]
    rw [Nat.add_comm (m * m) m, Nat.add_add_add_comm m (m * m) m 1]
  rw [sq, Nat.mul_add (e * e) (2 * m) (m * m + 1), mul_turn (e * e) 2]
  exact ⟨fun h => Nat.lt_of_add_lt_add_right (Naturals.lt_of_mul_lt_mul_left h),
    fun h => Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h _) (Nat.succ_pos 3)⟩

/-- For every positive noise magnitude and every ramp step d, newest weight
d²+1 and preceding weight one give strictly smaller counted mean squared error
than the newest reading alone. -/
theorem some_memory_helps (e d : Nat) (noisy : 0 < e) :
    let m := d * d + 1
    countedError e [m, 1] d 0 < 4 * ((e * e) * ((m + 1) * (m + 1))) := by
  apply (previous_reading_helps_iff _ _ _).2
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos noisy noisy))
    (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))

end Becoming.ReadingNoiseWeight

namespace Becoming.ReadingNoiseCourse

open ReadingNoiseWeight

/-- The sum of squared error numerators over the independent signs, including
both signs for every dated reading, with amplitude `e`. -/
def courseError {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (e : Nat) (x : Nat → Nat) : Nat :=
  countedError e (samples.map weight)
    (total samples (fun a => x (date a).val * weight a)) (x now * total samples weight)

/-- On any natural ramp, for any finite list of past or present observations with
natural weights and independent fair signs, the mean squared numerator is the square
of drift times weighted age, plus the noise variance times the sum of squared weights. -/
theorem weighted_ramp_error {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (e base d : Nat) :
    let lag := d * total samples (fun a => (now - (date a).val) * weight a)
    courseError samples date weight e (fun t => base + d * t) =
      2 ^ samples.length *
        (lag * lag + (e * e) * total samples (fun a => weight a * weight a)) := by
  dsimp only
  unfold courseError
  rw [weighted_error, length_map, total_map]
  have lag := ReadingWeight.lag_eq_weighted_age samples date weight base d
  rw [← lag, gap_comm, gap_add_self]

/-- For a fixed finite list of dated readings with independent fair signs, the
rising ramp has largest counted squared error if each step from any listed
positive-weight date through the present moves by at most d. -/
theorem weighted_error_le_ramp {α : Type} {now : Nat} (samples : List α)
    (date : α → Fin (now + 1)) (weight : α → Nat) (e d : Nat) (x : Nat → Nat)
    (moves : ∀ a, a ∈ samples → 0 < weight a → ∀ t, (date a).val ≤ t → t < now →
      gap (x t) (x (t + 1)) ≤ d) :
    courseError samples date weight e x ≤
      courseError samples date weight e (fun t => d * t) := by
  unfold courseError
  rw [weighted_error, weighted_error, ReadingWeight.ramp_gap_eq_weighted_age]
  have one (a : α) (listed : a ∈ samples) :
      gap (x (date a).val * weight a) (x now * weight a) ≤
        d * ((now - (date a).val) * weight a) := by
    cases Nat.eq_zero_or_pos (weight a) with
    | inl zero =>
      rw [zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, gap_self]
      exact Nat.le_refl 0
    | inr active =>
      have ends := add_sub_of_le (Nat.le_of_lt_succ (date a).isLt)
      have change := ReadingAge.newest_error_le x (date a).val (now - (date a).val) d fun i hi =>
        moves a listed active _ (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hi _) (Nat.le_of_eq ends))
      rw [ends] at change
      rw [Nat.mul_comm (x (date a).val), Nat.mul_comm (x now), ← mul_assoc_nat,
        Nat.mul_comm (d * _)]
      exact Nat.le_trans (gap_mul_le _ _ _) (Nat.mul_le_mul_left _ change)
  have bound := Nat.le_trans (gap_total _ _ samples) (total_le samples one)
  rw [total_mul (x now), total_mul d] at bound
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul bound bound) _)

/-- On the dates of a window, this map returns the date itself, as a bounded
date suitable for the weighted reading law. -/
private def pastDate (now t : Nat) : Fin (now + 1) :=
  if h : t ≤ now then ⟨t, Nat.lt_succ_of_le h⟩ else ⟨now, Nat.lt_succ_self now⟩

/-- Every date of the displayed window is at or before its right endpoint. -/
private theorem listed_date {S n t : Nat} (listed : t ∈ steps S (n+1)) :
    (pastDate (S+n) t).val = t := by
  have past : t ≤ S+n := Nat.le_of_lt_succ (between_of_mem_steps listed).2
  rw [pastDate, dif_pos past]

/-- Giving each date in a stretch unit weight gives exactly that many ones. -/
private theorem unit_weights : ∀ S w, (steps S w).map (fun _ => 1) = List.replicate w 1
  | _, 0 => rfl
  | S, w+1 => congrArg (1 :: ·) (unit_weights (S+1) w)

/-- Counting uniform-window sign histories equals counting the same dated
readings with unit weights for every course, start, positive width and amplitude. -/
private theorem window_error_eq_courseError (x : Nat → Nat) (e S n : Nat) :
    total (Typicality.courses (n+1))
      (ReadingSpread.loss e (total (steps S (n+1)) x) ((n+1)*x (S+n))) =
    courseError (steps S (n+1)) (pastDate (S+n)) (fun _ => 1) e x := by
  unfold courseError
  rw [loss_eq_countedError, unit_weights, total_ones, steps_length, Nat.mul_comm (x (S+n))]
  have read : total (steps S (n+1)) (fun t => x (pastDate (S+n) t).val * 1) =
      total (steps S (n+1)) x := by
    apply total_congr_on
    intro t listed
    rw [listed_date listed, Nat.mul_one]
  rw [read]

/-- The uniform window count is bounded by its ramp count if each step inside
that window moves by at most d. This applies the weighted law with unit
reading weights on precisely those dates. -/
theorem window_error_le_ramp (x : Nat → Nat) (d e S n : Nat)
    (moves : ∀ t, S ≤ t → t < S+n → gap (x t) (x (t+1)) ≤ d) :
    total (Typicality.courses (n+1))
      (ReadingSpread.loss e (total (steps S (n+1)) x) ((n+1)*x (S+n))) ≤
    total (Typicality.courses (n+1))
      (ReadingSpread.loss e (total (steps S (n+1)) (fun t => d*t)) ((n+1)*(d*(S+n)))) := by
  rw [window_error_eq_courseError x e S n, window_error_eq_courseError (fun t => d*t) e S n]
  apply weighted_error_le_ramp
  intro a listed _ t after before
  rw [listed_date listed] at after
  exact moves t (Nat.le_trans (steps_mem listed) after) before

end Becoming.ReadingNoiseCourse
