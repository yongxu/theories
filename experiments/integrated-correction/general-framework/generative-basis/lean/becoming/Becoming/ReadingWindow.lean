import Becoming.ReadingNoise

/-!
# Which reading window minimizes squared error?

Across a window of `w` readings rising by `d` each step, with an independent
fair sign of amplitude `e` at each date, the mean squared error is
`(d(w−1)/2)² + e²/w`. `ReadingLag.window_mean_lag` gives the first term.
`ReadingNoiseCourse.window_error_le_ramp` makes the ramp an attained worst
case among courses whose steps inside the window have size at most `d`.

`ReadingWindow.best_window_iff` and `ReadingWindow.minimax_window_iff` locate
all minimizing widths, ties included, by comparing `4e²` with two adjacent
thresholds. Some equal window improves on the newest reading exactly when
`d² < 2e²`, in which case two readings suffice. With newest and previous
readings weighted `[m, 1]`, the corresponding condition is `d² < 2e²m`.
At a common endpoint the same count compares these choices with retaining
the whole history. All comparisons clear the positive denominators.
-/

namespace Becoming.ReadingWindowOrder

/-- Four times the width times the mean squared error, with slope d and variance v. -/
def numerator (d v n : Nat) : Nat := (d * d) * (n * n) * (n + 1) + 4 * v

/-- The window of n+1 readings has at most the squared error of m+1 readings. -/
def NoWorse (d v n m : Nat) : Prop :=
  numerator d v n * (m + 1) ≤ numerator d v m * (n + 1)

/-- The amount compared with four times the variance when one more reading is retained. -/
def threshold (d n : Nat) : Nat := (d * d) * (n + n + 1) * ((n + 1) * (n + 2))

/-- At the newest reading alone the lower threshold is zero. -/
def lower (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => threshold d n

/-- For two distinct ordered widths, their difference of cross products has the
width difference as a positive common factor. The remaining comparison is exact
in both directions, including equality. -/
private theorem pair_order (d v : Nat) {i j : Nat} (later : i < j) :
    let bound := d*d*(i+j)*((i+1)*(j+1))
    (NoWorse d v i j ↔ 4*v ≤ bound) ∧ (NoWorse d v j i ↔ bound ≤ 4*v) := by
  obtain ⟨k, step⟩ := gap_of_lt later
  let h := k + 1
  have width : j + 1 = (i + 1) + h := by
    rw [step, Nat.add_right_comm]
  have square : j * j = i * i + (i + j) * h := by
    rw [step]
    change (i + h) * (i + h) = i * i + (i + (i + h)) * h
    rw [add_mul_split i h (i + h), Nat.mul_add i i h,
      Nat.mul_comm h (i + h), add_mul_split i (i + h) h, Nat.add_assoc]
  let common := (d * d * (i * i)) * ((i + 1) * (j + 1)) + 4 * v * (i + 1)
  have shorter : numerator d v i * (j + 1) = common + 4 * v * h := by
    unfold numerator common
    rw [add_mul_split, mul_assoc_nat (d * d * (i * i)), Nat.add_assoc]
    exact congrArg (fun t => d * d * (i * i) * ((i + 1) * (j + 1)) + t)
      ((congrArg (4 * v * ·) width).trans (Nat.mul_add _ _ _))
  have longer : numerator d v j * (i + 1) =
      common + (d * d * (i + j) * ((i + 1) * (j + 1))) * h := by
    unfold numerator common
    rw [add_mul_split, mul_assoc_nat (d * d * (j * j)), Nat.mul_comm (j+1) (i+1),
      square, Nat.mul_add, add_mul_split, ← mul_assoc_nat (d*d) (i+j) h,
      Naturals.mul_right_comm (d*d*(i+j)) h, Nat.add_right_comm]
  have cancel (a b : Nat) : common + a*h ≤ common + b*h ↔ a ≤ b :=
    ⟨fun le => Nat.le_of_mul_le_mul_right (Naturals.le_of_add_le_add_left le) (Nat.succ_pos k),
      fun le => Nat.add_le_add_left (Nat.mul_le_mul_right h le) common⟩
  unfold NoWorse
  rw [shorter, longer]
  exact ⟨cancel _ _, cancel _ _⟩

/-- For any two positive window widths i+1 < j+1, the shorter has strictly
smaller ramp error exactly when d²(i+j)(i+1)(j+1) exceeds four variances. -/
theorem shorter_window_better_iff (d v : Nat) {i j : Nat} (later : i < j) :
    (numerator d v i * (j + 1) < numerator d v j * (i + 1)) ↔
      4 * v < d * d * (i + j) * ((i + 1) * (j + 1)) := by
  have reverse := (pair_order d v later).2
  exact ⟨fun low => Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt low (reverse.mpr ge),
    fun high => Nat.lt_of_not_ge fun le => Nat.not_le_of_gt high (reverse.mp le)⟩

/-- The pairwise comparison threshold increases in both window indices. -/
private theorem increasing (d : Nat) {i j k l : Nat} (ik : i ≤ k) (jl : j ≤ l) :
    d*d*(i+j)*((i+1)*(j+1)) ≤ d*d*(k+l)*((k+1)*(l+1)) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add ik jl))
    (Nat.mul_le_mul (Nat.succ_le_succ ik) (Nat.succ_le_succ jl))

/-- A width n+1 minimizes squared error among all positive widths exactly when four
times the variance lies between its two adjacent cubic thresholds, endpoints included. -/
theorem best_window_iff (d v n : Nat) :
    (∀ m, NoWorse d v n m) ↔ lower d n ≤ 4 * v ∧ 4 * v ≤ threshold d n := by
  constructor
  · intro best
    refine ⟨?_, (pair_order d v (Nat.lt_succ_self n)).1.mp (best (n+1))⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact (pair_order d v (Nat.lt_succ_self k)).2.mp (best k)
  · intro bounds m
    cases Nat.lt_or_ge n m with
    | inl later =>
      exact (pair_order d v later).1.mpr (Nat.le_trans bounds.2 (increasing d (Nat.le_refl n) later))
    | inr le =>
      cases Nat.eq_or_lt_of_le le with
      | inl same => cases same; exact Nat.le_refl _
      | inr earlier =>
        apply (pair_order d v earlier).2.mpr
        cases n with
        | zero => exact absurd earlier (Nat.not_lt_zero _)
        | succ k =>
          exact Nat.le_trans (increasing d (Nat.le_of_lt_succ earlier) (Nat.le_refl (k+1))) bounds.1

/-- An upper threshold that reaches the noise level has a bracket at or before it. -/
private theorem bracket_before (d v : Nat) : ∀ B, 4*v ≤ threshold d B →
    ∃ n, n ≤ B ∧ lower d n ≤ 4*v ∧ 4*v ≤ threshold d n
  | 0, high => ⟨0, Nat.le_refl _, Nat.zero_le _, high⟩
  | B + 1, high => match Nat.le_total (4*v) (threshold d B) with
    | .inl met => match bracket_before d v B met with
      | ⟨n, le, bounds⟩ => ⟨n, Nat.le_succ_of_le le, bounds⟩
    | .inr low => ⟨B+1, Nat.le_refl _, low, high⟩

/-- With positive slope a best width exists; one needs at most 4v older readings. -/
theorem exists_best_window {d : Nat} (positive : 0 < d) (v : Nat) :
    ∃ n, n ≤ 4*v ∧ ∀ m, NoWorse d v n m := by
  let B := 4*v
  have pos : 0 < d*d*(B+B+1) := Nat.mul_pos (Nat.mul_pos positive positive) (Nat.succ_pos _)
  have enough : B ≤ threshold d B := Nat.le_trans (Nat.le_succ B)
    (Nat.le_trans (Nat.le_mul_of_pos_right (B+1) (Nat.succ_pos (B+1)))
      (Nat.le_mul_of_pos_left _ pos))
  obtain ⟨n, le, bounds⟩ := bracket_before d v B enough
  exact ⟨n, le, (best_window_iff d v n).mpr bounds⟩

/-- Some finite width has strictly smaller squared error than the newest reading
alone exactly when d² < 2v. In that case width two already improves. -/
theorem improves_newest_iff (d v : Nat) :
    ((∃ n, numerator d v n * 1 < numerator d v 0 * (n+1)) ↔ d*d < 2*v) ∧
    (d*d < 2*v → numerator d v 1 * 1 < numerator d v 0 * 2) := by
  have twice : 2 * (2 * v) = 4 * v := (mul_assoc_nat 2 2 v).symm
  have first : threshold d 0 = 2 * (d * d) := by
    unfold threshold
    rw [Nat.mul_one, Nat.one_mul, Nat.mul_comm]
  have improves : d*d < 2*v → numerator d v 1 * 1 < numerator d v 0 * 2 := by
    intro small
    have low : threshold d 0 < 4*v := by
      rw [first, ← twice]
      exact Nat.mul_lt_mul_of_pos_left small (by decide)
    exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt low
      ((pair_order d v (Nat.lt_succ_self 0)).1.mp ge)
  refine ⟨⟨?_, fun small => ⟨1, improves small⟩⟩, improves⟩
  intro ⟨n, better⟩
  cases Nat.lt_or_ge (d*d) (2*v) with
  | inl small => exact small
  | inr large =>
    have high : 4*v ≤ threshold d 0 := by
      rw [first, ← twice]
      exact Nat.mul_le_mul_left _ large
    exact absurd better (Nat.not_lt_of_le ((best_window_iff d v 0).mpr ⟨Nat.zero_le _, high⟩ n))

/-- Slope two and unit noise amplitude are both positive; the newest has minimum
squared error over every window. -/
theorem newest_best_with_positive_noise :
    0 < (2 : Nat) ∧ 0 < (1 : Nat) ∧ ∀ m, NoWorse 2 (1*1) 0 m :=
  ⟨by decide, by decide, (best_window_iff 2 1 0).mpr (by decide)⟩

end Becoming.ReadingWindowOrder

namespace Becoming.ReadingWindowOrder

/-- The whole-history mean on a ramp exceeds squared error B² by offset n
whenever the total rise d·n exceeds 2B, at any noise variance. -/
theorem whole_error_exceeds (d v B n : Nat) (late : 2 * B < d * n) :
    4 * (B * B) * (n + 1) < numerator d v n := by
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * B) (Nat.le_of_lt late))
    (Nat.mul_lt_mul_of_pos_left late (Nat.lt_of_le_of_lt (Nat.zero_le _) late))
  rw [← Naturals.mul_mul_mul_comm 2 2 B B,
    ← Naturals.mul_mul_mul_comm d d n n] at sq
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right sq (Nat.succ_pos _))
    (Nat.le_add_right _ _)

/-- At offset n≥2, width two strictly improves on both the newest reading
and the whole n+1 readings precisely when d² < 2v < d²(n+1)². -/
theorem two_better_than_both_iff (d v : Nat) {n : Nat} (later : 1 < n) :
    (numerator d v 1 * 1 < numerator d v 0 * 2 ∧
      numerator d v 1 * (n + 1) < numerator d v n * 2) ↔
      d*d < 2*v ∧ 2*v < d*d * ((n+1)*(n+1)) := by
  have cut := shorter_window_better_iff d v later
  have high : d*d * (1+n) * ((1+1)*(n+1)) = 2 * (d*d*((n+1)*(n+1))) := by
    rw [Nat.add_comm 1 n, mul_turn 2 (d*d), ← mul_assoc_nat 2 (n+1), mul_assoc_nat,
      mul_turn (n+1) 2, mul_assoc_nat 2 (n+1)]
  have four : 4 * v = 2 * (2 * v) := mul_assoc_nat 2 2 v
  rw [high, four] at cut
  have first := improves_newest_iff d v
  exact ⟨fun both => ⟨first.1.mp ⟨1, both.1⟩,
      Naturals.lt_of_mul_lt_mul_left (cut.mp both.2)⟩,
    fun bounds => ⟨first.2 bounds.1, cut.mpr
      (Nat.mul_lt_mul_of_pos_left bounds.2 (by decide))⟩⟩

end Becoming.ReadingWindowOrder

namespace Becoming.ReadingWindow

/-- The sum over sign histories of the squared numerator of the error at the
right endpoint, using all n+1 readings from start S with equal weight. -/
def error (q : Nat → Nat) (e S n : Nat) : Nat :=
  total (Typicality.courses (n + 1))
    (ReadingSpread.loss e (total (steps S (n + 1)) q) ((n + 1) * q (S + n)))

/-- Dividing the counted squared numerators by this positive number gives mean
squared error for n+1 readings, including the count of sign histories. -/
def denominator (n : Nat) : Nat := 2 ^ (n + 1) * ((n + 1) * (n + 1))

/-- Unit reading weights specialize the weighted error to a window of w
independent signs, leaving w copies of the single-reading variance. -/
private theorem window_moment (q : Nat → Nat) (e S n : Nat) :
    let w := n+1
    let bias := gap (total (steps S w) q) (w*q (S+n))
    error q e S n = 2^w * (bias*bias + w*(e*e)) := by
  unfold error
  rw [ReadingNoiseWeight.loss_eq_countedError, ReadingNoiseWeight.weighted_error,
    GrammarLaws.length_replicate, total_replicate]
  dsimp only
  rw [Nat.mul_one, Nat.mul_comm (e*e) (n+1)]

/-- With only the present reading, mean squared error is e² on every course. -/
theorem newest_error (q : Nat → Nat) (e S : Nat) : error q e S 0 = 2 * (e*e) := by
  rw [window_moment]
  change 2 * (gap (q S + 0) (1 * q S) * gap (q S + 0) (1 * q S) + 1 * (e*e)) = _
  rw [Nat.add_zero, Nat.one_mul, gap_self, Nat.zero_mul, Nat.zero_add, Nat.one_mul]

/-- If twice the first side plus k equals twice the second, twice their gap is k. -/
private theorem doubled_gap {a b k : Nat} (eqn : 2*a + k = 2*b) : 2 * gap a b = k := by
  have le : a ≤ b := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eqn)) (by decide : 0 < 2)
  obtain ⟨g, rfl⟩ := le_dest le
  rw [Nat.mul_add] at eqn
  rw [gap_comm, gap_add_self]
  exact (Naturals.add_left_cancel eqn).symm

/-- On any stretch of n increments equal to d, the mean of its w=n+1 independent
fair noisy readings has mean squared error (nd/2)² + e²/w. The natural equality
clears the count of histories and both mean denominators. -/
theorem ramp_error (q : Nat → Nat) (d e S n : Nat)
    (rise : ∀ i, i < n → q (S + i + 1) = q (S + i) + d) :
    4 * error q e S n =
      2 ^ (n+1) * ((n+1) * ReadingWindowOrder.numerator d (e*e) n) := by
  let w := n+1
  let a := total (steps S w) q
  let b := w * q (S+n)
  have eqn := ReadingLag.window_mean_lag q d S n rise
  rw [mul_turn (n+1) 2] at eqn
  have lag : 2 * gap a b = w * (n*d) := doubled_gap eqn
  rw [window_moment, mul_turn 4]
  apply congrArg (2 ^ (n+1) * ·)
  change 4 * (gap a b * gap a b + w * (e * e)) =
    w * ((d*d) * (n*n) * w + 4 * (e*e))
  have scaled : 4 * (gap a b * gap a b) = w * ((d*d)*(n*n)*w) := by
    calc
      _ = (2 * gap a b) * (2 * gap a b) :=
        (Naturals.mul_mul_mul_comm 2 (gap a b) 2 (gap a b)).symm
      _ = (w * (n*d)) * (w * (n*d)) := by rw [lag]
      _ = w * ((d*d)*(n*n)*w) := by
        rw [mul_assoc_nat, mul_turn (n*d) w, Nat.mul_comm w ((n*d)*(n*d)),
          Nat.mul_comm n d, Naturals.mul_mul_mul_comm d n d n]
  rw [Nat.mul_add, scaled, mul_turn 4 w, ← Nat.mul_add]

/-- The ramp error bounds the same window on every natural course whose n
increments inside it have size at most d. The rising ramp attains the bound. -/
theorem sharp_window_bound (q : Nat → Nat) (d e S n : Nat)
    (moves : ∀ t, S ≤ t → t < S+n → gap (q t) (q (t+1)) ≤ d) :
    4 * error q e S n ≤
      2 ^ (n+1) * ((n+1) * ReadingWindowOrder.numerator d (e*e) n) := by
  rw [← ramp_error (fun t => d*t) d e S n (fun _ _ => rfl)]
  exact Nat.mul_le_mul_left 4 (ReadingNoiseCourse.window_error_le_ramp q d e S n moves)

/-- For adjacent dates on the ramp, the noiseless error numerator of weights
[m,1] has magnitude d. Counting the independent signs agrees at any start level. -/
private theorem adjacent_count (base d e n m : Nat) :
    ReadingNoiseCourse.courseError [true, false] (ReadingWeight.adjacentDate n)
      (fun fresh => if fresh then m else 1) e (fun t => base + d*t) =
      ReadingNoiseWeight.countedError e [m, 1] d 0 := by
  rw [ReadingNoiseCourse.weighted_ramp_error, ReadingNoiseWeight.weighted_error, gap_zero]
  let ages := (n+1-(n+1))*m + ((n+1-n)*1 + 0)
  change 4 * ((d*ages)*(d*ages) + (e*e)*(m*m+1)) =
    4 * (d*d + (e*e)*(m*m+1))
  have one : ages = 1 := by
    dsimp only [ages]
    rw [Nat.sub_self, Nat.zero_mul, succ_sub_self, Nat.zero_add]
  rw [one, Nat.mul_one]

/-- On a ramp, weighting the newest reading by m and its predecessor by one
strictly improves on the counted newest reading exactly when d² < 2e²m.
For positive e this is m > d²/(2e²), with previous share 1/(m+1). -/
theorem previous_reading_helps_iff (base d e n m : Nat) :
    let q := fun t => base + d*t
    let pair := ReadingNoiseCourse.courseError [true, false] (ReadingWeight.adjacentDate n)
      (fun fresh => if fresh then m else 1) e q
    pair * denominator 0 < error q e (n+1) 0 * (4 * ((m+1)*(m+1))) ↔
      d*d < 2*((e*e)*m) := by
  dsimp only
  rw [adjacent_count, newest_error, Nat.mul_comm _ (denominator 0)]
  rw [mul_assoc_nat 2, mul_turn (e*e) 4]
  have cancel (a b : Nat) : 2*a < 2*b ↔ a < b :=
    ⟨Naturals.lt_of_mul_lt_mul_left, fun h => Nat.mul_lt_mul_of_pos_left h (by decide)⟩
  exact (cancel _ _).trans (ReadingNoiseWeight.previous_reading_helps_iff e d m)

/-- At consecutive dates on a natural ramp and positive noise amplitude, the
weights d²+1 and one give a mean squared error strictly below e². -/
theorem weighted_pair_beats_newest (base d e n : Nat) (noisy : 0 < e) :
    let m := d*d + 1
    let den := 4 * ((m+1) * (m+1))
    let pair := ReadingNoiseCourse.courseError [true, false] (ReadingWeight.adjacentDate n)
      (fun fresh => if fresh then m else 1) e (fun t => base + d*t)
    pair < den * (e*e) := by
  dsimp only
  rw [adjacent_count, mul_assoc_nat 4, Nat.mul_comm _ (e*e)]
  exact ReadingNoiseWeight.some_memory_helps e d noisy

end Becoming.ReadingWindow

namespace Becoming.ReadingWindow

open ReadingWindowOrder (numerator lower threshold)

/-- One factor of width less than the denominator of the counted mean. -/
private def scale (n : Nat) := 2^(n+1) * (n+1)

/-- The ramp identity clears the other window's denominator with a factor
symmetric in the two widths. Only the first window's increments enter. -/
private theorem scaled_cross {q : Nat → Nat} {d e S i : Nat}
    (rise : ∀ k, k < i → q (S+k+1) = q (S+k) + d) (j : Nat) :
    4 * (error q e S i * denominator j) =
      (scale i * scale j) * (numerator d (e*e) i * (j+1)) := by
  rw [← mul_assoc_nat 4 (error q e S i) (denominator j), ramp_error q d e S i rise,
    ← mul_assoc_nat (2^(i+1)) (i+1), denominator, ← mul_assoc_nat (2^(j+1))]
  exact Naturals.mul_mul_mul_comm _ _ _ _

/-- For two stretches rising by the same slope, the normalized counted errors
compare weakly exactly as their closed forms do, at any starts and widths. -/
theorem ramp_le_iff {q r : Nat → Nat} {d e S T i j : Nat}
    (left : ∀ k, k < i → q (S+k+1) = q (S+k) + d)
    (right : ∀ k, k < j → r (T+k+1) = r (T+k) + d) :
    (error q e S i * denominator j ≤ error r e T j * denominator i) ↔
      ReadingWindowOrder.NoWorse d (e*e) i j := by
  have pos (n : Nat) : 0 < scale n := Nat.mul_pos (Naturals.two_pow_pos _) (Nat.succ_pos n)
  calc
    _ ↔ 4 * (error q e S i * denominator j) ≤ 4 * (error r e T j * denominator i) :=
      (Nat.mul_le_mul_left_iff (by decide : 0 < 4)).symm
    _ ↔ _ := by
      rw [scaled_cross left j, scaled_cross right i, Nat.mul_comm (scale j) (scale i)]
      exact Nat.mul_le_mul_left_iff (Nat.mul_pos (pos i) (pos j))

/-- For two stretches rising by the same slope, the normalized counted errors
compare strictly exactly as their closed forms do, at any starts and widths. -/
theorem ramp_lt_iff {q r : Nat → Nat} {d e S T i j : Nat}
    (left : ∀ k, k < i → q (S+k+1) = q (S+k) + d)
    (right : ∀ k, k < j → r (T+k+1) = r (T+k) + d) :
    (error q e S i * denominator j < error r e T j * denominator i) ↔
      numerator d (e*e) i * (j+1) < numerator d (e*e) j * (i+1) := by
  have back := ramp_le_iff (e := e) right left
  exact ⟨fun low => Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt low (back.mpr ge),
    fun high => Nat.lt_of_not_ge fun le => Nat.not_le_of_gt high (back.mp le)⟩

/-- For shorter and longer stretches rising by the same d, the shorter has
strictly smaller normalized counted error precisely above the pairwise threshold. -/
theorem shorter_window_better_iff {q r : Nat → Nat} {d e S T i j : Nat} (later : i < j)
    (left : ∀ k, k < i → q (S+k+1) = q (S+k) + d)
    (right : ∀ k, k < j → r (T+k+1) = r (T+k) + d) :
    (error q e S i * denominator j < error r e T j * denominator i) ↔
      4*(e*e) < d*d*(i+j)*((i+1)*(j+1)) :=
  (ramp_lt_iff (e := e) left right).trans (ReadingWindowOrder.shorter_window_better_iff d (e*e) later)

/-- Across windows each rising by d, width n+1 minimizes normalized counted
error exactly between its two cubic thresholds. Ties include both endpoints. -/
theorem best_window_iff (q : Nat → Nat) (d e n : Nat) (start : Nat → Nat)
    (rise : ∀ m k, k < m → q (start m+k+1) = q (start m+k) + d) :
    (∀ m, error q e (start n) n * denominator m ≤ error q e (start m) m * denominator n) ↔
      lower d n ≤ 4*(e*e) ∧ 4*(e*e) ≤ threshold d n := by
  have best := ReadingWindowOrder.best_window_iff d (e*e) n
  exact ⟨fun all => best.mp fun m => (ramp_le_iff (e := e) (rise n) (rise m)).mp (all m),
    fun bounds m => (ramp_le_iff (e := e) (rise n) (rise m)).mpr (best.mpr bounds m)⟩

/-- Across windows each rising by positive d there is a width with at most
4e² older readings minimizing normalized counted error over all widths. -/
theorem exists_best_window (q : Nat → Nat) {d : Nat} (positive : 0 < d) (e : Nat)
    (start : Nat → Nat) (rise : ∀ m k, k < m → q (start m+k+1) = q (start m+k) + d) :
    ∃ n, n ≤ 4*(e*e) ∧ ∀ m,
      error q e (start n) n * denominator m ≤ error q e (start m) m * denominator n := by
  obtain ⟨n, le, best⟩ := ReadingWindowOrder.exists_best_window positive (e*e)
  exact ⟨n, le, fun m => (ramp_le_iff (e := e) (rise n) (rise m)).mpr (best m)⟩

/-- Across windows each rising by d, some window strictly reduces the counted
mean squared error of a single fresh reading exactly when d² < 2e². In that
case width two suffices. -/
theorem improves_newest_iff (q : Nat → Nat) (d e : Nat) (start : Nat → Nat)
    (rise : ∀ m k, k < m → q (start m+k+1) = q (start m+k) + d) :
    ((∃ n, error q e (start n) n * denominator 0 < error q e (start 0) 0 * denominator n) ↔
      d*d < 2*(e*e)) ∧ (d*d < 2*(e*e) →
        error q e (start 1) 1 * denominator 0 < error q e (start 0) 0 * denominator 1) := by
  have criterion := ReadingWindowOrder.improves_newest_iff d (e*e)
  have widthTwo := fun small => (ramp_lt_iff (e := e) (rise 1) (rise 0)).mpr (criterion.2 small)
  exact ⟨⟨fun ⟨n, better⟩ => criterion.1.mp ⟨n, (ramp_lt_iff (e := e) (rise n) (rise 0)).mp better⟩,
    fun small => ⟨1, widthTwo small⟩⟩, widthTwo⟩

/-- Slope two and unit noise amplitude are positive. On that ramp, the newest
reading minimizes the normalized counted error against every width at any starts. -/
theorem newest_best_with_positive_noise (start : Nat → Nat) :
    0 < (2 : Nat) ∧ 0 < (1 : Nat) ∧ ∀ m,
      error (fun t => 2*t) 1 (start 0) 0 * denominator m ≤
        error (fun t => 2*t) 1 (start m) m * denominator 0 := by
  obtain ⟨hd, he, best⟩ := ReadingWindowOrder.newest_best_with_positive_noise
  exact ⟨hd, he, fun m => (ramp_le_iff (d := 2) (fun _ _ => rfl) (fun _ _ => rfl)).mpr (best m)⟩

/-- Size of each increment inside the specified window. -/
def BoundedSteps (q : Nat → Nat) (d S n : Nat) : Prop :=
  ∀ t, S ≤ t → t < S+n → gap (q t) (q (t+1)) ≤ d

/-- A width minimizes worst-case counted mean squared error among fixed widths
exactly when its two cubic thresholds bracket four variances. For every competing
width and every admissible course on the chosen window, some admissible course on
the competing window has at least its error. The ramp witnesses this comparison. -/
theorem minimax_window_iff (d e n : Nat) (start : Nat → Nat) :
    (∀ m (q : Nat → Nat), BoundedSteps q d (start n) n →
      ∃ r : Nat → Nat, BoundedSteps r d (start m) m ∧
        error q e (start n) n * denominator m ≤ error r e (start m) m * denominator n) ↔
      lower d n ≤ 4*(e*e) ∧ 4*(e*e) ≤ threshold d n := by
  let ramp := fun t => d*t
  have admissible (S k : Nat) : BoundedSteps ramp d S k := fun t _ _ =>
    Nat.le_of_eq ((gap_comm _ _).trans (gap_add_self (d*t) d))
  have worst {q : Nat → Nat} {S k : Nat} (moves : BoundedSteps q d S k) :
      error q e S k ≤ error ramp e S k := ReadingNoiseCourse.window_error_le_ramp q d e S k moves
  have bracket := best_window_iff ramp d e n start fun _ _ _ => rfl
  constructor
  · intro best
    apply bracket.mp
    intro m
    obtain ⟨r, moves, le⟩ := best m ramp (admissible _ _)
    exact Nat.le_trans le (Nat.mul_le_mul_right _ (worst moves))
  · intro bounds m q moves
    exact ⟨ramp, admissible _ _, Nat.le_trans (Nat.mul_le_mul_right _ (worst moves))
      (bracket.mpr bounds m)⟩

end Becoming.ReadingWindow

namespace Becoming.ReadingWindow

/-- After n rises of size d, if the total rise exceeds 2B, the counted
mean squared error of the whole stretch strictly exceeds B² at any noise amplitude. -/
theorem whole_error_exceeds (q : Nat → Nat) (d e S n B : Nat)
    (late : 2 * B < d * n) (rise : ∀ i, i < n → q (S+i+1) = q (S+i) + d) :
    denominator n * (B * B) < error q e S n := by
  let w := n + 1
  apply Naturals.lt_of_mul_lt_mul_left (m := 4)
  rw [ramp_error q d e S n rise]
  change 4 * ((2^w * (w*w)) * (B*B)) < 2^w * (w * ReadingWindowOrder.numerator d (e*e) n)
  calc
    _ = 2^w * (w * (4 * (B*B) * w)) := by
      rw [mul_assoc_nat (2^w), mul_turn 4 (2^w), mul_assoc_nat w w,
        mul_turn 4 w, Nat.mul_comm w (B*B), mul_assoc_nat 4 (B*B) w]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (ReadingWindowOrder.whole_error_exceeds d (e*e) B n late) (Nat.succ_pos n))
      (Naturals.two_pow_pos w)

/-- After n+1 equal rises with n positive, the last two readings have strictly
lower counted mean squared error than both the newest and the whole stretch at
the same endpoint exactly when d² < 2e² < d²(n+2)². -/
theorem two_better_than_both_iff (q : Nat → Nat) (d e S n : Nat) (later : 0 < n)
    (rise : ∀ i, i < n+1 → q (S+i+1) = q (S+i) + d) :
    (error q e (S+n) 1 * denominator 0 < error q e (S+n+1) 0 * denominator 1 ∧
      error q e (S+n) 1 * denominator (n+1) < error q e S (n+1) * denominator 1) ↔
      d*d < 2*(e*e) ∧ 2*(e*e) < d*d * ((n+2)*(n+2)) := by
  have two (i : Nat) (h : i < 1) : q (S+n+i+1) = q (S+n+i) + d := by
    have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [eq]
    exact rise n (Nat.lt_succ_self n)
  have last (i : Nat) (h : i < 0) : q (S+n+1+i+1) = q (S+n+1+i) + d :=
    False.elim (Nat.not_lt_zero _ h)
  have a := ramp_lt_iff (e := e) two last
  have b := ramp_lt_iff (e := e) two rise
  have bounds := ReadingWindowOrder.two_better_than_both_iff d (e*e) (Nat.succ_lt_succ later)
  exact ⟨fun wins => bounds.mp ⟨a.mp wins.1, b.mp wins.2⟩,
    fun h => ⟨a.mpr (bounds.mpr h).1, b.mpr (bounds.mpr h).2⟩⟩

/-- On a ramp with positive noise amplitude, give the newest reading weight d²+1
and its predecessor one. Once the rise from time zero exceeds 2e, this pair has
strictly lower counted mean squared error than both the newest and the whole
history, all three evaluated at time n+1. -/
theorem weighted_pair_beats_both (base d e n : Nat) (noisy : 0 < e)
    (late : 2 * e < d * (n+1)) :
    let m := d*d+1
    let den := 4*((m+1)*(m+1))
    let q := fun t => base + d*t
    let pair := ReadingNoiseCourse.courseError [true, false] (ReadingWeight.adjacentDate n)
      (fun fresh => if fresh then m else 1) e q
    pair * denominator 0 < error q e (n+1) 0 * den ∧
      pair * denominator (n+1) < error q e 0 (n+1) * den := by
  intro m den q pair
  have win : pair < den*(e*e) := weighted_pair_beats_newest base d e n noisy
  have flip (a : Nat) : (den*(e*e))*a = (a*(e*e))*den := by
    rw [Nat.mul_comm (den*(e*e)) a, Nat.mul_comm den (e*e), mul_assoc_nat a]
  have high := whole_error_exceeds q d e 0 (n+1) e late fun i _ => by
    dsimp only [q]
    rw [Nat.mul_succ, Nat.add_assoc]
  constructor
  · rw [newest_error]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right win (by decide : 0 < 2))
      (Nat.le_of_eq (flip 2))
  · have pos : 0 < denominator (n+1) := Nat.mul_pos (Naturals.two_pow_pos _)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    calc
      _ < (den*(e*e)) * denominator (n+1) := Nat.mul_lt_mul_of_pos_right win pos
      _ = (denominator (n+1)*(e*e))*den := flip _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_lt high)

end Becoming.ReadingWindow
