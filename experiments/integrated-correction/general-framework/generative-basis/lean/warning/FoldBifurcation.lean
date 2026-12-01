import SlowingDown

/-!
# The fold step's two rests, where they meet, and the passage past them

`Becoming.SlowingDown` reads critical slowing down at the step `x + h (m − x²)` (`foldStep`), on its
stable rest `√m` alone (`foldStep_rest`, `foldStep_hasDerivAt`). This module gives the fold its two
branches and its passage, for this normal form over the reals (not its genericity among smooth
families):

* **The derivative at every point** is `1 − 2 h x` (`foldStep_hasDerivAt_at`); both branches below
  take their derivatives from it. `SlowingDown.foldStep_hasDerivAt` is its case at `√m`, up to
  unfolding `foldMultiplier` (a reading; a landing could re-derive the stock law from it).
* **The rests** (`foldStep_rest_iff`, `fold_no_rest`, `fold_two_rests`). For `h ≠ 0`, `x` is a rest
  exactly where `x² = m`: for `m < 0` there is none, for `m ≥ 0` the rests are `√m` and `−√m`, which
  coincide at `m = 0`.
* **Multipliers below and above one** (`fold_node_multiplier_iff`, `fold_rests_stability`). For
  `h > 0` and `m > 0`, the rest `√m` has multiplier `1 − 2 h √m`, of absolute value below one exactly
  when `h √m < 1`, and `−√m` has multiplier `1 + 2 h √m`, above one; the two rests lie `2 √m` apart
  and meet as the margin `m` goes to zero.
* **One step at a time** (`foldStep_sub_sqrt`, `foldStep_add_sqrt`, `fold_node_draws_closer`,
  `fold_saddle_pushes_away`). The step factors through each rest, so every `x` with
  `0 < h (x + √m) < 2`, other than `√m`, is strictly closer to `√m` after one step, and for `h > 0`
  every `x` below `√m`, other than `−√m`, is strictly farther from `−√m`.
* **Runs near the node converge to it** (`fold_node_step_bound`, `fold_node_attracts`). For `h > 0`,
  `m > 0` and `h √m < 1`, with `c = (1 + |1 − 2 h √m|) / 2 < 1`, every run from within
  `r = (1 − |1 − 2 h √m|) / (2 h) > 0` of `√m` stays there, satisfies `|fⁿ x − √m| ≤ cⁿ |x − √m|`,
  and converges to `√m`. That `−√m` repels is the one-step fact above; no global basin is stated.
* **The passage past the fold** (`fold_bottleneck`, `fold_bottleneck_exits`). For `h > 0` and
  `m < 0`, on the window `[−√(−m), √(−m)]` each step falls by between `h (−m)` and `2 h (−m)`; so the
  run from `√(−m)` is not below `−√(−m)` at any `n` with `n · 2 h (−m) ≤ 2 √(−m)`, that is
  `n ≤ 1 / (h √(−m))`, and is below it at some `n ≤ 2 / (h √(−m)) + 1`. The passage time scales as
  the inverse square root of the distance past the fold.

The core's whole-number neighbour is `Becoming.Hysteresis` (thresholds on the draw axis, the loop
through the band, and the plateau passage time `Hysteresis.plateau_passage`, inverse in the fall per
step). The declarations here use Lean's standard axioms through Mathlib's reals.
-/

namespace Becoming.FoldBifurcation

open Becoming.SlowingDown

/-- The fold step, applied. -/
theorem foldStep_eq (h m x : ℝ) : foldStep h m x = x + h * (m - x ^ 2) := rfl

/-- **The fold step's derivative at every point** is `1 − 2 h x`. -/
theorem foldStep_hasDerivAt_at (h m x : ℝ) : HasDerivAt (foldStep h m) (1 - 2 * h * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have := (hasDerivAt_id x).add (HasDerivAt.const_mul h (HasDerivAt.const_sub m h1))
  unfold foldStep
  convert this using 1
  ring

/-- **The rests of the fold step**: for a nonzero step length, `x` is a rest exactly where
`x² = m`. -/
theorem foldStep_rest_iff {h m x : ℝ} (hh : h ≠ 0) : foldStep h m x = x ↔ x ^ 2 = m := by
  unfold foldStep
  constructor
  · intro e
    have hz : h * (m - x ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 hh
    · linarith
  · intro e
    rw [e]
    ring

/-- **Past the fold there is no rest**: for a nonzero step length and `m < 0`, no point is a rest. -/
theorem fold_no_rest {h m : ℝ} (hh : h ≠ 0) (hm : m < 0) (x : ℝ) : foldStep h m x ≠ x := fun e =>
  have hsq : x ^ 2 = m := (foldStep_rest_iff hh).mp e
  absurd hsq (fun hsq' => by nlinarith [sq_nonneg x])

/-- **Before the fold there are two rests**: for a nonzero step length and `m ≥ 0`, the rests are
`√m` and `−√m` (one rest, `0`, at `m = 0`). -/
theorem fold_two_rests {h m : ℝ} (hh : h ≠ 0) (hm : 0 ≤ m) (x : ℝ) :
    foldStep h m x = x ↔ x = Real.sqrt m ∨ x = -Real.sqrt m := by
  rw [foldStep_rest_iff hh]
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  constructor
  · intro e
    have hprod : (x - Real.sqrt m) * (x + Real.sqrt m) = 0 := by
      have expand : (x - Real.sqrt m) * (x + Real.sqrt m) = x ^ 2 - Real.sqrt m ^ 2 := by ring
      rw [expand, e, hs]
      ring
    rcases mul_eq_zero.mp hprod with h0 | h0
    · left
      linarith
    · right
      linarith
  · rintro (e | e)
    · rw [e, hs]
    · rw [e, neg_sq, hs]

/-- **The multiplier at `√m` is below one in absolute value exactly when `h √m < 1`**, for `h > 0`
and `m > 0`. -/
theorem fold_node_multiplier_iff {h m : ℝ} (hh : 0 < h) (hm : 0 < m) :
    |1 - 2 * h * Real.sqrt m| < 1 ↔ h * Real.sqrt m < 1 := by
  have hpos : 0 < h * Real.sqrt m := mul_pos hh (Real.sqrt_pos.mpr hm)
  rw [abs_lt]
  constructor
  · rintro ⟨lo, _⟩
    linarith
  · intro small
    constructor <;> linarith

/-- **The two rests and their multipliers.** For `h > 0`, `m > 0` and `h √m < 1`: `√m` is a rest
whose derivative `1 − 2 h √m` has absolute value below one, and `−√m` is a rest whose derivative
`1 + 2 h √m` is above one. Both derivatives come from `foldStep_hasDerivAt_at`. -/
theorem fold_rests_stability {h m : ℝ} (hh : 0 < h) (hm : 0 < m) (small : h * Real.sqrt m < 1) :
    foldStep h m (Real.sqrt m) = Real.sqrt m ∧
      HasDerivAt (foldStep h m) (1 - 2 * h * Real.sqrt m) (Real.sqrt m) ∧
      |1 - 2 * h * Real.sqrt m| < 1 ∧
      foldStep h m (-Real.sqrt m) = -Real.sqrt m ∧
      HasDerivAt (foldStep h m) (1 + 2 * h * Real.sqrt m) (-Real.sqrt m) ∧
      1 < 1 + 2 * h * Real.sqrt m := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hpos : 0 < h * Real.sqrt m := mul_pos hh hs
  refine ⟨foldStep_rest h hm.le, foldStep_hasDerivAt_at h m (Real.sqrt m),
    (fold_node_multiplier_iff hh hm).mpr small, ?_, ?_, ?_⟩
  · unfold foldStep
    rw [neg_sq, hsq]
    ring
  · have hd := foldStep_hasDerivAt_at h m (-Real.sqrt m)
    convert hd using 1
    ring
  · linarith

/-- The fold step factors through the rest `√m`: `foldStep h m x − √m = (x − √m)(1 − h (x + √m))`. -/
theorem foldStep_sub_sqrt {h m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    foldStep h m x - Real.sqrt m = (x - Real.sqrt m) * (1 - h * (x + Real.sqrt m)) := by
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  rw [foldStep_eq]
  linear_combination (-h) * hs

/-- The fold step factors through the rest `−√m`: `foldStep h m x + √m = (x + √m)(1 − h (x − √m))`. -/
theorem foldStep_add_sqrt {h m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    foldStep h m x + Real.sqrt m = (x + Real.sqrt m) * (1 - h * (x - Real.sqrt m)) := by
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
  rw [foldStep_eq]
  linear_combination (-h) * hs

/-- **One step draws a point closer to `√m`.** For `m ≥ 0`, every `x ≠ √m` with
`0 < h (x + √m) < 2` is strictly closer to `√m` after one step. For `h > 0` the condition reads
`−√m < x < 2 / h − √m`, an interval that contains `√m` when `m > 0` and `h √m < 1` (at `m = 0` it
is `(0, 2 / h)`, which leaves out the rest `0`). -/
theorem fold_node_draws_closer {h m x : ℝ} (hm : 0 ≤ m) (pos : 0 < h * (x + Real.sqrt m))
    (lt2 : h * (x + Real.sqrt m) < 2) (ne : x ≠ Real.sqrt m) :
    |foldStep h m x - Real.sqrt m| < |x - Real.sqrt m| := by
  rw [foldStep_sub_sqrt hm, abs_mul]
  have hx : 0 < |x - Real.sqrt m| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have hf : |1 - h * (x + Real.sqrt m)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  calc |x - Real.sqrt m| * |1 - h * (x + Real.sqrt m)| < |x - Real.sqrt m| * 1 :=
        mul_lt_mul_of_pos_left hf hx
    _ = |x - Real.sqrt m| := mul_one _

/-- **The contraction factor near `√m`.** For `h > 0` and `m ≥ 0`, one step takes the distance to
`√m` to at most `(|1 − 2 h √m| + h |x − √m|)` times itself: the factorization `foldStep_sub_sqrt`,
with `1 − h (x + √m) = (1 − 2 h √m) − h (x − √m)` and the triangle inequality. -/
theorem fold_node_step_bound {h m : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (x : ℝ) :
    |foldStep h m x - Real.sqrt m| ≤
      (|1 - 2 * h * Real.sqrt m| + h * |x - Real.sqrt m|) * |x - Real.sqrt m| := by
  rw [foldStep_sub_sqrt hm, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have e : 1 - h * (x + Real.sqrt m) = (1 - 2 * h * Real.sqrt m) + -(h * (x - Real.sqrt m)) := by
    ring
  rw [e]
  calc |(1 - 2 * h * Real.sqrt m) + -(h * (x - Real.sqrt m))|
      ≤ |1 - 2 * h * Real.sqrt m| + |-(h * (x - Real.sqrt m))| := abs_add_le _ _
    _ = |1 - 2 * h * Real.sqrt m| + h * |x - Real.sqrt m| := by
      rw [abs_neg, abs_mul, abs_of_pos hh]

/-- **Runs near the node converge to it, at a geometric rate.** For `h > 0`, `m > 0` and
`h √m < 1`, put `c = (1 + |1 − 2 h √m|) / 2` and `r = (1 − |1 − 2 h √m|) / (2 h)`. Then
`0 ≤ c < 1` and `r > 0`, and every run of the fold step from an `x` within `r` of `√m` has
`|fⁿ x − √m| ≤ cⁿ |x − √m|` at every `n`, so it stays within `r` and converges to `√m`. Within `r`
the factor of `fold_node_step_bound` is at most `c`. -/
theorem fold_node_attracts {h m : ℝ} (hh : 0 < h) (hm : 0 < m) (small : h * Real.sqrt m < 1)
    {x : ℝ} (near : |x - Real.sqrt m| ≤ (1 - |1 - 2 * h * Real.sqrt m|) / (2 * h)) :
    (0 ≤ (1 + |1 - 2 * h * Real.sqrt m|) / 2 ∧ (1 + |1 - 2 * h * Real.sqrt m|) / 2 < 1 ∧
        0 < (1 - |1 - 2 * h * Real.sqrt m|) / (2 * h)) ∧
      (∀ n : ℕ, |(foldStep h m)^[n] x - Real.sqrt m| ≤
        ((1 + |1 - 2 * h * Real.sqrt m|) / 2) ^ n * |x - Real.sqrt m|) ∧
      Filter.Tendsto (fun n : ℕ => (foldStep h m)^[n] x) Filter.atTop (nhds (Real.sqrt m)) := by
  have ha : |1 - 2 * h * Real.sqrt m| < 1 := by
    have hpos : 0 < h * Real.sqrt m := mul_pos hh (Real.sqrt_pos.mpr hm)
    rw [abs_lt]
    constructor <;> linarith
  have ha0 : 0 ≤ |1 - 2 * h * Real.sqrt m| := abs_nonneg _
  have c0 : 0 ≤ (1 + |1 - 2 * h * Real.sqrt m|) / 2 := by linarith
  have c1 : (1 + |1 - 2 * h * Real.sqrt m|) / 2 < 1 := by linarith
  have r0 : 0 < (1 - |1 - 2 * h * Real.sqrt m|) / (2 * h) := div_pos (by linarith) (by linarith)
  have hr : h * ((1 - |1 - 2 * h * Real.sqrt m|) / (2 * h)) = (1 - |1 - 2 * h * Real.sqrt m|) / 2 := by
    field_simp
  have step : ∀ y : ℝ, |y - Real.sqrt m| ≤ (1 - |1 - 2 * h * Real.sqrt m|) / (2 * h) →
      |foldStep h m y - Real.sqrt m| ≤ (1 + |1 - 2 * h * Real.sqrt m|) / 2 * |y - Real.sqrt m| := by
    intro y hy
    refine (fold_node_step_bound hh hm.le y).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left hy hh.le
    linarith
  have bound : ∀ n : ℕ, |(foldStep h m)^[n] x - Real.sqrt m| ≤
      ((1 + |1 - 2 * h * Real.sqrt m|) / 2) ^ n * |x - Real.sqrt m| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have within : |(foldStep h m)^[n] x - Real.sqrt m| ≤ (1 - |1 - 2 * h * Real.sqrt m|) / (2 * h) :=
        ih.trans ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ c0 c1.le)).trans near)
      rw [Function.iterate_succ_apply', pow_succ]
      calc |foldStep h m ((foldStep h m)^[n] x) - Real.sqrt m|
          ≤ (1 + |1 - 2 * h * Real.sqrt m|) / 2 * |(foldStep h m)^[n] x - Real.sqrt m| :=
            step _ within
        _ ≤ (1 + |1 - 2 * h * Real.sqrt m|) / 2 *
            (((1 + |1 - 2 * h * Real.sqrt m|) / 2) ^ n * |x - Real.sqrt m|) :=
            mul_le_mul_of_nonneg_left ih c0
        _ = ((1 + |1 - 2 * h * Real.sqrt m|) / 2) ^ n * ((1 + |1 - 2 * h * Real.sqrt m|) / 2) *
            |x - Real.sqrt m| := by ring
  refine ⟨⟨c0, c1, r0⟩, bound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Filter.Tendsto (fun n : ℕ => ((1 + |1 - 2 * h * Real.sqrt m|) / 2) ^ n * |x - Real.sqrt m|)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).mul_const |x - Real.sqrt m|
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs]
  exact bound n

/-- **One step pushes a point away from `−√m`.** For `h > 0` and `m ≥ 0`, every `x < √m` other
than `−√m` is strictly farther from `−√m` after one step. -/
theorem fold_saddle_pushes_away {h m x : ℝ} (hh : 0 < h) (hm : 0 ≤ m) (below : x < Real.sqrt m)
    (ne : x ≠ -Real.sqrt m) :
    |x + Real.sqrt m| < |foldStep h m x + Real.sqrt m| := by
  rw [foldStep_add_sqrt hm, abs_mul]
  have hx : 0 < |x + Real.sqrt m| := abs_pos.mpr (fun e => ne (by linarith))
  have hgap : 0 < h * (Real.sqrt m - x) := mul_pos hh (by linarith)
  have hf : 1 < |1 - h * (x - Real.sqrt m)| := by
    have e : 1 - h * (x - Real.sqrt m) = 1 + h * (Real.sqrt m - x) := by ring
    rw [e, abs_of_pos (by linarith)]
    linarith
  calc |x + Real.sqrt m| = |x + Real.sqrt m| * 1 := (mul_one _).symm
    _ < |x + Real.sqrt m| * |1 - h * (x - Real.sqrt m)| := mul_lt_mul_of_pos_left hf hx

/-- **No passage before the bottleneck time.** For `h > 0` and `m < 0`, the run of the fold step
from `√(−m)` is at or above `−√(−m)` at every `n` with `n · 2 h (−m) ≤ 2 √(−m)`, that is
`n ≤ 1 / (h √(−m))`: on the window each step falls by at most `2 h (−m)`. -/
theorem fold_bottleneck {h m : ℝ} (hh : 0 < h) (hm : m < 0) :
    ∀ n : ℕ, (n : ℝ) * (2 * h * (-m)) ≤ 2 * Real.sqrt (-m) →
      -Real.sqrt (-m) ≤ (foldStep h m)^[n] (Real.sqrt (-m)) := by
  intro n hn
  have hs2 : Real.sqrt (-m) ^ 2 = -m := Real.sq_sqrt (by linarith)
  have hpos : 0 ≤ 2 * h * (-m) := by nlinarith
  have key : ∀ k : ℕ, k ≤ n →
      Real.sqrt (-m) - (k : ℝ) * (2 * h * (-m)) ≤ (foldStep h m)^[k] (Real.sqrt (-m)) ∧
        (foldStep h m)^[k] (Real.sqrt (-m)) ≤ Real.sqrt (-m) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨lo, up⟩ := ih (Nat.le_of_succ_le hk)
      have hkn : ((k : ℝ) + 1) * (2 * h * (-m)) ≤ 2 * Real.sqrt (-m) := by
        have hcast : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
        exact (mul_le_mul_of_nonneg_right hcast hpos).trans hn
      have ylo : -Real.sqrt (-m) ≤ (foldStep h m)^[k] (Real.sqrt (-m)) := by nlinarith
      have ysq : ((foldStep h m)^[k] (Real.sqrt (-m))) ^ 2 ≤ Real.sqrt (-m) ^ 2 := sq_le_sq' ylo up
      have hy : h * ((foldStep h m)^[k] (Real.sqrt (-m))) ^ 2 ≤ h * (-m) := by
        have hmul := mul_le_mul_of_nonneg_left ysq hh.le
        rwa [hs2] at hmul
      have hhm : h * m < 0 := mul_neg_of_pos_of_neg hh hm
      have hy0 : 0 ≤ h * ((foldStep h m)^[k] (Real.sqrt (-m))) ^ 2 :=
        mul_nonneg hh.le (sq_nonneg _)
      rw [Function.iterate_succ_apply', foldStep_eq]
      push_cast
      constructor
      · nlinarith
      · nlinarith
  have hfin := (key n le_rfl).1
  nlinarith

/-- **Passage by the bottleneck time.** For `h > 0` and `m < 0`, the run of the fold step from
`√(−m)` is below `−√(−m)` at some `n ≤ 2 / (h √(−m)) + 1`: each step falls by at least `h (−m)`. -/
theorem fold_bottleneck_exits {h m : ℝ} (hh : 0 < h) (hm : m < 0) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 / (h * Real.sqrt (-m)) + 1 ∧
      (foldStep h m)^[n] (Real.sqrt (-m)) < -Real.sqrt (-m) := by
  have hs2 : Real.sqrt (-m) ^ 2 = -m := Real.sq_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt (-m) := Real.sqrt_pos.mpr (by linarith)
  have hhs : 0 < h * Real.sqrt (-m) := mul_pos hh hs0
  have hstep : 0 < h * (-m) := mul_pos hh (by linarith)
  have fall : ∀ k : ℕ, (foldStep h m)^[k] (Real.sqrt (-m)) ≤ Real.sqrt (-m) - (k : ℝ) * (h * (-m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hy0 : 0 ≤ h * ((foldStep h m)^[k] (Real.sqrt (-m))) ^ 2 := mul_nonneg hh.le (sq_nonneg _)
      rw [Function.iterate_succ_apply', foldStep_eq]
      push_cast
      nlinarith
  refine ⟨⌊2 / (h * Real.sqrt (-m))⌋₊ + 1, ?_, ?_⟩
  · push_cast
    have hfl := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhs.le)
    linarith
  · have hlt := Nat.lt_floor_add_one (2 / (h * Real.sqrt (-m)))
    have hexit := fall (⌊2 / (h * Real.sqrt (-m))⌋₊ + 1)
    have e : 2 / (h * Real.sqrt (-m)) * (h * (-m)) = 2 * Real.sqrt (-m) := by
      have hsm : h * (-m) = h * Real.sqrt (-m) ^ 2 := by rw [hs2]
      rw [hsm, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hhs)]
      ring
    have hN : 2 / (h * Real.sqrt (-m)) * (h * (-m)) <
        ((⌊2 / (h * Real.sqrt (-m))⌋₊ + 1 : ℕ) : ℝ) * (h * (-m)) := by
      apply mul_lt_mul_of_pos_right _ hstep
      push_cast
      exact hlt
    linarith

end Becoming.FoldBifurcation
