import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the latest of two inputs from decaying sums

**Main theorem.** `decodableIff`: the latest of two decaying unit-incremented coordinates is recoverable under gain `g` and error `ε` iff `2 * ε < g` and `2 * ε ≤ g * (1 - 2 * r) / (1 - r)`.

At each step exactly one coordinate receives a unit increment after both
have decayed. A single observation scales the two sums by a common gain
and can perturb each by up to ε. The observer may know the length and use
both coordinates jointly. A fixed test on just one coordinate attains
the same guarantee. Histories are finite, with no bound on their length.
-/

namespace Dao.Analysis.Dynamics.RecentInput

/-- Most recent input first, with zero initial levels. -/
noncomputable def level (r : ℝ) (i : Bool) : List Bool → ℝ
  | [] => 0
  | b :: xs => r * level r i xs + if i = b then 1 else 0

/-- Neither coordinate has a prescribed error sign or distribution. -/
def Fits (r g ε : ℝ) (xs : List Bool) (x y : ℝ) : Prop :=
  |x - g * level r true xs| ≤ ε ∧ |y - g * level r false xs| ≤ ε

/-- One rule must answer correctly for every nonempty history and every
allowed observation of that history. -/
def Decodes (r g ε : ℝ) (read : ℕ → ℝ → ℝ → Bool) : Prop :=
  ∀ (b : Bool) (xs : List Bool) (x y : ℝ),
    Fits r g ε (b :: xs) x y → read (xs.length + 1) x y = b

variable {r g ε : ℝ}

private theorem margin (hr' : r < 1) (g : ℝ) :
    g * (1 - 2 * r) / (1 - r) = g * (1 - r * (1 / (1 - r))) := by
  have := sub_pos.mpr hr'
  field_simp
  ring

private theorem levelNonneg (hr : 0 ≤ r) (i : Bool) (xs : List Bool) :
    0 ≤ level r i xs := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    rw [level]
    exact add_nonneg (mul_nonneg hr ih) (by split <;> simp)

private theorem levelLt (hr : 0 < r) (hr' : r < 1) (i : Bool) (xs : List Bool) :
    level r i xs < 1 / (1 - r) := by
  induction xs with
  | nil => exact div_pos one_pos (sub_pos.mpr hr')
  | cons b xs ih =>
    have h := mul_div_cancel₀ (1 : ℝ) (sub_pos.mpr hr').ne'
    rw [level]
    split <;> linarith only [mul_lt_mul_of_pos_left ih hr, h]

/-- A coordinate can tell whether it was used, with no access to the other
coordinate or to the length. Positive retention keeps every finite residual
strictly below its limiting bound. -/
theorem recentIff (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 < g)
    (h : 2 * ε < g ∧ 2 * ε ≤ g * (1 - 2 * r) / (1 - r))
    (b i : Bool) (xs : List Bool) {x : ℝ} (hx : |x - g * level r i (b :: xs)| ≤ ε) :
    g - ε ≤ x ↔ i = b := by
  rw [level, abs_le] at hx
  by_cases hi : i = b
  · rw [if_pos hi] at hx
    exact iff_of_true (by
      linarith only [hx.1, mul_nonneg hg.le (mul_nonneg hr (levelNonneg hr i xs))]) hi
  rw [if_neg hi, add_zero] at hx
  refine iff_of_false (not_le.mpr ?_) hi
  rcases hr.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul, mul_zero] at hx
    linarith only [hx.2, h.1]
  · have bound := h.2
    rw [margin hr'] at bound
    have residual := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (levelLt hpos hr' i xs)
      hpos) hg
    linarith only [hx.2, residual, bound]

/-- The larger reading also identifies the most recent input. -/
theorem compareDecodes (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 < g)
    (h : 2 * ε < g ∧ 2 * ε ≤ g * (1 - 2 * r) / (1 - r)) :
    Decodes r g ε (fun _ x y => decide (y < x)) := by
  intro b xs x y obs
  have hx := recentIff hr hr' hg h b true xs obs.1
  have hy := recentIff hr hr' hg h b false xs obs.2
  cases b <;> simp at hx hy
  · exact decide_eq_false (by linarith only [hx, hy])
  · exact decide_eq_true (by linarith only [hx, hy])

private noncomputable def gap (r : ℝ) (xs : List Bool) : ℝ :=
  level r true xs - level r false xs

private theorem gapCons (r : ℝ) (b : Bool) (xs : List Bool) :
    gap r (b :: xs) = r * gap r xs + if b then 1 else -1 := by
  cases b <;> simp [gap, level] <;> ring

private theorem levelFlip (r : ℝ) (i : Bool) (xs : List Bool) :
    level r i (xs.map Bool.not) = level r (!i) xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons, level, level, ih]
    cases b <;> cases i <;> rfl

/-- Complementary histories have equal length and exchange the coordinates.
If the two error intervals overlap, the midpoint can be reported on both. -/
private theorem midpoint (xs : List Bool) (close : |g * gap r (true :: xs)| ≤ 2 * ε) :
    ∃ m, Fits r g ε (true :: xs) m m ∧ Fits r g ε (false :: xs.map Bool.not) m m := by
  rw [gap, abs_le] at close
  let m := (g * level r true (true :: xs) + g * level r false (true :: xs)) / 2
  have fit : Fits r g ε (true :: xs) m m := by
    unfold Fits m
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [close.1, close.2]
  refine ⟨m, fit, ?_⟩
  change Fits r g ε ((true :: xs).map Bool.not) m m
  rw [Fits, levelFlip, levelFlip]
  exact ⟨fit.2, fit.1⟩

/-- Reverse one step at a time, then truncate. When the two images of
[-R,R] overlap, every target in the interval works. The left endpoint
always works, by taking only false inputs. -/
private theorem approximate (hr : 0 < r) {R : ℝ} (hR : 0 < R) (fix : 1 + r * R = R)
    (n : ℕ) {z : ℝ} (hz : |z| ≤ R) (cover : 1 ≤ r * R ∨ z = -R) :
    ∃ xs : List Bool, xs.length = n ∧ |gap r xs - z| ≤ r ^ n * R := by
  induction n generalizing z with
  | zero => exact ⟨[], rfl, by simpa [gap, level] using hz⟩
  | succ n ih =>
    let b := decide (0 ≤ z)
    let s : ℝ := if b then 1 else -1
    let y := (z - s) / r
    have prev : |y| ≤ R ∧ (1 ≤ r * R ∨ y = -R) := by
      rw [abs_le] at hz
      unfold y s b
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le, div_eq_iff hr.ne']
      simp only [decide_eq_true_eq]
      refine ⟨?_, cover.imp_right fun he => ?_⟩
      · rcases cover with h | h <;> split <;> constructor <;> linarith [mul_pos hr hR]
      · split <;> linarith
    obtain ⟨xs, len, near⟩ := ih prev.1 prev.2
    refine ⟨b :: xs, by simp [len], ?_⟩
    have residual : gap r (b :: xs) - z = r * (gap r xs - y) := by
      rw [gapCons, mul_sub, show r * y = z - s from mul_div_cancel₀ _ hr.ne']
      unfold s
      ring
    rw [residual, abs_mul, abs_of_pos hr, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left near hr.le

/-- For weak retention take the limiting history with every older input
opposite. For strong retention approximate an older gap cancelling the
latest increment. Only a finite truncation is used in either case. -/
private theorem smallGap (hr : 0 < r) (hr' : r < 1) (hg : 0 < g) (hε : 0 < ε)
    (small : g * (1 - 2 * r) / (1 - r) < 2 * ε) :
    ∃ xs : List Bool, |g * gap r (true :: xs)| ≤ 2 * ε := by
  let R := 1 / (1 - r)
  have hR : 0 < R := div_pos one_pos (sub_pos.mpr hr')
  have fix : 1 + r * R = R := by
    have h : (1 - r) * R = 1 := mul_div_cancel₀ _ (sub_pos.mpr hr').ne'
    linarith
  obtain ⟨z, hz, cover, lo, hi⟩ :
      ∃ z : ℝ, |z| ≤ R ∧ (1 ≤ r * R ∨ z = -R) ∧
        0 ≤ 1 + r * z ∧ g * (1 + r * z) < 2 * ε := by
    rcases le_total (r * R) 1 with h | h
    · rw [margin hr'] at small
      exact ⟨-R, by rw [abs_neg, abs_of_pos hR], Or.inr rfl, by linarith,
        by simpa [sub_eq_add_neg, R] using small⟩
    · have cancel : r * (-1 / r) = -1 := mul_div_cancel₀ _ hr.ne'
      refine ⟨-1 / r, ?_, Or.inl h, by linarith, by rw [cancel]; linarith⟩
      rw [abs_div, abs_of_pos hr, abs_neg, abs_one, div_le_iff₀ hr, mul_comm]
      exact h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hi) (mul_pos hg (mul_pos hr hR))) hr'
  obtain ⟨xs, _, near⟩ := approximate hr hR fix n hz cover
  refine ⟨xs, ?_⟩
  have radius := (lt_div_iff₀ (mul_pos hg (mul_pos hr hR))).mp hn
  rw [abs_le] at near
  rw [gapCons, if_pos rfl, abs_le]
  constructor
  · linarith only [radius, mul_nonneg hg.le lo,
      mul_le_mul_of_nonneg_left near.1 (mul_pos hg hr).le]
  · linarith only [radius, mul_le_mul_of_nonneg_left near.2 (mul_pos hg hr).le]

/-- A single pair of equal-length histories defeats all possible readers. -/
theorem sharedReading (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 < g) (hε : 0 < ε)
    (bad : ¬ (2 * ε < g ∧ 2 * ε ≤ g * (1 - 2 * r) / (1 - r))) :
    ∃ xs m, Fits r g ε (true :: xs) m m ∧ Fits r g ε (false :: xs.map Bool.not) m m := by
  by_cases first : 2 * ε < g
  · have small := lt_of_not_ge (fun h => bad ⟨first, h⟩)
    rcases hr.eq_or_lt with hzero | pos
    · simp [← hzero] at small
      exact False.elim (first.asymm small)
    obtain ⟨xs, close⟩ := smallGap pos hr' hg hε small
    exact ⟨xs, midpoint xs close⟩
  · exact ⟨[], midpoint [] (by simpa [gap, level, abs_of_pos hg] using le_of_not_gt first)⟩

/-- The first strict bound is already forced by one input. At zero
retention the second bound alone would incorrectly allow a tie. -/
theorem decodableIff (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 < g) (hε : 0 < ε) :
    (∃ read, Decodes r g ε read) ↔
      2 * ε < g ∧ 2 * ε ≤ g * (1 - 2 * r) / (1 - r) := by
  constructor
  · rintro ⟨read, ok⟩
    by_contra bad
    obtain ⟨xs, m, yes, no⟩ := sharedReading hr hr' hg hε bad
    have h := ok false _ m m no
    rw [List.length_map, ok true xs m m yes] at h
    contradiction
  · exact fun h => ⟨_, compareDecodes hr hr' hg h⟩

/-- With positive retention, equality suffices at every finite length. -/
theorem decodableIffOfPos (hr : 0 < r) (hr' : r < 1) (hg : 0 < g) (hε : 0 < ε) :
    (∃ read, Decodes r g ε read) ↔ 2 * ε ≤ g * (1 - 2 * r) / (1 - r) := by
  rw [decodableIff hr.le hr' hg hε]
  refine ⟨And.right, fun h => ⟨h.trans_lt ?_, h⟩⟩
  rw [div_lt_iff₀ (sub_pos.mpr hr')]
  exact mul_lt_mul_of_pos_left (by linarith) hg

end Dao.Analysis.Dynamics.RecentInput
