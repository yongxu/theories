import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith

/-!
# Cumulative weight of outside feedback

**Main theorem.** `tracksIff`: the coupled pair tracks every convergent report sequence from every initial state iff the cumulative outside report weights `∑ i < n, c i` diverge to infinity.

The first estimate listens to the second and to a report. The second listens only
to the first. With fixed mutual weights and a prescribed sequence of report weights,
`tracksIff` characterizes tracking for **all** initial estimates and **all** reports
with the given limit. The availability and accuracy of the reports are assumptions.
-/

namespace Dao.Analysis.Dynamics.FeedbackWeight

open Filter Topology

/-- Synchronous updates. Each side uses the other's previous estimate. -/
noncomputable def run (a b : ℝ) (c report : ℕ → ℝ) (initial : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => initial
  | t + 1 =>
    let p := run a b c report initial t
    ((1 - a - c t) * p.1 + a * p.2 + c t * report t, b * p.1 + (1 - b) * p.2)

variable {a b z : ℝ} {c report : ℕ → ℝ} {initial : ℝ × ℝ}

/-- Propagate separate error bounds. A fresh report reaches the second estimate
only through the first estimate at the next step. -/
private theorem stepBound (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (t : ℕ) (hc : 0 ≤ c t) (hc' : c t ≤ 1 - a) {X Y R : ℝ}
    (hx : dist (run a b c report initial t).1 z ≤ X)
    (hy : dist (run a b c report initial t).2 z ≤ Y)
    (hr : dist (report t) z ≤ R) :
    dist (run a b c report initial (t + 1)).1 z ≤ (1 - a - c t) * X + a * Y + c t * R ∧
    dist (run a b c report initial (t + 1)).2 z ≤ b * X + (1 - b) * Y := by
  rw [run]
  simp only [Real.dist_eq, abs_sub_le_iff] at hx hy hr ⊢
  constructor
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hc'),
        mul_le_mul_of_nonneg_left hy.1 ha.le, mul_le_mul_of_nonneg_left hr.1 hc]
    · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hc'),
        mul_le_mul_of_nonneg_left hy.2 ha.le, mul_le_mul_of_nonneg_left hr.2 hc]
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left hx.1 hb.le,
        mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr hb')]
    · linarith only [mul_le_mul_of_nonneg_left hx.2 hb.le,
        mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hb')]

private theorem tracks (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : ∀ t, 0 ≤ c t) (hc' : ∀ t, c t ≤ 1 - a)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, c i) atTop atTop)
    (hr : Tendsto report atTop (𝓝 z)) :
    Tendsto (run a b c report initial) atTop (𝓝 (z, z)) := by
  let u := run a b c report initial
  let M := fun t => dist (u t) (z, z)
  have bounds (t : ℕ) : dist (u t).1 z ≤ M t ∧ dist (u t).2 z ≤ M t :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr (ε / 2) (half_pos hε)
  have step (t : ℕ) (ht : N ≤ t) :=
    stepBound ha hb hb' t (hc t) (hc' t) (bounds t).1 (bounds t).2 (hN t ht).le
  -- Once both estimates enter the ε-ball they stay there.
  suffices enter : ∃ n ≥ N, M n < ε by
    obtain ⟨n, hn, hm⟩ := enter
    refine ⟨n, ?_⟩
    intro t ht
    change M t < ε
    induction t, ht using Nat.le_induction with
    | base => exact hm
    | succ t ht ih =>
      have h := step t (hn.trans ht)
      apply max_lt_iff.mpr
      constructor
      · linarith only [h.1, mul_lt_mul_of_pos_left ih (show 0 < 1 - c t by
          linarith only [hc' t, ha]), mul_nonneg (hc t) hε.le]
      · linarith only [h.2, ih]
  by_contra h
  have large (t : ℕ) (ht : N ≤ t) : ε ≤ M t := le_of_not_gt fun ht' => h ⟨t, ht, ht'⟩
  let k := min (1 - a) b * (ε / 2)
  have hk : 0 < k := mul_pos (lt_min (sub_pos.mpr ha') hb) (half_pos hε)
  -- The report lowers the bound for the first estimate, then the bound for both.
  have drop (t : ℕ) (ht : N ≤ t) : M (t + 2) + c t * k ≤ M t := by
    have h₁ := step t ht
    have hx : dist (u (t + 1)).1 z ≤ M t - c t * (ε / 2) := by
      linarith only [h₁.1, mul_le_mul_of_nonneg_left (large t ht) (hc t)]
    have hy : dist (u (t + 1)).2 z ≤ M t := by linarith only [h₁.2]
    have hr' : dist (report (t + 1)) z ≤ M t - c t * (ε / 2) := by
      linarith only [hN (t + 1) (Nat.le.step ht), large t ht,
        mul_le_mul_of_nonneg_right (show c t ≤ 1 by linarith only [hc' t, ha]) hε.le]
    have h₂ := stepBound ha hb hb' (t + 1) (hc _) (hc' _) hx hy hr'
    apply le_sub_iff_add_le.mp
    apply max_le_iff.mpr
    have hp := mul_nonneg (hc t) (half_pos hε).le
    dsimp only [k]
    constructor
    · linarith only [h₂.1, mul_le_mul_of_nonneg_right (min_le_left (1 - a) b) hp]
    · linarith only [h₂.2, mul_le_mul_of_nonneg_right (min_le_right (1 - a) b) hp]
  -- Sum the decrease of M t + M (t + 1) without selecting a parity.
  let S := fun n => ∑ i ∈ Finset.range n, c i
  let B := M N + M (N + 1) + S N * k
  have cap (t : ℕ) (ht : N ≤ t) : M t + M (t + 1) + S t * k ≤ B := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have hS : S (t + 1) = S t + c t := Finset.sum_range_succ c t
      rw [hS]
      linarith only [ih, drop t ht]
  obtain ⟨t, ht, hS⟩ :=
    ((eventually_ge_atTop N).and (hs.eventually (eventually_gt_atTop (B / k)))).exists
  have hB : B < S t * k := (div_lt_iff₀ hk).mp hS
  linarith only [hB, cap t ht, large t ht, large (t + 1) (Nat.le.step ht), hε]

/-- Even a perfectly accurate report cannot correct this shared overestimate
if the sum of the weights is finite. -/
theorem necessary (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : ∀ t, 0 ≤ c t) (hc' : ∀ t, c t ≤ 1 - a)
    (h : Tendsto (run a b c (fun _ => z) (z + 1, z + 1)) atTop (𝓝 (z, z))) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, c i) atTop atTop := by
  let u := run a b c (fun _ => z) (z + 1, z + 1)
  let m := fun t => min ((u t).1 - z) ((u t).2 - z)
  have keep (t : ℕ) (hm : 0 ≤ m t) : (1 - c t) * m t ≤ m (t + 1) := by
    have hx : m t ≤ (u t).1 - z := min_le_left _ _
    have hy : m t ≤ (u t).2 - z := min_le_right _ _
    change _ ≤ min ((1 - a - c t) * (u t).1 + a * (u t).2 + c t * z - z)
      (b * (u t).1 + (1 - b) * (u t).2 - z)
    apply le_min
    · linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (hc' t)),
        mul_le_mul_of_nonneg_left hy ha.le]
    · linarith only [mul_le_mul_of_nonneg_left hx hb.le,
        mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb'), mul_nonneg (hc t) hm]
  have pos (t : ℕ) : 0 < m t := by
    induction t with
    | zero => simp [m, u, run]
    | succ t ih =>
      exact (mul_pos (by linarith only [hc' t, ha] : 0 < 1 - c t) ih).trans_le (keep t ih.le)
  let S := fun n => ∑ i ∈ Finset.range n, c i
  have add (t) : S (t + 1) = S t + c t := Finset.sum_range_succ c t
  have mono : Monotone S := monotone_nat_of_le_succ fun t => by
    rw [add]
    exact le_add_of_nonneg_right (hc t)
  apply tendsto_atTop_atTop_of_monotone' mono
  intro bounded
  -- Choose a tail with total weight below one half. The prefix can be arbitrarily long.
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup (show (⨆ t, S t) - 1 / 2 < ⨆ t, S t by linarith)
  have tail (t : ℕ) (ht : N ≤ t) : (1 - (S t - S N)) * m N ≤ m t := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [add]
      have hc1 : 0 ≤ 1 - c t := by linarith only [hc' t, ha]
      linarith only [keep t (pos t).le, mul_le_mul_of_nonneg_left ih hc1,
        mul_nonneg (mul_nonneg (hc t) (sub_nonneg.mpr (mono ht))) (pos N).le]
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp h (m N / 2) (half_pos (pos N))
  let t := max N T
  have near : dist (u t).1 z < m N / 2 := (max_lt_iff.mp (hT t (le_max_right _ _))).1
  rw [Real.dist_eq] at near
  have small : m t < m N / 2 := (min_le_left _ _).trans_lt ((le_abs_self _).trans_lt near)
  have left : (1 / 2 : ℝ) ≤ 1 - (S t - S N) := by linarith only [hN, le_ciSup bounded t]
  linarith only [small, tail t (le_max_left _ _), mul_le_mul_of_nonneg_right left (pos N).le]

/-- With fixed mutual weights, every initial pair tracks every report tending to
`z` exactly when the cumulative weight of the reports tends to infinity. -/
theorem tracksIff (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : ∀ t, 0 ≤ c t) (hc' : ∀ t, c t ≤ 1 - a) (z : ℝ) :
    (∀ initial report, Tendsto report atTop (𝓝 z) →
      Tendsto (run a b c report initial) atTop (𝓝 (z, z))) ↔
    Tendsto (fun n => ∑ i ∈ Finset.range n, c i) atTop atTop := by
  constructor
  · intro h
    exact necessary ha hb hb' hc hc' (h _ _ tendsto_const_nhds)
  · intro hs initial report hr
    exact tracks ha ha' hb hb' hc hc' hs hr

end Dao.Analysis.Dynamics.FeedbackWeight
