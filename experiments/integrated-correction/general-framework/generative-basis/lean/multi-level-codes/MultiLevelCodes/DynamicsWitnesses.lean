import MultiLevelCodes.DynamicsTheory

/-!
# Probed Crawford–Sobel Partition & Uniform Grid Knife-Edge Theorems (`MultiLevelCodes.DynamicsWitnesses`)

Split leaf for `MultiLevelCodes.Dynamics`.
-/

namespace MultiLevelCodes.Dynamics

/-! ## Section 6: Exact Three-Regime Probed Crawford–Sobel Partition Theorem (Row MC4) -/

/-- Exact full absolute-value probed sender objective
`L_S(s, a) = (a - (s + b))^2 + κ * |a - s|` (`κ = probe_prob * probe_penalty ≥ 0`). -/
noncomputable def absProbedSenderLoss (b κ s a : ℝ) : ℝ :=
  (a - (s + b)) ^ 2 + κ * |a - s|

/-- Monotone `N`-interval equilibrium partition `0 = a 0 < a 1 < ... < a N = 1` under sender
bias `b > 0` and probe strength `κ ≥ 0` satisfying interior boundary indifference for `absProbedSenderLoss`. -/
structure ProbedCSPartition (b κ : ℝ) (N : Nat) (a : Nat → ℝ) where
  hb : 0 < b
  hκ : 0 ≤ κ
  h0 : a 0 = 0
  hN : a N = 1
  hMono : ∀ i, i < N → a i < a (i + 1)
  hIndiff : ∀ i, i + 2 ≤ N →
    absProbedSenderLoss b κ (a (i + 1)) ((a i + a (i + 1)) / 2) =
    absProbedSenderLoss b κ (a (i + 1)) ((a (i + 1) + a (i + 2)) / 2)

/-- **Exact Probed Indifference Recursion (`probed_cs_indifference_step`):**
At any interior boundary `a (i + 1)`, with left width `ΔL = a (i + 1) - a i > 0` and right width
`ΔR = a (i + 2) - a (i + 1) > 0`, exact indifference gives
`ΔR ^ 2 + 2 * (κ - 2 * b) * ΔR = ΔL ^ 2 + 2 * (κ + 2 * b) * ΔL`. -/
theorem probed_cs_indifference_step {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) {i : Nat} (hi : i + 2 ≤ N) :
    (a (i + 2) - a (i + 1)) ^ 2 + 2 * (κ - 2 * b) * (a (i + 2) - a (i + 1)) =
    (a (i + 1) - a i) ^ 2 + 2 * (κ + 2 * b) * (a (i + 1) - a i) := by
  have hi1 : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ i)) hi
  have hi2 : i + 1 < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi
  have hMonoL : a i < a (i + 1) := P.hMono i hi1
  have hMonoR : a (i + 1) < a (i + 2) := P.hMono (i + 1) hi2
  have hNeg : (a i + a (i + 1)) / 2 - a (i + 1) < 0 := by linarith
  have hPos : 0 < (a (i + 1) + a (i + 2)) / 2 - a (i + 1) := by linarith
  have hInd := P.hIndiff i hi
  unfold absProbedSenderLoss at hInd
  rw [abs_of_neg hNeg, abs_of_pos hPos] at hInd
  linarith

/-- **Sub-Threshold Step-Width Inflation (`probed_cs_step_gap_ge`):**
Whenever `κ < 2 * b`, each successive interval width grows by at least `4 * b - 2 * κ > 0`. -/
theorem probed_cs_step_gap_ge {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) {i : Nat} (hi : i + 2 ≤ N) :
    4 * b - 2 * κ ≤ (a (i + 2) - a (i + 1)) - (a (i + 1) - a i) := by
  set dL : ℝ := a (i + 1) - a i
  set dR : ℝ := a (i + 2) - a (i + 1)
  have hi1 : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ i)) hi
  have hi2 : i + 1 < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi
  have hdLPos : 0 < dL := sub_pos.mpr (P.hMono i hi1)
  have hdRPos : 0 < dR := sub_pos.mpr (P.hMono (i + 1) hi2)
  have hStep := probed_cs_indifference_step P hi
  change dR ^ 2 + 2 * (κ - 2 * b) * dR = dL ^ 2 + 2 * (κ + 2 * b) * dL at hStep
  have hFactor : (dR - (dL + (4 * b - 2 * κ))) * (dR + dL) = 4 * κ * dL := by
    calc
      (dR - (dL + (4 * b - 2 * κ))) * (dR + dL)
          = (dR ^ 2 + 2 * (κ - 2 * b) * dR) - (dL ^ 2 + 2 * (κ + 2 * b) * dL) + 4 * κ * dL := by
        ring
      _ = 4 * κ * dL := by rw [hStep]; ring
  have hSumPos : 0 < dR + dL := add_pos hdRPos hdLPos
  have hRhsNonneg : 0 ≤ 4 * κ * dL := by
    have h4 : 0 ≤ 4 * κ := mul_nonneg (by norm_num) P.hκ
    exact mul_nonneg h4 (le_of_lt hdLPos)
  have hDiffNonneg : 0 ≤ dR - (dL + (4 * b - 2 * κ)) := by
    by_contra hNeg
    have hNeg' : dR - (dL + (4 * b - 2 * κ)) < 0 := lt_of_not_ge hNeg
    have hProdNeg : (dR - (dL + (4 * b - 2 * κ))) * (dR + dL) < 0 :=
      mul_neg_of_neg_of_pos hNeg' hSumPos
    linarith
  linarith

theorem probed_cs_step_diff_ge {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) :
    ∀ i : Nat, i + 1 ≤ N → a 1 + (4 * b - 2 * κ) * (i : ℝ) ≤ a (i + 1) - a i
  | 0, _ => by
    rw [P.h0]
    simp
  | i + 1, hi => by
    have hiPrev : i + 1 ≤ N := Nat.le_trans (Nat.le_succ (i + 1)) hi
    have hPrev := probed_cs_step_diff_ge P hκLt i hiPrev
    have hGap := probed_cs_step_gap_ge P hi
    push_cast
    linarith

theorem probed_cs_boundary_lower_bound {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) :
    ∀ k : Nat, k ≤ N →
      (k : ℝ) * a 1 + (2 * b - κ) * (k : ℝ) * ((k : ℝ) - 1) ≤ a k
  | 0, _ => by
    rw [P.h0]
    simp
  | k + 1, hk => by
    have hkPrev : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
    have hPrev := probed_cs_boundary_lower_bound P hκLt k hkPrev
    have hDiff := probed_cs_step_diff_ge P hκLt k hk
    push_cast
    linarith

/-- **Sub-Threshold Finite Resolution Ceiling (`probed_below_two_bias_caps_resolution`):**
Whenever `κ < 2 * b`, EVERY `N`-interval probed equilibrium (`1 ≤ N`) satisfies
`(2 * b - κ) * N * (N - 1) < 1`. In particular, probing below `2 * b` caps resolution strictly
below the full partition count even when it breaks total babbling. -/
theorem probed_below_two_bias_caps_resolution {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) (hN : 1 ≤ N) :
    (2 * b - κ) * (N : ℝ) * ((N : ℝ) - 1) < 1 := by
  have hBnd := probed_cs_boundary_lower_bound P hκLt N (le_refl N)
  rw [P.hN] at hBnd
  have hA1Pos : 0 < a 1 := by
    have h0lt := P.hMono 0 hN
    rwa [P.h0] at h0lt
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMulPos : 0 < (N : ℝ) * a 1 := mul_pos hNPos hA1Pos
  linarith

/-- Concrete `MC3` (`P-C3`) impossibility proof: at `b = 7 / 20 = 0.35`, `κ = 1 / 4 = 0.25`,
`(2 * b - κ) = 9 / 20`, so NO `ProbedCSPartition` with `3 ≤ N` exists (exact ceiling `N ≤ 2`). -/
theorem probed_mc3_point_caps_at_two {N : Nat} {a : Nat → ℝ}
    (hN : 3 ≤ N) (P : ProbedCSPartition ((7 : ℝ) / 20) ((1 : ℝ) / 4) N a) : False := by
  have hCeil := probed_below_two_bias_caps_resolution P (by norm_num) (Nat.le_trans (by decide) hN)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (2 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hProd : (27 : ℝ) / 10 ≤ ((2 * ((7 : ℝ) / 20) - (1 : ℝ) / 4) * (N : ℝ) * ((N : ℝ) - 1)) := by
    nlinarith
  linarith

/-- **Regime 1: Complete Babbling Collapse (`probed_collapse_below_escape_threshold`):**
Whenever `κ ≤ 2 * b - 1 / 2`, NO informative (`2 ≤ N`) `ProbedCSPartition` exists: only babbling
(`N = 1`) survives. -/
theorem probed_collapse_below_escape_threshold {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (hCollapse : κ ≤ 2 * b - (1 : ℝ) / 2) (hN : 2 ≤ N) (P : ProbedCSPartition b κ N a) : False := by
  have hκLt : κ < 2 * b := by linarith
  have hCeil := probed_below_two_bias_caps_resolution P hκLt (Nat.le_trans (by decide) hN)
  have hHalf : (1 : ℝ) / 2 ≤ 2 * b - κ := by linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have h1 : (1 : ℝ) ≤ (2 * b - κ) * (N : ℝ) := by nlinarith
  have hProd : 1 ≤ (2 * b - κ) * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  linarith

/-- Explicit closed-form 2-interval boundary for probed Crawford–Sobel equilibria:
`a₁ = 1 / 2 - 2 * b / (1 + 2 * κ)`. -/
noncomputable def probedTwoIntervalBoundary (b κ : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)
  | _ => 1

/-- **Regime 2: Exact Closed-Form 2-Interval Equilibrium (`probed_two_interval_exact_equilibrium`):**
Whenever `0 < b`, `0 ≤ κ`, and `2 * b - 1 / 2 < κ`, `probedTwoIntervalBoundary b κ` is a valid
`ProbedCSPartition b κ 2`, yields strictly smaller MSE than babbling (`1 / 12`), and at
`(b, κ) = (0.35, 0.25)` equals `a₁ = 1 / 30` with uniform MSE `271 / 3600 ≈ 0.075278`. -/
theorem probed_two_interval_exact_equilibrium {b κ : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hEscape : 2 * b - (1 : ℝ) / 2 < κ) :
    Nonempty (ProbedCSPartition b κ 2 (probedTwoIntervalBoundary b κ)) ∧
    ((probedTwoIntervalBoundary b κ 1) ^ 3 + (1 - probedTwoIntervalBoundary b κ 1) ^ 3) / 12 < (1 : ℝ) / 12 := by
  have hDenPos : 0 < 1 + 2 * κ := by linarith
  have hDenNe : 1 + 2 * κ ≠ 0 := ne_of_gt hDenPos
  have hA1Pos : 0 < (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) := by
    have hNum : 0 < (1 + 2 * κ) - 4 * b := by linarith
    have hId : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) = ((1 + 2 * κ) - 4 * b) / (2 * (1 + 2 * κ)) := by
      field_simp
      ring
    rw [hId]
    exact div_pos hNum (by linarith)
  have hA1LtHalf : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) < (1 : ℝ) / 2 := by
    have hDivPos : 0 < 2 * b / (1 + 2 * κ) := div_pos (by linarith) hDenPos
    linarith
  have hA1LtOne : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) < 1 := by linarith
  refine ⟨⟨⟨hb, hκ, rfl, rfl, ?_, ?_⟩⟩, ?_⟩
  · intro i hi
    match i with
    | 0 =>
      dsimp only [probedTwoIntervalBoundary]
      exact hA1Pos
    | 1 =>
      dsimp only [probedTwoIntervalBoundary]
      exact hA1LtOne
    | _ + 2 => exact absurd hi (by omega)
  · intro i hi
    match i with
    | 0 =>
      dsimp only [probedTwoIntervalBoundary, absProbedSenderLoss]
      have hNeg : (0 + ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ))) / 2 - ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) < 0 := by
        linarith
      have hPos : 0 < (((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) + 1) / 2 - ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) := by
        linarith
      rw [abs_of_neg hNeg, abs_of_pos hPos]
      field_simp
      ring
    | _ + 1 => exact absurd hi (by omega)
  · dsimp only [probedTwoIntervalBoundary]
    set a1 : ℝ := (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)
    have hGap : 0 < 1 - (a1 ^ 3 + (1 - a1) ^ 3) := by
      have hId : 1 - (a1 ^ 3 + (1 - a1) ^ 3) = 3 * a1 * (1 - a1) := by ring
      rw [hId]
      have h1m : 0 < 1 - a1 := sub_pos.mpr hA1LtOne
      positivity
    linarith

theorem probed_mc3_two_interval_numbers :
    probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1 = (1 : ℝ) / 30 ∧
    ((probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1) ^ 3 +
      (1 - probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1) ^ 3) / 12 = (271 : ℝ) / 3600 := by
  dsimp only [probedTwoIntervalBoundary]
  constructor <;> norm_num

/-- **Regime 3: Strict Global Truthfulness at `2 * b ≤ κ`
(`probed_strict_global_truthful_of_ge_two_bias`):**
Handling BOTH upward (`s < a`) and downward (`a < s`) deviations via the full absolute-value penalty
`κ * |a - s|`: whenever `0 ≤ b` and `2 * b ≤ κ`, truthful revelation `a = s` strictly dominates EVERY
deviation `a ≠ s` (`absProbedSenderLoss b κ s s < absProbedSenderLoss b κ s a`). -/
theorem probed_strict_global_truthful_of_ge_two_bias {b κ : ℝ}
    (hb : 0 ≤ b) (hThresh : 2 * b ≤ κ) :
    ∀ s a : ℝ, a ≠ s → absProbedSenderLoss b κ s s < absProbedSenderLoss b κ s a := by
  intro s a hNe
  unfold absProbedSenderLoss
  have hSelf : (s - (s + b)) ^ 2 + κ * |s - s| = b ^ 2 := by
    simp
  rw [hSelf]
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · have hNeg : a - s < 0 := sub_neg.mpr hLt
    have hdPos : 0 < s - a := sub_pos.mpr hLt
    rw [abs_of_neg hNeg]
    have hExp : (a - (s + b)) ^ 2 + κ * -(a - s) - b ^ 2 =
        (s - a) ^ 2 + (κ + 2 * b) * (s - a) := by ring
    have hNonneg : 0 ≤ (κ + 2 * b) * (s - a) := by linarith [mul_nonneg (by linarith : 0 ≤ κ + 2 * b) (le_of_lt hdPos)]
    have hSq : 0 < (s - a) ^ 2 := sq_pos_of_pos hdPos
    linarith
  · have hPos : 0 < a - s := sub_pos.mpr hGt
    rw [abs_of_pos hPos]
    have hExp : (a - (s + b)) ^ 2 + κ * (a - s) - b ^ 2 =
        (a - s) ^ 2 + (κ - 2 * b) * (a - s) := by ring
    have hNonneg : 0 ≤ (κ - 2 * b) * (a - s) := mul_nonneg (sub_nonneg.mpr hThresh) (le_of_lt hPos)
    have hSq : 0 < (a - s) ^ 2 := sq_pos_of_pos hPos
    linarith

/-- **Exact Necessary & Sufficient Probe Threshold (`probed_global_truthful_iff`):**
For `0 ≤ b` and `0 ≤ κ`, global truthfulness (`∀ s a, L_S(s, s) ≤ L_S(s, a)`) holds if and only if
`2 * b ≤ κ`. For any `κ < 2 * b`, deviation `a = b - κ / 2 > 0` at `s = 0` strictly beats truth. -/
theorem probed_global_truthful_iff {b κ : ℝ} (hb : 0 ≤ b) :
    (∀ s a : ℝ, absProbedSenderLoss b κ s s ≤ absProbedSenderLoss b κ s a) ↔ 2 * b ≤ κ := by
  refine ⟨fun hAll => ?_, fun hGe s a => ?_⟩
  · by_contra hLt
    have hκLt : κ < 2 * b := lt_of_not_ge hLt
    have hW := hAll 0 (b - κ / 2)
    unfold absProbedSenderLoss at hW
    have hPos : 0 < b - κ / 2 - 0 := by linarith
    rw [abs_of_pos hPos] at hW
    have hSelf : (0 - (0 + b)) ^ 2 + κ * |0 - 0| = b ^ 2 := by simp
    rw [hSelf] at hW
    have hDiff : ((b - κ / 2) - (0 + b)) ^ 2 + κ * (b - κ / 2 - 0) - b ^ 2 = -((b - κ / 2) ^ 2) := by
      ring
    have hSqPos : 0 < (b - κ / 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  · by_cases hEq : a = s
    · subst hEq; exact le_rfl
    · exact le_of_lt (probed_strict_global_truthful_of_ge_two_bias hb hGe s a hEq)

/-! ## Section 7: Discrete `G`-Point Uniform Grid Knife-Edge Theorem (Row MC4) -/

/-- Uniform midpoint grid state `s_i = (i + 1/2) / G` (`0 ≤ i < G`). -/
noncomputable def gridPoint (G i : Nat) : ℝ :=
  ((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ)

/-- Receiver posterior mean `k / (2G)` of the left prefix block `{0, ..., k - 1}`. -/
noncomputable def gridLeftMean (G k : Nat) : ℝ :=
  (k : ℝ) / (2 * (G : ℝ))

/-- Receiver posterior mean `(k + G) / (2G)` of the right suffix block `{k, ..., G - 1}`. -/
noncomputable def gridRightMean (G k : Nat) : ℝ :=
  ((k : ℝ) + (G : ℝ)) / (2 * (G : ℝ))

theorem grid_left_block_sum_eq {G : Nat} (hG : G ≠ 0) :
    ∀ k : Nat, (∑ i ∈ Finset.range k, gridPoint G i) = (k : ℝ) * gridLeftMean G k
  | 0 => by simp [gridLeftMean]
  | k + 1 => by
    have ih := grid_left_block_sum_eq hG k
    rw [Finset.sum_range_succ, ih]
    unfold gridPoint gridLeftMean
    have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG
    push_cast
    field_simp
    ring

theorem grid_right_block_sum_eq {G k : Nat} (hG : G ≠ 0) (hk : k ≤ G) :
    (∑ i ∈ Finset.Ico k G, gridPoint G i) = ((G : ℝ) - (k : ℝ)) * gridRightMean G k := by
  rw [Finset.sum_Ico_eq_sub _ hk, grid_left_block_sum_eq hG G, grid_left_block_sum_eq hG k]
  unfold gridLeftMean gridRightMean
  have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG
  field_simp
  ring

/-- **Discrete `G`-Point Uniform Grid Knife-Edge Theorem (`finite_grid_quarter_bias_knife_edge`):**
Explains `MC3` (`P-C2` at `G = 100, b = 0.25 -> active = 1.60` vs. `b = 0.35 -> 1.00`):
For ANY discrete `G`-point midpoint grid (`2 ≤ G`) partitioned at split `k` (`1 ≤ k < G`):
1. Sender at boundary point `s_{k-1}` weakly prefers the left cluster iff
   `b ≤ 1 / 4 - (k - 1) / (2 * G)`;
2. At `k = 1` and exact `b = 1 / 4`, point `s_0` is in an EXACT tie between `{0}` and `{1, ..., G-1}`
   while every `s_i` (`1 ≤ i < G`) strictly prefers the right cluster;
3. For ALL `1 / 4 < b` and EVERY non-trivial split `1 ≤ k < G`, `s_{k-1}` strictly defects rightward,
   forcing complete collapse of every discrete 2-cluster partition. -/
theorem finite_grid_quarter_bias_knife_edge {G : Nat} (hG : 2 ≤ G) :
    (∀ b : ℝ, ∀ k : Nat, 1 ≤ k → k < G →
      (senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k) ≤
        senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) ↔
       b ≤ (1 : ℝ) / 4 - ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ)))) ∧
    (senderQuadLoss ((1 : ℝ) / 4) (gridPoint G 0) (gridLeftMean G 1) =
        senderQuadLoss ((1 : ℝ) / 4) (gridPoint G 0) (gridRightMean G 1) ∧
      (∀ i : Nat, 1 ≤ i →
        senderQuadLoss ((1 : ℝ) / 4) (gridPoint G i) (gridRightMean G 1) <
          senderQuadLoss ((1 : ℝ) / 4) (gridPoint G i) (gridLeftMean G 1))) ∧
    (∀ b : ℝ, (1 : ℝ) / 4 < b → ∀ k : Nat, 1 ≤ k → k < G →
      senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) <
        senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k)) := by
  have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDiffId : ∀ b : ℝ, ∀ k : Nat, 1 ≤ k →
      senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k) -
        senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) =
      b - ((1 : ℝ) / 4 - ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ))) := by
    intro b k hk
    unfold senderQuadLoss gridPoint gridLeftMean gridRightMean
    have hCast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [hCast]
    field_simp
    ring
  refine ⟨fun b k hk _ => ?_, ⟨?_, fun i hi => ?_⟩, fun b hb k hk hkG => ?_⟩
  · have hEq := hDiffId b k hk
    constructor <;> intro h <;> linarith
  · have hEq := hDiffId ((1 : ℝ) / 4) 1 (le_refl 1)
    have hK0 : gridPoint G (1 - 1) = gridPoint G 0 := rfl
    have hZ : ((1 - 1 : Nat) : ℝ) = 0 := by norm_num
    rw [hK0, hZ, zero_div] at hEq
    linarith
  · unfold senderQuadLoss gridPoint gridLeftMean gridRightMean
    have hGPos : (0 : ℝ) < (G : ℝ) := by positivity
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hGap :
        (((1 : ℝ) / (2 * (G : ℝ)) - (((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ) + (1 : ℝ) / 4)) ^ 2) -
        (((1 + (G : ℝ)) / (2 * (G : ℝ)) - (((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ) + (1 : ℝ) / 4)) ^ 2) =
        (i : ℝ) / (G : ℝ) := by
      field_simp
      ring
    have hPos : 0 < (i : ℝ) / (G : ℝ) := div_pos (by linarith) hGPos
    push_cast at *
    linarith
  · have hEq := hDiffId b k hk
    have hNonneg : 0 ≤ ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ)) := by positivity
    linarith

end MultiLevelCodes.Dynamics
