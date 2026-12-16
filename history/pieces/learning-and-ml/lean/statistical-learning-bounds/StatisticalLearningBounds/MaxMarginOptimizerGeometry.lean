import StatisticalLearningBounds.ImplicitBias
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-!
# Exponential Loss Max-Margin Implicit Bias & GD vs. SignGD Optimizer Geometry (`StatisticalLearningBounds.MaxMarginOptimizerGeometry`)

Extends `StatisticalLearningBounds.ImplicitBias` from least-squares minimum-norm interpolation
to linearly separable classification under exponential loss:

## Main Results

1. **Exponential Loss Positivity & Norm Divergence (`exp_loss_pos`, `exp_loss_vanishing_forces_norm_unbounded`):**
   - For `1 ≤ m`, `expLoss x y w = ∑ i : Fin m, Real.exp (-(y i) * eucDot (x i) w) > 0`.
   - Any trajectory with `expLoss x y (w t) → 0` forces `eucNorm (w t) → +∞` via Cauchy–Schwarz.

2. **Exact Dual-Norm Descent & Directional Margin Floor:**
   - Defines `lInfNorm`, `margin`, `l2NormalizedMargin`, and `lInfNormalizedMargin`.
   - `exp_loss_margin_log_bounds` & `exp_loss_log_margin_ratio_tendsto_one`:
     `-Real.log (expLoss x y w) ≤ margin x y w ≤ Real.log m - Real.log (expLoss x y w)`,
     forcing `margin x y (w t) → +∞` and `margin x y (w t) / (-Real.log (expLoss x y (w t))) → 1`
     whenever `expLoss x y (w t) → 0`.
   - `exp_loss_directional_margin_lower_bound`: under directional convergence
     `((eucNorm (w t))⁻¹ • w t) → u` with positive margin `0 < γ ≤ margin x y u`, the
     normalized margin converges to `margin x y u ≥ γ`.
   - `expLoss_hasFDerivAt`, `gd_exp_loss_grad_dot_margin_pos`, & `signgd_exp_loss_descent_l1`:
     establishes the exact Fréchet derivative of `expLoss`, proves the `ℓ₂` margin lower bound
     `eucDot (-expLossGrad x y w) u ≥ γ * expLoss x y w` (`≤ eucNorm (expLossGrad x y w)`), and
     proves that SignGD (`-signVec (expLossGrad x y w)`) achieves the exact `ℓ_∞`-dual steepest
     descent rate `l1Norm (expLossGrad x y w)` (`∈ [eucNorm g, √d * eucNorm g]`).

3. **Closed-Form Concrete 2D Max-`ℓ₂` vs. Max-`ℓ_∞` Margin & Optimizer Geometry Separation:**
   - On `witnessX2D = ![ ![1, 3], ![2, 0] ]`, `witnessY2D = ![1, 1]`:
     - `exact_l2_max_margin`: `witnessUL2 = ![3 / √10, 1 / √10]` is the unique `ℓ₂` max-margin
       unit vector with exact margin `6 / √10` (dual KKT weights `(1/5, 4/5)`).
     - `exact_lInf_max_margin`: `witnessULInf = ![1, 1]` attains the exact `ℓ_∞` max-margin `2`.
     - `gd_vs_signgd_max_margin_strict_separation`: `witnessUL2` and `witnessULInf` are strictly
       non-collinear, `witnessULInf` is strictly suboptimal in `ℓ₂`-normalized margin
       (`√2 < 6 / √10`), they assign opposite signs on `witnessTestX2D = ![-1, 2], witnessTestY2D = 1`
       (`-1 / √10 < 0` vs. `+1 > 0`), and closed-form SignGD from `0` follows the ray `((t : ℝ) * η) • ![1, 1]`
       with `expLoss → 0` while remaining permanently separated from `witnessUL2`.
-/

namespace StatisticalLearningBounds.MaxMarginOptimizerGeometry

open PassThrough StatisticalLearningBounds.ImplicitBias
open scoped BigOperators Topology
open Classical

/-! ## 1. Exponential Loss Positivity & Norm Divergence -/

/-- Empirical exponential loss `∑ i : Fin m, exp (-(y i) * ⟨x i, w⟩)`. -/
noncomputable def expLoss {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, Real.exp (-(y i) * eucDot (x i) w)

/-- For any nonempty dataset (`1 ≤ m`), the exponential loss is strictly positive everywhere. -/
theorem exp_loss_pos {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : 0 < expLoss x y w := by
  unfold expLoss
  refine Finset.sum_pos (fun i _ => Real.exp_pos _) ?_
  exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- **Norm Divergence Under Vanishing Exponential Loss (`exp_loss_vanishing_forces_norm_unbounded`):**
For `1 ≤ m`, any parameter trajectory satisfying `expLoss x y (w t) → 0` must have unbounded
Euclidean norm `eucNorm (w t) → +∞`. -/
theorem exp_loss_vanishing_forces_norm_unbounded {m d : ℕ} (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w : ℕ → Fin d → ℝ)
    (hTend : Filter.Tendsto (fun t => expLoss x y (w t)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => eucNorm (w t)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let i0 : Fin m := ⟨0, hm⟩
  let c : ℝ := |y i0| * eucNorm (x i0)
  let M' : ℝ := max M 0
  let eps : ℝ := Real.exp (-(c * M'))
  have hcNonneg : 0 ≤ c := mul_nonneg (abs_nonneg _) (eucNorm_nonneg _)
  have hEpsPos : 0 < eps := Real.exp_pos _
  have hEv : ∀ᶠ t in Filter.atTop, expLoss x y (w t) < eps :=
    hTend.eventually (gt_mem_nhds hEpsPos)
  refine hEv.mono fun t ht => ?_
  have hSingleLe : Real.exp (-(y i0) * eucDot (x i0) (w t)) ≤ expLoss x y (w t) :=
    Finset.single_le_sum (f := fun i : Fin m => Real.exp (-(y i) * eucDot (x i) (w t)))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hExpLt : Real.exp (-(y i0) * eucDot (x i0) (w t)) < Real.exp (-(c * M')) :=
    lt_of_le_of_lt hSingleLe ht
  have hArgLt : -(y i0) * eucDot (x i0) (w t) < -(c * M') := Real.exp_lt_exp.mp hExpLt
  have hCS : y i0 * eucDot (x i0) (w t) ≤ c * eucNorm (w t) := by
    calc y i0 * eucDot (x i0) (w t)
        ≤ |y i0 * eucDot (x i0) (w t)| := le_abs_self _
      _ = |y i0| * |eucDot (x i0) (w t)| := abs_mul _ _
      _ ≤ |y i0| * (eucNorm (x i0) * eucNorm (w t)) :=
          mul_le_mul_of_nonneg_left (abs_eucDot_le_mul_eucNorm _ _) (abs_nonneg _)
      _ = c * eucNorm (w t) := by dsimp only [c]; ring
  have hMul : c * M' < c * eucNorm (w t) := by linarith
  exact le_trans (le_max_left M 0) (lt_of_mul_lt_mul_left hMul hcNonneg).le

/-! ## 2. Dual Norms, Margins, Log-Loss Bounds, & Exact GD / SignGD Rates -/

/-- Coordinatewise `ℓ_∞` norm `max_i |w i|` on `Fin d → ℝ` (returning `0` when `d = 0`). -/
noncomputable def lInfNorm {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i => |w i|)
  else 0

theorem lInfNorm_nonneg {d : ℕ} (w : Fin d → ℝ) : 0 ≤ lInfNorm w := by
  unfold lInfNorm
  split_ifs with h
  · exact le_trans (abs_nonneg (w ⟨0, h⟩))
      (Finset.le_sup' (fun i : Fin d => |w i|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

theorem abs_le_lInfNorm {d : ℕ} (w : Fin d → ℝ) (i : Fin d) : |w i| ≤ lInfNorm w := by
  have hPos : 0 < d := Fin.pos i
  unfold lInfNorm
  rw [dif_pos hPos]
  exact Finset.le_sup' (fun j : Fin d => |w j|) (Finset.mem_univ i)

theorem lInfNorm_le_iff {d : ℕ} (w : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    lInfNorm w ≤ B ↔ ∀ i : Fin d, |w i| ≤ B := by
  unfold lInfNorm
  split_ifs with h
  · constructor
    · intro hSup i
      exact le_trans (Finset.le_sup' (fun j : Fin d => |w j|) (Finset.mem_univ i)) hSup
    · intro hAll
      exact Finset.sup'_le _ _ fun i _ => hAll i
  · constructor
    · intro _ i
      exact absurd (Fin.pos i) h
    · intro _
      exact hB

theorem lInfNorm_fin2 (w : Fin 2 → ℝ) : lInfNorm w = max |w 0| |w 1| := by
  apply le_antisymm
  · rw [lInfNorm_le_iff w (le_max_of_le_left (abs_nonneg (w 0)))]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (abs_le_lInfNorm w 0) (abs_le_lInfNorm w 1)

/-- Signed sample margin `min_{i : Fin m} y i * ⟨x i, w⟩` (returning `0` when `m = 0`). -/
noncomputable def margin {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  if hm : 1 ≤ m then
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => y i * eucDot (x i) w)
  else 0

theorem margin_le {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) (i : Fin m) : margin x y w ≤ y i * eucDot (x i) w := by
  unfold margin
  rw [dif_pos hm]
  exact Finset.inf'_le (fun j : Fin m => y j * eucDot (x j) w) (Finset.mem_univ i)

theorem le_margin_iff {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) (γ : ℝ) : γ ≤ margin x y w ↔ ∀ i : Fin m, γ ≤ y i * eucDot (x i) w := by
  unfold margin
  rw [dif_pos hm]
  rw [Finset.le_inf'_iff]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

theorem exists_eq_margin {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : ∃ i : Fin m, margin x y w = y i * eucDot (x i) w := by
  unfold margin
  rw [dif_pos hm]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m => y j * eucDot (x j) w)
  exact ⟨i, hi⟩

theorem margin_fin2 {d : ℕ} (x : Fin 2 → Fin d → ℝ) (y : Fin 2 → ℝ) (w : Fin d → ℝ) :
    margin x y w = min (y 0 * eucDot (x 0) w) (y 1 * eucDot (x 1) w) := by
  apply le_antisymm
  · exact le_min (margin_le (by omega) x y w 0) (margin_le (by omega) x y w 1)
  · rw [le_margin_iff (by omega)]
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem margin_smul_of_nonneg {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (w : Fin d → ℝ) : margin x y (c • w) = c * margin x y w := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_margin hm x y w
    have hLe := margin_le hm x y (c • w) i
    rw [eucDot_smul_right, mul_left_comm] at hLe
    rw [← hi] at hLe
    exact hLe
  · rw [le_margin_iff hm]
    intro i
    rw [eucDot_smul_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (margin_le hm x y w i) hc

theorem margin_continuous {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) :
    Continuous (fun w : Fin d → ℝ => margin x y w) := by
  have hEq : (fun w : Fin d → ℝ => margin x y w) =
      fun w => Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => y i * eucDot (x i) w) := by
    funext w
    unfold margin
    rw [dif_pos hm]
  rw [hEq]
  refine Continuous.finset_inf'_apply ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ => ?_
  refine continuous_const.mul ?_
  unfold eucDot
  exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

/-- `ℓ₂`-normalized margin `margin x y w / eucNorm w`. -/
noncomputable def l2NormalizedMargin {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  margin x y w / eucNorm w

/-- `ℓ_∞`-normalized margin `margin x y w / lInfNorm w`. -/
noncomputable def lInfNormalizedMargin {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  margin x y w / lInfNorm w

/-- Exact sandwich relating exponential loss and margin:
`-Real.log (expLoss x y w) ≤ margin x y w ≤ Real.log m - Real.log (expLoss x y w)`. -/
theorem exp_loss_margin_log_bounds {m d : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin d → ℝ)
    (y : Fin m → ℝ) (w : Fin d → ℝ) :
    -Real.log (expLoss x y w) ≤ margin x y w ∧
      margin x y w ≤ Real.log (m : ℝ) - Real.log (expLoss x y w) := by
  have hLossPos : 0 < expLoss x y w := exp_loss_pos hm x y w
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  obtain ⟨i0, hi0⟩ := exists_eq_margin hm x y w
  have hLowerExp : Real.exp (-margin x y w) ≤ expLoss x y w := by
    have hEq : Real.exp (-margin x y w) = Real.exp (-(y i0) * eucDot (x i0) w) := by
      congr 1
      linarith
    rw [hEq]
    exact Finset.single_le_sum (f := fun i : Fin m => Real.exp (-(y i) * eucDot (x i) w))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hUpperExp : expLoss x y w ≤ (m : ℝ) * Real.exp (-margin x y w) := by
    unfold expLoss
    calc ∑ i : Fin m, Real.exp (-(y i) * eucDot (x i) w)
        ≤ ∑ _i : Fin m, Real.exp (-margin x y w) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.exp_le_exp]
          have hMi := margin_le hm x y w i
          linarith
      _ = (m : ℝ) * Real.exp (-margin x y w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLogLower : -margin x y w ≤ Real.log (expLoss x y w) := by
    have h := (Real.log_le_log_iff (Real.exp_pos (-margin x y w)) hLossPos).mpr hLowerExp
    rwa [Real.log_exp] at h
  have hLogUpper : Real.log (expLoss x y w) ≤ Real.log (m : ℝ) - margin x y w := by
    have hMulPos : 0 < (m : ℝ) * Real.exp (-margin x y w) := mul_pos hmPos (Real.exp_pos _)
    have h := (Real.log_le_log_iff hLossPos hMulPos).mpr hUpperExp
    rw [Real.log_mul hmPos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Any trajectory with `expLoss x y (w t) → 0` drives `margin x y (w t) → +∞` and satisfies
the Soudry-style log-loss margin ratio `margin x y (w t) / (-Real.log (expLoss x y (w t))) → 1`. -/
theorem exp_loss_log_margin_ratio_tendsto_one {m d : ℕ} (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w : ℕ → Fin d → ℝ)
    (hTend : Filter.Tendsto (fun t => expLoss x y (w t)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => margin x y (w t)) Filter.atTop Filter.atTop ∧
      (∀ᶠ t in Filter.atTop, 0 < margin x y (w t)) ∧
      Filter.Tendsto (fun t => margin x y (w t) / (-Real.log (expLoss x y (w t))))
        Filter.atTop (nhds 1) := by
  have hTendGT : Filter.Tendsto (fun t => expLoss x y (w t)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTend
      (Filter.Eventually.of_forall fun t => exp_loss_pos hm x y (w t))
  have hLogBot : Filter.Tendsto (fun t => Real.log (expLoss x y (w t))) Filter.atTop Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hTendGT
  have hNegLogTop : Filter.Tendsto (fun t => -Real.log (expLoss x y (w t))) Filter.atTop Filter.atTop :=
    Filter.tendsto_neg_atTop_iff.mpr hLogBot
  have hMarginTop : Filter.Tendsto (fun t => margin x y (w t)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t => (exp_loss_margin_log_bounds hm x y (w t)).1) hNegLogTop
  have hMarginPosEv : ∀ᶠ t in Filter.atTop, 0 < margin x y (w t) :=
    hMarginTop.eventually (Filter.eventually_gt_atTop 0)
  have hNegLogPosEv : ∀ᶠ t in Filter.atTop, 0 < -Real.log (expLoss x y (w t)) :=
    hNegLogTop.eventually (Filter.eventually_gt_atTop 0)
  have hLowerEv : ∀ᶠ t in Filter.atTop,
      (1 : ℝ) ≤ margin x y (w t) / (-Real.log (expLoss x y (w t))) := by
    refine hNegLogPosEv.mono fun t ht => ?_
    exact (one_le_div ht).mpr (exp_loss_margin_log_bounds hm x y (w t)).1
  have hUpperEv : ∀ᶠ t in Filter.atTop,
      margin x y (w t) / (-Real.log (expLoss x y (w t))) ≤
        1 + Real.log (m : ℝ) * (-Real.log (expLoss x y (w t)))⁻¹ := by
    refine hNegLogPosEv.mono fun t ht => ?_
    have hBnd := (exp_loss_margin_log_bounds hm x y (w t)).2
    have hDiv := div_le_div_of_nonneg_right hBnd ht.le
    have hEq : (Real.log (m : ℝ) - Real.log (expLoss x y (w t))) / (-Real.log (expLoss x y (w t))) =
        1 + Real.log (m : ℝ) * (-Real.log (expLoss x y (w t)))⁻¹ := by
      have hne : -Real.log (expLoss x y (w t)) ≠ 0 := ht.ne'
      rw [sub_eq_add_neg, add_div, div_self hne, div_eq_mul_inv, add_comm]
    rw [hEq] at hDiv
    exact hDiv
  have hUpperTend :
      Filter.Tendsto (fun t => 1 + Real.log (m : ℝ) * (-Real.log (expLoss x y (w t)))⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (hNegLogTop.inv_tendsto_atTop.const_mul (Real.log (m : ℝ)))
  have hRatioTend :
      Filter.Tendsto (fun t => margin x y (w t) / (-Real.log (expLoss x y (w t))))
        Filter.atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hLowerEv hUpperEv
  exact ⟨hMarginTop, hMarginPosEv, hRatioTend⟩

/-- **Directional Margin Floor (`exp_loss_directional_margin_lower_bound`):**
If `1 ≤ m`, `expLoss x y (w t) → 0`, and the normalized direction `(eucNorm (w t))⁻¹ • w t → u`
with positive margin `0 < γ ≤ margin x y u`, then eventually `0 < margin x y (w t)`,
`margin x y (w t) / (-Real.log (expLoss x y (w t))) → 1`, `l2NormalizedMargin x y (w t) → margin x y u`,
and every `δ < γ` is eventually exceeded by `l2NormalizedMargin x y (w t)`. -/
theorem exp_loss_directional_margin_lower_bound {m d : ℕ} (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    {γ : ℝ} (hGammaPos : 0 < γ) (hMarginU : γ ≤ margin x y u)
    (hTend : Filter.Tendsto (fun t => expLoss x y (w t)) Filter.atTop (nhds 0))
    (hDir : Filter.Tendsto (fun t => (eucNorm (w t))⁻¹ • w t) Filter.atTop (nhds u)) :
    (∀ᶠ t in Filter.atTop, 0 < margin x y (w t)) ∧
      Filter.Tendsto (fun t => margin x y (w t) / (-Real.log (expLoss x y (w t))))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun t => l2NormalizedMargin x y (w t)) Filter.atTop (nhds (margin x y u)) ∧
      (∀ᶠ t in Filter.atTop, 0 < l2NormalizedMargin x y (w t)) ∧
      (∀ δ : ℝ, δ < γ → ∀ᶠ t in Filter.atTop, δ < l2NormalizedMargin x y (w t)) := by
  have hLogRatio := exp_loss_log_margin_ratio_tendsto_one hm x y w hTend
  have hNormTop : Filter.Tendsto (fun t => eucNorm (w t)) Filter.atTop Filter.atTop :=
    exp_loss_vanishing_forces_norm_unbounded hm x y w hTend
  have hNormPosEv : ∀ᶠ t in Filter.atTop, 0 < eucNorm (w t) :=
    hNormTop.eventually (Filter.eventually_gt_atTop 0)
  have hDirMarginTend :
      Filter.Tendsto (fun t => margin x y ((eucNorm (w t))⁻¹ • w t))
        Filter.atTop (nhds (margin x y u)) :=
    (margin_continuous hm x y).continuousAt.tendsto.comp hDir
  have hL2MarginTend :
      Filter.Tendsto (fun t => l2NormalizedMargin x y (w t)) Filter.atTop (nhds (margin x y u)) := by
    refine Filter.Tendsto.congr' ?_ hDirMarginTend
    refine hNormPosEv.mono fun t ht => ?_
    dsimp only
    unfold l2NormalizedMargin
    rw [margin_smul_of_nonneg hm x y (inv_pos.mpr ht).le (w t), div_eq_inv_mul]
  have hFloor : ∀ δ : ℝ, δ < γ → ∀ᶠ t in Filter.atTop, δ < l2NormalizedMargin x y (w t) := by
    intro δ hδ
    have hDeltaLt : δ < margin x y u := lt_of_lt_of_le hδ hMarginU
    exact hL2MarginTend.eventually (lt_mem_nhds hDeltaLt)
  exact ⟨hLogRatio.2.1, hLogRatio.2.2, hL2MarginTend, hFloor 0 hGammaPos, hFloor⟩

/-- Exact gradient vector of `expLoss x y` at `w`:
`∇ expLoss(w) = ∑ i : Fin m, (-(y i) * exp (-(y i) * ⟨x i, w⟩)) • x i`. -/
noncomputable def expLossGrad {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  ∑ i : Fin m, (-(y i) * Real.exp (-(y i) * eucDot (x i) w)) • x i

/-- Continuous linear functional `v ↦ eucDot u v` on `Fin d → ℝ`. -/
noncomputable def eucDotCLM {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun := fun v => eucDot u v
  map_add' := eucDot_add_right u
  map_smul' := fun c v => by simp [eucDot_smul_right]
  cont := by
    unfold eucDot
    exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

/-- Exact Fréchet derivative certificate for `expLoss x y` with gradient `expLossGrad x y w`. -/
theorem expLoss_hasFDerivAt {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) :
    HasFDerivAt (fun v => expLoss x y v) (eucDotCLM (expLossGrad x y w)) w := by
  have hTerms : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun v => Real.exp (-(y i) * eucDot (x i) v))
        (Real.exp (-(y i) * eucDot (x i) w) • ((-(y i)) • eucDotCLM (x i))) w := by
    intro i _
    have hLin : HasFDerivAt (fun v => -(y i) * eucDot (x i) v) ((-(y i)) • eucDotCLM (x i)) w := by
      have hFun : (fun v => -(y i) * eucDot (x i) v) = ⇑((-(y i)) • eucDotCLM (x i)) := by
        funext v
        simp [eucDotCLM, smul_eq_mul]
      rw [hFun]
      exact ((-(y i)) • eucDotCLM (x i)).hasFDerivAt
    exact hLin.exp
  have hSum := HasFDerivAt.fun_sum hTerms
  have hEqCLM :
      (∑ i : Fin m, Real.exp (-(y i) * eucDot (x i) w) • ((-(y i)) • eucDotCLM (x i))) =
        eucDotCLM (expLossGrad x y w) := by
    ext h
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      eucDotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    unfold expLossGrad eucDot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : Fin m, Real.exp (-(y i) * ∑ j : Fin d, x i j * w j) *
            (-(y i) * ∑ j : Fin d, x i j * h j)
        = ∑ i : Fin m, ∑ j : Fin d,
            (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * x i j * h j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j : Fin d, ∑ i : Fin m,
            (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * x i j * h j :=
          Finset.sum_comm
      _ = ∑ j : Fin d,
            (∑ i : Fin m, (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * x i j) *
              h j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
  rw [hEqCLM] at hSum
  exact hSum

/-- Coordinatewise sign vector `sgn(g j) ∈ {-1, 0, 1}`. -/
noncomputable def signVec {d : ℕ} (g : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if 0 < g j then 1 else if g j < 0 then -1 else 0

/-- One step of SignGD (`w - η • signVec (expLossGrad x y w)`). -/
noncomputable def signgdStep {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  w - η • signVec (expLossGrad x y w)

/-- Iterated SignGD trajectory on exponential loss starting from `w₀`. -/
noncomputable def signgdIter {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (w₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w₀
  | t + 1 => signgdStep x y η (signgdIter x y η w₀ t)

theorem eucDot_neg_expLossGrad {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w u : Fin d → ℝ) :
    eucDot (-expLossGrad x y w) u =
      ∑ i : Fin m, Real.exp (-(y i) * eucDot (x i) w) * (y i * eucDot (x i) u) := by
  rw [eucDot_neg_left]
  unfold expLossGrad eucDot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc -(∑ j : Fin d, (∑ i : Fin m, (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * x i j) * u j)
      = -(∑ j : Fin d, ∑ i : Fin m,
          (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * (x i j * u j)) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = -(∑ i : Fin m, ∑ j : Fin d,
          (-(y i) * Real.exp (-(y i) * ∑ k : Fin d, x i k * w k)) * (x i j * u j)) := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m,
          Real.exp (-(y i) * ∑ k : Fin d, x i k * w k) * (y i * ∑ j : Fin d, x i j * u j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        ring

/-- **`ℓ₂` Dual Steepest-Descent Margin Bound (`gd_exp_loss_grad_dot_margin_pos`):**
Whenever unit direction `u` (`eucNorm u = 1`) separates the data with margin `0 < γ ≤ margin x y u`,
the negative exponential-loss gradient satisfies `⟨-∇expLoss x y w, u⟩ ≥ γ * expLoss x y w`,
so `eucNorm (expLossGrad x y w) ≥ γ * expLoss x y w > 0`. -/
theorem gd_exp_loss_grad_dot_margin_pos {m d : ℕ} (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (w u : Fin d → ℝ)
    {γ : ℝ} (hu : eucNorm u = 1) (hGammaPos : 0 < γ) (hMarginU : γ ≤ margin x y u) :
    γ * expLoss x y w ≤ eucDot (-expLossGrad x y w) u ∧
      γ * expLoss x y w ≤ eucNorm (expLossGrad x y w) ∧
      0 < eucNorm (expLossGrad x y w) := by
  have hDotGe : γ * expLoss x y w ≤ eucDot (-expLossGrad x y w) u := by
    rw [eucDot_neg_expLossGrad]
    unfold expLoss
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : γ ≤ y i * eucDot (x i) u := le_trans hMarginU (margin_le hm x y u i)
    have hExpNN : 0 ≤ Real.exp (-(y i) * eucDot (x i) w) := (Real.exp_pos _).le
    calc γ * Real.exp (-(y i) * eucDot (x i) w)
        = Real.exp (-(y i) * eucDot (x i) w) * γ := mul_comm _ _
      _ ≤ Real.exp (-(y i) * eucDot (x i) w) * (y i * eucDot (x i) u) :=
          mul_le_mul_of_nonneg_left hi hExpNN
  have hNormGe : γ * expLoss x y w ≤ eucNorm (expLossGrad x y w) := by
    have hCS : eucDot (-expLossGrad x y w) u ≤ eucNorm (-expLossGrad x y w) * eucNorm u :=
      eucDot_le_mul_eucNorm _ _
    rw [eucNorm_neg, hu, mul_one] at hCS
    exact le_trans hDotGe hCS
  have hLossPos : 0 < expLoss x y w := exp_loss_pos hm x y w
  have hGradPos : 0 < eucNorm (expLossGrad x y w) :=
    lt_of_lt_of_le (mul_pos hGammaPos hLossPos) hNormGe
  exact ⟨hDotGe, hNormGe, hGradPos⟩

theorem l1Norm_nonneg {d : ℕ} (g : Fin d → ℝ) : 0 ≤ l1Norm g :=
  Finset.sum_nonneg fun j _ => abs_nonneg (g j)

theorem eucNorm_le_l1Norm {d : ℕ} (g : Fin d → ℝ) : eucNorm g ≤ l1Norm g := by
  have hSq : eucSqNorm g ≤ (l1Norm g) ^ 2 := by
    have hSum := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => |g j|) (fun j _ => abs_nonneg (g j))
    have hEq : (∑ j : Fin d, |g j| ^ 2) = eucSqNorm g := by
      unfold eucSqNorm eucDot
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq_abs, sq]
    rwa [hEq] at hSum
  unfold eucNorm
  calc Real.sqrt (eucSqNorm g)
      ≤ Real.sqrt ((l1Norm g) ^ 2) := Real.sqrt_le_sqrt hSq
    _ = l1Norm g := Real.sqrt_sq (l1Norm_nonneg g)

theorem l1Norm_le_sqrt_mul_eucNorm {d : ℕ} (g : Fin d → ℝ) :
    l1Norm g ≤ Real.sqrt (d : ℝ) * eucNorm g := by
  let ones : Fin d → ℝ := fun _ => 1
  let absG : Fin d → ℝ := fun j => |g j|
  have hDotEq : eucDot ones absG = l1Norm g := by
    unfold eucDot l1Norm
    simp [ones, absG]
  have hOnesNorm : eucNorm ones = Real.sqrt (d : ℝ) := by
    unfold eucNorm eucSqNorm eucDot
    simp [ones, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hAbsNorm : eucNorm absG = eucNorm g := by
    unfold eucNorm eucSqNorm eucDot
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [absG]
    rw [← sq, ← sq, sq_abs]
  have hCS := eucDot_le_mul_eucNorm ones absG
  rw [hDotEq, hOnesNorm, hAbsNorm] at hCS
  exact hCS

/-- **`ℓ_∞` SignGD Steepest-Descent Rate (`signgd_exp_loss_descent_l1`):**
For `g = expLossGrad x y w`, the SignGD descent step `-signVec g` satisfies:
1. `eucDot (-g) (-signVec g) = l1Norm g` (and `eucDot g (signVec g) = l1Norm g`),
2. `lInfNorm (-signVec g) ≤ 1`,
3. optimality over the unit `ℓ_∞` ball: `∀ v, lInfNorm v ≤ 1 → eucDot (-g) v ≤ l1Norm g`,
4. `eucNorm g ≤ l1Norm g ≤ √d * eucNorm g`. -/
theorem signgd_exp_loss_descent_l1 {m d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ)
    (w : Fin d → ℝ) :
    let g := expLossGrad x y w
    eucDot (-g) (-signVec g) = l1Norm g ∧
      eucDot g (signVec g) = l1Norm g ∧
      lInfNorm (-signVec g) ≤ 1 ∧
      (∀ v : Fin d → ℝ, lInfNorm v ≤ 1 → eucDot (-g) v ≤ l1Norm g) ∧
      eucNorm g ≤ l1Norm g ∧
      l1Norm g ≤ Real.sqrt (d : ℝ) * eucNorm g := by
  intro g
  have hDotSign : eucDot g (signVec g) = l1Norm g := by
    unfold eucDot l1Norm signVec
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hPos : 0 < g j
    · rw [if_pos hPos, mul_one, abs_of_pos hPos]
    · rw [if_neg hPos]
      by_cases hNeg : g j < 0
      · rw [if_pos hNeg, mul_neg_one, abs_of_neg hNeg]
      · rw [if_neg hNeg]
        have h0 : g j = 0 := le_antisymm (not_lt.mp hPos) (not_lt.mp hNeg)
        simp [h0]
  have hDotNeg : eucDot (-g) (-signVec g) = l1Norm g := by
    rw [eucDot_neg_left, eucDot_neg_right, neg_neg, hDotSign]
  have hLInf : lInfNorm (-signVec g) ≤ 1 := by
    rw [lInfNorm_le_iff _ (by norm_num)]
    intro j
    dsimp only [Pi.neg_apply, signVec]
    rw [abs_neg]
    split_ifs <;> norm_num
  have hDualMax : ∀ v : Fin d → ℝ, lInfNorm v ≤ 1 → eucDot (-g) v ≤ l1Norm g := by
    intro v hv
    unfold eucDot l1Norm
    refine Finset.sum_le_sum fun j _ => ?_
    have hvj : |v j| ≤ 1 := le_trans (abs_le_lInfNorm v j) hv
    calc (-g j) * v j ≤ |(-g j) * v j| := le_abs_self _
      _ = |g j| * |v j| := by rw [abs_mul, abs_neg]
      _ ≤ |g j| * 1 := mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
      _ = |g j| := mul_one _
  exact ⟨hDotNeg, hDotSign, hLInf, hDualMax, eucNorm_le_l1Norm g, l1Norm_le_sqrt_mul_eucNorm g⟩

/-- Strict `eucNorm g < l1Norm g` whenever `g` has at least two nonzero coordinates. -/
theorem eucNorm_lt_l1Norm_of_two_nonzero {d : ℕ} (g : Fin d → ℝ) {j1 j2 : Fin d}
    (hne : j1 ≠ j2) (h1 : g j1 ≠ 0) (h2 : g j2 ≠ 0) :
    eucNorm g < l1Norm g := by
  have hSumSq : eucSqNorm g < (l1Norm g) ^ 2 := by
    unfold eucSqNorm eucDot l1Norm
    have hDiff : (∑ j : Fin d, |g j|) ^ 2 - ∑ j : Fin d, g j * g j =
        ∑ j : Fin d, |g j| * (∑ k : Fin d, |g k| - |g j|) := by
      rw [sq, Finset.sum_mul]
      have hSqEq : ∑ j : Fin d, g j * g j = ∑ j : Fin d, |g j| * |g j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sq, ← sq, sq_abs]
      rw [hSqEq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hTermGe : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ |g j| * (∑ k : Fin d, |g k| - |g j|) := by
      intro j _
      refine mul_nonneg (abs_nonneg _) ?_
      have hSingle : |g j| ≤ ∑ k : Fin d, |g k| :=
        Finset.single_le_sum (f := fun k : Fin d => |g k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have hj1Pos : |g j1| * |g j2| ≤ |g j1| * (∑ k : Fin d, |g k| - |g j1|) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hSub : |g j1| + |g j2| ≤ ∑ k : Fin d, |g k| := by
        have hSumPair : ∑ k ∈ ({j1, j2} : Finset (Fin d)), |g k| ≤ ∑ k : Fin d, |g k| :=
          Finset.sum_le_univ_sum_of_nonneg fun k => abs_nonneg _
        rw [Finset.sum_pair hne] at hSumPair
        exact hSumPair
      linarith
    have hSingleDiff : |g j1| * (∑ k : Fin d, |g k| - |g j1|) ≤
        ∑ j : Fin d, |g j| * (∑ k : Fin d, |g k| - |g j|) :=
      Finset.single_le_sum hTermGe (Finset.mem_univ j1)
    have hProdPos : 0 < |g j1| * |g j2| := mul_pos (abs_pos.mpr h1) (abs_pos.mpr h2)
    linarith
  unfold eucNorm
  calc Real.sqrt (eucSqNorm g)
      < Real.sqrt ((l1Norm g) ^ 2) := Real.sqrt_lt_sqrt (eucSqNorm_nonneg g) hSumSq
    _ = l1Norm g := Real.sqrt_sq (l1Norm_nonneg g)

/-! ## 3. Concrete 2D Max-`ℓ₂` vs. Max-`ℓ_∞` Margin & Optimizer Geometry Separation -/

/-- 2D linearly separable dataset: `x 0 = ![1, 3]`, `x 1 = ![2, 0]`. -/
def witnessX2D : Fin 2 → Fin 2 → ℝ :=
  ![ ![1, 3], ![2, 0] ]

/-- Positive labels `y 0 = 1`, `y 1 = 1` for `witnessX2D`. -/
def witnessY2D : Fin 2 → ℝ :=
  ![1, 1]

/-- Exact `ℓ₂` max-margin unit vector `![3 / √10, 1 / √10]`. -/
noncomputable def witnessUL2 : Fin 2 → ℝ :=
  ![3 / Real.sqrt 10, 1 / Real.sqrt 10]

/-- Exact `ℓ_∞` max-margin unit vector `![1, 1]`. -/
def witnessULInf : Fin 2 → ℝ :=
  ![1, 1]

/-- Out-of-sample test feature vector `![-1, 2]` where `witnessUL2` and `witnessULInf` have opposite signs. -/
def witnessTestX2D : Fin 2 → ℝ :=
  ![-1, 2]

/-- Out-of-sample test label `1`. -/
def witnessTestY2D : ℝ := 1

/-- **Exact 2D Max-`ℓ₂`-Margin Theorem (`exact_l2_max_margin`):**
On `(witnessX2D, witnessY2D)`:
- `witnessUL2 = ![3 / √10, 1 / √10]` is unit `ℓ₂`-norm with exact margin `6 / √10`,
- every `u` with `eucNorm u ≤ 1` has `margin witnessX2D witnessY2D u ≤ 6 / √10`, with equality
  if and only if `u = witnessUL2` (proved via positive dual KKT witness `(1/5, 4/5)`),
- every `w` satisfies `l2NormalizedMargin witnessX2D witnessY2D w ≤ 6 / √10`. -/
theorem exact_l2_max_margin :
    eucNorm witnessUL2 = 1 ∧
      margin witnessX2D witnessY2D witnessUL2 = 6 / Real.sqrt 10 ∧
      l2NormalizedMargin witnessX2D witnessY2D witnessUL2 = 6 / Real.sqrt 10 ∧
      (∀ u : Fin 2 → ℝ, eucNorm u ≤ 1 →
        margin witnessX2D witnessY2D u ≤ 6 / Real.sqrt 10 ∧
          (margin witnessX2D witnessY2D u = 6 / Real.sqrt 10 → u = witnessUL2)) ∧
      (∀ w : Fin 2 → ℝ, l2NormalizedMargin witnessX2D witnessY2D w ≤ 6 / Real.sqrt 10) := by
  have hSqrt10Pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hSq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hUL2Sq : eucSqNorm witnessUL2 = 1 := by
    unfold eucSqNorm eucDot witnessUL2
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hSqrt10Pos.ne']
    nlinarith [hSq10]
  have hUL2Norm : eucNorm witnessUL2 = 1 := by
    unfold eucNorm
    rw [hUL2Sq, Real.sqrt_one]
  have hDot0 : witnessY2D 0 * eucDot (witnessX2D 0) witnessUL2 = 6 / Real.sqrt 10 := by
    unfold witnessX2D witnessY2D witnessUL2 eucDot
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hDot1 : witnessY2D 1 * eucDot (witnessX2D 1) witnessUL2 = 6 / Real.sqrt 10 := by
    unfold witnessX2D witnessY2D witnessUL2 eucDot
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hUL2Margin : margin witnessX2D witnessY2D witnessUL2 = 6 / Real.sqrt 10 := by
    rw [margin_fin2, hDot0, hDot1, min_self]
  have hUL2NormMargin : l2NormalizedMargin witnessX2D witnessY2D witnessUL2 = 6 / Real.sqrt 10 := by
    unfold l2NormalizedMargin
    rw [hUL2Margin, hUL2Norm, div_one]
  let zDual : Fin 2 → ℝ := ![9 / 5, 3 / 5]
  have hzDualEq : zDual = (6 / Real.sqrt 10) • witnessUL2 := by
    funext j
    fin_cases j
    · change zDual 0 = ((6 / Real.sqrt 10) • witnessUL2) 0
      simp only [zDual, witnessUL2, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      field_simp [hSqrt10Pos.ne']
      nlinarith [hSq10]
    · change zDual 1 = ((6 / Real.sqrt 10) • witnessUL2) 1
      simp only [zDual, witnessUL2, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hSqrt10Pos.ne']
      nlinarith [hSq10]
  have hzDualSq : eucSqNorm zDual = 36 / 10 := by
    norm_num [eucSqNorm, eucDot, zDual, Fin.sum_univ_two]
  have hzDualNorm : eucNorm zDual = 6 / Real.sqrt 10 := by
    unfold eucNorm
    rw [hzDualSq]
    have hEq : (36 / 10 : ℝ) = (6 / Real.sqrt 10) ^ 2 := by
      field_simp [hSqrt10Pos.ne']
      nlinarith [hSq10]
    rw [hEq, Real.sqrt_sq (div_nonneg (by norm_num) hSqrt10Pos.le)]
  have hDualComb : ∀ v : Fin 2 → ℝ,
      (1 / 5 : ℝ) * (witnessY2D 0 * eucDot (witnessX2D 0) v) +
        (4 / 5 : ℝ) * (witnessY2D 1 * eucDot (witnessX2D 1) v) = eucDot zDual v := by
    intro v
    unfold witnessX2D witnessY2D zDual eucDot
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hMarginCS : ∀ v : Fin 2 → ℝ,
      margin witnessX2D witnessY2D v ≤ (6 / Real.sqrt 10) * eucNorm v := by
    intro v
    have hM0 : margin witnessX2D witnessY2D v ≤ witnessY2D 0 * eucDot (witnessX2D 0) v :=
      margin_le (by omega) witnessX2D witnessY2D v 0
    have hM1 : margin witnessX2D witnessY2D v ≤ witnessY2D 1 * eucDot (witnessX2D 1) v :=
      margin_le (by omega) witnessX2D witnessY2D v 1
    have hCombLe : margin witnessX2D witnessY2D v ≤ eucDot zDual v := by
      rw [← hDualComb v]
      linarith
    have hCS : eucDot zDual v ≤ eucNorm zDual * eucNorm v := eucDot_le_mul_eucNorm zDual v
    rw [hzDualNorm] at hCS
    exact le_trans hCombLe hCS
  have hUnitOpt : ∀ u : Fin 2 → ℝ, eucNorm u ≤ 1 →
      margin witnessX2D witnessY2D u ≤ 6 / Real.sqrt 10 ∧
        (margin witnessX2D witnessY2D u = 6 / Real.sqrt 10 → u = witnessUL2) := by
    intro u hu
    have hLe : margin witnessX2D witnessY2D u ≤ 6 / Real.sqrt 10 := by
      have h1 := hMarginCS u
      have h2 : (6 / Real.sqrt 10) * eucNorm u ≤ (6 / Real.sqrt 10) * 1 :=
        mul_le_mul_of_nonneg_left hu (div_nonneg (by norm_num) hSqrt10Pos.le)
      linarith
    refine ⟨hLe, fun hEq => ?_⟩
    have hDualGe : 6 / Real.sqrt 10 ≤ eucDot zDual u := by
      have hM0 : 6 / Real.sqrt 10 ≤ witnessY2D 0 * eucDot (witnessX2D 0) u := by
        rw [← hEq]
        exact margin_le (by omega) witnessX2D witnessY2D u 0
      have hM1 : 6 / Real.sqrt 10 ≤ witnessY2D 1 * eucDot (witnessX2D 1) u := by
        rw [← hEq]
        exact margin_le (by omega) witnessX2D witnessY2D u 1
      rw [← hDualComb u]
      linarith
    have hDotUL2 : (6 / Real.sqrt 10) * eucDot witnessUL2 u = eucDot zDual u := by
      rw [hzDualEq, eucDot_smul_left]
    have hDotGe1 : 1 ≤ eucDot witnessUL2 u := by
      have hProd : (6 / Real.sqrt 10) * 1 ≤ (6 / Real.sqrt 10) * eucDot witnessUL2 u := by
        linarith
      exact le_of_mul_le_mul_left hProd (div_pos (by norm_num) hSqrt10Pos)
    have hSqLe : eucSqNorm (u - witnessUL2) ≤ 0 := by
      rw [eucSqNorm_sub, eucDot_comm u witnessUL2]
      have huSq : eucSqNorm u ≤ 1 := by
        rw [← eucNorm_sq u]
        nlinarith [eucNorm_nonneg u]
      linarith [huSq, hUL2Sq, hDotGe1]
    have hSqZero : eucSqNorm (u - witnessUL2) = 0 :=
      le_antisymm hSqLe (eucSqNorm_nonneg _)
    exact sub_eq_zero.mp ((eucSqNorm_eq_zero_iff (u - witnessUL2)).mp hSqZero)
  have hAllNormMargin : ∀ w : Fin 2 → ℝ,
      l2NormalizedMargin witnessX2D witnessY2D w ≤ 6 / Real.sqrt 10 := by
    intro w
    unfold l2NormalizedMargin
    rcases eq_or_lt_of_le (eucNorm_nonneg w) with h0 | hPos
    · rw [← h0, div_zero]
      exact div_nonneg (by norm_num) hSqrt10Pos.le
    · exact (div_le_iff₀ hPos).mpr (hMarginCS w)
  exact ⟨hUL2Norm, hUL2Margin, hUL2NormMargin, hUnitOpt, hAllNormMargin⟩

/-- **Exact 2D Max-`ℓ_∞`-Margin Theorem (`exact_lInf_max_margin`):**
On `(witnessX2D, witnessY2D)`:
- `witnessULInf = ![1, 1]` has `lInfNorm witnessULInf = 1` and exact margin `2`,
- every `u` with `lInfNorm u ≤ 1` satisfies `margin witnessX2D witnessY2D u ≤ 2`,
- every `w` satisfies `lInfNormalizedMargin witnessX2D witnessY2D w ≤ 2`. -/
theorem exact_lInf_max_margin :
    lInfNorm witnessULInf = 1 ∧
      margin witnessX2D witnessY2D witnessULInf = 2 ∧
      lInfNormalizedMargin witnessX2D witnessY2D witnessULInf = 2 ∧
      (∀ u : Fin 2 → ℝ, lInfNorm u ≤ 1 → margin witnessX2D witnessY2D u ≤ 2) ∧
      (∀ w : Fin 2 → ℝ, lInfNormalizedMargin witnessX2D witnessY2D w ≤ 2) := by
  have hLInf : lInfNorm witnessULInf = 1 := by
    rw [lInfNorm_fin2]
    norm_num [witnessULInf]
  have hDot0 : witnessY2D 0 * eucDot (witnessX2D 0) witnessULInf = 4 := by
    norm_num [witnessX2D, witnessY2D, witnessULInf, eucDot, Fin.sum_univ_two]
  have hDot1 : witnessY2D 1 * eucDot (witnessX2D 1) witnessULInf = 2 := by
    norm_num [witnessX2D, witnessY2D, witnessULInf, eucDot, Fin.sum_univ_two]
  have hMargin : margin witnessX2D witnessY2D witnessULInf = 2 := by
    rw [margin_fin2, hDot0, hDot1]
    norm_num
  have hNormMargin : lInfNormalizedMargin witnessX2D witnessY2D witnessULInf = 2 := by
    unfold lInfNormalizedMargin
    rw [hMargin, hLInf, div_one]
  have hBound : ∀ w : Fin 2 → ℝ, margin witnessX2D witnessY2D w ≤ 2 * lInfNorm w := by
    intro w
    have hM1 : margin witnessX2D witnessY2D w ≤ witnessY2D 1 * eucDot (witnessX2D 1) w :=
      margin_le (by omega) witnessX2D witnessY2D w 1
    have hEval : witnessY2D 1 * eucDot (witnessX2D 1) w = 2 * w 0 := by
      unfold witnessX2D witnessY2D eucDot
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hAbs0 : w 0 ≤ lInfNorm w := le_trans (le_abs_self (w 0)) (abs_le_lInfNorm w 0)
    linarith
  have hUnit : ∀ u : Fin 2 → ℝ, lInfNorm u ≤ 1 → margin witnessX2D witnessY2D u ≤ 2 := by
    intro u hu
    linarith [hBound u]
  have hAll : ∀ w : Fin 2 → ℝ, lInfNormalizedMargin witnessX2D witnessY2D w ≤ 2 := by
    intro w
    unfold lInfNormalizedMargin
    rcases eq_or_lt_of_le (lInfNorm_nonneg w) with h0 | hPos
    · rw [← h0, div_zero]
      norm_num
    · exact (div_le_iff₀ hPos).mpr (hBound w)
  exact ⟨hLInf, hMargin, hNormMargin, hUnit, hAll⟩

/-- **GD vs. SignGD Optimizer Geometry & Generalization Separation (`gd_vs_signgd_max_margin_strict_separation`):**
On `(witnessX2D, witnessY2D)`:
1. `witnessUL2` and `witnessULInf` are non-collinear (`∀ c : ℝ, witnessULInf ≠ c • witnessUL2`),
2. `witnessULInf` is strictly suboptimal in `ℓ₂`-normalized margin (`√2 < 6 / √10`),
3. on test point `witnessTestX2D = ![-1, 2], witnessTestY2D = 1`, `witnessUL2` and `witnessULInf`
   assign strictly opposite prediction signs (`-1 / √10 < 0` vs. `+1 > 0`),
4. closed-form SignGD starting from `0` with any step size `η > 0` stays on `((t : ℝ) * η) • witnessULInf`,
   drives `expLoss → 0`, keeps `l2NormalizedMargin = √2 < 6 / √10`, and predicts `witnessTestX2D`
   with positive sign for all `t ≥ 1`. -/
theorem gd_vs_signgd_max_margin_strict_separation {η : ℝ} (hEtaPos : 0 < η) :
    (witnessUL2 ≠ witnessULInf ∧ ∀ c : ℝ, witnessULInf ≠ c • witnessUL2) ∧
      (l2NormalizedMargin witnessX2D witnessY2D witnessULInf = Real.sqrt 2 ∧
        l2NormalizedMargin witnessX2D witnessY2D witnessULInf <
          l2NormalizedMargin witnessX2D witnessY2D witnessUL2) ∧
      (witnessTestY2D * eucDot witnessTestX2D witnessUL2 = -(1 / Real.sqrt 10) ∧
        witnessTestY2D * eucDot witnessTestX2D witnessUL2 < 0) ∧
      (witnessTestY2D * eucDot witnessTestX2D witnessULInf = 1 ∧
        0 < witnessTestY2D * eucDot witnessTestX2D witnessULInf) ∧
      (∀ t : ℕ, signgdIter witnessX2D witnessY2D η 0 t = ((t : ℝ) * η) • witnessULInf) ∧
      Filter.Tendsto
        (fun t => expLoss witnessX2D witnessY2D (signgdIter witnessX2D witnessY2D η 0 t))
        Filter.atTop (nhds 0) ∧
      (∀ t : ℕ, 1 ≤ t →
        l2NormalizedMargin witnessX2D witnessY2D (signgdIter witnessX2D witnessY2D η 0 t) =
          Real.sqrt 2 ∧
        0 < witnessTestY2D * eucDot witnessTestX2D (signgdIter witnessX2D witnessY2D η 0 t)) := by
  have hSqrt10Pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL2 := exact_l2_max_margin
  have hLInf := exact_lInf_max_margin
  have hNonCollinear : ∀ c : ℝ, witnessULInf ≠ c • witnessUL2 := by
    intro c hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    simp only [witnessULInf, witnessUL2, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hMul : 1 * Real.sqrt 10 = 3 * c := by
      have h0' := congrArg (fun r => r * Real.sqrt 10) h0
      field_simp [hSqrt10Pos.ne'] at h0'
      linarith
    have hMul1 : 1 * Real.sqrt 10 = c := by
      have h1' := congrArg (fun r => r * Real.sqrt 10) h1
      field_simp [hSqrt10Pos.ne'] at h1'
      linarith
    linarith [hSqrt10Pos]
  have hNe : witnessUL2 ≠ witnessULInf := by
    intro hEq
    exact hNonCollinear 1 (by simpa using hEq.symm)
  have hULInfEucSq : eucSqNorm witnessULInf = 2 := by
    norm_num [eucSqNorm, eucDot, witnessULInf, Fin.sum_univ_two]
  have hULInfEuc : eucNorm witnessULInf = Real.sqrt 2 := by
    unfold eucNorm
    rw [hULInfEucSq]
  have hULInfL2Margin : l2NormalizedMargin witnessX2D witnessY2D witnessULInf = Real.sqrt 2 := by
    unfold l2NormalizedMargin
    rw [hLInf.2.1, hULInfEuc]
    field_simp [hSqrt2Pos.ne']
    nlinarith [hSq2]
  have hStrictGap : l2NormalizedMargin witnessX2D witnessY2D witnessULInf <
      l2NormalizedMargin witnessX2D witnessY2D witnessUL2 := by
    rw [hULInfL2Margin, hL2.2.2.1]
    have hSqLt : (Real.sqrt 2) ^ 2 < (6 / Real.sqrt 10) ^ 2 := by
      have hSq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      rw [hSq2, div_pow, hSq10]
      norm_num
    nlinarith [hSqrt2Pos, div_pos (by norm_num : (0 : ℝ) < 6) hSqrt10Pos]
  have hTestL2 : witnessTestY2D * eucDot witnessTestX2D witnessUL2 = -(1 / Real.sqrt 10) := by
    unfold witnessTestY2D witnessTestX2D witnessUL2 eucDot
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hTestL2Neg : witnessTestY2D * eucDot witnessTestX2D witnessUL2 < 0 := by
    rw [hTestL2]
    exact neg_lt_zero.mpr (div_pos one_pos hSqrt10Pos)
  have hTestLInf : witnessTestY2D * eucDot witnessTestX2D witnessULInf = 1 := by
    norm_num [witnessTestY2D, witnessTestX2D, witnessULInf, eucDot, Fin.sum_univ_two]
  have hTestLInfPos : 0 < witnessTestY2D * eucDot witnessTestX2D witnessULInf := by
    linarith
  have hSignStepRay : ∀ c : ℝ,
      signVec (expLossGrad witnessX2D witnessY2D (c • witnessULInf)) = -witnessULInf := by
    intro c
    have hd0 : eucDot (witnessX2D 0) (c • witnessULInf) = 4 * c := by
      unfold witnessX2D witnessULInf eucDot
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hd1 : eucDot (witnessX2D 1) (c • witnessULInf) = 2 * c := by
      unfold witnessX2D witnessULInf eucDot
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hg0 : expLossGrad witnessX2D witnessY2D (c • witnessULInf) 0 =
        -(Real.exp (-(4 * c)) + 2 * Real.exp (-(2 * c))) := by
      unfold expLossGrad
      rw [Fin.sum_univ_two]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hd0, hd1]
      simp only [witnessX2D, witnessY2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hg1 : expLossGrad witnessX2D witnessY2D (c • witnessULInf) 1 =
        -(3 * Real.exp (-(4 * c))) := by
      unfold expLossGrad
      rw [Fin.sum_univ_two]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hd0, hd1]
      simp only [witnessX2D, witnessY2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hg0Neg : expLossGrad witnessX2D witnessY2D (c • witnessULInf) 0 < 0 := by
      rw [hg0]
      linarith [Real.exp_pos (-(4 * c)), Real.exp_pos (-(2 * c))]
    have hg1Neg : expLossGrad witnessX2D witnessY2D (c • witnessULInf) 1 < 0 := by
      rw [hg1]
      linarith [Real.exp_pos (-(4 * c))]
    funext j
    fin_cases j
    · change signVec (expLossGrad witnessX2D witnessY2D (c • witnessULInf)) 0 = (-witnessULInf) 0
      dsimp only [signVec, Pi.neg_apply]
      rw [if_neg (not_lt.mpr hg0Neg.le), if_pos hg0Neg]
      norm_num [witnessULInf]
    · change signVec (expLossGrad witnessX2D witnessY2D (c • witnessULInf)) 1 = (-witnessULInf) 1
      dsimp only [signVec, Pi.neg_apply]
      rw [if_neg (not_lt.mpr hg1Neg.le), if_pos hg1Neg]
      norm_num [witnessULInf]
  have hIterRay : ∀ t : ℕ, signgdIter witnessX2D witnessY2D η 0 t = ((t : ℝ) * η) • witnessULInf := by
    intro t
    induction t with
    | zero =>
        simp [signgdIter]
    | succ t ih =>
        change signgdStep witnessX2D witnessY2D η (signgdIter witnessX2D witnessY2D η 0 t) = _
        rw [ih]
        unfold signgdStep
        rw [hSignStepRay ((t : ℝ) * η)]
        funext j
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Nat.cast_succ]
        ring
  have hLossTend :
      Filter.Tendsto
        (fun t => expLoss witnessX2D witnessY2D (signgdIter witnessX2D witnessY2D η 0 t))
        Filter.atTop (nhds 0) := by
    have hLossFormula : ∀ t : ℕ,
        expLoss witnessX2D witnessY2D (signgdIter witnessX2D witnessY2D η 0 t) =
          Real.exp ((-(4 * η)) * (t : ℝ)) + Real.exp ((-(2 * η)) * (t : ℝ)) := by
      intro t
      rw [hIterRay t]
      unfold expLoss
      rw [Fin.sum_univ_two]
      unfold witnessX2D witnessY2D eucDot
      simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, witnessULInf,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2 <;> ring
    simp_rw [hLossFormula]
    have hNat : Filter.Tendsto (fun t : ℕ => (t : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hT1 : Filter.Tendsto (fun t : ℕ => Real.exp ((-(4 * η)) * (t : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (hNat.const_mul_atTop_of_neg (by linarith))
    have hT2 : Filter.Tendsto (fun t : ℕ => Real.exp ((-(2 * η)) * (t : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (hNat.const_mul_atTop_of_neg (by linarith))
    simpa using hT1.add hT2
  have hTrajectoryProp : ∀ t : ℕ, 1 ≤ t →
      l2NormalizedMargin witnessX2D witnessY2D (signgdIter witnessX2D witnessY2D η 0 t) =
        Real.sqrt 2 ∧
      0 < witnessTestY2D * eucDot witnessTestX2D (signgdIter witnessX2D witnessY2D η 0 t) := by
    intro t ht
    have htPos : (0 : ℝ) < (t : ℝ) * η := mul_pos (Nat.cast_pos.mpr ht) hEtaPos
    rw [hIterRay t]
    refine ⟨?_, ?_⟩
    · unfold l2NormalizedMargin
      rw [margin_smul_of_nonneg (by omega) witnessX2D witnessY2D htPos.le witnessULInf,
        eucNorm_smul, abs_of_pos htPos, mul_div_mul_left _ _ htPos.ne']
      exact hULInfL2Margin
    · rw [eucDot_smul_right, mul_left_comm, hTestLInf, mul_one]
      exact htPos
  exact ⟨⟨hNe, hNonCollinear⟩, ⟨hULInfL2Margin, hStrictGap⟩,
    ⟨hTestL2, hTestL2Neg⟩, ⟨hTestLInf, hTestLInfPos⟩,
    hIterRay, hLossTend, hTrajectoryProp⟩

end StatisticalLearningBounds.MaxMarginOptimizerGeometry
