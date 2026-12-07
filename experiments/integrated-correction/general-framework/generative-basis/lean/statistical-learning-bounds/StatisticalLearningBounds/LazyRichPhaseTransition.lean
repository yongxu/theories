import StatisticalLearningBounds.ImplicitBias
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Diagonal Network Gradient Flow & Hyperbolic Bregman `Q_α` Phase Transition (`StatisticalLearningBounds.LazyRichPhaseTransition`)

Formalizes the Woodworth et al. (COLT 2020) exact implicit-bias characterization for two-layer
diagonal linear networks `w_i = u_{+,i}^2 - u_{-,i}^2` initialized at scale `α > 0` (`u_+(0) = u_-(0) = α`):

## Main Results

1. **Hyperbolic Bregman Potential (`qAlpha`, `QAlpha`):**
   - `qAlpha α x = (1 / 2) * (x * Real.arsinh (x / (2 * α ^ 2)) - Real.sqrt (x ^ 2 + 4 * α ^ 4) + 2 * α ^ 2)`
     (equivalently `(1 / 4) * (2 * x * Real.arsinh (x / (2 * α ^ 2)) - 2 * Real.sqrt (x ^ 2 + 4 * α ^ 4) + 4 * α ^ 2)`),
     the unique antiderivative of `(1 / 2) * Real.arsinh (x / (2 * α ^ 2))` vanishing at `0`.
   - Note: Mathlib v4.30 names the inverse hyperbolic sine `Real.arsinh`.
   - `qAlpha_hasDerivAt`, `qAlpha_nonneg`, `qAlpha_strictConvexOn`, and `QAlpha_strictConvexOn`.

2. **Diagonal-Network GF Trajectory & Unique `Q_α` KKT Optimality:**
   - `diagonal_gf_ode_preserves_sinh_form`: if `u_+(t) = α * Real.exp (z t)` and
     `u_-(t) = α * Real.exp (-z t)` with `HasDerivAt z g t`, then `HasDerivAt u_+ (g * u_+ t) t`,
     `HasDerivAt u_- (-g * u_- t) t`, and `u_+ t ^ 2 - u_- t ^ 2 = 2 * α ^ 2 * Real.sinh (2 * z t)`.
   - `diagonal_gf_limit_unique_QAlpha_minimizer`: if `z ∈ Submodule.span ℝ (Set.range x)`,
     `wStar i = 2 * α ^ 2 * Real.sinh (2 * z i)`, and `Interpolates x y wStar`, then `wStar` is the
     unique global minimizer of `QAlpha α` over `{w | Interpolates x y w}`, proved via strict
     Bregman divergence positivity (`QAlpha_bregman_pos`) and span orthogonality (`dot_zero_on_span`).

3. **Exact Lazy (`α → ∞` ⇒ `ℓ₂`) & Rich (`α → 0⁺` ⇒ `ℓ₁`) Phase Limits:**
   - `QAlpha_lazy_limit_l2`: `4 * α ^ 2 * QAlpha α w → (1 / 2) * eucSqNorm w` as `α → ∞`.
   - `QAlpha_rich_limit_l1`: `QAlpha α w / Real.log (1 / α ^ 2) → (1 / 2) * l1Norm w` as `α → 0⁺`.

4. **Concrete Strict Separation Witness (`lazy_rich_phase_separation_witness`):**
   - On `x 0 = ![2, 1], y 0 = 2`, as `α → ∞`, `QAlpha α` (and `4 * α ^ 2 * QAlpha α`) strictly
     prefers the min-`ℓ₂` interpolant `![4/5, 2/5]` over `![1, 0]`, whereas as `α → 0⁺`,
     `QAlpha α` (and `QAlpha α / Real.log (1 / α ^ 2)`) strictly prefers `![1, 0]` over `![4/5, 2/5]`.
-/

namespace StatisticalLearningBounds.LazyRichPhaseTransition

open PassThrough ConstructiveSynthesis.SGDTracking StatisticalLearningBounds.ImplicitBias ProbabilisticLearning.UpdatesKeepFree
open scoped BigOperators Topology

/-! ## 1. Hyperbolic Bregman Potential `qAlpha` & `QAlpha` -/

/-- Scalar hyperbolic Bregman potential `q_α(x) = ∫_0^x (1/2) * arsinh(u / (2α^2)) du`. -/
noncomputable def qAlpha (α x : ℝ) : ℝ :=
  (1 / 2) * (x * Real.arsinh (x / (2 * α ^ 2)) - Real.sqrt (x ^ 2 + 4 * α ^ 4) + 2 * α ^ 2)

/-- Separable vector hyperbolic Bregman potential `Q_α(w) = ∑ i, q_α(w_i)`. -/
noncomputable def QAlpha {d : ℕ} (α : ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, qAlpha α (w i)

/-- At `x = 0`, `qAlpha α 0 = 0`. -/
theorem qAlpha_zero (α : ℝ) : qAlpha α 0 = 0 := by
  unfold qAlpha
  have hSq : 0 ^ 2 + 4 * α ^ 4 = (2 * α ^ 2) ^ 2 := by ring
  rw [hSq, Real.sqrt_sq (by positivity)]
  ring

/-- `qAlpha α` is an even function of `x`. -/
theorem qAlpha_abs (α x : ℝ) : qAlpha α x = qAlpha α |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    unfold qAlpha
    rw [neg_div, Real.arsinh_neg, neg_sq]
    ring

/-- Exact derivative `qAlpha' α x = (1 / 2) * Real.arsinh (x / (2 * α ^ 2))` for `α > 0`. -/
theorem qAlpha_hasDerivAt {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (qAlpha α) ((1 / 2) * Real.arsinh (x / (2 * α ^ 2))) x := by
  let c : ℝ := 2 * α ^ 2
  have hc : 0 < c := by positivity
  have hRadPos : 0 < x ^ 2 + 4 * α ^ 4 := by positivity
  have hSqrtPos : 0 < Real.sqrt (x ^ 2 + 4 * α ^ 4) := Real.sqrt_pos.mpr hRadPos
  have hDiv : HasDerivAt (fun t : ℝ => t / c) (1 / c) x :=
    (hasDerivAt_id x).div_const c
  have hArsinh : HasDerivAt (fun t : ℝ => Real.arsinh (t / c))
      ((Real.sqrt (1 + (x / c) ^ 2))⁻¹ * (1 / c)) x := by
    simpa only [smul_eq_mul] using hDiv.arsinh
  have hTerm1 : HasDerivAt (fun t : ℝ => t * Real.arsinh (t / c))
      (1 * Real.arsinh (x / c) + x * ((Real.sqrt (1 + (x / c) ^ 2))⁻¹ * (1 / c))) x :=
    (hasDerivAt_id x).mul hArsinh
  have hSq : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * α ^ 4) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const (4 * α ^ 4) using 1
    simp
  have hTerm2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4 * α ^ 4))
      (1 / (2 * Real.sqrt (x ^ 2 + 4 * α ^ 4)) * (2 * x)) x := by
    convert hSq.sqrt hRadPos.ne' using 1
    ring
  have hSqrtEq : Real.sqrt (1 + (x / c) ^ 2) * c = Real.sqrt (x ^ 2 + 4 * α ^ 4) := by
    rw [show x ^ 2 + 4 * α ^ 4 = (1 + (x / c) ^ 2) * c ^ 2 by
      dsimp only [c]; field_simp [hα.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  have hCombined := ((hTerm1.sub hTerm2).add_const (2 * α ^ 2)).const_mul (1 / 2)
  change HasDerivAt (qAlpha α) _ x at hCombined
  convert hCombined using 1
  have hInvEq : (Real.sqrt (1 + (x / c) ^ 2))⁻¹ * (1 / c) =
      (Real.sqrt (x ^ 2 + 4 * α ^ 4))⁻¹ := by
    have hSqrt1Pos : 0 < Real.sqrt (1 + (x / c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← hSqrtEq]
    field_simp [hSqrt1Pos.ne', hc.ne']
  rw [hInvEq]
  dsimp only [c]
  field_simp [hSqrtPos.ne']
  ring

/-- `qAlpha α` is strictly convex on `ℝ` for every `α > 0`. -/
theorem qAlpha_strictConvexOn {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (qAlpha α) := by
  have hDiff : Differentiable ℝ (qAlpha α) := fun x => (qAlpha_hasDerivAt hα x).differentiableAt
  have hDerivMono : StrictMono (deriv (qAlpha α)) := by
    intro x y hxy
    rw [(qAlpha_hasDerivAt hα x).deriv, (qAlpha_hasDerivAt hα y).deriv]
    have hDivLt : x / (2 * α ^ 2) < y / (2 * α ^ 2) :=
      div_lt_div_of_pos_right hxy (by positivity)
    have hArsinhLt : Real.arsinh (x / (2 * α ^ 2)) < Real.arsinh (y / (2 * α ^ 2)) :=
      Real.arsinh_strictMono hDivLt
    linarith
  exact StrictMono.strictConvexOn_univ_of_deriv hDiff.continuous hDerivMono

/-- `QAlpha α` is strictly convex on `Fin d → ℝ` for every `α > 0`. -/
theorem QAlpha_strictConvexOn {d : ℕ} {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (QAlpha α : (Fin d → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hPointLe : ∀ i : Fin d,
      qAlpha α ((a • x + b • y) i) ≤ a * qAlpha α (x i) + b * qAlpha α (y i) := by
    intro i
    by_cases hxi : x i = y i
    · have hArg : (a • x + b • y) i = x i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hxi]
        calc a * x i + b * x i = (a + b) * x i := by ring
          _ = x i := by rw [hab, one_mul]
      rw [hArg, ← hxi]
      have hVal : a * qAlpha α (x i) + b * qAlpha α (x i) = qAlpha α (x i) := by
        calc a * qAlpha α (x i) + b * qAlpha α (x i) = (a + b) * qAlpha α (x i) := by ring
          _ = qAlpha α (x i) := by rw [hab, one_mul]
      exact hVal.ge
    · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((qAlpha_strictConvexOn hα).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) hxi ha hb hab).le
  have hPointLt :
      qAlpha α ((a • x + b • y) i₀) < a * qAlpha α (x i₀) + b * qAlpha α (y i₀) := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (qAlpha_strictConvexOn hα).2 (Set.mem_univ (x i₀)) (Set.mem_univ (y i₀)) hi₀ ha hb hab
  have hSumLt := Finset.sum_lt_sum (fun i _ => hPointLe i) ⟨i₀, Finset.mem_univ i₀, hPointLt⟩
  simpa [QAlpha, Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul] using hSumLt

/-- Strict positivity of the scalar Bregman divergence of `qAlpha α` for `a ≠ b`. -/
theorem qAlpha_bregman_pos {α : ℝ} (hα : 0 < α) {a b : ℝ} (hab : a ≠ b) :
    0 < qAlpha α b - qAlpha α a - ((1 / 2) * Real.arsinh (a / (2 * α ^ 2))) * (b - a) := by
  have hDeriv := qAlpha_hasDerivAt hα a
  have hConv := qAlpha_strictConvexOn hα
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hSlope := hConv.lt_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hlt hDeriv
    rw [slope_def_field] at hSlope
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hMul := mul_lt_mul_of_pos_right hSlope hba
    rw [div_mul_cancel₀ _ hba.ne'] at hMul
    linarith
  · have hSlope := hConv.slope_lt_of_hasDerivAt (Set.mem_univ b) (Set.mem_univ a) hgt hDeriv
    rw [slope_def_field] at hSlope
    have habPos : 0 < a - b := sub_pos.mpr hgt
    have hMul := mul_lt_mul_of_pos_right hSlope habPos
    rw [div_mul_cancel₀ _ habPos.ne'] at hMul
    linarith

/-- Nonnegativity of `qAlpha α x` for all `α > 0` and `x : ℝ`. -/
theorem qAlpha_nonneg {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 ≤ qAlpha α x := by
  by_cases hx : x = 0
  · rw [hx, qAlpha_zero]
  · have hBreg := qAlpha_bregman_pos hα (Ne.symm hx)
    have h0 : (0 : ℝ) / (2 * α ^ 2) = 0 := zero_div _
    rw [qAlpha_zero, h0, Real.arsinh_zero] at hBreg
    linarith

/-- Strict positivity of the separable Bregman divergence of `QAlpha α` for `u ≠ v`. -/
theorem QAlpha_bregman_pos {d : ℕ} {α : ℝ} (hα : 0 < α) {u v : Fin d → ℝ} (huv : u ≠ v) :
    0 < QAlpha α v - QAlpha α u -
      ∑ i : Fin d, ((1 / 2) * Real.arsinh (u i / (2 * α ^ 2))) * (v i - u i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  have hNonneg : ∀ i : Fin d,
      0 ≤ qAlpha α (v i) - qAlpha α (u i) -
        ((1 / 2) * Real.arsinh (u i / (2 * α ^ 2))) * (v i - u i) := by
    intro i
    by_cases hEq : u i = v i
    · simp [hEq]
    · exact (qAlpha_bregman_pos hα hEq).le
  have hPos :
      0 < qAlpha α (v i₀) - qAlpha α (u i₀) -
        ((1 / 2) * Real.arsinh (u i₀ / (2 * α ^ 2))) * (v i₀ - u i₀) :=
    qAlpha_bregman_pos hα hi₀
  have hSumLt := Finset.sum_lt_sum (fun i _ => hNonneg i) ⟨i₀, Finset.mem_univ i₀, hPos⟩
  simpa [QAlpha, Finset.sum_sub_distrib] using hSumLt

/-! ## 2. Diagonal-Network GF Trajectory & Unique `Q_α` KKT Optimality -/

/-- Reparameterizing `u_+(t) = α * exp(z(t))`, `u_-(t) = α * exp(-z(t))` preserves the diagonal
gradient-flow ODEs and yields the exact hyperbolic representation `u_+(t)^2 - u_-(t)^2 = 2α^2 sinh(2z(t))`. -/
theorem diagonal_gf_ode_preserves_sinh_form (α : ℝ) (z : ℝ → ℝ) (g t : ℝ)
    (hz : HasDerivAt z g t) (uPlus uMinus : ℝ → ℝ)
    (huPlus : ∀ s : ℝ, uPlus s = α * Real.exp (z s))
    (huMinus : ∀ s : ℝ, uMinus s = α * Real.exp (-z s)) :
    HasDerivAt uPlus (g * uPlus t) t ∧
    HasDerivAt uMinus (-g * uMinus t) t ∧
    uPlus t ^ 2 - uMinus t ^ 2 = 2 * α ^ 2 * Real.sinh (2 * z t) := by
  have huPlusEq : uPlus = fun s => α * Real.exp (z s) := funext huPlus
  have huMinusEq : uMinus = fun s => α * Real.exp (-z s) := funext huMinus
  have hdPlus : HasDerivAt uPlus (g * uPlus t) t := by
    rw [huPlusEq]
    convert hz.exp.const_mul α using 1
    ring
  have hdMinus : HasDerivAt uMinus (-g * uMinus t) t := by
    rw [huMinusEq]
    convert hz.neg.exp.const_mul α using 1
    simp only [Pi.neg_apply]
    ring
  have hSinh : uPlus t ^ 2 - uMinus t ^ 2 = 2 * α ^ 2 * Real.sinh (2 * z t) := by
    rw [huPlus t, huMinus t, Real.sinh_eq]
    have hExpPos : Real.exp (z t) ^ 2 = Real.exp (2 * z t) := by
      rw [sq, ← Real.exp_add, show z t + z t = 2 * z t by ring]
    have hExpNeg : Real.exp (-z t) ^ 2 = Real.exp (-(2 * z t)) := by
      rw [sq, ← Real.exp_add, show -z t + -z t = -(2 * z t) by ring]
    calc (α * Real.exp (z t)) ^ 2 - (α * Real.exp (-z t)) ^ 2
        = α ^ 2 * (Real.exp (z t) ^ 2 - Real.exp (-z t) ^ 2) := by ring
      _ = α ^ 2 * (Real.exp (2 * z t) - Real.exp (-(2 * z t))) := by rw [hExpPos, hExpNeg]
      _ = 2 * α ^ 2 * ((Real.exp (2 * z t) - Real.exp (-(2 * z t))) / 2) := by ring
  exact ⟨hdPlus, hdMinus, hSinh⟩

/-- **Unique `Q_α` KKT Optimality (`diagonal_gf_limit_unique_QAlpha_minimizer`):**
If `wStar i = 2 * α ^ 2 * Real.sinh (2 * z i)` with `z ∈ Submodule.span ℝ (Set.range x)` and
`Interpolates x y wStar`, then `wStar` is the unique global minimizer of `QAlpha α` over all
interpolating vectors `w`. -/
theorem diagonal_gf_limit_unique_QAlpha_minimizer {m d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    {z wStar : Fin d → ℝ}
    (hzSpan : z ∈ Submodule.span ℝ (Set.range x))
    (hwStarDef : ∀ i : Fin d, wStar i = 2 * α ^ 2 * Real.sinh (2 * z i))
    (hInterp : Interpolates x y wStar) :
    ∀ w : Fin d → ℝ, Interpolates x y w →
      QAlpha α wStar ≤ QAlpha α w ∧
      (w ≠ wStar → QAlpha α wStar < QAlpha α w) ∧
      (QAlpha α w = QAlpha α wStar → w = wStar) := by
  intro w hw
  have hGradEq : ∀ i : Fin d, (1 / 2 : ℝ) * Real.arsinh (wStar i / (2 * α ^ 2)) = z i := by
    intro i
    have hc : (2 * α ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hwStarDef i, mul_div_cancel_left₀ _ hc, Real.arsinh_sinh]
    ring
  have hBregOrth :
      ∑ i : Fin d, ((1 / 2) * Real.arsinh (wStar i / (2 * α ^ 2))) * (w i - wStar i) = 0 := by
    have hOrth : IsOrthogonalTo (Set.range x) (w - wStar) := by
      rintro _ ⟨j, rfl⟩
      rw [eucDot_comm, eucDot_sub_right, hw j, hInterp j, sub_self]
    have hDotZero : eucDot (w - wStar) z = 0 := dot_zero_on_span x hOrth hzSpan
    have hSumEq :
        (∑ i : Fin d, ((1 / 2) * Real.arsinh (wStar i / (2 * α ^ 2))) * (w i - wStar i)) =
          eucDot (w - wStar) z := by
      unfold eucDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hGradEq i, Pi.sub_apply, mul_comm]
    rw [hSumEq, hDotZero]
  have hStrict : w ≠ wStar → QAlpha α wStar < QAlpha α w := by
    intro hne
    have hPos := QAlpha_bregman_pos hα hne.symm
    rw [hBregOrth, sub_zero] at hPos
    linarith
  have hLe : QAlpha α wStar ≤ QAlpha α w := by
    by_cases hEq : w = wStar
    · rw [hEq]
    · exact (hStrict hEq).le
  refine ⟨hLe, hStrict, fun hEqVal => ?_⟩
  by_contra hne
  have hLt := hStrict hne
  linarith

/-! ## 3. Exact Lazy (`α → ∞` ⇒ `ℓ₂`) & Rich (`α → 0⁺` ⇒ `ℓ₁`) Phase Limits -/

/-- Coordinatewise lazy limit: `4 * α ^ 2 * qAlpha α x → (1 / 2) * x ^ 2` as `α → ∞`. -/
theorem qAlpha_lazy_limit_sq (x : ℝ) :
    Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * qAlpha α x) Filter.atTop (𝓝 ((1 / 2) * x ^ 2)) := by
  by_cases hx : x = 0
  · subst hx
    have hZero : ∀ᶠ α : ℝ in Filter.atTop, 4 * α ^ 2 * qAlpha α 0 = (1 / 2) * (0 : ℝ) ^ 2 := by
      filter_upwards with α
      rw [qAlpha_zero]
      ring
    exact tendsto_const_nhds.congr' (hZero.mono fun _ h => h.symm)
  · have hDenAtTop : Filter.Tendsto (fun α : ℝ => 2 * α ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have hArgZero : Filter.Tendsto (fun α : ℝ => x / (2 * α ^ 2)) Filter.atTop (𝓝 0) :=
      (tendsto_const_nhds (x := x)).div_atTop hDenAtTop
    have hArgNe : Filter.Tendsto (fun α : ℝ => x / (2 * α ^ 2)) Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hArgZero ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with α hα1
      have hα : 0 < α := by linarith
      exact div_ne_zero hx (by positivity)
    have hSlope : Filter.Tendsto (slope Real.arsinh 0) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (Real.hasDerivAt_arsinh 0).tendsto_slope
    have hRatio :
        Filter.Tendsto (fun α : ℝ => Real.arsinh (x / (2 * α ^ 2)) / (x / (2 * α ^ 2)))
          Filter.atTop (𝓝 1) := by
      refine (hSlope.comp hArgNe).congr (fun α => ?_)
      simp [slope_def_field]
    have hSqrtOne :
        Filter.Tendsto (fun α : ℝ => Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2)) Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hArgZero.pow 2)).sqrt
    have hSecondLim :
        Filter.Tendsto (fun α : ℝ => 1 / (1 + Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2)))
          Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
      have hSumLim :
          Filter.Tendsto (fun α : ℝ => 1 + Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2))
            Filter.atTop (𝓝 (1 + 1 : ℝ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add hSqrtOne
      convert ((tendsto_const_nhds (x := (1 : ℝ))).div hSumLim (by norm_num : (1 + 1 : ℝ) ≠ 0))
        using 2
      norm_num
    have hCombLim :
        Filter.Tendsto
          (fun α : ℝ =>
            x ^ 2 * (Real.arsinh (x / (2 * α ^ 2)) / (x / (2 * α ^ 2))) -
              x ^ 2 * (1 / (1 + Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2))))
          Filter.atTop (𝓝 (x ^ 2 * 1 - x ^ 2 * (1 / 2))) :=
      ((tendsto_const_nhds (x := x ^ 2)).mul hRatio).sub
        ((tendsto_const_nhds (x := x ^ 2)).mul hSecondLim)
    have hLimVal : x ^ 2 * 1 - x ^ 2 * (1 / 2 : ℝ) = (1 / 2) * x ^ 2 := by ring
    rw [hLimVal] at hCombLim
    refine hCombLim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with α hα1
    have hα : 0 < α := by linarith
    have hc : 0 < 2 * α ^ 2 := by positivity
    have hSqrtScale : Real.sqrt (x ^ 2 + 4 * α ^ 4) =
        (2 * α ^ 2) * Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2) := by
      rw [show x ^ 2 + 4 * α ^ 4 = (2 * α ^ 2) ^ 2 * (1 + (x / (2 * α ^ 2)) ^ 2) by
        field_simp [hα.ne']; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    let s : ℝ := Real.sqrt (1 + (x / (2 * α ^ 2)) ^ 2)
    have hDenPos : 0 < 1 + s := by positivity
    have hSqS : s ^ 2 = 1 + (x / (2 * α ^ 2)) ^ 2 := Real.sq_sqrt (by positivity)
    have hFirst :
        x ^ 2 * (Real.arsinh (x / (2 * α ^ 2)) / (x / (2 * α ^ 2))) =
          2 * α ^ 2 * x * Real.arsinh (x / (2 * α ^ 2)) := by
      field_simp [hx, hα.ne']
    have hSecond :
        -(x ^ 2 * (1 / (1 + s))) = 2 * α ^ 2 * (2 * α ^ 2 - 2 * α ^ 2 * s) := by
      rw [eq_comm]
      have hZeroSum : 2 * α ^ 2 * (2 * α ^ 2 - 2 * α ^ 2 * s) * (1 + s) + x ^ 2 = 0 := by
        have h1ms : (2 * α ^ 2 - 2 * α ^ 2 * s) * (1 + s) = 2 * α ^ 2 * (1 - s ^ 2) := by ring
        calc 2 * α ^ 2 * (2 * α ^ 2 - 2 * α ^ 2 * s) * (1 + s) + x ^ 2
            = 2 * α ^ 2 * ((2 * α ^ 2 - 2 * α ^ 2 * s) * (1 + s)) + x ^ 2 := by ring
          _ = 2 * α ^ 2 * (2 * α ^ 2 * (1 - s ^ 2)) + x ^ 2 := by rw [h1ms]
          _ = 2 * α ^ 2 * (2 * α ^ 2 * (1 - (1 + (x / (2 * α ^ 2)) ^ 2))) + x ^ 2 := by rw [hSqS]
          _ = 0 := by field_simp [hα.ne']; ring
      field_simp [hDenPos.ne']
      linarith
    dsimp only [qAlpha]
    rw [hSqrtScale]
    change x ^ 2 * (Real.arsinh (x / (2 * α ^ 2)) / (x / (2 * α ^ 2))) -
        x ^ 2 * (1 / (1 + s)) =
      4 * α ^ 2 * ((1 / 2) * (x * Real.arsinh (x / (2 * α ^ 2)) -
        2 * α ^ 2 * s + 2 * α ^ 2))
    rw [sub_eq_add_neg, hFirst, hSecond]
    ring

/-- **Lazy Limit (`QAlpha_lazy_limit_l2`):**
As `α → ∞`, `4 * α ^ 2 * QAlpha α w → (1 / 2) * eucSqNorm w`. -/
theorem QAlpha_lazy_limit_l2 {d : ℕ} (w : Fin d → ℝ) :
    Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * QAlpha α w) Filter.atTop
      (𝓝 ((1 / 2) * eucSqNorm w)) := by
  have hLimEq : (1 / 2 : ℝ) * eucSqNorm w = ∑ i : Fin d, ((1 / 2 : ℝ) * (w i) ^ 2) := by
    simp [eucSqNorm, eucDot, Finset.mul_sum, sq]
  rw [hLimEq]
  refine (tendsto_finsetSum Finset.univ fun i _ => qAlpha_lazy_limit_sq (w i)).congr ?_
  intro α
  simp [QAlpha, Finset.mul_sum]

/-- Coordinatewise rich limit: `qAlpha α x / Real.log (1 / α ^ 2) → (1 / 2) * |x|` as `α → 0⁺`. -/
theorem qAlpha_rich_limit_abs (x : ℝ) :
    Filter.Tendsto (fun α : ℝ => qAlpha α x / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2) * |x|)) := by
  by_cases hx : x = 0
  · subst hx
    have hZero : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
        qAlpha α 0 / Real.log (1 / α ^ 2) = (1 / 2) * |(0 : ℝ)| := by
      filter_upwards with α
      rw [qAlpha_zero]
      simp
    exact tendsto_const_nhds.congr' (hZero.mono fun _ h => h.symm)
  · let r : ℝ := |x|
    have hr : 0 < r := abs_pos.mpr hx
    have hId :
        Filter.Tendsto (fun α : ℝ => α) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      continuousWithinAt_id
    have hSqPos :
        Filter.Tendsto (fun α : ℝ => α ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using hId.pow 2
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        exact sq_pos_of_pos hα
    have hLogAtTop :
        Filter.Tendsto (fun α : ℝ => Real.log (1 / α ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hSqPos)).congr ?_
      intro α
      simp [one_div]
    have hSqrtLim :
        Filter.Tendsto (fun α : ℝ => Real.sqrt (r ^ 2 + 4 * α ^ 4))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 r) := by
      have hRadLim :
          Filter.Tendsto (fun α : ℝ => r ^ 2 + 4 * α ^ 4)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (r ^ 2)) := by
        simpa using (tendsto_const_nhds (x := r ^ 2)).add
          ((tendsto_const_nhds (x := (4 : ℝ))).mul (hId.pow 4))
      simpa [Real.sqrt_sq hr.le] using hRadLim.sqrt
    have hLogTermLim :
        Filter.Tendsto (fun α : ℝ => Real.log ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.log r)) := by
      have hInner :
          Filter.Tendsto (fun α : ℝ => (r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 r) := by
        have hDiv := ((tendsto_const_nhds (x := r)).add hSqrtLim).div_const 2
        rwa [show (r + r) / 2 = r by ring] at hDiv
      exact (Real.continuousAt_log hr.ne').tendsto.comp hInner
    have hAlphaSqZero :
        Filter.Tendsto (fun α : ℝ => 2 * α ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hId.pow 2)
    have hNumLim :
        Filter.Tendsto
          (fun α : ℝ =>
            (1 / 2 : ℝ) * (r * Real.log ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2) -
              Real.sqrt (r ^ 2 + 4 * α ^ 4) + 2 * α ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2 : ℝ) * (r * Real.log r - r + 0))) :=
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((((tendsto_const_nhds (x := r)).mul hLogTermLim).sub hSqrtLim).add hAlphaSqZero)
    have hRatioZero :
        Filter.Tendsto
          (fun α : ℝ =>
            ((1 / 2 : ℝ) * (r * Real.log ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2) -
              Real.sqrt (r ^ 2 + 4 * α ^ 4) + 2 * α ^ 2)) / Real.log (1 / α ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      hNumLim.div_atTop hLogAtTop
    have hSumLim :
        Filter.Tendsto
          (fun α : ℝ =>
            (1 / 2 : ℝ) * r +
              ((1 / 2 : ℝ) * (r * Real.log ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2) -
                Real.sqrt (r ^ 2 + 4 * α ^ 4) + 2 * α ^ 2)) / Real.log (1 / α ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2) * |x|)) := by
      simpa [r] using (tendsto_const_nhds (x := (1 / 2 : ℝ) * r)).add hRatioZero
    refine hSumLim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    have hα0 : 0 < α := hα.1
    have hαSqPos : 0 < α ^ 2 := sq_pos_of_pos hα0
    have hαSqLt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
    have hOneLt : 1 < 1 / α ^ 2 := (one_lt_div hαSqPos).mpr hαSqLt
    have hLogPos : 0 < Real.log (1 / α ^ 2) := Real.log_pos hOneLt
    have hc : 0 < 2 * α ^ 2 := by positivity
    have hSqrt :
        Real.sqrt (1 + (r / (2 * α ^ 2)) ^ 2) = Real.sqrt (r ^ 2 + 4 * α ^ 4) / (2 * α ^ 2) := by
      rw [show 1 + (r / (2 * α ^ 2)) ^ 2 = (r ^ 2 + 4 * α ^ 4) / (2 * α ^ 2) ^ 2 by
        field_simp [hα0.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
    have hArgEq :
        r / (2 * α ^ 2) + Real.sqrt (1 + (r / (2 * α ^ 2)) ^ 2) =
          (1 / α ^ 2) * ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2) := by
      rw [hSqrt]
      field_simp [hα0.ne']
    have hRadTermPos : 0 < (r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2 := by positivity
    have hArsinhEq :
        Real.arsinh (r / (2 * α ^ 2)) =
          Real.log (1 / α ^ 2) + Real.log ((r + Real.sqrt (r ^ 2 + 4 * α ^ 4)) / 2) := by
      change Real.log (r / (2 * α ^ 2) + Real.sqrt (1 + (r / (2 * α ^ 2)) ^ 2)) = _
      rw [hArgEq, Real.log_mul (by positivity) hRadTermPos.ne']
    rw [qAlpha_abs α x]
    change _ = qAlpha α r / Real.log (1 / α ^ 2)
    unfold qAlpha
    rw [hArsinhEq]
    field_simp [hLogPos.ne']
    ring

/-- **Rich Limit (`QAlpha_rich_limit_l1`):**
As `α → 0⁺`, `QAlpha α w / Real.log (1 / α ^ 2) → (1 / 2) * l1Norm w`. -/
theorem QAlpha_rich_limit_l1 {d : ℕ} (w : Fin d → ℝ) :
    Filter.Tendsto (fun α : ℝ => QAlpha α w / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2) * l1Norm w)) := by
  have hLimEq : (1 / 2 : ℝ) * l1Norm w = ∑ i : Fin d, ((1 / 2 : ℝ) * |w i|) := by
    simp [l1Norm, Finset.mul_sum]
  rw [hLimEq]
  refine (tendsto_finsetSum Finset.univ fun i _ => qAlpha_rich_limit_abs (w i)).congr ?_
  intro α
  simp [QAlpha, Finset.sum_div]

/-! ## 4. Concrete Strict Separation Witness (`lazy_rich_phase_separation_witness`) -/

/-- **Concrete Strict Phase-Separation Witness (`lazy_rich_phase_separation_witness`):**
On `x 0 = ![2, 1], y 0 = 2`, both `wL2 = ![4/5, 2/5]` and `wL1 = ![1, 0]` interpolate `(x, y)`.
As `α → ∞`, `QAlpha α` (and `4 * α ^ 2 * QAlpha α`) strictly prefers `wL2` over `wL1`;
as `α → 0⁺`, `QAlpha α` (and `QAlpha α / Real.log (1 / α ^ 2)`) strictly prefers `wL1` over `wL2`. -/
theorem lazy_rich_phase_separation_witness :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 1]
    let y : Fin 1 → ℝ := fun _ => 2
    let wL2 : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    let wL1 : Fin 2 → ℝ := ![1, 0]
    Interpolates x y wL2 ∧
    Interpolates x y wL1 ∧
    Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * QAlpha α wL2) Filter.atTop (𝓝 (2 / 5 : ℝ)) ∧
    Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * QAlpha α wL1) Filter.atTop (𝓝 (1 / 2 : ℝ)) ∧
    (∀ᶠ α : ℝ in Filter.atTop, 4 * α ^ 2 * QAlpha α wL2 < 4 * α ^ 2 * QAlpha α wL1) ∧
    (∀ᶠ α : ℝ in Filter.atTop, QAlpha α wL2 < QAlpha α wL1) ∧
    Filter.Tendsto (fun α : ℝ => QAlpha α wL1 / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 2 : ℝ)) ∧
    Filter.Tendsto (fun α : ℝ => QAlpha α wL2 / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (3 / 5 : ℝ)) ∧
    (∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      QAlpha α wL1 / Real.log (1 / α ^ 2) < QAlpha α wL2 / Real.log (1 / α ^ 2)) ∧
    (∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), QAlpha α wL1 < QAlpha α wL2) := by
  intro x y wL2 wL1
  have hSep := linear_l2_vs_twolayer_l1_strict_separation
  have hInterpL2 : Interpolates x y wL2 := hSep.1
  have hInterpL1 : Interpolates x y wL1 := hSep.2.2.1
  have hEucL2 : (1 / 2 : ℝ) * eucSqNorm wL2 = 2 / 5 := by
    norm_num [eucSqNorm, eucDot, wL2, Fin.sum_univ_two]
  have hEucL1 : (1 / 2 : ℝ) * eucSqNorm wL1 = 1 / 2 := by
    norm_num [eucSqNorm, eucDot, wL1, Fin.sum_univ_two]
  have hL1Val : (1 / 2 : ℝ) * l1Norm wL1 = 1 / 2 := by
    norm_num [l1Norm, wL1, Fin.sum_univ_two]
  have hL2Val : (1 / 2 : ℝ) * l1Norm wL2 = 3 / 5 := by
    norm_num [l1Norm, wL2, Fin.sum_univ_two]
  have hLazyL2 : Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * QAlpha α wL2) Filter.atTop (𝓝 (2 / 5 : ℝ)) := by
    simpa only [hEucL2] using QAlpha_lazy_limit_l2 wL2
  have hLazyL1 : Filter.Tendsto (fun α : ℝ => 4 * α ^ 2 * QAlpha α wL1) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [hEucL1] using QAlpha_lazy_limit_l2 wL1
  have hLazyScaledLt :
      ∀ᶠ α : ℝ in Filter.atTop, 4 * α ^ 2 * QAlpha α wL2 < 4 * α ^ 2 * QAlpha α wL1 :=
    hLazyL2.eventually_lt hLazyL1 (by norm_num)
  have hLazyUnscaledLt : ∀ᶠ α : ℝ in Filter.atTop, QAlpha α wL2 < QAlpha α wL1 := by
    filter_upwards [hLazyScaledLt] with α hLt
    have hPos : 0 ≤ 4 * α ^ 2 := by positivity
    exact lt_of_mul_lt_mul_left hLt hPos
  have hRichL1 : Filter.Tendsto (fun α : ℝ => QAlpha α wL1 / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 2 : ℝ)) := by
    simpa only [hL1Val] using QAlpha_rich_limit_l1 wL1
  have hRichL2 : Filter.Tendsto (fun α : ℝ => QAlpha α wL2 / Real.log (1 / α ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (3 / 5 : ℝ)) := by
    simpa only [hL2Val] using QAlpha_rich_limit_l1 wL2
  have hRichScaledLt : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      QAlpha α wL1 / Real.log (1 / α ^ 2) < QAlpha α wL2 / Real.log (1 / α ^ 2) :=
    hRichL1.eventually_lt hRichL2 (by norm_num)
  have hRichUnscaledLt : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), QAlpha α wL1 < QAlpha α wL2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hRichScaledLt] with α hα hLt
    have hαSqPos : 0 < α ^ 2 := sq_pos_of_pos hα.1
    have hαSqLt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
    have hLogPos : 0 < Real.log (1 / α ^ 2) := Real.log_pos ((one_lt_div hαSqPos).mpr hαSqLt)
    have hMul := mul_lt_mul_of_pos_right hLt hLogPos
    rwa [div_mul_cancel₀ _ hLogPos.ne', div_mul_cancel₀ _ hLogPos.ne'] at hMul
  exact ⟨hInterpL2, hInterpL1, hLazyL2, hLazyL1, hLazyScaledLt, hLazyUnscaledLt,
    hRichL1, hRichL2, hRichScaledLt, hRichUnscaledLt⟩

end StatisticalLearningBounds.LazyRichPhaseTransition
