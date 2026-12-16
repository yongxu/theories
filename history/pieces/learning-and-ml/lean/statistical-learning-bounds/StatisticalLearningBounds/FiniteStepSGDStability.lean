import StatisticalLearningBounds.UniformStability
import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import RealDynamics.FrobeniusResidual
import ProbabilisticLearning.Agnostic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Finite-Step SGD Algorithmic Stability & Large-Step Instability Wall (`StatisticalLearningBounds.FiniteStepSGDStability`)

Formalizes the finite-step Hardt–Recht–Singer (2016) algorithmic stability theory for gradient
descent and stochastic gradient descent on `Fin d → ℝ`, joined to
`StatisticalLearningBounds.UniformStability`:

1. **Smooth Convex Nonexpansiveness (`hrs_convex_smooth_gd_nonexpansive`):**
   Via the 1D Mean-Value descent lemma and Baillon–Haddad cocoercivity, if `f : (Fin d → ℝ) → ℝ`
   is convex and `β`-smooth (`0 < β`) with gradient `g`, then for `0 < η ≤ 2 / β`, the gradient step
   `w ↦ w - η • g w` is `1`-Lipschitz.
2. **Smooth Nonconvex Expansiveness (`hrs_nonconvex_smooth_gd_expansive`):**
   If `g` is `β`-Lipschitz and `0 ≤ η`, the gradient step is `(1 + η * β)`-Lipschitz.
3. **Convex `T`-Step SGD Stability (`hrs_convex_sgd_expected_stability`):**
   For `L`-Lipschitz `β`-smooth convex losses and `0 < η_t ≤ 2 / β`, `T`-step SGD with uniform
   example indices `idx : Fin T → Fin m` achieves expected replace-one loss stability
   `≤ (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t`, yielding both averaged-iterate uniform
   stability (via `UniformStability.uniform_stability_expected_gen_gap_le`) and randomized expected
   generalization gap control.
4. **Nonconvex `T`-Step SGD Burn-In Stability (`hrs_nonconvex_sgd_burnin_stability`):**
   Hardt–Recht–Singer Theorem 3.12: for `L`-Lipschitz `β`-smooth `[0, 1]`-bounded nonconvex loss
   and decaying step sizes `0 ≤ η_t ≤ c / (t + 1)` (`c > 0`, `β > 0`), burn-in conditioning on the
   first `t₀ ≤ T` steps gives expected stability
   `≤ (t₀ : ℝ) / m + (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T, η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β)`,
   and optimizing `t₀ = Nat.ceil ((T : ℝ) ^ (c * β / (c * β + 1)))` yields the explicit
   `O(T ^ (c * β / (c * β + 1)) / m)` finite-step nonconvex generalization bound.
5. **Large-Step Instability Wall (`hrs_large_step_instability_wall`):**
   Explicit `1`-dimensional `β`-smooth convex quadratic witness `w ↦ (β / 2) * (w 0) ^ 2` where
   `η > 2 / β` produces exponential divergence `eucNorm (w_T) = |η * β - 1| ^ T → ∞`.

What is not proved here: high-probability concentration of randomized nonconvex SGD over the joint
draw `(S, idx)` without additional variance assumptions, and non-smooth / unbounded-step dynamics.
-/

namespace StatisticalLearningBounds.FiniteStepSGDStability

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic PassThrough
  StatisticalLearningBounds.UniformStability StatisticalLearningBounds.MaxMarginOptimizerGeometry
open scoped BigOperators ENNReal Topology
open Classical

/-! ## 1. Smoothness, Convexity, & One-Step Gradient Operators -/

/-- One gradient descent step `w ↦ w - η • g w` on `Fin d → ℝ`. -/
noncomputable def hrs_gradStep {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  w - η • g w

/-- `β`-Lipschitz gradient condition (`β`-smoothness) with respect to `eucNorm`. -/
def hrs_IsBetaSmooth {d : ℕ} (β : ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ u v : Fin d → ℝ, eucNorm (g u - g v) ≤ β * eucNorm (u - v)

/-- Exact Fréchet gradient certificate `HasFDerivAt f (eucDotCLM (g w)) w` everywhere on `Fin d → ℝ`. -/
def hrs_IsDiffGrad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ w : Fin d → ℝ, HasFDerivAt f (eucDotCLM (g w)) w

/-- First-order convexity tangent lower bound `f u + ⟨g u, v - u⟩ ≤ f v` derived from
`ConvexOn ℝ Set.univ f` and `hrs_IsDiffGrad f g`. -/
theorem hrs_firstOrder_convex_of_convexOn {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hConv : ConvexOn ℝ Set.univ f) (hDiff : hrs_IsDiffGrad f g) (u v : Fin d → ℝ) :
    f u + eucDot (g u) (v - u) ≤ f v := by
  let dVec : Fin d → ℝ := v - u
  let φ : ℝ → ℝ := fun t => f (u + t • dVec)
  have hLine : HasDerivAt (fun t : ℝ => u + t • dVec) dVec 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dVec).const_add u
  have hF0 : HasFDerivAt f (eucDotCLM (g u)) (u + (0 : ℝ) • dVec) := by
    simpa using hDiff u
  have hDeriv : HasDerivAt φ (eucDot (g u) dVec) 0 := by
    have hComp := hF0.comp_hasDerivAt (0 : ℝ) hLine
    simpa [φ, Function.comp_def, eucDotCLM] using hComp
  have hSlope := hDeriv.tendsto_slope_zero_right
  have hMem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1 / 2, by norm_num, fun x hx => ⟨hx.1, hx.2.trans_lt (by norm_num)⟩⟩
  have hEv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ f v - f u := by
    refine Filter.eventually_of_mem hMem fun t ht => ?_
    have hComb : u + t • dVec = (1 - t) • u + t • v := by
      ext i
      simp only [dVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hConvIneq : f (u + t • dVec) ≤ (1 - t) * f u + t * f v := by
      rw [hComb]
      exact hConv.2 (Set.mem_univ u) (Set.mem_univ v) (by linarith [ht.2]) ht.1.le (by ring)
    have hSub : φ (0 + t) - φ 0 ≤ t * (f v - f u) := by
      dsimp only [φ]
      rw [zero_add, zero_smul, add_zero]
      linarith
    rw [smul_eq_mul]
    calc
      t⁻¹ * (φ (0 + t) - φ 0) ≤ t⁻¹ * (t * (f v - f u)) :=
        mul_le_mul_of_nonneg_left hSub (inv_nonneg.mpr ht.1.le)
      _ = f v - f u := by
        rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hLim : eucDot (g u) dVec ≤ f v - f u := le_of_tendsto hSlope hEv
  linarith

/-- Quadratic upper bound (descent lemma) for a `β`-smooth differentiable function via 1D MVT. -/
theorem hrs_smooth_descent_le {d : ℕ} {β : ℝ}
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hDiff : hrs_IsDiffGrad f g) (hSmooth : hrs_IsBetaSmooth β g) (u v : Fin d → ℝ) :
    f v ≤ f u + eucDot (g u) (v - u) + (β / 2) * eucSqNorm (v - u) := by
  let dVec : Fin d → ℝ := v - u
  let ψ : ℝ → ℝ := fun t => f (u + t • dVec) - t * eucDot (g u) dVec - (β / 2) * t ^ 2 * eucSqNorm dVec
  let ψ' : ℝ → ℝ := fun t => eucDot (g (u + t • dVec) - g u) dVec - β * t * eucSqNorm dVec
  have hDeriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hLine : HasDerivAt (fun s : ℝ => u + s • dVec) dVec t := by
      simpa using ((hasDerivAt_id t).smul_const dVec).const_add u
    have hF : HasDerivAt (fun s : ℝ => f (u + s • dVec)) (eucDot (g (u + t • dVec)) dVec) t := by
      have hComp := (hDiff (u + t • dVec)).comp_hasDerivAt t hLine
      simpa [Function.comp_def, eucDotCLM] using hComp
    have hLin : HasDerivAt (fun s : ℝ => s * eucDot (g u) dVec) (1 * eucDot (g u) dVec) t :=
      (hasDerivAt_id t).mul_const (eucDot (g u) dVec)
    have hQuad : HasDerivAt (fun s : ℝ => (β / 2) * s ^ 2 * eucSqNorm dVec)
        ((β / 2) * (2 * t) * eucSqNorm dVec) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hp.const_mul (β / 2)).mul_const (eucSqNorm dVec)
    convert (hF.sub hLin).sub hQuad using 1
    dsimp only [ψ']
    rw [eucDot_sub_left]
    ring
  have hCont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t _ => (hDeriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hcMem, hcSlope⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hCont (fun t _ => hDeriv t)
  have hDerivNonpos : ψ' c ≤ 0 := by
    dsimp only [ψ']
    have hcNonneg : 0 ≤ c := hcMem.1.le
    have hDotLe : eucDot (g (u + c • dVec) - g u) dVec ≤
        eucNorm (g (u + c • dVec) - g u) * eucNorm dVec :=
      eucDot_le_mul_eucNorm _ _
    have hSm : eucNorm (g (u + c • dVec) - g u) ≤ β * eucNorm (c • dVec) := by
      simpa [add_sub_cancel_left] using hSmooth (u + c • dVec) u
    have hMul : eucNorm (g (u + c • dVec) - g u) * eucNorm dVec ≤
        (β * eucNorm (c • dVec)) * eucNorm dVec :=
      mul_le_mul_of_nonneg_right hSm (eucNorm_nonneg dVec)
    have hSmulNorm : eucNorm (c • dVec) = c * eucNorm dVec := by
      rw [eucNorm_smul, abs_of_nonneg hcNonneg]
    have hQuadEq : (β * (c * eucNorm dVec)) * eucNorm dVec = β * c * eucSqNorm dVec := by
      rw [mul_assoc, mul_assoc, ← sq, eucNorm_sq]
      ring
    rw [hSmulNorm, hQuadEq] at hMul
    linarith [hDotLe.trans hMul]
  have hDiffLe : ψ 1 - ψ 0 ≤ 0 := by
    have hEq : ψ' c = ψ 1 - ψ 0 := by
      simpa [sub_zero, div_one] using hcSlope
    linarith
  have hPsi1 : ψ 1 = f v - eucDot (g u) dVec - (β / 2) * eucSqNorm dVec := by
    dsimp only [ψ, dVec]
    simp [one_smul, add_sub_cancel]
  have hPsi0 : ψ 0 = f u := by
    dsimp only [ψ]
    simp
  rw [hPsi1, hPsi0] at hDiffLe
  linarith

/-- Baillon–Haddad cocoercivity for `β`-smooth convex functions:
`(1 / β) * eucSqNorm (g u - g v) ≤ eucDot (g u - g v) (u - v)`. -/
theorem hrs_convex_smooth_cocoercive {d : ℕ} {β : ℝ} (hBeta : 0 < β)
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hConv : ConvexOn ℝ Set.univ f) (hDiff : hrs_IsDiffGrad f g)
    (hSmooth : hrs_IsBetaSmooth β g) (u v : Fin d → ℝ) :
    (1 / β) * eucSqNorm (g u - g v) ≤ eucDot (g u - g v) (u - v) := by
  have hHalf : ∀ x y : Fin d → ℝ,
      (1 / (2 * β)) * eucSqNorm (g y - g x) ≤ f y - f x - eucDot (g x) (y - x) := by
    intro x y
    let φ : (Fin d → ℝ) → ℝ := fun w => f w - eucDot (g x) w
    let gφ : (Fin d → ℝ) → (Fin d → ℝ) := fun w => g w - g x
    have hDiffφ : hrs_IsDiffGrad φ gφ := by
      intro w
      have hSub := (hDiff w).sub (eucDotCLM (g x)).hasFDerivAt
      convert hSub using 1
      ext h
      simp [eucDotCLM, gφ, eucDot_sub_left]
    have hSmoothφ : hrs_IsBetaSmooth β gφ := by
      intro w₁ w₂
      have hEq : gφ w₁ - gφ w₂ = g w₁ - g w₂ := by
        ext i
        simp [gφ]
      rw [hEq]
      exact hSmooth w₁ w₂
    let y' : Fin d → ℝ := y - (1 / β) • gφ y
    have hMin : φ x ≤ φ y' := by
      have hFO := hrs_firstOrder_convex_of_convexOn hConv hDiff x y'
      dsimp only [φ]
      rw [eucDot_sub_right] at hFO
      linarith
    have hDesc := hrs_smooth_descent_le hDiffφ hSmoothφ y y'
    have hStepEq : y' - y = -(1 / β) • gφ y := by
      ext i
      simp [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hStepEq, eucDot_smul_right, eucSqNorm_smul] at hDesc
    have hSelf : eucDot (gφ y) (gφ y) = eucSqNorm (gφ y) := rfl
    rw [hSelf] at hDesc
    have hAlg : -(1 / β) * eucSqNorm (gφ y) + β / 2 * (-(1 / β)) ^ 2 * eucSqNorm (gφ y) =
        -(1 / (2 * β)) * eucSqNorm (gφ y) := by
      field_simp [hBeta.ne']
      ring
    have hDesc' : φ y' ≤ φ y - (1 / (2 * β)) * eucSqNorm (gφ y) := by
      linarith [hDesc, hAlg]
    have hPhiDiff : φ y - φ x = f y - f x - eucDot (g x) (y - x) := by
      dsimp only [φ]
      rw [eucDot_sub_right]
      ring
    dsimp only [gφ] at hDesc'
    linarith [hMin, hDesc', hPhiDiff]
  have h1 := hHalf u v
  have h2 := hHalf v u
  have hSqSymm : eucSqNorm (g v - g u) = eucSqNorm (g u - g v) := by
    have : g v - g u = -(g u - g v) := by ext i; simp
    rw [this, eucSqNorm_neg]
  have hDotSymm : eucDot (g v) (u - v) = -eucDot (g v) (v - u) := by
    have : u - v = -(v - u) := by ext i; simp
    rw [this, eucDot_neg_right]
  rw [hSqSymm] at h1
  rw [hDotSymm] at h2
  rw [eucDot_sub_left]
  have hSum : (1 / (2 * β)) * eucSqNorm (g u - g v) + (1 / (2 * β)) * eucSqNorm (g u - g v) ≤
      (f v - f u - eucDot (g u) (v - u)) + (f u - f v + eucDot (g v) (v - u)) := by
    linarith
  have hDotFlip : (f v - f u - eucDot (g u) (v - u)) + (f u - f v + eucDot (g v) (v - u)) =
      eucDot (g u) (u - v) - eucDot (g v) (u - v) := by
    have hSub : v - u = -(u - v) := by ext i; simp
    rw [hSub, eucDot_neg_right, eucDot_neg_right]
    ring
  have hHalfAdd : (1 / (2 * β)) * eucSqNorm (g u - g v) + (1 / (2 * β)) * eucSqNorm (g u - g v) =
      (1 / β) * eucSqNorm (g u - g v) := by
    field_simp [hBeta.ne']
    ring
  linarith

/-- **Hardt–Recht–Singer Lemma 3.6 (`hrs_convex_smooth_gd_nonexpansive`):**
For any `β`-smooth convex function `f` with gradient `g` and step size `0 < η ≤ 2 / β`, the
gradient step `w ↦ w - η • g w` is `1`-Lipschitz (nonexpansive). -/
theorem hrs_convex_smooth_gd_nonexpansive {d : ℕ} {β η : ℝ}
    (hBeta : 0 < β) (hEtaPos : 0 < η) (hEtaLe : η ≤ 2 / β)
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hConv : ConvexOn ℝ Set.univ f) (hDiff : hrs_IsDiffGrad f g)
    (hSmooth : hrs_IsBetaSmooth β g) (u v : Fin d → ℝ) :
    eucNorm (hrs_gradStep g η u - hrs_gradStep g η v) ≤ eucNorm (u - v) := by
  have hDiffEq : hrs_gradStep g η u - hrs_gradStep g η v = (u - v) - η • (g u - g v) := by
    ext i
    simp [hrs_gradStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hSqLe : eucSqNorm (hrs_gradStep g η u - hrs_gradStep g η v) ≤ eucSqNorm (u - v) := by
    rw [hDiffEq, eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul]
    have hCoco := hrs_convex_smooth_cocoercive hBeta hConv hDiff hSmooth u v
    rw [eucDot_comm] at hCoco
    have hGapNonneg : 0 ≤ η * (2 / β - η) * eucSqNorm (g u - g v) :=
      mul_nonneg (mul_nonneg hEtaPos.le (sub_nonneg.mpr hEtaLe)) (eucSqNorm_nonneg _)
    have hId : 2 * η * ((1 / β) * eucSqNorm (g u - g v)) - η ^ 2 * eucSqNorm (g u - g v) =
        η * (2 / β - η) * eucSqNorm (g u - g v) := by
      field_simp [hBeta.ne']
    nlinarith [hCoco, hGapNonneg, hId]
  unfold eucNorm
  exact Real.sqrt_le_sqrt hSqLe

/-- **Hardt–Recht–Singer Lemma 3.7 (`hrs_nonconvex_smooth_gd_expansive`):**
For any `β`-smooth (possibly nonconvex) map `g` and `0 ≤ η`, the gradient step `w ↦ w - η • g w`
is `(1 + η * β)`-Lipschitz. -/
theorem hrs_nonconvex_smooth_gd_expansive {d : ℕ} {β η : ℝ} (hEta : 0 ≤ η)
    {g : (Fin d → ℝ) → (Fin d → ℝ)} (hSmooth : hrs_IsBetaSmooth β g) (u v : Fin d → ℝ) :
    eucNorm (hrs_gradStep g η u - hrs_gradStep g η v) ≤ (1 + η * β) * eucNorm (u - v) := by
  have hDiffEq : hrs_gradStep g η u - hrs_gradStep g η v = (u - v) - η • (g u - g v) := by
    ext i
    simp [hrs_gradStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hDiffEq]
  calc
    eucNorm ((u - v) - η • (g u - g v))
      ≤ eucNorm (u - v) + eucNorm (η • (g u - g v)) := eucNorm_sub_le _ _
    _ = eucNorm (u - v) + η * eucNorm (g u - g v) := by
      rw [eucNorm_smul, abs_of_nonneg hEta]
    _ ≤ eucNorm (u - v) + η * (β * eucNorm (u - v)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hSmooth u v) hEta) _
    _ = (1 + η * β) * eucNorm (u - v) := by ring

/-! ## 2. Finite-Step SGD Trajectories & Uniform Example-Index Averaging -/

/-- One SGD update step at step `t` using example `s (idx t)` and step size `η t`. -/
noncomputable def hrs_sgdStep {m d : ℕ} {Z : Type*} (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (idx : ℕ → Fin m) (s : Fin m → Z) (t : ℕ) (w : Fin d → ℝ) : Fin d → ℝ :=
  hrs_gradStep (fun u => g u (s (idx t))) (η t) w

/-- `T`-step SGD trajectory starting at `w₀` (implemented via `Nat.rec` to avoid splitter helpers). -/
noncomputable def hrs_sgdIter {m d : ℕ} {Z : Type*} (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (idx : ℕ → Fin m) (s : Fin m → Z) (w₀ : Fin d → ℝ) (T : ℕ) : Fin d → ℝ :=
  Nat.rec w₀ (fun t w => hrs_sgdStep g η idx s t w) T

theorem hrs_sgdIter_zero {m d : ℕ} {Z : Type*} (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (idx : ℕ → Fin m) (s : Fin m → Z) (w₀ : Fin d → ℝ) :
    hrs_sgdIter g η idx s w₀ 0 = w₀ := rfl

theorem hrs_sgdIter_succ {m d : ℕ} {Z : Type*} (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (idx : ℕ → Fin m) (s : Fin m → Z) (w₀ : Fin d → ℝ) (t : ℕ) :
    hrs_sgdIter g η idx s w₀ (t + 1) =
      hrs_sgdStep g η idx s t (hrs_sgdIter g η idx s w₀ t) := rfl

/-- Extend a finite index tuple `idx : Fin T → Fin m` (`1 ≤ m`) to `ℕ → Fin m`. -/
def hrs_extendIdx {m T : ℕ} (hm : 1 ≤ m) (idx : Fin T → Fin m) (t : ℕ) : Fin m :=
  if h : t < T then idx ⟨t, h⟩ else ⟨0, hm⟩

/-- `T`-step SGD trajectory parameterized by a finite uniform index schedule `idx : Fin T → Fin m`. -/
noncomputable def hrs_sgdIterFin {m d T : ℕ} {Z : Type*} (hm : 1 ≤ m)
    (g : (Fin d → ℝ) → Z → (Fin d → ℝ)) (η : ℕ → ℝ) (idx : Fin T → Fin m)
    (s : Fin m → Z) (w₀ : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  hrs_sgdIter g η (hrs_extendIdx hm idx) s w₀ t

/-- Uniformly averaged `T`-step SGD parameter output `(1 / m^T) ∑ idx, w_T(idx, s)`. -/
noncomputable def hrs_sgdAvg {m d : ℕ} {Z : Type*} (hm : 1 ≤ m)
    (g : (Fin d → ℝ) → Z → (Fin d → ℝ)) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (T : ℕ)
    (s : Fin m → Z) : Fin d → ℝ :=
  ((1 : ℝ) / ((m : ℝ) ^ T)) • ∑ idx : Fin T → Fin m, hrs_sgdIterFin hm g η idx s w₀ T

/-- Involution on `Fin m` swapping `a` and `b`. -/
def hrs_swapFin {m : ℕ} (a b x : Fin m) : Fin m :=
  if x = a then b else if x = b then a else x

theorem hrs_swapFin_invol {m : ℕ} (a b x : Fin m) :
    hrs_swapFin a b (hrs_swapFin a b x) = x := by
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp [hrs_swapFin]
    · simp [hrs_swapFin]
  · by_cases hxb : x = b
    · subst hxb
      simp [hrs_swapFin, hxa]
    · simp [hrs_swapFin, hxa, hxb]

/-- Exact uniform expectation of an indicator at step `t₀ : Fin T` over `idx : Fin T → Fin m`. -/
theorem hrs_uniform_idx_hit_prob {m T : ℕ} (hm : 1 ≤ m) (t₀ : Fin T) (i₀ : Fin m) (c : ℝ) :
    (∑ idx : Fin T → Fin m, (if idx t₀ = i₀ then c else (0 : ℝ))) / ((m : ℝ) ^ T) = c / m := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmPowPos : (0 : ℝ) < (m : ℝ) ^ T := pow_pos hmPos T
  let countHit : Fin m → ℕ := fun a => (Finset.univ.filter fun idx : Fin T → Fin m => idx t₀ = a).card
  have hCardEq : ∀ a b : Fin m, countHit a = countHit b := by
    intro a b
    refine Finset.card_bij
      (fun idx _ => fun k => if k = t₀ then hrs_swapFin a b (idx t₀) else idx k)
      (fun idx hidx => ?_) (fun idx₁ _ idx₂ _ hEq => ?_) (fun idx' hidx' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      simp [hidx, hrs_swapFin]
    · funext k
      have hk := congrFun hEq k
      by_cases hkt : k = t₀
      · subst hkt
        simp only [ite_true] at hk
        have := congrArg (hrs_swapFin a b) hk
        rwa [hrs_swapFin_invol, hrs_swapFin_invol] at this
      · simpa [hkt] using hk
    · refine ⟨fun k => if k = t₀ then hrs_swapFin a b (idx' t₀) else idx' k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx' ⊢
        simp [hidx', hrs_swapFin]
      · funext k
        by_cases hkt : k = t₀
        · subst hkt
          simp [hrs_swapFin_invol]
        · simp [hkt]
  have hSumCards : ∑ a : Fin m, countHit a = m ^ T := by
    have hFib := Finset.card_eq_sum_card_fiberwise (f := fun idx : Fin T → Fin m => idx t₀)
      (s := (Finset.univ : Finset (Fin T → Fin m))) (t := (Finset.univ : Finset (Fin m)))
      (fun _ _ => Finset.mem_univ _)
    have hAll : (Finset.univ : Finset (Fin T → Fin m)).card = m ^ T := by
      simp
    rw [hAll] at hFib
    exact hFib.symm
  have hConstSum : ∑ _a : Fin m, countHit i₀ = m ^ T := by
    calc
      ∑ _a : Fin m, countHit i₀ = ∑ a : Fin m, countHit a :=
        Finset.sum_congr rfl fun a _ => hCardEq i₀ a
      _ = m ^ T := hSumCards
  have hMulCard : m * countHit i₀ = m ^ T := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hConstSum
  have hSumIte : (∑ idx : Fin T → Fin m, (if idx t₀ = i₀ then c else (0 : ℝ))) =
      (countHit i₀ : ℝ) * c := by
    rw [← Finset.sum_filter]
    simp [countHit, Finset.sum_const, nsmul_eq_mul]
  rw [hSumIte]
  have hMulReal : (m : ℝ) * (countHit i₀ : ℝ) = (m : ℝ) ^ T := by
    exact_mod_cast hMulCard
  rw [div_eq_div_iff hmPowPos.ne' hmPos.ne']
  calc
    (countHit i₀ : ℝ) * c * (m : ℝ) = c * ((m : ℝ) * (countHit i₀ : ℝ)) := by ring
    _ = c * (m : ℝ) ^ T := by rw [hMulReal]

/-- Coordinate-swap decomposition of `expectedGenGap D A ℓ` using
`UniformStability.measurePreserving_swapSampleAt`. -/
theorem hrs_expectedGenGap_eq_swap_sum {m : ℕ} {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ) (M : ℝ)
    (hMeas : Measurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2))
    (hBound : ∀ s z, ℓ (A s) z ∈ Set.Icc 0 M) :
    expectedGenGap D A ℓ =
      (∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)) / m := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
  have hIntProd : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2) ((draws D m).prod D) :=
    Integrable.of_mem_Icc 0 M hMeas.aemeasurable (ae_of_all _ fun p => hBound p.1 p.2)
  have hIntRisk : Integrable (fun s => risk D (ℓ (A s))) (draws D m) := by
    simpa [risk] using hIntProd.integral_prod_left
  have hCoordMeas : ∀ i : Fin m, Measurable (fun s : Fin m → Z => ℓ (A s) (s i)) := fun i =>
    hMeas.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hCoordInt : ∀ i : Fin m, Integrable (fun s : Fin m → Z => ℓ (A s) (s i)) (draws D m) :=
    fun i => Integrable.of_mem_Icc 0 M (hCoordMeas i).aemeasurable (ae_of_all _ fun s => hBound s (s i))
  have hIntEmp : Integrable (fun s => empRisk s (ℓ (A s))) (draws D m) := by
    unfold empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hCoordInt i).div_const (m : ℝ)
  unfold expectedGenGap
  rw [integral_sub hIntRisk hIntEmp]
  have hExpRisk : ∫ s, risk D (ℓ (A s)) ∂(draws D m) =
      ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) :=
    (integral_prod _ hIntProd).symm
  have hExpEmp : ∫ s, empRisk s (ℓ (A s)) ∂(draws D m) =
      (∑ i : Fin m, ∫ s, ℓ (A s) (s i) ∂(draws D m)) / m := by
    unfold empRisk
    rw [integral_div, integral_finsetSum Finset.univ fun i _ => hCoordInt i]
  have hTermSwap : ∀ i : Fin m, ∫ s, ℓ (A s) (s i) ∂(draws D m) =
      ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
    intro i
    have hConstProd : ∫ s, ℓ (A s) (s i) ∂(draws D m) =
        ∫ p : (Fin m → Z) × Z, ℓ (A p.1) (p.1 i) ∂((draws D m).prod D) := by
      have hInt1 : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) (p.1 i)) ((draws D m).prod D) :=
        (hCoordInt i).comp_fst D
      rw [integral_prod _ hInt1]
      simp [integral_const]
    rw [hConstProd]
    have hmp := measurePreserving_swapSampleAt D i
    have hMeasSwap : AEStronglyMeasurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) (p.1 i))
        (Measure.map (swapSampleAt i) ((draws D m).prod D)) := by
      rw [hmp.map_eq]
      exact ((hCoordMeas i).comp measurable_fst).aestronglyMeasurable
    have hMapInt : ∫ p : (Fin m → Z) × Z, ℓ (A p.1) (p.1 i)
        ∂(Measure.map (swapSampleAt i) ((draws D m).prod D)) =
        ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
      rw [integral_map (swapSampleAt_measurable i).aemeasurable hMeasSwap]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp [swapSampleAt, replaceAt, Function.update]
    rw [hmp.map_eq] at hMapInt
    exact hMapInt
  have hIntSwapped : ∀ i : Fin m, Integrable
      (fun p : (Fin m → Z) × Z => ℓ (A (replaceAt p.1 i p.2)) p.2)
      ((draws D m).prod D) := by
    intro i
    have hMap : Measurable (fun p : (Fin m → Z) × Z => (replaceAt p.1 i p.2, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [replaceAt, Function.update] using measurable_snd
      · simpa [replaceAt, Function.update, hj] using (measurable_pi_apply j).comp measurable_fst
    exact Integrable.of_mem_Icc 0 M (hMeas.comp hMap).aemeasurable
      (ae_of_all _ fun p => hBound (replaceAt p.1 i p.2) p.2)
  rw [hExpRisk, hExpEmp]
  have hSumConst : (∑ _i : Fin m, ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D)) =
      (m : ℝ) * ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hSumDiff : (∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
      (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)) =
      (m : ℝ) * ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) -
        ∑ i : Fin m, ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
    have hSub : ∀ i : Fin m, ∫ p : (Fin m → Z) × Z,
        (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D) =
        ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) -
          ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) :=
      fun i => integral_sub hIntProd (hIntSwapped i)
    rw [Finset.sum_congr rfl fun i _ => hSub i, Finset.sum_sub_distrib, hSumConst]
  simp_rw [hTermSwap]
  rw [hSumDiff, sub_div, mul_div_cancel_left₀ _ hmNe]

/-- Expected generalization gap bound for a finitely randomized learner `A : Ω → (Fin m → Z) → H`
given uniform replace-one expected loss stability `≤ β_stab`. -/
theorem hrs_randomized_stability_expected_gen_gap_le {m : ℕ} {Ω Z H : Type*}
    [Fintype Ω] [Nonempty Ω] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (A : Ω → (Fin m → Z) → H) (ℓ : H → Z → ℝ) (βStab M : ℝ)
    (hMeas : ∀ ω : Ω, Measurable (fun p : (Fin m → Z) × Z => ℓ (A ω p.1) p.2))
    (hBound : ∀ ω s z, ℓ (A ω s) z ∈ Set.Icc 0 M)
    (hStable : ∀ (s : Fin m → Z) (i : Fin m) (z' z : Z),
      (∑ ω : Ω, |ℓ (A ω s) z - ℓ (A ω (replaceAt s i z')) z|) / (Fintype.card Ω : ℝ) ≤ βStab) :
    |(∑ ω : Ω, expectedGenGap D (A ω) ℓ) / (Fintype.card Ω : ℝ)| ≤ βStab := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hCardPos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hCardNe : (Fintype.card Ω : ℝ) ≠ 0 := hCardPos.ne'
  have hGapEq : ∀ ω : Ω, expectedGenGap D (A ω) ℓ =
      (∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)) / m :=
    fun ω => hrs_expectedGenGap_eq_swap_sum D hm (A ω) ℓ M (hMeas ω) (hBound ω)
  have hIntDiff : ∀ (ω : Ω) (i : Fin m),
      Integrable (fun p : (Fin m → Z) × Z =>
        ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2) ((draws D m).prod D) := by
    intro ω i
    have h1 : Integrable (fun p : (Fin m → Z) × Z => ℓ (A ω p.1) p.2) ((draws D m).prod D) :=
      Integrable.of_mem_Icc 0 M (hMeas ω).aemeasurable (ae_of_all _ fun p => hBound ω p.1 p.2)
    have hMap : Measurable (fun p : (Fin m → Z) × Z => (replaceAt p.1 i p.2, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      refine measurable_pi_iff.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [replaceAt, Function.update] using measurable_snd
      · simpa [replaceAt, Function.update, hj] using (measurable_pi_apply j).comp measurable_fst
    have h2 : Integrable (fun p : (Fin m → Z) × Z =>
        ℓ (A ω (replaceAt p.1 i p.2)) p.2) ((draws D m).prod D) :=
      Integrable.of_mem_Icc 0 M ((hMeas ω).comp hMap).aemeasurable
        (ae_of_all _ fun p => hBound ω (replaceAt p.1 i p.2) p.2)
    exact h1.sub h2
  have hAvgEq : (∑ ω : Ω, expectedGenGap D (A ω) ℓ) / (Fintype.card Ω : ℝ) =
      (∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        ((∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)) / (Fintype.card Ω : ℝ))
          ∂((draws D m).prod D)) / m := by
    simp_rw [hGapEq, ← Finset.sum_div]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), div_div,
      mul_comm (m : ℝ) (Fintype.card Ω : ℝ), ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum Finset.univ fun ω _ => hIntDiff ω i, integral_div]
  have hPointAbs : ∀ (i : Fin m) (p : (Fin m → Z) × Z),
      |(∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)) / (Fintype.card Ω : ℝ)| ≤
        βStab := by
    intro i p
    rw [abs_div, abs_of_pos hCardPos]
    calc
      |∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)| / (Fintype.card Ω : ℝ)
        ≤ (∑ ω : Ω, |ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2|) /
            (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hCardPos.le
      _ ≤ βStab := hStable p.1 i p.2 p.2
  rw [hAvgEq, abs_div, abs_of_pos hmPos, div_le_iff₀ hmPos]
  calc
    |∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        ((∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)) / (Fintype.card Ω : ℝ))
          ∂((draws D m).prod D)|
      ≤ ∑ i : Fin m, |∫ p : (Fin m → Z) × Z,
          ((∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)) / (Fintype.card Ω : ℝ))
            ∂((draws D m).prod D)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
          |(∑ ω : Ω, (ℓ (A ω p.1) p.2 - ℓ (A ω (replaceAt p.1 i p.2)) p.2)) / (Fintype.card Ω : ℝ)|
            ∂((draws D m).prod D) :=
        Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
    _ ≤ ∑ _i : Fin m, ∫ _p : (Fin m → Z) × Z, βStab ∂((draws D m).prod D) :=
        Finset.sum_le_sum fun i _ => integral_mono_of_nonneg
          (ae_of_all _ fun _ => abs_nonneg _) (integrable_const βStab)
          (ae_of_all _ fun p => hPointAbs i p)
    _ = βStab * m := by simp [integral_const, nsmul_eq_mul, mul_comm]

/-! ## 3. Convex Smooth `T`-Step SGD Stability (HRS Theorem 3.8) -/

/-- Named result record for `hrs_convex_sgd_expected_stability` (avoids long `∧`-chains). -/
structure hrs_ConvexSGDStabilityResult {m d : ℕ} (T : ℕ) {Z : Type*} (hm : 1 ≤ m)
    [MeasurableSpace Z] (D : Measure Z)
    (ℓ : (Fin d → ℝ) → Z → ℝ) (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (L : ℝ) : Prop where
  pathwise_param_stability :
    ∀ (idx : ℕ → Fin m) (s : Fin m → Z) (i₀ : Fin m) (z' : Z),
      eucNorm (hrs_sgdIter g η idx s w₀ T - hrs_sgdIter g η idx (replaceAt s i₀ z') w₀ T) ≤
        ∑ t ∈ Finset.range T, (if idx t = i₀ then 2 * η t * L else 0)
  expected_loss_stability :
    ∀ (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t
  avg_uniform_stability :
    IsUniformlyStable (hrs_sgdAvg hm g η w₀ T) ℓ ((2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t)
  avg_expected_gen_gap_le :
    |expectedGenGap D (hrs_sgdAvg hm g η w₀ T) ℓ| ≤
      (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t
  randomized_expected_gen_gap_le :
    |(∑ idx : Fin T → Fin m,
      expectedGenGap D (fun s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ) / ((m : ℝ) ^ T)| ≤
      (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t

/-- **Hardt–Recht–Singer Theorem 3.8 (`hrs_convex_sgd_expected_stability`):**
For `β`-smooth `L`-Lipschitz convex losses and step sizes `0 < η t ≤ 2 / β`, `T`-step SGD has
replace-one expected loss stability `≤ (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t`, yielding both
averaged-iterate uniform stability via `UniformStability.uniform_stability_expected_gen_gap_le` and
randomized expected generalization gap control. -/
theorem hrs_convex_sgd_expected_stability {m d T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (ℓ : (Fin d → ℝ) → Z → ℝ) (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (β L M : ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (hBeta : 0 < β) (hL : 0 ≤ L)
    (hEtaPos : ∀ t : ℕ, 0 < η t) (hEtaLe : ∀ t : ℕ, η t ≤ 2 / β)
    (hConv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w => ℓ w z))
    (hDiff : ∀ z : Z, hrs_IsDiffGrad (fun w => ℓ w z) (fun w => g w z))
    (hSmooth : ∀ z : Z, hrs_IsBetaSmooth β (fun w => g w z))
    (hGradBound : ∀ (w : Fin d → ℝ) (z : Z), eucNorm (g w z) ≤ L)
    (hLip : ∀ (w₁ w₂ : Fin d → ℝ) (z : Z), |ℓ w₁ z - ℓ w₂ z| ≤ L * eucNorm (w₁ - w₂))
    (hMeasIdx : ∀ idx : Fin T → Fin m,
      Measurable (fun p : (Fin m → Z) × Z => ℓ (hrs_sgdIterFin hm g η idx p.1 w₀ T) p.2))
    (hMeasAvg :
      Measurable (fun p : (Fin m → Z) × Z => ℓ (hrs_sgdAvg hm g η w₀ T p.1) p.2))
    (hBound : ∀ (w : Fin d → ℝ) (z : Z), ℓ w z ∈ Set.Icc 0 M) :
    hrs_ConvexSGDStabilityResult T hm D ℓ g η w₀ L := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmPowPos : (0 : ℝ) < (m : ℝ) ^ T := pow_pos hmPos T
  have hPath : ∀ (idx : ℕ → Fin m) (s : Fin m → Z) (i₀ : Fin m) (z' : Z) (K : ℕ),
      eucNorm (hrs_sgdIter g η idx s w₀ K - hrs_sgdIter g η idx (replaceAt s i₀ z') w₀ K) ≤
        ∑ t ∈ Finset.range K, (if idx t = i₀ then 2 * η t * L else 0) := by
    intro idx s i₀ z' K
    induction K with
    | zero =>
      simp [hrs_sgdIter_zero, eucNorm_zero]
    | succ K ih =>
      rw [hrs_sgdIter_succ, hrs_sgdIter_succ, Finset.sum_range_succ]
      unfold hrs_sgdStep
      by_cases hHit : idx K = i₀
      · have hStepExp :
            eucNorm (hrs_gradStep (fun u => g u (s (idx K))) (η K) (hrs_sgdIter g η idx s w₀ K) -
              hrs_gradStep (fun u => g u (replaceAt s i₀ z' (idx K))) (η K)
                (hrs_sgdIter g η idx (replaceAt s i₀ z') w₀ K)) ≤
              eucNorm (hrs_sgdIter g η idx s w₀ K -
                hrs_sgdIter g η idx (replaceAt s i₀ z') w₀ K) + 2 * η K * L := by
          let u := hrs_sgdIter g η idx s w₀ K
          let v := hrs_sgdIter g η idx (replaceAt s i₀ z') w₀ K
          have hEq : hrs_gradStep (fun w => g w (s (idx K))) (η K) u -
                hrs_gradStep (fun w => g w (replaceAt s i₀ z' (idx K))) (η K) v =
              (u - v) - η K • (g u (s (idx K)) - g v (replaceAt s i₀ z' (idx K))) := by
            ext j
            simp [hrs_gradStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hEq]
          calc
            eucNorm ((u - v) - η K • (g u (s (idx K)) - g v (replaceAt s i₀ z' (idx K))))
              ≤ eucNorm (u - v) +
                  eucNorm (η K • (g u (s (idx K)) - g v (replaceAt s i₀ z' (idx K)))) :=
                eucNorm_sub_le _ _
            _ = eucNorm (u - v) +
                  η K * eucNorm (g u (s (idx K)) - g v (replaceAt s i₀ z' (idx K))) := by
                rw [eucNorm_smul, abs_of_nonneg (hEtaPos K).le]
            _ ≤ eucNorm (u - v) +
                  η K * (eucNorm (g u (s (idx K))) + eucNorm (g v (replaceAt s i₀ z' (idx K)))) := by
                refine add_le_add_right (mul_le_mul_of_nonneg_left (eucNorm_sub_le _ _) (hEtaPos K).le) _
            _ ≤ eucNorm (u - v) + η K * (L + L) := by
                refine add_le_add_right (mul_le_mul_of_nonneg_left
                  (add_le_add (hGradBound u _) (hGradBound v _)) (hEtaPos K).le) _
            _ = eucNorm (u - v) + 2 * η K * L := by ring
        rw [if_pos hHit]
        linarith
      · have hSame : replaceAt s i₀ z' (idx K) = s (idx K) := by
          simp [replaceAt, Function.update, hHit]
        rw [hSame, if_neg hHit, add_zero]
        exact (hrs_convex_smooth_gd_nonexpansive hBeta (hEtaPos K) (hEtaLe K)
          (hConv (s (idx K))) (hDiff (s (idx K))) (hSmooth (s (idx K))) _ _).trans ih
  have hParamAvg : ∀ (s : Fin m → Z) (i₀ : Fin m) (z' : Z),
      (∑ idx : Fin T → Fin m,
        eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
          hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T)) / ((m : ℝ) ^ T) ≤
        (2 * L / m) * ∑ t ∈ Finset.range T, η t := by
    intro s i₀ z'
    have hPoint : ∀ idx : Fin T → Fin m,
        eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
          hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) ≤
          ∑ t : Fin T, (if idx t = i₀ then 2 * η t.1 * L else 0) := by
      intro idx
      have hP := hPath (hrs_extendIdx hm idx) s i₀ z' T
      have hSumEq : (∑ t ∈ Finset.range T, (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0)) =
          ∑ t : Fin T, (if idx t = i₀ then 2 * η t.1 * L else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [hrs_extendIdx, t.isLt]
      rwa [hSumEq] at hP
    calc
      (∑ idx : Fin T → Fin m,
          eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
            hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T)) / ((m : ℝ) ^ T)
        ≤ (∑ idx : Fin T → Fin m, ∑ t : Fin T, (if idx t = i₀ then 2 * η t.1 * L else 0)) /
            ((m : ℝ) ^ T) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hPoint idx) hmPowPos.le
      _ = ∑ t : Fin T,
            (∑ idx : Fin T → Fin m, (if idx t = i₀ then 2 * η t.1 * L else 0)) / ((m : ℝ) ^ T) := by
          rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ t : Fin T, (2 * η t.1 * L) / m := by
          refine Finset.sum_congr rfl fun t _ => hrs_uniform_idx_hit_prob hm t i₀ _
      _ = (2 * L / m) * ∑ t ∈ Finset.range T, η t := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
  have hLossAvg : ∀ (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t := by
    intro s i₀ z' z
    calc
      (∑ idx : Fin T → Fin m,
          |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
            ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T)
        ≤ (∑ idx : Fin T → Fin m, L * eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
            hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T)) / ((m : ℝ) ^ T) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hLip _ _ z) hmPowPos.le
      _ = L * ((∑ idx : Fin T → Fin m, eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
            hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T)) / ((m : ℝ) ^ T)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ L * ((2 * L / m) * ∑ t ∈ Finset.range T, η t) :=
          mul_le_mul_of_nonneg_left (hParamAvg s i₀ z') hL
      _ = (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t := by ring
  have hAvgUnif : IsUniformlyStable (hrs_sgdAvg hm g η w₀ T) ℓ
      ((2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t) := by
    intro s i₀ z' z
    let sumVec : Fin d → ℝ := ∑ idx : Fin T → Fin m,
      (hrs_sgdIterFin hm g η idx s w₀ T - hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T)
    have hDiffEq : hrs_sgdAvg hm g η w₀ T s - hrs_sgdAvg hm g η w₀ T (replaceAt s i₀ z') =
        ((1 : ℝ) / ((m : ℝ) ^ T)) • sumVec := by
      ext j
      simp only [hrs_sgdAvg, sumVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_sub_distrib]
      ring
    have hSumNorm : eucNorm sumVec ≤ ∑ idx : Fin T → Fin m,
        eucNorm (hrs_sgdIterFin hm g η idx s w₀ T -
          hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) := by
      dsimp only [sumVec]
      induction (Finset.univ : Finset (Fin T → Fin m)) using Finset.induction_on with
      | empty => simp [eucNorm_zero]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (eucNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have hAvgNorm : eucNorm (hrs_sgdAvg hm g η w₀ T s - hrs_sgdAvg hm g η w₀ T (replaceAt s i₀ z')) ≤
        (2 * L / m) * ∑ t ∈ Finset.range T, η t := by
      rw [hDiffEq, eucNorm_smul, abs_of_nonneg (div_nonneg zero_le_one hmPowPos.le), one_div_mul_eq_div]
      exact (div_le_div_of_nonneg_right hSumNorm hmPowPos.le).trans (hParamAvg s i₀ z')
    calc
      |ℓ (hrs_sgdAvg hm g η w₀ T s) z - ℓ (hrs_sgdAvg hm g η w₀ T (replaceAt s i₀ z')) z|
        ≤ L * eucNorm (hrs_sgdAvg hm g η w₀ T s - hrs_sgdAvg hm g η w₀ T (replaceAt s i₀ z')) :=
          hLip _ _ z
      _ ≤ L * ((2 * L / m) * ∑ t ∈ Finset.range T, η t) :=
          mul_le_mul_of_nonneg_left hAvgNorm hL
      _ = (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t := by ring
  have hAvgGap : |expectedGenGap D (hrs_sgdAvg hm g η w₀ T) ℓ| ≤
      (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t :=
    uniform_stability_expected_gen_gap_le D hm (hrs_sgdAvg hm g η w₀ T) ℓ
      ((2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t) M hMeasAvg (fun s z => hBound _ z) hAvgUnif
  have hRandGap : |(∑ idx : Fin T → Fin m,
      expectedGenGap D (fun s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ) / ((m : ℝ) ^ T)| ≤
      (2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hCard : (Fintype.card (Fin T → Fin m) : ℝ) = (m : ℝ) ^ T := by
      simp
    rw [← hCard]
    refine hrs_randomized_stability_expected_gen_gap_le D hm
      (fun idx s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ
      ((2 * L ^ 2 / m) * ∑ t ∈ Finset.range T, η t) M hMeasIdx (fun _ _ z => hBound _ z) ?_
    intro s i₀ z' z
    rw [hCard]
    exact hLossAvg s i₀ z' z
  exact ⟨fun idx s i₀ z' => hPath idx s i₀ z' T, hLossAvg, hAvgUnif, hAvgGap, hRandGap⟩

/-! ## 4. Nonconvex `T`-Step SGD Burn-In Stability (HRS Theorem 3.12) -/

/-- Named result record for `hrs_nonconvex_sgd_burnin_stability` (Hardt–Recht–Singer Theorem 3.12). -/
structure hrs_NonconvexSGDBurninResult {m d : ℕ} (T : ℕ) {Z : Type*} (hm : 1 ≤ m)
    [MeasurableSpace Z] (D : Measure Z)
    (ℓ : (Fin d → ℝ) → Z → ℝ) (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (β L c : ℝ) : Prop where
  burnin_expected_stability :
    ∀ (t₀ : ℕ) (_ : t₀ ≤ T) (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (t₀ : ℝ) / m +
          (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
            η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β)
  finite_step_expected_stability :
    ∀ (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m
  randomized_expected_gen_gap_le :
    |(∑ idx : Fin T → Fin m,
      expectedGenGap D (fun s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ) / ((m : ℝ) ^ T)| ≤
      (2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m

/-- Product monotonicity on nonnegative functions over `Finset`. -/
theorem hrs_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans hfga
    have hSub : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hSub
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hga

/-- Inserting the top endpoint `k` into `Finset.Ico a k` for `a ≤ k`. -/
theorem hrs_Ico_succ_top {a k : ℕ} (hak : a ≤ k) :
    Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

/-- Sum over `Finset.Ico a (k + 1)` splits off the top term `k`. -/
theorem hrs_sum_Ico_succ_top (f : ℕ → ℝ) {a k : ℕ} (hak : a ≤ k) :
    ∑ t ∈ Finset.Ico a (k + 1), f t = (∑ t ∈ Finset.Ico a k, f t) + f k := by
  rw [hrs_Ico_succ_top hak, Finset.sum_insert (by simp [Finset.mem_Ico]), add_comm]

/-- Product over `Finset.Ico a (k + 1)` splits off the top term `k`. -/
theorem hrs_prod_Ico_succ_top (f : ℕ → ℝ) {a k : ℕ} (hak : a ≤ k) :
    ∏ t ∈ Finset.Ico a (k + 1), f t = (∏ t ∈ Finset.Ico a k, f t) * f k := by
  rw [hrs_Ico_succ_top hak, Finset.prod_insert (by simp [Finset.mem_Ico]), mul_comm]

/-- Product of exponentials equals exponential of the sum. -/
theorem hrs_prod_exp_eq_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ r ∈ s, Real.exp (f r) = Real.exp (∑ r ∈ s, f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.exp_add]

/-- Telescoping sum over `Finset.Ico a b` for `a ≤ b`. -/
theorem hrs_sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    simp
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab hEq)
      rw [hrs_sum_Ico_succ_top _ hab', ih hab']
      ring

/-- Elementary telescoping bound `1 / (k + 1) ≤ log (k + 1) - log k` for `1 ≤ k`. -/
theorem hrs_inv_succ_le_log_diff {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1Pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hLog := Real.log_le_sub_one_of_pos (div_pos hkPos hk1Pos)
  rw [Real.log_div hkPos.ne' hk1Pos.ne'] at hLog
  have hEq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
    field_simp [hk1Pos.ne']
    ring
  linarith

/-- Telescoping power-law tail bound `(k + 1) ^ (-(p + 1)) ≤ (1 / p) * (k ^ (-p) - (k + 1) ^ (-p))`
for `1 ≤ k` and `0 < p` via 1D MVT (`exists_hasDerivAt_eq_slope`). -/
theorem hrs_rpow_succ_le_diff {k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp : 0 < p) :
    ((k : ℝ) + 1) ^ (-(p + 1)) ≤
      (1 / p) * ((k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)) := by
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1Pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let F : ℝ → ℝ := fun x => -(1 / p) * x ^ (-p)
  let F' : ℝ → ℝ := fun x => x ^ (-(p + 1))
  have hDeriv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt F (F' x) x := by
    intro x hx
    have hxPos : 0 < x := lt_of_lt_of_le hkPos hx.1
    have hPow := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hxPos.ne')
    have hScaled := hPow.const_mul (-(1 / p))
    convert hScaled using 1
    dsimp only [F']
    have hMul : -(1 / p) * (-p * x ^ (-p - 1)) = x ^ (-(p + 1)) := by
      have hExp : -p - 1 = -(p + 1) := by ring
      rw [hExp]
      field_simp [hp.ne']
    exact hMul.symm
  have hCont : ContinuousOn F (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro x hx
    exact (hDeriv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξMem, hSlope⟩ :=
    exists_hasDerivAt_eq_slope F F' (by linarith : (k : ℝ) < (k : ℝ) + 1) hCont
      (fun x hx => hDeriv x ⟨hx.1.le, hx.2.le⟩)
  have hξPos : 0 < ξ := lt_trans hkPos hξMem.1
  have hPowLe : ξ ^ (p + 1) ≤ ((k : ℝ) + 1) ^ (p + 1) :=
    Real.rpow_le_rpow hξPos.le hξMem.2.le (by linarith)
  have hPowPos : 0 < ξ ^ (p + 1) := Real.rpow_pos_of_pos hξPos _
  have hInvLe : (((k : ℝ) + 1) ^ (p + 1))⁻¹ ≤ (ξ ^ (p + 1))⁻¹ :=
    inv_anti₀ hPowPos hPowLe
  rw [← Real.rpow_neg hk1Pos.le, ← Real.rpow_neg hξPos.le] at hInvLe
  have hSlopeVal : F' ξ = (1 / p) * ((k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)) := by
    rw [hSlope]
    dsimp only [F]
    have hDen : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    rw [hDen, div_one]
    ring
  exact hInvLe.trans_eq hSlopeVal

/-- **Hardt–Recht–Singer Theorem 3.12 (`hrs_nonconvex_sgd_burnin_stability`):**
For `β`-smooth `L`-Lipschitz `[0, 1]`-bounded nonconvex loss and decaying step sizes
`0 ≤ η t ≤ c / (t + 1)` (`c > 0`, `β > 0`), `T`-step SGD (`1 ≤ T`) satisfies the burn-in
stability inequality for every `t₀ ≤ T` and achieves the explicit `O(T^(c*β / (c*β + 1)) / m)`
finite-step generalization bound. -/
theorem hrs_nonconvex_sgd_burnin_stability {m d T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m) (hT : 1 ≤ T)
    (ℓ : (Fin d → ℝ) → Z → ℝ) (g : (Fin d → ℝ) → Z → (Fin d → ℝ))
    (β L c : ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (hBeta : 0 < β) (hL : 0 ≤ L) (hc : 0 < c)
    (hEtaNonneg : ∀ t : ℕ, 0 ≤ η t) (hEtaDecay : ∀ t : ℕ, η t ≤ c / ((t : ℝ) + 1))
    (hSmooth : ∀ z : Z, hrs_IsBetaSmooth β (fun w => g w z))
    (hGradBound : ∀ (w : Fin d → ℝ) (z : Z), eucNorm (g w z) ≤ L)
    (hLip : ∀ (w₁ w₂ : Fin d → ℝ) (z : Z), |ℓ w₁ z - ℓ w₂ z| ≤ L * eucNorm (w₁ - w₂))
    (hMeasIdx : ∀ idx : Fin T → Fin m,
      Measurable (fun p : (Fin m → Z) × Z => ℓ (hrs_sgdIterFin hm g η idx p.1 w₀ T) p.2))
    (hBound01 : ∀ (w : Fin d → ℝ) (z : Z), ℓ w z ∈ Set.Icc 0 1) :
    hrs_NonconvexSGDBurninResult T hm D ℓ g η w₀ β L c := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmPowPos : (0 : ℝ) < (m : ℝ) ^ T := pow_pos hmPos T
  have hBurnin : ∀ (t₀ : ℕ) (ht₀T : t₀ ≤ T) (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (t₀ : ℝ) / m +
          (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
            η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
    intro t₀ ht₀T s i₀ z' z
    let badIdx : (Fin T → Fin m) → Prop :=
      fun idx => ∃ t : ℕ, ∃ ht : t < t₀, idx ⟨t, ht.trans_le ht₀T⟩ = i₀
    have hCleanPrefix : ∀ (idx : Fin T → Fin m), ¬ badIdx idx → ∀ k : ℕ, k ≤ t₀ →
        hrs_sgdIterFin hm g η idx s w₀ k =
          hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ k := by
      intro idx hClean k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hkLt : k < t₀ := hk
        have hEqPrev := ih hkLt.le
        change hrs_sgdStep g η (hrs_extendIdx hm idx) s k
            (hrs_sgdIterFin hm g η idx s w₀ k) =
          hrs_sgdStep g η (hrs_extendIdx hm idx) (replaceAt s i₀ z') k
            (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ k)
        have hNotHit : idx ⟨k, hkLt.trans_le ht₀T⟩ ≠ i₀ := fun h => hClean ⟨k, hkLt, h⟩
        have hSampleEq : replaceAt s i₀ z' (hrs_extendIdx hm idx k) = s (hrs_extendIdx hm idx k) := by
          simp [hrs_extendIdx, hkLt.trans_le ht₀T, replaceAt, Function.update, hNotHit]
        unfold hrs_sgdStep
        rw [hEqPrev, hSampleEq]
    have hCleanBound : ∀ (idx : Fin T → Fin m), ¬ badIdx idx → ∀ k : ℕ, t₀ ≤ k → k ≤ T →
        eucNorm (hrs_sgdIterFin hm g η idx s w₀ k -
          hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ k) ≤
          ∑ t ∈ Finset.Ico t₀ k,
            (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0) *
              ∏ r ∈ Finset.Ico (t + 1) k, (1 + η r * β) := by
      intro idx hClean k hkGe hkLe
      induction k with
      | zero =>
        have ht0Zero : t₀ = 0 := Nat.le_zero.mp hkGe
        subst ht0Zero
        simp [hrs_sgdIterFin, hrs_sgdIter_zero, eucNorm_zero]
      | succ k ih =>
        by_cases hEq : t₀ = k + 1
        · subst hEq
          rw [hCleanPrefix idx hClean (k + 1) le_rfl, sub_self, eucNorm_zero]
          simp
        · have hkGe' : t₀ ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hkGe hEq)
          have hkLe' : k ≤ T := Nat.le_of_succ_le hkLe
          have hIH := ih hkGe' hkLe'
          let u := hrs_sgdIterFin hm g η idx s w₀ k
          let v := hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ k
          let stepInd : ℝ := if hrs_extendIdx hm idx k = i₀ then 2 * η k * L else 0
          have hOneStep : eucNorm (hrs_sgdIterFin hm g η idx s w₀ (k + 1) -
                hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ (k + 1)) ≤
              (1 + η k * β) * eucNorm (u - v) + stepInd := by
            change eucNorm (hrs_sgdStep g η (hrs_extendIdx hm idx) s k u -
              hrs_sgdStep g η (hrs_extendIdx hm idx) (replaceAt s i₀ z') k v) ≤ _
            unfold hrs_sgdStep
            by_cases hHit : hrs_extendIdx hm idx k = i₀
            · have hEqDiff : hrs_gradStep (fun w => g w (s (hrs_extendIdx hm idx k))) (η k) u -
                  hrs_gradStep (fun w => g w (replaceAt s i₀ z' (hrs_extendIdx hm idx k)))
                    (η k) v =
                  (u - v) - η k • (g u (s (hrs_extendIdx hm idx k)) -
                    g v (replaceAt s i₀ z' (hrs_extendIdx hm idx k))) := by
                ext j
                simp [hrs_gradStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                ring
              have hRaw : eucNorm (hrs_gradStep (fun w => g w (s (hrs_extendIdx hm idx k))) (η k) u -
                  hrs_gradStep (fun w => g w (replaceAt s i₀ z' (hrs_extendIdx hm idx k)))
                    (η k) v) ≤ eucNorm (u - v) + 2 * η k * L := by
                rw [hEqDiff]
                calc
                  eucNorm ((u - v) - η k • (g u _ - g v _))
                    ≤ eucNorm (u - v) + eucNorm (η k • (g u _ - g v _)) := eucNorm_sub_le _ _
                  _ = eucNorm (u - v) + η k * eucNorm (g u _ - g v _) := by
                      rw [eucNorm_smul, abs_of_nonneg (hEtaNonneg k)]
                  _ ≤ eucNorm (u - v) + η k * (eucNorm (g u _) + eucNorm (g v _)) :=
                      add_le_add_right
                        (mul_le_mul_of_nonneg_left (eucNorm_sub_le _ _) (hEtaNonneg k)) _
                  _ ≤ eucNorm (u - v) + η k * (L + L) :=
                      add_le_add_right (mul_le_mul_of_nonneg_left
                        (add_le_add (hGradBound u _) (hGradBound v _)) (hEtaNonneg k)) _
                  _ = eucNorm (u - v) + 2 * η k * L := by ring
              have hExtra : 0 ≤ η k * β * eucNorm (u - v) :=
                mul_nonneg (mul_nonneg (hEtaNonneg k) hBeta.le) (eucNorm_nonneg _)
              dsimp only [stepInd]
              rw [if_pos hHit]
              linarith
            · have hSampleEq : replaceAt s i₀ z' (hrs_extendIdx hm idx k) =
                  s (hrs_extendIdx hm idx k) := by
                simp [replaceAt, Function.update, hHit]
              rw [hSampleEq]
              dsimp only [stepInd]
              rw [if_neg hHit, add_zero]
              exact hrs_nonconvex_smooth_gd_expansive (hEtaNonneg k) (hSmooth _) u v
          have hFacNonneg : 0 ≤ 1 + η k * β := by nlinarith [hEtaNonneg k, hBeta.le]
          have hStep1 : (1 + η k * β) * eucNorm (u - v) + stepInd ≤
              (1 + η k * β) *
                (∑ t ∈ Finset.Ico t₀ k,
                  (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0) *
                    ∏ r ∈ Finset.Ico (t + 1) k, (1 + η r * β)) + stepInd :=
            add_le_add (mul_le_mul_of_nonneg_left hIH hFacNonneg) le_rfl
          have hSumExpand : (1 + η k * β) *
                (∑ t ∈ Finset.Ico t₀ k,
                  (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0) *
                    ∏ r ∈ Finset.Ico (t + 1) k, (1 + η r * β)) + stepInd =
              ∑ t ∈ Finset.Ico t₀ (k + 1),
                (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0) *
                  ∏ r ∈ Finset.Ico (t + 1) (k + 1), (1 + η r * β) := by
            rw [hrs_sum_Ico_succ_top _ hkGe', Finset.mul_sum]
            have hLast : stepInd =
                (if hrs_extendIdx hm idx k = i₀ then 2 * η k * L else 0) *
                  ∏ r ∈ Finset.Ico (k + 1) (k + 1), (1 + η r * β) := by
              simp [stepInd]
            rw [hLast]
            congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have htLe : t + 1 ≤ k := (Finset.mem_Ico.mp ht).2
            rw [hrs_prod_Ico_succ_top _ htLe]
            ring
          exact hOneStep.trans (hStep1.trans_eq hSumExpand)
    have hPointwise : ∀ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z| ≤
          (∑ t : Fin T, (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)) +
            ∑ t ∈ Finset.Ico t₀ T,
              (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
                ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
      intro idx
      have hSecondNonneg : 0 ≤ ∑ t ∈ Finset.Ico t₀ T,
          (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
            ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
        refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ (Finset.prod_nonneg fun r _ => ?_)
        · by_cases hHit : hrs_extendIdx hm idx t = i₀
          · simp [hHit]
            exact mul_nonneg (mul_nonneg zero_le_two (hEtaNonneg t)) (sq_nonneg L)
          · simp [hHit]
        · nlinarith [hEtaNonneg r, hBeta.le]
      have hFirstNonneg : 0 ≤ ∑ t : Fin T,
          (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0) :=
        Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
      by_cases hBad : badIdx idx
      · obtain ⟨tBad, htBad, hHitBad⟩ := hBad
        have hLossLe1 : |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
            ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z| ≤ 1 := by
          have h1 := hBound01 (hrs_sgdIterFin hm g η idx s w₀ T) z
          have h2 := hBound01 (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z
          exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
        have hOneLeSum : (1 : ℝ) ≤
            ∑ t : Fin T, (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0) := by
          have hSingle := Finset.single_le_sum
            (f := fun t : Fin T => if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)
            (fun t _ => by dsimp only; split_ifs <;> norm_num)
            (Finset.mem_univ (⟨tBad, htBad.trans_le ht₀T⟩ : Fin T))
          simpa [htBad, hHitBad] using hSingle
        linarith
      · have hParam := hCleanBound idx hBad T ht₀T le_rfl
        have hLoss := (hLip _ _ z).trans (mul_le_mul_of_nonneg_left hParam hL)
        rw [Finset.mul_sum] at hLoss
        have hScaleEq : (∑ t ∈ Finset.Ico t₀ T,
            L * ((if hrs_extendIdx hm idx t = i₀ then 2 * η t * L else 0) *
              ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β))) =
            ∑ t ∈ Finset.Ico t₀ T,
              (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
                ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> ring
        linarith [hLoss, hScaleEq, hFirstNonneg]
    have hAvgTerm1 : (∑ idx : Fin T → Fin m, ∑ t : Fin T,
        (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)) / ((m : ℝ) ^ T) ≤
        (t₀ : ℝ) / m := by
      rw [Finset.sum_comm, Finset.sum_div]
      have hStepSum : ∀ t : Fin T, (∑ idx : Fin T → Fin m,
          (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)) / ((m : ℝ) ^ T) =
          if t.1 < t₀ then (1 : ℝ) / m else 0 := by
        intro t
        by_cases ht : t.1 < t₀
        · simp only [ht, ↓reduceIte]
          exact hrs_uniform_idx_hit_prob hm t i₀ 1
        · simp [ht]
      simp_rw [hStepSum]
      have hFilterLe : (∑ t : Fin T, (if t.1 < t₀ then (1 : ℝ) / m else 0)) ≤
          ∑ _t ∈ Finset.range t₀, (1 : ℝ) / m := by
        have hSub : ∑ t : Fin T, (if t.1 < t₀ then (1 : ℝ) / m else 0) =
            ∑ t ∈ Finset.filter (fun k => k < T) (Finset.range t₀), (1 : ℝ) / m := by
          have hL : (∑ t : Fin T, (if t.1 < t₀ then (1 : ℝ) / m else 0)) =
              (Finset.univ.filter (fun t : Fin T => t.1 < t₀)).card * ((1 : ℝ) / m) := by
            rw [← Finset.sum_filter]
            simp [Finset.sum_const, nsmul_eq_mul]
          have hR : (∑ t ∈ Finset.filter (fun k => k < T) (Finset.range t₀), (1 : ℝ) / m) =
              (Finset.filter (fun k => k < T) (Finset.range t₀)).card * ((1 : ℝ) / m) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hL, hR]
          congr 1
          have hCardEq : (Finset.univ.filter (fun t : Fin T => t.1 < t₀)).card =
              (Finset.filter (fun k => k < T) (Finset.range t₀)).card := by
            refine Finset.card_bij (fun t _ => t.1) (fun t ht => ?_)
              (fun t₁ _ t₂ _ h => Fin.ext h) (fun k hk => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp [Finset.mem_filter, Finset.mem_range, ht, t.isLt]
            · simp only [Finset.mem_filter, Finset.mem_range] at hk
              exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
          exact_mod_cast hCardEq
        rw [hSub]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => div_nonneg zero_le_one hmPos.le)
      refine hFilterLe.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hAvgTerm2 : (∑ idx : Fin T → Fin m, ∑ t ∈ Finset.Ico t₀ T,
        (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
          ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β)) / ((m : ℝ) ^ T) =
        (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
          η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
      rw [Finset.sum_comm, Finset.sum_div]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htLt : t < T := (Finset.mem_Ico.mp ht).2
      have hExtEq : ∀ idx : Fin T → Fin m,
          (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
            ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) =
            if idx ⟨t, htLt⟩ = i₀ then
              (2 * η t * L ^ 2) * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β)
            else 0 := by
        intro idx
        simp only [hrs_extendIdx, htLt, ↓reduceDIte]
        split_ifs <;> simp
      simp_rw [hExtEq]
      rw [hrs_uniform_idx_hit_prob hm ⟨t, htLt⟩ i₀ _]
      ring
    calc
      (∑ idx : Fin T → Fin m,
          |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
            ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T)
        ≤ (∑ idx : Fin T → Fin m,
            ((∑ t : Fin T, (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)) +
              ∑ t ∈ Finset.Ico t₀ T,
                (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
                  ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β))) / ((m : ℝ) ^ T) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun idx _ => hPointwise idx) hmPowPos.le
      _ = (∑ idx : Fin T → Fin m, ∑ t : Fin T,
              (if t.1 < t₀ then (if idx t = i₀ then (1 : ℝ) else 0) else 0)) / ((m : ℝ) ^ T) +
            (∑ idx : Fin T → Fin m, ∑ t ∈ Finset.Ico t₀ T,
              (if hrs_extendIdx hm idx t = i₀ then 2 * η t * L ^ 2 else 0) *
                ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β)) / ((m : ℝ) ^ T) := by
          rw [Finset.sum_add_distrib, add_div]
      _ ≤ (t₀ : ℝ) / m + (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
            η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) := by
          linarith [hAvgTerm1, hAvgTerm2]
  have hFiniteStep : ∀ (s : Fin m → Z) (i₀ : Fin m) (z' z : Z),
      (∑ idx : Fin T → Fin m,
        |ℓ (hrs_sgdIterFin hm g η idx s w₀ T) z -
          ℓ (hrs_sgdIterFin hm g η idx (replaceAt s i₀ z') w₀ T) z|) / ((m : ℝ) ^ T) ≤
        (2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m := by
    intro s i₀ z' z
    let p : ℝ := c * β
    have hpPos : 0 < p := mul_pos hc hBeta
    have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hTGe1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    let q : ℝ := p / (p + 1)
    have hqPos : 0 < q := div_pos hpPos (by linarith)
    have hqLe1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let a : ℝ := (T : ℝ) ^ q
    have haGe1 : 1 ≤ a := Real.one_le_rpow hTGe1 hqPos.le
    have haLeT : a ≤ T := by
      calc
        a = (T : ℝ) ^ q := rfl
        _ ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTGe1 hqLe1
        _ = T := Real.rpow_one _
    let t₀ : ℕ := Nat.ceil a
    have ht₀Ge1 : 1 ≤ t₀ := by
      have : (1 : ℝ) ≤ (t₀ : ℝ) := haGe1.trans (Nat.le_ceil a)
      exact_mod_cast this
    have ht₀LeT : t₀ ≤ T := Nat.ceil_le.mpr haLeT
    have ht₀Pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr (by omega)
    have ht₀Lt : (t₀ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
    have ht₀Le2a : (t₀ : ℝ) ≤ 2 * a := by linarith
    have haLeT₀ : a ≤ (t₀ : ℝ) := Nat.le_ceil a
    have hProdLe : ∀ t ∈ Finset.Ico t₀ T,
        ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤ ((T : ℝ) / ((t : ℝ) + 1)) ^ p := by
      intro t ht
      have htMem := Finset.mem_Ico.mp ht
      have ht1LeT : t + 1 ≤ T := htMem.2
      have ht1Pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hTermLe : ∀ r ∈ Finset.Ico (t + 1) T,
          1 + η r * β ≤ Real.exp (p * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ))) := by
        intro r hr
        have hrGe1 : 1 ≤ r := by
          have := (Finset.mem_Ico.mp hr).1
          omega
        have hStep1 : 1 + η r * β ≤ 1 + p / ((r : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_right (hEtaDecay r) hBeta.le
          have hEq : c / ((r : ℝ) + 1) * β = p / ((r : ℝ) + 1) := by
            dsimp only [p]; ring
          linarith
        have hExp1 : 1 + p / ((r : ℝ) + 1) ≤ Real.exp (p / ((r : ℝ) + 1)) := by
          linarith [Real.add_one_le_exp (p / ((r : ℝ) + 1))]
        have hLogDiff : p / ((r : ℝ) + 1) ≤ p * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) := by
          have hInv := hrs_inv_succ_le_log_diff hrGe1
          have hMul := mul_le_mul_of_nonneg_left hInv hpPos.le
          linarith [show p * (1 / ((r : ℝ) + 1)) = p / ((r : ℝ) + 1) by ring]
        exact hStep1.trans (hExp1.trans (Real.exp_le_exp.mpr hLogDiff))
      have hProd1 : ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
          ∏ r ∈ Finset.Ico (t + 1) T, Real.exp (p * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ))) :=
        hrs_prod_le_prod (fun r _ => by nlinarith [hEtaNonneg r, hBeta.le]) hTermLe
      have hProdExp :
          (∏ r ∈ Finset.Ico (t + 1) T, Real.exp (p * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)))) =
            Real.exp (p * ∑ r ∈ Finset.Ico (t + 1) T, (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ))) := by
        rw [hrs_prod_exp_eq_exp_sum, Finset.mul_sum]
      have hTele : ∑ r ∈ Finset.Ico (t + 1) T, (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) =
          Real.log ((T : ℝ) / ((t : ℝ) + 1)) := by
        have hCast : ∑ r ∈ Finset.Ico (t + 1) T, (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) =
            ∑ r ∈ Finset.Ico (t + 1) T, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          push_cast
          rfl
        rw [hCast, hrs_sum_Ico_sub (fun r => Real.log (r : ℝ)) ht1LeT, Real.log_div hTPos.ne' ht1Pos.ne']
        push_cast
        rfl
      have hExpPow : Real.exp (p * Real.log ((T : ℝ) / ((t : ℝ) + 1))) =
          ((T : ℝ) / ((t : ℝ) + 1)) ^ p := by
        rw [Real.rpow_def_of_pos (div_pos hTPos ht1Pos), mul_comm]
      exact hProd1.trans_eq (hProdExp.trans (by rw [hTele, hExpPow]))
    have hSumMain : ∑ t ∈ Finset.Ico t₀ T, η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
        (1 / β) * ((T : ℝ) / (t₀ : ℝ)) ^ p := by
      have hTermPow : ∀ t ∈ Finset.Ico t₀ T,
          η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
            c * (T : ℝ) ^ p * ((t : ℝ) + 1) ^ (-(p + 1)) := by
        intro t ht
        have ht1Pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have h1 : η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
            (c / ((t : ℝ) + 1)) * ((T : ℝ) / ((t : ℝ) + 1)) ^ p :=
          mul_le_mul (hEtaDecay t) (hProdLe t ht)
            (Finset.prod_nonneg fun r _ => by nlinarith [hEtaNonneg r, hBeta.le])
            (div_nonneg hc.le ht1Pos.le)
        have hEqPow : (c / ((t : ℝ) + 1)) * ((T : ℝ) / ((t : ℝ) + 1)) ^ p =
            c * (T : ℝ) ^ p * ((t : ℝ) + 1) ^ (-(p + 1)) := by
          rw [Real.div_rpow hTPos.le ht1Pos.le]
          have hInv1 : ((t : ℝ) + 1)⁻¹ = ((t : ℝ) + 1) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
          have hInvP : (((t : ℝ) + 1) ^ p)⁻¹ = ((t : ℝ) + 1) ^ (-p) := (Real.rpow_neg ht1Pos.le p).symm
          have hAdd : ((t : ℝ) + 1) ^ (-1 : ℝ) * ((t : ℝ) + 1) ^ (-p) =
              ((t : ℝ) + 1) ^ (-(p + 1)) := by
            rw [← Real.rpow_add ht1Pos]
            congr 1
            ring
          calc
            (c / ((t : ℝ) + 1)) * ((T : ℝ) ^ p / ((t : ℝ) + 1) ^ p)
              = c * (T : ℝ) ^ p * (((t : ℝ) + 1)⁻¹ * (((t : ℝ) + 1) ^ p)⁻¹) := by ring
            _ = c * (T : ℝ) ^ p * ((t : ℝ) + 1) ^ (-(p + 1)) := by rw [hInv1, hInvP, hAdd]
        exact h1.trans_eq hEqPow
      have hSum1 : ∑ t ∈ Finset.Ico t₀ T, η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
          c * (T : ℝ) ^ p * ∑ t ∈ Finset.Ico t₀ T, ((t : ℝ) + 1) ^ (-(p + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hTermPow
      have hSumRpow : ∑ t ∈ Finset.Ico t₀ T, ((t : ℝ) + 1) ^ (-(p + 1)) ≤
          (1 / p) * (t₀ : ℝ) ^ (-p) := by
        have hEach : ∀ t ∈ Finset.Ico t₀ T,
            ((t : ℝ) + 1) ^ (-(p + 1)) ≤
              (1 / p) * ((t : ℝ) ^ (-p) - ((t : ℝ) + 1) ^ (-p)) := by
          intro t ht
          have htGe1 : 1 ≤ t := ht₀Ge1.trans (Finset.mem_Ico.mp ht).1
          exact hrs_rpow_succ_le_diff htGe1 hpPos
        have hS := Finset.sum_le_sum hEach
        rw [← Finset.mul_sum] at hS
        have hNegTele : ∑ t ∈ Finset.Ico t₀ T, ((t : ℝ) ^ (-p) - ((t : ℝ) + 1) ^ (-p)) =
            (t₀ : ℝ) ^ (-p) - (T : ℝ) ^ (-p) := by
          have hRev := hrs_sum_Ico_sub (fun k => -((k : ℝ) ^ (-p))) ht₀LeT
          have hEq : ∑ t ∈ Finset.Ico t₀ T, ((t : ℝ) ^ (-p) - ((t : ℝ) + 1) ^ (-p)) =
              ∑ t ∈ Finset.Ico t₀ T, (-(((t + 1 : ℕ) : ℝ) ^ (-p)) - -((t : ℝ) ^ (-p))) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            push_cast
            ring
          rw [hEq, hRev]
          ring
        rw [hNegTele] at hS
        have hTNegNonneg : 0 ≤ (T : ℝ) ^ (-p) := Real.rpow_nonneg hTPos.le _
        have hSubLe : (t₀ : ℝ) ^ (-p) - (T : ℝ) ^ (-p) ≤ (t₀ : ℝ) ^ (-p) := by linarith
        exact hS.trans (mul_le_mul_of_nonneg_left hSubLe (div_nonneg zero_le_one hpPos.le))
      have hMul1 : c * (T : ℝ) ^ p * ∑ t ∈ Finset.Ico t₀ T, ((t : ℝ) + 1) ^ (-(p + 1)) ≤
          c * (T : ℝ) ^ p * ((1 / p) * (t₀ : ℝ) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hSumRpow (mul_nonneg hc.le (Real.rpow_nonneg hTPos.le _))
      have hEqFinal : c * (T : ℝ) ^ p * ((1 / p) * (t₀ : ℝ) ^ (-p)) =
          (1 / β) * ((T : ℝ) / (t₀ : ℝ)) ^ p := by
        rw [Real.div_rpow hTPos.le ht₀Pos.le, Real.rpow_neg ht₀Pos.le p]
        dsimp only [p]
        field_simp [hc.ne', hBeta.ne']
      exact hSum1.trans (hMul1.trans_eq hEqFinal)
    have hRatioPow : ((T : ℝ) / (t₀ : ℝ)) ^ p ≤ a := by
      have hDivLe : (T : ℝ) / (t₀ : ℝ) ≤ (T : ℝ) / a :=
        div_le_div_of_nonneg_left hTPos.le (by linarith) haLeT₀
      have hPow1 : ((T : ℝ) / (t₀ : ℝ)) ^ p ≤ ((T : ℝ) / a) ^ p :=
        Real.rpow_le_rpow (div_nonneg hTPos.le ht₀Pos.le) hDivLe hpPos.le
      have hPowEq : ((T : ℝ) / a) ^ p = a := by
        dsimp only [a]
        have hDivPow : (T : ℝ) / (T : ℝ) ^ q = (T : ℝ) ^ (1 - q) := by
          rw [Real.rpow_sub hTPos, Real.rpow_one]
        rw [hDivPow, ← Real.rpow_mul hTPos.le]
        congr 1
        dsimp only [q]
        field_simp [show p + 1 ≠ 0 by linarith]
        ring
      exact hPow1.trans_eq hPowEq
    have hBurn := hBurnin t₀ ht₀LeT s i₀ z' z
    have hBound2 : (t₀ : ℝ) / m + (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
          η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
        (2 * a) / m + (2 * L ^ 2 / m) * ((1 / β) * a) := by
      have hA : (t₀ : ℝ) / m ≤ (2 * a) / m := div_le_div_of_nonneg_right ht₀Le2a hmPos.le
      have hB : ∑ t ∈ Finset.Ico t₀ T, η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
          (1 / β) * a :=
        hSumMain.trans (mul_le_mul_of_nonneg_left hRatioPow (div_nonneg zero_le_one hBeta.le))
      have hC : (2 * L ^ 2 / m) * ∑ t ∈ Finset.Ico t₀ T,
            η t * ∏ r ∈ Finset.Ico (t + 1) T, (1 + η r * β) ≤
          (2 * L ^ 2 / m) * ((1 / β) * a) :=
        mul_le_mul_of_nonneg_left hB (div_nonneg (mul_nonneg zero_le_two (sq_nonneg L)) hmPos.le)
      linarith
    have hEqEnd : (2 * a) / m + (2 * L ^ 2 / m) * ((1 / β) * a) =
        (2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m := by
      dsimp only [a, q, p]
      ring
    exact hBurn.trans (hBound2.trans_eq hEqEnd)
  have hRandGap : |(∑ idx : Fin T → Fin m,
      expectedGenGap D (fun s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ) / ((m : ℝ) ^ T)| ≤
      (2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hCard : (Fintype.card (Fin T → Fin m) : ℝ) = (m : ℝ) ^ T := by
      simp
    rw [← hCard]
    refine hrs_randomized_stability_expected_gen_gap_le D hm
      (fun idx s => hrs_sgdIterFin hm g η idx s w₀ T) ℓ
      ((2 + 2 * L ^ 2 / β) * (T : ℝ) ^ (c * β / (c * β + 1)) / m) (1 : ℝ)
      hMeasIdx (fun _ _ z => hBound01 _ z) ?_
    intro s i₀ z' z
    rw [hCard]
    exact hFiniteStep s i₀ z' z
  exact ⟨hBurnin, hFiniteStep, hRandGap⟩

/-! ## 5. Large-Step Instability Wall (`η > 2 / β`) -/

/-- Explicit `1`-dimensional `β`-smooth convex quadratic loss `w ↦ (β / 2) * (w 0) ^ 2`. -/
noncomputable def hrs_quadLoss (β : ℝ) (w : Fin 1 → ℝ) : ℝ :=
  (β / 2) * (w 0) ^ 2

/-- Gradient `w ↦ β • w` of `hrs_quadLoss β`. -/
noncomputable def hrs_quadGrad (β : ℝ) (w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  β • w

/-- Named witness structure for `hrs_large_step_instability_wall`. -/
structure hrs_LargeStepInstabilityWitness (β η : ℝ) : Prop where
  quad_convex : ConvexOn ℝ Set.univ (hrs_quadLoss β)
  quad_smooth : hrs_IsBetaSmooth β (hrs_quadGrad β)
  rate_gt_one : 1 < |η * β - 1|
  iter_norm_diverges :
    let w₀ : Fin 1 → ℝ := fun _ => 1
    let iter : ℕ → Fin 1 → ℝ := fun T => Nat.rec w₀ (fun _ w => hrs_gradStep (hrs_quadGrad β) η w) T
    (∀ T : ℕ, eucNorm (iter T) = |η * β - 1| ^ T) ∧
      Filter.Tendsto (fun T : ℕ => eucNorm (iter T)) Filter.atTop Filter.atTop

/-- **Large-Step Instability Wall (`hrs_large_step_instability_wall`):**
When `η > 2 / β` (`β > 0`), the `β`-smooth convex quadratic `w ↦ (β / 2) * (w 0) ^ 2` diverges
exponentially as `|η * β - 1| ^ T → ∞`, demonstrating tightness of the `η ≤ 2 / β` stability
threshold. -/
theorem hrs_large_step_instability_wall {β η : ℝ} (hBeta : 0 < β) (hEtaGt : 2 / β < η) :
    hrs_LargeStepInstabilityWitness β η := by
  have hConv : ConvexOn ℝ Set.univ (hrs_quadLoss β) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    unfold hrs_quadLoss
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hSq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
      have hDiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        have ha1 : a * (x 0) ^ 2 = a * (a + b) * (x 0) ^ 2 := by rw [hab, mul_one]
        have hb1 : b * (y 0) ^ 2 = b * (a + b) * (y 0) ^ 2 := by rw [hab, mul_one]
        linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
    exact mul_le_mul_of_nonneg_left hSq (by positivity) |>.trans_eq (by ring)
  have hSmooth : hrs_IsBetaSmooth β (hrs_quadGrad β) := by
    intro u v
    have hEq : hrs_quadGrad β u - hrs_quadGrad β v = β • (u - v) := by
      ext i; simp [hrs_quadGrad]; ring
    rw [hEq, eucNorm_smul, abs_of_nonneg hBeta.le]
  have hEtaMul : 2 < η * β := (div_lt_iff₀ hBeta).mp hEtaGt
  have hRateGt : 1 < |η * β - 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  let w₀ : Fin 1 → ℝ := fun _ => 1
  let iter : ℕ → Fin 1 → ℝ := fun T => Nat.rec w₀ (fun _ w => hrs_gradStep (hrs_quadGrad β) η w) T
  have hClosed : ∀ T : ℕ, iter T = (1 - η * β) ^ T • w₀ := by
    intro T
    induction T with
    | zero => simp [iter, one_smul]
    | succ T ih =>
      change hrs_gradStep (hrs_quadGrad β) η (iter T) = (1 - η * β) ^ (T + 1) • w₀
      rw [ih]
      ext i
      simp [hrs_gradStep, hrs_quadGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  have hNormEq : ∀ T : ℕ, eucNorm (iter T) = |η * β - 1| ^ T := by
    intro T
    rw [hClosed T, eucNorm_smul, abs_pow]
    have hw0 : eucNorm w₀ = 1 := by
      rw [eucNorm_fin1]
      simp [w₀]
    rw [hw0, mul_one, abs_sub_comm]
  have hDiv : Filter.Tendsto (fun T : ℕ => eucNorm (iter T)) Filter.atTop Filter.atTop := by
    simp_rw [hNormEq]
    exact tendsto_pow_atTop_atTop_of_one_lt hRateGt
  exact ⟨hConv, hSmooth, hRateGt, ⟨hNormEq, hDiv⟩⟩

end StatisticalLearningBounds.FiniteStepSGDStability
