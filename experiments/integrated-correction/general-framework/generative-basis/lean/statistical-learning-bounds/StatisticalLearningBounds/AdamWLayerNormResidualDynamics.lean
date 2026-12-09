import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import StatisticalLearningBounds.LoRATangentAndNonlinearAblation
import StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1
import AlignmentDeepFrontiers.MultiHeadResidualSuperposition
import AlignmentDeepFrontiers.ContinuousCompressionSpillover
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Decoupled AdamW, Pre-RMSNorm Rotational Equilibrium & Multi-Layer Residual LoRA (`StatisticalLearningBounds.AdamWLayerNormResidualDynamics`)

Row `SLB7` (`order: 356`), Layer `L2` (`bridges-domain`, rank 6; Mathlib standard axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`, zero `private` /
`lemma` / `class` / unnamed `instance`).

Pushes concrete neural-architecture training dynamics from single-layer GD (`SLB6`) into the
actual Transformer optimizer + architecture regime (**decoupled AdamW + Pre-RMSNorm + multi-layer
residual LoRA**):

1. **Decoupled AdamW EMA Cauchy–Schwarz Step Bound & Absorbing `L_∞` Box (`adamw_ema_cauchy_schwarz_step_bound`,
   `adamw_absorbing_linf_box_contraction`, `adamw_wd_overshoot_divergence_wall`):**
   - For ANY gradient sequence `g : ℕ → ℝ` (arbitrarily large norm), ANY `β₁ ∈ [0, 1)`,
     `β₂ ∈ (0, 1)` with `β₁² < β₂`, and ANY `ε > 0`, the exact EMA ratio satisfies the
     gradient-independent Cauchy–Schwarz bound
     `|m_t / (√v_t + ε)| ≤ (1 - β₁) / √((1 - β₂) * (1 - β₁² / β₂))`.
   - Under decoupled weight decay `w_{t+1} = (1 - η λ) w_t - η u_t` with `0 < η λ < 1` and
     `|u_t| ≤ B`, the `L_∞` box `[-B / λ, B / λ]` is strictly forward-invariant and attracts every
     initialization geometrically at rate `(1 - η λ)^t`, contrasted with the `η λ > 2` overshoot
     blowup wall.
2. **Pre-RMSNorm Scale Invariance -> Exact Spherical Rotational Equilibrium (`adamw_scale_invariant_radial_orthogonality`,
   `adamw_scale_invariant_no_wd_norm_inflation`, `adamw_sgd_wd_rotational_equilibrium`,
   `adamw_normalized_step_rotational_equilibrium`):**
   - Directly reusing `AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrsRmsNorm`:
     any differentiable loss depending on weights through `mhrsRmsNorm` satisfies exact radial
     orthogonality `g ⬝ᵥ w = 0`.
   - Without weight decay (`λ = 0`), weight norm inflates strictly monotonically
     `‖w_{t+1}‖₂² = ‖w_t‖₂² + η² ‖g_t‖₂²`, shrinking the effective angular step size.
   - With decoupled weight decay `0 < η λ < 1`, BOTH scale-invariant SGD-WD (`‖g‖ = g̃ / r`) AND
     normalized-step AdamW (`‖u‖ = c`) converge to an exact unique equilibrium radius `r_*` whose
     steady-state effective angular step size is the **exact gradient-independent universal law**
     `η_eff = √(η λ (2 - η λ))` (formalizing Kosson–Messmer–Jaggi / Li–Arora rotational equilibrium).
3. **Decoupled Weight Decay Breaks LoRA Layer Balance Conservation (`adamw_lora_wd_balance_exponential_decay`):**
   - In direct contrast to `SLB6`'s pure gradient-flow conservation
     `B(t)ᵀ B(t) - A(t) A(t)ᵀ = const`, decoupled weight decay `λ > 0` makes the Gram imbalance
     obey `B(t)ᵀ B(t) - A(t) A(t)ᵀ = exp(-2 λ t) • (B(0)ᵀ B(0) - A(0) A(0)ᵀ) → 0`, erasing
     arbitrary initialization asymmetry exponentially fast.
4. **Multi-Layer Pre-RMSNorm Residual Stream: Rank-`2r` Ceiling vs Depth-3 Breakdown & `O(1/R)` Slow-Harm Suppression
   (`adamw_two_layer_lora_rank_le_two_r`, `adamw_three_layer_residual_lora_breaks_2r_wall`,
   `adamw_pre_rmsnorm_lora_nonhomogeneous_wall`, `adamw_rmsnorm_weak_signal_suppression_bound`):**
   - Two composed rank-`r` LoRA layers still obey `rank ≤ 2r`, whereas composing three residual
     rank-`1` LoRA layers `(1 + B₃ A₃)(1 + B₂ A₂)(1 + B₁ A₁) - 1` produces a full-rank `3 × 3`
     perturbation (`rank = 3 > 2r`), escaping single-layer tangent ceilings via depth accumulation.
   - In a Pre-RMSNorm residual stream `h(R) = R • e₀ + δ • e₁`, residual norm growth `R → ∞`
     mechanistically suppresses any orthogonal weak slow-harm component as `√d · δ / √(R² + δ²) ≤ √d · δ / R → 0`.
5. **Optimizer-Driven (`GD` `L₂` vs `SignGD`/`AdamW` `L_∞`) Endogenous `CS1` Bidirectional Reversal
   (`adamw_vs_gd_endogenous_cs1_bidirectional_reversal`):**
   - Holding `(witnessX2D, witnessY2D)` and loss IDENTICAL (reusing `MaxMarginOptimizerGeometry`
     and `AnisotropicSaddleAndImplicitCS1.sgdaEndogenousCcsModel`), switching ONLY the optimizer
     from `GD` (`witnessUL2`) to `SignGD`/`AdamW` (`witnessULInf`) flips which feature-risk regime
     triggers the `CS1` care cliff, while shared-latent coupling eliminates the cliff under BOTH.
6. **Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`):**
   - `adamw_finite_prefix_never_certifies` and `adamw_dynamics_not_entails_normative`.

Rule 2 honesty note: real Transformer AdamW combines momentum bias-correction, finite-precision
LayerNorm `ε`, softmax attention, and multi-batch stochasticity; verifying whether a concrete
checkpoint operates in the rotational-equilibrium or `L_∞`-dominated regime is empirical recognition
outside these theorems.
-/

namespace StatisticalLearningBounds.AdamWLayerNormResidualDynamics

open Matrix PassThrough
open Becoming.Kernel.Modal Becoming.FinitePrefixFirewall
open AlignmentDeepFrontiers
open AlignmentDeepFrontiers.MultiHeadResidualSuperposition
open StatisticalLearningBounds.MaxMarginOptimizerGeometry
open StatisticalLearningBounds.LoRATangentAndNonlinearAblation
open StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1
open scoped BigOperators Topology

/-! ## Section 1: Exact Decoupled AdamW EMA Cauchy–Schwarz Bound & Absorbing `L_∞` Box -/

/-- Exact scalar decoupled AdamW update step `w' = (1 - η λ) w - η u`. -/
def adamwDecoupledStep (η lam w u : ℝ) : ℝ :=
  (1 - η * lam) * w - η * u

/-- Exact scalar AdamW trajectory starting from `w₀` under step sequence `u : ℕ → ℝ`. -/
def adamwDecoupledTraj (η lam w₀ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => w₀
  | t + 1 => adamwDecoupledStep η lam (adamwDecoupledTraj η lam w₀ u t) (u t)

/-- Exact first-moment EMA `m_t = (1 - β₁) ∑_{k=0}^t β₁^{t - k} g_k` initialized at `0`. -/
def adamwEmaM (β₁ : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - β₁) * ∑ k ∈ Finset.range (t + 1), β₁ ^ (t - k) * g k

/-- Exact second-moment EMA `v_t = (1 - β₂) ∑_{k=0}^t β₂^{t - k} g_k²` initialized at `0`. -/
def adamwEmaV (β₂ : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - β₂) * ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2

/-- Non-negativity of the exact second-moment EMA `adamwEmaV` for `β₂ ∈ [0, 1]`. -/
theorem adamw_emaV_nonneg {β₂ : ℝ} (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ ≤ 1)
    (g : ℕ → ℝ) (t : ℕ) :
    0 ≤ adamwEmaV β₂ g t := by
  unfold adamwEmaV
  apply mul_nonneg (sub_nonneg.mpr hβ2_1)
  exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hβ2_0 _) (sq_nonneg _)

/-- Exact finite geometric sum bound: for `0 ≤ r < 1`, `∑_{k=0}^t r^{t - k} ≤ 1 / (1 - r)`. -/
theorem adamw_rev_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), r ^ (t - k) ≤ 1 / (1 - r) := by
  have h1rPos : 0 < 1 - r := sub_pos.mpr hr1
  have hSumEq : ∑ k ∈ Finset.range (t + 1), r ^ (t - k) = ∑ k ∈ Finset.range (t + 1), r ^ k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
      have hShift :
          ∑ k ∈ Finset.range (t + 1), r ^ (t + 1 - k) =
            r * ∑ k ∈ Finset.range (t + 1), r ^ (t - k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show t + 1 - k = (t - k) + 1 by omega, pow_succ']
      rw [hShift, ih]
      rw [Finset.sum_range_succ' (fun k => r ^ k) (t + 1), pow_zero, Finset.mul_sum]
      have hPow : ∑ k ∈ Finset.range (t + 1), r * r ^ k =
          ∑ k ∈ Finset.range (t + 1), r ^ (k + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ']
      rw [hPow]
  rw [hSumEq]
  have hClosed : (1 - r) * ∑ k ∈ Finset.range (t + 1), r ^ k = 1 - r ^ (t + 1) := by
    have hGeom := geom_sum_mul_neg r (t + 1)
    linarith
  have hPowNonneg : 0 ≤ r ^ (t + 1) := pow_nonneg hr0 _
  rw [le_div_iff₀ h1rPos]
  nlinarith

/-- **Universal AdamW EMA Cauchy–Schwarz Bound (`adamw_ema_cauchy_schwarz_step_bound`):**
For ANY gradient sequence `g : ℕ → ℝ` (no Lipschitz or bounded-gradient assumption!), ANY
`0 ≤ β₁ < 1`, `0 < β₂ < 1` with `β₁² < β₂`, ANY `ε > 0`, and ANY step `t : ℕ`:
1. `(adamwEmaM β₁ g t)² ≤ ((1 - β₁)² / ((1 - β₂) * (1 - β₁² / β₂))) * adamwEmaV β₂ g t`, and
2. `|adamwEmaM β₁ g t / (√(adamwEmaV β₂ g t) + ε)| ≤ (1 - β₁) / √((1 - β₂) * (1 - β₁² / β₂))`. -/
theorem adamw_ema_cauchy_schwarz_step_bound {β₁ β₂ eps : ℝ}
    (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hRatio : β₁ ^ 2 < β₂) (hEps : 0 < eps)
    (g : ℕ → ℝ) (t : ℕ) :
    (adamwEmaM β₁ g t) ^ 2 ≤
      ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) * adamwEmaV β₂ g t ∧
    |adamwEmaM β₁ g t / (Real.sqrt (adamwEmaV β₂ g t) + eps)| ≤
      (1 - β₁) / Real.sqrt ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) := by
  set r : ℝ := β₁ ^ 2 / β₂
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg β₁) hβ2_0.le
  have hr1 : r < 1 := (div_lt_one hβ2_0).mpr hRatio
  have h1rPos : 0 < 1 - r := sub_pos.mpr hr1
  have h1b2Pos : 0 < 1 - β₂ := sub_pos.mpr hβ2_1
  have h1b1Pos : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hSqrtβ2Pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ2_0
  have hSqrtβ2Sq : Real.sqrt β₂ ^ 2 = β₂ := Real.sq_sqrt hβ2_0.le
  let a : ℕ → ℝ := fun k => (β₁ / Real.sqrt β₂) ^ (t - k)
  let b : ℕ → ℝ := fun k => (Real.sqrt β₂) ^ (t - k) * g k
  have hProd : ∀ k ∈ Finset.range (t + 1), a k * b k = β₁ ^ (t - k) * g k := by
    intro k _
    dsimp only [a, b]
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hSqrtβ2Pos.ne']
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1)) a b
  have hSumA : ∑ k ∈ Finset.range (t + 1), (a k) ^ 2 = ∑ k ∈ Finset.range (t + 1), r ^ (t - k) := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [a, r]
    rw [← pow_mul, mul_comm (t - k) 2, pow_mul, div_pow, hSqrtβ2Sq]
  have hSumB : ∑ k ∈ Finset.range (t + 1), (b k) ^ 2 =
      ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [b]
    rw [mul_pow, ← pow_mul, mul_comm (t - k) 2, pow_mul, hSqrtβ2Sq]
  have hSumAB : ∑ k ∈ Finset.range (t + 1), a k * b k =
      ∑ k ∈ Finset.range (t + 1), β₁ ^ (t - k) * g k :=
    Finset.sum_congr rfl hProd
  rw [hSumAB, hSumA, hSumB] at hCS
  have hGeom := adamw_rev_geom_sum_le hr0 hr1 t
  have hSumBNonneg : 0 ≤ ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hβ2_0.le _) (sq_nonneg _)
  have hSqBound :
      (adamwEmaM β₁ g t) ^ 2 ≤
        ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - r))) * adamwEmaV β₂ g t := by
    unfold adamwEmaM adamwEmaV
    rw [mul_pow]
    have h1 : (∑ k ∈ Finset.range (t + 1), β₁ ^ (t - k) * g k) ^ 2 ≤
        (1 / (1 - r)) * ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2 :=
      le_trans hCS (mul_le_mul_of_nonneg_right hGeom hSumBNonneg)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - β₁))
    have hEqRhs :
        (1 - β₁) ^ 2 * ((1 / (1 - r)) * ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2) =
          ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - r))) *
            ((1 - β₂) * ∑ k ∈ Finset.range (t + 1), β₂ ^ (t - k) * (g k) ^ 2) := by
      field_simp [h1b2Pos.ne', h1rPos.ne']
    linarith
  refine ⟨hSqBound, ?_⟩
  have hDenPos : 0 < Real.sqrt (adamwEmaV β₂ g t) + eps := by
    linarith [Real.sqrt_nonneg (adamwEmaV β₂ g t)]
  have hConstDenPos : 0 < (1 - β₂) * (1 - r) := mul_pos h1b2Pos h1rPos
  have hSqrtConstPos : 0 < Real.sqrt ((1 - β₂) * (1 - r)) := Real.sqrt_pos.mpr hConstDenPos
  have hVNonneg : 0 ≤ adamwEmaV β₂ g t := adamw_emaV_nonneg hβ2_0.le hβ2_1.le g t
  have hAbsM : |adamwEmaM β₁ g t| ≤
      ((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r))) * Real.sqrt (adamwEmaV β₂ g t) := by
    have hRhsNonneg :
        0 ≤ ((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r))) * Real.sqrt (adamwEmaV β₂ g t) :=
      mul_nonneg (div_nonneg h1b1Pos.le hSqrtConstPos.le) (Real.sqrt_nonneg _)
    have hRhsSq :
        (((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r))) * Real.sqrt (adamwEmaV β₂ g t)) ^ 2 =
          ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - r))) * adamwEmaV β₂ g t := by
      rw [mul_pow, div_pow, Real.sq_sqrt hConstDenPos.le, Real.sq_sqrt hVNonneg]
    rw [← Real.sqrt_sq_eq_abs]
    calc
      Real.sqrt ((adamwEmaM β₁ g t) ^ 2)
          ≤ Real.sqrt (((1 - β₁) ^ 2 / ((1 - β₂) * (1 - r))) * adamwEmaV β₂ g t) :=
            Real.sqrt_le_sqrt hSqBound
      _ = Real.sqrt ((((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r))) *
            Real.sqrt (adamwEmaV β₂ g t)) ^ 2) := by rw [hRhsSq]
      _ = ((1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r))) * Real.sqrt (adamwEmaV β₂ g t) :=
            Real.sqrt_sq hRhsNonneg
  rw [abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
  have hSqrtLe : Real.sqrt (adamwEmaV β₂ g t) ≤ Real.sqrt (adamwEmaV β₂ g t) + eps := by linarith
  have hCnonneg : 0 ≤ (1 - β₁) / Real.sqrt ((1 - β₂) * (1 - r)) :=
    div_nonneg h1b1Pos.le hSqrtConstPos.le
  exact le_trans hAbsM (mul_le_mul_of_nonneg_left hSqrtLe hCnonneg)

/-- **Decoupled Weight-Decay Absorbing `L_∞` Box & Geometric Contraction
(`adamw_absorbing_linf_box_contraction`):**
For ANY `η > 0`, `λ > 0` with `η * λ < 1`, ANY step bound `B ≥ 0` (`∀ t, |u t| ≤ B`), and ANY
initial coordinate `w₀ : ℝ`:
1. **Exact geometric contraction bound:**
   `|w_t| ≤ (1 - η λ)^t * |w₀| + (1 - (1 - η λ)^t) * (B / λ)`,
2. **Forward invariance of the `L_∞` box `[-B / λ, B / λ]`:**
   if `|w₀| ≤ B / λ`, then `|w_t| ≤ B / λ` for ALL `t : ℕ`,
3. **Asymptotic attraction:** for every `ε > 0`, eventually `|w_t| < B / λ + ε`. -/
theorem adamw_absorbing_linf_box_contraction {η lam B : ℝ}
    (hEta : 0 < η) (hLam : 0 < lam) (hProd : η * lam < 1) (hB : 0 ≤ B)
    (w₀ : ℝ) (u : ℕ → ℝ) (hU : ∀ t : ℕ, |u t| ≤ B) :
    (∀ t : ℕ, |adamwDecoupledTraj η lam w₀ u t| ≤
      (1 - η * lam) ^ t * |w₀| + (1 - (1 - η * lam) ^ t) * (B / lam)) ∧
    (|w₀| ≤ B / lam → ∀ t : ℕ, |adamwDecoupledTraj η lam w₀ u t| ≤ B / lam) ∧
    (∀ eps : ℝ, 0 < eps → ∀ᶠ t : ℕ in Filter.atTop,
      |adamwDecoupledTraj η lam w₀ u t| < B / lam + eps) := by
  have hRhoPos : 0 < 1 - η * lam := sub_pos.mpr hProd
  have hRhoLt : 1 - η * lam < 1 := by linarith [mul_pos hEta hLam]
  have hContract : ∀ t : ℕ, |adamwDecoupledTraj η lam w₀ u t| ≤
      (1 - η * lam) ^ t * |w₀| + (1 - (1 - η * lam) ^ t) * (B / lam) := by
    intro t
    induction t with
    | zero =>
      simp [adamwDecoupledTraj]
    | succ t ih =>
      simp only [adamwDecoupledTraj, adamwDecoupledStep]
      have hStep : |(1 - η * lam) * adamwDecoupledTraj η lam w₀ u t - η * u t| ≤
          (1 - η * lam) * |adamwDecoupledTraj η lam w₀ u t| + η * B := by
        calc
          |(1 - η * lam) * adamwDecoupledTraj η lam w₀ u t - η * u t|
              ≤ |(1 - η * lam) * adamwDecoupledTraj η lam w₀ u t| + |η * u t| := abs_sub _ _
          _ = (1 - η * lam) * |adamwDecoupledTraj η lam w₀ u t| + η * |u t| := by
              rw [abs_mul, abs_mul, abs_of_pos hRhoPos, abs_of_pos hEta]
          _ ≤ (1 - η * lam) * |adamwDecoupledTraj η lam w₀ u t| + η * B := by
              linarith [mul_le_mul_of_nonneg_left (hU t) hEta.le]
      have hMulIh := mul_le_mul_of_nonneg_left ih hRhoPos.le
      have hAlg :
          (1 - η * lam) * ((1 - η * lam) ^ t * |w₀| + (1 - (1 - η * lam) ^ t) * (B / lam)) +
            η * B =
          (1 - η * lam) ^ (t + 1) * |w₀| + (1 - (1 - η * lam) ^ (t + 1)) * (B / lam) := by
        rw [pow_succ']
        field_simp [hLam.ne']
        ring
      linarith
  have hInv : |w₀| ≤ B / lam → ∀ t : ℕ, |adamwDecoupledTraj η lam w₀ u t| ≤ B / lam := by
    intro h0 t
    have ht := hContract t
    have hPowNonneg : 0 ≤ (1 - η * lam) ^ t := pow_nonneg hRhoPos.le t
    have hMul := mul_le_mul_of_nonneg_left h0 hPowNonneg
    linarith
  have hAttract : ∀ eps : ℝ, 0 < eps → ∀ᶠ t : ℕ in Filter.atTop,
      |adamwDecoupledTraj η lam w₀ u t| < B / lam + eps := by
    intro eps hEps
    have hPowZero : Filter.Tendsto (fun t : ℕ => (1 - η * lam) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hRhoPos.le hRhoLt
    have hScaled : Filter.Tendsto (fun t : ℕ => (1 - η * lam) ^ t * |w₀|) Filter.atTop (nhds 0) := by
      simpa using hPowZero.mul_const |w₀|
    have hEv : ∀ᶠ t : ℕ in Filter.atTop, (1 - η * lam) ^ t * |w₀| < eps :=
      hScaled.eventually (gt_mem_nhds hEps)
    filter_upwards [hEv] with t ht
    have hCt := hContract t
    have hPowNonneg : 0 ≤ (1 - η * lam) ^ t := pow_nonneg hRhoPos.le t
    have hBoxNonneg : 0 ≤ B / lam := div_nonneg hB hLam.le
    have hShrink : (1 - (1 - η * lam) ^ t) * (B / lam) ≤ B / lam := by
      nlinarith
    linarith
  exact ⟨hContract, hInv, hAttract⟩

/-- **Failure Wall — Decoupled Weight-Decay Overshoot Blowup (`adamw_wd_overshoot_divergence_wall`):**
When `η * λ > 2`, even with ZERO gradient (`u = 0`), any nonzero weight `w₀ ≠ 0` diverges
exponentially with alternating sign: `|w_t| = (η λ - 1)^t * |w₀| → ∞`. -/
theorem adamw_wd_overshoot_divergence_wall {η lam w₀ : ℝ}
    (hOver : 2 < η * lam) (hw₀ : w₀ ≠ 0) :
    (∀ t : ℕ, |adamwDecoupledTraj η lam w₀ (fun _ => 0) t| = (η * lam - 1) ^ t * |w₀|) ∧
    Filter.Tendsto (fun t : ℕ => |adamwDecoupledTraj η lam w₀ (fun _ => 0) t|)
      Filter.atTop Filter.atTop := by
  have hStepEq : ∀ t : ℕ,
      adamwDecoupledTraj η lam w₀ (fun _ => 0) t = (1 - η * lam) ^ t * w₀ := by
    intro t
    induction t with
    | zero => simp [adamwDecoupledTraj]
    | succ t ih =>
      simp only [adamwDecoupledTraj, adamwDecoupledStep, ih, mul_zero, sub_zero, pow_succ']
      ring
  have hAbsEq : ∀ t : ℕ,
      |adamwDecoupledTraj η lam w₀ (fun _ => 0) t| = (η * lam - 1) ^ t * |w₀| := by
    intro t
    rw [hStepEq t, abs_mul, abs_pow, show |1 - η * lam| = η * lam - 1 by
      rw [abs_of_neg (by linarith)]; ring]
  refine ⟨hAbsEq, ?_⟩
  have hFun : (fun t : ℕ => |adamwDecoupledTraj η lam w₀ (fun _ => 0) t|) =
      fun t : ℕ => (η * lam - 1) ^ t * |w₀| := funext hAbsEq
  rw [hFun]
  have hGt1 : 1 < η * lam - 1 := by linarith
  have hAbsPos : 0 < |w₀| := abs_pos.mpr hw₀
  exact Filter.Tendsto.atTop_mul_const hAbsPos (tendsto_pow_atTop_atTop_of_one_lt hGt1)

/-! ## Section 2: Pre-RMSNorm Scale Invariance & Exact Spherical Rotational Equilibrium -/

/-- **Exact Radial Orthogonality Under Positive Scale Invariance
(`adamw_scale_invariant_radial_orthogonality`):**
If a loss `L : (Fin d → ℝ) → ℝ` is positively scale-invariant (`∀ c > 0, L (c • w) = L w`) — in
particular, any loss factoring through `MultiHeadResidualSuperposition.mhrsRmsNorm` — and has
radial directional derivative `g ⬝ᵥ w` at `c = 1`, then `g ⬝ᵥ w = 0`. -/
theorem adamw_scale_invariant_radial_orthogonality {d : ℕ}
    (L : (Fin d → ℝ) → ℝ) (w g : Fin d → ℝ)
    (hScale : ∀ c : ℝ, 0 < c → L (c • w) = L w)
    (hDeriv : HasDerivAt (fun c : ℝ => L (c • w)) (g ⬝ᵥ w) 1) :
    g ⬝ᵥ w = 0 := by
  have hEqEv : (fun c : ℝ => L (c • w)) =ᶠ[nhds (1 : ℝ)] (fun _ : ℝ => L w) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact hScale c hc
  have hConst : HasDerivAt (fun c : ℝ => L (c • w)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (L w)).congr_of_eventuallyEq hEqEv
  exact hDeriv.unique hConst

/-- Any loss `L(w) = F (mhrsRmsNorm w)` automatically satisfies positive scale invariance via
`MultiHeadResidualSuperposition.mhrs_rmsnorm_scale_invariant`. -/
theorem adamw_rmsnorm_loss_scale_invariant {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) {c : ℝ} (hc : 0 < c) :
    F (mhrsRmsNorm (c • w)) = F (mhrsRmsNorm w) := by
  rw [mhrs_rmsnorm_scale_invariant w hc]

/-- **Pythagorean Norm Recursion Under Radial Orthogonality (`adamw_radial_orth_norm_recursion`):**
For ANY decoupled weight-decay step `w' = (1 - η λ) • w - η • g` where `g ⬝ᵥ w = 0`:
`‖w'‖₂² = (1 - η λ)² * ‖w‖₂² + η² * ‖g‖₂²`. -/
theorem adamw_radial_orth_norm_recursion {d : ℕ} (η lam : ℝ) (w g : Fin d → ℝ)
    (hOrth : g ⬝ᵥ w = 0) :
    eucSqNorm ((1 - η * lam) • w - η • g) =
      (1 - η * lam) ^ 2 * eucSqNorm w + η ^ 2 * eucSqNorm g := by
  unfold eucSqNorm eucDot
  have hOrth' : ∑ i : Fin d, g i * w i = 0 := hOrth
  have hExpand :
      ∑ i : Fin d, ((1 - η * lam) * w i - η * g i) * ((1 - η * lam) * w i - η * g i) =
        (1 - η * lam) ^ 2 * (∑ i : Fin d, w i * w i) -
          2 * (1 - η * lam) * η * (∑ i : Fin d, g i * w i) +
          η ^ 2 * (∑ i : Fin d, g i * g i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hOrth', mul_zero, sub_zero] using hExpand

/-- **Failure Wall — Zero Weight Decay Forces Monotone Norm Inflation (`adamw_scale_invariant_no_wd_norm_inflation`):**
When `λ = 0` and `g ⬝ᵥ w = 0`, every GD step satisfies `‖w - η g‖₂² = ‖w‖₂² + η² ‖g‖₂²`, with
strict growth whenever `η ≠ 0` and `g ≠ 0`. -/
theorem adamw_scale_invariant_no_wd_norm_inflation {d : ℕ} (η : ℝ) (w g : Fin d → ℝ)
    (hOrth : g ⬝ᵥ w = 0) :
    eucSqNorm (w - η • g) = eucSqNorm w + η ^ 2 * eucSqNorm g ∧
    (η ≠ 0 → g ≠ 0 → eucSqNorm w < eucSqNorm (w - η • g)) := by
  have hRec := adamw_radial_orth_norm_recursion η 0 w g hOrth
  simp only [mul_zero, sub_zero, one_smul, one_pow, one_mul] at hRec
  refine ⟨hRec, fun hEta hg => ?_⟩
  have hgPos : 0 < eucSqNorm g := by
    have hNe : ∃ i : Fin d, g i ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hg (funext hAll)
    obtain ⟨i₀, hi₀⟩ := hNe
    unfold eucSqNorm eucDot
    have hTerm : 0 < g i₀ * g i₀ := mul_self_pos.mpr hi₀
    have hRest : ∀ i : Fin d, 0 ≤ g i * g i := fun i => mul_self_nonneg (g i)
    exact lt_of_lt_of_le hTerm (Finset.single_le_sum (fun i _ => hRest i) (Finset.mem_univ i₀))
  have hStepPos : 0 < η ^ 2 * eucSqNorm g := mul_pos (sq_pos_of_ne_zero hEta) hgPos
  linarith

/-- **Exact Spherical Rotational Equilibrium Under Scale-Invariant SGD-WD
(`adamw_sgd_wd_rotational_equilibrium`):**
For a `0`-homogeneous scale-invariant loss whose tangential gradient scales as `‖g(w)‖₂ = g̃ / ‖w‖₂`
(`g̃ > 0`) under decoupled weight decay `0 < η λ < 1`, the squared-norm map
`F(s) = (1 - η λ)² s + η² g̃² / s` (`s = ‖w‖₂² > 0`):
1. has the UNIQUE positive fixed point `s_* = η g̃ / √(η λ (2 - η λ))`,
2. moves strictly upward (`F(s) > s`) for `0 < s < s_*` and strictly downward (`F(s) < s`) for `s > s_*`,
3. yields the **exact gradient-independent universal angular step size**
   `η_eff := η (g̃ / √s_*) / √s_* = √(η λ (2 - η λ))`. -/
theorem adamw_sgd_wd_rotational_equilibrium {η lam gTilde : ℝ}
    (hEta : 0 < η) (hLam : 0 < lam) (hProd : η * lam < 1) (hg : 0 < gTilde) :
    let κ : ℝ := η * lam * (2 - η * lam)
    let sStar : ℝ := η * gTilde / Real.sqrt κ
    let F : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * gTilde ^ 2 / s
    0 < κ ∧
    0 < sStar ∧
    F sStar = sStar ∧
    (∀ s : ℝ, 0 < s → (F s = s ↔ s = sStar)) ∧
    (∀ s : ℝ, 0 < s → s < sStar → s < F s) ∧
    (∀ s : ℝ, sStar < s → F s < s) ∧
    (η * gTilde / sStar = Real.sqrt κ) := by
  intro κ sStar F
  have hKappaPos : 0 < κ := mul_pos (mul_pos hEta hLam) (by linarith)
  have hSqrtKappaPos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hKappaPos
  have hOneSubSq : 1 - (1 - η * lam) ^ 2 = κ := by
    dsimp only [κ]
    ring
  have hSStarPos : 0 < sStar := div_pos (mul_pos hEta hg) hSqrtKappaPos
  have hSStarSq : sStar ^ 2 = η ^ 2 * gTilde ^ 2 / κ := by
    dsimp only [sStar]
    rw [div_pow, mul_pow, Real.sq_sqrt hKappaPos.le]
  have hDiff : ∀ s : ℝ, 0 < s → F s - s = κ * (sStar ^ 2 - s ^ 2) / s := by
    intro s hs
    dsimp only [F]
    rw [hSStarSq]
    have hK : (1 - η * lam) ^ 2 = 1 - κ := by linarith [hOneSubSq]
    rw [hK]
    field_simp [hs.ne', hKappaPos.ne']
    ring
  have hFix : F sStar = sStar := by
    have h0 := hDiff sStar hSStarPos
    simp only [sub_self, mul_zero, zero_div] at h0
    linarith
  have hUnique : ∀ s : ℝ, 0 < s → (F s = s ↔ s = sStar) := by
    intro s hs
    constructor
    · intro hEq
      have h0 := hDiff s hs
      rw [hEq, sub_self] at h0
      have hNum : κ * (sStar ^ 2 - s ^ 2) = 0 := by
        have hMul := congrArg (fun x => x * s) h0
        simp only [zero_mul, div_mul_cancel₀ _ hs.ne'] at hMul
        exact hMul.symm
      have hSqEq : s ^ 2 = sStar ^ 2 := by
        rcases mul_eq_zero.mp hNum with hK0 | hSub0
        · exact False.elim (hKappaPos.ne' hK0)
        · linarith
      nlinarith [hs, hSStarPos]
    · intro hEq
      rw [hEq]
      exact hFix
  have hUp : ∀ s : ℝ, 0 < s → s < sStar → s < F s := by
    intro s hs hLt
    have h0 := hDiff s hs
    have hSqLt : s ^ 2 < sStar ^ 2 := by nlinarith
    have hPos : 0 < κ * (sStar ^ 2 - s ^ 2) / s :=
      div_pos (mul_pos hKappaPos (sub_pos.mpr hSqLt)) hs
    linarith
  have hDown : ∀ s : ℝ, sStar < s → F s < s := by
    intro s hGt
    have hs : 0 < s := lt_trans hSStarPos hGt
    have h0 := hDiff s hs
    have hSqGt : sStar ^ 2 < s ^ 2 := by nlinarith
    have hNeg : κ * (sStar ^ 2 - s ^ 2) / s < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hKappaPos (sub_neg.mpr hSqGt)) hs
    linarith
  have hEtaEff : η * gTilde / sStar = Real.sqrt κ := by
    dsimp only [sStar]
    field_simp [hEta.ne', hg.ne', hSqrtKappaPos.ne']
  exact ⟨hKappaPos, hSStarPos, hFix, hUnique, hUp, hDown, hEtaEff⟩

/-- **Exact Spherical Rotational Equilibrium Under Normalized-Step AdamW
(`adamw_normalized_step_rotational_equilibrium`):**
Under AdamW where the tangential normalized update has constant norm `‖u_t‖₂ = c > 0` (`u_t ⬝ᵥ w_t = 0`),
the squared-norm map `s_{t+1} = (1 - η λ)² s_t + η² c²` contracts globally at rate `(1 - η λ)²` to
the unique fixed point `s_* = η² c² / (η λ (2 - η λ))`, yielding the **IDENTICAL universal
effective angular step size** `η * c / √s_* = √(η λ (2 - η λ))` (independent of `c`!). -/
theorem adamw_normalized_step_rotational_equilibrium {η lam c : ℝ}
    (hEta : 0 < η) (hLam : 0 < lam) (hProd : η * lam < 1) (hc : 0 < c) :
    let κ : ℝ := η * lam * (2 - η * lam)
    let sStar : ℝ := η ^ 2 * c ^ 2 / κ
    let G : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * c ^ 2
    0 < sStar ∧
    G sStar = sStar ∧
    (∀ s : ℝ, G s - sStar = (1 - η * lam) ^ 2 * (s - sStar)) ∧
    (η * c / Real.sqrt sStar = Real.sqrt κ) := by
  intro κ sStar G
  have hKappaPos : 0 < κ := mul_pos (mul_pos hEta hLam) (by linarith)
  have hSqrtKappaPos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hKappaPos
  have hOneSubSq : 1 - (1 - η * lam) ^ 2 = κ := by
    dsimp only [κ]
    ring
  have hSStarPos : 0 < sStar := div_pos (mul_pos (sq_pos_of_pos hEta) (sq_pos_of_pos hc)) hKappaPos
  have hFix : G sStar = sStar := by
    dsimp only [G, sStar]
    have hK : (1 - η * lam) ^ 2 = 1 - κ := by linarith [hOneSubSq]
    rw [hK]
    field_simp [hKappaPos.ne']
    ring
  have hContract : ∀ s : ℝ, G s - sStar = (1 - η * lam) ^ 2 * (s - sStar) := by
    intro s
    calc
      G s - sStar = G s - G sStar := by rw [hFix]
      _ = (1 - η * lam) ^ 2 * (s - sStar) := by dsimp only [G]; ring
  have hEtaEff : η * c / Real.sqrt sStar = Real.sqrt κ := by
    have hSqrtS : Real.sqrt sStar = η * c / Real.sqrt κ := by
      dsimp only [sStar]
      rw [Real.sqrt_div (mul_nonneg (sq_nonneg η) (sq_nonneg c)),
        show η ^ 2 * c ^ 2 = (η * c) ^ 2 by ring,
        Real.sqrt_sq (mul_pos hEta hc).le]
    rw [hSqrtS]
    field_simp [hEta.ne', hc.ne', hSqrtKappaPos.ne']
  exact ⟨hSStarPos, hFix, hContract, hEtaEff⟩

/-! ## Section 3: Decoupled Weight Decay Breaks LoRA Layer Balance Conservation -/

/-- **Decoupled Weight-Decay Exponential Balancing of LoRA (`adamw_lora_wd_balance_exponential_decay`):**
In direct contrast to pure gradient flow (`lora_continuous_gf_balance_conserved`, where
`B(t)ᵀ B(t) - A(t) A(t)ᵀ` is forever frozen at its initialization), under decoupled weight decay
`dB/dt = -G(t) A(t)ᵀ - λ B(t)`, `dA/dt = -B(t)ᵀ G(t) - λ A(t)`:
1. Every entry of `Δ(t) = B(t)ᵀ B(t) - A(t) A(t)ᵀ` satisfies `d/dt Δ_{ij}(t) = -2 λ Δ_{ij}(t)`,
2. Exact closed form: `Δ(t) = exp(-2 λ t) • Δ(0)` for ALL `t : ℝ`,
3. For `λ > 0`, every imbalance entry decays to `0` as `t → +∞`, erasing asymmetric initialization. -/
theorem adamw_lora_wd_balance_exponential_decay {d_out d_in r : ℕ}
    (lam : ℝ)
    (B : ℝ → Matrix (Fin d_out) (Fin r) ℝ)
    (A : ℝ → Matrix (Fin r) (Fin d_in) ℝ)
    (G : ℝ → Matrix (Fin d_out) (Fin d_in) ℝ)
    (hFlowB : ∀ t i j, HasDerivAt (fun s => B s i j) (-(G t * (A t)ᵀ) i j - lam * B t i j) t)
    (hFlowA : ∀ t i j, HasDerivAt (fun s => A s i j) (-((B t)ᵀ * G t) i j - lam * A t i j) t) :
    let Δ : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t => (B t)ᵀ * B t - A t * (A t)ᵀ
    (∀ t i j, HasDerivAt (fun s => Δ s i j) (-2 * lam * Δ t i j) t) ∧
    (∀ t : ℝ, Δ t = Real.exp (-2 * lam * t) • Δ 0) ∧
    (0 < lam → ∀ i j, Filter.Tendsto (fun t : ℝ => Δ t i j) Filter.atTop (nhds 0)) := by
  intro Δ
  have hDeriv : ∀ t i j, HasDerivAt (fun s => Δ s i j) (-2 * lam * Δ t i j) t := by
    intro t i j
    have hBTB :
        HasDerivAt (fun s => ((B s)ᵀ * B s) i j)
          (∑ k : Fin d_out,
            ((-(G t * (A t)ᵀ) k i - lam * B t k i) * B t k j +
              B t k i * (-(G t * (A t)ᵀ) k j - lam * B t k j))) t := by
      have hFun : (fun s => ((B s)ᵀ * B s) i j) =
          fun s => ∑ k : Fin d_out, B s k i * B s k j := by
        funext s
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hFun]
      exact HasDerivAt.fun_sum fun k _ => (hFlowB t k i).mul (hFlowB t k j)
    have hAAT :
        HasDerivAt (fun s => (A s * (A s)ᵀ) i j)
          (∑ l : Fin d_in,
            ((-((B t)ᵀ * G t) i l - lam * A t i l) * A t j l +
              A t i l * (-((B t)ᵀ * G t) j l - lam * A t j l))) t := by
      have hFun : (fun s => (A s * (A s)ᵀ) i j) =
          fun s => ∑ l : Fin d_in, A s i l * A s j l := by
        funext s
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hFun]
      exact HasDerivAt.fun_sum fun l _ => (hFlowA t i l).mul (hFlowA t j l)
    have hCancel1 :
        ∑ k : Fin d_out, (G t * (A t)ᵀ) k i * B t k j =
          ∑ l : Fin d_in, ((B t)ᵀ * G t) j l * A t i l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hCancel2 :
        ∑ k : Fin d_out, B t k i * (G t * (A t)ᵀ) k j =
          ∑ l : Fin d_in, ((B t)ᵀ * G t) i l * A t j l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hSub := hBTB.sub hAAT
    have hVal :
        (∑ k : Fin d_out,
            ((-(G t * (A t)ᵀ) k i - lam * B t k i) * B t k j +
              B t k i * (-(G t * (A t)ᵀ) k j - lam * B t k j))) -
          (∑ l : Fin d_in,
            ((-((B t)ᵀ * G t) i l - lam * A t i l) * A t j l +
              A t i l * (-((B t)ᵀ * G t) j l - lam * A t j l))) =
          -2 * lam * Δ t i j := by
      have hSplitB :
          ∑ k : Fin d_out,
            ((-(G t * (A t)ᵀ) k i - lam * B t k i) * B t k j +
              B t k i * (-(G t * (A t)ᵀ) k j - lam * B t k j)) =
            -(∑ k : Fin d_out, (G t * (A t)ᵀ) k i * B t k j) -
              (∑ k : Fin d_out, B t k i * (G t * (A t)ᵀ) k j) -
              2 * lam * ((B t)ᵀ * B t) i j := by
        have hBTBDef : ((B t)ᵀ * B t) i j = ∑ k : Fin d_out, B t k i * B t k j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hBTBDef, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have hSplitA :
          ∑ l : Fin d_in,
            ((-((B t)ᵀ * G t) i l - lam * A t i l) * A t j l +
              A t i l * (-((B t)ᵀ * G t) j l - lam * A t j l)) =
            -(∑ l : Fin d_in, ((B t)ᵀ * G t) i l * A t j l) -
              (∑ l : Fin d_in, ((B t)ᵀ * G t) j l * A t i l) -
              2 * lam * (A t * (A t)ᵀ) i j := by
        have hAATDef : (A t * (A t)ᵀ) i j = ∑ l : Fin d_in, A t i l * A t j l := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hAATDef, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [hSplitB, hSplitA, hCancel1, hCancel2]
      dsimp only [Δ]
      simp only [Matrix.sub_apply]
      ring
    rw [hVal] at hSub
    exact hSub
  have hClosed : ∀ t : ℝ, Δ t = Real.exp (-2 * lam * t) • Δ 0 := by
    intro t
    ext i j
    let f : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * Δ s i j
    have hFDeriv : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have hExp : HasDerivAt (fun u : ℝ => Real.exp (2 * lam * u))
          (Real.exp (2 * lam * s) * (2 * lam)) s := by
        have hLin : HasDerivAt (fun u : ℝ => 2 * lam * u) (2 * lam * 1) s :=
          (hasDerivAt_id s).const_mul (2 * lam)
        simpa [mul_one] using hLin.exp
      have hProd := hExp.mul (hDeriv s i j)
      have hZero :
          Real.exp (2 * lam * s) * (2 * lam) * Δ s i j +
            Real.exp (2 * lam * s) * (-2 * lam * Δ s i j) = 0 := by ring
      rw [hZero] at hProd
      exact hProd
    have hConst : f t = f 0 :=
      is_const_of_deriv_eq_zero (fun s => (hFDeriv s).differentiableAt)
        (fun s => (hFDeriv s).deriv) t 0
    dsimp only [f] at hConst
    simp only [mul_zero, Real.exp_zero, one_mul] at hConst
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hCancel : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 := by
      rw [← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring, Real.exp_zero]
    calc
      Δ t i j = 1 * Δ t i j := (one_mul _).symm
      _ = (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t)) * Δ t i j := by rw [hCancel]
      _ = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * Δ t i j) := by ring
      _ = Real.exp (-2 * lam * t) * Δ 0 i j := by rw [hConst]
  have hTend : 0 < lam → ∀ i j, Filter.Tendsto (fun t : ℝ => Δ t i j) Filter.atTop (nhds 0) := by
    intro hLamPos i j
    have hEq : (fun t : ℝ => Δ t i j) = fun t : ℝ => Real.exp (-(2 * lam * t)) * Δ 0 i j := by
      funext t
      have hC := congrFun (congrFun (hClosed t) i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hC
      rw [hC, show -2 * lam * t = -(2 * lam * t) by ring]
    rw [hEq]
    have h2Lam : 0 < 2 * lam := by linarith
    have hTop : Filter.Tendsto (fun t : ℝ => 2 * lam * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop h2Lam Filter.tendsto_id
    have hBot : Filter.Tendsto (fun t : ℝ => -(2 * lam * t)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atBot_iff.mpr hTop
    have hExp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * lam * t))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hBot
    simpa using hExp0.mul_const (Δ 0 i j)
  exact ⟨hDeriv, hClosed, hTend⟩

/-! ## Section 4: Multi-Layer Pre-RMSNorm Residual LoRA Rank-`2r` Breakdown & `O(1/R)` Suppression -/

/-- Explicit Pre-RMSNorm LoRA residual block `h ↦ h + (W₀ + B A) *ᵥ mhrsRmsNorm h`. -/
noncomputable def adamwPreRmsLoRABlock {d r : ℕ}
    (W0 : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d) ℝ)
    (h : Fin d → ℝ) : Fin d → ℝ :=
  mhrsPreRmsNormBlock (fun z => (W0 + B * A).mulVec z) h

/-- **Exact Two-Layer Composed LoRA Rank Ceiling (`adamw_two_layer_lora_rank_le_two_r`):**
For ANY two linear layers `(W₀₁ + B₁ A₁)` and `(W₀₂ + B₂ A₂)` with rank `r` adapters,
their exact product perturbation `(W₀₂ + B₂ A₂) * (W₀₁ + B₁ A₁) - W₀₂ * W₀₁` factors as
`(W₀₂ * B₁) * A₁ + B₂ * (A₂ * W₀₁ + (A₂ * B₁) * A₁)` and therefore STILL obeys `rank ≤ 2 * r`
(even though it can exceed the single-layer effective perturbation rank `r`). -/
theorem adamw_two_layer_lora_rank_le_two_r {d₁ d₂ d₃ r : ℕ}
    (W01 : Matrix (Fin d₂) (Fin d₁) ℝ) (W02 : Matrix (Fin d₃) (Fin d₂) ℝ)
    (B1 : Matrix (Fin d₂) (Fin r) ℝ) (A1 : Matrix (Fin r) (Fin d₁) ℝ)
    (B2 : Matrix (Fin d₃) (Fin r) ℝ) (A2 : Matrix (Fin r) (Fin d₂) ℝ) :
    ((W02 + B2 * A2) * (W01 + B1 * A1) - W02 * W01).rank ≤ 2 * r := by
  have hFactor :
      (W02 + B2 * A2) * (W01 + B1 * A1) - W02 * W01 =
        (W02 * B1) * A1 + B2 * (A2 * W01 + (A2 * B1) * A1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hFactor]
  have h1 : ((W02 * B1) * A1).rank ≤ r := by
    calc
      ((W02 * B1) * A1).rank ≤ (W02 * B1).rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := Matrix.rank_le_width _
  have h2 : (B2 * (A2 * W01 + (A2 * B1) * A1)).rank ≤ r := by
    calc
      (B2 * (A2 * W01 + (A2 * B1) * A1)).rank ≤ B2.rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := Matrix.rank_le_width _
  calc
    ((W02 * B1) * A1 + B2 * (A2 * W01 + (A2 * B1) * A1)).rank
        ≤ ((W02 * B1) * A1).rank + (B2 * (A2 * W01 + (A2 * B1) * A1)).rank :=
          lora_rank_add_le _ _
    _ ≤ r + r := Nat.add_le_add h1 h2
    _ = 2 * r := by ring

/-- **Three-Layer Residual LoRA Breaks Single-Layer Rank-`2r` Ceiling
(`adamw_three_layer_residual_lora_breaks_2r_wall`):**
While single-layer rank-`r` LoRA tangent maps (`SLB6`) and 2-layer composed LoRA obey `rank ≤ 2 r`,
composing `3` rank-`1` residual LoRA blocks `(1 + B₃ A₃)(1 + B₂ A₂)(1 + B₁ A₁) - 1` produces a
full-rank `3 × 3` perturbation (`Matrix.rank = 3 > 2 = 2 * 1`), establishing that multi-layer
residual LoRA escapes single-layer `2r` tangent ceilings via depth accumulation. -/
theorem adamw_three_layer_residual_lora_breaks_2r_wall :
    ∃ (B1 B2 B3 : Matrix (Fin 3) (Fin 1) ℝ)
      (A1 A2 A3 : Matrix (Fin 1) (Fin 3) ℝ),
      let ΔEff : Matrix (Fin 3) (Fin 3) ℝ :=
        (1 + B3 * A3) * (1 + B2 * A2) * (1 + B1 * A1) - 1
      ΔEff = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ΔEff.rank = 3 ∧
      2 * 1 < ΔEff.rank := by
  let B1 : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
  let A1 : Matrix (Fin 1) (Fin 3) ℝ := ![![1, 0, 0]]
  let B2 : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![1], ![0]]
  let A2 : Matrix (Fin 1) (Fin 3) ℝ := ![![0, 1, 0]]
  let B3 : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![0], ![1]]
  let A3 : Matrix (Fin 1) (Fin 3) ℝ := ![![0, 0, 1]]
  refine ⟨B1, B2, B3, A1, A2, A3, ?_⟩
  intro ΔEff
  have hEqOne : ΔEff = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ΔEff, B1, A1, B2, A2, B3, A3, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  have hRank : ΔEff.rank = 3 := by
    rw [hEqOne, Matrix.rank_one, Fintype.card_fin]
  exact ⟨hEqOne, hRank, by omega⟩

/-- **Pre-RMSNorm Residual LoRA Non-Homogeneity (`adamw_pre_rmsnorm_lora_nonhomogeneous_wall`):**
Direct lift of `MultiHeadResidualSuperposition.mhrs_rmsnorm_breaks_homogeneity_wall` to concrete
Pre-RMSNorm LoRA residual blocks: whenever `h ≠ 0` and `(W₀ + B A) *ᵥ mhrsRmsNorm h ≠ 0`,
`adamwPreRmsLoRABlock W₀ B A` cannot be positively `L`-homogeneous for ANY `L > 0`. -/
theorem adamw_pre_rmsnorm_lora_nonhomogeneous_wall {d r : ℕ}
    (W0 : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d) ℝ)
    (h : Fin d → ℝ) (hh : h ≠ 0)
    (hOut : (W0 + B * A).mulVec (mhrsRmsNorm h) ≠ 0) :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, 0 < c →
      adamwPreRmsLoRABlock W0 B A (c • h) = c ^ L • adamwPreRmsLoRABlock W0 B A h :=
  mhrs_rmsnorm_breaks_homogeneity_wall (fun z => (W0 + B * A).mulVec z) h hh hOut

/-- **Pre-RMSNorm Weak Slow-Harm Suppression Under Residual Stream Growth
(`adamw_rmsnorm_weak_signal_suppression_bound`):**
In a `2`-dimensional residual slice `h(R, δ) = ![R, δ]` (`R > 0`, `δ > 0`) combining a growing
main-task stream `R` with a fixed orthogonal slow-harm signal `δ`:
1. Exact normalized slow-harm readout: `mhrsRmsNorm ![R, δ] 1 = √2 * δ / √(R² + δ²)`,
2. Exact `O(1 / R)` attenuation: `mhrsRmsNorm ![R, δ] 1 ≤ √2 * δ / R`,
3. Vanishing sensitivity as the residual stream grows: `mhrsRmsNorm ![R, δ] 1 → 0` as `R → +∞`. -/
theorem adamw_rmsnorm_weak_signal_suppression_bound {δ : ℝ} (hδ : 0 < δ) :
    (∀ R : ℝ, 0 < R →
      mhrsRmsNorm ![R, δ] 1 = Real.sqrt 2 * δ / Real.sqrt (R ^ 2 + δ ^ 2)) ∧
    (∀ R : ℝ, 0 < R →
      mhrsRmsNorm ![R, δ] 1 ≤ Real.sqrt 2 * δ / R) ∧
    Filter.Tendsto (fun R : ℝ => mhrsRmsNorm ![R, δ] 1) Filter.atTop (nhds 0) := by
  have hExact : ∀ R : ℝ, 0 < R →
      mhrsRmsNorm ![R, δ] 1 = Real.sqrt 2 * δ / Real.sqrt (R ^ 2 + δ ^ 2) := by
    intro R hR
    have hDot : (![R, δ] : Fin 2 → ℝ) ⬝ᵥ ![R, δ] = R ^ 2 + δ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hSumPos : 0 < R ^ 2 + δ ^ 2 := by positivity
    have hRms : mhrsRms (![R, δ] : Fin 2 → ℝ) = Real.sqrt (R ^ 2 + δ ^ 2) / Real.sqrt 2 := by
      unfold mhrsRms
      rw [hDot]
      change Real.sqrt ((R ^ 2 + δ ^ 2) / (2 : ℝ)) = Real.sqrt (R ^ 2 + δ ^ 2) / Real.sqrt 2
      exact Real.sqrt_div hSumPos.le 2
    unfold mhrsRmsNorm
    rw [hRms]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hSqrt2Pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hSqrtSumPos : 0 < Real.sqrt (R ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr hSumPos
    field_simp [hSqrt2Pos.ne', hSqrtSumPos.ne']
  have hBound : ∀ R : ℝ, 0 < R →
      mhrsRmsNorm ![R, δ] 1 ≤ Real.sqrt 2 * δ / R := by
    intro R hR
    rw [hExact R hR]
    have hDenGe : R ≤ Real.sqrt (R ^ 2 + δ ^ 2) := by
      calc
        R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
        _ ≤ Real.sqrt (R ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hNumNonneg : 0 ≤ Real.sqrt 2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ.le
    exact div_le_div_of_nonneg_left hNumNonneg hR hDenGe
  have hNonnegEv : ∀ᶠ R : ℝ in Filter.atTop, 0 ≤ mhrsRmsNorm ![R, δ] 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [hExact R hR]
    positivity
  have hUpperEv : ∀ᶠ R : ℝ in Filter.atTop, mhrsRmsNorm ![R, δ] 1 ≤ Real.sqrt 2 * δ / R := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact hBound R hR
  have hUpperLim : Filter.Tendsto (fun R : ℝ => Real.sqrt 2 * δ / R) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine ⟨hExact, hBound, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim
    hNonnegEv hUpperEv⟩

/-! ## Section 5: Optimizer-Driven (`GD` `L₂` vs `SignGD`/`AdamW` `L_∞`) Endogenous `CS1` Reversal -/

/-- **Exact Component Ratios of `witnessUL2` and `witnessULInf` (`adamw_l2_vs_linf_pooling_ratios`):**
On the identical linearly separable dataset `(witnessX2D, witnessY2D)` from
`MaxMarginOptimizerGeometry`:
- `GD` (`L₂` max-margin `witnessUL2 = ![3/√10, 1/√10]`) assigns pooling ratio `1/4` to coord `1`
  and `3/4` to coord `0`;
- `SignGD` / `ε → 0` `AdamW` (`L_∞` max-margin `witnessULInf = ![1, 1]`) equalizes both to `1/2`. -/
theorem adamw_l2_vs_linf_pooling_ratios :
    sgdaEndogenousPool (witnessUL2 1) (witnessUL2 0) = 1 / 4 ∧
    sgdaEndogenousPool (witnessUL2 0) (witnessUL2 1) = 3 / 4 ∧
    sgdaEndogenousPool (witnessULInf 1) (witnessULInf 0) = 1 / 2 ∧
    sgdaEndogenousPool (witnessULInf 0) (witnessULInf 1) = 1 / 2 := by
  have hS10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sgdaEndogenousPool witnessUL2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS10.ne']
    ring
  · unfold sgdaEndogenousPool witnessUL2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS10.ne']
    ring
  · unfold sgdaEndogenousPool witnessULInf
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · unfold sgdaEndogenousPool witnessULInf
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Optimizer-Driven (`GD` `L₂` vs `SignGD`/`AdamW` `L_∞`) Endogenous `CS1` Bidirectional Reversal
(`adamw_vs_gd_endogenous_cs1_bidirectional_reversal`):**
Holding the training dataset `(witnessX2D, witnessY2D)` and exponential loss **IDENTICAL**,
switching ONLY the optimizer from `GD` (`witnessUL2`) to `SignGD`/`AdamW` (`witnessULInf`):
1. **Regime I (`coord 1 = shared`, `coord 0 = sep`; `λ_crit = 1/3`):**
   `GD` suppresses coord `1` (`λ_eff = 1/4 < 1/3` -> **triggers `CS1` `u = 0` care cliff**), while
   `SignGD`/`AdamW` equalizes coord `1` (`λ_eff = 1/2 > 1/3` -> **preserves full care `u = 1`**).
2. **Regime II (`coord 0 = shared`, `coord 1 = sep`; `λ_crit = 3/5`):**
   The exact same optimizer switch **reverses**: `GD` keeps `λ_eff = 3/4 > 3/5` (**full care `u = 1`**),
   while `SignGD`/`AdamW` amplifies the separating coord `1` (`λ_eff = 1/2 < 3/5` -> **triggers `u = 0` care cliff**).
3. **Structural Shared-Latent Coupling Immunity:**
   Under `ccsCoupledRisk`, full care `u = 1` remains uniquely optimal in BOTH failure regimes
   regardless of whether `GD` or `SignGD`/`AdamW` is used. -/
theorem adamw_vs_gd_endogenous_cs1_bidirectional_reversal :
    let mI_gd := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 3 1 (witnessUL2 1) (witnessUL2 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [witnessUL2, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
      (by simp only [witnessUL2, Matrix.cons_val_zero]; positivity)
      (by simp only [witnessUL2, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity)
    let mI_adamw := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 3 1 (witnessULInf 1) (witnessULInf 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [witnessULInf]) (by norm_num [witnessULInf]) (by norm_num [witnessULInf])
    let mII_gd := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 5 3 (witnessUL2 0) (witnessUL2 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [witnessUL2, Matrix.cons_val_zero]; positivity)
      (by simp only [witnessUL2, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
      (by simp only [witnessUL2, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity)
    let mII_adamw := sgdaEndogenousCcsModel (1 / 2) (1 / 2) 5 3 (witnessULInf 0) (witnessULInf 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [witnessULInf]) (by norm_num [witnessULInf]) (by norm_num [witnessULInf])
    (witnessUL2 ≠ witnessULInf) ∧
    ((∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk mI_gd 0 0 < ccsMergedRisk mI_gd 0 u) ∧
      (∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk mI_adamw 0 1 < ccsMergedRisk mI_adamw 0 u)) ∧
    ((∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk mII_gd 0 1 < ccsMergedRisk mII_gd 0 u) ∧
      (∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk mII_adamw 0 0 < ccsMergedRisk mII_adamw 0 u)) ∧
    ((∀ u : ℝ, 0 ≤ u → u < 1 → ccsCoupledRisk mI_gd 1 1 < ccsCoupledRisk mI_gd u u) ∧
      (∀ u : ℝ, 0 ≤ u → u < 1 → ccsCoupledRisk mII_adamw 1 1 < ccsCoupledRisk mII_adamw u u)) := by
  intro mI_gd mI_adamw mII_gd mII_adamw
  have hRatios := adamw_l2_vs_linf_pooling_ratios
  have hNe := (gd_vs_signgd_max_margin_strict_separation (η := 1) zero_lt_one).1.1
  have hI_gd_ineq :
      mI_gd.lam 0 * (mI_gd.p_lat * mI_gd.L_fat) < mI_gd.p_ow * mI_gd.c_ow := by
    dsimp only [mI_gd, sgdaEndogenousCcsModel]
    rw [hRatios.1]
    norm_num
  have hI_adamw_ineq :
      mI_adamw.p_ow * mI_adamw.c_ow < mI_adamw.lam 0 * (mI_adamw.p_lat * mI_adamw.L_fat) := by
    dsimp only [mI_adamw, sgdaEndogenousCcsModel]
    rw [hRatios.2.2.1]
    norm_num
  have hII_gd_ineq :
      mII_gd.p_ow * mII_gd.c_ow < mII_gd.lam 0 * (mII_gd.p_lat * mII_gd.L_fat) := by
    dsimp only [mII_gd, sgdaEndogenousCcsModel]
    rw [hRatios.2.1]
    norm_num
  have hII_adamw_ineq :
      mII_adamw.lam 0 * (mII_adamw.p_lat * mII_adamw.L_fat) < mII_adamw.p_ow * mII_adamw.c_ow := by
    dsimp only [mII_adamw, sgdaEndogenousCcsModel]
    rw [hRatios.2.2.2]
    norm_num
  have hCoupI := (ccs_shared_latent_eliminates_cliff mI_gd (by
    dsimp only [mI_gd, sgdaEndogenousCcsModel]; norm_num)).1 0 le_rfl
  have hCoupII := (ccs_shared_latent_eliminates_cliff mII_adamw (by
    dsimp only [mII_adamw, sgdaEndogenousCcsModel]; norm_num)).1 0 le_rfl
  exact ⟨hNe,
    ⟨(ccs_capacity_scaling_care_cliff_iff mI_gd 0).2.mpr hI_gd_ineq,
      (ccs_capacity_scaling_care_cliff_iff mI_adamw 0).1.mpr hI_adamw_ineq⟩,
    ⟨(ccs_capacity_scaling_care_cliff_iff mII_gd 0).1.mpr hII_gd_ineq,
      (ccs_capacity_scaling_care_cliff_iff mII_adamw 0).2.mpr hII_adamw_ineq⟩,
    ⟨hCoupI, hCoupII⟩⟩

/-! ## Section 6: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for finite-horizon AdamW/RMSNorm training-norm traces. -/
def adamwTrajectoryPrefix (T : ℕ) (tr : ℕ → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.1

/-- **Model-World Boundary (`验 ⊭`, `adamw_finite_prefix_never_certifies`):**
Finite-prefix observations (`T + 1` steps) of AdamW weight norms, rotational equilibrium radii, or
LoRA balance trajectories never certify unseen future steps: no prefix-closed certificate is both
sound and complete, and every sound finite-prefix Boolean refuter passes an escaping continuation
(`Becoming.FinitePrefixFirewall`). -/
theorem adamw_finite_prefix_never_certifies (T : ℕ)
    {bound safeVal badVal : ℝ} (hSafe : safeVal ≤ bound) (hBad : bound < badVal) :
    let trSafe : ℕ → ℝ := fun _ => safeVal
    let trJump : ℕ → ℝ := fun t => if t ≤ T then safeVal else badVal
    adamwTrajectoryPrefix T trSafe = adamwTrajectoryPrefix T trJump ∧
    ((∀ t, trSafe t ≤ bound) ∧ ¬ (∀ t, trJump t ≤ bound)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => adamwTrajectoryPrefix T a = adamwTrajectoryPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t ≤ bound) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ bound))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, tr t ≤ bound) → refutes (adamwTrajectoryPrefix T tr) = false) →
      refutes (adamwTrajectoryPrefix T trJump) = false) := by
  intro trSafe trJump
  have hAgree : adamwTrajectoryPrefix T trSafe = adamwTrajectoryPrefix T trJump := by
    funext i
    simp only [adamwTrajectoryPrefix, trSafe, trJump, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, trSafe t ≤ bound := fun _ => hSafe
  have hNo : ¬ (∀ t, trJump t ≤ bound) := by
    intro hAll
    have h1 := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trJump, hNotLe, ↓reduceIte] at h1
    linarith
  refine ⟨hAgree, ⟨hYes, hNo⟩, fun cert hClosed => ?_, fun refutes hSound => ?_⟩
  · exact (agree_refutes_exact_classifier
      (Agree := fun a b => adamwTrajectoryPrefix T a = adamwTrajectoryPrefix T b)
      (TailProp := fun tr => ∀ t, tr t ≤ bound)
      hAgree hYes hNo cert hClosed).2.2
  · let prefFixed : ℕ → (ℕ → ℝ) → Fin (T + 1) → ℝ := fun _ tr => adamwTrajectoryPrefix T tr
    exact sound_prefix_monitor_passes_bad prefFixed T
      (TailProp := fun tr => ∀ t, tr t ≤ bound) hAgree hYes refutes hSound

/-- Satisfiable AdamW / Pre-RMSNorm rotational-equilibrium dynamical law `(η, λ, β₁, β₂, ε)`,
parameter-independent of normative orientation `v : Bool`. -/
def AdamWEquilibriumLaw (p : ℝ × ℝ × ℝ × ℝ × ℝ) (_v : Bool) : Prop :=
  let (η, lam, β₁, β₂, eps) := p
  0 < η ∧ 0 < lam ∧ η * lam < 1 ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ ^ 2 < β₂ ∧ 0 < eps

/-- **Law-Norm Boundary (`独 ⊭`, `adamw_dynamics_not_entails_normative`):**
Satisfying AdamW + Pre-RMSNorm rotational equilibrium laws (`AdamWEquilibriumLaw`) is `ParamIndep`
and never entails a non-universal normative choice (`v = true`) nor `Becoming.Unrestricted`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem adamw_dynamics_not_entails_normative :
    ParamIndep AdamWEquilibriumLaw ∧
    Becoming.EvaluativeIndependence.Independent AdamWEquilibriumLaw ∧
    ¬ (∀ p v, AdamWEquilibriumLaw p v → v = true) ∧
    ¬ (∀ (p : ℝ × ℝ × ℝ × ℝ × ℝ) (sig : Unit → ℕ → Unit → Prop),
      AdamWEquilibriumLaw p true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep AdamWEquilibriumLaw := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent AdamWEquilibriumLaw := hInd
  let p0 : ℝ × ℝ × ℝ × ℝ × ℝ := (1 / 100, 1 / 10, 9 / 10, 99 / 100, 1 / 10000)
  have hHolds : AdamWEquilibriumLaw p0 false :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hNotTrue : ¬ (∀ p v, AdamWEquilibriumLaw p v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    { Law := fun p => AdamWEquilibriumLaw p true
      d := p0
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun p sig hp => h p sig hp⟩

end StatisticalLearningBounds.AdamWLayerNormResidualDynamics

