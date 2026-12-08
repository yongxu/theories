import StatisticalLearningBounds.FlatnessStability
import StatisticalLearningBounds.HomogeneousKKTImplicitBias
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Discrete Non-Homogeneous Edge-of-Stability Models (`StatisticalLearningBounds.NonHomogeneousDiscreteEoS`)

Exact closed-form non-homogeneous Edge-of-Stability (EoS) models breaking positive homogeneity
and layerwise balance while admitting exact sharpness, stability-region, progressive-sharpening,
and period-2 bifurcation characterizations:

## Main Results

1. **Model A — Non-Homogeneous Biased Factorization (`eos_biasedLoss`):**
   - `eos_biased_not_homogeneous`: `u * v + b` fails `lyuLi_IsPosHomogeneous L` for every `L : ℝ`.
   - `eos_biased_breaks_layer_balance`: along gradient flow `u' = -r v, v' = -r u, b' = -r`
     (`r = u v + b - 1`), `u^2 - v^2` is identically conserved while `d/dt (u^2 - b^2) =
     -2 r (u v - b) ≠ 0` at an explicit witness.
   - `eos_biased_manifold_sharpness_eq` & `eos_biased_flatness_region_iff`: on the zero-loss
     manifold `u * v + b = 1`, the exact `3 × 3` Hessian `g ⊗ g` (`g = ![v, u, 1]`) has unique
     nonzero normal sharpness `u^2 + v^2 + 1 ≥ 1`, so linear GD stability holds iff
     `u^2 + v^2 < 2 / η - 1` (empty for `η ≥ 2`).

2. **Model B — Exact Non-Homogeneous Softening Potential (`eos_softLoss`):**
   - `eos_soft_grad_eq` & `eos_soft_hess_eq`: exact 1st and 2nd `HasDerivAt` laws
     `g(x) = a (x - c) / (1 + (x - c)^2)` and `S(x) = a (1 - (x - c)^2) / (1 + (x - c)^2)^2`.
   - `eos_soft_progressive_sharpening`: for `0 ≤ z₁ < z₂ ≤ 1` (`a > 0`),
     `S(c + z₂) < S(c + z₁)` (moving toward `c` strictly sharpens toward `a`).
   - `eos_soft_exact_period2_orbit` & `eos_soft_period2_exists_iff_above_threshold`: for
     `Φ(x) = x - η g(x)`, a symmetric nontrivial 2-cycle `x_± = c ± r` (`r > 0`) exists iff
     `2 / η < a`, with unique amplitude `r = √(η * a / 2 - 1)`.
   - `eos_soft_period2_multiplier_eq` & `eos_soft_period2_stable_iff`: exact `HasDerivAt`
     2-step chain-rule multiplier `(Φ ∘ Φ)'(c + r) = (3 - 8 / (η * a)) ^ 2`, and
     `|(Φ ∘ Φ)'(c + r)| < 1 ↔ 2 / η < a ∧ a < 4 / η`.
-/

namespace StatisticalLearningBounds.NonHomogeneousDiscreteEoS

open PassThrough Becoming.Representation
  StatisticalLearningBounds.FlatnessStability
  StatisticalLearningBounds.HomogeneousKKTImplicitBias
open scoped BigOperators Topology

/-! ## 1. Model A — Non-Homogeneous Biased Factorization -/

/-- Non-homogeneous biased factorization squared loss
`eos_biasedLoss u v b = (1 / 2) * (u * v + b - 1) ^ 2`. -/
noncomputable def eos_biasedLoss (u v b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * v + b - 1) ^ 2

/-- Biased scalar factorization predictor `(θ 0) * (θ 1) + (θ 2)` on `Fin 3 → ℝ`. -/
def eos_biasedPred (θ : Fin 3 → ℝ) (_ : Unit) : ℝ :=
  θ 0 * θ 1 + θ 2

/-- `u * v + b` fails positive `L`-homogeneity for every exponent `L : ℝ`. -/
theorem eos_biased_not_homogeneous (L : ℝ) :
    ¬ lyuLi_IsPosHomogeneous L eos_biasedPred := by
  intro hHom
  have hQuad := hHom 2 ![1, 1, 0] () (by norm_num)
  have hLin := hHom 2 ![0, 0, 1] () (by norm_num)
  have hQuadVal : eos_biasedPred ((2 : ℝ) • ![1, 1, 0]) () = 4 := by
    simp [eos_biasedPred]
    norm_num
  have hQuadBase : eos_biasedPred ![1, 1, 0] () = 1 := by
    simp [eos_biasedPred]
  have hLinVal : eos_biasedPred ((2 : ℝ) • ![0, 0, 1]) () = 2 := by
    simp [eos_biasedPred]
  have hLinBase : eos_biasedPred ![0, 0, 1] () = 1 := by
    simp [eos_biasedPred]
  rw [hQuadVal, hQuadBase, mul_one] at hQuad
  rw [hLinVal, hLinBase, mul_one] at hLin
  linarith

/-- Scalar-argument form showing `u * v + b` fails positive `L`-homogeneity for every `L : ℝ`. -/
theorem eos_biased_scalar_not_homogeneous (L : ℝ) :
    ¬ ∀ (c u v b : ℝ), 0 < c → (c * u) * (c * v) + (c * b) = c ^ L * (u * v + b) := by
  intro hHom
  apply eos_biased_not_homogeneous L
  intro c θ _ hc
  simpa [eos_biasedPred, Pi.smul_apply, smul_eq_mul] using hHom c (θ 0) (θ 1) (θ 2) hc

/-- Continuous-time gradient flow ODE for `eos_biasedLoss` at time `t`. -/
structure eos_BiasedGradFlowAt (u v b : ℝ → ℝ) (t : ℝ) : Prop where
  du : HasDerivAt u (-((u t * v t + b t - 1) * v t)) t
  dv : HasDerivAt v (-((u t * v t + b t - 1) * u t)) t
  db : HasDerivAt b (-(u t * v t + b t - 1)) t

/-- Along `eos_BiasedGradFlowAt`, `u^2 - v^2` has zero derivative while `u^2 - b^2` has
derivative `-2 * (u t * v t + b t - 1) * (u t * v t - b t)`. -/
theorem eos_biased_layer_balance_laws {u v b : ℝ → ℝ} {t : ℝ}
    (hFlow : eos_BiasedGradFlowAt u v b t) :
    HasDerivAt (fun s => u s ^ 2 - v s ^ 2) 0 t ∧
    HasDerivAt (fun s => u s ^ 2 - b s ^ 2)
      (-2 * (u t * v t + b t - 1) * (u t * v t - b t)) t := by
  let r : ℝ := u t * v t + b t - 1
  have hu2 : HasDerivAt (fun s => u s ^ 2) (2 * u t * (-(r * v t))) t := by
    convert hFlow.du.fun_pow 2 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  have hv2 : HasDerivAt (fun s => v s ^ 2) (2 * v t * (-(r * u t))) t := by
    convert hFlow.dv.fun_pow 2 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  have hb2 : HasDerivAt (fun s => b s ^ 2) (2 * b t * (-r)) t := by
    convert hFlow.db.fun_pow 2 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  constructor
  · convert hu2.sub hv2 using 1
    ring
  · convert hu2.sub hb2 using 1
    dsimp [r]
    ring

/-- Global conservation of `u^2 - v^2` along any trajectory satisfying `eos_BiasedGradFlowAt`
at every time `t : ℝ`. -/
theorem eos_biased_uv_balance_conserved {u v b : ℝ → ℝ}
    (hFlow : ∀ t : ℝ, eos_BiasedGradFlowAt u v b t) (t₁ t₂ : ℝ) :
    u t₁ ^ 2 - v t₁ ^ 2 = u t₂ ^ 2 - v t₂ ^ 2 := by
  have hDiff : Differentiable ℝ (fun s => u s ^ 2 - v s ^ 2) :=
    fun s => (eos_biased_layer_balance_laws (hFlow s)).1.differentiableAt
  have hDerivZero : ∀ s : ℝ, deriv (fun z => u z ^ 2 - v z ^ 2) s = 0 :=
    fun s => (eos_biased_layer_balance_laws (hFlow s)).1.deriv
  exact is_const_of_deriv_eq_zero hDiff hDerivZero t₁ t₂

/-- Concrete gradient-flow witness where `u^2 - v^2` has zero derivative while `u^2 - b^2` has
strictly nonzero derivative `-2 * r * (u * v - b) ≠ 0`. -/
structure eos_BiasedBalanceBreakAt (u v b : ℝ → ℝ) : Prop where
  flow_at_zero : eos_BiasedGradFlowAt u v b 0
  uv_deriv_zero : HasDerivAt (fun s => u s ^ 2 - v s ^ 2) 0 0
  ub_deriv_val : HasDerivAt (fun s => u s ^ 2 - b s ^ 2)
    (-2 * (u 0 * v 0 + b 0 - 1) * (u 0 * v 0 - b 0)) 0
  ub_deriv_ne_zero : -2 * (u 0 * v 0 + b 0 - 1) * (u 0 * v 0 - b 0) ≠ 0

/-- Existence of a trajectory witness breaking `u^2 - b^2` conservation under
`eos_BiasedGradFlowAt`. -/
def eos_BiasedBalanceBreakWitness : Prop :=
  ∃ u v b : ℝ → ℝ, eos_BiasedBalanceBreakAt u v b

/-- Along gradient flow of `eos_biasedLoss`, `u^2 - v^2` is conserved everywhere, `d/dt (u^2 - b^2)`
equals `-2 * (u * v + b - 1) * (u * v - b)`, and an explicit trajectory witness at `(2, 1, 0)`
breaks `u^2 - b^2` conservation with derivative `-4 ≠ 0`. -/
theorem eos_biased_breaks_layer_balance :
    (∀ (u v b : ℝ → ℝ), (∀ t : ℝ, eos_BiasedGradFlowAt u v b t) →
      ∀ t₁ t₂ : ℝ, u t₁ ^ 2 - v t₁ ^ 2 = u t₂ ^ 2 - v t₂ ^ 2) ∧
    (∀ (u v b : ℝ → ℝ) (t : ℝ), eos_BiasedGradFlowAt u v b t →
      HasDerivAt (fun s => u s ^ 2 - b s ^ 2)
        (-2 * (u t * v t + b t - 1) * (u t * v t - b t)) t) ∧
    eos_BiasedBalanceBreakWitness := by
  refine ⟨fun _ _ _ hFlow t₁ t₂ => eos_biased_uv_balance_conserved hFlow t₁ t₂,
    fun _ _ _ _ hFlow => (eos_biased_layer_balance_laws hFlow).2, ?_⟩
  let u : ℝ → ℝ := fun s => 2 - s
  let v : ℝ → ℝ := fun s => 1 - 2 * s
  let b : ℝ → ℝ := fun s => -s
  have hFlow0 : eos_BiasedGradFlowAt u v b 0 := by
    refine ⟨?_, ?_, ?_⟩
    · have hu : HasDerivAt (fun s : ℝ => 2 - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 2
      convert hu using 1
      dsimp [u, v, b]
      norm_num
    · have hv : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) 0 := by
        have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
        simpa using h2s.const_sub 1
      convert hv using 1
      dsimp [u, v, b]
      norm_num
    · have hb : HasDerivAt (fun s : ℝ => -s) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg
      convert hb using 1
      dsimp [u, v, b]
      norm_num
  obtain ⟨hUV, hUB⟩ := eos_biased_layer_balance_laws hFlow0
  refine ⟨u, v, b, ⟨hFlow0, hUV, hUB, ?_⟩⟩
  dsimp [u, v, b]
  norm_num

/-- Residual-normal gradient vector `![v, u, 1]` of `u * v + b - 1` at `(u, v, b)`. -/
def eos_biasedGradVec (u v : ℝ) : Fin 3 → ℝ :=
  ![v, u, 1]

/-- Rank-1 `3 × 3` Gauss–Newton Hessian `g ⊗ g` of `eos_biasedLoss` on `u * v + b = 1`. -/
def eos_biasedHessian (u v : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => eos_biasedGradVec u v i * eos_biasedGradVec u v j

/-- Normal sharpness `u^2 + v^2 + 1` of `eos_biasedLoss` on the zero-loss manifold. -/
def eos_biasedSharpness (u v : ℝ) : ℝ :=
  u ^ 2 + v ^ 2 + 1

/-- Unit normal vector to the zero-loss manifold `u * v + b = 1`. -/
noncomputable def eos_biasedNormal (u v : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (eos_biasedSharpness u v))⁻¹ • eos_biasedGradVec u v

/-- First basis tangent vector `![1, 0, -v]` to `u * v + b = 1`. -/
def eos_biasedTan1 (v : ℝ) : Fin 3 → ℝ :=
  ![1, 0, -v]

/-- Second basis tangent vector `![0, 1, -u]` to `u * v + b = 1`. -/
def eos_biasedTan2 (u : ℝ) : Fin 3 → ℝ :=
  ![0, 1, -u]

/-- Squared Euclidean norm of `eos_biasedGradVec u v` equals `eos_biasedSharpness u v`. -/
theorem eos_biasedGradVec_sqNorm (u v : ℝ) :
    eucSqNorm (eos_biasedGradVec u v) = eos_biasedSharpness u v := by
  unfold eucSqNorm eucDot eos_biasedGradVec eos_biasedSharpness
  rw [Fin.sum_univ_three]
  change v * v + u * u + 1 * 1 = u ^ 2 + v ^ 2 + 1
  ring

/-- Rank-1 action of `eos_biasedHessian u v` on any vector `w : Fin 3 → ℝ`. -/
theorem eos_biasedHessian_matVec (u v : ℝ) (w : Fin 3 → ℝ) :
    matVec (eos_biasedHessian u v) w =
      eucDot (eos_biasedGradVec u v) w • eos_biasedGradVec u v := by
  funext i
  unfold matVec matRow eos_biasedHessian eucDot
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin 3, (eos_biasedGradVec u v i * eos_biasedGradVec u v j) * w j
      = ∑ j : Fin 3, eos_biasedGradVec u v i * (eos_biasedGradVec u v j * w j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = eos_biasedGradVec u v i * ∑ j : Fin 3, eos_biasedGradVec u v j * w j :=
        (Finset.mul_sum _ _ _).symm
    _ = (∑ j : Fin 3, eos_biasedGradVec u v j * w j) * eos_biasedGradVec u v i := mul_comm _ _

/-- Complete eigenstructure and second directional derivative of `eos_biasedLoss` at a
zero-loss manifold point `(u, v, b)` (`u * v + b = 1`). -/
structure eos_BiasedManifoldHessian (u v b : ℝ) : Prop where
  loss_zero : eos_biasedLoss u v b = 0
  sharpness_ge_one : 1 ≤ eos_biasedSharpness u v
  normal_unit : eucNorm (eos_biasedNormal u v) = 1
  normal_eig : matVec (eos_biasedHessian u v) (eos_biasedNormal u v) =
    eos_biasedSharpness u v • eos_biasedNormal u v
  normal_rayleigh : eucDot (eos_biasedNormal u v)
    (matVec (eos_biasedHessian u v) (eos_biasedNormal u v)) = eos_biasedSharpness u v
  tan1_ker : matVec (eos_biasedHessian u v) (eos_biasedTan1 v) = 0
  tan2_ker : matVec (eos_biasedHessian u v) (eos_biasedTan2 u) = 0
  ker_of_orth : ∀ w : Fin 3 → ℝ, eucDot (eos_biasedGradVec u v) w = 0 →
    matVec (eos_biasedHessian u v) w = 0
  unique_nonzero_eigval : ∀ (lam : ℝ) (w : Fin 3 → ℝ),
    w ≠ 0 → lam ≠ 0 → matVec (eos_biasedHessian u v) w = lam • w →
      lam = eos_biasedSharpness u v
  second_dir_deriv : ∀ d : Fin 3 → ℝ, ∃ γ' : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt
      (fun s => eos_biasedLoss (u + s * d 0) (v + s * d 1) (b + s * d 2)) (γ' t) t) ∧
    HasDerivAt γ' (eucDot d (matVec (eos_biasedHessian u v) d)) 0

/-- On the zero-loss manifold `u * v + b = 1`, the exact `3 × 3` Hessian `g ⊗ g` has unique
nonzero normal sharpness `u^2 + v^2 + 1 ≥ 1`, 2D tangent kernel spanned by `eos_biasedTan1 v` and
`eos_biasedTan2 u`, and exact second directional derivatives matching `eos_biasedHessian u v`. -/
theorem eos_biased_manifold_sharpness_eq {u v b : ℝ} (hMan : u * v + b = 1) :
    eos_BiasedManifoldHessian u v b := by
  have hGeOne : 1 ≤ eos_biasedSharpness u v := by
    unfold eos_biasedSharpness
    linarith [sq_nonneg u, sq_nonneg v]
  have hSharpPos : 0 < eos_biasedSharpness u v := by linarith
  have hSqrtPos : 0 < Real.sqrt (eos_biasedSharpness u v) := Real.sqrt_pos.mpr hSharpPos
  have hNormG : eucNorm (eos_biasedGradVec u v) = Real.sqrt (eos_biasedSharpness u v) := by
    unfold eucNorm
    rw [eos_biasedGradVec_sqNorm]
  have hNormalUnit : eucNorm (eos_biasedNormal u v) = 1 := by
    unfold eos_biasedNormal
    rw [eucNorm_smul, hNormG, abs_of_pos (inv_pos.mpr hSqrtPos), inv_mul_cancel₀ hSqrtPos.ne']
  have hNormalEig : matVec (eos_biasedHessian u v) (eos_biasedNormal u v) =
      eos_biasedSharpness u v • eos_biasedNormal u v := by
    unfold eos_biasedNormal
    rw [eos_biasedHessian_matVec, eucDot_smul_right]
    change ((Real.sqrt (eos_biasedSharpness u v))⁻¹ * eucSqNorm (eos_biasedGradVec u v)) •
        eos_biasedGradVec u v =
      eos_biasedSharpness u v •
        ((Real.sqrt (eos_biasedSharpness u v))⁻¹ • eos_biasedGradVec u v)
    rw [eos_biasedGradVec_sqNorm, smul_smul, mul_comm]
  have hRayleigh : eucDot (eos_biasedNormal u v)
      (matVec (eos_biasedHessian u v) (eos_biasedNormal u v)) = eos_biasedSharpness u v := by
    rw [hNormalEig, eucDot_smul_right]
    change eos_biasedSharpness u v * eucSqNorm (eos_biasedNormal u v) = eos_biasedSharpness u v
    rw [← eucNorm_sq, hNormalUnit]
    ring
  have hKerOrth : ∀ w : Fin 3 → ℝ, eucDot (eos_biasedGradVec u v) w = 0 →
      matVec (eos_biasedHessian u v) w = 0 := by
    intro w hw
    rw [eos_biasedHessian_matVec, hw, zero_smul]
  have hTan1 : matVec (eos_biasedHessian u v) (eos_biasedTan1 v) = 0 := by
    apply hKerOrth
    unfold eucDot eos_biasedGradVec eos_biasedTan1
    rw [Fin.sum_univ_three]
    change v * 1 + u * 0 + 1 * (-v) = 0
    ring
  have hTan2 : matVec (eos_biasedHessian u v) (eos_biasedTan2 u) = 0 := by
    apply hKerOrth
    unfold eucDot eos_biasedGradVec eos_biasedTan2
    rw [Fin.sum_univ_three]
    change v * 0 + u * 1 + 1 * (-u) = 0
    ring
  have hUnique : ∀ (lam : ℝ) (w : Fin 3 → ℝ),
      w ≠ 0 → lam ≠ 0 → matVec (eos_biasedHessian u v) w = lam • w →
        lam = eos_biasedSharpness u v := by
    intro lam w hw hLam hEig
    rw [eos_biasedHessian_matVec] at hEig
    have hDotNe : eucDot (eos_biasedGradVec u v) w ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hEig
      rcases smul_eq_zero.mp hEig.symm with hL0 | hw0
      · exact hLam hL0
      · exact hw hw0
    have hDotEq := congrArg (fun z => eucDot (eos_biasedGradVec u v) z) hEig
    dsimp only at hDotEq
    rw [eucDot_smul_right, eucDot_smul_right] at hDotEq
    change eucDot (eos_biasedGradVec u v) w * eucSqNorm (eos_biasedGradVec u v) =
      lam * eucDot (eos_biasedGradVec u v) w at hDotEq
    rw [eos_biasedGradVec_sqNorm] at hDotEq
    exact (mul_right_cancel₀ hDotNe (by linarith)).symm
  have hSecond : ∀ d : Fin 3 → ℝ, ∃ γ' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s => eos_biasedLoss (u + s * d 0) (v + s * d 1) (b + s * d 2)) (γ' t) t) ∧
      HasDerivAt γ' (eucDot d (matVec (eos_biasedHessian u v) d)) 0 := by
    intro d
    let r : ℝ → ℝ := fun s => (u + s * d 0) * (v + s * d 1) + (b + s * d 2) - 1
    let dr : ℝ → ℝ := fun s => d 0 * (v + s * d 1) + (u + s * d 0) * d 1 + d 2
    have hrDeriv : ∀ t : ℝ, HasDerivAt r (dr t) t := fun t => by
      have hu : HasDerivAt (fun s => u + s * d 0) (d 0) t :=
        (hasDerivAt_mul_const (d 0)).const_add u
      have hv : HasDerivAt (fun s => v + s * d 1) (d 1) t :=
        (hasDerivAt_mul_const (d 1)).const_add v
      have hb : HasDerivAt (fun s => b + s * d 2) (d 2) t :=
        (hasDerivAt_mul_const (d 2)).const_add b
      exact ((hu.fun_mul hv).add hb).sub_const 1
    refine ⟨fun t => r t * dr t, fun t => ?_, ?_⟩
    · have hPow : HasDerivAt (fun s => (1 / 2 : ℝ) * (r s) ^ 2)
          ((1 / 2 : ℝ) * (2 * (r t) ^ (2 - 1) * dr t)) t :=
        ((hrDeriv t).fun_pow 2).const_mul (1 / 2 : ℝ)
      convert hPow using 1
      simp only [Nat.reduceSub, pow_one]
      ring
    · have hdr : HasDerivAt dr (2 * d 0 * d 1) 0 := by
        have hLin : HasDerivAt
            (fun s => (d 0 * v + u * d 1 + d 2) + s * (2 * d 0 * d 1))
            (2 * d 0 * d 1) 0 :=
          (hasDerivAt_mul_const (2 * d 0 * d 1)).const_add (d 0 * v + u * d 1 + d 2)
        have hEq : (fun s => (d 0 * v + u * d 1 + d 2) + s * (2 * d 0 * d 1)) = dr := by
          funext s
          dsimp [dr]
          ring
        rwa [hEq] at hLin
      have hProd := (hrDeriv 0).fun_mul hdr
      have hrZero : r 0 = 0 := by
        dsimp [r]
        linarith
      have hQuad : eucDot d (matVec (eos_biasedHessian u v) d) =
          dr 0 * dr 0 + r 0 * (2 * d 0 * d 1) := by
        rw [hrZero, eos_biasedHessian_matVec, eucDot_smul_right, eucDot_comm d (eos_biasedGradVec u v)]
        unfold dr eucDot eos_biasedGradVec
        rw [Fin.sum_univ_three]
        change (v * d 0 + u * d 1 + 1 * d 2) * (v * d 0 + u * d 1 + 1 * d 2) =
          (d 0 * (v + 0 * d 1) + (u + 0 * d 0) * d 1 + d 2) *
          (d 0 * (v + 0 * d 1) + (u + 0 * d 0) * d 1 + d 2) + 0 * (2 * d 0 * d 1)
        ring
      rw [hQuad]
      exact hProd
  refine ⟨?_, hGeOne, hNormalUnit, hNormalEig, hRayleigh, hTan1, hTan2, hKerOrth, hUnique, hSecond⟩
  simp [eos_biasedLoss, hMan]

/-- Linear GD stability on the zero-loss manifold `u * v + b = 1` holds iff
`u^2 + v^2 < 2 / η - 1` (empty whenever `η ≥ 2`). -/
theorem eos_biased_flatness_region_iff {η u v : ℝ} (hη : 0 < η) :
    Becoming.Representation.rate (1 - η * eos_biasedSharpness u v) < 1 ↔
      u ^ 2 + v ^ 2 < 2 / η - 1 := by
  have hPos : 0 < eos_biasedSharpness u v := by
    unfold eos_biasedSharpness
    linarith [sq_nonneg u, sq_nonneg v]
  rw [gd_linear_stability_iff_curvature_lt_two_div_eta hη hPos]
  unfold eos_biasedSharpness
  constructor <;> intro h <;> linarith

/-- For step size `η ≥ 2`, the stable flatness region on `u * v + b = 1` is empty. -/
theorem eos_biased_flatness_region_empty_of_two_le {η : ℝ} (hη2 : 2 ≤ η) (u v : ℝ) :
    ¬ (Becoming.Representation.rate (1 - η * eos_biasedSharpness u v) < 1) := by
  have hη : 0 < η := by linarith
  rw [eos_biased_flatness_region_iff hη]
  have hDiv : 2 / η ≤ 1 := (div_le_one hη).mpr hη2
  linarith [sq_nonneg u, sq_nonneg v]

/-! ## 2. Model B — Exact Non-Homogeneous Softening Potential -/

/-- Exact non-homogeneous softening potential `eos_softLoss a c x = (a / 2) * log (1 + (x - c)^2)`. -/
noncomputable def eos_softLoss (a c x : ℝ) : ℝ :=
  (a / 2 : ℝ) * Real.log (1 + (x - c) ^ 2)

/-- Exact first derivative `g(x) = a * (x - c) / (1 + (x - c)^2)` of `eos_softLoss a c`. -/
noncomputable def eos_softGrad (a c x : ℝ) : ℝ :=
  a * (x - c) / (1 + (x - c) ^ 2)

/-- Exact second derivative `S(x) = a * (1 - (x - c)^2) / (1 + (x - c)^2)^2` of `eos_softLoss a c`. -/
noncomputable def eos_softHess (a c x : ℝ) : ℝ :=
  a * (1 - (x - c) ^ 2) / (1 + (x - c) ^ 2) ^ 2

/-- Gradient-descent step `Φ(x) = x - η * g(x)` for `eos_softLoss a c`. -/
noncomputable def eos_softStep (η a c x : ℝ) : ℝ :=
  x - η * eos_softGrad a c x

/-- For `a > 0` and `c ≠ 0`, `eos_softLoss a c` is not positive `L`-homogeneous for any `L : ℝ`. -/
theorem eos_soft_not_homogeneous {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (L : ℝ) :
    ¬ lyuLi_IsPosHomogeneous L (fun (θ : Fin 1 → ℝ) (_ : Unit) => eos_softLoss a c (θ 0)) := by
  intro hHom
  have hEq := hHom 2 ![c] () (by norm_num)
  dsimp only at hEq
  have hAtC : eos_softLoss a c c = 0 := by
    simp [eos_softLoss]
  have hAtTwoC : eos_softLoss a c (2 * c) = (a / 2) * Real.log (1 + c ^ 2) := by
    simp only [eos_softLoss]
    ring_nf
  have hLogPos : 0 < Real.log (1 + c ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_ne_zero hc])
  have hRHS : (2 : ℝ) ^ L * eos_softLoss a c ((![c] : Fin 1 → ℝ) 0) = 0 := by
    simp [hAtC]
  have hLHS : eos_softLoss a c (((2 : ℝ) • ![c]) 0) = (a / 2) * Real.log (1 + c ^ 2) := by
    simpa [Pi.smul_apply, smul_eq_mul] using hAtTwoC
  rw [hLHS, hRHS] at hEq
  have hPos : 0 < (a / 2) * Real.log (1 + c ^ 2) := mul_pos (by linarith) hLogPos
  linarith

/-- Exact first derivative `HasDerivAt (eos_softLoss a c) (eos_softGrad a c x) x`. -/
theorem eos_soft_grad_eq (a c x : ℝ) :
    HasDerivAt (eos_softLoss a c) (eos_softGrad a c x) x := by
  have hSq : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const c).fun_pow 2
  have hInner : HasDerivAt (fun y : ℝ => 1 + (y - c) ^ 2) (2 * (x - c)) x := by
    convert hSq.const_add 1 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  have hDenPos : 0 < 1 + (x - c) ^ 2 := by positivity
  have hLog := (hInner.log hDenPos.ne').const_mul (a / 2 : ℝ)
  convert hLog using 1
  unfold eos_softGrad
  ring

/-- Exact second derivative `HasDerivAt (eos_softGrad a c) (eos_softHess a c x) x`. -/
theorem eos_soft_hess_eq (a c x : ℝ) :
    HasDerivAt (eos_softGrad a c) (eos_softHess a c x) x := by
  have hNum : HasDerivAt (fun y : ℝ => a * (y - c)) a x := by
    convert ((hasDerivAt_id x).sub_const c).const_mul a using 1
    ring
  have hSq : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const c).fun_pow 2
  have hDen : HasDerivAt (fun y : ℝ => 1 + (y - c) ^ 2) (2 * (x - c)) x := by
    convert hSq.const_add 1 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  have hDenPos : 0 < 1 + (x - c) ^ 2 := by positivity
  have hQuot := hNum.div hDen hDenPos.ne'
  convert hQuot using 1
  unfold eos_softHess
  field_simp [hDenPos.ne']
  ring

/-- Exact derivative of the GD step map `eos_softStep η a c`. -/
theorem eos_softStep_hasDerivAt (η a c x : ℝ) :
    HasDerivAt (eos_softStep η a c) (1 - η * eos_softHess a c x) x := by
  convert (hasDerivAt_id x).sub ((eos_soft_hess_eq a c x).const_mul η) using 1

/-- Progressive sharpening on `eos_softLoss`: for `0 ≤ z₁ < z₂ ≤ 1` and `a > 0`, moving closer
to the minimum `c` strictly increases curvature toward `eos_softHess a c c = a`. -/
theorem eos_soft_progressive_sharpening {a c z₁ z₂ : ℝ}
    (ha : 0 < a) (hz₁ : 0 ≤ z₁) (hz12 : z₁ < z₂) (hz₂ : z₂ ≤ 1) :
    eos_softHess a c (c + z₂) < eos_softHess a c (c + z₁) := by
  simp only [eos_softHess, add_sub_cancel_left]
  set s₁ : ℝ := z₁ ^ 2
  set s₂ : ℝ := z₂ ^ 2
  have hs₁NN : 0 ≤ s₁ := sq_nonneg z₁
  have hs₁₂ : s₁ < s₂ := by nlinarith
  have hs₂Le : s₂ ≤ 1 := by nlinarith
  have hDen₁ : 0 < (1 + s₁) ^ 2 := by positivity
  have hDen₂ : 0 < (1 + s₂) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hDen₂ hDen₁]
  have hDiff : a * (1 - s₁) * (1 + s₂) ^ 2 - a * (1 - s₂) * (1 + s₁) ^ 2 =
      a * (s₂ - s₁) * (3 + s₁ + s₂ - s₁ * s₂) := by ring
  have hProdLe : s₁ * s₂ ≤ 1 := by nlinarith
  have hFacPos : 0 < 3 + s₁ + s₂ - s₁ * s₂ := by linarith
  have hPos : 0 < a * (s₂ - s₁) * (3 + s₁ + s₂ - s₁ * s₂) :=
    mul_pos (mul_pos ha (sub_pos.mpr hs₁₂)) hFacPos
  linarith

/-- Exact closed-form symmetric period-2 orbit `x_± = c ± √(η * a / 2 - 1)` when `2 / η < a`. -/
theorem eos_soft_exact_period2_orbit {η a c : ℝ} (hη : 0 < η) (hThresh : 2 / η < a) :
    let r := Real.sqrt (η * a / 2 - 1)
    0 < r ∧ eos_softStep η a c (c + r) = c - r ∧ eos_softStep η a c (c - r) = c + r := by
  intro r
  have hTwoLt : 2 < η * a := by
    have h := (div_lt_iff₀ hη).mp hThresh
    linarith [mul_comm a η]
  have hRadPos : 0 < η * a / 2 - 1 := by linarith
  have hrPos : 0 < r := Real.sqrt_pos.mpr hRadPos
  have hrSq : r ^ 2 = η * a / 2 - 1 := Real.sq_sqrt hRadPos.le
  have hOnePlus : 1 + r ^ 2 = η * a / 2 := by linarith
  have hNe : η * a ≠ 0 := by linarith
  have hηNe : η ≠ 0 := hη.ne'
  have haNe : a ≠ 0 := right_ne_zero_of_mul hNe
  refine ⟨hrPos, ?_, ?_⟩
  · unfold eos_softStep eos_softGrad
    rw [add_sub_cancel_left, hOnePlus]
    field_simp [hηNe, haNe]
    ring
  · unfold eos_softStep eos_softGrad
    rw [sub_sub_cancel_left, neg_sq, hOnePlus]
    field_simp [hηNe, haNe]
    ring

/-- Uniqueness of the symmetric nontrivial period-2 orbit amplitude `r = √(η * a / 2 - 1)`. -/
theorem eos_soft_period2_unique {η a c r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hPlus : eos_softStep η a c (c + r) = c - r) :
    2 / η < a ∧ r = Real.sqrt (η * a / 2 - 1) := by
  unfold eos_softStep eos_softGrad at hPlus
  rw [add_sub_cancel_left] at hPlus
  have hDenPos : 0 < 1 + r ^ 2 := by positivity
  have hEq : η * (a * r / (1 + r ^ 2)) = 2 * r := by linarith
  have hMul : η * a * r = 2 * r * (1 + r ^ 2) := by
    have h1 := congrArg (· * (1 + r ^ 2)) hEq
    dsimp only at h1
    rw [mul_assoc, div_mul_cancel₀ _ hDenPos.ne'] at h1
    linarith
  have h2 : η * a = 2 * (1 + r ^ 2) := by
    have hCancel : η * a * r = (2 * (1 + r ^ 2)) * r := by linarith
    exact mul_right_cancel₀ hr.ne' hCancel
  have hSq : r ^ 2 = η * a / 2 - 1 := by linarith
  have hrSqPos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hTwoLt : 2 < η * a := by linarith
  have hThresh : 2 / η < a := (div_lt_iff₀ hη).mpr (by linarith [mul_comm a η])
  refine ⟨hThresh, ?_⟩
  rw [← Real.sqrt_sq hr.le, hSq]

/-- A symmetric nontrivial period-2 orbit `x_± = c ± r` (`r > 0`) of `eos_softStep η a c` exists
if and only if `2 / η < a`. -/
theorem eos_soft_period2_exists_iff_above_threshold {η a c : ℝ} (hη : 0 < η) :
    (∃ r : ℝ, 0 < r ∧ eos_softStep η a c (c + r) = c - r ∧ eos_softStep η a c (c - r) = c + r) ↔
      2 / η < a := by
  constructor
  · rintro ⟨r, hr, hPlus, _⟩
    exact (eos_soft_period2_unique hη hr hPlus).1
  · intro hThresh
    exact ⟨Real.sqrt (η * a / 2 - 1), eos_soft_exact_period2_orbit hη hThresh⟩

/-- Exact 2-step chain-rule multiplier `(Φ ∘ Φ)'(c + r) = (3 - 8 / (η * a)) ^ 2` along the
symmetric period-2 orbit `r = √(η * a / 2 - 1)`. -/
theorem eos_soft_period2_multiplier_eq {η a c : ℝ} (hη : 0 < η) (hThresh : 2 / η < a) :
    HasDerivAt (eos_softStep η a c ∘ eos_softStep η a c) ((3 - 8 / (η * a)) ^ 2)
      (c + Real.sqrt (η * a / 2 - 1)) := by
  set r : ℝ := Real.sqrt (η * a / 2 - 1)
  obtain ⟨_, hPlus, _⟩ := eos_soft_exact_period2_orbit (c := c) hη hThresh
  have hTwoLt : 2 < η * a := by
    have h := (div_lt_iff₀ hη).mp hThresh
    linarith [mul_comm a η]
  have hrSq : r ^ 2 = η * a / 2 - 1 := Real.sq_sqrt (by linarith)
  have hOnePlus : 1 + r ^ 2 = η * a / 2 := by linarith
  have hNe : η * a ≠ 0 := by linarith
  have hηNe : η ≠ 0 := hη.ne'
  have haNe : a ≠ 0 := right_ne_zero_of_mul hNe
  have hStepPlus : 1 - η * eos_softHess a c (c + r) = 3 - 8 / (η * a) := by
    unfold eos_softHess
    rw [add_sub_cancel_left, hOnePlus, hrSq]
    field_simp [hηNe, haNe]
    ring
  have hStepMinus : 1 - η * eos_softHess a c (c - r) = 3 - 8 / (η * a) := by
    unfold eos_softHess
    rw [sub_sub_cancel_left, neg_sq, hOnePlus, hrSq]
    field_simp [hηNe, haNe]
    ring
  have hD1 : HasDerivAt (eos_softStep η a c) (3 - 8 / (η * a)) (c + r) := by
    simpa only [hStepPlus] using eos_softStep_hasDerivAt η a c (c + r)
  have hD2 : HasDerivAt (eos_softStep η a c) (3 - 8 / (η * a)) (eos_softStep η a c (c + r)) := by
    rw [hPlus]
    simpa only [hStepMinus] using eos_softStep_hasDerivAt η a c (c - r)
  convert hD2.comp (c + r) hD1 using 1
  ring

/-- Algebraic stability equivalence for the 2-step multiplier `(3 - 8 / (η * a)) ^ 2`. -/
theorem eos_soft_period2_multiplier_lt_one_iff {η a : ℝ} (hη : 0 < η) :
    |(3 - 8 / (η * a)) ^ 2| < 1 ↔ 2 / η < a ∧ a < 4 / η := by
  rw [abs_of_nonneg (sq_nonneg _)]
  constructor
  · intro hSq
    have haNe : a ≠ 0 := by
      rintro rfl
      norm_num at hSq
    have haPos : 0 < a := by
      by_contra hLe
      rw [not_lt] at hLe
      have haNeg : a < 0 := lt_of_le_of_ne hLe haNe
      have hProdNeg : η * a < 0 := mul_neg_of_pos_of_neg hη haNeg
      have hDivNeg : 8 / (η * a) < 0 := div_neg_of_pos_of_neg (by norm_num) hProdNeg
      nlinarith
    have hProdPos : 0 < η * a := mul_pos hη haPos
    have hAbsLt : -1 < 3 - 8 / (η * a) ∧ 3 - 8 / (η * a) < 1 := by
      constructor <;> nlinarith
    have hDivGt : 2 < 8 / (η * a) := by linarith
    have hDivLt : 8 / (η * a) < 4 := by linarith
    have hMulGt : 2 * (η * a) < 8 := (lt_div_iff₀ hProdPos).mp hDivGt
    have hMulLt : 8 < 4 * (η * a) := (div_lt_iff₀ hProdPos).mp hDivLt
    constructor
    · exact (div_lt_iff₀ hη).mpr (by linarith [mul_comm a η])
    · exact (lt_div_iff₀ hη).mpr (by linarith [mul_comm a η])
  · rintro ⟨hLo, hHi⟩
    have hTwoLt : 2 < η * a := by
      have h := (div_lt_iff₀ hη).mp hLo
      linarith [mul_comm a η]
    have hLtFour : η * a < 4 := by
      have h := (lt_div_iff₀ hη).mp hHi
      linarith [mul_comm a η]
    have hProdPos : 0 < η * a := by linarith
    have hDivGt : 2 < 8 / (η * a) := (lt_div_iff₀ hProdPos).mpr (by linarith)
    have hDivLt : 8 / (η * a) < 4 := (div_lt_iff₀ hProdPos).mpr (by linarith)
    have hLo1 : -1 < 3 - 8 / (η * a) := by linarith
    have hHi1 : 3 - 8 / (η * a) < 1 := by linarith
    nlinarith

/-- Witness structure for linear stability of the symmetric nontrivial period-2 orbit of
`eos_softStep η a c`. -/
structure eos_SoftPeriod2At (η a c r mult : ℝ) : Prop where
  r_pos : 0 < r
  step_plus : eos_softStep η a c (c + r) = c - r
  step_minus : eos_softStep η a c (c - r) = c + r
  deriv_comp : HasDerivAt (eos_softStep η a c ∘ eos_softStep η a c) mult (c + r)
  mult_lt_one : |mult| < 1

/-- Existence of a linearly stable symmetric nontrivial period-2 orbit of `eos_softStep η a c`. -/
def eos_SoftPeriod2Stable (η a c : ℝ) : Prop :=
  ∃ r mult : ℝ, eos_SoftPeriod2At η a c r mult

/-- Linear stability of the symmetric nontrivial period-2 orbit holds if and only if
`2 / η < a ∧ a < 4 / η`. -/
theorem eos_soft_period2_stable_iff {η a c : ℝ} (hη : 0 < η) :
    eos_SoftPeriod2Stable η a c ↔ 2 / η < a ∧ a < 4 / η := by
  constructor
  · rintro ⟨r, mult, hStab⟩
    obtain ⟨hThresh, hrEq⟩ := eos_soft_period2_unique hη hStab.r_pos hStab.step_plus
    have hMult := eos_soft_period2_multiplier_eq (c := c) hη hThresh
    rw [← hrEq] at hMult
    have hMultEq : mult = (3 - 8 / (η * a)) ^ 2 := hStab.deriv_comp.unique hMult
    have hLt : |(3 - 8 / (η * a)) ^ 2| < 1 := by
      rw [← hMultEq]
      exact hStab.mult_lt_one
    exact (eos_soft_period2_multiplier_lt_one_iff hη).mp hLt
  · rintro ⟨hLo, hHi⟩
    obtain ⟨hrPos, hPlus, hMinus⟩ := eos_soft_exact_period2_orbit (c := c) hη hLo
    have hDeriv := eos_soft_period2_multiplier_eq (c := c) hη hLo
    have hLt := (eos_soft_period2_multiplier_lt_one_iff hη).mpr ⟨hLo, hHi⟩
    exact ⟨Real.sqrt (η * a / 2 - 1), (3 - 8 / (η * a)) ^ 2,
      ⟨hrPos, hPlus, hMinus, hDeriv, hLt⟩⟩

end StatisticalLearningBounds.NonHomogeneousDiscreteEoS
