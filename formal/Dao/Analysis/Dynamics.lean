import Dao.Core.Meta
import Dao.Core.Unfolding
import Dao.Core.Persistence
import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Smooth Descent, Scale-Invariant Geometry, Contraction & Discrete Metastability (`Dao.Analysis.Dynamics`)

Rank-1 dynamical systems substrate over `Dao.Core.*`, `Dao.Analysis.{Operational,Probability}`,
and `Mathlib` (`0 sorryAx`, standard axioms only):
1. **Smooth Descent & Overshoot Instability (`smoothStepDescent`, `overshootInstabilityWall`):**
   1D Mean-Value quadratic upper bound, deterministic and finite-noise one-step descent bounds for
   `L`-smooth differentiable objectives on `Fin d → ℝ`, and the `η > 2 / β` geometric divergence
   wall on `Fin 1 → ℝ`.
2. **Zero-Homogeneous Scale Invariance & Spherical Norm Invariance (`zeroHomogeneousScaleInvariant`,
   `sphereNormInvariance`):** radial orthogonality `eucDot g w = 0` under positive `0`-homogeneity,
   `√d` sphere normalization, Pythagorean norm recursion, zero-damping norm inflation, and exact
   fixed-radius spherical attraction under orthogonal damped updates.
3. **Dobrushin Markov Contraction (`dobrushinContraction`):** homogeneous multi-step geometric
   total-variation contraction and time-inhomogeneous tracking bounds for finite Markov kernels.
4. **Discrete Grönwall Product Inequality (`discreteGronwallLe`, `discreteGronwallAttained`):**
   product-form linear-recurrence upper bound via `Mathlib.Analysis.ODE.DiscreteGronwall` together
   with exact attainment by the corresponding linear recurrence.
5. **Two-Timescale Decoupling & Contractive Tracking Ball Viability (`twoTimescaleDecouplingBound`,
   `rmsTrackingBallInvariant`):** coupled fast-slow tracking viability tube vs. frozen-retention
   drift escape, star-cocoercive multi-step RMS tracking recursion, and closed-ball invariance in
   `Dao.Core.Persistence.Gfp` refining `Dao.Core.Persistence.gfpStepViability`.
6. **Discrete Metastable Escape Lower Bound (`metastableEscapeLowerBound`):** exact closed-form
   birth–death Poisson hitting-time solution, matching exponential lower/upper bounds, sharp
   large-deviation limit `log(T_β(0)) / β → ΔV`, and finite-state Markov conductance horizon bounds
   without Brownian or Itô axioms.
-/

namespace Dao.Analysis.Dynamics

open scoped BigOperators Topology
open Classical
open Dao.Core.Unfolding
open Dao.Core.Persistence
open Dao.Analysis.Operational
open Dao.Analysis.Probability

/-! ## 1. Smooth Descent & Overshoot Instability Wall -/

/-- Continuous linear functional `v ↦ eucDot u v` on `Fin d → ℝ`. -/
noncomputable def eucDotCLM {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun := fun v => eucDot u v
  map_add' := eucDotAddRight u
  map_smul' := fun c v => by simp [eucDotSmulRight]
  cont := by
    unfold eucDot
    exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

/-- Exact `Fin 1 → ℝ` Euclidean norm identity `eucNorm x = |x 0|`. -/
theorem eucNormFin1 (x : Fin 1 → ℝ) : eucNorm x = |x 0| := by
  unfold eucNorm eucSqNorm eucDot
  rw [Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]

/-- Exact Fréchet gradient certificate `HasFDerivAt f (eucDotCLM (g w)) w` on `Fin d → ℝ`. -/
def isDiffGrad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ w : Fin d → ℝ, HasFDerivAt f (eucDotCLM (g w)) w

/-- `L`-Lipschitz gradient condition (`L`-smoothness) with respect to `eucNorm`. -/
def isBetaSmooth {d : ℕ} (L : ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ u v : Fin d → ℝ, eucNorm (g u - g v) ≤ L * eucNorm (u - v)

/-- One deterministic gradient step `w - η • g w` on `Fin d → ℝ`. -/
def gradStep {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  w - η • g w

/-- One noisy gradient step `w - η • (g w + noise)` on `Fin d → ℝ`. -/
def noisyGradStep {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (w noise : Fin d → ℝ) : Fin d → ℝ :=
  w - η • (g w + noise)

/-- **1D Mean-Value Smooth Quadratic Upper Bound (`smoothQuadraticUpperBound`):**
for any differentiable `f` with `L`-Lipschitz gradient `g`,
`f v ≤ f u + eucDot (g u) (v - u) + (L / 2) * eucSqNorm (v - u)`. -/
theorem smoothQuadraticUpperBound {d : ℕ} {L : ℝ}
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hDiff : isDiffGrad f g) (hSmooth : isBetaSmooth L g) (u v : Fin d → ℝ) :
    f v ≤ f u + eucDot (g u) (v - u) + (L / 2) * eucSqNorm (v - u) := by
  let dVec : Fin d → ℝ := v - u
  let ψ : ℝ → ℝ := fun t => f (u + t • dVec) - t * eucDot (g u) dVec - (L / 2) * t ^ 2 * eucSqNorm dVec
  let ψ' : ℝ → ℝ := fun t => eucDot (g (u + t • dVec) - g u) dVec - L * t * eucSqNorm dVec
  have hDeriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hLine : HasDerivAt (fun s : ℝ => u + s • dVec) dVec t := by
      simpa using ((hasDerivAt_id t).smul_const dVec).const_add u
    have hF : HasDerivAt (fun s : ℝ => f (u + s • dVec)) (eucDot (g (u + t • dVec)) dVec) t := by
      have hComp := (hDiff (u + t • dVec)).comp_hasDerivAt t hLine
      simpa [Function.comp_def, eucDotCLM] using hComp
    have hLin : HasDerivAt (fun s : ℝ => s * eucDot (g u) dVec) (1 * eucDot (g u) dVec) t :=
      (hasDerivAt_id t).mul_const (eucDot (g u) dVec)
    have hQuad : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * eucSqNorm dVec)
        ((L / 2) * (2 * t) * eucSqNorm dVec) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hp.const_mul (L / 2)).mul_const (eucSqNorm dVec)
    convert (hF.sub hLin).sub hQuad using 1
    dsimp only [ψ']
    rw [eucDotSubLeft]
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
      eucDotLeMulEucNorm _ _
    have hSm : eucNorm (g (u + c • dVec) - g u) ≤ L * eucNorm (c • dVec) := by
      simpa [add_sub_cancel_left] using hSmooth (u + c • dVec) u
    have hMul : eucNorm (g (u + c • dVec) - g u) * eucNorm dVec ≤
        (L * eucNorm (c • dVec)) * eucNorm dVec :=
      mul_le_mul_of_nonneg_right hSm (eucNormNonneg dVec)
    have hSmulNorm : eucNorm (c • dVec) = c * eucNorm dVec := by
      rw [eucNormSmul, abs_of_nonneg hcNonneg]
    have hQuadEq : (L * (c * eucNorm dVec)) * eucNorm dVec = L * c * eucSqNorm dVec := by
      rw [mul_assoc, mul_assoc, ← sq, eucNormSq]
      ring
    rw [hSmulNorm, hQuadEq] at hMul
    linarith [hDotLe.trans hMul]
  have hDiffLe : ψ 1 - ψ 0 ≤ 0 := by
    have hEq : ψ' c = ψ 1 - ψ 0 := by
      simpa [sub_zero, div_one] using hcSlope
    linarith
  have hPsi1 : ψ 1 = f v - eucDot (g u) dVec - (L / 2) * eucSqNorm dVec := by
    dsimp only [ψ, dVec]
    simp [one_smul, add_sub_cancel]
  have hPsi0 : ψ 0 = f u := by
    dsimp only [ψ]
    simp
  rw [hPsi1, hPsi0] at hDiffLe
  linarith

/-- Exact cross-term cancellation under finite-support zero-mean noise:
`∑ ξ, ν.w ξ * eucSqNorm (v - η • noise ξ) = eucSqNorm v + η² * ∑ ξ, ν.w ξ * eucSqNorm (noise ξ)`. -/
theorem expectedSqNormZeroMeanNoise {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (ν : FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hMean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (v : Fin d → ℝ) (η : ℝ) :
    ∑ ξ : Ξ, ν.w ξ * eucSqNorm (v - η • noise ξ) =
      eucSqNorm v + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
  have hCoord : ∀ i : Fin d, ∑ ξ : Ξ, ν.w ξ * noise ξ i = 0 := by
    intro i
    have hi := congrFun hMean i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hCross : ∑ ξ : Ξ, ν.w ξ * eucDot v (noise ξ) = 0 := by
    unfold eucDot
    calc ∑ ξ : Ξ, ν.w ξ * ∑ i : Fin d, v i * noise ξ i
        = ∑ ξ : Ξ, ∑ i : Fin d, v i * (ν.w ξ * noise ξ i) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin d, ∑ ξ : Ξ, v i * (ν.w ξ * noise ξ i) := Finset.sum_comm
      _ = ∑ i : Fin d, v i * ∑ ξ : Ξ, ν.w ξ * noise ξ i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hCoord i, mul_zero]
  have hExpand : ∀ ξ : Ξ,
      ν.w ξ * eucSqNorm (v - η • noise ξ) =
      ν.w ξ * eucSqNorm v + (-2 * η) * (ν.w ξ * eucDot v (noise ξ)) +
        η ^ 2 * (ν.w ξ * eucSqNorm (noise ξ)) := by
    intro ξ
    rw [eucSqNormSub, eucDotSmulRight, eucSqNormSmul]
    ring
  rw [Finset.sum_congr rfl fun ξ _ => hExpand ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ν.sumEqOne, one_mul, ← Finset.mul_sum, hCross, mul_zero, add_zero,
    ← Finset.mul_sum]

/-- **Smooth One-Step Descent Lemma (`smoothStepDescent`):**
for any `f` with `isDiffGrad f g` and `isBetaSmooth L g`:
1. Quadratic upper bound: `f v ≤ f u + eucDot (g u) (v - u) + (L / 2) * eucSqNorm (v - u)`.
2. Deterministic step descent: `f (gradStep g η w) ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w)`.
3. Finite-noise expectation descent (for `0 ≤ L`, zero-mean noise with second moment `≤ σ²`):
   `E[f (noisyGradStep g η w ξ)] ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w) + (L * η² / 2) * σ²`. -/
theorem smoothStepDescent {d : ℕ} {L : ℝ}
    {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hDiff : isDiffGrad f g) (hSmooth : isBetaSmooth L g) :
    (∀ u v : Fin d → ℝ, f v ≤ f u + eucDot (g u) (v - u) + (L / 2) * eucSqNorm (v - u)) ∧
    (∀ (η : ℝ) (w : Fin d → ℝ),
      f (gradStep g η w) ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w)) ∧
    (0 ≤ L → ∀ {Ξ : Type} [Fintype Ξ] {η σ : ℝ}
      (ν : FinDist Ξ) (noise : Ξ → (Fin d → ℝ)),
      (∑ ξ : Ξ, ν.w ξ • noise ξ = 0) →
      (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2) →
      ∀ w : Fin d → ℝ,
        ∑ ξ : Ξ, ν.w ξ * f (noisyGradStep g η w (noise ξ)) ≤
          f w - η * (1 - L * η / 2) * eucSqNorm (g w) + (L * η ^ 2 / 2) * σ ^ 2) := by
  have hQuad : ∀ u v : Fin d → ℝ,
      f v ≤ f u + eucDot (g u) (v - u) + (L / 2) * eucSqNorm (v - u) :=
    fun u v => smoothQuadraticUpperBound hDiff hSmooth u v
  have hDet : ∀ (η : ℝ) (w : Fin d → ℝ),
      f (gradStep g η w) ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w) := by
    intro η w
    have hq := hQuad w (gradStep g η w)
    have hSub : gradStep g η w - w = (-η) • g w := by
      ext i
      simp [gradStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSub, eucDotSmulRight, eucSqNormSmul] at hq
    have hSelf : eucDot (g w) (g w) = eucSqNorm (g w) := rfl
    rw [hSelf] at hq
    have hAlg : f w + (-η) * eucSqNorm (g w) + (L / 2) * ((-η) ^ 2 * eucSqNorm (g w)) =
        f w - η * (1 - L * η / 2) * eucSqNorm (g w) := by ring
    linarith
  refine ⟨hQuad, hDet, fun hL0 {Ξ} _ {η σ} ν noise hMean hVar w => ?_⟩
  have hCoord : ∀ i : Fin d, ∑ ξ : Ξ, ν.w ξ * noise ξ i = 0 := by
    intro i
    have hi := congrFun hMean i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hCross : ∑ ξ : Ξ, ν.w ξ * eucDot (g w) (noise ξ) = 0 := by
    unfold eucDot
    calc ∑ ξ : Ξ, ν.w ξ * ∑ i : Fin d, g w i * noise ξ i
        = ∑ ξ : Ξ, ∑ i : Fin d, g w i * (ν.w ξ * noise ξ i) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin d, ∑ ξ : Ξ, g w i * (ν.w ξ * noise ξ i) := Finset.sum_comm
      _ = ∑ i : Fin d, g w i * ∑ ξ : Ξ, ν.w ξ * noise ξ i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hCoord i, mul_zero]
  have hSub : ∀ ξ : Ξ,
      noisyGradStep g η w (noise ξ) - w = ((-η) • g w) - η • noise ξ := by
    intro ξ
    funext i
    simp only [noisyGradStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hPt : ∀ ξ : Ξ,
      ν.w ξ * f (noisyGradStep g η w (noise ξ)) ≤
        ν.w ξ * (f w + eucDot (g w) (((-η) • g w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • g w) - η • noise ξ)) := by
    intro ξ
    have hs := hQuad w (noisyGradStep g η w (noise ξ))
    rw [hSub ξ] at hs
    exact mul_le_mul_of_nonneg_left hs (ν.nonneg ξ)
  have hSumPt :
      ∑ ξ : Ξ, ν.w ξ * f (noisyGradStep g η w (noise ξ)) ≤
        ∑ ξ : Ξ, ν.w ξ * (f w + eucDot (g w) (((-η) • g w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • g w) - η • noise ξ)) :=
    Finset.sum_le_sum fun ξ _ => hPt ξ
  have hSqG : eucDot (g w) (g w) = eucSqNorm (g w) := rfl
  have hLin : ∀ ξ : Ξ,
      ν.w ξ * (f w + eucDot (g w) (((-η) • g w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • g w) - η • noise ξ)) =
        ν.w ξ * f w + ((-η) * eucSqNorm (g w)) * ν.w ξ +
          (-η) * (ν.w ξ * eucDot (g w) (noise ξ)) +
          (L / 2) * (ν.w ξ * eucSqNorm (((-η) • g w) - η • noise ξ)) := by
    intro ξ
    rw [eucDotSubRight, eucDotSmulRight, eucDotSmulRight, hSqG]
    ring
  have hSumEq :
      ∑ ξ : Ξ, ν.w ξ * (f w + eucDot (g w) (((-η) • g w) - η • noise ξ) +
          (L / 2) * eucSqNorm (((-η) • g w) - η • noise ξ)) =
        f w + (-η * eucSqNorm (g w)) +
          (L / 2) * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (((-η) • g w) - η • noise ξ) := by
    rw [Finset.sum_congr rfl fun ξ _ => hLin ξ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [ν.sumEqOne, one_mul, mul_one, hCross, mul_zero, add_zero]
  have hPyth :
      ∑ ξ : Ξ, ν.w ξ * eucSqNorm (((-η) • g w) - η • noise ξ) =
        (-η) ^ 2 * eucSqNorm (g w) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
    rw [expectedSqNormZeroMeanNoise ν noise hMean ((-η) • g w) η, eucSqNormSmul]
  rw [hPyth] at hSumEq
  have hVarBound :
      (L / 2) * ((-η) ^ 2 * eucSqNorm (g w) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ)) ≤
        (L / 2) * ((-η) ^ 2 * eucSqNorm (g w) + η ^ 2 * σ ^ 2) := by
    have hL2 : 0 ≤ L / 2 := by linarith
    have hEta2 : 0 ≤ η ^ 2 := sq_nonneg η
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVar hEta2)) hL2
  have hAlg :
      f w + (-η * eucSqNorm (g w)) +
          (L / 2) * ((-η) ^ 2 * eucSqNorm (g w) + η ^ 2 * σ ^ 2) =
        f w - η * (1 - L * η / 2) * eucSqNorm (g w) + (L * η ^ 2 / 2) * σ ^ 2 := by
    ring
  linarith

/-- Explicit 1D `β`-smooth convex quadratic objective `w ↦ (β / 2) * (w 0)^2`. -/
noncomputable def quadObj (β : ℝ) (w : Fin 1 → ℝ) : ℝ :=
  (β / 2) * (w 0) ^ 2

/-- Gradient `w ↦ β • w` of `quadObj β`. -/
def quadGrad (β : ℝ) (w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  β • w

/-- **Overshoot Instability Wall (`overshootInstabilityWall`, P2 obstruction):**
for `0 < β` and `2 / β < η`, the `β`-smooth convex quadratic `quadObj β` under iterated
`gradStep (quadGrad β) η` from `w₀ := fun _ => 1` satisfies `1 < |η * β - 1|`, exact norm
growth `eucNorm (iter T) = |η * β - 1| ^ T`, and divergence `eucNorm (iter T) → ∞`. -/
@[pillar P2 obstruction]
theorem overshootInstabilityWall {β η : ℝ} (hBeta : 0 < β) (hEtaGt : 2 / β < η) :
    let w₀ : Fin 1 → ℝ := fun _ => 1
    let iter : ℕ → Fin 1 → ℝ := fun T => Nat.rec w₀ (fun _ w => gradStep (quadGrad β) η w) T
    ConvexOn ℝ Set.univ (quadObj β) ∧
    isDiffGrad (quadObj β) (quadGrad β) ∧
    isBetaSmooth β (quadGrad β) ∧
    1 < |η * β - 1| ∧
    (∀ T : ℕ, eucNorm (iter T) = |η * β - 1| ^ T) ∧
    Filter.Tendsto (fun T : ℕ => eucNorm (iter T)) Filter.atTop Filter.atTop := by
  intro w₀ iter
  have hConv : ConvexOn ℝ Set.univ (quadObj β) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    unfold quadObj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hSq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
      have hDiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        have ha1 : a * (x 0) ^ 2 = a * (a + b) * (x 0) ^ 2 := by rw [hab, mul_one]
        have hb1 : b * (y 0) ^ 2 = b * (a + b) * (y 0) ^ 2 := by rw [hab, mul_one]
        linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
    exact (mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq (by ring)
  have hDiff : isDiffGrad (quadObj β) (quadGrad β) := by
    intro w
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := eucDotCLM (fun _ => 1)
    have hp₀Eval : ∀ v : Fin 1 → ℝ, p₀ v = v 0 := by
      intro v
      change eucDot (fun _ => 1) v = v 0
      simp [eucDot]
    have hFun : quadObj β = fun v : Fin 1 → ℝ => (β / 2) * (p₀ v * p₀ v) := by
      funext v
      simp [quadObj, hp₀Eval v, sq]
    have hMul : HasFDerivAt (fun v : Fin 1 → ℝ => (β / 2) * (p₀ v * p₀ v))
        ((β / 2) • (p₀ w • p₀ + p₀ w • p₀)) w :=
      (p₀.hasFDerivAt.mul p₀.hasFDerivAt).const_mul (β / 2)
    have hMap : ((β / 2) • (p₀ w • p₀ + p₀ w • p₀)) = eucDotCLM (quadGrad β w) := by
      ext h
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      rw [hp₀Eval w, hp₀Eval h]
      change (β / 2) * (w 0 * h 0 + w 0 * h 0) = eucDot (β • w) h
      unfold eucDot
      rw [Fin.sum_univ_one]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hFun, hMap] at hMul
    exact hMul
  have hSmooth : isBetaSmooth β (quadGrad β) := by
    intro u v
    have hEq : quadGrad β u - quadGrad β v = β • (u - v) := by
      ext i
      simp [quadGrad]
      ring
    rw [hEq, eucNormSmul, abs_of_nonneg hBeta.le]
  have hEtaMul : 2 < η * β := (div_lt_iff₀ hBeta).mp hEtaGt
  have hRateGt : 1 < |η * β - 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hClosed : ∀ T : ℕ, iter T = (1 - η * β) ^ T • w₀ := by
    intro T
    induction T with
    | zero => simp [iter, one_smul]
    | succ T ih =>
      change gradStep (quadGrad β) η (iter T) = (1 - η * β) ^ (T + 1) • w₀
      rw [ih]
      ext i
      simp [gradStep, quadGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  have hNormEq : ∀ T : ℕ, eucNorm (iter T) = |η * β - 1| ^ T := by
    intro T
    rw [hClosed T, eucNormSmul, abs_pow]
    have hw0 : eucNorm w₀ = 1 := by
      rw [eucNormFin1]
      simp [w₀]
    rw [hw0, mul_one, abs_sub_comm]
  have hDiv : Filter.Tendsto (fun T : ℕ => eucNorm (iter T)) Filter.atTop Filter.atTop := by
    simp_rw [hNormEq]
    exact tendsto_pow_atTop_atTop_of_one_lt hRateGt
  exact ⟨hConv, hDiff, hSmooth, hRateGt, hNormEq, hDiv⟩

/-! ## 2. Zero-Homogeneous Scale Invariance & Spherical Norm Invariance -/

/-- Root-mean-square scale `√(‖x‖₂² / d)` on `Fin d → ℝ`. -/
noncomputable def rmsScale {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucSqNorm x / (d : ℝ))

/-- Scale-normalized projection `x / rmsScale x` onto the sphere of radius `√d`. -/
noncomputable def rmsNormalize {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (rmsScale x)⁻¹ • x

/-- Unit-sphere normalization `x / ‖x‖₂`. -/
noncomputable def unitNormalize {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (eucNorm x)⁻¹ • x

/-- Positive `0`-homogeneity of `rmsNormalize`: `rmsNormalize (c • x) = rmsNormalize x` for `c > 0`. -/
theorem rmsNormalizeScaleInvariant {d : ℕ} (x : Fin d → ℝ) {c : ℝ} (hc : 0 < c) :
    rmsNormalize (c • x) = rmsNormalize x := by
  have hRms : rmsScale (c • x) = c * rmsScale x := by
    unfold rmsScale
    rw [eucSqNormSmul, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold rmsNormalize
  rw [hRms]
  by_cases hr : rmsScale x = 0
  · simp [hr]
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev]
    field_simp [hc.ne', hr]

/-- Every nonzero `x : Fin d → ℝ` (`0 < d`) maps under `rmsNormalize` onto the sphere of radius `√d`. -/
theorem rmsNormalizeNormEqSqrtDim {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    eucSqNorm (rmsNormalize x) = (d : ℝ) ∧ eucNorm (rmsNormalize x) = Real.sqrt (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hxNormPos : 0 < eucSqNorm x := by
    have hNe : eucSqNorm x ≠ 0 := fun h => hx ((eucSqNormEqZeroIff x).mp h)
    exact lt_of_le_of_ne (eucSqNormNonneg x) (Ne.symm hNe)
  have hScalePos : 0 < rmsScale x := Real.sqrt_pos.mpr (div_pos hxNormPos hdPos)
  have hScaleSq : (rmsScale x) ^ 2 = eucSqNorm x / (d : ℝ) :=
    Real.sq_sqrt (div_nonneg hxNormPos.le hdPos.le)
  have hSq : eucSqNorm (rmsNormalize x) = (d : ℝ) := by
    unfold rmsNormalize
    rw [eucSqNormSmul, inv_pow, hScaleSq, inv_div, div_mul_cancel₀ _ hxNormPos.ne']
  have hNorm : eucNorm (rmsNormalize x) = Real.sqrt (d : ℝ) := by
    unfold eucNorm
    rw [hSq]
  exact ⟨hSq, hNorm⟩

/-- **Zero-Homogeneous Scale Invariance & Radial Orthogonality (`zeroHomogeneousScaleInvariant`):**
1. If `Φ : (Fin d → ℝ) → ℝ` is positively `0`-homogeneous (`∀ c > 0, Φ (c • w) = Φ w`) and has
   directional derivative `eucDot g w` at `c = 1`, then `eucDot g w = 0`.
2. Any map `F ∘ rmsNormalize` is positively `0`-homogeneous (`∀ c > 0, F (rmsNormalize (c • w)) = F (rmsNormalize w)`).
3. Any nonzero `w` (`0 < d`) projects to the fixed-radius `√d` sphere (`eucNorm (rmsNormalize w) = √d`). -/
theorem zeroHomogeneousScaleInvariant {d : ℕ}
    (Φ : (Fin d → ℝ) → ℝ) (w g : Fin d → ℝ)
    (hScale : ∀ c : ℝ, 0 < c → Φ (c • w) = Φ w)
    (hDeriv : HasDerivAt (fun c : ℝ => Φ (c • w)) (eucDot g w) 1) :
    eucDot g w = 0 ∧
    (∀ (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (c : ℝ),
      0 < c → F (rmsNormalize (c • x)) = F (rmsNormalize x)) ∧
    (0 < d → w ≠ 0 → eucNorm (rmsNormalize w) = Real.sqrt (d : ℝ)) := by
  have hEqEv : (fun c : ℝ => Φ (c • w)) =ᶠ[nhds (1 : ℝ)] (fun _ : ℝ => Φ w) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact hScale c hc
  have hConst : HasDerivAt (fun c : ℝ => Φ (c • w)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (Φ w)).congr_of_eventuallyEq hEqEv
  refine ⟨hDeriv.unique hConst, ?_, ?_⟩
  · intro F x c hc
    rw [rmsNormalizeScaleInvariant x hc]
  · intro hd hw
    exact (rmsNormalizeNormEqSqrtDim hd hw).2

/-- **Spherical Norm Invariance & Rotational Equilibrium (`sphereNormInvariance`):**
under radial orthogonality `eucDot g w = 0`:
1. Pythagorean norm recursion: `eucSqNorm ((1 - η * lam) • w - η • g) = (1 - η * lam)² * eucSqNorm w + η² * eucSqNorm g`.
2. Zero-damping (`lam = 0`) strict norm inflation whenever `η ≠ 0` and `g ≠ 0`.
3. Fixed-radius spherical equilibrium for `0 < η, 0 < lam, η * lam < 1, 0 < gTilde`:
   `sStar := η * gTilde / √(η * lam * (2 - η * lam))` is the unique positive fixed point of
   `s ↦ (1 - η * lam)² * s + η² * gTilde² / s`, strictly attracting from both below and above, with
   universal angular step `η * gTilde / sStar = √(η * lam * (2 - η * lam))`.
4. Constant-norm tangential update (`‖u‖₂ = c > 0`, `eucDot u w = 0`) contracts globally at rate
   `(1 - η * lam)²` to `sStarNorm = η² * c² / (η * lam * (2 - η * lam))`. -/
theorem sphereNormInvariance {d : ℕ} (η lam : ℝ) (w g : Fin d → ℝ)
    (hOrth : eucDot g w = 0) :
    (eucSqNorm ((1 - η * lam) • w - η • g) =
      (1 - η * lam) ^ 2 * eucSqNorm w + η ^ 2 * eucSqNorm g) ∧
    (eucSqNorm (w - η • g) = eucSqNorm w + η ^ 2 * eucSqNorm g ∧
      (η ≠ 0 → g ≠ 0 → eucSqNorm w < eucSqNorm (w - η • g))) ∧
    (∀ gTilde : ℝ, 0 < η → 0 < lam → η * lam < 1 → 0 < gTilde →
      let κ : ℝ := η * lam * (2 - η * lam)
      let sStar : ℝ := η * gTilde / Real.sqrt κ
      let stepMap : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * gTilde ^ 2 / s
      0 < κ ∧ 0 < sStar ∧ stepMap sStar = sStar ∧
      (∀ s : ℝ, 0 < s → (stepMap s = s ↔ s = sStar)) ∧
      (∀ s : ℝ, 0 < s → s < sStar → s < stepMap s) ∧
      (∀ s : ℝ, sStar < s → stepMap s < s) ∧
      (η * gTilde / sStar = Real.sqrt κ)) ∧
    (∀ c : ℝ, 0 < η → 0 < lam → η * lam < 1 → 0 < c →
      let κ : ℝ := η * lam * (2 - η * lam)
      let sStarNorm : ℝ := η ^ 2 * c ^ 2 / κ
      let constStepMap : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * c ^ 2
      0 < sStarNorm ∧ constStepMap sStarNorm = sStarNorm ∧
      (∀ s : ℝ, constStepMap s - sStarNorm = (1 - η * lam) ^ 2 * (s - sStarNorm)) ∧
      (η * c / Real.sqrt sStarNorm = Real.sqrt κ)) := by
  have hPyth : ∀ (lam' : ℝ),
      eucSqNorm ((1 - η * lam') • w - η • g) =
        (1 - η * lam') ^ 2 * eucSqNorm w + η ^ 2 * eucSqNorm g := by
    intro lam'
    rw [eucSqNormSub, eucSqNormSmul, eucSqNormSmul, eucDotSmulLeft, eucDotSmulRight,
      eucDotComm w g, hOrth]
    ring
  have hNoDecay : eucSqNorm (w - η • g) = eucSqNorm w + η ^ 2 * eucSqNorm g ∧
      (η ≠ 0 → g ≠ 0 → eucSqNorm w < eucSqNorm (w - η • g)) := by
    have h0 := hPyth 0
    simp only [mul_zero, sub_zero, one_smul, one_pow, one_mul] at h0
    refine ⟨h0, fun hEta hg => ?_⟩
    have hgPos : 0 < eucSqNorm g := by
      have hNe : eucSqNorm g ≠ 0 := fun h => hg ((eucSqNormEqZeroIff g).mp h)
      exact lt_of_le_of_ne (eucSqNormNonneg g) (Ne.symm hNe)
    have hStepPos : 0 < η ^ 2 * eucSqNorm g := mul_pos (sq_pos_of_ne_zero hEta) hgPos
    linarith
  refine ⟨hPyth lam, hNoDecay, ?_, ?_⟩
  · intro gTilde hEta hLam hProd hg κ sStar stepMap
    have hKappaPos : 0 < κ := mul_pos (mul_pos hEta hLam) (by linarith)
    have hSqrtKappaPos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hKappaPos
    have hOneSubSq : 1 - (1 - η * lam) ^ 2 = κ := by
      dsimp only [κ]
      ring
    have hSStarPos : 0 < sStar := div_pos (mul_pos hEta hg) hSqrtKappaPos
    have hSStarSq : sStar ^ 2 = η ^ 2 * gTilde ^ 2 / κ := by
      dsimp only [sStar]
      rw [div_pow, mul_pow, Real.sq_sqrt hKappaPos.le]
    have hDiff : ∀ s : ℝ, 0 < s → stepMap s - s = κ * (sStar ^ 2 - s ^ 2) / s := by
      intro s hs
      dsimp only [stepMap]
      rw [hSStarSq]
      have hK : (1 - η * lam) ^ 2 = 1 - κ := by linarith [hOneSubSq]
      rw [hK]
      field_simp [hs.ne', hKappaPos.ne']
      ring
    have hFix : stepMap sStar = sStar := by
      have h0 := hDiff sStar hSStarPos
      simp only [sub_self, mul_zero, zero_div] at h0
      linarith
    have hUnique : ∀ s : ℝ, 0 < s → (stepMap s = s ↔ s = sStar) := by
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
    have hUp : ∀ s : ℝ, 0 < s → s < sStar → s < stepMap s := by
      intro s hs hLt
      have h0 := hDiff s hs
      have hSqLt : s ^ 2 < sStar ^ 2 := by nlinarith
      have hPos : 0 < κ * (sStar ^ 2 - s ^ 2) / s :=
        div_pos (mul_pos hKappaPos (sub_pos.mpr hSqLt)) hs
      linarith
    have hDown : ∀ s : ℝ, sStar < s → stepMap s < s := by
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
  · intro c hEta hLam hProd hc κ sStarNorm constStepMap
    have hKappaPos : 0 < κ := mul_pos (mul_pos hEta hLam) (by linarith)
    have hSqrtKappaPos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hKappaPos
    have hOneSubSq : 1 - (1 - η * lam) ^ 2 = κ := by
      dsimp only [κ]
      ring
    have hSStarPos : 0 < sStarNorm := div_pos (mul_pos (sq_pos_of_pos hEta) (sq_pos_of_pos hc)) hKappaPos
    have hFix : constStepMap sStarNorm = sStarNorm := by
      dsimp only [constStepMap, sStarNorm]
      have hK : (1 - η * lam) ^ 2 = 1 - κ := by linarith [hOneSubSq]
      rw [hK]
      field_simp [hKappaPos.ne']
      ring
    have hContract : ∀ s : ℝ, constStepMap s - sStarNorm = (1 - η * lam) ^ 2 * (s - sStarNorm) := by
      intro s
      calc constStepMap s - sStarNorm = constStepMap s - constStepMap sStarNorm := by rw [hFix]
        _ = (1 - η * lam) ^ 2 * (s - sStarNorm) := by dsimp only [constStepMap]; ring
    have hEtaEff : η * c / Real.sqrt sStarNorm = Real.sqrt κ := by
      have hSqrtS : Real.sqrt sStarNorm = η * c / Real.sqrt κ := by
        dsimp only [sStarNorm]
        rw [Real.sqrt_div (mul_nonneg (sq_nonneg η) (sq_nonneg c)),
          show η ^ 2 * c ^ 2 = (η * c) ^ 2 by ring,
          Real.sqrt_sq (mul_pos hEta hc).le]
      rw [hSqrtS]
      field_simp [hEta.ne', hc.ne', hSqrtKappaPos.ne']
    exact ⟨hSStarPos, hFix, hContract, hEtaEff⟩

/-! ## 3. Dobrushin Markov Contraction -/

/-- Exact Dobrushin ergodicity coefficient `sup_{a, a'} tvDist (K a) (K a')` of a finite Markov kernel. -/
noncomputable def dobrushinCoeff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : α × α => tvDist (K p.1) (K p.2))

theorem tvDistLeDobrushinCoeff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) (a a' : α) :
    tvDist (K a) (K a') ≤ dobrushinCoeff K :=
  Finset.le_sup' (fun p : α × α => tvDist (K p.1) (K p.2)) (Finset.mem_univ (a, a'))

theorem dobrushinCoeffNonneg {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : 0 ≤ dobrushinCoeff K := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact le_trans (tvDistNonneg (K a₀) (K a₀)) (tvDistLeDobrushinCoeff K a₀ a₀)

theorem dobrushinCoeffLeOne {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : dobrushinCoeff K ≤ 1 :=
  Finset.sup'_le _ _ fun p _ => tvDistLeOne (K p.1) (K p.2)

/-- Time-inhomogeneous distribution evolution along a sequence of finite Markov kernels `K : ℕ → FinKernel α α`. -/
noncomputable def evolveNonstat {α : Type*} [Fintype α]
    (K : ℕ → FinKernel α α) (μ₀ : FinDist α) : ℕ → FinDist α
  | 0 => μ₀
  | t + 1 => pushKernel (K t) (evolveNonstat K μ₀ t)

/-- **Dobrushin Markov Contraction (`dobrushinContraction`, P2 construction):**
1. One-step contraction for any finite Markov kernel `K : FinKernel α β`:
   `tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν` whenever `∀ a a', tvDist (K a) (K a') ≤ ρ`.
2. Multi-step geometric contraction for any endokernel `K : FinKernel α α` (`0 ≤ ρ`):
   `tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀`.
3. Non-stationary tracking bound along time-varying kernels `K : ℕ → FinKernel α α` with
   instantaneous equilibria `π t` drifting by `tvDist (π (t + 1)) (π t) ≤ δ`:
   `tvDist (evolveNonstat K μ₀ t) (π t) ≤ ρ ^ t * tvDist μ₀ (π 0) + δ * (1 - ρ ^ t) / (1 - ρ)`. -/
@[pillar P2 construction]
theorem dobrushinContraction :
    (∀ {α β : Type*} [Fintype α] [Fintype β] (K : FinKernel α β) {ρ : ℝ},
      (∀ a a', tvDist (K a) (K a') ≤ ρ) → ∀ μ ν : FinDist α,
      tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν) ∧
    (∀ {α : Type*} [Fintype α] (K : FinKernel α α) {ρ : ℝ},
      0 ≤ ρ → (∀ a a', tvDist (K a) (K a') ≤ ρ) →
      ∀ (n : ℕ) (μ₀ ν₀ : FinDist α),
        tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀) ∧
    (∀ {α : Type*} [Fintype α] (K : ℕ → FinKernel α α) (π : ℕ → FinDist α) {ρ δ : ℝ},
      0 ≤ ρ → ρ < 1 →
      (∀ t, pushKernel (K t) (π t) = π t) →
      (∀ t a a', tvDist (K t a) (K t a') ≤ ρ) →
      (∀ t, tvDist (π (t + 1)) (π t) ≤ δ) →
      ∀ (μ₀ : FinDist α) (t : ℕ),
        tvDist (evolveNonstat K μ₀ t) (π t) ≤
          ρ ^ t * tvDist μ₀ (π 0) + δ * (1 - ρ ^ t) / (1 - ρ)) := by
  refine ⟨fun {_ _} _ _ K {_} hρ μ ν => tvDistPushKernelDobrushin K hρ μ ν, ?_, ?_⟩
  · intro α _ K ρ hρ0 hρ n μ₀ ν₀
    induction n with
    | zero => simp [iterKernel]
    | succ n ih =>
      dsimp only [iterKernel]
      have hStep := tvDistPushKernelDobrushin K hρ (iterKernel K n μ₀) (iterKernel K n ν₀)
      have hMul := mul_le_mul_of_nonneg_left ih hρ0
      have hAssoc : ρ * (ρ ^ n * tvDist μ₀ ν₀) = ρ ^ (n + 1) * tvDist μ₀ ν₀ := by
        rw [pow_succ']
        ring
      linarith
  · intro α _ K π ρ δ hρ0 hρ1 hFix hDob hDrift μ₀ t
    induction t with
    | zero => simp [evolveNonstat]
    | succ t ih =>
      have hStepContr : tvDist (pushKernel (K t) (evolveNonstat K μ₀ t)) (π t) ≤
          ρ * tvDist (evolveNonstat K μ₀ t) (π t) := by
        have h0 := tvDistPushKernelDobrushin (K t) (hDob t) (evolveNonstat K μ₀ t) (π t)
        rwa [hFix t] at h0
      have hSymDrift : tvDist (π t) (π (t + 1)) ≤ δ := by
        rw [tvDistSymm]
        exact hDrift t
      have hTri := tvDistTriangle (pushKernel (K t) (evolveNonstat K μ₀ t)) (π t) (π (t + 1))
      have hStep : tvDist (pushKernel (K t) (evolveNonstat K μ₀ t)) (π (t + 1)) ≤
          ρ * tvDist (evolveNonstat K μ₀ t) (π t) + δ := by linarith
      have hMul := mul_le_mul_of_nonneg_left ih hρ0
      have hDen : (1 - ρ : ℝ) ≠ 0 := by linarith
      have hAlg :
          ρ * (ρ ^ t * tvDist μ₀ (π 0) + δ * (1 - ρ ^ t) / (1 - ρ)) + δ =
            ρ ^ (t + 1) * tvDist μ₀ (π 0) + δ * (1 - ρ ^ (t + 1)) / (1 - ρ) := by
        field_simp [hDen]
        ring
      change tvDist (pushKernel (K t) (evolveNonstat K μ₀ t)) (π (t + 1)) ≤ _
      linarith

/-! ## 4. Discrete Grönwall Product Inequality -/

/-- Exact closed-form Grönwall product envelope
`initial * ∏_{i < n} factor i + ∑_{k < n} defect k * ∏_{k < i < n} factor i`. -/
def gronwallProdBound (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) : ℝ :=
  initial * ∏ i ∈ Finset.Ico 0 n, factor i +
    ∑ k ∈ Finset.Ico 0 n, defect k * ∏ i ∈ Finset.Ico (k + 1) n, factor i

/-- Exact linear recurrence `E (k + 1) = factor k * E k + defect k` starting from `initial`. -/
def linearRecurrenceSeq (initial : ℝ) (factor defect : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | k + 1 => factor k * linearRecurrenceSeq initial factor defect k + defect k

/-- **Discrete Grönwall Product Inequality (`discreteGronwallLe`):**
wrapping `Mathlib.Analysis.ODE.DiscreteGronwall.discrete_gronwall_prod_general`, every sequence
obeying `E (k + 1) ≤ factor k * E k + defect k` with `0 ≤ factor k` satisfies
`E n ≤ gronwallProdBound (E 0) factor defect n`. -/
theorem discreteGronwallLe (E factor defect : ℕ → ℝ)
    (hStep : ∀ k : ℕ, E (k + 1) ≤ factor k * E k + defect k)
    (hFactor : ∀ k : ℕ, 0 ≤ factor k) (n : ℕ) :
    E n ≤ gronwallProdBound (E 0) factor defect n :=
  discrete_gronwall_prod_general (fun k _ => hStep k) (fun k _ => hFactor k) (Nat.zero_le n)

/-- **Sharpness / Attainment of Discrete Grönwall (`discreteGronwallAttained`):**
the exact linear recurrence `linearRecurrenceSeq initial factor defect` attains equality in
`gronwallProdBound initial factor defect` at every step `n : ℕ`. -/
theorem discreteGronwallAttained (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) :
    linearRecurrenceSeq initial factor defect n = gronwallProdBound initial factor defect n := by
  induction n with
  | zero =>
    simp [linearRecurrenceSeq, gronwallProdBound]
  | succ k ih =>
    rw [linearRecurrenceSeq, ih]
    unfold gronwallProdBound
    have h0k : 0 ≤ k := Nat.zero_le k
    have hEqSum :
        factor k * ∑ j ∈ Finset.Ico 0 k, defect j * ∏ i ∈ Finset.Ico (j + 1) k, factor i + defect k =
          ∑ j ∈ Finset.Ico 0 (k + 1), defect j * ∏ i ∈ Finset.Ico (j + 1) (k + 1), factor i := by
      rw [Finset.sum_Ico_succ_top h0k, Finset.mul_sum, Finset.Ico_self, Finset.prod_empty, mul_one]
      refine congr_arg (· + defect k) (Finset.sum_congr rfl fun j hj => ?_)
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
      rw [Finset.prod_Ico_succ_top hjk]
      ring
    have hProd : factor k * (initial * ∏ i ∈ Finset.Ico 0 k, factor i) =
        initial * ∏ i ∈ Finset.Ico 0 (k + 1), factor i := by
      rw [Finset.prod_Ico_succ_top h0k]
      ring
    rw [mul_add, add_assoc, hEqSum, hProd]

/-! ## 5. Two-Timescale Decoupling & Contractive Tracking Ball Viability Kernel -/

/-- State `(fast, slow, target)` of a coupled two-timescale tracking system. -/
abbrev DualTrackingState := ℝ × ℝ × ℝ

/-- Coupled two-timescale transition driven by disturbance `(dFast, dTarget)`. -/
def dualTrackingStep (αFast βFeedback ε coupling lam : ℝ)
    (s : DualTrackingState) (u : ℝ × ℝ) : DualTrackingState :=
  (αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1,
   lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1,
   s.2.2 + u.2)

/-- Weighted Lyapunov tracking energy `vFast * |fast| + vSlow * |slow - target|`. -/
def dualTrackingEnergy (vFast vSlow : ℝ) (s : DualTrackingState) : ℝ :=
  vFast * |s.1| + vSlow * |s.2.1 - s.2.2|

/-- Disturbed deterministic transition process `s' = stepFn s u` with admissible input predicate `adm u`. -/
def disturbedProcess {S : Type*} {U : Type*} (stepFn : S → U → S) (adm : U → Prop) :
    Process S U where
  step s u s' := adm u ∧ s' = stepFn s u

/-- Trajectory state after `t` disturbed steps starting at `s₀`. -/
def historyState {S : Type*} {U : Type*} (stepFn : S → U → S) (s₀ : S) (u : ℕ → U) : ℕ → S
  | 0 => s₀
  | t + 1 => stepFn (historyState stepFn s₀ u t) (u t)

theorem historyStateReach {S : Type*} {U : Type*} {stepFn : S → U → S} {adm : U → Prop}
    {s₀ : S} {u : ℕ → U} (hAdm : ∀ t, adm (u t)) :
    ∀ t : ℕ, Reach (disturbedProcess stepFn adm) s₀ (historyState stepFn s₀ u t)
  | 0 => Reach.refl _ _
  | t + 1 =>
    Reach.trans (historyStateReach hAdm t)
      (Reach.ofStep (a := u t) ⟨hAdm t, rfl⟩)

theorem frozenRetentionHistoryEq (αFast βFeedback : ℝ) (s₀ : DualTrackingState)
    (d : ℕ → ℝ × ℝ) :
    ∀ t : ℕ, (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.1 = s₀.2.1
  | 0 => rfl
  | k + 1 => by
    change 1 * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).2.1 +
        (1 - 1) * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).2.2 +
        0 * 0 * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).1 = s₀.2.1
    rw [frozenRetentionHistoryEq αFast βFeedback s₀ d k]
    ring

theorem constDriftHistoryTarget (αFast βFeedback Δ : ℝ) (s₀ : DualTrackingState) :
    ∀ t : ℕ,
      (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2 =
        s₀.2.2 + (t : ℝ) * Δ
  | 0 => by simp [historyState]
  | k + 1 => by
    change (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) k).2.2 + Δ =
      s₀.2.2 + ((k + 1 : ℕ) : ℝ) * Δ
    rw [constDriftHistoryTarget αFast βFeedback Δ s₀ k]
    push_cast
    ring

/-- **Two-Timescale Decoupling & Frozen-Retention Dichotomy (`twoTimescaleDecouplingBound`):**
1. Whenever weighted couplings satisfy `vFast * |αFast| + vSlow * (ε * |coupling|) ≤ q * vFast`
   and `vFast * |βFeedback| + vSlow * |lam| ≤ q * vSlow` with `0 ≤ q < 1`, any radius
   `R ≥ (vFast * bFast + vSlow * Δ) / (1 - q)` certifies a `ViabilityCert`, eternal
   `ViabilityKernel`, and `Gfp` viability for `dualTrackingEnergy vFast vSlow s ≤ R`.
2. Conversely, when slow retention locks at `lam = 1` with `ε = 0`, any positive target drift
   `0 < Δ` drives `|w_t - wTarget_t|` past every finite radius `R` in finitely many steps,
   refuting `ViabilityKernel`. -/
theorem twoTimescaleDecouplingBound :
    (∀ {αFast βFeedback ε coupling lam vFast vSlow q bFast Δ R : ℝ},
      0 ≤ vFast → 0 ≤ vSlow → 0 ≤ ε → 0 ≤ q → q < 1 →
      vFast * |αFast| + vSlow * (ε * |coupling|) ≤ q * vFast →
      vFast * |βFeedback| + vSlow * |lam| ≤ q * vSlow →
      (vFast * bFast + vSlow * Δ) / (1 - q) ≤ R →
      let proc := disturbedProcess (dualTrackingStep αFast βFeedback ε coupling lam)
        (fun u : ℝ × ℝ => |u.1| ≤ bFast ∧ |u.2| ≤ Δ)
      let guard := fun s : DualTrackingState => dualTrackingEnergy vFast vSlow s ≤ R
      ViabilityCert proc guard guard ∧
      (∀ s, guard s → ViabilityKernel proc guard s ∧
        Gfp (guardBoxOp (stepRel proc) guard) s)) ∧
    (∀ {αFast βFeedback Δ : ℝ}, 0 < Δ →
      ∀ (s₀ : DualTrackingState) (R : ℝ),
      (∃ t : ℕ,
        R < |(historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.1 -
             (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2|) ∧
      ¬ ViabilityKernel
        (disturbedProcess (dualTrackingStep αFast βFeedback 0 0 1)
          (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
        (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀) := by
  refine ⟨?_, ?_⟩
  · intro αFast βFeedback ε coupling lam vFast vSlow q bFast Δ R
      hvf hvs hε hq0 hq1 hc0 hc1 hR proc guard
    have hGap : 0 < 1 - q := sub_pos.mpr hq1
    have hBall : q * R + (vFast * bFast + vSlow * Δ) ≤ R := by
      have hMul := (div_le_iff₀ hGap).mp hR
      linarith
    have hCert : ViabilityCert proc guard guard := by
      refine ⟨fun _ hs => hs, fun s u s' hStep hs => ?_⟩
      rcases hStep with ⟨⟨hbf, hΔ⟩, rfl⟩
      dsimp only [guard, dualTrackingEnergy, dualTrackingStep] at hs ⊢
      have hFast : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1| ≤
          |αFast| * |s.1| + |βFeedback| * |s.2.1 - s.2.2| + bFast := by
        have h1 : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1| ≤
            |αFast * s.1 + βFeedback * (s.2.1 - s.2.2)| + |u.1| := abs_add_le _ _
        have h2 : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2)| ≤
            |αFast * s.1| + |βFeedback * (s.2.1 - s.2.2)| := abs_add_le _ _
        rw [abs_mul, abs_mul] at h2
        linarith
      have hSlowEq :
          (lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1) - (s.2.2 + u.2) =
            lam * (s.2.1 - s.2.2) + ε * coupling * s.1 + (-u.2) := by ring
      have hSlow : |(lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1) - (s.2.2 + u.2)| ≤
          |lam| * |s.2.1 - s.2.2| + (ε * |coupling|) * |s.1| + Δ := by
        rw [hSlowEq]
        have h1 : |lam * (s.2.1 - s.2.2) + ε * coupling * s.1 + (-u.2)| ≤
            |lam * (s.2.1 - s.2.2) + ε * coupling * s.1| + |-u.2| := abs_add_le _ _
        have h2 : |lam * (s.2.1 - s.2.2) + ε * coupling * s.1| ≤
            |lam * (s.2.1 - s.2.2)| + |ε * coupling * s.1| := abs_add_le _ _
        rw [abs_neg] at h1
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε] at h2
        linarith
      have hMulFast := mul_le_mul_of_nonneg_left hFast hvf
      have hMulSlow := mul_le_mul_of_nonneg_left hSlow hvs
      have hComb :
          vFast * (|αFast| * |s.1| + |βFeedback| * |s.2.1 - s.2.2| + bFast) +
          vSlow * (|lam| * |s.2.1 - s.2.2| + (ε * |coupling|) * |s.1| + Δ) =
          (vFast * |αFast| + vSlow * (ε * |coupling|)) * |s.1| +
          (vFast * |βFeedback| + vSlow * |lam|) * |s.2.1 - s.2.2| +
            (vFast * bFast + vSlow * Δ) := by ring
      have hTerm1 : (vFast * |αFast| + vSlow * (ε * |coupling|)) * |s.1| ≤ (q * vFast) * |s.1| :=
        mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
      have hTerm2 : (vFast * |βFeedback| + vSlow * |lam|) * |s.2.1 - s.2.2| ≤
          (q * vSlow) * |s.2.1 - s.2.2| :=
        mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      have hqE : q * (vFast * |s.1| + vSlow * |s.2.1 - s.2.2|) ≤ q * R :=
        mul_le_mul_of_nonneg_left hs hq0
      have hDist : (q * vFast) * |s.1| + (q * vSlow) * |s.2.1 - s.2.2| =
          q * (vFast * |s.1| + vSlow * |s.2.1 - s.2.2|) := by ring
      linarith
    refine ⟨hCert, fun s hs => ?_⟩
    have hKern : ViabilityKernel proc guard s := hCert.kernel hs
    exact ⟨hKern, kernelIffGfp.mp hKern⟩
  · intro αFast βFeedback Δ hΔ s₀ R
    let d : ℕ → ℝ × ℝ := fun _ => (0, Δ)
    have hAdm : ∀ t : ℕ, |(d t).1| ≤ 0 ∧ |(d t).2| ≤ Δ := fun _ => by
      simp [d, abs_of_pos hΔ]
    obtain ⟨t, ht⟩ := exists_nat_gt ((R + |s₀.2.1 - s₀.2.2|) / Δ)
    have htMul : R + |s₀.2.1 - s₀.2.2| < (t : ℝ) * Δ := (div_lt_iff₀ hΔ).mp ht
    have hw := frozenRetentionHistoryEq αFast βFeedback s₀ d t
    have hTar := constDriftHistoryTarget αFast βFeedback Δ s₀ t
    have hErr :
        R < |(historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.1 -
             (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.2| := by
      rw [hw, hTar]
      have hSub : s₀.2.1 - (s₀.2.2 + (t : ℝ) * Δ) = (s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ := by ring
      rw [hSub]
      have hTri : (t : ℝ) * Δ - |s₀.2.1 - s₀.2.2| ≤ |(s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ| := by
        have h1 := abs_sub (s₀.2.1 - s₀.2.2) ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ)
        have h2 : (s₀.2.1 - s₀.2.2) - ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ) = (t : ℝ) * Δ := by ring
        rw [h2, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ.le)] at h1
        linarith
      linarith
    refine ⟨⟨t, hErr⟩, fun hKern => ?_⟩
    have hReach := historyStateReach (stepFn := dualTrackingStep αFast βFeedback 0 0 1)
      (adm := fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ) hAdm t (s₀ := s₀)
    have hBound := hKern _ hReach
    linarith

/-- Star (one-point) `μ`-`L` cocoercivity anchored at equilibrium `wStar`. -/
def IsStarCocoercive {d : ℕ} (μ L : ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (wStar : Fin d → ℝ) : Prop :=
  ∀ w : Fin d → ℝ,
    eucNorm (grad w - ((L + μ) / 2) • (w - wStar)) ≤ ((L - μ) / 2) * eucNorm (w - wStar)

/-- Exact contraction factor `max |1 - η * μ| |1 - η * L|` for step size `η`. -/
def contractRate (μ L η : ℝ) : ℝ :=
  max |1 - η * μ| |1 - η * L|

theorem contractRateNonneg (μ L η : ℝ) : 0 ≤ contractRate μ L η :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem absAddEqMaxAbs (a b : ℝ) (hb : 0 ≤ b) :
    |a| + b = max |a + b| |a - b| := by
  rcases le_total 0 a with ha | ha
  · have h1 : |a| = a := abs_of_nonneg ha
    have h2 : |a + b| = a + b := abs_of_nonneg (by linarith)
    have h3 : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_left (by linarith [h2, h3]), h2]
  · have h1 : |a| = -a := abs_of_nonpos ha
    have h2 : |a - b| = b - a := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have h3 : |a + b| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_right (by linarith [h2, h3]), h2]
    ring

theorem cocoerciveGradStepContraction {d : ℕ} {μ L η : ℝ}
    (hμL : μ ≤ L) {grad : (Fin d → ℝ) → (Fin d → ℝ)} {wStar : Fin d → ℝ}
    (hcoco : IsStarCocoercive μ L grad wStar) (w : Fin d → ℝ) :
    eucNorm ((w - η • grad w) - wStar) ≤ contractRate μ L η * eucNorm (w - wStar) := by
  let e : Fin d → ℝ := w - wStar
  let mid : ℝ := (L + μ) / 2
  let rad : ℝ := (L - μ) / 2
  have hDecomp : (w - η • grad w) - wStar =
      (1 - η * mid) • e + (-η) • (grad w - mid • e) := by
    funext i
    simp only [e, mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTri : eucNorm ((w - η • grad w) - wStar) ≤
      |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
    rw [hDecomp]
    calc eucNorm ((1 - η * mid) • e + (-η) • (grad w - mid • e))
        ≤ eucNorm ((1 - η * mid) • e) + eucNorm ((-η) • (grad w - mid • e)) :=
          eucNormAddLe _ _
      _ = |1 - η * mid| * eucNorm e + |-η| * eucNorm (grad w - mid • e) := by
          rw [eucNormSmul, eucNormSmul]
      _ = |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
          rw [abs_neg]
  have hStep : eucNorm ((w - η • grad w) - wStar) ≤
      (|1 - η * mid| + |η| * rad) * eucNorm e := by
    have hc : |η| * eucNorm (grad w - mid • e) ≤ |η| * (rad * eucNorm e) :=
      mul_le_mul_of_nonneg_left (hcoco w) (abs_nonneg η)
    linarith
  have hRate : |1 - η * mid| + |η| * rad = contractRate μ L η := by
    have hRadNonneg : 0 ≤ rad := by simp only [rad]; linarith
    have hbNonneg : 0 ≤ |η| * rad := mul_nonneg (abs_nonneg η) hRadNonneg
    rw [absAddEqMaxAbs (1 - η * mid) (|η| * rad) hbNonneg]
    rcases le_total 0 η with hη | hη
    · rw [abs_of_nonneg hη]
      unfold contractRate
      have hPlus : 1 - η * mid + η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      have hMinus : 1 - η * mid - η * rad = 1 - η * L := by simp only [mid, rad]; ring
      rw [hPlus, hMinus]
    · rw [abs_of_nonpos hη]
      unfold contractRate
      have hPlus : 1 - η * mid + -η * rad = 1 - η * L := by simp only [mid, rad]; ring
      have hMinus : 1 - η * mid - -η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      rw [hPlus, hMinus, max_comm]
  rw [hRate] at hStep
  exact hStep

theorem contractRateLtOne {μ L η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    0 ≤ contractRate μ L η ∧ contractRate μ L η < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hηL2 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
  have hημ0 : 0 < η * μ := mul_pos hη0 hμ
  have hημL : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη0.le
  refine ⟨contractRateNonneg μ L η, ?_⟩
  unfold contractRate
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Discrete Cauchy–Schwarz Jensen inequality for square root under a finite law `ν`. -/
theorem finDistSumSqrtLeSqrtSum {Ξ : Type} [Fintype Ξ]
    (ν : FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) :
    ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) ≤ Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ξ))
    (f := fun ξ => Real.sqrt (ν.w ξ))
    (g := fun ξ => Real.sqrt (ν.w ξ) * Real.sqrt (f ξ))
  have hLhs : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) * (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) =
      ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (ν.nonneg ξ)]
  have hRhs1 : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = 1 := by
    calc ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ :=
          Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (ν.nonneg ξ)
      _ = 1 := ν.sumEqOne
  have hRhs2 : ∑ ξ : Ξ, (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) ^ 2 =
      ∑ ξ : Ξ, ν.w ξ * f ξ := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, Real.sq_sqrt (ν.nonneg ξ), Real.sq_sqrt (hf ξ)]
  rw [hLhs, hRhs1, hRhs2, one_mul] at hCS
  have hSumNonneg : 0 ≤ ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (Real.sqrt_nonneg _)
  have hSqrt := Real.sqrt_le_sqrt hCS
  rwa [Real.sqrt_sq hSumNonneg] at hSqrt

theorem finDistAffineSqrtSqLe {Ξ : Type} [Fintype Ξ]
    (ν : FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ ξ : Ξ, ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 ≤
      (a * Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) + b) ^ 2 := by
  have hExpand : ∀ ξ : Ξ,
      ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 =
        a ^ 2 * (ν.w ξ * f ξ) + (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by
    intro ξ
    have hsq : Real.sqrt (f ξ) ^ 2 = f ξ := Real.sq_sqrt (hf ξ)
    calc ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2
        = a ^ 2 * (ν.w ξ * Real.sqrt (f ξ) ^ 2) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by ring
      _ = a ^ 2 * (ν.w ξ * f ξ) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by rw [hsq]
  rw [Finset.sum_congr rfl fun ξ _ => hExpand ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ν.sumEqOne, mul_one]
  have hSumNonneg : 0 ≤ ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (hf ξ)
  have hSqrtSq : Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Real.sq_sqrt hSumNonneg
  have hJen := finDistSumSqrtLeSqrtSum ν f hf
  have h2ab : 0 ≤ 2 * a * b := by positivity
  have hCross := mul_le_mul_of_nonneg_left hJen h2ab
  nlinarith [hSqrtSq, hCross]

/-- Exact `n`-step stochastic tree expected squared tracking error `E[‖w_{t+n} - w*_{t+n}‖₂²]`. -/
noncomputable def rmsTreeSqErr {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (t : ℕ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => eucSqNorm (w - wStar t)
  | n + 1 =>
      ∑ ξ : Ξ, (ν t).w ξ *
        rmsTreeSqErr gradAt wStar η ν noise (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ)) n

theorem rmsTreeSqErrNonneg {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ)) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      0 ≤ rmsTreeSqErr gradAt wStar η ν noise t w n
  | 0, t, w => eucSqNormNonneg (w - wStar t)
  | n + 1, t, _ =>
      Finset.sum_nonneg fun ξ _ =>
        mul_nonneg ((ν t).nonneg ξ) (rmsTreeSqErrNonneg gradAt wStar η ν noise n (t + 1) _)

theorem stochasticRmsLinearStep {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext : Fin d → ℝ}
    (hcoco : IsStarCocoercive μ L grad wStar)
    (ν : FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hMean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hVar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (hDrift : eucNorm (wStarNext - wStar) ≤ δ) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
      contractRate μ L η * eucNorm (w - wStar) + η * σ + δ := by
  let detErr : Fin d → ℝ := (w - η • grad w) - wStar
  let driftVec : Fin d → ℝ := wStar - wStarNext
  let A : ℝ := Real.sqrt (contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2)
  have hRew : ∀ ξ : Ξ,
      noisyGradStep grad η w (noise ξ) - wStarNext = (detErr + driftVec) - η • noise ξ := by
    intro ξ
    funext i
    simp only [noisyGradStep, detErr, driftVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hPyth :
      ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
        eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
    have hCongr :
        ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
          ∑ ξ : Ξ, ν.w ξ * eucSqNorm ((detErr + driftVec) - η • noise ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [hRew ξ]
    rw [hCongr]
    exact expectedSqNormZeroMeanNoise ν noise hMean (detErr + driftVec) η
  have hDetNorm : eucNorm detErr ≤ contractRate μ L η * eucNorm (w - wStar) :=
    cocoerciveGradStepContraction (η := η) hμL hcoco w
  have hDetSq : eucSqNorm detErr ≤ contractRate μ L η ^ 2 * eucSqNorm (w - wStar) := by
    have hsq := pow_le_pow_left₀ (eucNormNonneg detErr) hDetNorm 2
    rw [eucNormSq, mul_pow, eucNormSq] at hsq
    exact hsq
  have hDetLeA : eucNorm detErr ≤ A := by
    have hNonneg : 0 ≤ η ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg η) (sq_nonneg σ)
    have hLe : eucSqNorm detErr ≤
        contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 := by linarith
    exact Real.sqrt_le_sqrt hLe
  have hDriftNorm : eucNorm driftVec ≤ δ := by
    simpa [driftVec, eucNormSubComm] using hDrift
  have hASq : A ^ 2 = contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (eucSqNormNonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hVarScaled : η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ η ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hVar (sq_nonneg η)
  have hSumSq :
      eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤
        (A + δ) ^ 2 := by
    rw [eucSqNormAdd]
    have hCS := eucDotLeMulEucNorm detErr driftVec
    have hDriftSq : eucSqNorm driftVec ≤ δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (eucNormNonneg driftVec) hDriftNorm 2
      rwa [eucNormSq] at hsq
    have hCrossLe : eucNorm detErr * eucNorm driftVec ≤ A * δ :=
      mul_le_mul hDetLeA hDriftNorm (eucNormNonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hRhsNonneg : 0 ≤ A + δ := add_nonneg (Real.sqrt_nonneg _) hδ
  have hRoot :
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
        A + δ := by
    rw [hPyth]
    have h := Real.sqrt_le_sqrt hSumSq
    rwa [Real.sqrt_sq hRhsNonneg] at h
  have haNonneg : 0 ≤ contractRate μ L η * eucNorm (w - wStar) :=
    mul_nonneg (contractRateNonneg μ L η) (eucNormNonneg _)
  have hbNonneg : 0 ≤ η * σ := mul_nonneg hη hσ
  have hSq : contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 ≤
      (contractRate μ L η * eucNorm (w - wStar) + η * σ) ^ 2 := by
    have hnorm := eucNormSq (w - wStar)
    nlinarith
  have hSqrt : A ≤ contractRate μ L η * eucNorm (w - wStar) + η * σ := by
    have h1 := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (add_nonneg haNonneg hbNonneg)] at h1
  linarith

/-- Multi-step iterated stochastic RMS tracking recursion over arbitrary horizon `n : ℕ`. -/
theorem rmsMultistepRecursion {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ)
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ))
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (hcoco : ∀ t, IsStarCocoercive μ L (gradAt t) (wStar t))
    (hMean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hVar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2)
    (hDrift : ∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise t w n) ≤
        contractRate μ L η ^ n * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range n, contractRate μ L η ^ k) * (η * σ + δ)
  | 0, t, w => by
      simp [rmsTreeSqErr, eucNorm]
  | n + 1, t, w => by
      let q : ℝ := contractRate μ L η
      have hqNonneg : 0 ≤ q := contractRateNonneg μ L η
      let c : ℝ := (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ)
      have hcNonneg : 0 ≤ c :=
        mul_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg hqNonneg k)
          (add_nonneg (mul_nonneg hη hσ) hδ)
      have hqnNonneg : 0 ≤ q ^ n := pow_nonneg hqNonneg n
      have hChild : ∀ ξ : Ξ,
          rmsTreeSqErr gradAt wStar η ν noise (t + 1)
            (noisyGradStep (gradAt t) η w (noise t ξ)) n ≤
          (q ^ n * Real.sqrt (eucSqNorm
              (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        intro ξ
        have ih := rmsMultistepRecursion hμL hη hσ hδ
          gradAt wStar ν noise hcoco hMean hVar hDrift n (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ))
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2
        rw [Real.sq_sqrt (rmsTreeSqErrNonneg gradAt wStar η ν noise n (t + 1) _)] at hsq
        exact hsq
      have hStep1 :
          rmsTreeSqErr gradAt wStar η ν noise t w (n + 1) ≤
            (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        calc rmsTreeSqErr gradAt wStar η ν noise t w (n + 1)
            = ∑ ξ : Ξ, (ν t).w ξ *
                rmsTreeSqErr gradAt wStar η ν noise (t + 1)
                  (noisyGradStep (gradAt t) η w (noise t ξ)) n := rfl
          _ ≤ ∑ ξ : Ξ, (ν t).w ξ *
                (q ^ n * Real.sqrt (eucSqNorm
                  (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hChild ξ) ((ν t).nonneg ξ)
          _ ≤ (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                  eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              finDistAffineSqrtSqLe (ν t)
                (fun ξ => eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1)))
                (fun ξ => eucSqNormNonneg _) hqnNonneg hcNonneg
      have hRhsNonneg : 0 ≤ q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
          eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c :=
        add_nonneg (mul_nonneg hqnNonneg (Real.sqrt_nonneg _)) hcNonneg
      have hRoot :
          Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise t w (n + 1)) ≤
            q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
              eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c := by
        have h := Real.sqrt_le_sqrt hStep1
        rwa [Real.sqrt_sq hRhsNonneg] at h
      have hOne := stochasticRmsLinearStep (w := w) hμL hη hσ hδ
        (hcoco t) (ν t) (noise t) (hMean t) (hVar t) (hDrift t)
      have hMul := mul_le_mul_of_nonneg_left hOne hqnNonneg
      have hGeom : q ^ (n + 1) * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range (n + 1), q ^ k) * (η * σ + δ) =
          q ^ n * (q * eucNorm (w - wStar t) + η * σ + δ) + c := by
        rw [Finset.sum_range_succ, pow_succ]
        dsimp only [c]
        ring
      linarith

/-- **Contractive Moving-Target Ball Invariance (`rmsTrackingBallInvariant`, P2 construction):**
refines `Dao.Core.Persistence.gfpStepViability`:
1. For any contraction rate `ρ ∈ [0, 1)`, disturbance bound `δ ≥ 0`, and radius `R ≥ δ / (1 - ρ)`,
   any process on `(Fin d → ℝ) × (Fin d → ℝ)` whose step satisfies
   `eucNorm (s'.1 - s'.2) ≤ ρ * eucNorm (s.1 - s.2) + δ` preserves the closed `R`-ball
   `ballGuard R s := eucNorm (s.1 - s.2) ≤ R` inside `Dao.Core.Persistence.Gfp`, certifying both
   every finite trace via `gfpStepViability` and every infinite `Run`.
2. For any `IsStarCocoercive μ L` family with zero-mean variance-`≤ σ²` finite noise and target
   drift `≤ δ`, whenever `contractRate μ L η * R + η * σ + δ ≤ R` and `eucNorm (w₀ - wStar 0) ≤ R`,
   the full multi-step RMS tracking error satisfies `√(rmsTreeSqErr ... 0 w₀ T) ≤ R` for all `T`. -/
@[pillar P2 construction, refines Dao.Core.Persistence.gfpStepViability]
theorem rmsTrackingBallInvariant :
    (∀ {d : ℕ} {A : Type*} (P : Process ((Fin d → ℝ) × (Fin d → ℝ)) A)
      {ρ δ R : ℝ}, 0 ≤ ρ → ρ < 1 → δ / (1 - ρ) ≤ R →
      (∀ s a s', P.step s a s' → eucNorm (s'.1 - s'.2) ≤ ρ * eucNorm (s.1 - s.2) + δ) →
      let ballGuard : ((Fin d → ℝ) × (Fin d → ℝ)) → Prop := fun s => eucNorm (s.1 - s.2) ≤ R
      ∀ s₀, ballGuard s₀ →
        Gfp (guardBoxOp (stepRel P) ballGuard) s₀ ∧
        (∀ t, (∃ as, Trace P s₀ as t) → ballGuard t) ∧
        (∀ r : Run P, r.state 0 = s₀ → ∀ n : ℕ, ballGuard (r.state n))) ∧
    (∀ {d : ℕ} {Ξ : Type} [Fintype Ξ]
      {μ L η σ δ R : ℝ}, μ ≤ L → 0 ≤ η → 0 ≤ σ → 0 ≤ δ →
      ∀ (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (wStar : ℕ → (Fin d → ℝ))
        (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ)),
      (∀ t, IsStarCocoercive μ L (gradAt t) (wStar t)) →
      (∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0) →
      (∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2) →
      (∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ) →
      ∀ {w₀ : Fin d → ℝ}, eucNorm (w₀ - wStar 0) ≤ R →
      contractRate μ L η * R + η * σ + δ ≤ R →
      ∀ T : ℕ, Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤ R) := by
  refine ⟨?_, ?_⟩
  · intro d A P ρ δ R hρ0 hρ1 hR hContract ballGuard s₀ hs₀
    have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hAbsorb : ρ * R + δ ≤ R := by
      have hMul := (div_le_iff₀ hGap).mp hR
      linarith
    have hPost : PostFixed (guardBoxOp (stepRel P) ballGuard) ballGuard := by
      intro s hs
      refine ⟨hs, ?_⟩
      rintro s' ⟨a, hStep⟩
      have h1 := hContract s a s' hStep
      have h2 : ρ * eucNorm (s.1 - s.2) ≤ ρ * R := mul_le_mul_of_nonneg_left hs hρ0
      dsimp only [ballGuard]
      linarith
    have hGfp : Gfp (guardBoxOp (stepRel P) ballGuard) s₀ :=
      gfpGreatest hPost s₀ hs₀
    have hTrace : ∀ t, (∃ as, Trace P s₀ as t) → ballGuard t :=
      (gfpStepViability P ballGuard s₀).mp hGfp
    have hRun : ∀ r : Run P, r.state 0 = s₀ → ∀ n : ℕ, ballGuard (r.state n) := by
      intro r hr0 n
      have hTr := r.windowTrace n 0
      rw [hr0, Nat.zero_add] at hTr
      exact hTrace (r.state n) ⟨r.window 0 n, hTr⟩
    exact ⟨hGfp, hTrace, hRun⟩
  · intro d Ξ _ μ L η σ δ R hμL hη hσ hδ gradAt wStar ν noise
      hcoco hMean hVar hDrift w₀ hInit hBall T
    let q : ℝ := contractRate μ L η
    have hqNonneg : 0 ≤ q := contractRateNonneg μ L η
    have hRec := rmsMultistepRecursion hμL hη hσ hδ
      gradAt wStar ν noise hcoco hMean hVar hDrift T 0 w₀
    have hGeomLe : ∀ n : ℕ, q ^ n * R + (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ) ≤ R := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hAlg : q ^ (k + 1) * R + (∑ j ∈ Finset.range (k + 1), q ^ j) * (η * σ + δ) =
            q ^ k * (q * R + (η * σ + δ)) + (∑ j ∈ Finset.range k, q ^ j) * (η * σ + δ) := by
          rw [Finset.sum_range_succ, pow_succ]
          ring
        have hStep : q ^ k * (q * R + (η * σ + δ)) ≤ q ^ k * R :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hqNonneg k)
        linarith
    have hMulInit : q ^ T * eucNorm (w₀ - wStar 0) ≤ q ^ T * R :=
      mul_le_mul_of_nonneg_left hInit (pow_nonneg hqNonneg T)
    linarith [hGeomLe T]

/-! ## 6. Discrete Metastable Escape Lower Bound (Zero Itô Axioms) -/

/-- Finite-state discrete-time Markov transition matrix `P` on `S`. -/
structure FiniteChain (S : Type*) [Fintype S] [DecidableEq S] where
  P : S → S → ℝ
  nonneg : ∀ x y : S, 0 ≤ P x y
  rowSum : ∀ x : S, ∑ y : S, P x y = 1

/-- Stationarity of nonnegative weights `π : S → ℝ` under `M : FiniteChain S`. -/
def IsStationary {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) : Prop :=
  (∀ x : S, 0 ≤ π x) ∧ (∀ y : S, ∑ x : S, π x * M.P x y = π y)

/-- Killed sub-probability distribution inside basin `A : Finset S`. -/
def killedDist {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (A : Finset S) (μ₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => fun y => if y ∈ A then μ₀ y else 0
  | t + 1 => fun y => if y ∈ A then ∑ x ∈ A, killedDist M A μ₀ t x * M.P x y else 0

/-- Basin survival probability `∑_{x ∈ A} killedDist M A μ₀ t x`. -/
def survivalProb {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (A : Finset S) (μ₀ : S → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ A, killedDist M A μ₀ t x

/-- Quasi-stationary restriction of `π` onto basin `A`. -/
noncomputable def quasiStationary {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (A : Finset S) (x : S) : ℝ :=
  if x ∈ A then π x / (∑ z ∈ A, π z) else 0

/-- Cheeger bottleneck conductance `Φ(A) = (∑_{x ∈ A, y ∈ Aᶜ} π(x) P(x, y)) / (∑_{z ∈ A} π(z))`. -/
noncomputable def conductance {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z)

theorem killedDistLeQuasiStationary {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S)
    (hStat : IsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (t : ℕ) :
    ∀ y : S,
      0 ≤ killedDist M A (quasiStationary π A) t y ∧
      killedDist M A (quasiStationary π A) t y ≤ quasiStationary π A y := by
  induction t with
  | zero =>
    intro y
    simp only [killedDist, quasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      exact ⟨div_nonneg (hStat.1 y) hZA.le, le_rfl⟩
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    intro y
    simp only [killedDist, quasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (ih x).1 (M.nonneg x y), ?_⟩
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y
          ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * M.P x y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hLe := (ih x).2
            simp only [quasiStationary, hx, ↓reduceIte] at hLe
            exact mul_le_mul_of_nonneg_right hLe (M.nonneg x y)
        _ = (∑ x ∈ A, π x * M.P x y) / (∑ z ∈ A, π z) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ (∑ x : S, π x * M.P x y) / (∑ z ∈ A, π z) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hStat.1 x) (M.nonneg x y))
              hZA.le
        _ = π y / (∑ z ∈ A, π z) := by rw [hStat.2 y]
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩

/-- Finite-horizon Cheeger exit bound: `1 - T * Φ(A) ≤ survivalProb M A (quasiStationary π A) T`. -/
theorem conductanceSurvivalLower {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S)
    (hStat : IsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (T : ℕ) :
    1 - (T : ℝ) * conductance M π A ≤ survivalProb M A (quasiStationary π A) T := by
  induction T with
  | zero =>
    unfold survivalProb
    have hSum1 : ∑ x ∈ A, killedDist M A (quasiStationary π A) 0 x = 1 := by
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) 0 x
          = ∑ x ∈ A, π x / (∑ z ∈ A, π z) :=
            Finset.sum_congr rfl fun x hx => by simp [killedDist, quasiStationary, hx]
        _ = (∑ x ∈ A, π x) / (∑ z ∈ A, π z) := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hZA.ne'
    simp [hSum1]
  | succ t ih =>
    have hDrop :
        survivalProb M A (quasiStationary π A) t - survivalProb M A (quasiStationary π A) (t + 1) =
          ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y := by
      unfold survivalProb
      have hNext :
          ∑ y ∈ A, killedDist M A (quasiStationary π A) (t + 1) y =
            ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y := by
        calc ∑ y ∈ A, killedDist M A (quasiStationary π A) (t + 1) y
            = ∑ y ∈ A, ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y :=
              Finset.sum_congr rfl fun y hy => by simp [killedDist, hy]
          _ = ∑ x ∈ A, ∑ y ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y := Finset.sum_comm
          _ = ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hNext, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hComp : ∑ y ∈ A, M.P x y + ∑ y ∈ Aᶜ, M.P x y = 1 := by
        rw [Finset.sum_add_sum_compl, M.rowSum x]
      have hSub : 1 - ∑ y ∈ A, M.P x y = ∑ y ∈ Aᶜ, M.P x y := by linarith
      calc killedDist M A (quasiStationary π A) t x -
            killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y
          = killedDist M A (quasiStationary π A) t x * (1 - ∑ y ∈ A, M.P x y) := by ring
        _ = killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y := by rw [hSub]
    have hFluxLe :
        ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y ≤
          conductance M π A := by
      unfold conductance
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y
          ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * ∑ y ∈ Aᶜ, M.P x y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hDom := (killedDistLeQuasiStationary M π A hStat hZA t x).2
            simp only [quasiStationary, hx, ↓reduceIte] at hDom
            exact mul_le_mul_of_nonneg_right hDom (Finset.sum_nonneg fun y _ => M.nonneg x y)
        _ = (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, mul_div_right_comm]
    push_cast
    linarith

/-- Edge barrier height `max (V k) (V (k + 1))` on the 1D birth–death chain `{0, ..., N}`. -/
def edgeBarrier (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (V k) (V (k + 1))

/-- Lazy Metropolis right-step rate `(1/2) exp(-β (edgeBarrier V k - V k))`. -/
noncomputable def rightStepRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V k - V k))

/-- Lazy Metropolis left-step rate `(1/2) exp(-β (edgeBarrier V (k - 1) - V k))`. -/
noncomputable def leftStepRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V (k - 1) - V k))

/-- Closed-form expected hitting time from state `m` to absorbing target `N`:
`∑_{k=m}^{N-1} 2 exp(β max(V k, V (k+1))) * ∑_{j=0}^k exp(-β V j)`. -/
noncomputable def birthDeathHitTime (N : ℕ) (V : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m N,
    (2 * Real.exp (β * edgeBarrier V k)) *
      ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)

/-- **Discrete Metastable Escape Lower Bound & Freidlin–Wentzell Limit (`metastableEscapeLowerBound`, P4 construction):**
on `{0, ..., N}` (`0 < N`) with well `aWell ≤ sSaddle < N` (`∀ j < N, V aWell ≤ V j` and
`∀ k < N, edgeBarrier V k ≤ edgeBarrier V sSaddle`), letting `ΔV := edgeBarrier V sSaddle - V aWell`:
1. `birthDeathHitTime N V β` solves the exact discrete Poisson boundary problem for every `β : ℝ`.
2. Exponential lower bound: `∀ β ≥ 0, 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0`.
3. Matching upper bound: `∀ β ≥ 0, birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ)^2 * Real.exp (β * ΔV)`.
4. Sharp large-deviation limit (zero Itô/Brownian axioms):
   `Filter.Tendsto (fun β => Real.log (birthDeathHitTime N V β 0) / β) Filter.atTop (nhds ΔV)`. -/
@[pillar P4 construction]
theorem metastableEscapeLowerBound {N aWell sSaddle : ℕ}
    (V : ℕ → ℝ) (hN : 0 < N) (haLe : aWell ≤ sSaddle) (hsLt : sSaddle < N)
    (hMin : ∀ j : ℕ, j < N → V aWell ≤ V j)
    (hMax : ∀ k : ℕ, k < N → edgeBarrier V k ≤ edgeBarrier V sSaddle) :
    let ΔV : ℝ := edgeBarrier V sSaddle - V aWell
    (∀ β : ℝ,
      birthDeathHitTime N V β N = 0 ∧
      birthDeathHitTime N V β 0 =
        1 + rightStepRate V β 0 * birthDeathHitTime N V β 1 +
          (1 - rightStepRate V β 0) * birthDeathHitTime N V β 0 ∧
      (∀ m : ℕ, 1 ≤ m → m < N →
        birthDeathHitTime N V β m =
          1 + rightStepRate V β m * birthDeathHitTime N V β (m + 1) +
            leftStepRate V β m * birthDeathHitTime N V β (m - 1) +
            (1 - rightStepRate V β m - leftStepRate V β m) * birthDeathHitTime N V β m)) ∧
    (∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0) ∧
    (∀ β : ℝ, 0 ≤ β → birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV)) ∧
    Filter.Tendsto (fun β : ℝ => Real.log (birthDeathHitTime N V β 0) / β)
      Filter.atTop (nhds ΔV) := by
  intro ΔV
  have hPoisson : ∀ β : ℝ,
      birthDeathHitTime N V β N = 0 ∧
      birthDeathHitTime N V β 0 =
        1 + rightStepRate V β 0 * birthDeathHitTime N V β 1 +
          (1 - rightStepRate V β 0) * birthDeathHitTime N V β 0 ∧
      (∀ m : ℕ, 1 ≤ m → m < N →
        birthDeathHitTime N V β m =
          1 + rightStepRate V β m * birthDeathHitTime N V β (m + 1) +
            leftStepRate V β m * birthDeathHitTime N V β (m - 1) +
            (1 - rightStepRate V β m - leftStepRate V β m) * birthDeathHitTime N V β m) := by
    intro β
    let F : ℕ → ℝ := fun k =>
      (2 * Real.exp (β * edgeBarrier V k)) * ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
    have hStepDiff : ∀ m : ℕ, m < N →
        birthDeathHitTime N V β m - birthDeathHitTime N V β (m + 1) = F m := by
      intro m hm
      unfold birthDeathHitTime
      have hSplit : Finset.Ico m N = insert m (Finset.Ico (m + 1) N) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hNotMem : m ∉ Finset.Ico (m + 1) N := by simp
      rw [hSplit, Finset.sum_insert hNotMem]
      dsimp only [F]
      ring
    have hRightFlux : ∀ m : ℕ,
        rightStepRate V β m * F m =
          Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by
      intro m
      unfold rightStepRate
      dsimp only [F]
      have hExp :
          Real.exp (-β * (edgeBarrier V m - V m)) * Real.exp (β * edgeBarrier V m) =
            Real.exp (β * V m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V m - V m)) *
            (2 * Real.exp (β * edgeBarrier V m) *
              ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j))
          = (Real.exp (-β * (edgeBarrier V m - V m)) * Real.exp (β * edgeBarrier V m)) *
              ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by ring
        _ = Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by rw [hExp]
    have hLeftFlux : ∀ m : ℕ, 1 ≤ m →
        leftStepRate V β m * F (m - 1) =
          Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by
      intro m hm
      unfold leftStepRate
      dsimp only [F]
      have hRangeEq : m - 1 + 1 = m := by omega
      rw [hRangeEq]
      have hExp :
          Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
              Real.exp (β * edgeBarrier V (m - 1)) =
            Real.exp (β * V m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
            (2 * Real.exp (β * edgeBarrier V (m - 1)) *
              ∑ j ∈ Finset.range m, Real.exp (-β * V j))
          = (Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
                Real.exp (β * edgeBarrier V (m - 1))) *
              ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by ring
        _ = Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by rw [hExp]
    refine ⟨by simp [birthDeathHitTime], ?_, fun m hm1 hmN => ?_⟩
    · have hD0 := hStepDiff 0 hN
      have hR0 := hRightFlux 0
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hR0
      have hCancel : Real.exp (β * V 0) * Real.exp (-β * V 0) = 1 := by
        rw [← Real.exp_add, show β * V 0 + -β * V 0 = 0 by ring, Real.exp_zero]
      rw [hCancel] at hR0
      have hMul : rightStepRate V β 0 * (birthDeathHitTime N V β 0 - birthDeathHitTime N V β 1) = 1 := by
        rw [hD0, hR0]
      linarith
    · have hDm := hStepDiff m hmN
      have hDm1 : birthDeathHitTime N V β (m - 1) - birthDeathHitTime N V β m = F (m - 1) := by
        have hSub := hStepDiff (m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at hSub
      have hRm := hRightFlux m
      have hLm := hLeftFlux m hm1
      have hDiffFlux : rightStepRate V β m * F m - leftStepRate V β m * F (m - 1) = 1 := by
        rw [hRm, hLm, Finset.sum_range_succ, mul_add]
        have hCancel : Real.exp (β * V m) * Real.exp (-β * V m) = 1 := by
          rw [← Real.exp_add, show β * V m + -β * V m = 0 by ring, Real.exp_zero]
        linarith
      rw [← hDm, ← hDm1] at hDiffFlux
      linarith
  have hLower : ∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0 := by
    intro β _
    unfold birthDeathHitTime
    have hMemOuter : sSaddle ∈ Finset.Ico 0 N := Finset.mem_Ico.mpr ⟨Nat.zero_le _, hsLt⟩
    have hMemInner : aWell ∈ Finset.range (sSaddle + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le haLe)
    have hInnerGe :
        Real.exp (-β * V aWell) ≤ ∑ j ∈ Finset.range (sSaddle + 1), Real.exp (-β * V j) :=
      Finset.single_le_sum (f := fun j => Real.exp (-β * V j))
        (fun j _ => (Real.exp_pos (-β * V j)).le) hMemInner
    have hTermNonneg : ∀ k ∈ Finset.Ico 0 N,
        0 ≤ (2 * Real.exp (β * edgeBarrier V k)) *
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) := fun k _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
    have hOuterGe := Finset.single_le_sum hTermNonneg hMemOuter
    have hSingleGe :
        2 * Real.exp (β * ΔV) ≤
          (2 * Real.exp (β * edgeBarrier V sSaddle)) *
            ∑ j ∈ Finset.range (sSaddle + 1), Real.exp (-β * V j) := by
      have hMul := mul_le_mul_of_nonneg_left hInnerGe
        (show 0 ≤ 2 * Real.exp (β * edgeBarrier V sSaddle) by positivity)
      have hExpEq :
          2 * Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell) =
            2 * Real.exp (β * ΔV) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [ΔV]
        ring
      linarith
    exact le_trans hSingleGe hOuterGe
  have hUpper : ∀ β : ℝ, 0 ≤ β → birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by
    intro β hβ
    unfold birthDeathHitTime
    have hTermLe : ∀ k ∈ Finset.Ico 0 N,
        (2 * Real.exp (β * edgeBarrier V k)) *
            (∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)) ≤
          2 * (N : ℝ) * Real.exp (β * ΔV) := by
      intro k hk
      have hkLt : k < N := (Finset.mem_Ico.mp hk).2
      have hEdgeLe :
          Real.exp (β * edgeBarrier V k) ≤ Real.exp (β * edgeBarrier V sSaddle) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hMax k hkLt) hβ)
      have hInnerLe :
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) ≤
            (N : ℝ) * Real.exp (-β * V aWell) := by
        have hEach : ∀ j ∈ Finset.range (k + 1),
            Real.exp (-β * V j) ≤ Real.exp (-β * V aWell) := by
          intro j hj
          have hjLt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkLt
          apply Real.exp_le_exp.mpr
          nlinarith [hMin j hjLt]
        calc ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
            ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp (-β * V aWell) := Finset.sum_le_sum hEach
          _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-β * V aWell) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (N : ℝ) * Real.exp (-β * V aWell) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact_mod_cast (Nat.succ_le_of_lt hkLt)
      have hProdLe := mul_le_mul (mul_le_mul_of_nonneg_left hEdgeLe (by norm_num : (0 : ℝ) ≤ 2))
        hInnerLe (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (by positivity)
      have hExpEq :
          2 * Real.exp (β * edgeBarrier V sSaddle) * ((N : ℝ) * Real.exp (-β * V aWell)) =
            2 * (N : ℝ) * Real.exp (β * ΔV) := by
        have hMul : Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell) =
            Real.exp (β * ΔV) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [ΔV]
          ring
        calc 2 * Real.exp (β * edgeBarrier V sSaddle) * ((N : ℝ) * Real.exp (-β * V aWell))
            = 2 * (N : ℝ) *
                (Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell)) := by ring
          _ = 2 * (N : ℝ) * Real.exp (β * ΔV) := by rw [hMul]
      linarith
    calc ∑ k ∈ Finset.Ico 0 N,
          (2 * Real.exp (β * edgeBarrier V k)) *
            ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
        ≤ ∑ _k ∈ Finset.Ico 0 N, 2 * (N : ℝ) * Real.exp (β * ΔV) := Finset.sum_le_sum hTermLe
      _ = (N : ℝ) * (2 * (N : ℝ) * Real.exp (β * ΔV)) := by
            simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      _ = 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by ring
  have hLimit :
      Filter.Tendsto (fun β : ℝ => Real.log (birthDeathHitTime N V β 0) / β) Filter.atTop (nhds ΔV) := by
    have hLowEv : ∀ᶠ β : ℝ in Filter.atTop,
        ΔV + Real.log 2 / β ≤ Real.log (birthDeathHitTime N V β 0) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hPos2 : 0 < 2 * Real.exp (β * ΔV) := by positivity
      have hLog := Real.log_le_log hPos2 hL
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log 2 + β * ΔV) / β = ΔV + Real.log 2 / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hUpEv : ∀ᶠ β : ℝ in Filter.atTop,
        Real.log (birthDeathHitTime N V β 0) / β ≤ ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hU := hUpper β hβ.le
      have hPosT : 0 < birthDeathHitTime N V β 0 := lt_of_lt_of_le (by positivity) hL
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h2NPos : 0 < 2 * (N : ℝ) ^ 2 := by positivity
      have hLog := Real.log_le_log hPosT hU
      rw [Real.log_mul h2NPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log (2 * (N : ℝ) ^ 2) + β * ΔV) / β =
          ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hLowLim : Filter.Tendsto (fun β : ℝ => ΔV + Real.log 2 / β) Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop Filter.tendsto_id)
    have hUpLim :
        Filter.Tendsto (fun β : ℝ => ΔV + Real.log (2 * (N : ℝ) ^ 2) / β)
          Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log (2 * (N : ℝ) ^ 2))).div_atTop Filter.tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hUpLim hLowEv hUpEv
  exact ⟨hPoisson, hLower, hUpper, hLimit⟩

/-! ## 7. Continuous Non-Equilibrium Entropy-Rate Floor & Three-Razor Dissipative Separation -/

/-- Exact logarithmic thermodynamic-uncertainty inequality for strictly positive edge fluxes
`a, b > 0`: `2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b)`. -/
theorem turEdgeLogInequality {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hgDeriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have htPos : 0 < t := ht
    have htpPos : 0 < t + 1 := by linarith
    have hLog := Real.hasDerivAt_log htPos.ne'
    have hNum : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hDen : HasDerivAt (fun s => s + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const 1
    have hQuot := hNum.div hDen htpPos.ne'
    have hComb := hLog.sub hQuot
    have hEqDeriv : t⁻¹ - (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 =
        (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp [htPos.ne', htpPos.ne']
      ring
    rwa [hEqDeriv] at hComb
  have hgMono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hgDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htPos : 0 < t := interior_subset ht
      rw [(hgDeriv t htPos).deriv]
      positivity
  have hgOne : g 1 = 0 := by
    dsimp only [g]
    norm_num [Real.log_one]
  let x : ℝ := a / b
  have hxPos : 0 < x := div_pos ha hb
  have hxNonneg : 0 ≤ (x - 1) * g x := by
    rcases le_or_gt 1 x with hGe | hLt
    · have hG : 0 ≤ g x := by
        simpa [hgOne] using hgMono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hxPos hGe
      exact mul_nonneg (sub_nonneg.mpr hGe) hG
    · have hG : g x ≤ 0 := by
        simpa [hgOne] using hgMono hxPos (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hLt.le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hLt.le) hG
  have hDiffNonneg : 0 ≤ (a - b) * Real.log (a / b) - 2 * (a - b) ^ 2 / (a + b) := by
    have hScaled : 0 ≤ b * ((x - 1) * g x) := mul_nonneg hb.le hxNonneg
    have hIdentity :
        b * ((x - 1) * g x) = (a - b) * Real.log (a / b) - 2 * (a - b) ^ 2 / (a + b) := by
      dsimp only [g, x]
      have habPos : 0 < a + b := add_pos ha hb
      field_simp [hb.ne', habPos.ne']
    linarith
  linarith

/-- Finite oriented continuous-time Markov jump flux network with strictly positive forward and
backward transition fluxes on each edge. -/
structure FluxNetwork (ι : Type*) [Fintype ι] where
  fwd : ι → ℝ
  bwd : ι → ℝ
  fwdPos : ∀ e : ι, 0 < fwd e
  bwdPos : ∀ e : ι, 0 < bwd e

/-- Total continuous entropy-production rate `Σ = ∑ e, (fwd e - bwd e) log(fwd e / bwd e)`. -/
noncomputable def networkEntropyRate {ι : Type*} [Fintype ι] (F : FluxNetwork ι) : ℝ :=
  ∑ e : ι, (F.fwd e - F.bwd e) * Real.log (F.fwd e / F.bwd e)

/-- Weighted steady-state probability current `J = ∑ e, wt e * (fwd e - bwd e)`. -/
def networkCurrent {ι : Type*} [Fintype ι] (F : FluxNetwork ι) (wt : ι → ℝ) : ℝ :=
  ∑ e : ι, wt e * (F.fwd e - F.bwd e)

/-- Weighted dynamical activity variance proxy `D = ∑ e, wt e ^ 2 * (fwd e + bwd e) / 2`. -/
noncomputable def networkActivityVar {ι : Type*} [Fintype ι] (F : FluxNetwork ι) (wt : ι → ℝ) : ℝ :=
  ∑ e : ι, (wt e) ^ 2 * (F.fwd e + F.bwd e) / 2

/-- **Continuous Thermodynamic Uncertainty Entropy-Rate Floor (`turPositiveEntropyRateFloor`, P2 construction):**
For every finite flux network `F` and edge weight `wt`:
1. `0 ≤ networkEntropyRate F` (continuous second law);
2. `(networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt` (exact Cauchy–Schwarz +
   `turEdgeLogInequality` TUR bound);
3. Any non-zero sustained current (`networkCurrent F wt ≠ 0`) forces `0 < networkActivityVar F wt`
   and a strictly positive entropy-production rate floor `0 < J ^ 2 / D ≤ networkEntropyRate F`. -/
@[pillar P2 construction]
theorem turPositiveEntropyRateFloor {ι : Type*} [Fintype ι]
    (F : FluxNetwork ι) (wt : ι → ℝ) :
    0 ≤ networkEntropyRate F ∧
    (networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt ∧
    (networkCurrent F wt ≠ 0 →
      0 < networkActivityVar F wt ∧
      0 < (networkCurrent F wt) ^ 2 / networkActivityVar F wt ∧
      (networkCurrent F wt) ^ 2 / networkActivityVar F wt ≤ networkEntropyRate F) := by
  have hEdgeNonneg : ∀ e : ι,
      0 ≤ (F.fwd e - F.bwd e) * Real.log (F.fwd e / F.bwd e) := by
    intro e
    have hTur := turEdgeLogInequality (F.fwdPos e) (F.bwdPos e)
    have hDen : 0 < F.fwd e + F.bwd e := add_pos (F.fwdPos e) (F.bwdPos e)
    have hSq : 0 ≤ 2 * (F.fwd e - F.bwd e) ^ 2 / (F.fwd e + F.bwd e) := by positivity
    linarith
  have hSigmaNonneg : 0 ≤ networkEntropyRate F :=
    Finset.sum_nonneg fun e _ => hEdgeNonneg e
  let halfAct : ι → ℝ := fun e => (F.fwd e + F.bwd e) / 2
  have hHalfPos : ∀ e : ι, 0 < halfAct e := fun e => by
    dsimp only [halfAct]
    linarith [F.fwdPos e, F.bwdPos e]
  let u : ι → ℝ := fun e => wt e * Real.sqrt (halfAct e)
  let v : ι → ℝ := fun e => (F.fwd e - F.bwd e) / Real.sqrt (halfAct e)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hSumUV : ∑ e : ι, u e * v e = networkCurrent F wt := by
    unfold networkCurrent
    refine Finset.sum_congr rfl fun e _ => ?_
    have hSqrtNe : Real.sqrt (halfAct e) ≠ 0 := (Real.sqrt_pos.mpr (hHalfPos e)).ne'
    dsimp only [u, v]
    field_simp [hSqrtNe]
  have hSumU : ∑ e : ι, u e ^ 2 = networkActivityVar F wt := by
    unfold networkActivityVar
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [u, halfAct]
    rw [mul_pow, Real.sq_sqrt (by linarith [F.fwdPos e, F.bwdPos e])]
    ring
  have hSumV : ∑ e : ι, v e ^ 2 ≤ networkEntropyRate F := by
    unfold networkEntropyRate
    refine Finset.sum_le_sum fun e _ => ?_
    have hTur := turEdgeLogInequality (F.fwdPos e) (F.bwdPos e)
    have hEqV : v e ^ 2 = 2 * (F.fwd e - F.bwd e) ^ 2 / (F.fwd e + F.bwd e) := by
      dsimp only [v, halfAct]
      rw [div_pow, Real.sq_sqrt (by linarith [F.fwdPos e, F.bwdPos e])]
      have hSumNe : F.fwd e + F.bwd e ≠ 0 := (add_pos (F.fwdPos e) (F.bwdPos e)).ne'
      field_simp [hSumNe]
    linarith
  have hActNonneg : 0 ≤ networkActivityVar F wt := by
    unfold networkActivityVar
    refine Finset.sum_nonneg fun e _ => ?_
    have hSumPos : 0 < F.fwd e + F.bwd e := add_pos (F.fwdPos e) (F.bwdPos e)
    positivity
  have hBound : (networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt := by
    rw [hSumUV, hSumU] at hCS
    calc (networkCurrent F wt) ^ 2
        ≤ networkActivityVar F wt * ∑ e : ι, v e ^ 2 := hCS
      _ ≤ networkActivityVar F wt * networkEntropyRate F :=
          mul_le_mul_of_nonneg_left hSumV hActNonneg
      _ = networkEntropyRate F * networkActivityVar F wt := mul_comm _ _
  refine ⟨hSigmaNonneg, hBound, ?_⟩
  intro hJNe
  have hJ2Pos : 0 < (networkCurrent F wt) ^ 2 := sq_pos_of_ne_zero hJNe
  have hActPos : 0 < networkActivityVar F wt := by
    by_contra hLe
    have hZero : networkActivityVar F wt = 0 := le_antisymm (not_lt.mp hLe) hActNonneg
    rw [hZero, mul_zero] at hBound
    linarith
  refine ⟨hActPos, div_pos hJ2Pos hActPos, (div_le_iff₀ hActPos).mpr hBound⟩

/-- generalized free-energy viability predicate combining external drive `wExt` and information
feedback margin `infoGain` (`kT * I_fb`) against maintenance dissipation rate `sigmaDiss`. -/
def dissipativeViable (wExt sigmaDiss infoGain : ℝ) : Prop :=
  sigmaDiss ≤ wExt + infoGain

/-- **Three-Razor Separation of Equilibrium, Passive Dissipative Attractors, and Feedback-Sustained Metastable Systems
(`threeRazorDissipativeSeparation`, P2 construction, refines `Dao.Analysis.Dynamics.metastableEscapeLowerBound`):**
1. **Equilibrium Regime (`fwd = bwd`):** `networkCurrent = 0` and `networkEntropyRate = 0`;
2. **Passive Dissipative Regime (`infoGain = 0`, `J ≠ 0`):** pays positive TUR entropy floor
   `0 < J ^ 2 / D ≤ Σ`, yet fails `dissipativeViable wExt sigmaDiss 0` for any sub-threshold drive
   `wExt < sigmaDiss`;
3. **Feedback-Sustained Metastable Regime (`infoGain > 0`, `J ≠ 0`, positive barrier `ΔV > 0`):**
   - Strictly expands viable drive across `[sigmaDiss - infoGain, sigmaDiss)` relative to `infoGain = 0`;
   - Achieves metastable timescale separation `τRelax < τCtrl < birthDeathHitTime N V β 0` for all
     inverse temperatures `β ≥ max 1 (Real.log (max 1 τCtrl) / ΔV)`;
   - Still obeys the positive TUR entropy floor `0 < J ^ 2 / D ≤ Σ` (ruling out zero-dissipation
     feedback mechanisms);
4. **Explicit Disjoint Concrete Witness** separating equilibrium, passive dissipative, and
   feedback-sustained regimes on `Unit` with `N = 2`. -/
@[pillar P2 construction, refines Dao.Analysis.Dynamics.metastableEscapeLowerBound]
theorem threeRazorDissipativeSeparation {ι : Type*} [Fintype ι]
    (FEq FAct : FluxNetwork ι) (wt : ι → ℝ)
    (hEq : ∀ e : ι, FEq.fwd e = FEq.bwd e) (hActJ : networkCurrent FAct wt ≠ 0)
    {N aWell sSaddle : ℕ} (V : ℕ → ℝ) (hN : 0 < N) (haLe : aWell ≤ sSaddle) (hsLt : sSaddle < N)
    (hMin : ∀ j : ℕ, j < N → V aWell ≤ V j)
    (hMax : ∀ k : ℕ, k < N → edgeBarrier V k ≤ edgeBarrier V sSaddle)
    (hBarrierPos : 0 < edgeBarrier V sSaddle - V aWell)
    (tauRelax tauCtrl sigmaDiss infoGain : ℝ)
    (hTauOrder : 0 < tauRelax ∧ tauRelax < tauCtrl) (hInfoPos : 0 < infoGain) :
    (networkCurrent FEq wt = 0 ∧ networkEntropyRate FEq = 0) ∧
    (0 < (networkCurrent FAct wt) ^ 2 / networkActivityVar FAct wt ∧
     (networkCurrent FAct wt) ^ 2 / networkActivityVar FAct wt ≤ networkEntropyRate FAct) ∧
    (∀ wExt : ℝ, sigmaDiss - infoGain ≤ wExt → wExt < sigmaDiss →
      ¬ dissipativeViable wExt sigmaDiss 0 ∧ dissipativeViable wExt sigmaDiss infoGain) ∧
    (∃ wExt : ℝ, sigmaDiss - infoGain ≤ wExt ∧ wExt < sigmaDiss ∧
      ¬ dissipativeViable wExt sigmaDiss 0 ∧ dissipativeViable wExt sigmaDiss infoGain) ∧
    (let ΔV : ℝ := edgeBarrier V sSaddle - V aWell
     let betaThresh : ℝ := max 1 (Real.log (max 1 tauCtrl) / ΔV)
     ∀ β : ℝ, betaThresh ≤ β →
       tauRelax < tauCtrl ∧ tauCtrl < birthDeathHitTime N V β 0) ∧
    (∃ (f0 f1 : FluxNetwork Unit) (w0 : Unit → ℝ) (v2 : ℕ → ℝ),
      (networkCurrent f0 w0 = 0 ∧ networkEntropyRate f0 = 0) ∧
      (networkCurrent f1 w0 ≠ 0 ∧ 0 < networkEntropyRate f1) ∧
      (¬ dissipativeViable 3 4 0 ∧ dissipativeViable 3 4 2) ∧
      (1 : ℝ) < birthDeathHitTime 2 v2 2 0) := by
  have hTur := turPositiveEntropyRateFloor FAct wt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · unfold networkCurrent
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hEq e, sub_self, mul_zero]
    · unfold networkEntropyRate
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hEq e, sub_self, zero_mul]
  · obtain ⟨_, hFloorPos, hFloorLe⟩ := hTur.2.2 hActJ
    exact ⟨hFloorPos, hFloorLe⟩
  · intro wExt hLow hHigh
    unfold dissipativeViable
    constructor <;> linarith
  · refine ⟨sigmaDiss - infoGain / 2, by linarith, by linarith, ?_, ?_⟩ <;>
      · unfold dissipativeViable; linarith
  · intro ΔV betaThresh β hBeta
    have hTauPos : 0 < tauCtrl := lt_trans hTauOrder.1 hTauOrder.2
    have hBetaNonneg : 0 ≤ β := by
      have h1 : (1 : ℝ) ≤ betaThresh := le_max_left _ _
      linarith
    have hLogBound : Real.log (max 1 tauCtrl) / ΔV ≤ β :=
      le_trans (le_max_right _ _) hBeta
    have hProdBound : Real.log (max 1 tauCtrl) ≤ β * ΔV :=
      (div_le_iff₀ hBarrierPos).mp hLogBound
    have hExpBound : max 1 tauCtrl ≤ Real.exp (β * ΔV) := by
      calc max 1 tauCtrl
          = Real.exp (Real.log (max 1 tauCtrl)) :=
            (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 1 tauCtrl))).symm
        _ ≤ Real.exp (β * ΔV) := Real.exp_le_exp.mpr hProdBound
    have hEsc := (metastableEscapeLowerBound V hN haLe hsLt hMin hMax).2.1 β hBetaNonneg
    have hTauLeExp : tauCtrl ≤ Real.exp (β * ΔV) := le_trans (le_max_right 1 tauCtrl) hExpBound
    refine ⟨hTauOrder.2, ?_⟩
    linarith
  · let f0 : FluxNetwork Unit := ⟨fun _ => 1, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩
    let f1 : FluxNetwork Unit := ⟨fun _ => 2, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩
    let w0 : Unit → ℝ := fun _ => 1
    let v2 : ℕ → ℝ := fun k => if k = 0 then 0 else 1
    have hf1J : networkCurrent f1 w0 ≠ 0 := by
      simp [networkCurrent, f1, w0]
      norm_num
    have hf1Tur := (turPositiveEntropyRateFloor f1 w0).2.2 hf1J
    have hHitGt : (1 : ℝ) < birthDeathHitTime 2 v2 2 0 := by
      have hv0 : v2 0 = 0 := if_pos rfl
      have hvLe : ∀ n : ℕ, v2 n ≤ 1 := fun n => by
        dsimp only [v2]
        split_ifs <;> norm_num
      have hvNonneg : ∀ n : ℕ, 0 ≤ v2 n := fun n => by
        dsimp only [v2]
        split_ifs <;> norm_num
      have hvMin : ∀ j : ℕ, j < 2 → v2 0 ≤ v2 j := fun j _ => by
        rw [hv0]
        exact hvNonneg j
      have hEb1 : edgeBarrier v2 1 = 1 := by
        unfold edgeBarrier
        have h1 : v2 1 = 1 := by dsimp only [v2]; simp
        have h2 : v2 2 = 1 := by dsimp only [v2]; simp
        rw [h1, h2, max_self]
      have hvMax : ∀ k : ℕ, k < 2 → edgeBarrier v2 k ≤ edgeBarrier v2 1 := fun k _ => by
        rw [hEb1]
        exact max_le (hvLe k) (hvLe (k + 1))
      have hEsc := (metastableEscapeLowerBound v2 (by norm_num) (by omega) (by omega) hvMin hvMax).2.1
        2 (by norm_num)
      have hDelta : (0 : ℝ) ≤ 2 * (edgeBarrier v2 1 - v2 0) := by
        rw [hEb1, hv0]
        norm_num
      have hExpGe : (1 : ℝ) ≤ Real.exp (2 * (edgeBarrier v2 1 - v2 0)) := Real.one_le_exp hDelta
      linarith
    refine ⟨f0, f1, w0, v2, ?_, ⟨hf1J, ?_⟩, ?_, hHitGt⟩
    · constructor
      · simp [networkCurrent, f0, w0]
      · simp [networkEntropyRate, f0]
    · exact lt_of_lt_of_le hf1Tur.2.1 hf1Tur.2.2
    · unfold dissipativeViable; constructor <;> norm_num

end Dao.Analysis.Dynamics
