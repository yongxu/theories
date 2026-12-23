import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.Envelopes
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Smooth Descent, Overshoot Escape & Spherical Norm Invariance (`Dao.Analysis.Dynamics.DescentAndInvariance`)

Proved inside this model:
**Main theorem.** `smoothStepDescent`: let `f` have gradient `g`, with `g` `L`-Lipschitz. The step
`w - η • g w` changes `f` by at most `-η * (1 - L * η / 2) * ‖g w‖²`. For `0 ≤ L` and noise with
mean zero and second moment at most `σ²`, the mean change is at most that plus
`(L * η² / 2) * σ²`.

- `overshootInstabilityWall`: on the quadratic `(β / 2) * w²` with `0 < β`, steps with `η > 2 / β`
  diverge from the start `w = 1`.
- `zeroHomogeneousScaleInvariant`: a function that depends only on the direction of `w` has a
  gradient orthogonal to `w`. `sphereNormInvariance`: how the norm of `w` moves under steps
  orthogonal to `w`, with and without weight decay.
- Merged `OvershootEscape`: `overshootNormBallEscape` and `overshootInstabilityNotViable` via
  `Dynamics.Envelopes.geometricUniformIncrement` and `Core.Dissipation.StorageEscape`.

External assumptions & scope (DE-30):
- Split from the former `Dynamics.lean` (§§1–2) and merged with `OvershootEscape.lean`.
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Dynamics`).
-/

namespace Dao.Analysis.Dynamics.DescentAndInvariance

open scoped BigOperators Topology
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences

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
   `s ↦ (1 - η * lam)² * s + η² * gTilde² / s`. One step increases `s` below `sStar` and decreases
   it above `sStar`. The angular step is `η * gTilde / sStar = √(η * lam * (2 - η * lam))`.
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


/-! ## 2b. Norm-Ball Escape Under Overshooting Quadratic Steps -/

/-- 二次目标的一步更新将范数乘以 `|η * β - 1|`。该因子大于一时，从任一正范数
初态出发，每个有限半径都有越界时刻，初态也就落在该球的存续核之外。 -/
theorem overshootNormBallEscape {d : ℕ} {β η : ℝ} (rate : 1 < |η * β - 1|)
    (w₀ : Fin d → ℝ) (initial : 0 < eucNorm w₀) (R : ℝ) :
    let step := fun w : Fin d → ℝ => w - η • (β • w)
    let orbit := fun t : ℕ => Nat.rec w₀ (fun _ w => step w) t
    (∃ t, R < eucNorm (orbit t)) ∧
      ¬ ViabilityKernel (detProcess step) (fun w => eucNorm w ≤ R) w₀ := by
  intro step orbit
  obtain ⟨δ, hδ, gain, n, crosses⟩ :=
    Dao.Analysis.Dynamics.Envelopes.geometricUniformIncrement initial rate R
  have scale (w : Fin d → ℝ) : eucNorm (step w) = |η * β - 1| * eucNorm w := by
    have eq : step w = (1 - η * β) • w := by
      ext i
      simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq, eucNormSmul, abs_sub_comm]
  obtain ⟨⟨t, _, out⟩, escape⟩ := Dao.Core.Dissipation.StorageEscape.uniformIncrementEscape
    (P := detProcess step) realOrderedScale (fun w => eucNorm w ≤ R) eucNorm orbit δ R hδ.le
    (fun _ => Reach.ofStep (a := ()) rfl)
    (fun i _ h => (gain _ h).trans_eq (scale (orbit i)).symm)
    (fun _ h => h) ⟨n, not_le.mpr crosses⟩
  exact ⟨⟨t, lt_of_not_ge out⟩, escape⟩


/-- 从全一初态运行一维二次梯度步。在过冲区间内，每个范数球都排除此初态的存续性。 -/
theorem overshootInstabilityNotViable {β η : ℝ} (hBeta : 0 < β) (hEta : 2 / β < η) (R : ℝ) :
    ¬ ViabilityKernel (detProcess (gradStep (quadGrad β) η))
      (fun w => eucNorm w ≤ R) (fun _ => 1) := by
  have rate : 1 < |η * β - 1| := by
    have overshoot := (div_lt_iff₀ hBeta).mp hEta
    exact lt_of_lt_of_le (by linarith : 1 < η * β - 1) (le_abs_self _)
  exact (overshootNormBallEscape rate (fun _ : Fin 1 => 1) (by simp [eucNormFin1]) R).2

end Dao.Analysis.Dynamics.DescentAndInvariance
